import InverseCM.Results

/-!
# A failure of the maximal-subgroup test at a maximal idempotent

Use countably many two-by-two Brandt blocks over the two-element group
with a common zero. The block number is the natural-number coordinate.
-/

namespace InverseCM
open Function

def Twin := Option (ℕ × Bool × Bool × Bool)

private noncomputable def twinOp (x y : Twin) : Twin :=
  Option.elim x none fun u => Option.elim y none fun v =>
    if u.1 = v.1 ∧ u.2.2.2 = v.2.1 then
      some (u.1,u.2.1,u.2.2.1 ^^ v.2.2.1,v.2.2.2) else none

noncomputable instance twinSemigroup : Semigroup Twin where
  mul := twinOp
  mul_assoc := by
    intro x y z
    change twinOp (twinOp x y) z = twinOp x (twinOp y z)
    revert x y z
    rintro (_|⟨n,i,g,j⟩) (_|⟨m,k,h,l⟩) (_|⟨r,p,u,q⟩)
    all_goals first | rfl | simp only [Option.elim_some,Option.elim_none,twinOp]
    all_goals split_ifs <;> simp_all [twinOp,Bool.xor_assoc]
    split
    · rename_i a _ b
      exact (a b.1 b.2).elim
    rfl

private theorem twin_idem {n i g j}
    (h : twinOp (some (n,i,g,j)) (some (n,i,g,j)) = some (n,i,g,j)) :
    j = i ∧ g = false := by
  by_cases e : j = i
  · exact ⟨e,by cases g <;> simp_all [twinOp]; cases h⟩
  simp [twinOp,e] at h

theorem twinInverse : Inverse Twin where
  regular := by
    rintro (_|⟨n,i,g,j⟩)
    · exact ⟨none,rfl⟩
    refine ⟨some (n,j,g,i),?_⟩
    change twinOp (twinOp _ _) _ = _
    simp [twinOp]
  commute := by
    rintro (_|⟨n,i,g,j⟩) (_|⟨m,k,h,l⟩) e f
    all_goals first | rfl | skip
    obtain ⟨a,b⟩ := twin_idem e
    obtain ⟨c,d⟩ := twin_idem f
    subst j g l h
    change twinOp _ _ = twinOp _ _
    by_cases a : n = m ∧ i = k
    · obtain ⟨rfl,rfl⟩ := a
      rfl
    have b : ¬ (m = n ∧ k = i) := fun t => a ⟨t.1.symm,t.2.symm⟩
    simp [twinOp,a,b]

private noncomputable def twinF (x : Twin) : Twin :=
  Option.elim x none fun u => some (u.1,u.2.2.2,u.2.1,u.2.2.2 ^^ u.2.2.1)

private noncomputable def twinP (x : Twin) : Twin :=
  Option.elim x none fun u =>
    some (u.1,u.2.1,u.2.2.1 ^^ u.2.1,u.2.2.2 ^^ u.2.2.1)

private theorem twinPerms : Bijective twinF ∧ Bijective (fun x => x * twinF x) := by
  have h : (fun x => x * twinF x) = twinP := by
    funext x
    rcases x with _|⟨n,i,g,j⟩
    · rfl
    change twinOp _ _ = _
    simp [twinOp,twinF,twinP]
  rw [h]
  let s : Twin → Twin := fun v => Option.elim v none fun w =>
    some (w.1,w.2.2.1,w.2.1 ^^ w.2.2.2,w.2.1)
  let t : Twin → Twin := fun v => Option.elim v none fun w =>
    some (w.1,w.2.1,w.2.2.1 ^^ w.2.1,w.2.2.2 ^^ (w.2.2.1 ^^ w.2.1))
  have lf : LeftInverse s twinF := by
    rintro (_|⟨n,i,g,j⟩)
    · rfl
    cases i <;> cases j <;> cases g <;> rfl
  have rf : LeftInverse twinF s := by
    rintro (_|⟨n,i,g,j⟩)
    · rfl
    cases i <;> cases j <;> cases g <;> rfl
  have lp : LeftInverse t twinP := by
    rintro (_|⟨n,i,g,j⟩)
    · rfl
    cases i <;> cases j <;> cases g <;> rfl
  have rp : LeftInverse twinP t := by
    rintro (_|⟨n,i,g,j⟩)
    · rfl
    cases i <;> cases j <;> cases g <;> rfl
  exact ⟨⟨lf.injective,rf.surjective⟩,lp.injective,rp.surjective⟩

section Idem
universe u
variable {S : Type u} [Semigroup S]

structure IdemLevel (S : Type u) [Semigroup S] where
  elem : S
  ok : elem * elem = elem

noncomputable instance idemPreorder : Preorder (IdemLevel S) where
  le e f := e.elem * f.elem = e.elem
  le_refl e := e.ok
  le_trans e f g h k := by
    calc
      _ = e.elem * f.elem * g.elem := by rw [h]
      _ = e.elem := by rw [mul_assoc,k,h]

variable (C : Inverse S)

def FixedAt (e : IdemLevel S) := {x : S // src C x = e.elem ∧ tgt C x = e.elem}

noncomputable instance oneFixed (e : IdemLevel S) : One (FixedAt C e) :=
  ⟨⟨e.elem,src_of_idem C e.ok,tgt_of_idem C e.ok⟩⟩

noncomputable def fixedOp (e : IdemLevel S) (x y : FixedAt C e) : FixedAt C e := by
  have h := x.property.1.trans y.property.2.symm
  exact ⟨x.val * y.val, (src_comp C h).trans y.property.1,
    (tgt_comp C h).trans x.property.2⟩

noncomputable def fixedGroup (e : IdemLevel S) : Group (FixedAt C e) where
  mul := fixedOp C e
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  one := (1 : FixedAt C e)
  one_mul x := Subtype.ext ((congrArg (· * x.val) x.property.2.symm).trans (tgt_mul C _))
  mul_one x := Subtype.ext ((congrArg (x.val * ·) x.property.1.symm).trans (mul_src C _))
  inv x := ⟨back C x.val,(src_back C _).trans x.property.2,(tgt_back C _).trans x.property.1⟩
  inv_mul_cancel x := Subtype.ext x.property.1

/-- The direct idempotent version of the earlier covering condition. -/
def IdemCover : Prop :=
  ∃ (ι : Type u) (c : ι × ℤ → Point (FixedAt C)), Injective c ∧
    (∀ i n, Rise (c (i,n)) (c (i,n+1))) ∧
    ∀ e, Finite (FixedAt C e) → ¬ HasCM (fixedOp C e) →
      base (FixedAt C) e ∈ Set.range c

private theorem no_idem_cover (e : IdemLevel S)
    (top : ∀ f : S, f*f=f → e.elem*f=e.elem → f=e.elem)
    (fin : Finite (FixedAt C e)) (bad : ¬ HasCM (fixedOp C e)) : ¬ IdemCover C := by
  rintro ⟨I,c,_,up,marks⟩
  obtain ⟨⟨i,n⟩,eq⟩ := marks e fin bad
  have h := up i n
  rw [eq] at h
  let q := c (i,n+1)
  have he : e ≤ q.e := rise_le h
  have m : q.e = e := by
    have k := top _ q.e.ok he
    rcases e with ⟨x,hx⟩
    generalize q.e = f at k ⊢
    rcases f with ⟨z,hz⟩
    change z = x at k
    subst z
    rfl
  have p := finite_point q (by rw [m]; exact fin)
  rw [m] at p
  change Rise (base (FixedAt C) e) q at h
  rw [p] at h
  exact rise_irr _ h

end Idem

noncomputable def twinE : IdemLevel Twin :=
  ⟨some (0,false,false,false),rfl⟩

private theorem twinTop (f : Twin) (_ : f*f=f) (h : twinE.elem*f=twinE.elem) :
    f=twinE.elem := by
  rcases f with _|⟨n,i,g,j⟩
  · cases h
  change twinOp (some (0,false,false,false)) (some (n,i,g,j)) = some (0,false,false,false) at h
  by_cases a : 0 = n ∧ false = i
  · obtain ⟨rfl,rfl⟩ := a
    cases g <;> cases j <;> first | rfl | cases h
  simp only [Option.elim_some,Option.elim_none,twinOp,if_neg a] at h
  cases h

private noncomputable def tile (g : Bool) : FixedAt twinInverse twinE :=
  ⟨some (0,false,g,false),by
    constructor
    · apply src_eq
      · cases g <;> rfl
      exact ⟨some (0,false,g,false),by cases g <;> rfl⟩
    · apply tgt_eq
      · cases g <;> rfl
      exact ⟨some (0,false,g,false),by cases g <;> rfl⟩⟩

private theorem tile_cases (x : FixedAt twinInverse twinE) :
    x = tile false ∨ x = tile true := by
  obtain ⟨x,h,k⟩ := x
  have l := mul_src twinInverse x
  have r := tgt_mul twinInverse x
  rw [h] at l
  rw [k] at r
  rcases x with _|⟨n,i,g,j⟩
  · have a := src_of_idem twinInverse (e := none) rfl
    cases a.symm.trans h
  have a : n = 0 ∧ j = false := by
    by_contra bad
    change twinOp (some (n,i,g,j)) (some (0,false,false,false)) = _ at l
    simp [twinOp,bad] at l
  obtain ⟨rfl,rfl⟩ := a
  cases i
  · cases g
    · exact .inl (Subtype.ext rfl)
    exact .inr (Subtype.ext rfl)
  cases r

private theorem twinLocal : Finite (FixedAt twinInverse twinE) ∧
    ¬ HasCM (fixedOp twinInverse twinE) := by
  constructor
  · apply Finite.of_surjective tile
    intro x
    exact (tile_cases x).elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
  rintro ⟨f,hf,hp⟩
  have diff : tile false ≠ tile true := by
    intro eq
    cases congrArg Subtype.val eq
  have a := hf.1.ne diff
  have b := hp.1.ne diff
  change fixedOp twinInverse twinE _ (f _) ≠ fixedOp twinInverse twinE _ (f _) at b
  rcases tile_cases (f (tile false)) with h|h <;>
    rcases tile_cases (f (tile true)) with k|k <;>
      rw [h,k] at a b
  · exact a rfl
  · exact b (Subtype.ext rfl)
  · exact b (Subtype.ext rfl)
  exact a rfl

/-- An infinite inverse semigroup with a complete mapping, a noncentral
maximal idempotent with a bad finite local group, and no idempotent cover. -/
theorem twin_counterexample :
    Countable Twin ∧ Infinite Twin ∧ HasCM (fun x y : Twin => x*y) ∧
    (∃ x : Twin, twinE.elem*x ≠ x*twinE.elem) ∧
    (∀ f : Twin, f*f=f → twinE.elem*f=twinE.elem → f=twinE.elem) ∧
    Finite (FixedAt twinInverse twinE) ∧ ¬ HasCM (fixedOp twinInverse twinE) ∧
    ¬ IdemCover twinInverse := by
  refine ⟨by unfold Twin; infer_instance,?_,⟨twinF,twinPerms⟩,?_,twinTop,twinLocal.1,twinLocal.2,
    no_idem_cover _ _ twinTop twinLocal.1 twinLocal.2⟩
  · apply Infinite.of_injective (fun n : ℕ => (some (n,false,false,false) : Twin))
    intro n m eq
    exact congrArg Prod.fst (Option.some.inj eq)
  refine ⟨some (0,false,false,true),fun h => ?_⟩
  cases h

private theorem twin_same (n : ℕ) (i g j k h l : Bool) :
    dc twinInverse (some (n,i,g,j)) = dc twinInverse (some (n,k,h,l)) := by
  apply (dc_eq_iff _ _ _).mpr
  refine ⟨some (n,i,false,l),some (n,j,g,l),some (n,l,g,j),
    some (n,k,h,i),some (n,i,h,k),?_,?_,?_,?_⟩
  all_goals change twinOp _ _ = _
  all_goals simp [twinOp]

/-- The example is inside the subclass of the positive result. -/
theorem twin_unmarked (e : DClass twinInverse) : ¬ Marked twinInverse e := by
  intro bad
  have keep (x : Twin) : dc twinInverse (twinF x) = dc twinInverse x ∧
      dc twinInverse (x*twinF x) = dc twinInverse x := by
    rcases x with _|⟨n,i,g,j⟩
    · exact ⟨rfl,rfl⟩
    refine ⟨twin_same n _ _ _ _ _ _,?_⟩
    change dc _ (twinOp _ _) = _
    simp only [Option.elim_some,Option.elim_none,twinOp,twinF,if_true,and_self]
    exact twin_same n _ _ _ _ _ _
  haveI := bad.1
  let f (x : Fibre twinInverse e) : Fibre twinInverse e :=
    ⟨twinF x.val,(keep _).1.trans x.property⟩
  let p (x : Fibre twinInverse e) : Fibre twinInverse e :=
    ⟨x.val*twinF x.val,(keep _).2.trans x.property⟩
  have hf : Injective f := fun _ _ h => Subtype.ext (twinPerms.1.1 (congrArg Subtype.val h))
  have hp : Injective p := fun _ _ h => Subtype.ext (twinPerms.2.1 (congrArg Subtype.val h))
  exact bad.2 ⟨Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩,
    Equiv.ofBijective p ⟨hp,Finite.injective_iff_surjective.mp hp⟩,
    fun x => (intrinsic_cell _ _ _ _ _).mpr rfl⟩

end InverseCM
