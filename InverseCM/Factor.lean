import InverseCM.Intrinsic

/-!
# A conditional reduction of the remaining local test to finite semigroups

For a finite D-class keep products that stay in it and replace the others
by an absorbing zero. Its nonzero part models precisely the original cell
relation. No universal assertion of finite flexibility is assumed here.
-/

namespace InverseCM
open Function
universe u
variable {S : Type u} [Semigroup S] (C : Inverse S) (e : DClass C)

noncomputable def cutMul : Option (Fibre C e) → Option (Fibre C e) → Option (Fibre C e) := by
  classical
  exact fun x y => x.elim none fun u => y.elim none fun v =>
    if h : dc C (u.val*v.val) = e then some ⟨u.val*v.val,h⟩ else none

theorem cut_some (x y z : Fibre C e) :
    cutMul C e (some x) (some y) = some z ↔ x.val*y.val = z.val := by
  classical
  simp only [cutMul,Option.elim_some]
  split
  · exact ⟨fun h => Subtype.mk.inj (Option.some.inj h),fun h => congrArg some (Subtype.ext h)⟩
  · rename_i ne
    exact ⟨(fun h => by cases h),fun h => (ne (by rw [h,z.property])).elim⟩

private theorem test_some {X : Type u} {a b : Option X}
    (h : ∀ t, a = some t ↔ b = some t) : a = b := by
  cases a with
  | some x => exact ((h x).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some y => exact (h y).mpr rfl

private theorem between (he : Finite (Fibre C e)) {a : S}
    (l : e ≤ dc C a) (r : dc C a ≤ e) : dc C a = e := by
  by_contra ne
  exact not_le_of_gt (finite_strict C r ne (.inr he)) l

private theorem cut_assoc (he : Finite (Fibre C e)) (x y z : Option (Fibre C e)) :
    cutMul C e (cutMul C e x y) z = cutMul C e x (cutMul C e y z) := by
  rcases x with _|x
  · rfl
  rcases y with _|y
  · rfl
  rcases z with _|z
  · cases cutMul C e (some x) (some y) <;> rfl
  apply test_some
  intro w
  have left : cutMul C e (cutMul C e (some x) (some y)) (some z) = some w ↔
      x.val*y.val*z.val = w.val := by
    constructor
    · cases h : cutMul C e (some x) (some y) with
      | none => exact fun k => by cases k
      | some v =>
        rw [(cut_some C e _ _ _).mp h]
        exact (cut_some C e v z w).mp
    · intro h
      have eq := between C e he (a := x.val*y.val)
        (by simpa only [h,w.property] using dc_mul_left C (x.val*y.val) z.val)
        ((dc_mul_left C _ _).trans_eq x.property)
      rw [(cut_some C e x y ⟨_,eq⟩).mpr rfl]
      exact (cut_some C e _ _ _).mpr h
  rw [left,mul_assoc]
  symm
  constructor
  · cases h : cutMul C e (some y) (some z) with
    | none => exact fun k => by cases k
    | some v =>
      rw [(cut_some C e _ _ _).mp h]
      exact (cut_some C e x v w).mp
  · intro h
    have eq := between C e he (a := y.val*z.val)
      (by simpa only [h,w.property] using dc_mul_right C x.val (y.val*z.val))
      ((dc_mul_left C _ _).trans_eq y.property)
    rw [(cut_some C e y z ⟨_,eq⟩).mpr rfl]
    exact (cut_some C e _ _ _).mpr h

noncomputable local instance cutSemigroup [he : Finite (Fibre C e)] :
    Semigroup (Option (Fibre C e)) where
  mul := cutMul C e
  mul_assoc := cut_assoc C e he

section Model
variable [Finite (Fibre C e)]

private noncomputable def cutBack (x : Fibre C e) : Fibre C e :=
  ⟨back C x.val,(dc_back C _).trans x.property⟩
private noncomputable def cutTgt (x : Fibre C e) : Fibre C e :=
  ⟨tgt C x.val,(dc_tgt C _).trans x.property⟩
private noncomputable def cutSrc (x : Fibre C e) : Fibre C e :=
  ⟨src C x.val,(dc_src C _).trans x.property⟩

private theorem cut_right (x : Fibre C e) :
    some x * some (cutBack C e x) = some (cutTgt C e x) :=
  (cut_some C e _ _ _).mpr rfl

private theorem cut_left (x : Fibre C e) :
    some (cutBack C e x) * some x = some (cutSrc C e x) :=
  (cut_some C e _ _ _).mpr rfl

theorem cut_inverse : Inverse (Option (Fibre C e)) where
  regular := by
    rintro (_|x)
    · exact ⟨none,rfl⟩
    refine ⟨some (cutBack C e x),?_⟩
    rw [cut_right]
    exact (cut_some C e _ _ _).mpr (tgt_mul C x.val)
  commute := by
    rintro (_|x) (_|y) hx hy
    all_goals first | rfl | skip
    apply test_some
    intro z
    change cutMul C e (some x) (some y) = some z ↔ cutMul C e (some y) (some x) = some z
    rw [cut_some,cut_some,C.commute _ _ ((cut_some C e _ _ _).mp hx)
      ((cut_some C e _ _ _).mp hy)]

private theorem cut_back_eq (x : Fibre C e) :
    back (cut_inverse C e) (some x) = some (cutBack C e x) := by
  apply back_unique
  · rw [cut_right]
    exact (cut_some C e _ _ _).mpr (tgt_mul C x.val)
  · rw [cut_left]
    apply (cut_some C e _ _ _).mpr
    change src C x.val * back C x.val = back C x.val
    rw [← tgt_back,tgt_mul]

private theorem cut_dc_eq (x y : Fibre C e) :
    dc (cut_inverse C e) (some x) = dc (cut_inverse C e) (some y) := by
  obtain ⟨v,ht,hs⟩ := bridge C (x.property.trans y.property.symm)
  let z : Fibre C e := ⟨v,(dc_of_tgt C ht).trans x.property⟩
  have tx : cutTgt C e z = cutTgt C e x := Subtype.ext ht
  have sy : cutSrc C e z = cutSrc C e y := Subtype.ext hs
  have a : tgt (cut_inverse C e) (some z) = tgt (cut_inverse C e) (some x) := by
    rw [tgt,tgt,cut_back_eq,cut_back_eq,cut_right,cut_right,tx]
  have b : src (cut_inverse C e) (some z) = src (cut_inverse C e) (some y) := by
    rw [src,src,cut_back_eq,cut_back_eq,cut_left,cut_left,sy]
  exact (dc_of_tgt _ a).symm.trans (dc_of_src _ b)

noncomputable def cutClass : DClass (cut_inverse C e) :=
  dc (cut_inverse C e) (some (1 : Fibre C e))

/-- The entire nonzero part and only that part lies in the selected class. -/
theorem cut_class (x : Option (Fibre C e)) :
    dc (cut_inverse C e) x = cutClass C e ↔ x ≠ none := by
  cases x with
  | some y => exact iff_of_true (cut_dc_eq C e y 1) (Option.some_ne_none _)
  | none =>
    refine iff_of_false ?_ (fun h => h rfl)
    intro h
    have le : dc (cut_inverse C e) (some (1 : Fibre C e)) ≤ dc (cut_inverse C e) none :=
      le_of_eq h.symm
    obtain ⟨a,b,eq⟩ := (dc_le_iff _ _ _).mp le
    cases a <;> cases eq

noncomputable def cutEquiv : Fibre C e ≃ Fibre (cut_inverse C e) (cutClass C e) := by
  let f (x : Fibre C e) : Fibre (cut_inverse C e) (cutClass C e) :=
    ⟨some x,cut_dc_eq C e x 1⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => Option.some.inj (Subtype.mk.inj h),?_⟩
  rintro ⟨(_|x),h⟩
  · exact ((cut_class C e _).mp h rfl).elim
  exact ⟨x,rfl⟩

theorem cut_cell (x y z : Fibre C e) :
    cell (intrinsic C) e x y z ↔
      cell (intrinsic (cut_inverse C e)) (cutClass C e)
        (cutEquiv C e x) (cutEquiv C e y) (cutEquiv C e z) := by
  rw [intrinsic_cell,intrinsic_cell]
  exact (cut_some C e x y z).symm

end Model

theorem pull_flexible {A B : Type u} {R : A → A → A → Prop} {T : B → B → B → Prop}
    (u : A ≃ B) (h : ∀ x y z, R x y z ↔ T (u x) (u y) (u z)) (k : Flexible T) :
    Flexible R := by
  intro a b
  obtain ⟨g,p,i,H,hi,inj⟩ := k (u a) (u b)
  let f (y) := u.symm (g (u y))
  have fe (y) : u (f y) = g (u y) := u.apply_symm_apply _
  refine ⟨f,(u.trans p).trans u.symm,u.symm i,?_,?_,?_⟩
  · intro y
    apply (h _ _ _).mpr
    rw [fe,Equiv.trans_apply,Equiv.trans_apply,u.apply_symm_apply]
    exact H _
  · apply u.injective
    rw [fe,u.apply_symm_apply,hi]
  · intro y z hy hz eq ne
    apply u.injective
    refine inj _ _ (fun e => hy (u.eq_symm_apply.mpr e))
      (fun e => hz (u.eq_symm_apply.mpr e)) ?_ ?_
    · rw [← fe,← fe,eq]
    · rw [← fe]
      exact u.injective.ne ne

/-- It suffices to test the nonzero class of finite inverse semigroups
with zero and exactly one nonzero D-class. -/
theorem zero_reduction
    (finiteCase : ∀ (A : Type u) [Semigroup A] [Finite A] (D : Inverse A) (q : DClass D)
      (z : A), (∀ x : A, z*x=z ∧ x*z=z) → (∀ x, dc D x = q ↔ x ≠ z) →
      Flexible (cell (intrinsic D) q))
    (e : DClass C) (he : Finite (Fibre C e)) : Flexible (cell (intrinsic C) e) := by
  haveI : Finite (Option (Fibre C e)) := by
    refine Finite.of_injective (fun x : Option (Fibre C e) => (x.getD 1,x.isSome)) ?_
    rintro (_|x) (_|y) eq <;> simp_all
  exact pull_flexible (cutEquiv C e) (cut_cell C e)
    (finiteCase (Option (Fibre C e)) (cut_inverse C e) (cutClass C e) none
      (fun x => by cases x <;> exact ⟨rfl,rfl⟩) (cut_class C e))

/-- It is enough to prove flexibility inside finite inverse semigroups.
The premise is explicit and is not asserted unconditionally. -/
theorem finite_reduction
    (finiteCase : ∀ (A : Type u) [Semigroup A] [Finite A] (D : Inverse A) (q : DClass D),
      Flexible (cell (intrinsic D) q))
    (e : DClass C) (he : Finite (Fibre C e)) : Flexible (cell (intrinsic C) e) :=
  zero_reduction C (fun A _ _ D q _ _ _ => finiteCase A D q) e he

end InverseCM
