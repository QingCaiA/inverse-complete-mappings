import InverseCM.Wide
import InverseCM.Basic
import InverseCM.Ideals

/-!
# The intrinsic table of an inverse semigroup

A lower row is the restriction of an upper row by an idempotent.
The distinguished point in a fibre is just a choice of representative.
-/

namespace InverseCM
open Function
universe u
variable {S : Type u} [Semigroup S] (C : Inverse S)

noncomputable instance fibreOne (e : DClass C) : One (Fibre C e) :=
  ⟨⟨(dc_surj C e).choose,(dc_surj C e).choose_spec⟩⟩

noncomputable def decode : Sigma (Fibre C) ≃ S where
  toFun x := x.2.val
  invFun x := ⟨dc C x,x,rfl⟩
  left_inv := by
    rintro ⟨e,x,hx⟩
    subst e
    rfl
  right_inv _ := rfl

def restricts {a b : DClass C} (x : Fibre C a) (v : Fibre C b) : Prop :=
  ∃ e : S, e*e=e ∧ v.val=x.val*e

private theorem restricts_act {a b : DClass C} {x : Fibre C a} {v : Fibre C b}
    (h : restricts C x v) (hf : Finite (Fibre C b)) (y z : Fibre C b)
    (eq : v.val*y.val=z.val) : x.val*y.val=z.val := by
  obtain ⟨e,he,hv⟩ := h
  have ve : v.val*e=v.val := by rw [hv,mul_assoc,he]
  have se : e*src C v.val=src C v.val := by
    rw [C.commute _ _ he (src_idem C _),src,mul_assoc,ve]
  have sy : src C v.val*y.val=y.val := finite_comp C
    (by rw [eq,z.property,y.property]) (by rw [y.property]; exact hf)
  have ey : e*y.val=y.val := by
    calc
      _ = e*(src C v.val*y.val) := by rw [sy]
      _ = y.val := by rw [← mul_assoc,se,sy]
  rwa [hv,mul_assoc,ey] at eq

noncomputable def intrinsic : Table (Fibre C) where
  mul x y := (decode C).symm (x.2.val*y.2.val)
  left x y := (dc_mul_left C x.2.val y.2.val).trans_eq x.2.property
  right x y := (dc_mul_right C x.2.val y.2.val).trans_eq y.2.property
  strict := finite_strict C
  res := restricts C
  step := by
    intro a b lt x
    obtain ⟨e,he,hd,se⟩ := below_src C (x := x.val) (b := b) (by rw [x.property]; exact lt.le)
    have hs : dc C (x.val*e) = b :=
      (dc_src C _).symm.trans ((congrArg (dc C) (src_restrict C he se)).trans hd)
    exact ⟨⟨x.val*e,hs⟩,e,he,rfl⟩
  trans := by
    rintro a b c x y z ⟨e,he,hx⟩ ⟨f,hf,hy⟩
    refine ⟨e*f,?_,by rw [hy,hx,mul_assoc]⟩
    rw [← mul_assoc,mul_assoc e f e,C.commute _ _ hf he,
      ← mul_assoc e e,he,mul_assoc,hf]
  act := by
    intro a b x v h hf y z eq
    apply (decode C).injective
    exact restricts_act C h hf y z (congrArg (decode C) eq)
  row := by
    intro e hi x le
    obtain ⟨f,g,hf,hg,h⟩ := wide_row C e hi x.2.val (by rw [x.2.property]; exact le)
    exact ⟨f,g,hf,hg,fun t => (decode C).injective (h t)⟩
  col := by
    intro e hi y
    obtain ⟨f,g,hf,hg,h⟩ := wide_col C e hi y
    exact ⟨f,g,hf,hg,fun t => (decode C).injective (h t)⟩
  sym := by
    intro e hi z
    obtain ⟨f,g,hf,hg,h⟩ := wide_sym C e hi z
    exact ⟨f,g,hf,hg,fun t => (decode C).injective (h t)⟩

theorem intrinsic_cell (e : DClass C) (x y z : Fibre C e) :
    cell (intrinsic C) e x y z ↔ x.val * y.val = z.val :=
  ⟨fun h => congrArg (decode C) h, fun h => (decode C).injective h⟩

private theorem transport {A B : Type u} (m : A → A → A) (n : B → B → B) (e : A ≃ B)
    (h : ∀ x y, e (m x y) = n (e x) (e y)) : HasCM m → HasCM n := by
  rintro ⟨f,hf,hg⟩
  refine ⟨e ∘ f ∘ e.symm,e.bijective.comp (hf.comp e.symm.bijective),?_⟩
  have eq : (fun x => n x ((e ∘ f ∘ e.symm) x)) = e ∘ (fun y => m y (f y)) ∘ e.symm := by
    funext x
    simp only [comp_apply,h,Equiv.apply_symm_apply]
  rw [eq]
  exact e.bijective.comp (hg.comp e.symm.bijective)

theorem intrinsic_cm : HasCM (fun x y : S => x*y) ↔ HasCM (intrinsic C).mul :=
  ⟨transport _ _ (decode C).symm (fun _ _ => rfl),transport _ _ (decode C) (fun _ _ => rfl)⟩


/-- A single-object D-class passes the flexibility test. Exchange two
outputs of left translation and solve each column for its row.
The designated column is excluded when comparing the other rows. -/
theorem single_flexible (e : DClass C)
    (h : ∀ x y : Fibre C e, src C x.val = tgt C y.val) :
    Flexible (cell (intrinsic C) e) := by
  classical
  let m (x y : Fibre C e) : Fibre C e :=
    ⟨x.val*y.val,(dc_of_src C (src_comp C (h x y))).trans y.property⟩
  let v (x : Fibre C e) : Fibre C e := ⟨back C x.val,(dc_back C _).trans x.property⟩
  have cancel (x y : Fibre C e) : m (v x) (m x y) = y := by
    apply Subtype.ext
    change back C x.val * (x.val*y.val) = y.val
    rw [← mul_assoc]
    change src C x.val * y.val = y.val
    rw [h x y,tgt_mul]
  have undo (x y : Fibre C e) : m (m x y) (v y) = x := by
    apply Subtype.ext
    change x.val*y.val*back C y.val = x.val
    rw [mul_assoc]
    change x.val * tgt C y.val = x.val
    rw [← h x y,mul_src]
  have invol (x) : v (v x) = x := Subtype.ext (back_back C _)
  intro a b
  let L : Equiv.Perm (Fibre C e) :=
    ⟨m a,m (v a),cancel a,fun y => by simpa only [invol] using cancel (v a) y⟩
  let i := a
  let p := L.trans (Equiv.swap (L i) (m b i))
  let g (y : Fibre C e) := m (p y) (v y)
  have row (y : Fibre C e) : m (g y) y = p y := by
    simpa only [invol] using undo (p y) (v y)
  have special (y) (ne : y ≠ i) (k : g y ≠ a) : L y = m b i := by
    by_contra hn
    apply k
    have eq : p y = L y := Equiv.swap_apply_of_ne_of_ne (L.injective.ne ne) hn
    unfold g
    rw [eq]
    exact undo a y
  refine ⟨g,p,i,fun y => (intrinsic_cell C _ _ _ _).mpr (congrArg Subtype.val (row y)),?_,?_⟩
  · unfold g p
    rw [Equiv.trans_apply,Equiv.swap_apply_left,undo]
  · intro y z hy hz eq ne
    exact L.injective ((special y hy ne).trans (special z hz (eq ▸ ne)).symm)

end InverseCM
