import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Algebra.Group.Basic

/-!
# Green classes and their preorder in an inverse semigroup

We use regularity and commuting idempotents. Two elements are D-related
when some element has the target of the first and source of the second.
The preorder on classes uses subidempotents of sources.
-/

namespace InverseCM

open Function
universe u
variable {S : Type u} [Semigroup S]

structure Inverse (S : Type u) [Semigroup S] : Prop where
  regular : ∀ x : S, ∃ y, x*y*x = x
  commute : ∀ e f : S, e*e = e → f*f = f → e*f = f*e

variable (C : Inverse S)

include C in
private theorem inversePair (x : S) : ∃ y, x*y*x = x ∧ y*x*y = y := by
  obtain ⟨b,h⟩ := C.regular x
  refine ⟨b*x*b,?_,?_⟩
  · rw [← mul_assoc,← mul_assoc,h,h]
  · simp only [mul_assoc]
    have f (z : S) : x*(b*(x*z)) = x*z := by rw [← mul_assoc b,← mul_assoc,← mul_assoc,h]
    rw [f,f]

noncomputable def back (x : S) := (inversePair C x).choose
noncomputable def src (x : S) := back C x * x
noncomputable def tgt (x : S) := x * back C x

theorem tgt_mul (x : S) : tgt C x * x = x := (inversePair C x).choose_spec.1
theorem mul_src (x : S) : x * src C x = x := by
  rw [src, ← mul_assoc]
  exact tgt_mul C x

theorem src_idem (x : S) : src C x * src C x = src C x := by
  change back C x * x * src C x = _
  rw [mul_assoc, mul_src]
  rfl

theorem tgt_idem (x : S) : tgt C x * tgt C x = tgt C x := by
  change tgt C x * (x * back C x) = _
  rw [← mul_assoc, tgt_mul]
  rfl

theorem src_eq {x e : S} (h : x * e = x) (k : ∃ y, y * x = e) : src C x = e := by
  obtain ⟨y,rfl⟩ := k
  have a : src C x * (y*x) = src C x := by rw [src,mul_assoc,h]
  have b : y*x * src C x = y*x := by rw [mul_assoc,mul_src]
  have d : y*x * (y*x) = y*x := by rw [mul_assoc,h]
  exact a.symm.trans ((C.commute _ _ (src_idem C x) d).trans b)

theorem tgt_eq {x e : S} (h : e * x = x) (k : ∃ y, x * y = e) : tgt C x = e := by
  obtain ⟨y,rfl⟩ := k
  have a : x*y * tgt C x = tgt C x := by rw [tgt,← mul_assoc,h]
  have b : tgt C x * (x*y) = x*y := by rw [← mul_assoc,tgt_mul]
  have d : x*y * (x*y) = x*y := by rw [← mul_assoc,h]
  exact a.symm.trans ((C.commute _ _ d (tgt_idem C x)).trans b)

theorem src_of_idem {e : S} (h : e*e=e) : src C e = e :=
  src_eq C h ⟨e,h⟩

theorem tgt_of_idem {e : S} (h : e*e=e) : tgt C e = e :=
  tgt_eq C h ⟨e,h⟩

theorem src_back (x : S) : src C (back C x) = tgt C x := by
  refine src_eq C ?_ ⟨x,rfl⟩
  rw [tgt,← mul_assoc]
  exact (inversePair C x).choose_spec.2

theorem tgt_back (x : S) : tgt C (back C x) = src C x :=
  tgt_eq C (inversePair C x).choose_spec.2 ⟨x,rfl⟩

theorem back_back (x : S) : back C (back C x) = x := by
  calc
    _ = back C (back C x) * src C x := by
      rw [← tgt_back, ← src_back, mul_src]
    _ = src C (back C x) * x := (mul_assoc _ _ _).symm
    _ = x := by rw [src_back,tgt_mul]

theorem src_comp {x y : S} (h : src C x = tgt C y) : src C (x*y) = src C y := by
  apply src_eq C (by rw [mul_assoc,mul_src])
  refine ⟨back C y * back C x,?_⟩
  rw [mul_assoc,← mul_assoc (back C x)]
  change back C y * (src C x * y) = _
  rw [h,tgt_mul]
  rfl

theorem tgt_comp {x y : S} (h : src C x = tgt C y) : tgt C (x*y) = tgt C x := by
  apply tgt_eq C (by rw [← mul_assoc,tgt_mul])
  refine ⟨back C y * back C x,?_⟩
  rw [← mul_assoc,mul_assoc x y]
  change x * tgt C y * back C x = _
  rw [← h,mul_src]
  rfl

theorem src_restrict {x e : S} (he : e*e=e) (h : src C x * e = e) : src C (x*e) = e := by
  apply src_eq C (by rw [mul_assoc,he])
  exact ⟨back C x,by rw [← mul_assoc]; exact h⟩

private noncomputable def dSetoid : Setoid S where
  r x y := ∃ z, tgt C z = tgt C x ∧ src C z = src C y
  iseqv := by
    refine ⟨fun x => ⟨x,rfl,rfl⟩, ?_, ?_⟩
    · rintro x y ⟨z,ht,hs⟩
      have a : src C y = tgt C (back C z) := hs.symm.trans (tgt_back C z).symm
      have b : src C (y * back C z) = tgt C x :=
        (src_comp C a).trans ((src_back C z).trans ht)
      exact ⟨y * back C z * x, (tgt_comp C b).trans (tgt_comp C a), src_comp C b⟩
    · rintro x y w ⟨z,hz,kz⟩ ⟨v,hv,kv⟩
      have a : src C z = tgt C (back C y) := kz.trans (tgt_back C y).symm
      have b : src C (z * back C y) = tgt C v :=
        (src_comp C a).trans ((src_back C y).trans hv.symm)
      exact ⟨z * back C y * v, (tgt_comp C b).trans ((tgt_comp C a).trans hz),
        (src_comp C b).trans kv⟩

def DClass := Quotient (dSetoid C)
noncomputable def dc (x : S) : DClass C := Quotient.mk (dSetoid C) x

theorem dc_surj : Surjective (dc C) := Quotient.mk_surjective

theorem bridge {x y : S} (h : dc C x = dc C y) :
    ∃ z : S, tgt C z = tgt C x ∧ src C z = src C y :=
  Quotient.exact h

theorem dc_of_src {x y : S} (h : src C x = src C y) : dc C x = dc C y :=
  Quotient.sound (s := dSetoid C) (show ∃ z, tgt C z = tgt C x ∧ src C z = src C y
    from ⟨x,rfl,h⟩)

theorem dc_of_tgt {x y : S} (h : tgt C x = tgt C y) : dc C x = dc C y :=
  Quotient.sound (s := dSetoid C) (show ∃ z, tgt C z = tgt C x ∧ src C z = src C y
    from ⟨y,h.symm,rfl⟩)

theorem dc_src (x : S) : dc C (src C x) = dc C x := dc_of_src C (src_of_idem C (src_idem C x))
theorem dc_tgt (x : S) : dc C (tgt C x) = dc C x := dc_of_tgt C (tgt_of_idem C (tgt_idem C x))

theorem dc_back (x : S) : dc C (back C x) = dc C x :=
  (dc_src C _).symm.trans ((congrArg (dc C) (src_back C x)).trans (dc_tgt C x))

/-- The order compares D-classes without identifying different classes
that generate the same two-sided ideal. -/
noncomputable instance dPreorder : Preorder (DClass C) where
  le a b := ∀ e : S, e*e=e → dc C e = b → ∃ f : S, f*f=f ∧ dc C f = a ∧ e*f=f
  le_refl a e he ha := ⟨e,he,ha,he⟩
  le_trans a b d hab hbd e he hd := by
    obtain ⟨f,hf,hb,ef⟩ := hbd e he hd
    obtain ⟨g,hg,ha,fg⟩ := hab f hf hb
    exact ⟨g,hg,ha,by calc
      _ = e * (f*g) := by rw [fg]
      _ = g := by rw [← mul_assoc,ef,fg]⟩

theorem below_src {b : DClass C} {x : S} (h : b ≤ dc C x) :
    ∃ e : S, e*e=e ∧ dc C e=b ∧ src C x * e=e :=
  h _ (src_idem C x) (dc_src C x)

theorem dc_le {e f : S} (he : e*e=e) (hf : f*f=f) (h : e*f=f) :
    dc C f ≤ dc C e := by
  intro w hw hd
  obtain ⟨z,ht,hs⟩ := bridge C hd
  have tw := ht.trans (tgt_of_idem C hw)
  have se := hs.trans (src_of_idem C he)
  have sf := src_restrict C (x := z) hf (by rw [se,h])
  refine ⟨tgt C (z*f),tgt_idem C _,?_,?_⟩
  · exact (dc_tgt C _).trans (dc_of_src C (sf.trans (src_of_idem C hf).symm))
  · rw [← tw,show tgt C (z*f) = z*f * back C (z*f) from rfl,← mul_assoc,← mul_assoc,tgt_mul]

theorem dc_mul_left (x y : S) : dc C (x*y) ≤ dc C x := by
  have h : tgt C x * tgt C (x*y) = tgt C (x*y) := by
    rw [show tgt C (x*y) = x*y * back C (x*y) from rfl,← mul_assoc,← mul_assoc,tgt_mul]
  simpa only [dc_tgt] using dc_le C (tgt_idem C x) (tgt_idem C (x*y)) h

theorem dc_mul_right (x y : S) : dc C (x*y) ≤ dc C y := by
  have h : src C y * src C (x*y) = src C (x*y) := by
    rw [C.commute _ _ (src_idem C y) (src_idem C (x*y)),show src C (x*y) = back C (x*y) * (x*y) from rfl,
        mul_assoc,mul_assoc,mul_src]
  simpa only [dc_src] using dc_le C (src_idem C y) (src_idem C (x*y)) h

/-- A finite D-class contains no strictly comparable pair of idempotents.
The restriction of left translation to the indicated subset is injective,
so the larger idempotent must belong to its image. -/
theorem finite_idem_eq {e f : S} (he : e*e=e) (hf : f*f=f) (ef : e*f=f)
    (hd : dc C f = dc C e) (fin : Finite {x : S // dc C x = dc C e}) : e = f := by
  obtain ⟨z,ht,hs⟩ := bridge C hd
  have t := ht.trans (tgt_of_idem C hf)
  have s := hs.trans (src_of_idem C he)
  let A := {x : S // dc C x = dc C e ∧ e*x=x}
  let j (x : A) : {x : S // dc C x = dc C e} := ⟨x.val,x.property.1⟩
  haveI : Finite A := Finite.of_injective j fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have cancel (x : A) : back C z * (z*x.val) = x.val := by
    rw [← mul_assoc]
    change src C z * x.val = x.val
    rw [s,x.property.2]
  have fz : f*z=z := by rw [← t,tgt_mul]
  have ez : e*z=z := by
    calc
      _ = e*(f*z) := by rw [fz]
      _ = z := by rw [← mul_assoc,ef,fz]
  have same (x : A) : dc C (z*x.val) = dc C e := by
    refine (dc_of_src C (y := x.val) ?_).trans x.property.1
    apply src_eq C (by rw [mul_assoc,mul_src])
    exact ⟨back C x.val * back C z,by rw [mul_assoc,cancel]; rfl⟩
  let l (x : A) : A := ⟨z*x.val,same x,by rw [← mul_assoc,ez]⟩
  have inj : Injective l := by
    intro a b h
    have eq : z*a.val = z*b.val := congrArg Subtype.val h
    exact Subtype.ext ((cancel a).symm.trans
      ((congrArg (back C z * ·) eq).trans (cancel b)))
  obtain ⟨x,hx⟩ := Finite.injective_iff_surjective.mp inj ⟨e,rfl,he⟩
  have eq : z*x.val = e := congrArg Subtype.val hx
  have fe : f*e=e := by rw [← eq,← mul_assoc,fz]
  exact fe.symm.trans ((C.commute _ _ hf he).trans ef)

private theorem antisymm_at {a b : DClass C} (h : a ≤ b) (k : b ≤ a)
    (fin : Finite {x : S // dc C x = a}) : a = b := by
  obtain ⟨x,rfl⟩ := dc_surj C a
  obtain ⟨f,hf,fb,ef⟩ := below_src C k
  obtain ⟨g,hg,ga,fg⟩ := h f hf fb
  have eg : src C x * g = g := by
    calc
      _ = src C x * (f*g) := by rw [fg]
      _ = g := by rw [← mul_assoc,ef,fg]
  have eq := finite_idem_eq C (src_idem C x) hg eg (ga.trans (dc_src C x).symm)
    (by rwa [dc_src])
  rw [← eq, C.commute _ _ hf (src_idem C x),ef] at fg
  exact (dc_src C x).symm.trans ((congrArg (dc C) fg.symm).trans fb)

theorem finite_strict {a b : DClass C} (h : a ≤ b) (ne : a ≠ b)
    (hf : Finite {x : S // dc C x = a} ∨ Finite {x : S // dc C x = b}) : a < b := by
  refine lt_iff_le_not_le.mpr ⟨h,fun k => ne ?_⟩
  exact hf.elim (antisymm_at C h k) (fun f => (antisymm_at C k h f).symm)

/-- If multiplying on the left preserves a finite D-class, the entire
target of the right operand lies under the source of the left one. -/
theorem finite_comp {x y : S} (h : dc C (x*y) = dc C y)
    (hf : Finite {z : S // dc C z = dc C y}) : src C x * y = y := by
  let e := src C x
  let f := tgt C y
  have he : e*e=e := src_idem C _
  have hff : f*f=f := tgt_idem C _
  have fe : f*(e*f) = e*f := by rw [← mul_assoc,C.commute _ _ hff he,mul_assoc,hff]
  have ef : (e*f)*(e*f) = e*f := by rw [mul_assoc,fe,← mul_assoc,he]
  have h₁ : dc C (e*f) ≤ dc C f := dc_mul_right C _ _
  have h₂ : dc C f ≤ dc C (e*f) := by
    have eq : x*(e*f)*y = x*y := by
      unfold e f
      rw [← mul_assoc,mul_src,mul_assoc,tgt_mul]
    rw [show dc C f = dc C (x*y) from (dc_tgt C y).trans h.symm,← eq]
    exact le_trans (dc_mul_left C _ _) (dc_mul_right C _ _)
  have fin : Finite {z : S // dc C z = dc C f} := by unfold f; rwa [dc_tgt]
  have eq := finite_idem_eq C hff ef fe (antisymm_at C h₂ h₁ fin).symm fin
  calc
    _ = e * (f*y) := by unfold f; rw [tgt_mul]
    _ = y := by rw [← mul_assoc,← eq]; exact tgt_mul C _

end InverseCM
