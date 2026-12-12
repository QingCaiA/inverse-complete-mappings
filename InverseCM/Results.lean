import InverseCM.Intrinsic
import InverseCM.Criterion

/-! The criterion on the original carrier. -/
namespace InverseCM
open Function Set
universe u
variable {S : Type u} [Semigroup S] (C : Inverse S)

def Marked (e : DClass C) : Prop := Bad (intrinsic C) e

theorem marked_iff (e : DClass C) :
    Marked C e ↔ Finite (Fibre C e) ∧
      ¬ ∃ f p : Equiv.Perm (Fibre C e), ∀ x, x.val * (f x).val = (p x).val := by
  simp only [Marked,Bad,Local,intrinsic_cell]

theorem inverse_necessary : HasCM (fun x y : S => x*y) → Cover (intrinsic C) :=
  fun h => necessary _ ((intrinsic_cm C).mp h)

/-- The extra finite check is used only in the reverse direction. -/
theorem inverse_iff (h : ∀ e, Marked C e → Flexible (cell (intrinsic C) e)) :
    HasCM (fun x y : S => x*y) ↔ Cover (intrinsic C) :=
  (intrinsic_cm C).trans (criterion _ h)

def Single (e : DClass C) : Prop :=
  ∀ x y : S, x*x=x → y*y=y → dc C x=e → dc C y=e → x=y

theorem single_pass (h : ∀ e, Marked C e → Single C e) : Pass (intrinsic C) := by
  intro e he
  apply single_flexible
  intro x y
  exact h e he _ _ (src_idem C _) (tgt_idem C _)
    ((dc_src C _).trans x.property) ((dc_tgt C _).trans y.property)

theorem single_bad_iff (h : ∀ e, Marked C e → Single C e) :
    HasCM (fun x y : S => x*y) ↔ Cover (intrinsic C) :=
  inverse_iff C (single_pass C h)

theorem central_single (h : ∀ e : S, e*e=e → ∀ x, e*x=x*e) (e : DClass C) :
    Single C e := by
  intro x y hx hy hxe hye
  obtain ⟨z,ht,hs⟩ := bridge C (hxe.trans hye.symm)
  have t := ht.trans (tgt_of_idem C hx)
  have s := hs.trans (src_of_idem C hy)
  have xz : x*z=z := by rw [← t,tgt_mul]
  have zy : z*y=z := by rw [← s,mul_src]
  have xy : x*y=y := by
    calc
      _ = x * (back C z * z) := by rw [← s]; rfl
      _ = y := by rw [← mul_assoc,h x hx,mul_assoc,xz]; exact s
  have yx : y*x=x := by
    calc
      _ = y * (z * back C z) := by rw [← t]; rfl
      _ = x := by rw [← mul_assoc,h y hy,zy]; exact t
  exact yx.symm.trans ((h y hy _).trans xy)

theorem no_marks (h : ∀ e, ¬ Marked C e) : HasCM (fun x y : S => x*y) := by
  apply (single_bad_iff C (fun e he => (h e he).elim)).mpr
  exact ⟨ULift.{u} Empty,fun p => p.1.down.elim,fun p => p.1.down.elim,
    fun i => i.down.elim,fun e he => (h e he).elim⟩

theorem all_infinite (h : ∀ e, Infinite (Fibre C e)) : HasCM (fun x y : S => x*y) :=
  no_marks C (fun e he => (h e).not_finite he.1)

theorem inverse_countable (h : Pass (intrinsic C)) (hc : {e | Marked C e}.Countable) :
    HasCM (fun x y : S => x*y) ↔ ∀ e, Marked C e → Through (Fibre C) e :=
  (intrinsic_cm C).trans (countable_bad _ h hc)

theorem inverse_finite [Finite (DClass C)] (h : Pass (intrinsic C)) :
    HasCM (fun x y : S => x*y) ↔ ∀ e, Marked C e →
      ∃ a b, Infinite (Fibre C a) ∧ Infinite (Fibre C b) ∧ a < e ∧ e < b :=
  (intrinsic_cm C).trans (finite_levels _ h)

end InverseCM
