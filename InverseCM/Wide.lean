import InverseCM.Green
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Finite.Prod

/-!
# Full-size choices in an infinite D-class

The arrows with a given target have the size of their entire infinite
component. This gives independent choices for each of the three coordinates
in a multiplication table, even for a row from a higher class.
-/

namespace InverseCM

open Function Cardinal
universe u
variable {S : Type u} [Semigroup S] (C : Inverse S)

def Fibre (e : DClass C) := {x : S // dc C x = e}

private theorem fixed_target (e : DClass C) (hi : Infinite (Fibre C e))
    (d : S) (hd : d*d = d) (he : dc C d = e) :
    ∃ f : Fibre C e → S, Injective f ∧ ∀ t, tgt C (f t) = d := by
  let A := {x : S // tgt C x = d}
  -- Factor every x as a⁻¹ b with both targets d.
  have factor (x : Fibre C e) : ∃ p : A × A, back C p.1.val * p.2.val = x.val := by
    obtain ⟨a,ha,hs⟩ := bridge C (he.trans ((dc_tgt C x.val).trans x.property).symm)
    have ta := ha.trans (tgt_of_idem C hd)
    have sa := hs.trans (src_of_idem C (tgt_idem C x.val))
    refine ⟨(⟨a,ta⟩,⟨a*x.val,(tgt_comp C sa).trans ta⟩),?_⟩
    change back C a * (a*x.val) = x.val
    rw [← mul_assoc]
    change src C a * x.val = x.val
    rw [sa,tgt_mul]
  choose p hp using factor
  have inj : Injective p := by
    intro x y eq
    apply Subtype.ext
    rw [← hp x,eq,hp]
  haveI : Infinite A := by
    refine ⟨fun h => hi.not_finite ?_⟩
    exact Finite.of_injective p inj
  have size : #(Fibre C e) ≤ #A := by
    simpa only [mk_prod,lift_id,Cardinal.mul_eq_self (aleph0_le_mk A)]
      using mk_le_of_injective inj
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp size
  exact ⟨fun t => (j t).val,Subtype.val_injective.comp j.injective,fun t => (j t).property⟩

private theorem fixed_source (e : DClass C) (hi : Infinite (Fibre C e))
    (d : S) (hd : d*d = d) (he : dc C d = e) :
    ∃ f : Fibre C e → S, Injective f ∧ ∀ t, src C (f t) = d := by
  obtain ⟨f,hf,ht⟩ := fixed_target C e hi d hd he
  have inv : Injective (back C) := LeftInverse.injective (back_back C)
  exact ⟨back C ∘ f,inv.comp hf,fun t => (src_back C _).trans (ht t)⟩

theorem wide_row (e : DClass C) (hi : Infinite (Fibre C e))
    (x : S) (h : e ≤ dc C x) :
    ∃ f g : Fibre C e → Fibre C e, Injective f ∧ Injective g ∧
      ∀ t, x * (f t).val = (g t).val := by
  obtain ⟨d,hd,he,hle⟩ := below_src C h
  obtain ⟨f,hf,ht⟩ := fixed_target C e hi d hd he
  have home (t) : dc C (f t) = e :=
    (dc_tgt C _).symm.trans ((congrArg (dc C) (ht t)).trans he)
  have cancel (t) : back C x * (x*f t) = f t := by
    rw [← mul_assoc]
    change src C x * f t = f t
    have fix : d*f t = f t := by rw [← ht t,tgt_mul]
    calc
      _ = src C x * (d*f t) := by rw [fix]
      _ = f t := by rw [← mul_assoc,hle,fix]
  have closed (t) : dc C (x*f t) = e := by
    refine (dc_of_src C (y := f t) ?_).trans (home t)
    apply src_eq C (by rw [mul_assoc,mul_src])
    exact ⟨back C (f t) * back C x,by rw [mul_assoc,cancel]; rfl⟩
  refine ⟨fun t => ⟨f t,home t⟩,fun t => ⟨x*f t,closed t⟩,
    fun _ _ eq => hf (Subtype.mk.inj eq),?_,fun _ => rfl⟩
  intro a b eq
  have ab : x*f a = x*f b := Subtype.mk.inj eq
  exact hf ((cancel a).symm.trans ((congrArg (back C x * ·) ab).trans (cancel b)))

theorem wide_col (e : DClass C) (hi : Infinite (Fibre C e)) (y : Fibre C e) :
    ∃ f g : Fibre C e → Fibre C e, Injective f ∧ Injective g ∧
      ∀ t, (f t).val * y.val = (g t).val := by
  obtain ⟨f,hf,hs⟩ := fixed_source C e hi (tgt C y.val) (tgt_idem C _)
    ((dc_tgt C _).trans y.property)
  have home (t) : dc C (f t) = e :=
    (dc_src C _).symm.trans ((congrArg (dc C) (hs t)).trans ((dc_tgt C _).trans y.property))
  have closed (t) : dc C (f t * y.val) = e :=
    (dc_of_src C (src_comp C (hs t))).trans y.property
  have cancel (t) : f t * y.val * back C y.val = f t := by
    rw [mul_assoc]
    change f t * tgt C y.val = f t
    rw [← hs t,mul_src]
  refine ⟨fun t => ⟨f t,home t⟩,fun t => ⟨f t * y.val,closed t⟩,
    fun _ _ eq => hf (Subtype.mk.inj eq),?_,fun _ => rfl⟩
  intro a b eq
  have ab : f a * y.val = f b * y.val := Subtype.mk.inj eq
  exact hf ((cancel a).symm.trans ((congrArg (· * back C y.val) ab).trans (cancel b)))

theorem wide_sym (e : DClass C) (hi : Infinite (Fibre C e)) (z : Fibre C e) :
    ∃ f g : Fibre C e → Fibre C e, Injective f ∧ Injective g ∧
      ∀ t, (f t).val * (g t).val = z.val := by
  obtain ⟨f,hf,ht⟩ := fixed_target C e hi (tgt C z.val) (tgt_idem C _)
    ((dc_tgt C _).trans z.property)
  have home (t) : dc C (f t) = e := (dc_of_tgt C (ht t)).trans z.property
  have comp (t) : src C (back C (f t)) = tgt C z.val := (src_back C _).trans (ht t)
  have closed (t) : dc C (back C (f t) * z.val) = e :=
    (dc_of_src C (src_comp C (comp t))).trans z.property
  have cancel (t) : back C (f t) * z.val * back C z.val = back C (f t) := by
    rw [mul_assoc]
    change back C (f t) * tgt C z.val = back C (f t)
    rw [← comp t,mul_src]
  refine ⟨fun t => ⟨f t,home t⟩,fun t => ⟨back C (f t) * z.val,closed t⟩,
    fun _ _ eq => hf (Subtype.mk.inj eq),?_,?_⟩
  · intro a b eq
    have ab : back C (f a) * z.val = back C (f b) * z.val := Subtype.mk.inj eq
    have inv : Injective (back C) := LeftInverse.injective (back_back C)
    exact hf (inv ((cancel a).symm.trans ((congrArg (· * back C z.val) ab).trans (cancel b))))
  · intro t
    change f t * (back C (f t) * z.val) = z.val
    rw [← mul_assoc]
    change tgt C (f t) * z.val = z.val
    rw [ht,tgt_mul]

end InverseCM
