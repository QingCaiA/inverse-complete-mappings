import InverseCM.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# A simultaneous reserve for every column and symbol

Adapt the ordinal recursion of CliffordCM/Reserve.lean. Each request now
has an arbitrary full-sized supply given by the image of an injection.
-/

namespace InverseCM
open Cardinal Function Set
universe u

private theorem refine_images {X I : Type u} [Infinite X] (size : #I = #X)
    (F : I → X → X) (inj : ∀ i, Injective (F i)) :
    ∃ k : X → X, Injective k ∧ ∀ i, ∃ g : X → X,
      Injective g ∧ ∀ x, F i (g x) ∉ range k := by
  classical
  let D : (I × X) ⊕ X → X → X := Sum.elim (fun p => F p.1) (fun _ => id)
  have uni (q) : Injective (D q) := by
    rcases q with p | x
    · exact inj p.1
    exact injective_id
  have fresh (q) {A : Type u} (ha : #A < #X) (old : A → X) :
      ∃ x : X, x ∈ range (D q) ∧ ∀ i, x ≠ old i := by
    have small : ¬ Surjective (invFun (D q) ∘ old) :=
      fun h => (not_le_of_gt ha) (mk_le_of_surjective h)
    obtain ⟨x,hx⟩ := not_forall.mp small
    refine ⟨D q x,⟨x,rfl⟩,fun i h => hx ⟨i,?_⟩⟩
    rw [comp_apply,← h,leftInverse_invFun (uni q) x]
  let J := (#X).ord.toType
  have eq : #J = #((I × X) ⊕ X) := by
    simp only [J,mk_ord_toType,mk_sum,mk_prod,lift_id,size,
      Cardinal.mul_eq_self (aleph0_le_mk X),Cardinal.add_eq_self (aleph0_le_mk X)]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let step (j : J) (earlier : ∀ l : J, l < j → X) :=
    (fresh (e j) (mk_Iio_ord_toType j) (fun l => earlier l.val l.property)).choose
  let wf : WellFounded (fun i j : J => i < j) := wellFounded_lt
  let a := wf.fix (C := fun _ => X) step
  have issued (j : J) : a j ∈ range (D (e j)) ∧ ∀ l : Iio j, a j ≠ a l.val := by
    have hj : a j = step j (fun l _ => a l) := wf.fix_eq step j
    rw [hj]
    exact (fresh (e j) (mk_Iio_ord_toType j) (fun l => a l.val)).choose_spec
  have ha : Injective a := by
    intro i j he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact ((issued j).2 ⟨i,hlt⟩ he.symm).elim
    · exact heq
    · exact ((issued i).2 ⟨j,hgt⟩ he).elim
  let f := a ∘ e.symm
  have hf : Injective f := ha.comp e.symm.injective
  refine ⟨f ∘ Sum.inr,hf.comp Sum.inr_injective,fun i => ?_⟩
  have outside (t : X) : ∃ x, F i x = f (.inl (i,t)) := by
    have h := (issued (e.symm (.inl (i,t)))).1
    rw [e.apply_symm_apply] at h
    exact h
  choose g hg using outside
  refine ⟨g,?_,?_⟩
  · intro x y h
    have axy := (hg x).symm.trans ((congrArg (F i) h).trans (hg y))
    exact congrArg Prod.snd (Sum.inl.inj (hf axy))
  · rintro x ⟨y,eq⟩
    rw [hg] at eq
    cases hf eq

variable {E : Type u} [Preorder E] {G : E → Type u} (T : Table G)

def Rich (e : E) (s : Set (G e)) : Prop :=
  (∀ y : G e, ∃ f g : G e → G e, Injective f ∧ Injective g ∧
    ∀ t, f t ∈ s ∧ cell T e (f t) y (g t)) ∧
  (∀ z : G e, ∃ f g : G e → G e, Injective f ∧ Injective g ∧
    ∀ t, f t ∈ s ∧ cell T e (f t) (g t) z)

theorem rich_mono {e : E} {s t : Set (G e)} (h : Rich T e s) (sub : s ⊆ t) :
    Rich T e t := by
  constructor
  · intro y
    obtain ⟨f,g,hf,hg,r⟩ := h.1 y
    exact ⟨f,g,hf,hg,fun x => ⟨sub (r x).1,(r x).2⟩⟩
  · intro z
    obtain ⟨f,g,hf,hg,r⟩ := h.2 z
    exact ⟨f,g,hf,hg,fun x => ⟨sub (r x).1,(r x).2⟩⟩

theorem split_rows (e : E) (he : Infinite (G e)) :
    ∃ k : G e → G e, Injective k ∧ Rich T e (range k)ᶜ := by
  choose f g hf hg c using T.col e he
  choose p q hp hq d using T.sym e he
  have size : #(G e ⊕ G e) = #(G e) := by
    rw [mk_sum,lift_id,Cardinal.add_eq_self (aleph0_le_mk _)]
  have inj (i : G e ⊕ G e) : Injective (Sum.elim f p i) := by
    rcases i with y|z
    · exact hf y
    exact hp z
  obtain ⟨k,hk,h⟩ := refine_images size (Sum.elim f p) inj
  refine ⟨k,hk,?_,?_⟩
  · intro y
    obtain ⟨r,hr,out⟩ := h (.inl y)
    exact ⟨f y ∘ r,g y ∘ r,(hf y).comp hr,(hg y).comp hr,fun x => ⟨out x,c y (r x)⟩⟩
  · intro z
    obtain ⟨r,hr,out⟩ := h (.inr z)
    exact ⟨p z ∘ r,q z ∘ r,(hp z).comp hr,(hq z).comp hr,fun x => ⟨out x,d z (r x)⟩⟩

end InverseCM
