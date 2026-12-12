import InverseCM.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace InverseCM
open Function Set
universe u
variable {E : Type u} [Preorder E] {G : E → Type u} [∀ e, One (G e)]

open Cardinal

structure Layout (T : Table G) where
  I : Type u
  onC : I → Set E
  small : ∀ i, (onC i).Countable
  chain : ∀ i a, a ∈ onC i → ∀ b, b ∈ onC i → a = b ∨ a < b ∨ b < a ∨ (Infinite (G a) ∧ Infinite (G b))
  capacity : ∀ e, Infinite (G e) → #{i // e ∈ onC i} ≤ #(G e)
  unique : ∀ {i j e}, Finite (G e) → e ∈ onC i → e ∈ onC j → i = j
  cover : ∀ e, Bad T e → ∃ i, e ∈ onC i
  up : ∀ i e, Finite (G e) → e ∈ onC i →
    (∃ d ∈ onC i, Infinite (G d) ∧ e < d) ∨ {d | d ∈ onC i ∧ Finite (G d) ∧ e < d}.Infinite
  down : ∀ i e, Finite (G e) → e ∈ onC i →
    (∃ d ∈ onC i, Infinite (G d) ∧ d < e) ∨ {d | d ∈ onC i ∧ Finite (G d) ∧ d < e}.Infinite

theorem layout_of_cover {T : Table G} (h : Cover T) : Nonempty (Layout T) := by
  classical
  obtain ⟨I,c,hc,step,hit⟩ := h
  let L (i : I) (n : ℤ) := (c (i,n)).e
  let C (i : I) := range (L i)
  have mono (i : I) : Monotone (L i) :=
    monotone_int_of_le_succ (fun n => rise_le (step i n))
  have single {i j : I} {n m : ℤ} (hf : Finite (G (L i n))) (eq : L i n = L j m) :
      (i,n) = (j,m) := by
    have hg : Finite (G (L j m)) := eq ▸ hf
    exact hc ((finite_point (c (i,n)) hf).trans
      ((congrArg (base G) eq).trans (finite_point (c (j,m)) hg).symm))
  refine ⟨⟨I,C,fun i => countable_range _,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro i _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
    by_cases eq : L i n = L i m
    · exact Or.inl eq
    by_cases hf : Finite (G (L i n)) ∨ Finite (G (L i m))
    · rcases le_total n m with h|h
      · exact .inr (.inl (T.strict (mono i h) eq hf))
      exact .inr (.inr (.inl (T.strict (mono i h) (Ne.symm eq) hf.symm)))
    exact .inr (.inr (.inr ⟨⟨fun f => hf (.inl f)⟩,⟨fun f => hf (.inr f)⟩⟩))
  · intro e inf
    let A := {i // e ∈ C i}
    choose k hk using fun i : A => (show ∃ n, L i.val n = e from i.property)
    have tag (i : A) : ∃ a : G e, ∃ z, ∃ ok, c (i.val,k i) = ⟨e,a,z,ok⟩ := by
      have p : (c (i.val,k i)).e = e := hk i
      generalize c (i.val,k i) = w at p ⊢
      obtain ⟨l,a,z,ok⟩ := w
      change l = e at p
      subst l
      exact ⟨a,z,ok,rfl⟩
    choose a z ok eq using tag
    have inj : Injective (fun i : A => (a i,z i)) := by
      intro i j h
      have he : c (i.val,k i) = c (j.val,k j) := by
        rw [eq,eq]
        obtain ⟨ha,hz⟩ := Prod.mk.inj h
        simp only [ha,hz]
      exact Subtype.ext (Prod.mk.inj (hc he)).1
    apply (mk_le_of_injective inj).trans
    simp only [mk_prod, lift_uzero, mk_int, lift_aleph0]
    exact (Cardinal.mul_eq_left (aleph0_le_mk (G e)) (aleph0_le_mk (G e)) aleph0_ne_zero).le
  · rintro i j e hf ⟨n,rfl⟩ ⟨m,hm⟩
    exact (Prod.mk.inj (single hf hm.symm)).1
  · intro e he
    obtain ⟨⟨i,n⟩,eq⟩ := hit e he
    exact ⟨i,n,congrArg Point.e eq⟩
  · rintro i e hf ⟨n,rfl⟩
    apply or_iff_not_imp_left.mpr
    intro no
    let f (m : ℕ) := L i (n + (m:ℤ) + 1)
    have lt (m : ℕ) : L i n < f m :=
      T.strict (mono i (by omega : n ≤ n + (m:ℤ) + 1)) (fun h => by
        have eq := (Prod.mk.inj (single hf h)).2
        omega) (.inl hf)
    have fin (m) : Finite (G (f m)) := by
      apply Classical.byContradiction
      intro nf
      exact no ⟨f m, ⟨_,rfl⟩, ⟨nf⟩, lt m⟩
    have inj : Injective f := by
      intro m k eq
      have h := (Prod.mk.inj (single (fin m) eq)).2
      omega
    exact (infinite_range_of_injective inj).mono (by
      rintro _ ⟨m,rfl⟩
      exact ⟨⟨_,rfl⟩,fin m,lt m⟩)
  · rintro i e hf ⟨n,rfl⟩
    apply or_iff_not_imp_left.mpr
    intro no
    let f (m : ℕ) := L i (n - (m:ℤ) - 1)
    have lt (m : ℕ) : f m < L i n :=
      T.strict (mono i (by omega : n - (m:ℤ) - 1 ≤ n)) (fun h => by
        have eq := (Prod.mk.inj (single hf h.symm)).2
        omega) (.inr hf)
    have fin (m) : Finite (G (f m)) := by
      apply Classical.byContradiction
      intro nf
      exact no ⟨f m, ⟨_,rfl⟩, ⟨nf⟩, lt m⟩
    have inj : Injective f := by
      intro m k eq
      have h := (Prod.mk.inj (single (fin m) eq)).2
      omega
    exact (infinite_range_of_injective inj).mono (by
      rintro _ ⟨m,rfl⟩
      exact ⟨⟨_,rfl⟩,fin m,lt m⟩)

end InverseCM
