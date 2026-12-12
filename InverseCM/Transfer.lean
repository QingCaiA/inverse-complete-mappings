import Mathlib.Data.Countable.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Monotone.Basic

/-!
# Simultaneous placement on countably many finite blocks

Requests enumerate both blocks to fill and required rows to use.
Each step adds at most two blocks, leaving all earlier choices unchanged.
A protected row is released once its block has been filled.
-/

namespace InverseCM

open Function Set

universe u

private structure Block {B R : Type u} (X : B → Type u)
    (T : (b : B) → R → X b → X b → Prop) where
  b : B
  f : X b → R
  p : Equiv.Perm (X b)
  inj : Injective f
  ok : ∀ y, T b (f y) y (p y)

section

variable {B R : Type u} {X : B → Type u} {T : (b : B) → R → X b → X b → Prop}

private def Safe (s : Set (Block X T)) : Prop :=
  ∀ U ∈ s, ∀ V ∈ s, (U.b = V.b ∨ ∃ y z, U.f y = V.f z) → U = V

private def rows (s : Set (Block X T)) : Set R := ⋃ U ∈ s, range U.f

private def Released (lock : B → R → Prop) (s : Set (Block X T)) : Prop :=
  ∀ r ∈ rows s, ∀ b, lock b r → b ∈ Block.b '' s

private theorem released_insert {lock : B → R → Prop} {s : Set (Block X T)}
    (hs : Released lock s) (U : Block X T)
    (h : ∀ y c, lock c (U.f y) → c = U.b ∨ c ∈ Block.b '' s) :
    Released lock (insert U s) := by
  intro r hr c hc
  obtain ⟨V,hV,y,rfl⟩ := mem_iUnion₂.mp hr
  have sub : Block.b '' s ⊆ Block.b '' insert U s := image_mono (subset_insert _ _)
  rcases mem_insert_iff.mp hV with rfl | hv
  · rcases h y c hc with rfl | hold
    · exact ⟨_,mem_insert _ _,rfl⟩
    · exact sub hold
  exact sub (hs _ (mem_biUnion hv ⟨y,rfl⟩) c hc)

private theorem safe_insert {s : Set (Block X T)} (hs : Safe s)
    (U : Block X T) (hb : U.b ∉ Block.b '' s) (hr : ∀ y, U.f y ∉ rows s) :
    Safe (insert U s) := by
  have sep (V : Block X T) (hV : V ∈ s) :
      ¬ (U.b = V.b ∨ ∃ y z, U.f y = V.f z) := by
    rintro (e | ⟨y, z, e⟩)
    · exact hb ⟨V, hV, e.symm⟩
    · exact hr y (mem_biUnion hV ⟨z, e.symm⟩)
  intro V hV W hW h
  rcases mem_insert_iff.mp hV with rfl | hv <;> rcases mem_insert_iff.mp hW with rfl | hw
  · rfl
  · exact (sep _ hw h).elim
  · apply (sep _ hv _).elim
    rcases h with e | ⟨y, z, e⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨z, y, e.symm⟩
  · exact hs V hv W hw h

private def Met (M : R → Prop) (s : Set (Block X T)) (q : Option (B ⊕ R)) : Prop :=
  q.elim True (Sum.elim (fun b => b ∈ Block.b '' s) (fun r => M r → r ∈ rows s))

end

/-- Place a permutation of the symbols on each block, respecting the table `T`.
The row used by each column must be globally unique, and each row marked
by `M` must occur. A row can be protected by at most one block. A request
for such a row first fills its protecting block, then uses another fresh
block only if the row is still missing. -/
theorem place {B R : Type u} [Countable B] [Countable R] (X : B → Type u)
    [∀ b, Finite (X b)] (M : R → Prop) (T : (b : B) → R → X b → X b → Prop)
    (lock : B → R → Prop) (unique : ∀ b c r, lock b r → lock c r → b = c)
    (fill : ∀ b (s : Set R), s.Finite → (∀ r ∈ s, ¬lock b r) →
      ∃ (f : X b → R) (p : Equiv.Perm (X b)),
        Injective f ∧ ∀ y, f y ∉ s ∧ T b (f y) y (p y) ∧ ∀ c, lock c (f y) → c = b)
    (absorb : ∀ r, M r → ∀ (s : Set R) (t : Set B), s.Finite → t.Finite → r ∉ s →
      ∃ b, b ∉ t ∧ ∃ (f : X b → R) (p : Equiv.Perm (X b)),
        Injective f ∧ (∀ y, f y ∉ s ∧ T b (f y) y (p y) ∧
          ∀ c, lock c (f y) → c = b ∨ f y = r) ∧ r ∈ range f) :
    ∃ (f : (b : B) → X b → R) (p : (b : B) → Equiv.Perm (X b)),
      Injective (fun w : Sigma X => f w.1 w.2) ∧
      (∀ b y, T b (f b y) y (p b y)) ∧ ∀ r, M r → ∃ b y, f b y = r := by
  classical
  let State := {s : Set (Block X T) // s.Finite ∧ Safe s ∧ Released lock s}
  have addBlock (b : B) (s : State) :
      ∃ t : State, s.val ⊆ t.val ∧ b ∈ Block.b '' t.val := by
    by_cases hb : b ∈ Block.b '' s.val
    · exact ⟨s,Subset.rfl,hb⟩
    have hs : (rows s.val).Finite := s.property.1.biUnion fun U _ => finite_range U.f
    obtain ⟨f,p,hi,h⟩ := fill b (rows s.val) hs
      (fun r hr hbr => hb (s.property.2.2 r hr b hbr))
    let U : Block X T := ⟨b,f,p,hi,fun y => (h y).2.1⟩
    exact ⟨⟨insert U s.val,s.property.1.insert _,
        safe_insert s.property.2.1 U hb (fun y => (h y).1),
        released_insert s.property.2.2 U (fun y c hc => .inl ((h y).2.2 c hc))⟩,
      subset_insert _ _,U,mem_insert _ _,rfl⟩
  have releaseRow (r : R) (s : State) :
      ∃ t : State, s.val ⊆ t.val ∧ ∀ c, lock c r → c ∈ Block.b '' t.val := by
    by_cases h : ∃ b, lock b r
    · obtain ⟨b,hb⟩ := h
      obtain ⟨t,ht,hbt⟩ := addBlock b s
      exact ⟨t,ht,fun c hc => (unique b c r hb hc) ▸ hbt⟩
    exact ⟨s,Subset.rfl,fun c hc => (h ⟨c,hc⟩).elim⟩
  have step (q : Option (B ⊕ R)) (s : State) :
      ∃ t : State, s.val ⊆ t.val ∧ Met M t.val q := by
    rcases q with _ | (b | r)
    · exact ⟨s,Subset.rfl,trivial⟩
    · exact addBlock b s
    · by_cases hm : M r
      swap
      · exact ⟨s,Subset.rfl,fun h => (hm h).elim⟩
      obtain ⟨t,hst,rel⟩ := releaseRow r s
      by_cases hr : r ∈ rows t.val
      · exact ⟨t,hst,fun _ => hr⟩
      have ht : (rows t.val).Finite := t.property.1.biUnion fun U _ => finite_range U.f
      obtain ⟨b, hb, f, p, hi, h, hf⟩ :=
        absorb r hm _ _ ht (t.property.1.image Block.b) hr
      let U : Block X T := ⟨b,f,p,hi,fun y => (h y).2.1⟩
      have ok : Released lock (insert U t.val) := by
        apply released_insert t.property.2.2
        intro y c hc
        rcases (h y).2.2 c hc with hcb | he
        · exact .inl hcb
        exact .inr (rel c (he ▸ (show lock c (f y) from hc)))
      exact ⟨⟨insert U t.val,t.property.1.insert _,
          safe_insert t.property.2.1 U hb (fun y => (h y).1),ok⟩,
        hst.trans (subset_insert _ _),fun _ => mem_biUnion (mem_insert U t.val) hf⟩
  choose next hnext using step
  obtain ⟨q, hq⟩ := exists_surjective_nat (Option (B ⊕ R))
  have init : Released lock (∅ : Set (Block X T)) := by
    intro r hr
    simp [rows] at hr
  let a : ℕ → State := Nat.rec ⟨∅,finite_empty,(by intro U hU; cases hU),init⟩
    (fun n s => next (q n) s)
  have mono : Monotone (fun n => (a n).val) :=
    monotone_nat_of_le_succ (fun n => (hnext (q n) (a n)).1)
  let s := ⋃ n, (a n).val
  have sub (n : ℕ) : (a n).val ⊆ s := subset_iUnion (fun n => (a n).val) n
  have hs : Safe s := by
    intro U hU V hV h
    obtain ⟨i, hi⟩ := mem_iUnion.mp hU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hV
    exact (a (max i j)).property.2.1 U (mono (le_max_left i j) hi)
      V (mono (le_max_right i j) hj) h
  have get (b : B) : ∃ (f : X b → R) (p : Equiv.Perm (X b)) (hi : Injective f)
      (h : ∀ y, T b (f y) y (p y)), (⟨b, f, p, hi, h⟩ : Block X T) ∈ s := by
    obtain ⟨n, hn⟩ := hq (some (.inl b))
    have h : Met M (a (n+1)).val (q n) := (hnext _ (a n)).2
    rw [hn] at h
    obtain ⟨⟨c, f, p, hi, ht⟩, hc, rfl⟩ := h
    exact ⟨f, p, hi, ht, sub (n+1) hc⟩
  choose f p hi ht hm using get
  let U (b : B) : Block X T := ⟨b, f b, p b, hi b, ht b⟩
  refine ⟨f, p, ?_, ht, ?_⟩
  · rintro ⟨b,y⟩ ⟨c,z⟩ e
    have eq : b = c :=
      congrArg Block.b (hs (U b) (hm b) (U c) (hm c) (.inr ⟨y, z, e⟩))
    subst c
    exact congrArg (Sigma.mk b) (hi b e)
  · intro r hr
    obtain ⟨n, hn⟩ := hq (some (.inr r))
    have h : Met M (a (n+1)).val (q n) := (hnext _ (a n)).2
    rw [hn] at h
    obtain ⟨V, hV, hv⟩ := mem_iUnion₂.mp (h hr)
    have eq := hs V (sub (n+1) hV) (U V.b) (hm V.b) (.inl rfl)
    refine ⟨V.b, ?_⟩
    change r ∈ range (U V.b).f
    rw [← eq]
    exact hv

end InverseCM
