import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

namespace InverseCM

universe u
open Set Filter

/-- Select compatible points over a chain of finite sets. Only downward
existence and composition of the relations are required. -/
theorem anchors {E : Type u} [Preorder E] (B : Set E) (X : E → Type u)
    [∀ b, Nonempty (X b)] (fin : ∀ b ∈ B, Finite (X b))
    (R : {a b : E} → X a → X b → Prop)
    (step : ∀ a ∈ B, ∀ b ∈ B, b < a → ∀ x : X a, ∃ y : X b, R x y)
    (tr : ∀ {a b c : E} {x : X a} {y : X b} {z : X c}, R x y → R y z → R x z)
    (chain : ∀ a ∈ B, ∀ b ∈ B, a = b ∨ a < b ∨ b < a) :
    ∃ d : ∀ a, X a, ∀ a ∈ B, ∀ b ∈ B, b < a → R (d a) (d b) := by
  classical
  -- On a finite subchain, remove the least point and extend down to it.
  have localChoice (s : Finset E) (sub : ∀ b ∈ s, b ∈ B) :
      ∃ d : ∀ a, X a, ∀ a ∈ s, ∀ b ∈ s, b < a → R (d a) (d b) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases h : s.Nonempty
      · obtain ⟨m,hm,least⟩ := s.exists_minimal h
        let t := s.erase m
        have inc : t ⊆ s := Finset.erase_subset _ _
        obtain ⟨d,hd⟩ := ih t (Finset.erase_ssubset hm) (fun b hb => sub b (inc hb))
        have low (a) (ha : a ∈ t) : m < a := by
          rcases chain a (sub a (inc ha)) m (sub m hm) with eq|lt|gt
          · exact ((Finset.mem_erase.mp ha).1 eq).elim
          · exact (least a (inc ha) lt).elim
          exact gt
        have pick : ∃ y : X m, ∀ a ∈ t, R (d a) y := by
          by_cases k : t.Nonempty
          · obtain ⟨c,hc,minc⟩ := t.exists_minimal k
            obtain ⟨y,hy⟩ := step c (sub c (inc hc)) m (sub m hm) (low c hc) (d c)
            refine ⟨y,fun a ha => ?_⟩
            rcases chain a (sub a (inc ha)) c (sub c (inc hc)) with eq|lt|gt
            · subst a
              exact hy
            · exact (minc a ha lt).elim
            exact tr (hd a ha c hc gt) hy
          exact ⟨Classical.arbitrary _,fun a ha => (k ⟨a,ha⟩).elim⟩
        obtain ⟨y,hy⟩ := pick
        refine ⟨Function.update d m y,fun a ha b hb lt => ?_⟩
        have ne : a ≠ m := fun eq => least b hb (eq ▸ lt)
        have mem : a ∈ t := Finset.mem_erase.mpr ⟨ne,ha⟩
        rw [Function.update_of_ne ne]
        by_cases eq : b = m
        · subst b
          rw [Function.update_self]
          exact hy a mem
        rw [Function.update_of_ne eq]
        exact hd a mem b (Finset.mem_erase.mpr ⟨eq,hb⟩) lt
      exact ⟨fun _ => Classical.arbitrary _,fun a ha => (h ⟨a,ha⟩).elim⟩
  -- A common ultrafilter on the finite subsets makes each coordinate
  -- eventually constant and keeps each required pair simultaneously.
  choose f hf using fun s : Finset E =>
    localChoice (s.filter (· ∈ B)) (fun _ h => (Finset.mem_filter.mp h).2)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset E))
  have present (b) (hb : b ∈ B) :
      ∀ᶠ s in (U : Filter (Finset E)), b ∈ s.filter (· ∈ B) := by
    apply Eventually.filter_mono hU
    exact (eventually_ge_atTop ({b} : Finset E)).mono fun _ h =>
      Finset.mem_filter.mpr ⟨h (Finset.mem_singleton_self _),hb⟩
  have stable (b : E) : ∃ x : X b, b ∈ B → ∀ᶠ s in U, f s b = x := by
    by_cases h : b ∈ B
    · haveI := fin b h
      obtain ⟨x,hx⟩ := (Ultrafilter.eventually_exists_iff
        (f := U) (P := fun x s => f s b = x)).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary _,fun hb => (h hb).elim⟩
  choose d hd using stable
  refine ⟨d,fun a ha b hb lt => ?_⟩
  obtain ⟨s,sa,sb,ea,eb⟩ :=
    ((present a ha).and ((present b hb).and ((hd a ha).and (hd b hb)))).exists
  rw [← ea,← eb]
  exact hf s a sa b sb lt

end InverseCM
