import InverseCM.Layout
import InverseCM.Reserve
import InverseCM.Anchor

namespace InverseCM
open Function Set
universe u
variable {E : Type u} [Preorder E] {G : E → Type u} [∀ e, One (G e)]

open Cardinal
variable (T : Table G) (L : Layout T)

omit [∀ e, One (G e)] in
/-- For a fixed source level, allocate disjoint countable subsets to the
chains through it. On a finite level we simply allocate the whole class. -/
private theorem distribute (e : E) :
    ∃ D : L.I → Set (G e),
      (∀ i, (D i).Countable) ∧
      (∀ i j x, e ∈ L.onC i → e ∈ L.onC j → x ∈ D i → x ∈ D j → i = j) ∧
      (Finite (G e) → ∀ i x, x ∈ D i) ∧
      (Infinite (G e) →
        Rich T e {x | ∀ i, x ∉ D i} ∧
        ∀ i, e ∈ L.onC i → ∀ b ∈ L.onC i, Finite (G b) → b < e →
          (D i).Infinite) := by
  classical
  by_cases fin : Finite (G e)
  · exact ⟨fun _ => univ,fun _ => countable_univ,fun _ _ _ h k _ _ => L.unique fin h k,
      fun _ _ _ => mem_univ _,fun inf => (inf.not_finite fin).elim⟩
  haveI inf : Infinite (G e) := ⟨fin⟩
  let J := {i // e ∈ L.onC i}
  let B (i : L.I) := {b | b ∈ L.onC i ∧ Finite (G b) ∧ b < e}
  haveI small (i : L.I) : Countable (B i) := (L.small i).mono (fun _ h => h.1)
  let A := Σ i : J, B i.val × ℕ
  have size : #A ≤ #(G e) := by
    unfold A
    rw [mk_sigma]
    apply (sum_le_sum _ (fun _ => #(G e)) (fun i => mk_le_aleph0.trans (aleph0_le_mk _))).trans
    rw [Cardinal.sum_const, lift_id, lift_id]
    exact (mul_le_mul' (L.capacity e inf) le_rfl).trans (Cardinal.mul_eq_self
      (aleph0_le_mk (G e))).le
  obtain ⟨k,hk,hkr⟩ := split_rows T e inf
  obtain ⟨emb⟩ := size
  let d : A → G e := k ∘ emb
  have hd : Injective d := hk.comp emb.injective
  let D (i : L.I) := {x | ∃ v : A, v.1.val = i ∧ d v = x}
  refine ⟨D,?_,?_,fun h => (fin h).elim,fun _ =>
    ⟨?_,?_⟩⟩
  · intro i
    by_cases hi : e ∈ L.onC i
    · apply (countable_range (fun w : B i × ℕ => d ⟨⟨i,hi⟩,w⟩)).mono
      rintro _ ⟨⟨⟨j,hj⟩,w⟩,rfl,rfl⟩
      exact ⟨w,rfl⟩
    · apply countable_empty.mono
      rintro _ ⟨v,rfl,_⟩
      exact (hi v.1.property).elim
  · rintro _ _ _ _ _ ⟨v,rfl,rfl⟩ ⟨w,rfl,eq⟩
    exact congrArg (fun a : A => a.1.val) (hd eq.symm)
  · apply rich_mono T hkr
    rintro x hx i ⟨v,_,eq⟩
    exact hx ⟨emb v,eq⟩
  · intro i hi b hb hf lt
    let j (n : ℕ) : A := ⟨⟨i,hi⟩,⟨b,hb,hf,lt⟩,n⟩
    have hj : Injective j := fun _ _ h => congrArg (fun v : A => v.2.2) h
    apply (infinite_range_of_injective (hd.comp hj)).mono
    rintro _ ⟨n,rfl⟩
    exact ⟨j n,rfl,rfl⟩

variable {T} in
def part (i : L.I) : Set E := {e | e ∈ L.onC i ∧ Finite (G e)}
variable {T} in
def escape (e : E) : Prop :=
  ∃ i, e ∈ L.onC i ∧ ∃ d ∈ L.onC i, Infinite (G d) ∧ d < e

theorem zones :
    ∃ A : L.I → Set (Sigma G), (∀ i, (A i).Countable) ∧
      (∀ i j x, x ∈ A i → x ∈ A j → i = j) ∧
      (∀ i (x : Sigma G), Finite (G x.1) → (x ∈ A i ↔ x.1 ∈ L.onC i)) ∧
      (∀ e, Infinite (G e) → Rich T e {x | ∀ i, ⟨e,x⟩ ∉ A i}) ∧
      ∀ i, ∃ d : ∀ e, G e, ∀ b ∈ part L i,
        {x : Sigma G | x ∈ A i ∧ b < x.1 ∧ (Finite (G x.1) → x.2 = d x.1) ∧ T.res x.2 (d b)}.Infinite := by
  classical
  choose D sm dis allD rest using distribute T L
  let A (i : L.I) := {x : Sigma G | x.1 ∈ L.onC i ∧ x.2 ∈ D x.1 i}
  refine ⟨A,?_,fun i j x h k => dis _ i j _ h.1 k.1 h.2 k.2,
    fun i x hf => ⟨fun h => h.1,fun h => ⟨h,allD _ hf i _⟩⟩,?_,?_⟩
  · intro i
    have hc : (⋃ e ∈ L.onC i, (Sigma.mk e : G e → Sigma G) '' D e i).Countable :=
      (L.small i).biUnion (fun e _ => (sm e i).image _)
    apply hc.mono
    intro x h
    exact mem_iUnion₂.mpr ⟨x.1,h.1,x.2,h.2,rfl⟩
  · intro e he
    exact rich_mono T (rest e he).1 (fun _ h i hx => h i hx.2)
  · intro i
    haveI : ∀ e, Nonempty (G e) := fun e => ⟨1⟩
    obtain ⟨f,hf⟩ := anchors (part L i) G (fun _ h => h.2) T.res
      (fun _ _ _ _ lt => T.step lt) (fun h k => T.trans h k) (by
        intro a ha b hb
        rcases L.chain i a ha.1 b hb.1 with h|h|h|h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        exact (h.1.not_finite ha.2).elim)
    let High (b : E) := ∃ e ∈ L.onC i, Infinite (G e) ∧ b < e
    have donors (b) (hb : b ∈ part L i) (hh : High b) :
        ∃ v : G b, {x : Sigma G | x ∈ A i ∧ b < x.1 ∧ Infinite (G x.1) ∧ T.res x.2 v}.Infinite := by
      obtain ⟨e,he,hi,lt⟩ := hh
      have s := (rest e hi).2 i he b hb.1 hb.2 lt
      haveI := hb.2
      by_contra hn
      have all : ∀ v : G b, {x : Sigma G | x ∈ A i ∧ b < x.1 ∧ Infinite (G x.1) ∧
          T.res x.2 v}.Finite := fun v => by_contra fun h => hn ⟨v,h⟩
      apply s.image (f := Sigma.mk e) sigma_mk_injective.injOn
      apply (Set.finite_iUnion all).subset
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨v,hv⟩ := T.step lt x
      exact mem_iUnion.mpr ⟨v,⟨he,hx⟩,lt,hi,hv⟩
    let d (b : E) : G b := if h : b ∈ part L i ∧ High b then
      (donors b h.1 h.2).choose else f b
    refine ⟨d,fun b hb => ?_⟩
    by_cases hi : High b
    · apply (donors b hb hi).choose_spec.mono
      intro x hx
      refine ⟨hx.1,hx.2.1,fun k => (hx.2.2.1.not_finite k).elim,?_⟩
      rw [show d b = _ from dif_pos (And.intro hb hi)]
      exact hx.2.2.2
    have h := (L.up i b hb.2 hb.1).resolve_left hi
    let g (e : E) : Sigma G := ⟨e,d e⟩
    have inj : Injective g := fun _ _ eq => congrArg Sigma.fst eq
    apply (h.image inj.injOn).mono
    rintro _ ⟨e,⟨he,fe,lt⟩,rfl⟩
    refine ⟨⟨he,allD _ fe _ _⟩,lt,fun _ => rfl,?_⟩
    have hn : ¬ High e := fun ⟨w,hw,wi,ew⟩ => hi ⟨w,hw,wi,lt_trans lt ew⟩
    change T.res (d e) (d b)
    simp only [d,hn,hi,and_false,dif_neg,not_false_eq_true]
    exact hf e ⟨he,fe⟩ b hb lt

end InverseCM
