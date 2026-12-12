import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Basic

/-!
# Strict chains and countable components

Finite matchings extend in either coordinate. Alternating the
requests in a countable enumeration gives a permutation moving up at
every point. At larger cardinalities we first work in countable pieces
closed under the supplied upward and downward steps.
-/

namespace InverseCM
open Set Function
universe u
variable {α : Type u}

private theorem freshAbove (R : α → α → Prop) (irr : ∀ a, ¬ R a a)
    (tr : ∀ {a b c}, R a b → R b c → R a c) (up : ∀ a, ∃ b, R a b)
    {s : Set α} (hs : s.Finite) : ∀ x, ∃ y, R x y ∧ y ∉ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro x
    obtain ⟨y, hy⟩ := up x
    exact ⟨y, hy, fun h => h⟩
  | @insert a s _ _ ih =>
    intro x
    by_cases h : R x a
    · obtain ⟨y, hy, hn⟩ := ih a
      refine ⟨y, tr h hy, fun hm => ?_⟩
      rcases Set.mem_insert_iff.mp hm with rfl | h'
      · exact irr _ hy
      · exact hn h'
    · obtain ⟨y, hy, hn⟩ := ih x
      refine ⟨y, hy, fun hm => ?_⟩
      rcases Set.mem_insert_iff.mp hm with rfl | h'
      · exact h hy
      · exact hn h'

private abbrev Stage (R : α → α → Prop) :=
  {s : Set (α × α) // s.Finite ∧ (∀ p ∈ s, R p.1 p.2) ∧
    (∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 ↔ p.2 = q.2)}

private def Request (r : α ⊕ α) (s : Set (α × α)) : Prop :=
  Sum.elim (fun x => ∃ y, (x,y) ∈ s) (fun y => ∃ x, (x,y) ∈ s) r

private theorem extendStage (R : α → α → Prop) (irr : ∀ a, ¬ R a a)
    (tr : ∀ {a b c}, R a b → R b c → R a c)
    (up : ∀ a, ∃ b, R a b) (down : ∀ a, ∃ b, R b a)
    (s : Stage R) (r : α ⊕ α) :
    ∃ t : Stage R, s.val ⊆ t.val ∧ Request r t.val := by
  by_cases done : Request r s.val
  · exact ⟨s, Subset.rfl, done⟩
  have fresh : ∃ x y, R x y ∧ x ∉ Prod.fst '' s.val ∧ y ∉ Prod.snd '' s.val ∧
      Request r (insert (x,y) s.val) := by
    cases r with
    | inl x =>
      obtain ⟨y, hxy, hy⟩ := freshAbove R irr tr up (s.property.1.image Prod.snd) x
      refine ⟨x, y, hxy, ?_, hy, y, Set.mem_insert _ _⟩
      rintro ⟨⟨a,b⟩, hab, rfl⟩
      exact done ⟨b, hab⟩
    | inr y =>
      obtain ⟨x, hxy, hx⟩ := freshAbove (fun a b => R b a) irr
        (fun h k => tr k h) down (s.property.1.image Prod.fst) y
      refine ⟨x, y, hxy, hx, ?_, x, Set.mem_insert _ _⟩
      rintro ⟨⟨a,b⟩, hab, rfl⟩
      exact done ⟨a, hab⟩
  obtain ⟨x, y, hxy, hx, hy, hr⟩ := fresh
  refine ⟨⟨insert (x,y) s.val, s.property.1.insert _, ?_, ?_⟩, Set.subset_insert _ _, hr⟩
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · exact hxy
    · exact s.property.2.1 _ h
  · intro p hp q hq
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · rcases Set.mem_insert_iff.mp hq with rfl | k
      · exact iff_of_true rfl rfl
      · exact iff_of_false (fun e => hx ⟨q,k,e.symm⟩) (fun e => hy ⟨q,k,e.symm⟩)
    · rcases Set.mem_insert_iff.mp hq with rfl | k
      · exact iff_of_false (fun e => hx ⟨p,h,e⟩) (fun e => hy ⟨p,h,e⟩)
      · exact s.property.2.2 _ h _ k

/-- A countable strict order without endpoints admits an upward permutation. -/
theorem countable_rising_perm [Countable α] (R : α → α → Prop)
    (irr : ∀ a, ¬ R a a) (tr : ∀ {a b c}, R a b → R b c → R a c)
    (up : ∀ a, ∃ b, R a b) (down : ∀ a, ∃ b, R b a) :
    ∃ p : Equiv.Perm α, ∀ a, R a (p a) := by
  classical
  cases isEmpty_or_nonempty α with
  | inl _ => exact ⟨Equiv.refl _, fun x => isEmptyElim x⟩
  | inr _ =>
    obtain ⟨e, he⟩ := exists_surjective_nat (α ⊕ α)
    let ext := extendStage R irr tr up down
    let start : Stage R := ⟨∅, finite_empty, fun _ h => False.elim h,
      fun _ h => False.elim h⟩
    let st : ℕ → Stage R := Nat.rec start (fun n s => (ext s (e n)).choose)
    have mono : Monotone (fun n => (st n).val) :=
      monotone_nat_of_le_succ (fun n => (ext (st n) (e n)).choose_spec.1)
    have hit (r : α ⊕ α) : ∃ n, Request r (st n).val := by
      obtain ⟨n, rfl⟩ := he r
      exact ⟨n+1, (ext (st n) (e n)).choose_spec.2⟩
    have rows (x : α) : ∃ y n, (x,y) ∈ (st n).val := by
      obtain ⟨n, y, h⟩ := hit (.inl x)
      exact ⟨y, n, h⟩
    choose f nf hf using rows
    have coh {x y a b : α} {n m : ℕ} (h : (x,y) ∈ (st n).val)
        (k : (a,b) ∈ (st m).val) : x = a ↔ y = b :=
      (st (max n m)).property.2.2 _ (mono (le_max_left n m) h) _ (mono (le_max_right n m) k)
    have bij : Bijective f := by
      refine ⟨fun x y h => (coh (hf x) (hf y)).mpr h, fun y => ?_⟩
      obtain ⟨n, x, h⟩ := hit (.inr y)
      exact ⟨x, (coh (hf x) h).mp rfl⟩
    exact ⟨Equiv.ofBijective f bij, fun x => (st (nf x)).property.2.1 _ (hf x)⟩


/-- Every component of the undirected graph of two countable-to-one maps is
countable. The partition is given by a single label function. -/
theorem countable_components (u d : α → α)
    (cu : ∀ b, Set.Countable {a | u a = b}) (cd : ∀ b, Set.Countable {a | d a = b}) :
    ∃ (ι : Type u) (c : α → ι), (∀ a, c (u a) = c a) ∧ (∀ a, c (d a) = c a) ∧
      ∀ i, Set.Countable {a | c a = i} := by
  let E (a b : α) := u a = b ∨ d a = b
  refine ⟨Quot E, Quot.mk E, fun a => (Quot.sound (show E a (u a) from .inl rfl)).symm,
    fun a => (Quot.sound (show E a (d a) from .inr rfl)).symm, ?_⟩
  intro i
  induction i using Quot.inductionOn with
  | _ x =>
    let near (y : α) := {u y} ∪ {d y} ∪ {a | u a = y} ∪ {a | d a = y}
    have small (y : α) : (near y).Countable :=
      (((countable_singleton _).union (countable_singleton _)).union (cu y)).union (cd y)
    let layer : ℕ → Set α := Nat.rec {x} (fun _ s => ⋃ y ∈ s, near y)
    let C := ⋃ n, layer n
    have size : C.Countable := by
      apply countable_iUnion
      intro n
      induction n with
      | zero => exact countable_singleton x
      | succ n ih => exact ih.biUnion (fun y _ => small y)
    have closed {a b : α} (ha : a ∈ C) (hb : b ∈ near a) : b ∈ C := by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨n+1, Set.mem_iUnion₂.mpr ⟨a, hn, hb⟩⟩
    have onEdge (a b : α) (e : E a b) : a ∈ C ↔ b ∈ C := by
      rcases e with rfl | rfl
      · exact ⟨fun ha => closed ha (by simp [near]), fun hb => closed hb (by simp [near])⟩
      · exact ⟨fun ha => closed ha (by simp [near]), fun hb => closed hb (by simp [near])⟩
    have onPath {a b : α} (e : Relation.EqvGen E a b) : a ∈ C ↔ b ∈ C := by
      induction e with
      | rel a b h => exact onEdge a b h
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h k => exact h.trans k
    apply size.mono
    intro y h
    exact (onPath (Quot.eqvGen_exact (show Quot.mk E y = Quot.mk E x from h))).mpr
      (Set.mem_iUnion.mpr ⟨0, rfl⟩)

/-- Countable-to-one upward and downward choices suffice at every cardinal. -/
theorem rising_perm (R : α → α → Prop) (irr : ∀ a, ¬ R a a)
    (tr : ∀ {a b c}, R a b → R b c → R a c)
    (u d : α → α) (hu : ∀ a, R a (u a)) (hd : ∀ a, R (d a) a)
    (cu : ∀ b, Set.Countable {a | u a = b}) (cd : ∀ b, Set.Countable {a | d a = b}) :
    ∃ p : Equiv.Perm α, ∀ a, R a (p a) := by
  obtain ⟨ι, c, uc, dc, hc⟩ := countable_components u d cu cd
  have localPerm (i : ι) : ∃ p : Equiv.Perm {a // c a = i}, ∀ a, R a.val (p a).val := by
    haveI : Countable {a // c a = i} := hc i
    exact countable_rising_perm (fun a b : {a // c a = i} => R a.val b.val)
      (fun a => irr _) (fun h k => tr h k)
      (fun a => ⟨⟨u a, (uc _).trans a.property⟩, hu _⟩)
      (fun a => ⟨⟨d a, (dc _).trans a.property⟩, hd _⟩)
  choose p hp using localPerm
  exact ⟨Equiv.ofFiberEquiv (f := c) (g := c) p, fun a => hp (c a) ⟨a,rfl⟩⟩

/-- A rising permutation encodes a partition into two-sided strict chains.
The indexing type and the equivalence witness disjointness and coverage. -/
theorem rising_perm_iff_chains (R : α → α → Prop) (irr : ∀ a, ¬ R a a)
    (tr : ∀ {a b c}, R a b → R b c → R a c) :
    (∃ p : Equiv.Perm α, ∀ a, R a (p a)) ↔
      ∃ (ι : Type u) (c : ι × ℤ ≃ α), ∀ i n, R (c (i,n)) (c (i,n+1)) := by
  constructor
  · rintro ⟨p,hp⟩
    let E (a b : α) := ∃ n : ℤ, (p ^ n) a = b
    have eqv : Equivalence E := by
      refine ⟨fun a => ⟨0, by simp⟩, ?_, ?_⟩
      · rintro a _ ⟨n,rfl⟩
        exact ⟨-n, by rw [← Equiv.Perm.mul_apply, ← zpow_add, show -n + n = 0 by omega]; simp⟩
      · rintro a _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
        exact ⟨m+n, by rw [zpow_add, Equiv.Perm.mul_apply]⟩
    let c (v : Quot E × ℤ) := (p ^ v.2) v.1.out
    have step (i : Quot E) (n : ℤ) : R (c (i,n)) (c (i,n+1)) := by
      change R ((p ^ n) i.out) ((p ^ (n+1)) i.out)
      rw [Int.add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact hp _
    have label (i : Quot E) (n : ℤ) : Quot.mk E (c (i,n)) = i :=
      (Quot.sound (show E i.out (c (i,n)) from ⟨n,rfl⟩)).symm.trans i.out_eq
    have distinct (i : Quot E) (n m : ℤ) (h : n < m) : c (i,n) ≠ c (i,m) := by
      haveI : IsTrans α R := ⟨fun _ _ _ h k => tr h k⟩
      have e := Int.rel_of_forall_rel_succ_of_lt R (f := fun j => c (i,j)) (step i) h
      intro eq
      change R (c (i,n)) (c (i,m)) at e
      rw [eq] at e
      exact irr _ e
    have bij : Bijective c := by
      constructor
      · rintro ⟨i,n⟩ ⟨j,m⟩ e
        have ij := (label i n).symm.trans ((congrArg (Quot.mk E) e).trans (label j m))
        subst j
        rcases lt_trichotomy n m with lt | rfl | lt
        · exact (distinct i n m lt e).elim
        · rfl
        · exact (distinct i m n lt e.symm).elim
      · intro a
        let i := Quot.mk E a
        obtain ⟨n, h⟩ := eqv.eqvGen_iff.mp (Quot.eqvGen_exact i.out_eq)
        exact ⟨(i,n),h⟩
    exact ⟨Quot E, Equiv.ofBijective c bij, step⟩
  · rintro ⟨ι,c,h⟩
    let shift : Equiv.Perm (ι × ℤ) :=
      ⟨fun v => (v.1,v.2+1), fun v => (v.1,v.2-1),
        fun v => by simp, fun v => by simp⟩
    refine ⟨c.symm.trans (shift.trans c), ?_⟩
    intro a
    obtain ⟨⟨i,n⟩,rfl⟩ := c.surjective a
    rw [Equiv.trans_apply, c.symm_apply_apply]
    exact h i n

/-- For countably many marked points it suffices to cover each point
individually. The other points of the chains may originally overlap. -/
theorem countable_cover_iff (R : α → α → Prop) (irr : ∀ a, ¬ R a a)
    (tr : ∀ {a b c}, R a b → R b c → R a c)
    (s : Set α) (hs : s.Countable) :
    (∃ t : Set α, s ⊆ t ∧ ∃ p : Equiv.Perm t, ∀ a, R a.val (p a).val) ↔
      ∀ x ∈ s, ∃ c : ℤ → α, x ∈ Set.range c ∧ ∀ n, R (c n) (c (n+1)) := by
  classical
  constructor
  · rintro ⟨t,st,h⟩ x hx
    obtain ⟨ι,c,hc⟩ := (rising_perm_iff_chains (fun a b : t => R a.val b.val)
      (fun _ => irr _) (fun h k => tr h k)).mp h
    obtain ⟨⟨i,n⟩,e⟩ := c.surjective ⟨x,st hx⟩
    exact ⟨fun m => (c (i,m)).val, ⟨n, congrArg Subtype.val e⟩, hc i⟩
  · intro h
    choose c hit step using fun x : s => h x.val x.property
    let t := ⋃ x : s, Set.range (c x)
    haveI : Countable s := hs
    haveI : Countable t := Set.countable_iUnion (fun x => Set.countable_range (c x))
    have mem (x : s) (n : ℤ) : c x n ∈ t :=
      Set.mem_iUnion.mpr ⟨x, n, rfl⟩
    refine ⟨t, fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, hit ⟨x,hx⟩⟩, ?_⟩
    apply countable_rising_perm (fun a b : t => R a.val b.val)
      (fun _ => irr _) (fun h k => tr h k)
    · rintro ⟨a,ha⟩
      obtain ⟨x,n,rfl⟩ := Set.mem_iUnion.mp ha
      exact ⟨⟨_,mem x (n+1)⟩, step x n⟩
    · rintro ⟨a,ha⟩
      obtain ⟨x,n,rfl⟩ := Set.mem_iUnion.mp ha
      have k := step x (n-1)
      rw [show n - 1 + 1 = n by omega] at k
      exact ⟨⟨_,mem x (n-1)⟩, k⟩

end InverseCM
