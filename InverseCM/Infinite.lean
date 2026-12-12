import InverseCM.Reserve
import Mathlib.Algebra.Group.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Filling an infinite layer

The matching lemma below is reused from InfiniteCM/Bateman.lean, commit
31ae92f15a9f50e2100881b326443da220796659 of QingCaiA/infinite-complete-mappings.

The three summands in the set of requests correspond to the three
coordinates of a triple. A stage either repeats an earlier triple or
chooses a triple disjoint from all the earlier ones in every coordinate.
The well-order has the initial ordinal of the underlying cardinality,
so the forbidden values at *each* stage form a strictly smaller set.
-/

namespace InverseCM

open Cardinal Function Set

universe u

variable {α : Type u} [Infinite α]

private theorem fresh {ι : Type u} (hi : #ι < #α) (a b : ι → α)
    {g h : α → α} (hg : Injective g) (hh : Injective h) :
    ∃ t, ∀ i, g t ≠ a i ∧ h t ≠ b i := by
  classical
  let e : ι ⊕ ι → α := Sum.elim (invFun g ∘ a) (invFun h ∘ b)
  have small : #(ι ⊕ ι) < #α := by
    simpa only [mk_sum, lift_id] using Cardinal.add_lt_of_lt (aleph0_le_mk α) hi hi
  have hns : ¬ Surjective e := fun hs => not_le_of_gt small (mk_le_of_surjective hs)
  unfold Surjective at hns
  obtain ⟨t, ht⟩ := not_forall.mp hns
  refine ⟨t, fun i => ⟨fun eq => ht ⟨.inl i, ?_⟩, fun eq => ht ⟨.inr i, ?_⟩⟩⟩
  · change invFun g (a i) = t
    rw [← eq, leftInverse_invFun hg t]
  · change invFun h (b i) = t
    rw [← eq, leftInverse_invFun hh t]

private def covers (r : α ⊕ α ⊕ α) (p : α × α × α) : Prop :=
  Sum.elim (fun x => p.1 = x) (Sum.elim (fun y => p.2.1 = y) (fun z => p.2.2 = z)) r

private def apart (p q : α × α × α) : Prop :=
  p.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2

omit [Infinite α] in
private theorem reverse_pair {p q : α × α × α} (h : p = q ∨ apart p q) :
    q = p ∨ apart q p :=
  h.imp Eq.symm fun e => ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩

section

variable (R : α → α → α → Prop)
  (hx : ∀ x, ∃ g h : α → α, Injective g ∧ Injective h ∧ ∀ t, R x (g t) (h t))
  (hy : ∀ y, ∃ f h : α → α, Injective f ∧ Injective h ∧ ∀ t, R (f t) y (h t))
  (hz : ∀ z, ∃ f g : α → α, Injective f ∧ Injective g ∧ ∀ t, R (f t) (g t) z)

include hx hy hz

private theorem extend {ι : Type u} (hi : #ι < #α)
    (r : α ⊕ α ⊕ α) (old : ι → α × α × α) :
    ∃ p, covers r p ∧
      ((∃ i, p = old i) ∨ (R p.1 p.2.1 p.2.2 ∧ ∀ i, apart p (old i))) := by
  by_cases used : ∃ i, covers r (old i)
  · obtain ⟨i, h⟩ := used
    exact ⟨old i, h, Or.inl ⟨i, rfl⟩⟩
  rcases r with x | y | z
  · obtain ⟨g, h, hg, hh, hr⟩ := hx x
    obtain ⟨t, ht⟩ := fresh hi (fun i => (old i).2.1) (fun i => (old i).2.2) hg hh
    exact ⟨(x, g t, h t), rfl, Or.inr ⟨hr t, fun i =>
      ⟨fun eq => used ⟨i, eq.symm⟩, ht i⟩⟩⟩
  · obtain ⟨f, h, hf, hh, hr⟩ := hy y
    obtain ⟨t, ht⟩ := fresh hi (fun i => (old i).1) (fun i => (old i).2.2) hf hh
    exact ⟨(f t, y, h t), rfl, Or.inr ⟨hr t, fun i =>
      ⟨(ht i).1, fun eq => used ⟨i, eq.symm⟩, (ht i).2⟩⟩⟩
  · obtain ⟨f, g, hf, hg, hr⟩ := hz z
    obtain ⟨t, ht⟩ := fresh hi (fun i => (old i).1) (fun i => (old i).2.1) hf hg
    exact ⟨(f t, g t, z), rfl, Or.inr ⟨hr t, fun i =>
      ⟨(ht i).1, (ht i).2, fun eq => used ⟨i, eq.symm⟩⟩⟩⟩

/-- A perfect matching in a tripartite relation. Each point must lie in
an entire family of triples indexed by the underlying type, with no
repetitions in either of the remaining two coordinates. -/
theorem infinite_matching :
    ∃ f g : α → α, Bijective f ∧ Bijective g ∧ ∀ x, R x (f x) (g x) := by
  classical
  let I := (#α).ord.toType
  have size : #I = #(α ⊕ α ⊕ α) := by
    simp only [I, mk_ord_toType, mk_sum, lift_id, Cardinal.add_eq_self (aleph0_le_mk α)]
  obtain ⟨e⟩ := Cardinal.eq.mp size
  let step (i : I) (earlier : ∀ j : I, j < i → α × α × α) :=
    (extend R hx hy hz (mk_Iio_ord_toType i) (e i)
      (fun j => earlier j.val j.property)).choose
  let wf : WellFounded (fun i j : I => i < j) := wellFounded_lt
  let p := wf.fix (C := fun _ => α × α × α) step
  have stage (i : I) : covers (e i) (p i) ∧
      ((∃ j : Iio i, p i = p j.val) ∨
        (R (p i).1 (p i).2.1 (p i).2.2 ∧ ∀ j : Iio i, apart (p i) (p j.val))) := by
    have eq : p i = step i (fun j _ => p j) := wf.fix_eq step i
    rw [eq]
    exact (extend R hx hy hz (mk_Iio_ord_toType i) (e i) (fun j => p j.val)).choose_spec
  have good (i : I) : R (p i).1 (p i).2.1 (p i).2.2 ∧
      ∀ j, j < i → p i = p j ∨ apart (p i) (p j) := by
    induction i using wf.induction with
    | h i ih =>
      rcases (stage i).2 with ⟨⟨k, hk⟩, eq⟩ | ⟨hr, ha⟩
      · change p i = p k at eq
        rw [eq]
        refine ⟨(ih k hk).1, fun j hj => ?_⟩
        rcases lt_trichotomy j k with h | h | h
        · exact (ih k hk).2 j h
        · exact Or.inl (congrArg p h.symm)
        · exact reverse_pair ((ih j hj).2 k h)
      · exact ⟨hr, fun j hj => Or.inr (ha ⟨j, hj⟩)⟩
  have pair (i j : I) : p i = p j ∨ apart (p i) (p j) := by
    rcases lt_trichotomy j i with h | h | h
    · exact (good i).2 j h
    · exact Or.inl (congrArg p h.symm)
    · exact reverse_pair ((good j).2 i h)
  let row (x : α) := e.symm (.inl x)
  have rows (x : α) : (p (row x)).1 = x := by
    have h := (stage (row x)).1
    rw [show e (row x) = .inl x from e.apply_symm_apply _] at h
    exact h
  have fromRow (i : I) : p (row (p i).1) = p i :=
    (pair _ _).resolve_right fun h => h.1 (rows _)
  refine ⟨fun x => (p (row x)).2.1, fun x => (p (row x)).2.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x y eq
    have h := (pair (row x) (row y)).resolve_right fun h => h.2.1 eq
    exact (rows x).symm.trans ((congrArg Prod.fst h).trans (rows y))
  · intro y
    obtain ⟨i, hi⟩ := e.surjective (.inr (.inl y))
    have h := (stage i).1
    rw [hi] at h
    exact ⟨(p i).1, (congrArg (fun q : α × α × α => q.2.1) (fromRow i)).trans h⟩
  · intro x y eq
    have h := (pair (row x) (row y)).resolve_right fun h => h.2.2 eq
    exact (rows x).symm.trans ((congrArg Prod.fst h).trans (rows y))
  · intro z
    obtain ⟨i, hi⟩ := e.surjective (.inr (.inr z))
    have h := (stage i).1
    rw [hi] at h
    exact ⟨(p i).1, (congrArg (fun q : α × α × α => q.2.2) (fromRow i)).trans h⟩
  · intro x
    have h := (good (row x)).1
    rw [rows] at h
    exact h

end


variable {E : Type u} [Preorder E] {G : E → Type u}

/-- An infinite class accepts imports provided enough local rows remain. -/
theorem infinitePlacement (T : Table G) (e : E) [Infinite (G e)]
    (s : Set (Sigma G)) (upper : ∀ r ∈ s, e ≤ r.1)
    (size : #s ≤ #(G e))
    (keep : Rich T e {x | ⟨e,x⟩ ∈ s}) :
    ∃ (f : G e → Sigma G) (p : Equiv.Perm (G e)),
      Injective f ∧ range f = s ∧ ∀ y, T.mul (f y) ⟨e,y⟩ = ⟨e,p y⟩ := by
  classical
  obtain ⟨k,_,hk,_,hs⟩ := keep.1 (Classical.arbitrary _)
  let l (x : G e) : s := ⟨⟨e,k x⟩,(hs x).1⟩
  have hl : Injective l := fun _ _ h => hk (sigma_mk_injective (congrArg Subtype.val h))
  obtain ⟨a⟩ := Cardinal.eq.mp (le_antisymm (mk_le_of_injective hl) size)
  have index (f : G e → G e) (hf : Injective f) (h : ∀ i, (⟨e,f i⟩ : Sigma G) ∈ s) :
      ∃ b : G e → G e, Injective b ∧ ∀ i, (a (b i)).val = ⟨e,f i⟩ := by
    let j (i) : s := ⟨⟨e,f i⟩,h i⟩
    have hj : Injective j := fun _ _ eq => hf (sigma_mk_injective (congrArg Subtype.val eq))
    exact ⟨a.symm ∘ j,a.symm.injective.comp hj,fun i => congrArg Subtype.val (a.apply_symm_apply (j i))⟩
  let R (y r z : G e) := T.mul (a r).val ⟨e,y⟩ = ⟨e,z⟩
  have hy (y : G e) : ∃ f g : G e → G e, Injective f ∧ Injective g ∧
      ∀ t, R y (f t) (g t) := by
    obtain ⟨f,g,hf,hg,ok⟩ := keep.1 y
    obtain ⟨b,hb,be⟩ := index f hf fun i => (ok i).1
    exact ⟨b,g,hb,hg,fun i => by unfold R; rw [be]; exact (ok i).2⟩
  have hr (r : G e) : ∃ f g : G e → G e, Injective f ∧ Injective g ∧
      ∀ t, R (f t) r (g t) := T.row e inferInstance _ (upper _ (a r).property)
  have hz (z : G e) : ∃ f g : G e → G e, Injective f ∧ Injective g ∧
      ∀ t, R (f t) (g t) z := by
    obtain ⟨f,g,hf,hg,ok⟩ := keep.2 z
    obtain ⟨b,hb,be⟩ := index f hf fun i => (ok i).1
    exact ⟨g,b,hg,hb,fun i => by unfold R; rw [be]; exact (ok i).2⟩
  obtain ⟨f,g,hf,hg,h⟩ := infinite_matching R hy hr hz
  refine ⟨fun y => (a (f y)).val,Equiv.ofBijective g hg,
    Subtype.val_injective.comp (a.injective.comp hf.1),?_,h⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (a (f y)).property
  · intro hx
    obtain ⟨y,hy'⟩ := (a.surjective.comp hf.2) (⟨x,hx⟩ : s)
    exact ⟨y,congrArg Subtype.val hy'⟩

end InverseCM
