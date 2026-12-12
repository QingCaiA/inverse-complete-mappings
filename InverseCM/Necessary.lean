import InverseCM.Basic
import InverseCM.Chains
import Mathlib.Data.Set.Finite.Lattice

/-!
# From complete mappings to a covering by chains

Two descending permutations come from reading a transversal by rows and
by columns. Finite levels touched by either permutation have both an
incoming and an outgoing crossing. To accommodate larger levels we keep
one vertical integer chain per element.
-/

namespace InverseCM
open Function Set
universe u
variable {E : Type u} [Preorder E] {G : E → Type u} [∀ e, One (G e)]

section Crossings

omit [Preorder E] [∀ e, One (G e)]

private def Leaves (p : Equiv.Perm (Sigma G)) (e : E) : Prop :=
  ∃ x, x.1 = e ∧ (p x).1 ≠ e

private theorem stays {p : Equiv.Perm (Sigma G)} {e : E}
    (h : ¬ Leaves p e) (x : Sigma G) (hx : x.1 = e) : (p x).1 = e :=
  by_contra fun k => h ⟨x,hx,k⟩

private theorem at_level {e : E} (x : Sigma G) (h : x.1 = e) :
    ∃ a : G e, x = ⟨e,a⟩ := by
  rcases x with ⟨d,a⟩
  change d = e at h
  subst d
  exact ⟨a,rfl⟩

/-- A crossing into a finite level forces a crossing out of it. -/
private theorem reverse_crossing {e : E} (he : Finite (G e))
    {p : Equiv.Perm (Sigma G)} (h : Leaves p e) : Leaves p.symm e := by
  by_contra hn
  let s := {x : Sigma G | x.1 = e}
  have hs : s.Finite := by
    apply (Set.finite_range (Sigma.mk e : G e → Sigma G)).subset
    intro x hx
    obtain ⟨a, ha⟩ := at_level x hx
    exact ⟨a,ha.symm⟩
  have maps : MapsTo p.symm s s := fun x hx => stays hn x hx
  have bij := (hs.injOn_iff_bijOn_of_mapsTo maps).mp p.symm.injective.injOn
  obtain ⟨x,hx,hpx⟩ := h
  obtain ⟨y,hy,eq⟩ := bij.surjOn hx
  rw [← eq, p.apply_symm_apply] at hpx
  exact hpx hy

end Crossings

omit [∀ e, One (G e)] in
private theorem level_solution (T : Table G)
    (F P Q : Equiv.Perm (Sigma G)) (hp : ∀ x, P x = T.mul x (F x))
    (hq : ∀ x, Q (F x) = P x) {e : E} (he : Finite (G e))
    (hn : ¬ Leaves P e) (hm : ¬ Leaves Q e) : Local (cell T e) := by
  have nq : ¬ Leaves Q.symm e := fun h => hm (reverse_crossing he h)
  have level (a : G e) : ∃ b : G e, F ⟨e,a⟩ = ⟨e,b⟩ := by
    apply at_level
    have h := stays nq (P ⟨e,a⟩) (stays hn _ rfl)
    rw [← hq, Q.symm_apply_apply] at h
    exact h
  choose f hf using level
  choose p pr using fun a : G e => at_level (P ⟨e,a⟩) (stays hn _ rfl)
  have im : Injective (Sigma.mk e : G e → Sigma G) := sigma_mk_injective
  have hf' : Injective f := fun a b h => im (F.injective
    ((hf a).trans ((congrArg (Sigma.mk e) h).trans (hf b).symm)))
  have hp' : Injective p := fun a b h => im (P.injective
    ((pr a).trans ((congrArg (Sigma.mk e) h).trans (pr b).symm)))
  refine ⟨Equiv.ofBijective f ⟨hf',Finite.injective_iff_surjective.mp hf'⟩,
    Equiv.ofBijective p ⟨hp',Finite.injective_iff_surjective.mp hp'⟩, fun a => ?_⟩
  change T.mul ⟨e,a⟩ ⟨e,f a⟩ = ⟨e,p a⟩
  rw [← hf, ← hp, pr]

section Ports

omit [Preorder E]

private noncomputable def mark (x : Sigma G) : Point G := by
  classical
  exact if h : Finite (G x.1) then base G x.1 else
    ⟨x.1,x.2,0,fun k => (h k).elim⟩

private theorem mark_level (x : Sigma G) : (mark x).e = x.1 := by
  unfold mark
  split <;> rfl

private noncomputable def label (p : Point G) : Sigma G := ⟨p.e,p.a⟩

private theorem mark_small (p : Point G) : Set.Countable {x | mark x = p} := by
  by_cases h : Finite (G p.e)
  · apply (Set.countable_range (Sigma.mk p.e : G p.e → Sigma G)).mono
    intro x hx
    have lvl := (mark_level x).symm.trans (congrArg Point.e hx)
    obtain ⟨a, ha⟩ := at_level x lvl
    exact ⟨a,ha.symm⟩
  · apply (Set.countable_singleton (label p)).mono
    intro x hx
    have lvl := (mark_level x).symm.trans (congrArg Point.e hx)
    have hn : ¬ Finite (G x.1) := by rwa [lvl]
    change mark x = p at hx
    change x = label p
    rw [← hx]
    unfold mark
    rw [dif_neg hn]
    rfl

private theorem label_small (p : Point G) :
    Set.Countable {q | label q = label p} := by
  apply Set.countable_of_injective_of_countable_image (f := Point.z) _
    ((Set.countable_univ : (Set.univ : Set ℤ).Countable).mono (Set.subset_univ _))
  rintro ⟨e,a,i,h⟩ he ⟨d,b,j,k⟩ hd hij
  have eq := (show label ⟨e,a,i,h⟩ = label p from he).trans
    (show label ⟨d,b,j,k⟩ = label p from hd).symm
  change (⟨e,a⟩ : Sigma G) = ⟨d,b⟩ at eq
  change i = j at hij
  cases eq
  subst j
  rfl

private def contacts (P : Equiv.Perm (Sigma G)) (p : Point G) :=
  (mark ∘ P) '' {x | mark x = p}

private def nbr (P Q : Equiv.Perm (Sigma G)) (p : Point G) :=
  {q | label q = label p} ∪ contacts P p ∪ contacts Q p

private theorem nbr_small (P Q : Equiv.Perm (Sigma G)) (p : Point G) :
    (nbr P Q p).Countable :=
  ((label_small p).union ((mark_small p).image _)).union ((mark_small p).image _)

private theorem contacts_rev {P : Equiv.Perm (Sigma G)} {p q : Point G}
    (h : q ∈ contacts P p) : p ∈ contacts P.symm q := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨P x,rfl,?_⟩
  change mark (P.symm (P x)) = p
  rw [P.symm_apply_apply]
  exact hx

private theorem small_fibers {P Q : Equiv.Perm (Sigma G)} {S : Set (Point G)} (f : S → S)
    (hf : ∀ x, (f x).val ∈ nbr P Q x.val) :
    ∀ y, Set.Countable {x | f x = y} := by
  intro y
  apply ((nbr_small P.symm Q.symm y.val).preimage
    (Subtype.val_injective : Injective (fun z : S => z.val))).mono
  intro x hx
  change f x = y at hx
  subst y
  rcases hf x with (h|h)|h
  · exact .inl (.inl (show label (f x).val = label x.val from h).symm)
  · exact .inl (.inr (contacts_rev h))
  · exact .inr (contacts_rev h)

private def active (P Q : Equiv.Perm (Sigma G)) : Set (Point G) :=
  {p | Finite (G p.e) → Leaves P p.e ∨ Leaves Q p.e}

private theorem active_rev {P Q : Equiv.Perm (Sigma G)} {p : Point G}
    (h : p ∈ active P Q) : p ∈ active P.symm Q.symm := by
  intro he
  exact (h he).imp (reverse_crossing he) (reverse_crossing he)

private theorem next_crossing {P Q : Equiv.Perm (Sigma G)}
    (p : Point G) (he : Finite (G p.e)) (h : p ∈ active P Q) :
    ∃ q ∈ active P Q, q ∈ nbr P Q p ∧ q.e ≠ p.e ∧
      ∃ x : Sigma G, x.1 = p.e ∧ ((P x).1 = q.e ∨ (Q x).1 = q.e) := by
  have go (x : Sigma G) (hx : x.1 = p.e) : mark x = p := by
    have eq := (mark_level x).trans hx
    exact (finite_point (mark x) (by rwa [eq])).trans
      ((congrArg (base G) eq).trans (finite_point p he).symm)
  have back (F : Equiv.Perm (Sigma G)) (x : Sigma G) (hx : x.1 = p.e)
      (hne : (F x).1 ≠ p.e) (hk : Finite (G (mark (F x)).e)) : Leaves F (mark (F x)).e := by
    apply reverse_crossing hk (p := F.symm)
    rw [mark_level]
    refine ⟨F x,rfl,?_⟩
    rw [F.symm_apply_apply,hx]
    exact hne.symm
  rcases h he with ⟨x,hx,hne⟩ | ⟨x,hx,hne⟩
  · exact ⟨mark (P x), fun hk => .inl (back P x hx hne hk),
      .inl (.inr ⟨x,go _ hx,rfl⟩), (mark_level _).trans_ne hne,
      x,hx,.inl (mark_level _).symm⟩
  · exact ⟨mark (Q x), fun hk => .inr (back Q x hx hne hk),
      .inr ⟨x,go _ hx,rfl⟩, (mark_level _).trans_ne hne,
      x,hx,.inr (mark_level _).symm⟩

end Ports

private theorem hops (T : Table G) (P Q : Equiv.Perm (Sigma G))
    (hp : ∀ x, (P x).1 ≤ x.1) (hq : ∀ x, (Q x).1 ≤ x.1)
    (x : active P Q) :
    (∃ y : active P Q, Rise x.val y.val ∧ y.val ∈ nbr P.symm Q.symm x.val) ∧
    (∃ y : active P Q, Rise y.val x.val ∧ y.val ∈ nbr P Q x.val) := by
  let p := x.val
  by_cases he : Finite (G p.e)
  · constructor
    · obtain ⟨q,hq',hm,ne,w,hw,h⟩ :=
        next_crossing p he (active_rev x.property)
      refine ⟨⟨q,active_rev hq'⟩, .inl (T.strict ?_ ne.symm (.inl he)), hm⟩
      change p.e ≤ q.e
      rcases h with h|h
      · have k := hp (P.symm w)
        rwa [P.apply_symm_apply,hw,h] at k
      · have k := hq (Q.symm w)
        rwa [Q.apply_symm_apply,hw,h] at k
    · obtain ⟨q,hq',hm,ne,w,hw,h⟩ := next_crossing p he x.property
      refine ⟨⟨q,hq'⟩, .inl (T.strict ?_ ne (.inr he)), hm⟩
      change q.e ≤ p.e
      rcases h with h|h
      · rw [← hw,← h]
        exact hp _
      · rw [← hw,← h]
        exact hq _
  · let y (z : ℤ) : active P Q :=
      ⟨⟨p.e,p.a,z,fun k => (he k).elim⟩,fun k => (he k).elim⟩
    exact ⟨⟨y (p.z+1), .inr ⟨rfl, show p.z < p.z+1 by omega⟩, .inl (.inl rfl)⟩,
      ⟨y (p.z-1), .inr ⟨rfl,show p.z-1 < p.z by omega⟩, .inl (.inl rfl)⟩⟩


/-- Every complete mapping yields disjoint two-sided chains through all
the bad finite levels of the expanded order. No cardinal bound is imposed. -/
theorem necessary (T : Table G) : HasCM T.mul → Cover T := by
  rintro ⟨f,hf,hg⟩
  let F := Equiv.ofBijective f hf
  let P := Equiv.ofBijective (fun x => T.mul x (f x)) hg
  let Q := F.symm.trans P
  have pq (x : Sigma G) : Q (F x) = P x := by
    unfold Q
    rw [Equiv.trans_apply, F.symm_apply_apply]
  have hp (x : Sigma G) : (P x).1 ≤ x.1 := T.left x (f x)
  have hq (y : Sigma G) : (Q y).1 ≤ y.1 := by
    obtain ⟨x,rfl⟩ := F.surjective y
    rw [pq]
    exact T.right x (f x)
  have bad (e : E) (h : Bad T e) : base G e ∈ active P Q := by
    intro he
    by_contra hn
    exact h.2 (level_solution T F P Q (fun _ => rfl) pq he
      (fun h => hn (.inl h)) (fun h => hn (.inr h)))
  choose u hu hu' using fun x => (hops T P Q hp hq x).1
  choose d hd hd' using fun x => (hops T P Q hp hq x).2
  let R (a b : active P Q) := Rise a.val b.val
  have irr (a : active P Q) : ¬ R a a := rise_irr _
  have tr {a b c : active P Q} : R a b → R b c → R a c := rise_trans
  have h := rising_perm R irr tr u d hu hd (small_fibers u hu') (small_fibers d hd')
  obtain ⟨ι,c,hc⟩ := (rising_perm_iff_chains R irr tr).mp h
  refine ⟨ι, fun z => (c z).val, Subtype.val_injective.comp c.injective, hc, ?_⟩
  intro e he
  obtain ⟨z,hz⟩ := c.surjective ⟨base G e,bad e he⟩
  exact ⟨z,congrArg Subtype.val hz⟩

end InverseCM
