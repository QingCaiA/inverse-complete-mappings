import InverseCM.Donors
import InverseCM.Finite
import InverseCM.Infinite

namespace InverseCM
open Function Set
universe u
variable {E : Type u} [Preorder E] {G : E → Type u} [∀ e, One (G e)]

open Cardinal
variable (T : Table G) (L : Layout T)

/-- Column-indexed description of a solved layer using exactly the rows s. -/
def Sol (e : E) (s : Set (Sigma G)) : Prop :=
  ∃ (f : G e → Sigma G) (p : Equiv.Perm (G e)),
    Injective f ∧ range f = s ∧ ∀ y, T.mul (f y) ⟨e,y⟩ = ⟨e,p y⟩

def Home (G : E → Type u) (e : E) : Set (Sigma G) := {x | x.1 = e}

omit [∀ e, One (G e)] in
private theorem homeSol (e : E) (h : Local (cell T e)) :
    Sol T e (Home G e) := by
  obtain ⟨a,b,hg⟩ := h
  refine ⟨fun y => ⟨e,a.symm y⟩,a.symm.trans b,
    sigma_mk_injective.comp a.symm.injective,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      rfl
    · obtain ⟨d,v⟩ := x
      intro eq
      change d = e at eq
      subst d
      exact ⟨a v,congrArg (Sigma.mk e) (a.symm_apply_apply v)⟩
  · intro y
    simpa only [cell,Equiv.apply_symm_apply] using hg (a.symm y)

variable (flex : ∀ e, Finite (G e) → Flexible (cell T e))
include flex in
private theorem smallSolution :
    ∃ S : E → Set (Sigma G),
      (∀ e, Finite (G e) → Sol T e (S e)) ∧
      (∀ e d x, x ∈ S e → x ∈ S d → e = d) ∧
      (∀ e x, x ∈ S e → Finite (G e)) ∧
      (∀ x : Sigma G, Finite (G x.1) → (¬ ∃ e, x ∈ S e) → escape L x.1) ∧
      ∀ e, Infinite (G e) → Rich T e {x | ∀ b, ⟨e,x⟩ ∉ S b} := by
  classical
  obtain ⟨A,ca,dis,inside,keep,supply⟩ := zones T L
  choose d hd using supply
  let M (r : Sigma G) := Finite (G r.1) ∧ ¬ escape L r.1
  have low (i) (r) (hr : r ∈ A i) (hm : M r) : {b | b ∈ part L i ∧ b < r.1}.Infinite := by
    have h := (inside i r hm.1).mp hr
    rcases L.down i r.1 hm.1 h with k | k
    · exact (hm.2 ⟨i,h,k⟩).elim
    exact k.mono fun _ m => ⟨⟨m.1,m.2.1⟩,m.2.2⟩
  choose f p inj ok used using fun i => finitePlacement T (part L i) (A i) M
    ((L.small i).mono fun _ h => h.1) (ca i) (fun _ h => h.2)
    (fun x h => (inside i x h.2).mpr h.1) (fun _ h => flex _ h.2) (d i) (hd i) (low i)
  let chain (e : E) := ∃ i, e ∈ L.onC i
  let S (e : E) : Set (Sigma G) := if hf : Finite (G e) then
    if h : chain e then range (f h.choose ⟨e,h.choose_spec,hf⟩) else Home G e
    else ∅
  have row (e) (hf : Finite (G e)) (i) (he : e ∈ L.onC i) :
      S e = range (f i ⟨e,he,hf⟩) := by
    have h : chain e := ⟨i,he⟩
    unfold S
    rw [dif_pos hf,dif_pos h]
    have eq := L.unique hf h.choose_spec he
    subst i
    rfl
  have off (e) (hf : Finite (G e)) (h : ¬chain e) : S e = Home G e := by
    unfold S
    rw [dif_pos hf,dif_neg h]
  have fin (e x) (h : x ∈ S e) : Finite (G e) := by
    by_contra hn
    simp [S,hn] at h
  have zone (e x) (hx : x ∈ S e) (i) (h : e ∈ L.onC i) : x ∈ A i := by
    have hf := fin e x hx
    rw [row e hf i h] at hx
    obtain ⟨y,eq⟩ := hx
    exact eq ▸ (ok i ⟨e,h,hf⟩ y).1
  have no (e x) (hx : x ∈ S e) (h : ¬chain e) : x.1 = e := by
    rwa [off e (fin e x hx) h] at hx
  have apart (e d x) (hx : x ∈ S e) (hy : x ∈ S d) (h : ¬ chain e) (k : chain d) : False := by
    have eq := no e x hx h
    obtain ⟨i,hi⟩ := k
    have hf : Finite (G x.1) := eq.symm ▸ fin e x hx
    have m := (inside i x hf).mp (zone d x hy i hi)
    rw [eq] at m
    exact h ⟨i,m⟩
  refine ⟨S,?_,?_,fin,?_,?_⟩
  · intro e hf
    by_cases h : chain e
    · obtain ⟨i,hi⟩ := h
      let b : part L i := ⟨e,hi,hf⟩
      refine ⟨f i b,p i b,?_,(row e hf i hi).symm,fun y => (ok i b y).2⟩
      exact fun y z eq => eq_of_heq (Sigma.mk.inj (inj i (a₁ := ⟨b,y⟩) (a₂ := ⟨b,z⟩) eq)).2
    rw [off e hf h]
    exact homeSol T e (Classical.byContradiction fun hn => h (L.cover e ⟨hf,hn⟩))
  · intro e d x hx hy
    by_cases h : chain e <;> by_cases k : chain d
    · obtain ⟨i,hi⟩ := h
      obtain ⟨j,hj⟩ := k
      have eq := dis i j x (zone e x hx i hi) (zone d x hy j hj)
      subst j
      have fe := fin e _ hx
      have fd := fin d _ hy
      rw [row e (fin _ _ hx) i hi] at hx
      rw [row d (fin _ _ hy) i hj] at hy
      obtain ⟨y,hy'⟩ := hx
      obtain ⟨z,hz'⟩ := hy
      have a := inj i (a₁ := ⟨⟨e,hi,fe⟩,y⟩)
        (a₂ := ⟨⟨d,hj,fd⟩,z⟩) (hy'.trans hz'.symm)
      exact congrArg (fun w => w.1.val) a
    · exact (apart d e x hy hx k h).elim
    · exact (apart e d x hx hy h k).elim
    · exact (no _ _ hx h).symm.trans (no _ _ hy k)
  · intro x hf hn
    apply Classical.byContradiction
    intro ne
    apply hn
    by_cases h : chain x.1
    · obtain ⟨i,hi⟩ := h
      obtain ⟨b,y,eq⟩ := used i x ((inside i x hf).mpr hi) ⟨hf,ne⟩
      exact ⟨b.val,by rw [row _ b.property.2 i b.property.1]; exact ⟨y,eq⟩⟩
    exact ⟨x.1,by rw [off _ hf h]; rfl⟩
  · intro e he
    apply rich_mono T (keep e he)
    intro x out b hx
    by_cases h : chain b
    · obtain ⟨i,h⟩ := h
      exact out i (zone b _ hx i h)
    have eq : e = b := no b _ hx h
    subst b
    exact he.not_finite (fin e _ hx)

variable {T} in
private def Reach (d : E) (x : Sigma G) : Prop :=
  x.1 = d ∨ (Finite (G x.1) ∧ d < x.1 ∧ ∃ i, d ∈ L.onC i ∧ x.1 ∈ L.onC i)

variable {T} in
omit [∀ e, One (G e)] in
private theorem bound (e : E) [Infinite (G e)] : #{x // Reach L e x} ≤ #(G e) := by
  let J := {i // e ∈ L.onC i}
  let S (i : J) := {x : Sigma G | x.1 ∈ part L i.val}
  have ct (i : J) : (S i).Countable := by
    have hc : (part L i.val).Countable := (L.small i.val).mono fun _ h => h.1
    have k : (⋃ b ∈ part L i.val, range (Sigma.mk b : G b → Sigma G)).Countable :=
      hc.biUnion (fun b h => by
        haveI := h.2
        exact countable_range _)
    apply k.mono
    intro x h
    exact mem_iUnion₂.mpr ⟨x.1,h,x.2,rfl⟩
  have he := aleph0_le_mk (G e)
  have size : #(⋃ i, S i) ≤ #(G e) := by
    apply mk_iUnion_le_sum_mk.trans
    apply (sum_le_sum _ (fun _ => #(G e)) (fun i => by
      haveI : Countable (S i) := ct i
      exact mk_le_aleph0.trans he)).trans
    rw [sum_const,lift_id,lift_id]
    exact (mul_le_mul' (L.capacity e inferInstance) le_rfl).trans (Cardinal.mul_eq_self he).le
  let W := range (Sigma.mk e : G e → Sigma G)
  have sub : {x | Reach L e x} ⊆ W ∪ ⋃ i, S i := by
    rintro ⟨d,x⟩ (eq | ⟨hf,_,i,hi,hd⟩)
    · change d = e at eq
      subst d
      exact .inl ⟨x,rfl⟩
    exact .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hd,hf⟩)
  exact (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans
    ((add_le_add mk_range_le size).trans (Cardinal.add_eq_self he).le))

include L flex in
private theorem assignment :
    ∃ dest : Sigma G → E, ∀ e, Sol T e {x | dest x = e} := by
  classical
  obtain ⟨S,sol,dis,fin,send,keep⟩ := smallSolution T L flex
  have go (x : Sigma G) : ∃ d,
      (∀ e, x ∈ S e → d = e) ∧ (Finite (G d) → x ∈ S d) ∧
      (Infinite (G d) → Reach L d x) ∧
      (Infinite (G x.1) → (¬ ∃ e, x ∈ S e) → d = x.1) := by
    by_cases h : ∃ e, x ∈ S e
    · obtain ⟨e,he⟩ := h
      exact ⟨e,fun d hd => dis e d x he hd,fun _ => he,
        fun hi => (hi.not_finite (fin e x he)).elim,fun _ no => (no ⟨e,he⟩).elim⟩
    by_cases hf : Finite (G x.1)
    · obtain ⟨i,hx,d,hd,hi,lt⟩ := send x hf h
      exact ⟨d,fun e he => (h ⟨e,he⟩).elim,fun f => (hi.not_finite f).elim,
        fun _ => .inr ⟨hf,lt,i,hd,hx⟩,fun inf => (inf.not_finite hf).elim⟩
    exact ⟨x.1,fun e he => (h ⟨e,he⟩).elim,fun f => (hf f).elim,
      fun _ => .inl rfl,fun _ _ => rfl⟩
  choose d hd using go
  refine ⟨d,fun e => ?_⟩
  by_cases hf : Finite (G e)
  · have eq : {x | d x = e} = S e := by
      ext x
      constructor
      · rintro (h : d x = e)
        subst e
        exact (hd x).2.1 hf
      exact (hd x).1 e
    rw [eq]
    exact sol e hf
  haveI hi : Infinite (G e) := ⟨hf⟩
  have sub : {x | d x = e} ⊆ {x | Reach L e x} := by
    intro x h
    change d x = e at h
    subst e
    exact (hd x).2.2.1 hi
  apply infinitePlacement T e _ _ ((mk_le_mk_of_subset sub).trans (bound L e))
  · exact rich_mono T (keep e hi) (fun x h => (hd ⟨e,x⟩).2.2.2 hi (fun ⟨b,hb⟩ => h b hb))
  · intro x hx
    exact (sub hx).elim (fun eq => le_of_eq eq.symm) (fun h => h.2.1.le)

include flex in
theorem sufficient (h : Cover T) : HasCM T.mul := by
  obtain ⟨K⟩ := layout_of_cover h
  obtain ⟨d,hd⟩ := assignment T K flex
  unfold Sol at hd
  choose f p hi hr ok using hd
  let r (w : Sigma G) := f w.1 w.2
  have dr (e) (y) : d (f e y) = e :=
    show f e y ∈ {x | d x = e} from (hr e) ▸ (show f e y ∈ range (f e) from ⟨y,rfl⟩)
  have bij : Bijective r := by
    constructor
    · rintro ⟨e,y⟩ ⟨b,z⟩ eq
      change f e y = f b z at eq
      have eb := (dr e y).symm.trans ((congrArg d eq).trans (dr b z))
      subst b
      exact congrArg (Sigma.mk e) (hi e eq)
    · intro x
      have hx : x ∈ range (f (d x)) := by rw [hr]; rfl
      obtain ⟨y,hy⟩ := hx
      exact ⟨⟨d x,y⟩,hy⟩
  let a := Equiv.ofBijective r bij
  let q := Equiv.sigmaCongrRight p
  refine ⟨a.symm,a.symm.bijective,?_⟩
  have eq : (fun x => T.mul x (a.symm x)) = a.symm.trans q := by
    funext x
    obtain ⟨⟨e,y⟩,rfl⟩ := a.surjective x
    rw [Equiv.trans_apply,a.symm_apply_apply]
    exact ok e y
  rw [eq]
  exact Equiv.bijective _

end InverseCM
