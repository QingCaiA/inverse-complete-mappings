import InverseCM.Basic
import InverseCM.Transfer
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace InverseCM
open Function Set
universe u
variable {E : Type u} [Preorder E] {G : E → Type u}

private theorem plenty {X R : Type u} [Finite X] {s : Set R} (hs : s.Infinite)
    (t : Set R) (ht : t.Finite) :
    ∃ f : X → R, Injective f ∧ ∀ y, f y ∉ t ∧ f y ∈ s := by
  have h := hs.diff ht
  obtain ⟨a,ha⟩ := Countable.exists_injective_nat X
  let e := h.natEmbedding _
  exact ⟨fun x => (e (a x)).val, Subtype.val_injective.comp (e.injective.comp ha),
    fun x => ⟨(e (a x)).2.2, (e (a x)).2.1⟩⟩

private theorem replacement_injective {X R : Type u} [DecidableEq X]
    (a w : X) (g : X → X) (r : R) (k q : X → R)
    (hk : Injective k) (hq : Injective q)
    (kr : ∀ y, k y ≠ r) (qr : ∀ x, q x ≠ r) (kq : ∀ y x, k y ≠ q x)
    (hg : ∀ y z, y ≠ w → z ≠ w → g y = g z → g y ≠ a → y = z) :
    Injective (fun y => if y = w then r else if g y = a then k y else q (g y)) := by
  intro y z h
  dsimp only at h
  split_ifs at h <;> first
  | exact hk h
  | exact (kr _ h).elim
  | exact (kr _ h.symm).elim
  | exact (qr _ h).elim
  | exact (qr _ h.symm).elim
  | exact (kq _ _ h).elim
  | exact (kq _ _ h.symm).elim
  | exact hg y z (by assumption) (by assumption) (hq h) (by assumption)
  | subst_vars; rfl

/-- The designated row at any finite level is available to lower levels.
The other rows are protected until their own columns have been filled.
Flexibility lets us use a requested row once and replace repeated uses
of the designated row by distinct rows from higher levels. -/
theorem finitePlacement (T : Table G) (B : Set E) (A : Set (Sigma G))
    (M : Sigma G → Prop) (cb : B.Countable) (ca : A.Countable)
    (fin : ∀ b ∈ B, Finite (G b))
    (inside : ∀ x : Sigma G, x.1 ∈ B → x ∈ A)
    (flex : ∀ b ∈ B, Flexible (cell T b))
    (d : ∀ e, G e)
    (supply : ∀ b ∈ B, {x : Sigma G | x ∈ A ∧ b < x.1 ∧
      (Finite (G x.1) → x.2 = d x.1) ∧ T.res x.2 (d b)}.Infinite)
    (lower : ∀ r ∈ A, M r → {b | b ∈ B ∧ b < r.1}.Infinite) :
    ∃ (f : (b : B) → G b.val → Sigma G) (p : (b : B) → Equiv.Perm (G b.val)),
      Injective (fun w : Σ b : B, G b.val => f w.1 w.2) ∧
      (∀ b y, f b y ∈ A ∧ T.mul (f b y) ⟨b.val,y⟩ = ⟨b.val,p b y⟩) ∧
      ∀ r ∈ A, M r → ∃ b y, f b y = r := by
  classical
  let X (b : B) := G b.val
  haveI : ∀ b, Finite (X b) := fun b => fin _ b.property
  haveI : Countable B := cb
  haveI : Countable A := ca
  let P (b : B) (r : A) (y z : X b) := T.mul r.val ⟨b.val,y⟩ = ⟨b.val,z⟩
  let lock (b : B) (r : A) := r.val.1 = b.val ∧ r.val.2 ≠ d r.val.1
  have unique (b c : B) (r : A) (h : lock b r) (k : lock c r) : b = c :=
    Subtype.ext (h.1.symm.trans k.1)
  let donors (b : B) := {r : A | b.val < r.val.1 ∧ (∀ c, ¬lock c r) ∧
    T.res r.val.2 (d b.val)}
  have sup (b : B) : (donors b).Infinite := by
    intro hf
    apply supply _ b.property
    apply (hf.image Subtype.val).subset
    rintro x ⟨ha,lt,hn,hx⟩
    refine ⟨⟨x,ha⟩,⟨lt,?_,hx⟩,rfl⟩
    intro c hc
    have eq : x.1 = c.val := hc.1
    exact hc.2 (hn (by rw [eq]; exact fin _ c.property))
  have block (b : B) (s : Set A) (hs : s.Finite) (clear : ∀ u ∈ s, ¬lock b u)
      (r : A) (hr : r ∉ s) (lt : b.val < r.val.1) :
      ∃ (f : X b → A) (p : Equiv.Perm (X b)), Injective f ∧
        (∀ y, f y ∉ s ∧ P b (f y) y (p y) ∧
          ∀ c, lock c (f y) → c = b ∨ f y = r) ∧ r ∈ range f := by
    obtain ⟨v,hv⟩ := T.step lt r.val.2
    obtain ⟨g,p,w,ok,hw,hg⟩ := flex _ b.property (d b.val) v
    obtain ⟨k,hk,keep⟩ := plenty (X := X b) (sup b) (insert r s) (hs.insert r)
    let q (x : X b) : A := ⟨⟨b.val,x⟩,inside _ b.property⟩
    have hq : Injective q := by
      intro x y h
      have eq : (⟨b.val,x⟩ : Sigma G) = ⟨b.val,y⟩ := congrArg Subtype.val h
      exact eq_of_heq (Sigma.mk.inj eq).2
    have kr (y) : k y ≠ r := fun eq => (keep y).1 (mem_insert_iff.mpr (.inl eq))
    have qr (x) : q x ≠ r := fun eq => lt.ne (congrArg (fun u : A => u.val.1) eq)
    have kq (y x) : k y ≠ q x := fun eq =>
      (keep y).2.1.ne (congrArg (fun u : A => u.val.1) eq.symm)
    let f (y : X b) := if y = w then r else if g y = d b.val then k y else q (g y)
    refine ⟨f,p,replacement_injective (d b.val) w g r k q hk hq kr qr kq hg,?_,w,if_pos rfl⟩
    intro y
    have tab := ok y
    unfold f
    split_ifs with h h'
    · subst y
      rw [hw] at tab
      exact ⟨hr,T.act hv (fin _ b.property) _ _ tab,fun _ _ => .inr rfl⟩
    · rw [h'] at tab
      exact ⟨fun m => (keep y).1 (mem_insert_of_mem _ m),
        T.act (keep y).2.2.2 (fin _ b.property) _ _ tab,
        fun c hc => ((keep y).2.2.1 c hc).elim⟩
    · have hl : lock b (q (g y)) := ⟨rfl,h'⟩
      exact ⟨fun m => clear _ m hl,tab,fun c hc => .inl (unique c b _ hc hl)⟩
  have fill (b : B) (s : Set A) (hs : s.Finite) (clear : ∀ u ∈ s, ¬lock b u) :
      ∃ (f : X b → A) (p : Equiv.Perm (X b)), Injective f ∧
        ∀ y, f y ∉ s ∧ P b (f y) y (p y) ∧ ∀ c, lock c (f y) → c = b := by
    obtain ⟨r,hr,rs⟩ := ((sup b).diff hs).nonempty
    obtain ⟨f,p,hi,h,_⟩ := block b s hs clear r rs hr.1
    refine ⟨f,p,hi,fun y => ⟨(h y).1,(h y).2.1,?_⟩⟩
    intro c hc
    exact ((h y).2.2 c hc).resolve_right (fun eq => hr.2.1 c (eq ▸ hc))
  have absorb (r : A) (hr : M r.val) (s : Set A) (t : Set B)
      (hs : s.Finite) (ht : t.Finite) (rs : r ∉ s) :
      ∃ b, b ∉ t ∧ ∃ (f : X b → A) (p : Equiv.Perm (X b)), Injective f ∧
        (∀ y, f y ∉ s ∧ P b (f y) y (p y) ∧
          ∀ c, lock c (f y) → c = b ∨ f y = r) ∧ r ∈ range f := by
    let bad := (Subtype.val '' t) ∪ ((fun v : A => v.val.1) '' s)
    have hb : bad.Finite := (ht.image _).union (hs.image _)
    obtain ⟨e,⟨he,lt⟩,out⟩ := ((lower r.val r.property hr).diff hb).nonempty
    let b : B := ⟨e,he⟩
    refine ⟨b,fun m => out (.inl ⟨b,m,rfl⟩),block b s hs ?_ r rs lt⟩
    exact fun u hu h => out (.inr ⟨u,hu,h.1⟩)
  obtain ⟨f,p,hi,h,hm⟩ := place X (fun r : A => M r.val) P lock unique fill absorb
  refine ⟨fun b y => (f b y).val,p,Subtype.val_injective.comp hi,
    fun b y => ⟨(f b y).property,h b y⟩,fun r hr mr => ?_⟩
  obtain ⟨b,y,eq⟩ := hm ⟨r,hr⟩ mr
  exact ⟨b,y,congrArg Subtype.val eq⟩

end InverseCM
