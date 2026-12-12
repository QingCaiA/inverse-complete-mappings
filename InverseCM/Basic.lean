import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Equiv.Basic

namespace InverseCM
open Function Set
universe u
variable {E : Type u} [Preorder E] {G : E → Type u} [∀ e, One (G e)]

def HasCM {S : Type u} (op : S → S → S) : Prop :=
  ∃ f : S → S, Bijective f ∧ Bijective (fun x => op x (f x))

def Local {A : Type u} (R : A → A → A → Prop) : Prop :=
  ∃ f p : Equiv.Perm A, ∀ x, R x (f x) (p x)

def Flexible {A : Type u} (R : A → A → A → Prop) : Prop :=
  ∀ a b : A, ∃ (g : A → A) (p : Equiv.Perm A) (i : A),
    (∀ y, R (g y) y (p y)) ∧ g i = b ∧
    ∀ y z, y ≠ i → z ≠ i → g y = g z → g y ≠ a → y = z

theorem local_flexible {A : Type u} {R : A → A → A → Prop} (h : Local R) :
    Flexible R := by
  obtain ⟨f,p,k⟩ := h
  intro a b
  refine ⟨f.symm,f.symm.trans p,f b,fun y => ?_,f.symm_apply_apply b,
    fun _ _ _ _ e _ => f.symm.injective e⟩
  simpa only [Equiv.apply_symm_apply] using k (f.symm y)

structure Table (G : E → Type u) where
  mul : Sigma G → Sigma G → Sigma G
  left : ∀ x y, (mul x y).1 ≤ x.1
  right : ∀ x y, (mul x y).1 ≤ y.1
  strict : ∀ {a b}, a ≤ b → a ≠ b → (Finite (G a) ∨ Finite (G b)) → a < b
  res : {a b : E} → G a → G b → Prop
  step : ∀ {a b : E}, b < a → ∀ x : G a, ∃ y : G b, res x y
  trans : ∀ {a b c : E} {x : G a} {y : G b} {z : G c}, res x y → res y z → res x z
  act : ∀ {a b : E} {x : G a} {v : G b}, res x v → Finite (G b) →
    ∀ y z : G b, mul ⟨b,v⟩ ⟨b,y⟩ = ⟨b,z⟩ → mul ⟨a,x⟩ ⟨b,y⟩ = ⟨b,z⟩
  row : ∀ e, Infinite (G e) → ∀ x : Sigma G, e ≤ x.1 →
    ∃ f g : G e → G e, Injective f ∧ Injective g ∧ ∀ t, mul x ⟨e,f t⟩ = ⟨e,g t⟩
  col : ∀ e, Infinite (G e) → ∀ y : G e,
    ∃ f g : G e → G e, Injective f ∧ Injective g ∧ ∀ t, mul ⟨e,f t⟩ ⟨e,y⟩ = ⟨e,g t⟩
  sym : ∀ e, Infinite (G e) → ∀ z : G e,
    ∃ f g : G e → G e, Injective f ∧ Injective g ∧ ∀ t, mul ⟨e,f t⟩ ⟨e,g t⟩ = ⟨e,z⟩

def cell (T : Table G) (e : E) (x y z : G e) : Prop :=
  T.mul ⟨e,x⟩ ⟨e,y⟩ = ⟨e,z⟩

def Bad (T : Table G) (e : E) : Prop := Finite (G e) ∧ ¬ Local (cell T e)

structure Point (G : E → Type u) [∀ e, One (G e)] where
  e : E
  a : G e
  z : ℤ
  ok : Finite (G e) → a = 1 ∧ z = 0

noncomputable def base (G : E → Type u) [∀ e, One (G e)] (e : E) : Point G :=
  ⟨e,1,0,fun _ => ⟨rfl,rfl⟩⟩

def Rise (x y : Point G) : Prop :=
  x.e < y.e ∨ (Sigma.mk x.e x.a : Sigma G) = ⟨y.e,y.a⟩ ∧ x.z < y.z

def Cover (T : Table G) : Prop :=
  ∃ (ι : Type u) (c : ι × ℤ → Point G), Injective c ∧
    (∀ i n, Rise (c (i,n)) (c (i,n+1))) ∧ ∀ e, Bad T e → base G e ∈ range c

omit [Preorder E] in
theorem finite_point (x : Point G) (h : Finite (G x.e)) : x = base G x.e := by
  obtain ⟨e,a,z,ok⟩ := x
  obtain ⟨rfl,rfl⟩ := ok h
  rfl

theorem rise_le {x y : Point G} (h : Rise x y) : x.e ≤ y.e :=
  h.elim le_of_lt (fun k => le_of_eq (congrArg Sigma.fst k.1))

theorem rise_irr (x : Point G) : ¬ Rise x x :=
  fun h => h.elim (lt_irrefl _) (fun k => lt_irrefl _ k.2)

theorem rise_trans {x y z : Point G} (h : Rise x y) (k : Rise y z) : Rise x z := by
  rcases h with a|a
  · exact .inl (lt_of_lt_of_le a (rise_le k))
  rcases k with b|b
  · exact .inl (lt_of_eq_of_lt (congrArg Sigma.fst a.1) b)
  exact .inr ⟨a.1.trans b.1, lt_trans a.2 b.2⟩

end InverseCM
