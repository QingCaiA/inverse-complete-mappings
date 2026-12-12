import InverseCM.Necessary
import InverseCM.Assemble

namespace InverseCM
open Function Set
universe u
variable {E : Type u} [Preorder E] {G : E → Type u} [∀ e, One (G e)]

def Pass (T : Table G) : Prop := ∀ e, Bad T e → Flexible (cell T e)

theorem criterion (T : Table G) (h : Pass T) : HasCM T.mul ↔ Cover T := by
  refine ⟨necessary T,sufficient T ?_⟩
  intro e hf
  by_cases k : Local (cell T e)
  · exact local_flexible k
  exact h e ⟨hf,k⟩

theorem invariance (T U : Table G) (ht : Pass T) (hu : Pass U)
    (h : ∀ e, Bad T e ↔ Bad U e) : HasCM T.mul ↔ HasCM U.mul := by
  rw [criterion T ht,criterion U hu]
  have eq : Bad T = Bad U := funext fun e => propext (h e)
  unfold Cover
  rw [eq]

def Through (G : E → Type u) [∀ e, One (G e)] (e : E) : Prop :=
  ∃ c : ℤ → Point G, base G e ∈ range c ∧ ∀ n, Rise (c n) (c (n+1))

theorem countable_bad (T : Table G) (hp : Pass T) (hc : {e | Bad T e}.Countable) :
    HasCM T.mul ↔ ∀ e, Bad T e → Through G e := by
  rw [criterion T hp]
  constructor
  · rintro ⟨ι,c,_,hs,hit⟩ e he
    obtain ⟨⟨i,n⟩,h⟩ := hit e he
    exact ⟨fun m => c (i,m),⟨n,h⟩,hs i⟩
  · intro h
    have r := countable_cover_iff (Rise (G := G)) rise_irr rise_trans _
      (hc.image (base G))
    obtain ⟨t,sub,hp⟩ := r.mpr (by rintro _ ⟨e,he,rfl⟩; exact h e he)
    obtain ⟨ι,c,step⟩ := (rising_perm_iff_chains
      (fun x y : t => Rise x.val y.val) (fun x => rise_irr _) rise_trans).mp hp
    refine ⟨ι,fun v => (c v).val,Subtype.val_injective.comp c.injective,step,?_⟩
    intro e he
    obtain ⟨v,hv⟩ := c.surjective ⟨base G e,sub ⟨e,he,rfl⟩⟩
    exact ⟨v,congrArg Subtype.val hv⟩

theorem countable_finite [Countable E] [∀ e, Finite (G e)] (T : Table G) (hp : Pass T) :
    HasCM T.mul ↔ ∀ e, Bad T e → ∃ c : ℤ → E, e ∈ range c ∧ StrictMono c := by
  rw [countable_bad T hp (Set.to_countable _)]
  constructor
  · intro h e he
    obtain ⟨c,⟨n,hn⟩,step⟩ := h e he
    refine ⟨fun m => (c m).e,⟨n,congrArg Point.e hn⟩,strictMono_int_of_lt_succ ?_⟩
    intro j
    refine T.strict (rise_le (step j)) ?_ (.inl inferInstance)
    intro eq
    have h' : c j = c (j+1) := (finite_point _ inferInstance).trans
      ((congrArg (base G) eq).trans (finite_point _ inferInstance).symm)
    exact rise_irr _ (by simpa only [h'] using step j)
  · intro h e he
    obtain ⟨c,⟨n,hn⟩,step⟩ := h e he
    exact ⟨base G ∘ c,⟨n,congrArg (base G) hn⟩,fun j => .inl (step (show j < j+1 by omega))⟩

private noncomputable def vertical (a : E) (ha : Infinite (G a)) (n : ℤ) : Point G :=
  ⟨a,1,n,fun f => (ha.not_finite f).elim⟩

theorem through_between {a b e : E} (ha : Infinite (G a)) (hb : Infinite (G b))
    (l : a < e) (r : e < b) : Through G e := by
  let c (n : ℤ) := if n < 0 then vertical a ha n else
    if n = 0 then base G e else vertical b hb n
  refine ⟨c,⟨0,by simp [c]⟩,fun n => ?_⟩
  by_cases h : n < -1
  · simp only [c,if_pos (show n < 0 by omega),if_pos (show n+1 < 0 by omega)]
    exact .inr ⟨rfl,show n < n+1 by omega⟩
  by_cases k : n = -1
  · subst n
    simp [c]
    exact .inl l
  by_cases u : n = 0
  · subst n
    simp [c]
    exact .inl r
  simp only [c,if_neg (show ¬ n < 0 by omega),if_neg (show ¬ n+1 < 0 by omega),
    if_neg u,if_neg (show n+1 ≠ 0 by omega)]
  exact .inr ⟨rfl,show n < n+1 by omega⟩

/-- When there are only finitely many levels, an obstruction requires
infinite classes on both sides. -/
theorem finite_levels [Finite E] (T : Table G) (hp : Pass T) :
    HasCM T.mul ↔ ∀ e, Bad T e → ∃ a b, Infinite (G a) ∧ Infinite (G b) ∧ a < e ∧ e < b := by
  constructor
  · intro h e he
    obtain ⟨L⟩ := layout_of_cover (necessary T h)
    obtain ⟨i,hi⟩ := L.cover e he
    obtain ⟨a,_,ha,lt⟩ := (L.down i e he.1 hi).resolve_right (Set.toFinite _).not_infinite
    obtain ⟨b,_,hb,gt⟩ := (L.up i e he.1 hi).resolve_right (Set.toFinite _).not_infinite
    exact ⟨a,b,ha,hb,lt,gt⟩
  · intro h
    apply (countable_bad T hp (Set.to_countable _)).mpr
    intro e he
    obtain ⟨a,b,ha,hb,lt,gt⟩ := h e he
    exact through_between ha hb lt gt

end InverseCM
