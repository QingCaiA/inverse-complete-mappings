import InverseCM.Factor
import InverseCM.Results

namespace InverseCM
universe u
variable {S : Type u} [Semigroup S] (C : Inverse S)

/-- No finite hypothesis is needed to exclude a marked class
through which no two-sided chain passes. -/
theorem through_required (h : HasCM (fun x y : S => x*y))
    (e : DClass C) (he : Marked C e) : Through (Fibre C) e := by
  obtain ⟨I,c,_,hs,hit⟩ := inverse_necessary C h
  obtain ⟨⟨i,n⟩,eq⟩ := hit e he
  exact ⟨fun m => c (i,m),⟨n,eq⟩,hs i⟩

/-- A condition on finite inverse semigroups alone would suffice to
remove every local proviso in the infinite classification. -/
theorem from_finite
    (test : ∀ (A : Type u) [Semigroup A] [Finite A] (D : Inverse A) (q : DClass D) (z : A),
      (∀ x, z*x=z ∧ x*z=z) → (∀ x, dc D x = q ↔ x ≠ z) →
      Marked D q → ¬ Single D q → Flexible (cell (intrinsic D) q)) :
    HasCM (fun x y : S => x*y) ↔ Cover (intrinsic C) := by
  apply inverse_iff C
  intro e he
  refine zero_reduction C ?_ e he.1
  intro A inst fin D q z hz hc
  by_cases loc : Local (cell (intrinsic D) q)
  · exact local_flexible loc
  by_cases ho : Single D q
  · exact single_flexible D q (fun x y => ho _ _ (src_idem D _) (tgt_idem D _)
      ((dc_src D _).trans x.property) ((dc_tgt D _).trans y.property))
  have hq : Finite (Fibre D q) := Finite.of_injective Subtype.val Subtype.val_injective
  exact test A D q z hz hc ⟨hq,loc⟩ ho

/-- Any failure of the proposed converse forces a finite obstruction
to the row test. Its existence is not asserted. -/
theorem finite_obstruction (cov : Cover (intrinsic C))
    (no : ¬ HasCM (fun x y : S => x*y)) :
    ∃ (A : Type u) (_ : Semigroup A) (_ : Finite A) (D : Inverse A) (q : DClass D) (z : A),
      (∀ x, z*x=z ∧ x*z=z) ∧ (∀ x, dc D x = q ↔ x ≠ z) ∧
      Marked D q ∧ ¬ Single D q ∧ ¬ Flexible (cell (intrinsic D) q) := by
  by_contra hn
  apply no
  refine (from_finite C ?_).mpr cov
  intro A inst fin D q z hz hc h k
  exact Classical.byContradiction fun f => hn ⟨A,inst,fin,D,q,z,hz,hc,h,k,f⟩

end InverseCM
