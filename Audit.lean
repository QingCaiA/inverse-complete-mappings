import InverseCM
import Lean
open Lean

#print InverseCM.HasCM
#print InverseCM.Local
#print InverseCM.Flexible
#print InverseCM.Inverse
#print InverseCM.DClass
#print InverseCM.dc
#print InverseCM.Fibre
#print InverseCM.dPreorder
#print InverseCM.Table
#print InverseCM.cell
#print InverseCM.Bad
#print InverseCM.Marked
#print InverseCM.Single
#print InverseCM.Point
#print InverseCM.Rise
#print InverseCM.Cover
#print InverseCM.Through
#print InverseCM.Pass
#print InverseCM.Layout
#print InverseCM.Rich
#print InverseCM.intrinsic
#print InverseCM.restricts
#print InverseCM.cutMul
#print InverseCM.cutClass
#print InverseCM.Twin
#print InverseCM.twinE
#print InverseCM.FixedAt
#print InverseCM.fixedOp
#print InverseCM.fixedGroup
#print InverseCM.IdemCover

#check InverseCM.anchors
#print axioms InverseCM.anchors
#check InverseCM.sufficient
#print axioms InverseCM.sufficient
#check InverseCM.local_flexible
#print axioms InverseCM.local_flexible
#check InverseCM.finite_point
#print axioms InverseCM.finite_point
#check InverseCM.rise_le
#print axioms InverseCM.rise_le
#check InverseCM.rise_irr
#print axioms InverseCM.rise_irr
#check InverseCM.rise_trans
#print axioms InverseCM.rise_trans
#check InverseCM.countable_rising_perm
#print axioms InverseCM.countable_rising_perm
#check InverseCM.countable_components
#print axioms InverseCM.countable_components
#check InverseCM.rising_perm
#print axioms InverseCM.rising_perm
#check InverseCM.rising_perm_iff_chains
#print axioms InverseCM.rising_perm_iff_chains
#check InverseCM.countable_cover_iff
#print axioms InverseCM.countable_cover_iff
#check InverseCM.criterion
#print axioms InverseCM.criterion
#check InverseCM.invariance
#print axioms InverseCM.invariance
#check InverseCM.countable_bad
#print axioms InverseCM.countable_bad
#check InverseCM.countable_finite
#print axioms InverseCM.countable_finite
#check InverseCM.through_between
#print axioms InverseCM.through_between
#check InverseCM.finite_levels
#print axioms InverseCM.finite_levels
#check InverseCM.zones
#print axioms InverseCM.zones
#check InverseCM.twinInverse
#print axioms InverseCM.twinInverse
#check InverseCM.twin_counterexample
#print axioms InverseCM.twin_counterexample
#check InverseCM.twin_unmarked
#print axioms InverseCM.twin_unmarked
#check InverseCM.cut_some
#print axioms InverseCM.cut_some
#check InverseCM.cut_inverse
#print axioms InverseCM.cut_inverse
#check InverseCM.cut_class
#print axioms InverseCM.cut_class
#check InverseCM.cut_cell
#print axioms InverseCM.cut_cell
#check InverseCM.pull_flexible
#print axioms InverseCM.pull_flexible
#check InverseCM.zero_reduction
#print axioms InverseCM.zero_reduction
#check InverseCM.finite_reduction
#print axioms InverseCM.finite_reduction
#check InverseCM.finitePlacement
#print axioms InverseCM.finitePlacement
#check InverseCM.tgt_mul
#print axioms InverseCM.tgt_mul
#check InverseCM.mul_src
#print axioms InverseCM.mul_src
#check InverseCM.src_idem
#print axioms InverseCM.src_idem
#check InverseCM.tgt_idem
#print axioms InverseCM.tgt_idem
#check InverseCM.src_eq
#print axioms InverseCM.src_eq
#check InverseCM.tgt_eq
#print axioms InverseCM.tgt_eq
#check InverseCM.src_of_idem
#print axioms InverseCM.src_of_idem
#check InverseCM.tgt_of_idem
#print axioms InverseCM.tgt_of_idem
#check InverseCM.src_back
#print axioms InverseCM.src_back
#check InverseCM.tgt_back
#print axioms InverseCM.tgt_back
#check InverseCM.back_back
#print axioms InverseCM.back_back
#check InverseCM.src_comp
#print axioms InverseCM.src_comp
#check InverseCM.tgt_comp
#print axioms InverseCM.tgt_comp
#check InverseCM.src_restrict
#print axioms InverseCM.src_restrict
#check InverseCM.dc_surj
#print axioms InverseCM.dc_surj
#check InverseCM.bridge
#print axioms InverseCM.bridge
#check InverseCM.dc_of_src
#print axioms InverseCM.dc_of_src
#check InverseCM.dc_of_tgt
#print axioms InverseCM.dc_of_tgt
#check InverseCM.dc_src
#print axioms InverseCM.dc_src
#check InverseCM.dc_tgt
#print axioms InverseCM.dc_tgt
#check InverseCM.dc_back
#print axioms InverseCM.dc_back
#check InverseCM.below_src
#print axioms InverseCM.below_src
#check InverseCM.dc_le
#print axioms InverseCM.dc_le
#check InverseCM.dc_mul_left
#print axioms InverseCM.dc_mul_left
#check InverseCM.dc_mul_right
#print axioms InverseCM.dc_mul_right
#check InverseCM.finite_idem_eq
#print axioms InverseCM.finite_idem_eq
#check InverseCM.finite_strict
#print axioms InverseCM.finite_strict
#check InverseCM.finite_comp
#print axioms InverseCM.finite_comp
#check InverseCM.back_unique
#print axioms InverseCM.back_unique
#check InverseCM.dc_eq_iff
#print axioms InverseCM.dc_eq_iff
#check InverseCM.dc_le_iff
#print axioms InverseCM.dc_le_iff
#check InverseCM.dc_eq_ideals
#print axioms InverseCM.dc_eq_ideals
#check InverseCM.dc_le_ideals
#print axioms InverseCM.dc_le_ideals
#check InverseCM.infinite_matching
#print axioms InverseCM.infinite_matching
#check InverseCM.infinitePlacement
#print axioms InverseCM.infinitePlacement
#check InverseCM.intrinsic_cell
#print axioms InverseCM.intrinsic_cell
#check InverseCM.intrinsic_cm
#print axioms InverseCM.intrinsic_cm
#check InverseCM.single_flexible
#print axioms InverseCM.single_flexible
#check InverseCM.layout_of_cover
#print axioms InverseCM.layout_of_cover
#check InverseCM.necessary
#print axioms InverseCM.necessary
#check InverseCM.through_required
#print axioms InverseCM.through_required
#check InverseCM.from_finite
#print axioms InverseCM.from_finite
#check InverseCM.finite_obstruction
#print axioms InverseCM.finite_obstruction
#check InverseCM.rich_mono
#print axioms InverseCM.rich_mono
#check InverseCM.split_rows
#print axioms InverseCM.split_rows
#check InverseCM.marked_iff
#print axioms InverseCM.marked_iff
#check InverseCM.inverse_necessary
#print axioms InverseCM.inverse_necessary
#check InverseCM.inverse_iff
#print axioms InverseCM.inverse_iff
#check InverseCM.single_pass
#print axioms InverseCM.single_pass
#check InverseCM.single_bad_iff
#print axioms InverseCM.single_bad_iff
#check InverseCM.central_single
#print axioms InverseCM.central_single
#check InverseCM.no_marks
#print axioms InverseCM.no_marks
#check InverseCM.all_infinite
#print axioms InverseCM.all_infinite
#check InverseCM.inverse_countable
#print axioms InverseCM.inverse_countable
#check InverseCM.inverse_finite
#print axioms InverseCM.inverse_finite
#check InverseCM.place
#print axioms InverseCM.place
#check InverseCM.wide_row
#print axioms InverseCM.wide_row
#check InverseCM.wide_col
#print axioms InverseCM.wide_col
#check InverseCM.wide_sym
#print axioms InverseCM.wide_sym

run_cmd do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`InverseCM).isPrefixOf name then
      for n in data.constNames do names := names.insert n
  if names.size == 0 then throwError "No local declarations"
  let visit : CollectAxioms.M Unit := names.toArray.forM CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  logInfo m!"PASS transitive axiom audit for {names.size} declarations, union {state.axioms}"
