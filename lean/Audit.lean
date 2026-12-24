import Fibers
import Relative
import Layer
import Change
import Gibbs
import Deviation
import Rare
import Uniform
import Sharp
import Transfers
import FiberPower
import Profiles
import Product
import Continuations
import DegreeEntropy
import Orders
import Contacts
import Signed
import Mixture
import Schema
import Models
import Types
import Cone
import Moment
import Joint
import Least
import Several
import Program
import Shannon
import Powers
import Exponents
import Flow
import Listed
import Copy
import Examples
import SixRows
import Vectors
import Coupled
import Statistics
import Extract
import Union
import Degrees
import Curves
import Suppliers
import Mesh
import Rigidity
import Binary
import Boxes
import Alphabets
import Chain
import Fresh

/-! Traverse the project dependency graph separately for every endpoint. -/
open Lean

run_cmd do
  let env ← getEnv
  let roots := [``Deviation.cross_entropy,
                ``Deviation.data_processing,
                ``Deviation.layer_bound,
                ``Deviation.certificate,
                ``Deviation.certify_cut,
                ``Deviation.transfer,
                ``Deviation.changed_bound,
                ``Deviation.observed_nonneg,
                ``Deviation.gibbs,
                ``Deviation.moment,
                ``Deviation.tail,
                ``Deviation.event_profile,
                ``Deviation.moment_forces_mean,
                ``Deviation.Rows.generated,
                ``Deviation.Rows.scheme,
                ``Deviation.Rows.rare_bound,
                ``Deviation.Rows.tail_witness,
                ``Deviation.Rows.moment_witness,
                ``Deviation.cut_addTop,
                ``Deviation.fiber_log,
                ``Deviation.fiber_power,
                ``Deviation.Pieces.generated,
                ``Deviation.Pieces.scheme,
                ``Deviation.Pieces.formula,
                ``Deviation.Pieces.counts,
                ``Deviation.Pieces.origin_loss,
                ``Deviation.Pieces.pair_scheme,
                ``Deviation.Pieces.pair_loss,
                ``Deviation.Pieces.event_size,
                ``Deviation.supply_pair,
                ``Deviation.supply_key,
                ``Deviation.supply_law,
                ``Deviation.gap_le,
                ``Deviation.local_attained,
                ``Deviation.order_bound,
                ``Deviation.order_attained,
                ``Deviation.Contact.all_obey,
                ``Deviation.Contact.relevant,
                ``Deviation.Contact.raw,
                ``Deviation.Contact.exact_contact,
                ``Deviation.Contact.union_bounds,
                ``Deviation.log_sum,
                ``Deviation.signed_test,
                ``Deviation.form_blend,
                ``Deviation.rigid,
                ``Deviation.simultaneous,
                ``Deviation.ordinary_sum,
                ``Deviation.certify_ordinary,
                ``Deviation.forced_sum,
                ``Deviation.certify_forced,
                ``Deviation.seven_forced,
                ``Deviation.seven_exact,
                ``Deviation.certified_fiber_power,
                ``Deviation.cost_isGreatest,
                ``Deviation.level_incr,
                ``Deviation.Model.s_incr,
                ``Deviation.Model.reweight_H,
                ``Deviation.typeLoss_limit,
                ``Deviation.joint_type,
                ``Deviation.cone_add,
                ``Deviation.cone_convex,
                ``Deviation.spike,
                ``Deviation.valid_iff,
                ``Deviation.nonneg_of_cost_zero,
                ``Deviation.one_observation,
                ``Deviation.tail_bounds,
                ``Deviation.joint_losses,
                ``Deviation.joint_losses_tables,
                ``Deviation.least_formula,
                ``Deviation.least_dual,
                ``Deviation.convex_probability,
                ``Deviation.price_formula,
                ``Deviation.exists_mixture,
                ``Deviation.several_observation,
                ``Deviation.several_rate,
                ``Deviation.max_failure,
                ``Deviation.max_failure_moment,
                ``Deviation.price_program,
                ``Deviation.several_tail_bounds,
                ``Deviation.Model.H_submodular,
                ``Deviation.cone_submodular,
                ``Deviation.unitMin_least,
                ``Deviation.topCost_greatest,
                ``Deviation.full_fibers,
                ``Deviation.fibers_unbounded,
                ``Deviation.regular_power,
                ``Deviation.regular_approach,
                ``Deviation.row_approach,
                ``Deviation.nonpositive_exponent,
                ``Deviation.nonnegative_exponent,
                ``Deviation.pairTwo_exponent,
                ``Deviation.pairTwo_regular,
                ``Deviation.cross_power,
                ``Deviation.validity_test,
                ``Deviation.entropy_term_wins,
                ``Deviation.max_flow_certifies,
                ``Deviation.exact_certificate,
                ``Deviation.min_cut_up,
                ``Deviation.min_cut_selects,
                ``Deviation.Flow.unused,
                ``Deviation.cost_listed,
                ``Deviation.cost_cut,
                ``Deviation.cut_selection,
                ``Deviation.flow_certificate,
                ``Deviation.exists_certificate,
                ``Deviation.tops_cover,
                ``Deviation.cut_table,
                ``Deviation.binary_loss,
                ``Deviation.twin_joint,
                ``Deviation.zhang_yeung,
                ``Deviation.zy_information,
                ``Deviation.cost_condInfo,
                ``Deviation.cost_info,
                ``Deviation.info_loss,
                ``Deviation.zyLeft_values,
                ``Deviation.zyLeft_total,
                ``Deviation.zy_negative_total,
                ``Deviation.cost_zy,
                ``Deviation.zy_moment,
                ``Deviation.zy_tops,
                ``Deviation.six_critical,
                ``Deviation.six_above,
                ``Deviation.fifths_least,
                ``Deviation.four_submodular,
                ``Deviation.four_least,
                ``Deviation.four_occurs,
                ``Deviation.four_classical,
                ``Deviation.fifths_rows,
                ``Deviation.coupled_eq,
                ``Deviation.localRate_continuous,
                ``Deviation.globalRate_continuous,
                ``Deviation.localRate_smul,
                ``Deviation.globalRate_smul,
                ``Deviation.stat_bound,
                ``Deviation.stat_slack,
                ``Deviation.stat_attained,
                ``Deviation.max_attained,
                ``Deviation.entropy_le_card,
                ``Deviation.couple,
                ``Deviation.extract,
                ``Deviation.kernel_mean,
                ``Deviation.join_row,
                ``Deviation.union_local,
                ``Deviation.union_global,
                ``Deviation.merge_local,
                ``Deviation.merge_global,
                ``Deviation.merge_root,
                ``Deviation.merge_size,
                ``Deviation.mark_obeys,
                ``Deviation.realize_degrees,
                ``Deviation.degree_profiles,
                ``Deviation.degree_profiles_exact,
                ``Deviation.signed_growth,
                ``Deviation.signed_degrees,
                ``Deviation.signed_degrees_full,
                ``Deviation.signed_degrees_reduced,
                ``Deviation.Model.stat_empty,
                ``Deviation.Model.stat_size,
                ``Deviation.Model.Table.degLog_loss,
                ``Deviation.Model.curve_greatest,
                ``Deviation.Model.curve_convex,
                ``Deviation.Model.curve_lipschitz,
                ``Deviation.curve_query,
                ``Deviation.order_cover,
                ``Deviation.curve_union,
                ``Deviation.root_alone,
                ``Deviation.separate_suppliers,
                ``Deviation.diagonal_choice,
                ``Deviation.uniform_curves,
                ``Deviation.negative_square,
                ``Deviation.mean_abs,
                ``Deviation.Model.support_negative,
                ``Deviation.Model.support_abs,
                ``Deviation.Model.support_rigid,
                ``Deviation.Model.support_tail,
                ``Deviation.Model.support_zero,
                ``Deviation.polytope_bound,
                ``Deviation.polytope_tail,
                ``Deviation.polytope_zero,
                ``Deviation.face_hull,
                ``Deviation.polytope_rigid,
                ``Deviation.constant_loss,
                ``Deviation.forced_continuations,
                ``Deviation.not_attained,
                ``Deviation.pair_info,
                ``Deviation.pair_probability,
                ``Deviation.pair_mean,
                ``Deviation.pair_abs,
                ``Deviation.pairMean_limit,
                ``Deviation.pairAbs_limit,
                ``Deviation.biased_bit,
                ``Deviation.leave_one_out,
                ``Deviation.omit_words_prod,
                ``Deviation.sum_roots,
                ``Deviation.small_fibers,
                ``Deviation.boxes_attain,
                ``Deviation.single_row_rate,
                ``Deviation.weighted_spike,
                ``Deviation.joint_losses_within,
                ``Deviation.one_column_laws,
                ``Deviation.one_column_tables,
                ``Deviation.one_column_bound,
                ``Deviation.chain_upper,
                ``Deviation.chain_link,
                ``Deviation.chain_exact,
                ``Deviation.table_conditional_entropy,
                ``Deviation.table_conditional_information,
                ``Deviation.table_pair,
                ``Deviation.table_zhang_yeung,
                ``Deviation.kernel_entropy,
                ``Deviation.fresh_sum,
                ``Deviation.fresh_mem,
                ``Deviation.valid_fresh,
                ``Deviation.fresh_test]
  let links := [
    (``Deviation.moment, ``Deviation.changed_bound),
    (``Deviation.moment, ``Deviation.layer_bound),
    (``Deviation.moment, ``Deviation.data_processing),
    (``Deviation.moment, ``Deviation.gibbs),
    (``Deviation.moment, ``Deviation.transfer),
    (``Deviation.tail, ``Deviation.moment),
    (``Deviation.event_profile, ``Deviation.event_cost),
    (``Deviation.event_profile, ``Deviation.cross_entropy),
    (``Deviation.event_profile, ``Deviation.data_processing),
    (``Deviation.Rows.moment_witness, ``Deviation.Rows.rare_bound),
    (``Deviation.Rows.tail_witness, ``Deviation.Rows.common_loss),
    (``Deviation.Rows.rare_bound, ``Deviation.Rows.multiplicity),
    (``Deviation.fiber_power, ``Deviation.moment),
    (``Deviation.fiber_power, ``Deviation.cut_addTop),
    (``Deviation.fiber_power, ``Deviation.fiber_log),
    (``Deviation.Pieces.pair_loss, ``Deviation.Pieces.counts),
    (``Deviation.Pieces.pair_loss, ``Deviation.Pieces.formula),
    (``Deviation.Pieces.pair_loss, ``Deviation.Pieces.product_loss),
    (``Deviation.Pieces.event_size, ``Deviation.Pieces.log_counts),
    (``Deviation.gap_le, ``Deviation.data_processing),
    (``Deviation.gap_le, ``Deviation.supply_key),
    (``Deviation.gap_le, ``Deviation.supply_pair),
    (``Deviation.local_attained, ``Deviation.supply_gap),
    (``Deviation.order_bound, ``Deviation.gap_le),
    (``Deviation.order_bound, ``Deviation.divergence_nonneg),
    (``Deviation.order_attained, ``Deviation.power_identity),
    (``Deviation.Contact.union_bounds, ``Deviation.Contact.exact_contact),
    (``Deviation.Contact.union_bounds, ``Deviation.Contact.relevant),
    (``Deviation.signed_test, ``Deviation.order_bound),
    (``Deviation.signed_test, ``Deviation.order_attained),
    (``Deviation.signed_test, ``Deviation.local_attained),
    (``Deviation.signed_test, ``Deviation.log_sum),
    (``Deviation.simultaneous, ``Deviation.moment),
    (``Deviation.simultaneous, ``Deviation.form_blend),
    (``Deviation.certify_cut, ``Deviation.certificate),
    (``Deviation.certify_ordinary, ``Deviation.ordinary_sum),
    (``Deviation.certify_ordinary, ``Deviation.certificate),
    (``Deviation.certify_forced, ``Deviation.forced_sum),
    (``Deviation.certify_forced, ``Deviation.certificate),
    (``Deviation.seven_forced, ``Deviation.certify_forced),
    (``Deviation.seven_exact, ``Deviation.seven_forced),
    (``Deviation.certified_fiber_power, ``Deviation.certify_forced),
    (``Deviation.certified_fiber_power, ``Deviation.fiber_power),
    (``Deviation.certified_fiber_power, ``Deviation.moment),
    (``Deviation.one_observation, ``Deviation.moment),
    (``Deviation.one_observation, ``Deviation.spike),
    (``Deviation.one_observation, ``Deviation.exists_cost),
    (``Deviation.tail_bounds, ``Deviation.spike),
    (``Deviation.joint_losses, ``Deviation.realize),
    (``Deviation.joint_losses, ``Deviation.regular_sequence),
    (``Deviation.joint_losses_tables, ``Deviation.realize),
    (``Deviation.least_formula, ``Deviation.parts_compact),
    (``Deviation.least_dual, ``Deviation.separating_form),
    (``Deviation.convex_probability, ``Deviation.convex_bound),
    (``Deviation.several_observation, ``Deviation.exists_mixture),
    (``Deviation.several_observation, ``Deviation.common_violation),
    (``Deviation.several_rate, ``Deviation.common_violation),
    (``Deviation.max_failure, ``Deviation.regular_sequence),
    (``Deviation.several_tail_bounds, ``Deviation.spike),
    (``Deviation.price_program, ``Deviation.price_valid),
    (``Deviation.cone_submodular, ``Deviation.submodular),
    (``Deviation.full_fibers, ``Deviation.one_observation),
    (``Deviation.fibers_unbounded, ``Deviation.moment_unbounded),
    (``Deviation.nonnegative_exponent, ``Deviation.cone_submodular),
    (``Deviation.row_approach, ``Deviation.spike),
    (``Deviation.regular_approach, ``Deviation.regular_sequence),
    (``Deviation.validity_test, ``Deviation.one_observation),
    (``Deviation.flow_certificate, ``Deviation.max_flow_certifies),
    (``Deviation.cost_cut, ``Deviation.min_cut),
    (``Deviation.cut_table, ``Deviation.comb_loss),
    (``Deviation.zhang_yeung, ``Deviation.twin_joint),
    (``Deviation.zhang_yeung, ``Deviation.five_columns),
    (``Deviation.zy_moment, ``Deviation.zhang_yeung),
    (``Deviation.zy_moment, ``Deviation.cost_zy),
    (``Deviation.four_least, ``Deviation.least_dual),
    (``Deviation.extract, ``Deviation.couple),
    (``Deviation.realize_degrees, ``Deviation.merge_local),
    (``Deviation.realize_degrees, ``Deviation.merge_global),
    (``Deviation.realize_degrees, ``Deviation.coupled_eq),
    (``Deviation.degree_profiles, ``Deviation.extract),
    (``Deviation.degree_profiles, ``Deviation.realize_degrees),
    (``Deviation.signed_degrees, ``Deviation.signed_growth),
    (``Deviation.signed_degrees, ``Deviation.extract),
    (``Deviation.signed_degrees_reduced, ``Deviation.signed_degrees),
    (``Deviation.separate_suppliers, ``Deviation.signed_degrees),
    (``Deviation.curve_union, ``Deviation.order_cover),
    (``Deviation.uniform_curves, ``Deviation.degree_profiles),
    (``Deviation.uniform_curves, ``Deviation.Model.curve_lipschitz),
    (``Deviation.uniform_curves, ``Deviation.diagonal_choice),
    (``Deviation.Model.support_abs, ``Deviation.moment),
    (``Deviation.polytope_tail, ``Deviation.Model.support_tail),
    (``Deviation.polytope_rigid, ``Deviation.face_hull),
    (``Deviation.forced_continuations, ``Deviation.polytope_rigid),
    (``Deviation.not_attained, ``Deviation.forced_continuations),
    (``Deviation.small_fibers, ``Deviation.omit_words_prod),
    (``Deviation.omit_words_prod, ``Deviation.leave_one_out),
    (``Deviation.boxes_attain, ``Deviation.omitCol_card),
    (``Deviation.joint_losses_within, ``Deviation.weighted_spike),
    (``Deviation.joint_losses_within, ``Deviation.events_split),
    (``Deviation.joint_losses, ``Deviation.product_event),
    (``Deviation.one_column_laws, ``Deviation.joint_losses_within),
    (``Deviation.chain_exact, ``Deviation.chain_upper),
    (``Deviation.chain_exact, ``Deviation.chain_event),
    (``Deviation.table_pair, ``Deviation.chain_exact),
    (``Deviation.table_conditional_information, ``Deviation.chain_exact),
    (``Deviation.table_zhang_yeung, ``Deviation.zhang_yeung),
    (``Deviation.fresh_test, ``Deviation.valid_fresh)]
  let mut all : NameSet := {}
  let mut mods := #[]
  let mut count : Nat := 0
  for root in roots do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
    logInfo m!"{root} depends on axioms {axioms}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx]!
      unless [`Fibers, `Relative, `Layer, `Change, `Gibbs, `Deviation, `Rare, `Uniform, `Sharp, `Transfers, `FiberPower, `Profiles, `Product, `Continuations, `DegreeEntropy, `Orders, `Contacts, `Signed, `Mixture, `Schema, `Models, `Types, `Cone, `Moment, `Joint, `Least, `Several, `Program, `Shannon, `Powers, `Exponents, `Flow, `Listed, `Copy, `Examples, `SixRows, `Vectors, `Coupled, `Statistics, `Extract, `Union, `Degrees, `Curves, `Suppliers, `Mesh, `Rigidity, `Binary, `Boxes, `Alphabets, `Chain, `Fresh].contains mod do continue
      unless mods.contains mod do mods := mods.push mod
      unless all.contains n do
        all := all.insert n
        count := count + 1
      let c ← getConstInfo n
      for dep in c.getUsedConstantsAsSet do
        todo := dep :: todo
    for (r,n) in links do
      if r == root && !seen.contains n then throwError "{r} missing expected dependency {n}"
  logInfo m!"Checked {count} project declarations in modules {mods}"
  logInfo m!"Checked {links.length} required transitive dependencies"
