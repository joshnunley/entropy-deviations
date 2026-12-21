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
                ``Deviation.certified_fiber_power]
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
    (``Deviation.certified_fiber_power, ``Deviation.moment)]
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
      unless [`Fibers, `Relative, `Layer, `Change, `Gibbs, `Deviation, `Rare, `Uniform, `Sharp, `Transfers, `FiberPower, `Profiles, `Product, `Continuations, `DegreeEntropy, `Orders, `Contacts, `Signed, `Mixture].contains mod do continue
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
