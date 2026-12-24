"""Clean compilation, audit and module-by-module kernel replay."""
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULES = (ROOT/"modules.txt").read_text().splitlines()
TARGETS = set("""cross_entropy data_processing layer_bound certificate certify_cut transfer changed_bound observed_nonneg gibbs moment tail event_profile moment_forces_mean Rows.generated Rows.scheme Rows.rare_bound Rows.tail_witness Rows.moment_witness cut_addTop fiber_log fiber_power Pieces.generated Pieces.scheme Pieces.formula Pieces.counts Pieces.origin_loss Pieces.pair_scheme Pieces.pair_loss Pieces.event_size supply_pair supply_key supply_law gap_le local_attained order_bound order_attained Contact.all_obey Contact.relevant Contact.raw Contact.exact_contact Contact.union_bounds log_sum signed_test form_blend rigid simultaneous ordinary_sum certify_ordinary forced_sum certify_forced seven_forced seven_exact certified_fiber_power cost_isGreatest level_incr Model.s_incr Model.reweight_H typeLoss_limit joint_type cone_add cone_convex spike valid_iff nonneg_of_cost_zero one_observation tail_bounds joint_losses joint_losses_tables least_formula least_dual convex_probability price_formula exists_mixture several_observation several_rate max_failure max_failure_moment price_program several_tail_bounds Model.H_submodular cone_submodular unitMin_least topCost_greatest full_fibers fibers_unbounded regular_power regular_approach row_approach nonpositive_exponent nonnegative_exponent pairTwo_exponent pairTwo_regular cross_power validity_test entropy_term_wins max_flow_certifies exact_certificate min_cut_up min_cut_selects Flow.unused cost_listed cost_cut cut_selection flow_certificate exists_certificate tops_cover cut_table binary_loss twin_joint zhang_yeung zy_information cost_condInfo cost_info info_loss zyLeft_values zyLeft_total zy_negative_total cost_zy zy_moment zy_tops six_critical six_above fifths_least four_submodular four_least four_occurs four_classical fifths_rows coupled_eq localRate_continuous globalRate_continuous localRate_smul globalRate_smul stat_bound stat_slack stat_attained max_attained entropy_le_card couple extract kernel_mean join_row union_local union_global merge_local merge_global merge_root merge_size mark_obeys realize_degrees degree_profiles degree_profiles_exact signed_growth signed_degrees signed_degrees_full signed_degrees_reduced Model.stat_empty Model.stat_size Model.Table.degLog_loss Model.curve_greatest Model.curve_convex Model.curve_lipschitz curve_query order_cover curve_union root_alone separate_suppliers diagonal_choice uniform_curves negative_square mean_abs Model.support_negative Model.support_abs Model.support_rigid Model.support_tail Model.support_zero polytope_bound polytope_tail polytope_zero face_hull polytope_rigid constant_loss forced_continuations not_attained pair_info pair_probability pair_mean pair_abs pairMean_limit pairAbs_limit biased_bit leave_one_out omit_words_prod sum_roots small_fibers boxes_attain single_row_rate weighted_spike joint_losses_within one_column_laws one_column_tables one_column_bound chain_upper chain_link chain_exact table_conditional_entropy table_conditional_information table_pair table_zhang_yeung kernel_entropy fresh_sum fresh_mem valid_fresh fresh_test""".split())


def need(condition, message):
    if not condition:
        raise SystemExit(message)


def listing():
    files = {Path(name.replace(".", "/") + ".lean") for name in MODULES}
    actual = {path.relative_to(ROOT/"lean") for path in ROOT.rglob("*.lean")
              if not set(path.relative_to(ROOT).parts) & {".lake", ".git"}}
    need(actual == files and len(files) == len(MODULES) == 53, "unexpected Lean input set")
    for path in sorted(files):
        src = (ROOT/"lean"/path).read_text()
        need(not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|opaque|sorryAx)\b"
                           r"|^\s*axiom\b", src, re.M), f"check disallowed term in {path}")
        need("run_cmd" not in src or path.name == "Audit.lean", f"check command in {path}")
    return files


def run(*args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    need(result.returncode == 0, f"failed command {args}")
    return result.stdout


def main():
    files = listing()
    need(os.environ.get("LEAN_PATH"), "use lake env or a prepared Lean environment")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    lean, kernel = (prefix/"bin"/tool for tool in ("lean", "leanchecker"))
    version = run(lean, "--version", cwd=ROOT, env=os.environ)
    need("version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
         "Lean revision mismatch")
    with tempfile.TemporaryDirectory(prefix="entropy-") as tmp:
        stage = Path(tmp).resolve()
        for src in sorted(files):
            (stage/src).parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT/"lean"/src, stage/src)
        paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
        paths = [p for p in paths if p not in (ROOT, ROOT/".lake/build/lib/lean", ROOT/"lean")]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [stage, *paths])))
        for name in MODULES:
            print("compiling", name, flush=True)
            stem = name.replace(".", "/")
            out = run(lean, "-DwarningAsError=true", "-o", stem+".olean", stem+".lean",
                      cwd=stage, env=env)
            need(all(w not in out for w in ("sorryAx", "warning:", "declaration uses")), name)
            if name == "Audit":
                audited = re.findall(r"^Deviation\.([\w.]+) depends on axioms \[(.*?)\]$", out, re.M)
                need(len(audited) == len(TARGETS) and {n for n, a in audited} == TARGETS,
                     "endpoint set mismatch")
                need(all(set(a.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}
                         for n, a in audited), "axiom mismatch")
                need("Checked 1275 project declarations" in out, "dependency count mismatch")
                need("Checked 107 required transitive dependencies" in out, "link mismatch")
                modules = re.search(r"project declarations in modules \[([^\]]+)\]", out)
                need(modules and set(re.split(r",\s*", modules.group(1))) == set(MODULES[1:-1]),
                     "module dependency mismatch")
        env["LEAN_NUM_THREADS"] = "1"
        for name in MODULES:
            out = run(kernel, "-v", name, cwd=stage, env=env)
            need(out.splitlines() == ["replaying " + name], f"wrong replay set for {name}")
    print(f"PASS compiled and replayed {len(MODULES)} modules. Audited {len(TARGETS)} endpoints.")


if __name__ == "__main__":
    main()
