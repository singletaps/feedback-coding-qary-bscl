module

import G5
import Lean.Util.CollectAxioms

/-!
# G5 statement checks and dependency audit

This file is outside the library import graph. The command at the end
checks every module entry in the three local libraries.
-/

namespace G5.Qary

/-- Ternary alphabet, one output label, 20% substitutions. -/
example : Filter.Tendsto
    (fun n : ℕ => Real.log (messages 3 2 n (1/5) : ℝ) / (n * Real.log 3))
    Filter.atTop (nhds (1 - qEntropy 3 (1/5))) := by
  have h := exact_unique_decoding (q := 3) le_rfl (e := 1/5) (by norm_num)
  norm_num at h
  exact h

/-- First admissible alphabet with two output labels. -/
example : ∃! y : ℝ, Root 5 3 y := unique_root (by decide) (by decide)

/-- A list of two can always cover the two labels. -/
example (n : ℕ) (e : ℝ) : Admissible 5 3 n e 2 :=
  small_wins (by decide) (by decide) n _ _

end G5.Qary

namespace G5.BSCL

open BscFeedbackReliability

/-- A full list has zero miss probability. -/
example {m n L : ℕ} (hm : m ≤ L) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    best L p n m = 0 := by
  let enc : FeedbackEncoder m n := fun _ _ _ => false
  let dec : ListRule L m n := fun _ => ⟨Finset.univ, by simpa using hm⟩
  apply le_antisymm _ (le_best (fun f g => miss_nn hp0 hp1 f g))
  apply le_trans (best_le hp0 hp1 enc dec)
  simp [miss, dec]

/-- With one allowed label, G5 recovers the G4 exponent for every interior rate. -/
example {p R : ℝ} (h0 : 0 < p) (h1 : p < 1/2) (hr : 0 < R) (hc : R < bscCapacity p) :
    Filter.Tendsto (fun n : ℕ => -log2 (best 1 p n (msgCount n R)) / n)
      Filter.atTop (nhds (tangentBound p R)) := by
  rw [← curve_one h0 h1]
  exact exact_bscl_reliability le_rfl h0 h1 hr hc

end G5.BSCL

#print axioms G5.Qary.finite_achievability
#print axioms G5.Qary.achievable
#print axioms G5.Qary.wins_iff_strategy
#print axioms G5.Qary.admissible_iff_exists_decoder
#print axioms G5.Qary.converse
#print axioms G5.Qary.unique_root
#print axioms G5.Qary.linear_target
#print axioms G5.Qary.entropy_target
#print axioms G5.Qary.finite_converse
#print axioms G5.Qary.full_ball_converse
#print axioms G5.Qary.limit_nats
#print axioms G5.Qary.exact_qary_capacity
#print axioms G5.Qary.exact_qary_piecewise
#print axioms G5.Qary.exact_unique_decoding
#print axioms G5.Qary.heavy_packing
#print axioms G5.Qary.light_packing
#print axioms G5.Qary.assign
#print axioms G5.Qary.one_step
#print axioms G5.Qary.capacity_eq_inf
#print axioms G5.Qary.capacity_eq_dual

#print axioms G5.BSCL.finite_achievability
#print axioms G5.BSCL.achievability
#print axioms G5.BSCL.converse
#print axioms G5.BSCL.exists_cut
#print axioms G5.BSCL.unique_cut
#print axioms G5.BSCL.curve_eq_piecewise
#print axioms G5.BSCL.curve_eq_dual
#print axioms G5.BSCL.exact_bscl_reliability
#print axioms G5.BSCL.exact_bscl_piecewise
#print axioms G5.BSCL.intercept_bits
#print axioms G5.BSCL.curve_one
#print axioms G5.BSCL.expurgation
#print axioms G5.BSCL.maximal_sandwich
#print axioms G5.BSCL.exact_bscl_maximal
#print axioms G5.BSCL.best_attained
#print axioms G5.BSCL.finite_converse
#print axioms G5.BSCL.split_step
#print axioms G5.BSCL.pot_step
#print axioms G5.BSCL.few_exceptions
#print axioms G5.BSCL.tail_cover
#print axioms G5.BSCL.leaf_bound

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names := ({} : NameSet)
  let mut mods : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if #[`G5, `BscFeedbackReliability, `FeedbackListDecoding].any (·.isPrefixOf mod) then
      mods := mods + 1
      for name in data.constNames do
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do throwError m!"Unexpected dependency {dep} in {name}"
        names := names.insert name
  if names.isEmpty then throwError "No local declarations found"
  logInfo m!"PASS  {mods} modules, {names.toList.length} declarations within the allowlist"
