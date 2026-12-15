module

public import G5.BSCL.Achievability
public import G5.BSCL.Converse

/-!
# G5-BSCL. Reliability for a fixed list with noiseless feedback

The message count is the ceiling of $2^{nR}$. The list bound $L$ is fixed before
the block length tends to infinity. The two inequalities prove an ordinary limit.
-/

@[expose] public section

namespace G5.BSCL

open BscFeedbackReliability
open FeedbackListDecoding (totalWeight bscExponent)

theorem exact_bscl_reliability {L : ℕ} (hL : 1 ≤ L) {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    Filter.Tendsto (fun n : ℕ => -log2 (best L p n (msgCount n R)) / n)
      Filter.atTop (nhds (curve L p R)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h := (converse hL hp0 hp1 hR0 hRC (half_pos hε)).and
    (achievability hL hp0 hp1 hR0 hRC (half_pos hε))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hu, hl⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- One cut works simultaneously for all interior rates. -/
theorem exact_bscl_piecewise {L : ℕ} (hL : 1 ≤ L) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ a : ℝ, (totalWeight L : ℝ) < a ∧ B_func p a = zeroL L p ∧
      0 < RParam p a ∧ RParam p a < bscCapacity p ∧
      spherePackingExp p (RParam p a) = zeroL L p - (a - 1) * RParam p a ∧
      ∀ R : ℝ, 0 < R → R < bscCapacity p →
        Filter.Tendsto (fun n : ℕ => -log2 (best L p n (msgCount n R)) / n)
          Filter.atTop (nhds (if R ≤ RParam p a then zeroL L p - (a-1)*R
                              else spherePackingExp p R)) := by
  obtain ⟨a, ha, he⟩ := exists_cut hL hp0 hp1
  have ha' : 1 < a := by linarith [weight_ge_three hL]
  refine ⟨a, ha, he, RParam_pos hp0 hp1 ha'.le, ?_, ?_, ?_⟩
  · rw [← RParam_one hp0 hp1]
    exact strictAntiOn_RParam hp0 hp1 (Set.mem_Ici.mpr le_rfl) ha'.le ha'
  · rw [spherePackingExp_RParam hp0 hp1 ha'.le, he]
  · intro R hR0 hRC
    rw [← curve_eq_piecewise L hp0 hp1 hR0 hRC ha' he]
    exact exact_bscl_reliability hL hp0 hp1 hR0 hRC

/-- The intercept is the G3 exponent converted from nats to bits. -/
theorem intercept_bits (L : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    zeroL L p = bscExponent L p / Real.log 2 := by
  unfold bscExponent
  rw [← zeroL_base L hp0 hp1, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have := log2_pos_denom
  field_simp

/-- Specializing the limiting formula to one output recovers G4-BSC. -/
theorem curve_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ) :
    curve 1 p R = tangentBound p R := by
  have hz : zeroL 1 p = zeroRateExp p := by
    rw [zeroRateExp_eq_logCosh hp0 hp1]
    norm_num [zeroL, totalWeight]
  unfold curve tangentBound
  rw [hz]

end G5.BSCL
