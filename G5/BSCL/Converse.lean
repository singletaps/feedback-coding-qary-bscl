module

public import G5.BSCL.Prefix
public import G5.BSCL.Curve

/-!
# List reliability converse via the prefix type and the suffix obstruction
-/

@[expose] public section

namespace G5.BSCL

open BscFeedbackReliability

open FeedbackListDecoding (totalWeight)

lemma converse_at_t {L : ℕ} (hL : 1 ≤ L) {p R t ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (_hRC : R < bscCapacity p)
    (ht0 : R / bscCapacity p ≤ t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      -(log2 (best L p n (msgCount n R))) / (n : ℝ) ≤
        (1 - t) * zeroL L p + t * spherePackingExp p (R / t) + ε := by
  have hCpos : 0 < bscCapacity p := bscCapacity_pos hp0 hp1
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hR0 hCpos) ht0
  have hRt_pos : 0 < R / t := div_pos hR0 ht_pos
  have hRt_leC : R / t ≤ bscCapacity p := by
    rw [div_le_iff₀ ht_pos]; linarith [(div_le_iff₀ hCpos).mp ht0]
  have hy0 : 0 ≤ 1 - R / t := by linarith [bscCapacity_lt_one hp0 hp1]
  have hy1 : 1 - R / t ≤ 1 := by linarith
  set z := h2InvLeft (1 - R / t)
  have hz_mem := h2InvLeft_mem hy0 hy1
  have hz_ge_p : p ≤ z := by
    by_contra hlt; push Not at hlt
    have hent := strictMonoOn_binEntropy hz_mem.1 ⟨le_of_lt hp0, le_of_lt hp1⟩ hlt
    rw [hz_mem.2] at hent
    unfold bscCapacity at hRt_leC
    linarith
  have hz_lt_half : z < 1 / 2 := by
    rcases eq_or_lt_of_le hz_mem.1.2 with hEq | hLt
    · have := hz_mem.2; rw [hEq, binEntropy_half] at this; linarith
    · exact hLt
  have hcont_kl : ContinuousAt (fun x => klBernBits x p) z :=
    (continuousOn_klBernBits hp0 (by linarith)).continuousAt
      (Ioo_mem_nhds (lt_of_lt_of_le hp0 hz_ge_p) (by linarith))
  have hδ_kl : ∃ δ > 0, ∀ x, |x - z| < δ → |klBernBits x p - klBernBits z p| < ε / (4 * t) := by
    rw [Metric.continuousAt_iff] at hcont_kl
    obtain ⟨δ, hδ, h⟩ := hcont_kl (ε / (4 * t)) (by positivity)
    exact ⟨δ, hδ, fun x hx => by simpa [Real.dist_eq] using h (by simpa [Real.dist_eq] using hx)⟩
  obtain ⟨δ, hδ, hkl_close⟩ := hδ_kl
  let z' := z + min (δ / 2) ((1 / 2 - z) / 2)
  have hz'_gt : z < z' := by
    dsimp [z']
    linarith [lt_min (half_pos hδ) (half_pos (by linarith : 0 < 1 / 2 - z))]
  have hz'_lt : z' < 1 / 2 := by
    dsimp [z']; linarith [min_le_right (δ / 2) ((1 / 2 - z) / 2)]
  have hz'_pos : 0 < z' := lt_trans (lt_of_lt_of_le hp0 hz_ge_p) hz'_gt
  have hz'_dist : |z' - z| < δ := by
    have hpos : 0 < z' - z := by linarith
    rw [abs_of_pos hpos]
    dsimp [z']
    linarith [min_le_left (δ / 2) ((1 / 2 - z) / 2)]
  have hent_gt : binEntropy z < binEntropy z' :=
    strictMonoOn_binEntropy hz_mem.1 ⟨le_of_lt hz'_pos, le_of_lt hz'_lt⟩ hz'_gt
  rw [hz_mem.2] at hent_gt
  set gap := R + t * binEntropy z' - t
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    have := mul_lt_mul_of_pos_left hent_gt ht_pos
    have hcancel : t * (1 - R / t) = t - R := by field_simp [ne_of_gt ht_pos]
    linarith
  have hcont_h2_z' : ContinuousAt binEntropy z' :=
    continuousOn_binEntropy.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hcont_kl_z' : ContinuousAt (fun x => klBernBits x p) z' :=
    (continuousOn_klBernBits hp0 (by linarith)).continuousAt (Ioo_mem_nhds hz'_pos (by linarith))
  let j : ℕ → ℕ := fun n => Nat.floor ((n : ℝ) * t)
  let k : ℕ → ℕ := fun n => Nat.floor ((j n : ℝ) * z')
  have hj_div : Filter.Tendsto (fun n : ℕ => (j n : ℝ) / (n : ℝ)) Filter.atTop (nhds t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Filter.Tendsto (fun n : ℕ => t - 1 / (n : ℝ)) Filter.atTop (nhds t) from by
        simpa using (tendsto_const_nhds (x := t)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * t)
      have : t - 1 / (n : ℝ) = ((n : ℝ) * t - 1) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
      rw [this, div_le_div_iff_of_pos_right hn_pos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (le_of_lt ht_pos))
      rw [div_le_iff₀ hn_pos]; linarith
  have hj_atTop : Filter.Tendsto (fun n : ℕ => (j n : ℝ)) Filter.atTop Filter.atTop := by
    have hmul := Filter.Tendsto.pos_mul_atTop ht_pos hj_div tendsto_natCast_atTop_atTop
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact div_mul_cancel₀ _ hn_ne
  have hk_div : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / (j n : ℝ)) Filter.atTop (nhds z') := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Filter.Tendsto (fun n : ℕ => z' - 1 / (j n : ℝ)) Filter.atTop (nhds z') from by
        simpa using (tendsto_const_nhds (x := z')).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hj_atTop))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
      have hj_pos : (0 : ℝ) < j n := by linarith
      have hlt := Nat.lt_floor_add_one ((j n : ℝ) * z')
      have : z' - 1 / (j n : ℝ) = ((j n : ℝ) * z' - 1) / (j n : ℝ) := by
        field_simp [ne_of_gt hj_pos]
      rw [this, div_le_div_iff_of_pos_right hj_pos]; linarith
    · filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
      have hj_pos : (0 : ℝ) < j n := by linarith
      have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (j n)) (le_of_lt hz'_pos))
      rw [div_le_iff₀ hj_pos]; linarith
  have hev_n1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hev_j_ge2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (j n : ℝ) :=
    hj_atTop.eventually (Filter.eventually_ge_atTop 2)
  have hev_k_pos : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ (k n : ℝ) := by
    have hk_atTop : Filter.Tendsto (fun n : ℕ => (k n : ℝ)) Filter.atTop Filter.atTop := by
      have hmul := Filter.Tendsto.pos_mul_atTop hz'_pos hk_div hj_atTop
      refine hmul.congr' ?_
      filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
      exact div_mul_cancel₀ _ (by linarith)
    exact hk_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hev_k_lt_j : ∀ᶠ n : ℕ in Filter.atTop, (k n : ℝ) / (j n : ℝ) < 1 / 2 :=
    hk_div.eventually (gt_mem_nhds hz'_lt)
  let U : ℝ := (totalWeight L : ℝ) - 1
  have hu : 0 < U := by unfold U; linarith [weight_ge_three hL]
  have hev_exp_margin : ∀ᶠ n : ℕ in Filter.atTop,
      R + ((j n : ℝ) / (n : ℝ)) * binEntropy ((k n : ℝ) / (j n : ℝ)) -
          ((j n : ℝ) / (n : ℝ)) ≥ gap / 2 := by
    have htend : Filter.Tendsto (fun n : ℕ =>
        R + ((j n : ℝ) / (n : ℝ)) * binEntropy ((k n : ℝ) / (j n : ℝ)) - ((j n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds gap) := by
      exact ((tendsto_const_nhds.add (hj_div.mul (hcont_h2_z'.tendsto.comp hk_div))).sub hj_div)
    exact htend.eventually (Ici_mem_nhds (by linarith : gap / 2 < gap))
  have hev_subexp_kill : ∀ᶠ n : ℕ in Filter.atTop,
      log2 (2 * U * ((n : ℝ) + 1)) / (n : ℝ) ≤ gap / 2 := by
    have h0 := tendsto_log2_linear_div_n (show 0 < 1 / U by positivity)
    have hrew : (fun n : ℕ => log2 (2 * ((n : ℝ) + 1) / (1/U)) / (n : ℝ)) =
        fun n : ℕ => log2 (2 * U * ((n : ℝ) + 1)) / (n : ℝ) := by
      ext n
      rw [div_div_eq_mul_div, div_one, mul_right_comm]
    rw [hrew] at h0
    exact h0.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < gap / 2))
  have hev_main_exp : ∀ᶠ n : ℕ in Filter.atTop,
      (1 - (j n : ℝ) / (n : ℝ)) * zeroL L p +
        ((j n : ℝ) / (n : ℝ)) * klBernBits ((k n : ℝ) / (j n : ℝ)) p ≤
      (1 - t) * zeroL L p + t * klBernBits z' p + ε / 4 := by
    have htend : Filter.Tendsto (fun n : ℕ =>
        (1 - (j n : ℝ) / (n : ℝ)) * zeroL L p +
          ((j n : ℝ) / (n : ℝ)) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)
        Filter.atTop (nhds ((1 - t) * zeroL L p + t * klBernBits z' p)) :=
      ((tendsto_const_nhds.sub hj_div).mul tendsto_const_nhds).add
        (hj_div.mul (hcont_kl_z'.tendsto.comp hk_div))
    exact htend.eventually (Iic_mem_nhds (by linarith :
      (1 - t) * zeroL L p + t * klBernBits z' p <
      (1 - t) * zeroL L p + t * klBernBits z' p + ε / 4))
  have hev_prefactor : ∀ᶠ n : ℕ in Filter.atTop,
      log2 (2 * ((n : ℝ) + 1) / pref L p n) / (n : ℝ) ≤ ε / 4 :=
    (pref_tendsto L p).eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  filter_upwards [hev_n1, hev_j_ge2, hev_k_pos, hev_k_lt_j, hev_exp_margin,
    hev_subexp_kill, hev_main_exp, hev_prefactor] with
    n hn1 hj2 hk1 hkj_half hmargin hkill hmain hpref
  have hc_pos := pref_pos L p n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hj_le_n : j n ≤ n := by
    have hle : (j n : ℝ) ≤ (n : ℝ) * t :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (le_of_lt ht_pos))
    have hle' : (j n : ℝ) ≤ (n : ℝ) := le_trans hle (mul_le_of_le_one_right (Nat.cast_nonneg n) ht1)
    exact Nat.cast_le.mp hle'
  have hk_pos_nat : 0 < k n := by
    have : (0 : ℝ) < (k n : ℝ) := by linarith
    exact Nat.cast_pos.mp this
  have hj_pos : (0 : ℝ) < j n := by linarith
  have hk_lt_j : k n < j n := by
    have hlt : (k n : ℝ) < (j n : ℝ) := by
      have := (div_lt_iff₀ hj_pos).mp hkj_half
      linarith
    exact Nat.cast_lt.mp hlt
  have hm_ge1 : 1 ≤ msgCount n R := by
    unfold msgCount
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_pos_of_pos (by norm_num) _
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos |>.ne')
  have hm_ge_pow : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (msgCount n R : ℝ) := Nat.le_ceil _
  have hm_pos : (0 : ℝ) < msgCount n R := Nat.cast_pos.2 (by omega)
  have hhalf_choose : (1 / 2 : ℝ) * (Nat.choose (j n) (k n) : ℝ) ≤
      (Nat.choose (j n) (k n) : ℝ) - (U * (2 : ℝ) ^ (j n)) / (msgCount n R : ℝ) := by
    have hch := choose_ge_two_pow_entropy hk_pos_nat hk_lt_j
    have h4j_le : (2 * U) * ((j n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * R + (j n : ℝ) *
        binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ)) := by
      have hj_le_r : (j n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_le_n
      have h4j : (2 * U) * ((j n : ℝ) + 1) ≤ (2 * U) * ((n : ℝ) + 1) := by gcongr
      have hlog_4j : log2 ((2 * U) * ((j n : ℝ) + 1)) ≤ (n : ℝ) * (gap / 2) := by
        have h1 : log2 ((2 * U) * ((j n : ℝ) + 1)) ≤ log2 ((2 * U) * ((n : ℝ) + 1)) :=
          log2_le_log2 (by positivity) h4j
        have h2 := (div_le_iff₀ hn_pos).mp hkill
        linarith
      have hexp_ge : (n : ℝ) * (gap / 2) ≤
          (n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hmargin (le_of_lt hn_pos)
        have hrew : (n : ℝ) * (R + (j n : ℝ) / (n : ℝ) * binEntropy ((k n : ℝ) /
            (j n : ℝ)) - (j n : ℝ) / (n : ℝ)) =
            (n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        linarith
      have hlog_le : log2 ((2 * U) * ((j n : ℝ) + 1)) ≤
          (n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ) :=
        le_trans hlog_4j hexp_ge
      have h2pow_eq : (2 : ℝ) ^ log2 ((2 * U) * ((j n : ℝ) + 1)) = (2 * U) * ((j n : ℝ) + 1) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        unfold log2
        rw [mul_div_cancel₀ _ (ne_of_gt log2_pos_denom), Real.exp_log (by positivity)]
      rw [← h2pow_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    have hdiv_le : 2 * ((U * (2 : ℝ) ^ (j n)) / (msgCount n R : ℝ)) ≤
        (1 : ℝ) / ((j n : ℝ) + 1) * (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ))) := by
      have h1 : 2 * ((U * (2 : ℝ) ^ (j n)) / (msgCount n R : ℝ)) ≤
          (2 * U) * (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) := by
        have hm_inv : ((msgCount n R : ℝ))⁻¹ ≤ ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hm_ge_pow
        have hpow_j : (U * (2 : ℝ) ^ (j n)) = U * (2 : ℝ) ^ (j n : ℝ) := by
          rw [Real.rpow_natCast]
        have hsub : (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) =
            (2 : ℝ) ^ (j n : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
        rw [div_eq_mul_inv, hpow_j, hsub]
        have hnn : 0 ≤ (2 * U) * (2 : ℝ) ^ (j n : ℝ) := by positivity
        calc 2 * (U * (2 : ℝ) ^ (j n : ℝ) * (msgCount n R : ℝ)⁻¹)
            = (2 * U) * (2 : ℝ) ^ (j n : ℝ) * (msgCount n R : ℝ)⁻¹ := by ring
          _ ≤ (2 * U) * (2 : ℝ) ^ (j n : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹ :=
              mul_le_mul_of_nonneg_left hm_inv hnn
          _ = (2 * U) * ((2 : ℝ) ^ (j n : ℝ) * ((2 : ℝ) ^ ((n : ℝ) * R))⁻¹) := by ring
      refine le_trans h1 ?_
      have hj1_pos : (0 : ℝ) < (j n : ℝ) + 1 := by positivity
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hj1_pos]
      have hprod : (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) *
          (2 : ℝ) ^ ((n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ)) =
          (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      calc (2 * U) * (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) * ((j n : ℝ) + 1)
          = (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) * ((2 * U) * ((j n : ℝ) + 1)) := by ring
        _ ≤ (2 : ℝ) ^ ((j n : ℝ) - (n : ℝ) * R) *
            (2 : ℝ) ^ ((n : ℝ) * R + (j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ)) - (j n : ℝ)) :=
            mul_le_mul_of_nonneg_left h4j_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
        _ = (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((k n : ℝ) / (j n : ℝ))) := hprod
    linarith
  have hpe_lb :
      (pref L p n / (2 * ((n : ℝ) + 1))) *
        (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroL L p +
          (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) ≤
      best L p n (msgCount n R) := by

    have hlem3 := finite_converse (L := L) (k := k n)
        (by omega : 0 < msgCount n R) hj_le_n hp0 hp1
    have hlem2 := pref_lower hp0 hp1 L n (j n)
    have hch_bsc := choose_mul_bsc_ge hp0 (by linarith) hk_pos_nat hk_lt_j
    have hmax_ge : (1 / 2 : ℝ) * (Nat.choose (j n) (k n) : ℝ) ≤
        max 0 ((Nat.choose (j n) (k n) : ℝ) - (U * (2 : ℝ) ^ (j n)) / (msgCount n R : ℝ)) :=
      le_trans hhalf_choose (le_max_right _ _)
    have h1mp : 0 ≤ 1 - p := by linarith
    have hpk_nn : 0 ≤ p ^ k n * (1 - p) ^ (j n - k n) :=
        mul_nonneg (pow_nonneg (le_of_lt hp0) _) (pow_nonneg h1mp _)
    have hstep1 :
        (pref L p n * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroL L p)) *
          ((1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
            (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)))) ≤
        lower L p (n - j n) * p ^ k n * (1 - p) ^ (j n - k n) *
          max 0 ((Nat.choose (j n) (k n) : ℝ) - (U * (2 : ℝ) ^ (j n)) / (msgCount n R : ℝ)) := by
      have hA : (pref L p n * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroL L p)) ≤
          lower L p (n - j n) := hlem2
      have hB : (1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
            (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))) ≤
          p ^ k n * (1 - p) ^ (j n - k n) *
            max 0 ((Nat.choose (j n) (k n) : ℝ) - (U * (2 : ℝ) ^ (j n)) / (msgCount n R : ℝ)) := by
        calc (1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
              (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)))
            ≤ (1 / 2 : ℝ) * ((Nat.choose (j n) (k n) : ℝ) * p ^ k n * (1 - p) ^ (j n - k n)) :=
              mul_le_mul_of_nonneg_left hch_bsc (by norm_num)
          _ = p ^ k n * (1 - p) ^ (j n - k n) * ((1 / 2 : ℝ) *
              (Nat.choose (j n) (k n) : ℝ)) := by ring
          _ ≤ p ^ k n * (1 - p) ^ (j n - k n) *
              max 0 ((Nat.choose (j n) (k n) : ℝ) - (U * (2 : ℝ) ^ (j n)) / (msgCount n R : ℝ)) :=
              mul_le_mul_of_nonneg_left hmax_ge hpk_nn
      have hA_nn : 0 ≤ pref L p n * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroL L p) := by
        positivity
      have hB_nn : 0 ≤ (1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
            (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))) := by positivity
      calc (pref L p n * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroL L p)) *
            ((1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
              (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))))
          ≤ lower L p (n - j n) *
            (p ^ k n * (1 - p) ^ (j n - k n) *
              max 0 ((Nat.choose (j n) (k n) : ℝ) - (U * (2 : ℝ) ^ (j n)) / (msgCount n R : ℝ))) :=
            mul_le_mul hA hB hB_nn (lower_pos L p (n - j n)).le
        _ = _ := by ring
    have hj_le_nR : (j n : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (j n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_le_n; linarith
    have hfrac_le : pref L p n / (2 * ((n : ℝ) + 1)) ≤ pref L p n /
        (2 * ((j n : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (le_of_lt hc_pos) (by positivity) (by linarith)
    have hpow_comb :
        (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroL L p) *
          (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) =
        (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroL L p +
          (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hstep0 :
        (pref L p n / (2 * ((n : ℝ) + 1))) *
          (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroL L p +
            (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) ≤
        (pref L p n * (2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroL L p)) *
          ((1 / 2 : ℝ) * ((1 : ℝ) / ((j n : ℝ) + 1) *
            (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)))) := by
      calc (pref L p n / (2 * ((n : ℝ) + 1))) *
            (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroL L p +
              (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))
          ≤ (pref L p n / (2 * ((j n : ℝ) + 1))) *
            (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroL L p +
              (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) :=
            mul_le_mul_of_nonneg_right hfrac_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
        _ = (pref L p n / (2 * ((j n : ℝ) + 1))) *
            ((2 : ℝ) ^ (-((n - j n : ℕ) : ℝ) * zeroL L p) *
             (2 : ℝ) ^ (-((j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p))) := by rw [← hpow_comb]
        _ = _ := by
            have hj1ne : (j n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hj1ne]
    exact le_trans hstep0 (le_trans hstep1 hlem3)
  have hlb_pos : 0 < (pref L p n / (2 * ((n : ℝ) + 1))) *
      (2 : ℝ) ^ (-(((n - j n : ℕ) : ℝ) * zeroL L p +
        (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p)) := by positivity
  have hlog_le := log2_le_log2 hlb_pos hpe_lb
  rw [log2_mul (by positivity) (by positivity), log2_two_rpow] at hlog_le
  have hlog_neg_pref : -log2 (pref L p n / (2 * ((n : ℝ) + 1))) =
      log2 (2 * ((n : ℝ) + 1) / pref L p n) := by
    rw [log2_div (ne_of_gt hc_pos) (by positivity), log2_div (by positivity) (ne_of_gt hc_pos)]
    ring
  have hdiv_n : -(log2 (best L p n (msgCount n R))) / (n : ℝ) ≤
      log2 (2 * ((n : ℝ) + 1) / pref L p n) / (n : ℝ) +
      (((n - j n : ℕ) : ℝ) * zeroL L p +
        (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p) / (n : ℝ) := by
    rw [← add_div, ← hlog_neg_pref]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  have hsub_cast : (((n - j n : ℕ) : ℝ) * zeroL L p +
      (j n : ℝ) * klBernBits ((k n : ℝ) / (j n : ℝ)) p) / (n : ℝ) =
      (1 - (j n : ℝ) / (n : ℝ)) * zeroL L p +
        ((j n : ℝ) / (n : ℝ)) * klBernBits ((k n : ℝ) / (j n : ℝ)) p := by
    rw [Nat.cast_sub hj_le_n]
    field_simp [ne_of_gt hn_pos]
  rw [hsub_cast] at hdiv_n
  have hkl_z'_le : t * klBernBits z' p ≤ t * klBernBits z p + ε / 4 := by
    have h1 := hkl_close z' hz'_dist
    have h2 : klBernBits z' p - klBernBits z p < ε / (4 * t) := (abs_lt.mp h1).2
    have h3 := mul_lt_mul_of_pos_left h2 ht_pos
    have h4 : t * (ε / (4 * t)) = ε / 4 := by field_simp [ne_of_gt ht_pos]
    linarith
  have hS_eq : spherePackingExp p (R / t) = klBernBits z p := rfl
  rw [hS_eq]
  linarith

/-- Asymptotic converse. For every `0 < p < 1/2`,
`0 < R < C(p)`, and `ε > 0`, eventually
`-(log2 (best L p n (msgCount n R))) / n ≤ curve L p R + ε`. -/
theorem converse {L : ℕ} (hL : 1 ≤ L) {p R ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      -(log2 (best L p n (msgCount n R))) / (n : ℝ) ≤ curve L p R + ε := by
  have hCpos : 0 < bscCapacity p := bscCapacity_pos hp0 hp1
  have hne : ({ val : ℝ | ∃ t ∈ Set.Icc (R / bscCapacity p) 1,
      val = (1 - t) * zeroL L p + t * spherePackingExp p (R / t) }).Nonempty :=
    ⟨(1 - 1) * zeroL L p + 1 * spherePackingExp p (R / 1),
      1, ⟨(div_le_one hCpos).2 (le_of_lt hRC), le_rfl⟩, rfl⟩
  have hlt : curve L p R < curve L p R + ε / 2 := by linarith
  obtain ⟨val, ⟨t, ht, rfl⟩, hval_lt⟩ := exists_lt_of_csInf_lt hne hlt
  filter_upwards [converse_at_t hL hp0 hp1 hR0 hRC ht.1 ht.2 (half_pos hε)] with n hn
  linarith

end G5.BSCL
