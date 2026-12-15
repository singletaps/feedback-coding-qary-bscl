module

public import G5.BSCL.Model
public import BscFeedbackReliability.Analytics

/-!
# The BSC list transition and its dual exponent
-/

@[expose] public section

namespace G5.BSCL

open BscFeedbackReliability

open FeedbackListDecoding (totalWeight totalWeight_pos)

lemma weight_ge_three {L : ℕ} (hL : 1 ≤ L) : 3 ≤ (totalWeight L : ℝ) := by
  have h : 2 ^ 2 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw : 3 ≤ totalWeight L := by unfold totalWeight; omega
  exact_mod_cast hw

theorem exists_cut {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ a : ℝ, (totalWeight L : ℝ) < a ∧ B_func p a = zeroL L p := by
  let W := (totalWeight L : ℝ)
  have hw : 3 ≤ W := weight_ge_three hL
  have hw0 : 0 < W := by linarith
  have hκ : 0 < kappa p := kappa_pos hp0 hp1
  have hch_gt : 1 < Real.cosh (kappa p / W) := by
    rw [Real.cosh_eq]
    have hpos : 0 < kappa p / W := div_pos hκ hw0
    have hexp_ne : Real.exp (kappa p / W) ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.2 hpos)
    have hprod : Real.exp (kappa p / W) * Real.exp (-(kappa p / W)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : 0 < (Real.exp (kappa p / W) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hexp_ne)
    have hsum : 2 < Real.exp (kappa p / W) + Real.exp (-(kappa p / W)) := by
      have : Real.exp (kappa p / W) * (Real.exp (kappa p / W) + Real.exp (-(kappa p / W)) - 2) =
          (Real.exp (kappa p / W) - 1) ^ 2 := by nlinarith
      nlinarith [Real.exp_pos (kappa p / W)]
    linarith
  have hlg3 : 0 < logCosh (kappa p / W) := Real.log_pos hch_gt
  have hB3_lt : B_func p W < zeroL L p := by
    change _ < (logCosh (kappa p) - logCosh (kappa p / W)) / Real.log 2
    unfold B_func
    refine div_lt_div_of_pos_right ?_ log2_pos_denom
    nlinarith
  have hlim_gt : zeroL L p < logCosh (kappa p) / Real.log 2 := by
    change (logCosh (kappa p) - logCosh (kappa p / W)) / Real.log 2 < _
    refine div_lt_div_of_pos_right ?_ log2_pos_denom
    linarith
  have hev : ∀ᶠ a in Filter.atTop, zeroL L p < B_func p a :=
    (tendsto_B_func_atTop (p := p)).eventually (lt_mem_nhds hlim_gt)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let U := max M W
  have h3U : W ≤ U := le_max_right M W
  have hBU : zeroL L p < B_func p U := hM U (le_max_left M W)
  have hcont : ContinuousOn (B_func p) (Set.Icc W U) := fun a ha =>
    (hasDerivAt_B_func hp0 hp1 (by linarith [ha.1])).continuousAt.continuousWithinAt
  obtain ⟨aStar, haStar, heq⟩ := intermediate_value_Icc h3U hcont ⟨le_of_lt hB3_lt, le_of_lt hBU⟩
  have hgt3 : W < aStar := by
    rcases eq_or_lt_of_le haStar.1 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨aStar, hgt3, heq⟩

theorem unique_cut {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃! a : ℝ, 1 < a ∧ B_func p a = zeroL L p := by
  obtain ⟨a, h, e⟩ := exists_cut hL hp0 hp1
  have ha : 1 < a := by linarith [weight_ge_three hL]
  refine ⟨a, ⟨ha, e⟩, ?_⟩
  rintro b ⟨hb, he⟩
  exact (strictMonoOn_B_func hp0 hp1).injOn hb.le ha.le (he.trans e.symm)

lemma weak_duality (L : ℕ) {p R t a : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (_hRC : R < bscCapacity p)
    (ht0 : R / bscCapacity p ≤ t) (ht1 : t ≤ 1) (ha : 1 ≤ a) :
    min (zeroL L p) (B_func p a) - (a - 1) * R ≤
      (1 - t) * zeroL L p + t * spherePackingExp p (R / t) := by
  have hCpos : 0 < bscCapacity p := bscCapacity_pos hp0 hp1
  have htpos : 0 < t := lt_of_lt_of_le (div_pos hR0 hCpos) ht0
  have hRt_pos : 0 < R / t := div_pos hR0 htpos
  have hRt_leC : R / t ≤ bscCapacity p := by
    rw [div_le_iff₀ htpos]
    have := (div_le_iff₀ hCpos).mp ht0
    linarith
  -- Show `B(a) - (a - 1) * (R / t) ≤ S(R / t)`.
  have hS_ge : B_func p a - (a - 1) * (R / t) ≤ spherePackingExp p (R / t) := by
    rcases eq_or_lt_of_le hRt_leC with hEq | hLt
    · -- `R / t = C = R(1)`
      rw [hEq]
      have hS1 : spherePackingExp p (bscCapacity p) = 0 := by
        rw [← RParam_one hp0 hp1, spherePackingExp_RParam hp0 hp1 le_rfl, B_func_one]
        ring
      rw [hS1, ← RParam_one hp0 hp1]
      have hconc := B_func_le_tangent hp0 hp1 le_rfl ha
      rw [B_func_one] at hconc
      linarith
    · -- `0 < R / t < C`: pick `b > 1` with `R(b) = R / t`
      obtain ⟨b, hb1, hbEq⟩ := exists_unique_RParam_eq hp0 hp1 hRt_pos hLt
      rw [← hbEq, spherePackingExp_RParam hp0 hp1 (le_of_lt hb1)]
      have hconc := B_func_le_tangent hp0 hp1 (le_of_lt hb1) ha
      linarith
  have hmin1 : min (zeroL L p) (B_func p a) ≤ zeroL L p := min_le_left _ _
  have hmin2 : min (zeroL L p) (B_func p a) ≤ B_func p a := min_le_right _ _
  have h1mt : 0 ≤ 1 - t := by linarith
  have hcomb : min (zeroL L p) (B_func p a) ≤ (1 - t) * zeroL L p + t * B_func p a := by
    nlinarith
  have hmul : t * (B_func p a - (a - 1) * (R / t)) ≤ t * spherePackingExp p (R / t) :=
    mul_le_mul_of_nonneg_left hS_ge (le_of_lt htpos)
  have hcancel : t * ((a - 1) * (R / t)) = (a - 1) * R := by
    field_simp [ne_of_gt htpos]
  nlinarith [hcomb, hmul, hcancel]

theorem curve_eq_piecewise (L : ℕ) {p R aStar : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p)
    (haStar1 : 1 < aStar) (haStarEq : B_func p aStar = zeroL L p) :
    curve L p R =
      if R ≤ RParam p aStar then zeroL L p - (aStar - 1) * R
      else spherePackingExp p R := by
  have hCpos : 0 < bscCapacity p := bscCapacity_pos hp0 hp1
  have hRstar_pos : 0 < RParam p aStar := RParam_pos hp0 hp1 (le_of_lt haStar1)
  have hRstar_ltC : RParam p aStar < bscCapacity p := by
    rw [← RParam_one hp0 hp1]
    exact strictAntiOn_RParam hp0 hp1 (Set.mem_Ici.mpr le_rfl) (le_of_lt haStar1) haStar1
  have hbdd : BddBelow { val : ℝ | ∃ t ∈ Set.Icc (R / bscCapacity p) 1,
      val = (1 - t) * zeroL L p + t * spherePackingExp p (R / t) } := by
    refine ⟨min (zeroL L p) (B_func p 1) - (1 - 1) * R, ?_⟩
    rintro val ⟨t, ht, rfl⟩
    exact weak_duality L hp0 hp1 hR0 hRC ht.1 ht.2 le_rfl
  split_ifs with hle
  · -- Case 1: `R ≤ R_*` -> achieved by `t = R / R_*` and `a = a_*`
    refine le_antisymm ?_ ?_
    · let t0 := R / RParam p aStar
      have ht0_mem : t0 ∈ Set.Icc (R / bscCapacity p) 1 := by
        constructor
        · exact div_le_div_of_nonneg_left (le_of_lt hR0) hRstar_pos (le_of_lt hRstar_ltC)
        · exact (div_le_one hRstar_pos).2 hle
      have hRt0 : R / t0 = RParam p aStar := by
        dsimp [t0]; field_simp [ne_of_gt hR0, ne_of_gt hRstar_pos]
      have hval : (1 - t0) * zeroL L p + t0 * spherePackingExp p (R / t0) =
          zeroL L p - (aStar - 1) * R := by
        rw [hRt0, spherePackingExp_RParam hp0 hp1 (le_of_lt haStar1), haStarEq]
        dsimp [t0]
        field_simp [ne_of_gt hRstar_pos]
        ring
      rw [← hval]
      exact csInf_le hbdd ⟨t0, ht0_mem, rfl⟩
    · refine le_csInf ⟨(1 - 1) * zeroL L p + 1 * spherePackingExp p (R / 1),
        ⟨1, ⟨(div_le_one hCpos).2 (le_of_lt hRC), le_rfl⟩, rfl⟩⟩ ?_
      rintro val ⟨t, ht, rfl⟩
      have h := weak_duality L hp0 hp1 hR0 hRC ht.1 ht.2 (le_of_lt haStar1)
      rw [haStarEq, min_self] at h
      exact h
  · -- Case 2: `R_* < R < C` -> achieved by `t = 1` and `a_R ∈ (1, a_*]` with `R(a_R) = R`
    push Not at hle
    obtain ⟨aR, haR1, haREq⟩ := exists_unique_RParam_eq hp0 hp1 hR0 hRC
    have haR_le : aR ≤ aStar := by
      by_contra hgt; push Not at hgt
      have hlt := strictAntiOn_RParam hp0 hp1 (le_of_lt haStar1) (le_of_lt haR1) hgt
      linarith
    have hBaR_le : B_func p aR ≤ zeroL L p := by
      rw [← haStarEq]
      exact (strictMonoOn_B_func hp0 hp1).monotoneOn (le_of_lt haR1) (le_of_lt haStar1) haR_le
    refine le_antisymm ?_ ?_
    · have h1mem : (1 : ℝ) ∈ Set.Icc (R / bscCapacity p) 1 :=
        ⟨(div_le_one hCpos).2 (le_of_lt hRC), le_rfl⟩
      have hval : (1 - (1 : ℝ)) * zeroL L p + 1 * spherePackingExp p (R / 1) =
          spherePackingExp p R := by simp
      rw [← hval]
      exact csInf_le hbdd ⟨1, h1mem, rfl⟩
    · refine le_csInf ⟨(1 - 1) * zeroL L p + 1 * spherePackingExp p (R / 1),
        ⟨1, ⟨(div_le_one hCpos).2 (le_of_lt hRC), le_rfl⟩, rfl⟩⟩ ?_
      rintro val ⟨t, ht, rfl⟩
      have h := weak_duality L hp0 hp1 hR0 hRC ht.1 ht.2 (le_of_lt haR1)
      rw [min_eq_right hBaR_le] at h
      have hsr : B_func p aR - (aR - 1) * R = spherePackingExp p R := by
        rw [← haREq, spherePackingExp_RParam hp0 hp1 (le_of_lt haR1)]
      rw [hsr] at h
      exact h

lemma dual_witness {L : ℕ} (hL : 1 ≤ L) {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    ∃ a : ℝ, 1 ≤ a ∧ min (zeroL L p) (B_func p a) - (a - 1) * R = curve L p R := by
  obtain ⟨aStar, haStar3, haStarEq⟩ := exists_cut hL hp0 hp1
  have haStar1 : 1 < aStar := by linarith [weight_ge_three hL]
  rw [curve_eq_piecewise L hp0 hp1 hR0 hRC haStar1 haStarEq]
  split_ifs with hle
  · refine ⟨aStar, le_of_lt haStar1, ?_⟩
    rw [haStarEq, min_self]
  · push Not at hle
    obtain ⟨aR, haR1, haREq⟩ := exists_unique_RParam_eq hp0 hp1 hR0 hRC
    have haR_le : aR ≤ aStar := by
      by_contra hgt; push Not at hgt
      have hlt := strictAntiOn_RParam hp0 hp1 (le_of_lt haStar1) (le_of_lt haR1) hgt
      linarith
    have hBaR_le : B_func p aR ≤ zeroL L p := by
      rw [← haStarEq]
      exact (strictMonoOn_B_func hp0 hp1).monotoneOn (le_of_lt haR1) (le_of_lt haStar1) haR_le
    refine ⟨aR, le_of_lt haR1, ?_⟩
    rw [min_eq_right hBaR_le, ← haREq, spherePackingExp_RParam hp0 hp1 (le_of_lt haR1)]

theorem curve_eq_dual {L : ℕ} (hL : 1 ≤ L) {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) :
    curve L p R =
      sSup {v : ℝ | ∃ a : ℝ, 1 ≤ a ∧
        v = min (zeroL L p) (B_func p a) - (a - 1) * R} := by
  obtain ⟨a, ha, he⟩ := dual_witness hL hp0 hp1 hR0 hRC
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨a, ha, he.symm⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  apply le_csInf
  · have ht : R / bscCapacity p ≤ 1 := (div_le_one (bscCapacity_pos hp0 hp1)).2 hRC.le
    exact ⟨_, 1, ⟨ht, le_rfl⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact weak_duality L hp0 hp1 hR0 hRC ht.1 ht.2 hb

end G5.BSCL
