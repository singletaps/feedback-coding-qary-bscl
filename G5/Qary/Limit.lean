module

public import G5.Qary.Curve

/-!
# Matching bounds and both endpoints

All rates in this file are measured in nats. We also handle the case
e = 0 and prove zero rate at and beyond the critical error fraction.
-/

@[expose] public section

namespace G5.Qary

open Filter BscFeedbackReliability

variable {q K : ℕ} {y e t α lam H R : ℝ}

lemma matched (hk : 2 ≤ K) (hc : 2*K ≤ q+1) (he : 0 ≤ e)
    (ht : 0 < t) (htr : t < radius K) (ha : 0 < α) (ha1 : α ≤ 1)
    (hfit : radius K - e ≤ α * (radius K - t))
    (hl : 0 < lam) (hT : Target q (cap K) lam H)
    (hlo : (1-e-H)*lam = R) (hup : α * entropyRate q t = R) :
    Tendsto (rate q K e) atTop (nhds R) := by
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := exists_between hr
    filter_upwards [achievable hk hc hT hl he (hu'.trans_eq hlo.symm)] with n hn
    exact hu.trans_le hn
  · exact converse hk (by omega) ht htr ha ha1 hfit (hup.trans_lt hr)

lemma low_limit (hk : 2 ≤ K) (hc : 2*K ≤ q+1) (hy : Root q K y)
    (he : 0 < e) (hcut : e ≤ junction q K y) :
    Tendsto (rate q K e) atTop (nhds (entropyRate q e)) := by
  have hq : 2 ≤ q := by omega
  obtain ⟨lam, H, hl, hT, hval⟩ := entropy_target hk hq hy he hcut
  exact matched hk hc he.le he (hcut.trans_lt (junction_lt hk hq hy)) one_pos le_rfl
    (by simp) hl hT hval (one_mul _)

lemma line_limit (hk : 2 ≤ K) (hc : 2*K ≤ q+1) (hy : Root q K y)
    (hcut : junction q K y ≤ e) (he : e < radius K) :
    Tendsto (rate q K e) atTop (nhds ((radius K-e)*slope K y)) := by
  have hq : 2 ≤ q := by omega
  have ht := junction_pos hq hy
  have htr := junction_lt hk hq hy
  have hd := sub_pos.mpr htr
  let α := (radius K-e) / (radius K-junction q K y)
  have ha : 0 < α := div_pos (sub_pos.mpr he) hd
  have ha1 : α ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hf : α * (radius K-junction q K y) = radius K-e := div_mul_cancel₀ _ hd.ne'
  refine matched hk hc (ht.le.trans hcut) ht htr ha ha1 hf.symm.le
    (slope_pos hk hy) (linear_target hk hy) ?_ ?_
  · unfold radius; ring
  · rw [entropy_junction hk hq hy, ← mul_assoc, hf]

lemma high_limit (hk : 2 ≤ K) (hq : 2 ≤ q) (he : radius K ≤ e) :
    Tendsto (rate q K e) atTop (nhds 0) := by
  have hp : 0 < radius K := by
    have h : 1 < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
    exact sub_pos.2 ((div_lt_one (by linarith : 0 < (K : ℝ))).2 h)
  refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall (fun n =>
    hr.trans_le (rate_nonneg (by omega) hk e n)), fun r hr => ?_⟩
  let t := radius K / 2
  have ht : t < radius K := half_lt_self hp
  let u := |entropyRate q t| + 1
  have hu : 0 < u := by unfold u; positivity
  let α := min 1 (r/u)
  have ha : 0 < α := lt_min one_pos (div_pos hr hu)
  have hfit : radius K - e ≤ α * (radius K-t) :=
    (sub_nonpos.mpr he).trans (mul_nonneg ha.le (sub_nonneg.mpr ht.le))
  apply converse hk hq (half_pos hp) ht ha (min_le_left _ _) hfit
  have h := (le_div_iff₀ hu).mp (show α ≤ r/u from min_le_right _ _)
  have hh : entropyRate q t < u := by unfold u; linarith [le_abs_self (entropyRate q t)]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hh ha) h

lemma entropy_continuous (q : ℕ) : ContinuousOn (entropyRate q) (Set.Icc 0 1) := by
  unfold entropyRate
  exact (continuousOn_const.sub (continuousOn_binEntropy.mul continuousOn_const)).sub
    (continuousOn_id.mul continuousOn_const)

lemma entropy_zero (q : ℕ) : entropyRate q 0 = Real.log q := by
  simp [entropyRate, binEntropy, log2]

lemma rate_count (hk : 2 ≤ K) (hq : 2 ≤ q) (e : ℝ) {n : ℕ} (hn : 0 < n) :
    rate q K e n ≤ Real.log q + Real.log ((K : ℝ)-1) / n := by
  have hqp : 0 < q := by omega
  have hk' : 0 < K := by omega
  have hp : 0 < (K : ℝ)-1 := alphabet hk
  have hm : 0 < (messages q K n e : ℝ) :=
    one_pos.trans_le (one_message hqp hk e n)
  have hnat : messages q K n e ≤ (K-1)*q^n := by
    simpa using finite_converse (a := 0) hk' (maximal hqp hk' n e)
      (j := n) le_rfl (by simp)
  have h := Real.log_le_log hm (Nat.cast_le.mpr hnat)
  push_cast [Nat.cast_sub (show 1 ≤ K by omega)] at h
  rw [Real.log_mul hp.ne' (by positivity), Real.log_pow] at h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  rw [rate, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith

lemma zero_limit (hk : 2 ≤ K) (hc : 2*K ≤ q+1) (hy : Root q K y) :
    Tendsto (rate q K 0) atTop (nhds (entropyRate q 0)) := by
  have hq : 2 ≤ q := by omega
  rw [entropy_zero]
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hcont := entropy_continuous q 0 (by simp)
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hd, hd'⟩ := hcont _ (sub_pos.mpr hr)
    let t := min (δ/2) (junction q K y)
    have ht : 0 < t := lt_min (half_pos hd) (junction_pos hq hy)
    have htj : t ≤ junction q K y := min_le_right _ _
    have ht1 : t ≤ 1 := by
      have hh := htj.trans_lt (junction_lt hk hq hy)
      unfold radius at hh
      linarith [cap_pos (K := K) (by omega)]
    have htv := hd' (x := t) ⟨ht.le, ht1⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd))
    rw [Real.dist_eq, entropy_zero, abs_lt] at htv
    obtain ⟨lam, H, hl, hT, hval⟩ := entropy_target hk hq hy ht htj
    filter_upwards [achievable hk hc hT hl (e := 0) le_rfl (R := entropyRate q t)
      (by linarith [mul_pos ht hl])] with n hn
    linarith
  · have hlim := (tendsto_const_nhds (x := Real.log ((K : ℝ)-1))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (Iio_mem_nhds (sub_pos.2 hr))]
      with n hn hu
    exact lt_of_le_of_lt (rate_count hk hq 0 hn) (by
      change Real.log ((K : ℝ)-1) / n < _ at hu
      linarith)

end G5.Qary
