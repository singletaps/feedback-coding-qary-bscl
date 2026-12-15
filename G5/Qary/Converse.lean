module

public import G5.Qary.Achievability
public import BscFeedbackReliability.Analytics
public import FeedbackListDecoding.CapacityConverse

/-!
# The prefix bound and its asymptotics

Choose the prefix length by rounding up. Subtracting one from the prefix
error budget pays for rounding the suffix cost. This works even at the
junction of the two branches, and when the prefix uses the entire block.
-/

@[expose] public section

namespace G5.Qary

open BscFeedbackReliability Filter

variable {q K n j a : ℕ} {t e α : ℝ}

/-- The Hamming bound in nats per channel use. -/
noncomputable def entropyRate (q : ℕ) (t : ℝ) :=
  Real.log q - binEntropy t * Real.log 2 - t * Real.log ((q : ℝ)-1)

lemma log_remainder {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (c * ((n : ℝ)+1)) / n) atTop (nhds 0) := by
  have h := (FeedbackListDecoding.tendsto_log2_const_mul_n_div_n hc).mul_const (Real.log 2)
  rw [zero_mul] at h
  apply h.congr
  intro n
  unfold FeedbackListDecoding.log2
  rw [div_right_comm, div_mul_cancel₀ _ log2_pos_denom.ne']

lemma rate_upper (hk : 2 ≤ K) (hq : 2 ≤ q) (hj : j ≤ n)
    (ha : a + ((n-j) - (n-j)/K) ≤ ⌊e * (n : ℝ)⌋₊) (ha0 : 0 < a) (haj : a < j) :
    rate q K e n ≤ ((j : ℝ)/n)*entropyRate q ((a : ℝ)/j) +
      Real.log (((K : ℝ)-1)*((n : ℝ)+1)) / n := by
  have hp : 0 < q := by omega
  have hk' : 0 < K := by omega
  have hc : 0 < (q : ℝ)-1 := sub_pos.2 (by exact_mod_cast (show 1 < q by omega))
  have hd : 0 < (K : ℝ)-1 := sub_pos.2 (by exact_mod_cast (show 1 < K by omega))
  have hm : 0 < (messages q K n e : ℝ) := lt_of_lt_of_le one_pos (one_message hp hk e n)
  have hh := finite_converse hk' (maximal hp hk' n e) hj ha
  have hreal := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub (show 1 ≤ K by omega)] at hreal
  have he := le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (choose_ge_two_pow_entropy ha0 haj) (pow_nonneg hc.le a)) hm.le) hreal
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_mul hm.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_div one_ne_zero (by positivity),
    Real.log_one, Real.log_rpow (by norm_num), Real.log_pow, Real.log_mul hd.ne' (by positivity),
    Real.log_pow] at hl
  have hu := Real.log_le_log (show 0 < (j : ℝ)+1 by positivity)
    (add_le_add_left (Nat.cast_le (α := ℝ) |>.mpr hj) 1)
  have hjp : 0 < (j : ℝ) := Nat.cast_pos.2 (ha0.trans haj)
  unfold rate entropyRate
  rw [div_mul_eq_mul_div, ← add_div, Real.log_mul hd.ne' (by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hjp.ne']
  linarith only [hl, hu]

lemma suffix_rounding (hk : 0 < K) (s : ℕ) :
    ((s - s / K : ℕ) : ℝ) ≤ s * radius K + 1 := by
  have h : (s : ℝ) < K * (((s / K : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ s hk
  rw [Nat.cast_sub (Nat.div_le_self _ _), radius, cap]
  have hp : 0 < (K : ℝ) := Nat.cast_pos.2 hk
  field_simp
  linarith

lemma ceiling_ratio (ha : 0 < α) :
    Tendsto (fun n : ℕ => (⌈α*(n : ℝ)⌉₊ : ℝ)/n) atTop (nhds α) := by
  have hz := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := tendsto_const_nhds (x := α) |>.add hz
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ (Nat.cast_pos.2 hn : 0 < (n : ℝ))).2 (Nat.le_ceil _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le

lemma prefix_plan {j : ℕ → ℕ} (hj : Tendsto (fun n => (j n : ℝ)) atTop atTop)
    (ht : 0 < t) (ht1 : t < 1) :
    ∃ a : ℕ → ℕ, Tendsto (fun n => (a n : ℝ)/j n) atTop (nhds t) ∧
      ∀ᶠ n in atTop, 0 < a n ∧ a n < j n ∧ (a n : ℝ)+1 ≤ t*j n := by
  let a (n : ℕ) := ⌊t * (j n : ℝ)⌋₊ - 1
  have h : ∀ᶠ n in atTop, 0 < a n ∧ a n < j n ∧
      (a n : ℝ)+1 ≤ t*j n ∧ t*j n ≤ (a n : ℝ)+2 := by
    filter_upwards [(hj.const_mul_atTop ht).eventually (eventually_ge_atTop 2),
      hj.eventually (eventually_gt_atTop 0)] with n hh hp
    have hf : 2 ≤ ⌊t*(j n : ℝ)⌋₊ := Nat.le_floor (by simpa using hh)
    have hx : (a n : ℝ) = (⌊t*(j n : ℝ)⌋₊ : ℝ) - 1 := by
      unfold a
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hu := Nat.floor_le (show 0 ≤ t * (j n : ℝ) by positivity)
    have hl := Nat.lt_floor_add_one (t * (j n : ℝ))
    refine ⟨by unfold a; omega, Nat.cast_lt (α := ℝ) |>.mp ?_, ?_, ?_⟩
    · linarith [mul_lt_mul_of_pos_right ht1 hp]
    · linarith
    · linarith
  refine ⟨a, ?_, h.mono (fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩)⟩
  have hz := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hj
  have hl := tendsto_const_nhds (x := t) |>.sub hz
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [h, hj.eventually (eventually_gt_atTop 0)] with n hn hp
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [hn.2.2.2]
  · filter_upwards [h, hj.eventually (eventually_gt_atTop 0)] with n hn hp
    rw [div_le_iff₀ hp]
    linarith [hn.2.2.1]

theorem converse (hk : 2 ≤ K) (hq : 2 ≤ q) (ht : 0 < t) (htr : t < radius K)
    (ha : 0 < α) (ha1 : α ≤ 1) (hfit : radius K - e ≤ α * (radius K - t))
    {R : ℝ} (hr : α * entropyRate q t < R) :
    ∀ᶠ n in atTop, rate q K e n < R := by
  have hkp : 0 < K := by omega
  have ht1 : t < 1 := by unfold radius at htr; linarith [cap_pos hkp]
  let j (n : ℕ) := ⌈α * (n : ℝ)⌉₊
  have hj : Tendsto (fun n => (j n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_ceil _) (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  obtain ⟨a, ha', hev⟩ := prefix_plan hj ht ht1
  have hb := (continuousOn_binEntropy.continuousAt (Icc_mem_nhds ht ht1)).tendsto.comp ha'
  have hE : Tendsto (fun n => entropyRate q ((a n : ℝ)/j n)) atTop (nhds (entropyRate q t)) :=
    (tendsto_const_nhds.sub (hb.mul_const (Real.log 2))).sub (ha'.mul_const _)
  have hd : 0 < (K : ℝ)-1 := sub_pos.2 (by exact_mod_cast (show 1 < K by omega))
  have hlim := ((ceiling_ratio ha).mul hE).add (log_remainder hd)
  rw [add_zero] at hlim
  filter_upwards [hev, hlim.eventually (Iio_mem_nhds hr)] with n hn hlt
  have hjn : j n ≤ n := Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) ha1)
  refine lt_of_le_of_lt (rate_upper hk hq hjn ?_ hn.1 hn.2.1) hlt
  apply Nat.le_floor
  rw [Nat.cast_add]
  have hs := suffix_rounding hkp (n-j n)
  rw [Nat.cast_sub hjn] at hs
  have h1 := mul_le_mul_of_nonneg_right hfit (Nat.cast_nonneg n)
  have h2 := mul_le_mul_of_nonneg_right (show α * (n : ℝ) ≤ j n from Nat.le_ceil _)
    (sub_nonneg.mpr htr.le)
  linarith only [hs, h1, h2, hn.2.2]

end G5.Qary
