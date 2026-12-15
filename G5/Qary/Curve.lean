module

public import G5.Qary.Converse

/-!
# The algebraic junction and the two optimizing choices of potential

For K = L+1 there is a unique y > 1 with 1+y+⋯+y^(K-1) = q.
At λ = K log y the two constraints of `Target` are simultaneously tight.
-/

@[expose] public section

namespace G5.Qary

open BscFeedbackReliability

variable {q K : ℕ} {y t x : ℝ}

def Root (q K : ℕ) (y : ℝ) : Prop :=
  1 < y ∧ ∑ i ∈ Finset.range K, y ^ i = (q : ℝ)

noncomputable def junction (q K : ℕ) (y : ℝ) : ℝ :=
  ((q : ℝ)-1) / ((q : ℝ)-1 + y^K)

noncomputable def slope (K : ℕ) (y : ℝ) : ℝ := K * Real.log y

lemma alphabet (hq : 2 ≤ q) : 0 < (q : ℝ)-1 :=
  sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))

lemma geom_strict (hk : 2 ≤ K) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∑ i ∈ Finset.range K, a^i < ∑ i ∈ Finset.range K, b^i := by
  apply Finset.sum_lt_sum (fun i _ => pow_le_pow_left₀ ha.le hab.le i)
  exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hab⟩

theorem unique_root (hk : 2 ≤ K) (hc : 2*K ≤ q+1) : ∃! y : ℝ, Root q K y := by
  let g (a : ℝ) := ∑ i ∈ Finset.range K, a^i
  have hq : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlow : g 1 < (q : ℝ) := by
    simp [g]
    omega
  have hupp : (q : ℝ) ≤ g q := by
    have hh := Finset.single_le_sum (s := Finset.range K) (f := fun i => (q : ℝ)^i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (show 1 < K by omega))
    simpa [g] using hh
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hq.le hg.continuousOn ⟨hlow.le, hupp⟩
  have ha' : 1 < a := lt_of_le_of_ne ha.1 (by rintro rfl; exact hlow.ne he)
  refine ⟨a, ⟨ha', he⟩, fun b hb => ?_⟩
  rcases lt_trichotomy b a with h|h|h
  · have := geom_strict hk (zero_lt_one.trans hb.1) h
    exact False.elim (this.ne (hb.2.trans he.symm))
  · exact h
  · have := geom_strict hk (zero_lt_one.trans ha') h
    exact False.elim (this.ne (he.trans hb.2.symm))

lemma root_eq (hy : Root q K y) : (q : ℝ)-1 + y^K = q*y := by
  have h := geom_sum_mul y K
  rw [hy.2] at h
  linarith

lemma junction_pos (hq : 2 ≤ q) (hy : Root q K y) : 0 < junction q K y := by
  have := alphabet hq
  have := zero_lt_one.trans hy.1
  unfold junction
  positivity

lemma junction_lt (hk : 2 ≤ K) (hq : 2 ≤ q) (hy : Root q K y) :
    junction q K y < radius K := by
  have hh : ∑ i ∈ Finset.range K, y^i*y < ∑ _i ∈ Finset.range K, y^K := by
    refine Finset.sum_lt_sum (fun i hi => ?_) ⟨0, Finset.mem_range.2 (by omega), ?_⟩
    · rw [← pow_succ]
      exact pow_le_pow_right₀ hy.1.le (Finset.mem_range.1 hi)
    · rw [← pow_succ]
      exact pow_lt_pow_right₀ hy.1 (by omega)
  rw [← Finset.sum_mul, hy.2, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  have hp : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hy' := zero_lt_one.trans hy.1
  have hq' := alphabet hq
  unfold junction radius cap
  field_simp
  linarith [root_eq hy]

lemma slope_pos (hk : 2 ≤ K) (hy : Root q K y) : 0 < slope K y :=
  mul_pos (Nat.cast_pos.2 (by omega)) (Real.log_pos hy.1)

lemma slope_exp (hy : Root q K y) : Real.exp (slope K y) = y^K := by
  have := zero_lt_one.trans hy.1
  rw [slope, ← Real.log_pow, Real.exp_log (by positivity)]

lemma slope_cap (hk : 2 ≤ K) (y : ℝ) : slope K y * cap K = Real.log y := by
  have : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
  unfold slope cap
  field_simp

theorem linear_target (hk : 2 ≤ K) (hy : Root q K y) :
    Target q (cap K) (slope K y) (cap K) := by
  refine ⟨le_rfl, le_of_eq ?_⟩
  rw [slope_exp hy, slope_cap hk, Real.exp_log (zero_lt_one.trans hy.1)]
  linarith [root_eq hy]

noncomputable def odds (q : ℕ) (t : ℝ) := ((q : ℝ)-1)*(1-t)/t

lemma odds_at_cut (hq : 2 ≤ q) (hy : Root q K y) :
    odds q (junction q K y) = y^K := by
  have := alphabet hq
  have := zero_lt_one.trans hy.1
  unfold odds junction
  field_simp
  ring

lemma entropy_identity (hq : 2 ≤ q) (ht : 0 < t) (ht1 : t < 1) :
    entropyRate q t = (1-t)*Real.log (odds q t) -
      Real.log ((((q : ℝ)-1) + odds q t) / q) := by
  have hc := alphabet hq
  have hp : 0 < (q : ℝ) := by linarith
  have ht' := sub_pos.mpr ht1
  have he : (q : ℝ)-1 + odds q t = ((q : ℝ)-1)/t := by
    unfold odds
    field_simp
    ring
  rw [he, Real.log_div (by positivity) hp.ne', Real.log_div hc.ne' ht.ne', odds,
    Real.log_div (by positivity) ht.ne', Real.log_mul hc.ne' ht'.ne']
  unfold entropyRate binEntropy log2
  have := log2_pos_denom
  field_simp
  ring

lemma entropy_junction (hk : 2 ≤ K) (hq : 2 ≤ q) (hy : Root q K y) :
    entropyRate q (junction q K y) = (radius K - junction q K y) * slope K y := by
  have ht1 : junction q K y < 1 := by
    have h := junction_lt hk hq hy
    unfold radius at h
    linarith [cap_pos (K := K) (by omega)]
  have hp : 0 < (q : ℝ) := Nat.cast_pos.2 (by omega)
  rw [entropy_identity hq (junction_pos hq hy) ht1, odds_at_cut hq hy, root_eq hy,
    mul_div_cancel_left₀ _ hp.ne', Real.log_pow, radius]
  have h := slope_cap hk y
  unfold slope at h ⊢
  linarith only [h]

lemma moment_dominates (hk : 2 ≤ K) (hy : Root q K y) (hx : y^K ≤ x) :
    q * Real.exp (Real.log x * cap K) ≤ (q : ℝ)-1 + x := by
  have hy' := zero_lt_one.trans hy.1
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  let z := Real.exp (Real.log x * cap K)
  have hz : y ≤ z := by
    have h := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h
    have h' := mul_le_mul_of_nonneg_right h (cap_pos (K := K) (by omega)).le
    change slope K y * cap K ≤ _ at h'
    rw [slope_cap hk] at h'
    exact (Real.exp_log hy').symm.le.trans (Real.exp_le_exp.mpr h')
  have hzK : z^K = x := by
    have hK : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
    have he : K * (Real.log x * cap K) = Real.log x := by unfold cap; field_simp
    unfold z
    rw [← Real.exp_nat_mul, he, Real.exp_log hx']
  have hs : (q : ℝ) ≤ ∑ i ∈ Finset.range K, z^i := by
    rw [← hy.2]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hy'.le hz i
  have h := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (hy.1.le.trans hz))
  rw [geom_sum_mul, hzK] at h
  change (q : ℝ) * z ≤ _
  linarith

theorem entropy_target (hk : 2 ≤ K) (hq : 2 ≤ q) (hy : Root q K y)
    (ht : 0 < t) (hcut : t ≤ junction q K y) :
    ∃ lam H, 0 < lam ∧ Target q (cap K) lam H ∧ (1-t-H)*lam = entropyRate q t := by
  have hc := alphabet hq
  have hp : 0 < (q : ℝ) := by linarith
  have hy' := zero_lt_one.trans hy.1
  have ht1 : t < 1 := by
    have h := hcut.trans_lt (junction_lt hk hq hy)
    unfold radius at h
    linarith [cap_pos (K := K) (by omega)]
  let x := odds q t
  have hx : y^K ≤ x := by
    rw [junction, le_div_iff₀ (by positivity)] at hcut
    rw [show x = ((q : ℝ)-1)*(1-t)/t from rfl, le_div_iff₀ ht]
    linarith
  have hx1 : 1 < x := (one_lt_pow₀ hy.1 (show K ≠ 0 by omega)).trans_le hx
  have hxp : 0 < x := by linarith
  have hl := Real.log_pos hx1
  let u := ((q : ℝ)-1 + x) / q
  have hu : 0 < u := by unfold u; positivity
  let H := Real.log u / Real.log x
  have he : Real.log x * H = Real.log u := mul_div_cancel₀ _ hl.ne'
  refine ⟨Real.log x, H, hl, ⟨?_, ?_⟩, ?_⟩
  · apply le_of_mul_le_mul_left _ hl
    rw [he, ← Real.exp_le_exp, Real.exp_log hu]
    exact (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact moment_dominates hk hy hx)
  · rw [he, Real.exp_log hu, Real.exp_log hxp]
    unfold u
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
    linarith
  · rw [entropy_identity hq ht ht1]
    change (1-t-H)*Real.log x = (1-t)*Real.log x - Real.log u
    linarith only [he]

end G5.Qary
