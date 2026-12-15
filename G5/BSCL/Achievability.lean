module

public import G5.BSCL.Curve
public import G5.BSCL.Tail
public import BscFeedbackReliability.Achievability

/-!
# Achievability for the average list miss probability
-/

@[expose] public section

namespace G5.BSCL

open BscFeedbackReliability

open FeedbackListDecoding (totalWeight)

/-- Single-step bit rule extracted from `pot_step`. -/
noncomputable def rule {m L : ℕ} (hm : L + 1 ≤ m) {lam κ A η : ℝ}
    (hlam : 0 < lam) (hκ_ge : lam ≤ κ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3)
    (x : Fin m → ℝ) : Fin m → Bool :=
  Classical.choose (pot_step hm hlam hκ_ge hA hη0 hη1 x)

lemma rule_spec {m L : ℕ} (hm : L + 1 ≤ m) {lam κ A η : ℝ}
    (hlam : 0 < lam) (hκ_ge : lam ≤ κ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3)
    (x : Fin m → ℝ) :
    let K_lam := Real.exp lam * Real.sinh lam / lam / (totalWeight L : ℝ)
    let eps := 2 / (A * η) + K_lam * η
    let s_b := rule hm hlam hκ_ge hA hη0 hη1 x
    let s : Fin m → ℝ := fun i => if s_b i then 1 else -1
    (Real.exp (κ * pot hm lam A (fun i => x i + s i)) +
     Real.exp (κ * pot hm lam A (fun i => x i - s i))) / 2 ≤
    Real.exp (κ * pot hm lam A x + κ * eps) *
      max (Real.cosh (κ / (totalWeight L : ℝ))) ((Real.cosh lam) ^ (κ / lam)) :=
  Classical.choose_spec (pot_step hm hlam hκ_ge hA hη0 hη1 x)

/-- Recursive construction of the adaptive hybrid-potential feedback encoder of length `k`. -/
noncomputable def adaptive {m L : ℕ} (hm : L + 1 ≤ m) {lam κ A η : ℝ}
    (hlam : 0 < lam) (hκ_ge : lam ≤ κ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3) :
    (k : ℕ) → FeedbackEncoder m k
  | 0 => fun j => Fin.elim0 j
  | k + 1 =>
    let prev := adaptive hm hlam hκ_ge hA hη0 hη1 k
    snocEnc prev fun y₀ => rule hm hlam hκ_ge hA hη0 hη1 (scoreOf prev y₀)

/-- Telescoping bound on the uniform tree average of `exp(κ V(x(y)))` for `adaptive`. -/
lemma adaptive_exp_avg_bound {m L : ℕ} (hm : L + 1 ≤ m) {lam κ A η : ℝ}
    (hlam : 0 < lam) (hκ_ge : lam ≤ κ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3)
    (n : ℕ) :
    let K_lam := Real.exp lam * Real.sinh lam / lam / (totalWeight L : ℝ)
    let eps := 2 / (A * η) + K_lam * η
    let M := max (Real.cosh (κ / (totalWeight L : ℝ))) ((Real.cosh lam) ^ (κ / lam))
    (1 / (2 : ℝ) ^ n) *
      ∑ y : Fin n → Bool,
        Real.exp (κ * pot hm lam A (scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 n) y)) ≤
      Real.exp (κ * pot hm lam A (fun _ => 0) + (n : ℝ) * κ * eps) * M ^ n := by
  intro K_lam eps M
  induction n with
  | zero =>
    have hscore0 : ∀ y : Fin 0 → Bool,
        scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 0) y = fun _ => 0 := by
      intro y; ext i
      unfold scoreOf mismatchCount
      simp
    simp_rw [hscore0]
    simp
  | succ k ih =>
    have hM_nn : 0 ≤ M := le_trans (le_of_lt (Real.cosh_pos _)) (le_max_left _ _)
    let prev := adaptive hm hlam hκ_ge hA hη0 hη1 k
    have hstep_per : ∀ y₀ : Fin k → Bool,
        (Real.exp (κ * pot hm lam A
            (scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ false))) +
         Real.exp (κ * pot hm lam A
            (scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ true)))) / 2 ≤
        Real.exp (κ * eps) * M * Real.exp (κ * pot hm lam A (scoreOf prev y₀)) := by
      intro y₀
      let s_b := rule hm hlam hκ_ge hA hη0 hη1 (scoreOf prev y₀)
      have hspec := rule_spec hm hlam hκ_ge hA hη0 hη1 (scoreOf prev y₀)
      have hsc_t : scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ true) =
          fun i => scoreOf prev y₀ i + (if s_b i then (1 : ℝ) else -1) := by
        ext i; exact scoreOf_snoc_true prev (fun y => rule hm hlam hκ_ge hA hη0 hη1
            (scoreOf prev y)) y₀ i
      have hsc_f : scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ false) =
          fun i => scoreOf prev y₀ i - (if s_b i then (1 : ℝ) else -1) := by
        ext i; exact scoreOf_snoc_false prev (fun y => rule hm hlam hκ_ge hA hη0 hη1
            (scoreOf prev y)) y₀ i
      rw [hsc_t, hsc_f, add_comm]
      calc (Real.exp (κ * pot hm lam A (fun i => scoreOf prev y₀ i +
          if s_b i then 1 else -1)) +
            Real.exp (κ * pot hm lam A (fun i => scoreOf prev y₀ i -
                if s_b i then 1 else -1))) / 2
          ≤ Real.exp (κ * pot hm lam A (scoreOf prev y₀) + κ * eps) * M := hspec
        _ = Real.exp (κ * eps) * M * Real.exp (κ * pot hm lam A (scoreOf prev y₀)) := by
            rw [Real.exp_add]; ring
    rw [sum_fin_succ_bool]
    have hsplit : (1 / (2 : ℝ) ^ (k + 1)) *
        ∑ y₀ : Fin k → Bool,
          (Real.exp (κ * pot hm lam A
              (scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ false))) +
           Real.exp (κ * pot hm lam A
              (scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ true)))) =
        (1 / (2 : ℝ) ^ k) *
        ∑ y₀ : Fin k → Bool,
          ((Real.exp (κ * pot hm lam A
              (scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ false))) +
            Real.exp (κ * pot hm lam A
              (scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ true)))) / 2) := by
      rw [← Finset.sum_div, pow_succ]
      ring
    rw [hsplit]
    calc (1 / (2 : ℝ) ^ k) * ∑ y₀ : Fin k → Bool,
            ((Real.exp (κ * pot hm lam A
                (scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ false))) +
              Real.exp (κ * pot hm lam A
                (scoreOf (adaptive hm hlam hκ_ge hA hη0 hη1 (k + 1)) (Fin.snoc y₀ true)))) / 2)
        ≤ (1 / (2 : ℝ) ^ k) * ∑ y₀ : Fin k → Bool,
            (Real.exp (κ * eps) * M * Real.exp (κ * pot hm lam A (scoreOf prev y₀))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₀ _ => hstep_per y₀)
              (by positivity)
      _ = Real.exp (κ * eps) * M *
            ((1 / (2 : ℝ) ^ k) * ∑ y₀ : Fin k → Bool,
              Real.exp (κ * pot hm lam A (scoreOf prev y₀))) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ Real.exp (κ * eps) * M *
            (Real.exp (κ * pot hm lam A (fun _ => 0) + (k : ℝ) * κ * eps) * M ^ k) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg (le_of_lt (Real.exp_pos _)) hM_nn)
      _ = Real.exp (κ * pot hm lam A (fun _ => 0) + ((k + 1 : ℕ) : ℝ) *
          κ * eps) * M ^ (k + 1) := by
          have hexp : Real.exp (κ * eps) * Real.exp (κ *
              pot hm lam A (fun _ => 0) + (k : ℝ) * κ * eps) =
              Real.exp (κ * pot hm lam A (fun _ => 0) + ((k + 1 : ℕ) : ℝ) * κ * eps) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [pow_succ]
          calc Real.exp (κ * eps) * M *
                (Real.exp (κ * pot hm lam A (fun _ => 0) + (k : ℝ) * κ * eps) * M ^ k)
              = (Real.exp (κ * eps) *
                  Real.exp (κ * pot hm lam A (fun _ => 0) + (k : ℝ) * κ * eps)) *
                (M ^ k * M) := by ring
            _ = _ := by rw [hexp]

theorem finite_achievability {m n L : ℕ} (hm : L + 1 ≤ m) {p a A η : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (ha : 1 ≤ a) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1 / 3) :
    let κ := kappa p
    let lam := κ / a
    let K_lam := Real.exp lam * Real.sinh lam / lam / (totalWeight L : ℝ)
    best L p n m ≤
      (m : ℝ) ^ (a - 1) *
      (2 : ℝ) ^ (-(n : ℝ) * min (zeroL L p) (B_func p a)) *
      Real.exp (κ * (A * (totalWeight L : ℝ) / 2 + (n : ℝ) * (2 / (A * η) + K_lam * η))) := by
  intro κ lam K_lam
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hκ : 0 < κ := kappa_pos hp0 hp1
  have ha_pos : 0 < a := by linarith
  have hlam : 0 < lam := div_pos hκ ha_pos
  have hκ_ge : lam ≤ κ := by
    dsimp [lam]; rw [div_le_iff₀ ha_pos]; nlinarith
  have hκ_div_lam : κ / lam = a := by
    dsimp [lam]; field_simp [ne_of_gt hκ, ne_of_gt ha_pos]
  let enc := adaptive hm hlam hκ_ge hA hη0 hη1 n
  let eps := 2 / (A * η) + K_lam * η
  let M := max (Real.cosh (κ / (totalWeight L : ℝ))) ((Real.cosh lam) ^ (κ / lam))
  have hml := leaf_bound hm hp0 hp1 hlam hA hκ_ge enc
  have htel := adaptive_exp_avg_bound hm hlam hκ_ge hA hη0 hη1 n
  have hV0 : Real.exp (κ * pot hm lam A (fun _ => 0)) ≤ (m : ℝ) ^ a := by
    have h0 := pot_zero_le hm hlam hA
    rw [Real.rpow_def_of_pos hm_pos, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left h0 (le_of_lt hκ)
    have hrew : κ * (lam⁻¹ * Real.log (m : ℝ)) = Real.log (m : ℝ) * a := by
      rw [← hκ_div_lam, div_eq_mul_inv]; ring
    linarith
  have h2sqrt_pos : 0 < 2 * Real.sqrt (p * (1 - p)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hp0 (by linarith)))
  have hbase_eq : (2 * Real.sqrt (p * (1 - p))) * M =
      (2 : ℝ) ^ (-min (zeroL L p) (B_func p a)) := by
    have hinv : 2 * Real.sqrt (p * (1 - p)) = (Real.cosh κ)⁻¹ := by
      have h := two_sqrt_pq_mul_cosh_kappa hp0 hp1
      exact eq_inv_of_mul_eq_one_left h
    rw [hinv]
    dsimp [M]
    rw [mul_max_of_nonneg _ _ (le_of_lt (inv_pos.2 (Real.cosh_pos κ))), hκ_div_lam]
    have hch1 : (Real.cosh κ)⁻¹ * Real.cosh (κ / (totalWeight L : ℝ)) = (2 : ℝ) ^ (-zeroL L p) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      unfold zeroL logCosh
      have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
      have hexp_eq : Real.log 2 * -((Real.log (Real.cosh κ) -
          Real.log (Real.cosh (κ / (totalWeight L : ℝ)))) / Real.log 2) =
          Real.log (Real.cosh (κ / (totalWeight L : ℝ))) - Real.log (Real.cosh κ) := by
        field_simp [hlog2ne]; ring
      rw [hexp_eq, ← Real.log_div (ne_of_gt (Real.cosh_pos _)) (ne_of_gt (Real.cosh_pos _)),
          Real.exp_log (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]
      ring
    have hch2 : (Real.cosh κ)⁻¹ * (Real.cosh lam) ^ a = (2 : ℝ) ^ (-B_func p a) := by
      unfold B_func logCosh
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
      have hexp_eq : Real.log 2 * -((Real.log (Real.cosh κ) - a *
          Real.log (Real.cosh lam)) / Real.log 2) =
          a * Real.log (Real.cosh lam) - Real.log (Real.cosh κ) := by
        field_simp [hlog2ne]; ring
      rw [hexp_eq, Real.exp_sub, Real.exp_log (Real.cosh_pos _),
          mul_comm a, ← Real.rpow_def_of_pos (Real.cosh_pos lam), div_eq_inv_mul]
    rw [hch1, hch2]
    rcases le_total (zeroL L p) (B_func p a) with h | h
    · rw [min_eq_left h, max_eq_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))]
    · rw [min_eq_right h, max_eq_right (Real.rpow_le_rpow_of_exponent_le
          (by norm_num) (by linarith))]
  have hpow_eq : (2 * Real.sqrt (p * (1 - p))) ^ n * M ^ n =
      (2 : ℝ) ^ (-(n : ℝ) * min (zeroL L p) (B_func p a)) := by
    rw [← mul_pow, hbase_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hm_pow : (m : ℝ) ^ a / (m : ℝ) = (m : ℝ) ^ (a - 1) := by
    rw [Real.rpow_sub hm_pos, Real.rpow_one]
  have h1 : best L p n m ≤
      ((2 * Real.sqrt (p * (1 - p))) ^ n / (m : ℝ)) *
        (Real.exp (κ * (A * (totalWeight L : ℝ) / 2)) *
          (Real.exp (κ * pot hm lam A (fun _ => 0) + (n : ℝ) * κ * eps) * M ^ n)) := by
    refine le_trans hml (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left htel (le_of_lt (Real.exp_pos _))
  have h2 : Real.exp (κ * (A * (totalWeight L : ℝ) / 2)) * Real.exp (κ * pot hm lam A (fun _ => 0) +
      (n : ℝ) * κ * eps) ≤
      (m : ℝ) ^ a * Real.exp (κ * (A * (totalWeight L : ℝ) / 2 + (n : ℝ) * eps)) := by
    rw [Real.exp_add (κ * pot hm lam A (fun _ => 0))]
    have hrew : Real.exp (κ * (A * (totalWeight L : ℝ) / 2)) * (Real.exp (κ *
        pot hm lam A (fun _ => 0)) * Real.exp ((n : ℝ) * κ * eps)) =
        Real.exp (κ * pot hm lam A (fun _ => 0)) *
            Real.exp (κ * (A * (totalWeight L : ℝ) / 2 + (n : ℝ) * eps)) := by
      have hcomb : Real.exp (κ * (A * (totalWeight L : ℝ) / 2)) * Real.exp ((n : ℝ) * κ * eps) =
          Real.exp (κ * (A * (totalWeight L : ℝ) / 2 + (n : ℝ) * eps)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hcomb]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hV0 (le_of_lt (Real.exp_pos _))
  have hM_nn : 0 ≤ M ^ n := pow_nonneg (le_trans (le_of_lt (Real.cosh_pos _)) (le_max_left _ _)) n
  calc best L p n m
      ≤ ((2 * Real.sqrt (p * (1 - p))) ^ n / (m : ℝ)) *
          ((Real.exp (κ * (A * (totalWeight L : ℝ) / 2)) * Real.exp (κ * pot hm lam A (fun _ => 0) +
              (n : ℝ) * κ * eps)) * M ^ n) := by
        simpa [mul_assoc] using h1
    _ ≤ ((2 * Real.sqrt (p * (1 - p))) ^ n / (m : ℝ)) *
          (((m : ℝ) ^ a * Real.exp (κ * (A * (totalWeight L : ℝ) / 2 + (n : ℝ) * eps))) * M ^ n) :=
              by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hM_nn) (by positivity)
    _ = ((m : ℝ) ^ a / (m : ℝ)) * ((2 * Real.sqrt (p * (1 - p))) ^ n * M ^ n) *
          Real.exp (κ * (A * (totalWeight L : ℝ) / 2 + (n : ℝ) * eps)) := by ring
    _ = (m : ℝ) ^ (a - 1) * (2 : ℝ) ^ (-(n : ℝ) * min (zeroL L p) (B_func p a)) *
          Real.exp (κ * (A * (totalWeight L : ℝ) / 2 + (n : ℝ) * (2 / (A * η) + K_lam * η))) := by
        rw [hm_pow, hpow_eq]

/-! ### Asymptotic achievability (`liminf (-log2 P_e / n) ≥ curve L p R`) -/

/-- Asymptotic achievability for a fixed list.
For every `0 < p < 1/2`, `0 < R < C(p)`, and `ε > 0`, eventually for all large `n`,
`curve L p R - ε ≤ -(log2 (best L p n (msgCount n R))) / n`. -/
theorem achievability {L : ℕ} (hL : 1 ≤ L) {p R ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 < R) (hRC : R < bscCapacity p) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      curve L p R - ε ≤ -(log2 (best L p n (msgCount n R))) / (n : ℝ) := by
  obtain ⟨a, ha1, hdual_eq⟩ := dual_witness hL hp0 hp1 hR0 hRC
  let κ := kappa p
  have hκ : 0 < κ := kappa_pos hp0 hp1
  have ha_pos : 0 < a := by linarith
  let lam := κ / a
  have hlam : 0 < lam := div_pos hκ ha_pos
  let K_lam := Real.exp lam * Real.sinh lam / lam / (totalWeight L : ℝ)
  let C1 : ℝ := (a - 1) + κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) / Real.log 2
  have hK_nn : 0 ≤ K_lam := by
    dsimp [K_lam]
    have hsh : 0 ≤ Real.sinh lam := by
      rw [Real.sinh_eq]
      have : Real.exp (-lam) ≤ Real.exp lam := Real.exp_le_exp.2 (by linarith)
      linarith
    positivity
  have hw := weight_ge_three hL
  have hC1_nn : 0 ≤ C1 := by
    dsimp [C1]
    have : 0 ≤ a - 1 := by linarith
    have : 0 ≤ κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) / Real.log 2 := by
      exact div_nonneg (mul_nonneg (le_of_lt hκ) (by linarith)) (le_of_lt log2_pos_denom)
    linarith
  have htend : Filter.Tendsto (fun n : ℕ => C1 / (n :
      ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 1 (Nat.ceil ((max b 0) ^ 3)), fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_left _ _) hn)
    have hle : (max b 0) ^ 3 ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    have hnn : 0 ≤ max b 0 := le_max_right b 0
    have hrpow : ((max b 0) ^ 3) ^ ((1 : ℝ) / 3) = max b 0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
    calc b ≤ max b 0 := le_max_left b 0
      _ = ((max b 0) ^ 3) ^ ((1 : ℝ) / 3) := hrpow.symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (pow_nonneg hnn 3) hle (by norm_num)
  have hev_small : ∀ᶠ n : ℕ in Filter.atTop, C1 / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ε :=
    htend.eventually (Iic_mem_nhds hε)
  have hsize : ∀ᶠ n : ℕ in Filter.atTop, L + 1 ≤ msgCount n R := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hR0
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop (log2 ((L : ℝ) + 1)))] with n hn
    have hl : (L : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      by_contra! h
      have := log2_lt_log2 (Real.rpow_pos_of_pos (by norm_num) _) h
      rw [log2_two_rpow] at this
      exact this.not_ge hn
    have hm : (L : ℝ) + 1 ≤ (msgCount n R : ℝ) := le_trans hl (Nat.le_ceil _)
    exact_mod_cast hm
  filter_upwards [Filter.eventually_ge_atTop 1, hev_small, hsize] with n hn1 hCsmall hm2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := by
    have hpos : 0 < (n : ℝ) * R := mul_pos hn_pos hR0
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.one_lt_exp_iff.2 (mul_pos log2_pos_denom hpos)
  have hm_le : (msgCount n R : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R + 1) := by
    unfold msgCount
    have hceil : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    linarith
  let A : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
  let η : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 3) / 4
  have hA : 0 < A := Real.rpow_pos_of_pos hn_pos _
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 / 3 := by
    dsimp [η]
    have hle1 : (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1R (by norm_num)
    linarith
  have hfin := finite_achievability (n := n) hm2 hp0 hp1 ha1 hA hη0 hη1
  dsimp only at hfin
  have herr_simp : A * (totalWeight L : ℝ) / 2 + (n : ℝ) * (2 / (A * η) + K_lam * η) =
      (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hAη : A * η = (n : ℝ) ^ ((1 : ℝ) / 3) / 4 := by
      dsimp [A, η]
      rw [mul_div_assoc', ← Real.rpow_add hn_pos]
      congr 2; norm_num
    have hn_div : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hn_pos _)), ← Real.rpow_add hn_pos]
      norm_num
    have hn_mul : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 3) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ ((2 : ℝ) / 3) := by norm_num
    have hterm1 : (n : ℝ) * (2 / (A * η)) = 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hAη, div_div_eq_mul_div, mul_div_assoc']
      calc (n : ℝ) * (2 * 4) / (n : ℝ) ^ ((1 : ℝ) / 3)
          = 8 * ((n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hn_div]
    have hterm2 : (n : ℝ) * (K_lam * η) = (K_lam / 4) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [η]
      calc (n : ℝ) * (K_lam * ((n : ℝ) ^ (-(1 : ℝ) / 3) / 4))
          = (K_lam / 4) * ((n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)) := by ring
        _ = (K_lam / 4) * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hn_mul]
    rw [mul_add, hterm1, hterm2]
    dsimp [A]; ring
  rw [herr_simp] at hfin
  have hpe_pos : 0 < best L p n (msgCount n R) := best_pos hm2 hp0 hp1
  have hm_pos : (0 : ℝ) < msgCount n R := Nat.cast_pos.2 (by omega)
  have hlog_le := log2_le_log2 hpe_pos hfin
  rw [log2_mul (by positivity) (by positivity),
      log2_mul (by positivity) (by positivity),
      log2_two_rpow] at hlog_le
  have hlog_m : log2 ((msgCount n R : ℝ) ^ (a - 1)) ≤ (a - 1) * ((n : ℝ) * R + 1) := by
    unfold log2
    rw [Real.log_rpow hm_pos, mul_div_assoc]
    have hlog2_m : Real.log (msgCount n R : ℝ) / Real.log 2 ≤ (n : ℝ) * R + 1 := by
      have := log2_le_log2 hm_pos hm_le
      rw [log2_two_rpow] at this
      exact this
    exact mul_le_mul_of_nonneg_left hlog2_m (by linarith)
  have hlog_exp : log2 (Real.exp (κ * ((((totalWeight L : ℝ) / 2 + 8) +
      K_lam / 4) * (n : ℝ) ^ ((2 : ℝ) / 3)))) =
      (κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) / Real.log 2) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    unfold log2
    rw [Real.log_exp]; ring
  rw [hlog_exp] at hlog_le
  have hn_23_div : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) = 1 / (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    rw [div_eq_div_iff (ne_of_gt hn_pos) h1, one_mul, ← Real.rpow_add hn_pos]
    norm_num
  have h1n_le : (1 : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) ^ ((1 : ℝ) / 3) := by
    refine div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hn_pos _) ?_
    calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hneg_div :
      min (zeroL L p) (B_func p a) - (a - 1) * R -
        ((a - 1) * (1 / (n : ℝ)) +
          (κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) / Real.log 2) *
              ((n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ))) ≤
      -(log2 (best L p n (msgCount n R))) / (n : ℝ) := by
    have hstep : log2 (best L p n (msgCount n R)) / (n : ℝ) ≤
        ((a - 1) * ((n : ℝ) * R + 1) + -(n : ℝ) * min (zeroL L p) (B_func p a) +
          (κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) / Real.log 2) *
              (n : ℝ) ^ ((2 : ℝ) / 3)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    have hrew : ((a - 1) * ((n : ℝ) * R + 1) + -(n : ℝ) * min (zeroL L p) (B_func p a) +
          (κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) / Real.log 2) *
              (n : ℝ) ^ ((2 : ℝ) / 3)) / (n : ℝ) =
        -(min (zeroL L p) (B_func p a) - (a - 1) * R) +
        ((a - 1) * (1 / (n : ℝ)) +
          (κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) / Real.log 2) *
              ((n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ))) := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [hrew] at hstep
    rw [neg_div]; linarith
  have hrem_le : (a - 1) * (1 / (n : ℝ)) +
      (κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) / Real.log 2) *
          ((n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ)) ≤
      C1 / (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hn_23_div]
    have h1 := mul_le_mul_of_nonneg_left h1n_le (by linarith : 0 ≤ a - 1)
    dsimp [C1]
    have : ((a - 1) + κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) /
        Real.log 2) / (n : ℝ) ^ ((1 : ℝ) / 3) =
        (a - 1) * (1 / (n : ℝ) ^ ((1 : ℝ) / 3)) +
        (κ * (((totalWeight L : ℝ) / 2 + 8) + K_lam / 4) / Real.log 2) *
            (1 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
    linarith
  linarith [hdual_eq]

end G5.BSCL
