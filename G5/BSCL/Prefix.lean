module

public import G5.BSCL.Suffix

/-!
# A finite-length feedback list converse

For a common prefix, retain only the messages with k flips. All but W-1 of
them pay the suffix lower bound. Summing counts gives a binomial coefficient.
-/

@[expose] public section

namespace G5.BSCL

open BscFeedbackReliability
open FeedbackListDecoding (totalWeight totalWeight_pos bscTheta bscTheta_pos)

def post {m n j L : ℕ} (dec : ListRule L m n) (hj : j ≤ n) (y : Fin j → Bool) :
    ListRule L m (n - j) := fun z => dec (joinBits hj y z)

lemma miss_split {m n j L : ℕ} (enc : FeedbackEncoder m n) (dec : ListRule L m n)
    (p : ℝ) (hj : j ≤ n) :
    miss p enc dec = (1 / (m : ℝ)) *
      ∑ y : Fin j → Bool, ∑ i : Fin m,
        bscProb p (prefixEnc enc hj) i y *
          conditional p (suffixEnc enc hj y) (post dec hj y) i := by
  unfold miss
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  rw [← (splitBitsEquiv hj).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold conditional
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (if i ∉ (dec (joinBits hj y z)).val then bscProb p enc i (joinBits hj y z) else 0) = _
  rw [bscProb_joinBits hj p enc i y z]
  by_cases hi : i ∈ (dec (joinBits hj y z)).val <;> simp [post, hi]

theorem finite_converse {L m n j k : ℕ} (hm : 0 < m) (hj : j ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    lower L p (n-j) * p ^ k * (1-p) ^ (j-k) *
        max 0 ((Nat.choose j k : ℝ) - ((totalWeight L : ℝ)-1) * 2^j / m) ≤
      best L p n m := by
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hq : 0 < 1-p := by linarith
  have hl := lower_pos L p (n-j)
  refine le_best fun enc dec => ?_
  rw [miss_split enc dec p hj]
  let F := fun y : Fin j → Bool => Finset.univ.filter fun i : Fin m =>
    mismatchCount (prefixEnc enc hj) i y = k
  let V := fun y : Fin j → Bool => conditional p (suffixEnc enc hj y) (post dec hj y)
  let R := fun y => Finset.univ.filter fun i : Fin m => V y i < lower L p (n-j)
  let T := fun y => F y \ R y
  have hn : ∀ y i, 0 ≤ bscProb p (prefixEnc enc hj) i y * V y i := by
    intro y i
    refine mul_nonneg (bscProb_nonneg hp0.le (by linarith) _ _ _) ?_
    refine Finset.sum_nonneg fun z _ => ?_
    split
    · exact bscProb_nonneg hp0.le (by linarith) _ _ _
    · exact le_rfl
  let c := lower L p (n-j) * p ^ k * (1-p) ^ (j-k)
  have hcn : 0 ≤ c := by unfold c; positivity
  have hpoint : ∀ y, c * ((F y).card - ((totalWeight L : ℝ)-1)) ≤
      ∑ i : Fin m, bscProb p (prefixEnc enc hj) i y * V y i := by
    intro y
    have hx : (R y).card < totalWeight L := few_exceptions hp0 hp1 _ _
    have hcard : (F y).card + 1 ≤ (T y).card + totalWeight L := by
      have he := Finset.card_sdiff_add_card_inter (F y) (R y)
      have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := F y) (s₂ := R y))
      unfold T
      omega
    have hreal : ((F y).card : ℝ) + 1 ≤ (T y).card + (totalWeight L : ℝ) := by
      exact_mod_cast hcard
    calc
      _ ≤ c * (T y).card := mul_le_mul_of_nonneg_left (by linarith) hcn
      _ = ∑ _i ∈ T y, c := by simp [mul_comm]
      _ ≤ ∑ i ∈ T y, bscProb p (prefixEnc enc hj) i y * V y i := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hf, hr⟩ := Finset.mem_sdiff.mp hi
        have hk := (Finset.mem_filter.mp hf).2
        have hv : lower L p (n-j) ≤ V y i :=
          le_of_not_gt fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [bscProb_eq_pow, hk]
        exact le_trans (le_of_eq (show c = p^k * (1-p)^(j-k) * lower L p (n-j)
          by unfold c; ring)) (mul_le_mul_of_nonneg_left hv (by positivity))
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (hn y)
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpoint y
  have heq : (∑ y, ((F y).card : ℝ)) = (m : ℝ) * Nat.choose j k := by
    exact_mod_cast sum_prefix_mismatch_eq_choose (prefixEnc enc hj) k
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, heq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hmp]
  change c * max _ _ * (m : ℝ) ≤ _
  rw [mul_max_of_nonneg _ _ hcn, mul_zero, max_mul_of_nonneg _ _ hmp.le, zero_mul]
  refine max_le (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ => hn y i) ?_
  refine le_trans (le_of_eq ?_) hsum
  field_simp

noncomputable def pref (L : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (1 / (totalWeight L : ℝ)) *
    Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (n : ℝ)) + 1))

lemma pref_pos (L : ℕ) (p : ℝ) (n : ℕ) : 0 < pref L p n := by
  have hw := totalWeight_pos L
  unfold pref
  positivity

lemma pref_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (L n j : ℕ) :
    pref L p n * (2 : ℝ) ^ (-((n-j : ℕ) : ℝ) * zeroL L p) ≤ lower L p (n-j) := by
  unfold pref lower
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ ?_)) (by positivity)) (by positivity)
  · exact add_le_add_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.sub_le n j)) (by positivity))) _
  · have := bscTheta_pos hp0 hp1
    linarith

lemma pref_tendsto (L : ℕ) (p : ℝ) :
    Filter.Tendsto (fun n : ℕ => log2 (2 * ((n : ℝ) + 1) / pref L p n) / n)
      Filter.atTop (nhds 0) := by
  let W : ℝ := totalWeight L
  have hw : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  let d := 2 * bscTheta p / Real.log 2
  have ht := tendsto_log2_linear_div_n (show 0 < 1/W by positivity)
  have hx : Filter.Tendsto (fun n : ℕ => Real.sqrt (W / n)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := W)).div_atTop tendsto_natCast_atTop_atTop).sqrt
  have hy := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := ht.add ((hx.add hy).const_mul d)
  simp only [add_zero, mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have he : Real.sqrt (W * n) = Real.sqrt (W / n) * n := by
    rw [show W * n = (n : ℝ) ^ 2 * (W / n) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le, mul_comm]
  change _ = log2 (2 * ((n : ℝ)+1) / (1/W *
    Real.exp (-2 * bscTheta p * (Real.sqrt (W*n)+1)))) / n
  rw [← div_div, he]
  unfold log2 d
  rw [Real.log_div (by positivity : 2 * ((n : ℝ)+1) / (1/W) ≠ 0) (by positivity), Real.log_exp]
  have := log2_pos_denom
  field_simp
  ring

end G5.BSCL
