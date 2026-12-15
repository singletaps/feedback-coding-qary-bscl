module

public import G5.Qary.Potential
public import G5.Qary.Quotas

/-!
# One action controls all q possible outputs
-/

@[expose] public section

namespace G5.Qary

open BscFeedbackReliability

variable {m q K : ℕ} {lam A H β η : ℝ}

lemma at_zero (hm : 0 < m) (hb : 0 < β) (hmb : 1 ≤ (m : ℝ) * β)
    (hlam : 0 < lam) (hA : 0 < A) :
    value β lam A (fun _ : Fin m => 0) ≤ lam⁻¹ * Real.log (m : ℝ) := by
  obtain ⟨y, _, he, hmin⟩ := attained hm hb hmb lam A (fun _ => 0)
  rw [← he]
  refine le_trans (hmin (fun _ => 0) (fun _ => le_rfl)) ?_
  unfold cost
  rw [Finset.sum_const_zero, mul_zero, zero_add]
  have hm0 := hm
  obtain ⟨π, hπ, hπ_eq, _⟩ := exists_maximizer_conjK hm0 lam A (fun _ => (0 : ℝ) - 0)
  rw [← hπ_eq]
  unfold conjObj regJ
  have hlin0 : (∑ i : Fin m, π i * ((0 : ℝ) - 0)) = 0 := by simp
  have hsq_nn : 0 ≤ (A / 2) * ∑ i : Fin m, (π i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  -- Entropy bound `-∑ π_i ln π_i ≤ ln m` via `klScalar (π i) (1 / m) ≥ 0`
  have hent_le : -(∑ i : Fin m, π i * Real.log (π i)) ≤ Real.log (m : ℝ) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm0
    have hkl : 0 ≤ ∑ i : Fin m, klScalar (π i) (1 / (m : ℝ)) :=
      Finset.sum_nonneg fun i _ => klScalar_nonneg (hπ.1 i) (by positivity)
    have hexp : ∑ i : Fin m, klScalar (π i) (1 / (m : ℝ)) =
        (∑ i : Fin m, π i * Real.log (π i)) + Real.log (m : ℝ) := by
      have hterm : ∀ i : Fin m,
          klScalar (π i) (1 / (m : ℝ)) = π i * Real.log (π i) + π i *
              Real.log (m : ℝ) - π i + 1 / (m : ℝ) := by
        intro i
        unfold klScalar
        rcases eq_or_lt_of_le (hπ.1 i) with h0 | hpos
        · rw [← h0]; simp
        · rw [Real.log_div (ne_of_gt hpos) (by positivity),
              Real.log_div one_ne_zero (ne_of_gt hm_pos), Real.log_one]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hπ.2]
      have h1m : ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by
        simp [ne_of_gt hm_pos]
      rw [h1m]; ring
    linarith
  rw [hlin0, zero_sub]
  have hmul := mul_le_mul_of_nonneg_left hent_le (le_of_lt (inv_pos.2 hlam))
  linarith

/-- The score of a message increases by one precisely on the output it predicts. -/
def gain (f : Fin m → Fin q) (b : Fin q) (i : Fin m) : ℝ := if f i = b then 1 else 0

lemma tilted_bound (hm : 0 < m) (hlam : 0 < lam) (hA : 0 < A)
    {u π : Fin m → ℝ} (hπ : π ∈ simplex m)
    (heq : conjObj lam A u π = conjK lam A u)
    (hmax : ∀ ν ∈ simplex m, conjObj lam A u ν ≤ conjObj lam A u π)
    (S : Finset (Fin m)) (f : Fin m → Fin q) (b : Fin q) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    let T := ∑ i ∈ Sᶜ, π i
    conjK lam A (fun i => u i + gain f b i) - conjK lam A u ≤
      load S π f b + T * a +
      lam⁻¹ * (Real.exp (-lam * a) * (T + (Real.exp lam - 1) * load Sᶜ π f b) - T) +
      S.card / (2 * A) := by
  intro T
  let v := gain f b
  let D := ∑ i ∈ S, π i * v i
  let B := Sᶜ
  have hpi_pos : ∀ i, 0 < π i := maximizer_pos hlam hA hπ hmax
  have bound : conjK lam A (fun i => u i + v i) - conjK lam A u ≤
      D + T * a + lam⁻¹ * (Real.exp (-lam * a) * (∑ i ∈ B, π i * Real.exp (lam * v i)) - T) +
      (S.card : ℝ) / (2 * A) := by
    obtain ⟨ν, hν, hν_eq, _⟩ := exists_maximizer_conjK hm lam A (fun i => u i + v i)
    rw [← hν_eq, ← heq, bregman_conjObj_eq hm hlam hA hπ hmax hν (fun i => v i)]
    let r : Fin m → ℝ := fun i => v i - a
    have hsplit_lin : ∑ i : Fin m, ν i * (v i) = a + ∑ i : Fin m, ν i * r i := by
      have : ∑ i : Fin m, ν i * (v i) = (∑ i : Fin m, ν i * a) + ∑ i : Fin m, ν i * r i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
      rw [this, ← Finset.sum_mul, hν.2, one_mul]
    rw [hsplit_lin]
    have hpart : ∀ f : Fin m → ℝ, (∑ i : Fin m, f i) = (∑ i ∈ S, f i) + ∑ i ∈ B, f i := fun f =>
      (Finset.sum_add_sum_compl S f).symm
    rw [hpart (fun i => ν i * r i), hpart (fun i => klScalar (ν i) (π i)),
        hpart (fun i => (ν i - π i) ^ 2)]
    have hklH : 0 ≤ lam⁻¹ * ∑ i ∈ S, klScalar (ν i) (π i) :=
      mul_nonneg (le_of_lt (inv_pos.2 hlam))
        (Finset.sum_nonneg fun i _ => klScalar_nonneg (hν.1 i) (hpi_pos i))
    have hsqB : 0 ≤ (A / 2) * ∑ i ∈ B, (ν i - π i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hH_bound : (∑ i ∈ S, ν i * r i) - (A / 2) * (∑ i ∈ S, (ν i - π i) ^ 2) ≤
        (∑ i ∈ S, π i * r i) + (S.card : ℝ) / (2 * A) := by
      have hcard_eq : (S.card : ℝ) / (2 * A) = ∑ _i ∈ S, (1 / (2*A)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hcard_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr2 : (r i) ^ 2 ≤ 1 := by
        unfold r v gain
        split <;> nlinarith
      have hcomp : ν i * r i - A / 2 * (ν i - π i) ^ 2 ≤ π i * r i + (r i) ^ 2 / (2 * A) := by
        have hsq : 0 ≤ (A * (ν i - π i) - r i) ^ 2 / (2 * A) := by positivity
        have hid : (π i * r i + (r i) ^ 2 / (2 * A)) - (ν i * r i - A / 2 * (ν i - π i) ^ 2) =
            (A * (ν i - π i) - r i) ^ 2 / (2 * A) := by
          field_simp [ne_of_gt hA]; ring
        linarith
      have h2A : (r i) ^ 2 / (2 * A) ≤ 1 / (2 * A) := by
        exact div_le_div_of_nonneg_right hr2 (by positivity)
      linarith
    have hB_bound : (∑ i ∈ B, ν i * r i) - lam⁻¹ * (∑ i ∈ B, klScalar (ν i) (π i)) ≤
        lam⁻¹ * (Real.exp (-lam * a) * (∑ i ∈ B, π i * Real.exp (lam * (v i))) - T) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hsum_le : ∑ i ∈ B, (ν i * r i - lam⁻¹ * klScalar (ν i) (π i)) ≤
          ∑ i ∈ B, (π i / lam) * (Real.exp (lam * r i) - 1) :=
        Finset.sum_le_sum fun i _ => fenchel_klScalar hlam (hν.1 i) (hpi_pos i)
      refine le_trans hsum_le (le_of_eq ?_)
      have hexp_split : ∀ i ∈ B,
          (π i / lam) * (Real.exp (lam * r i) - 1) =
          lam⁻¹ * (Real.exp (-lam * a) * (π i * Real.exp (lam * (v i))) - π i) := by
        intro i _
        have harg : Real.exp (lam * r i) = Real.exp (-lam * a) * Real.exp (lam * (v i)) := by
          rw [← Real.exp_add]; congr 1; dsimp [r]; ring
        rw [harg, div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl hexp_split, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
    have hH_simp : a + ∑ i ∈ S, π i * r i = D + T * a := by
      have hsum_H : ∑ i ∈ S, π i = 1 - T := by
        have htot := Finset.sum_add_sum_compl S π
        rw [hπ.2] at htot; linarith
      have hexp : ∑ i ∈ S, π i * r i = D - (∑ i ∈ S, π i) * a := by
        dsimp [r, D]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hexp, hsum_H]; ring
    linarith [hH_bound, hB_bound, hH_simp, hklH, hsqB]
  have hd : D = load S π f b := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold v gain
    split <;> simp
  have he : (∑ i ∈ B, π i * Real.exp (lam * v i)) = T + (Real.exp lam - 1) * load Sᶜ π f b := by
    unfold T load
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold v gain
    split <;> simp
    ring
  rw [hd, he] at bound
  exact bound

/-- The finite one-step estimate does not depend on the number of messages. -/
theorem one_step (hq : 0 < q) (hm : 0 < m) (hb : 0 < β) (hmb : 1 ≤ (m : ℝ) * β)
    (hc : 2 ≤ ((q : ℝ) + 1) * β) (htarget : Target q β lam H)
    (hl : 0 < lam) (ha : 0 < A) (het : 0 < η) (x : Fin m → ℝ) :
    ∃ f : Fin m → Fin q, ∀ b : Fin q,
      value β lam A (fun i => x i + gain f b i) - value β lam A x ≤
        H + (Real.exp lam - 1) * η / lam + 1 / (2 * A * η) := by
  obtain ⟨y, hy, hye, hmin⟩ := attained hm hb hmb lam A x
  let u := fun i => x i - y i
  obtain ⟨w, hw, he, hmax⟩ := exists_maximizer_conjK hm lam A u
  have hcap := cap_at_min hm hl ha hy hmin hw he hmax
  obtain ⟨f, hf⟩ := assign hq hl hb hc htarget hw.1 hcap hw.2 het
  let S := Finset.univ.filter fun i => η ≤ w i
  let T := ∑ i ∈ Sᶜ, w i
  have hcard : S.card * η ≤ (1 : ℝ) := by
    calc
      _ = ∑ _i ∈ S, η := by simp
      _ ≤ ∑ i ∈ S, w i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, w i := Finset.sum_le_univ_sum_of_nonneg hw.1
      _ = 1 := hw.2
  have hcnt : (S.card : ℝ) / (2*A) ≤ 1 / (2*A*η) := by
    rw [← div_div (1 : ℝ) (2 * A) η, le_div_iff₀ het, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcard (by positivity)
  refine ⟨f, fun b => ?_⟩
  obtain ⟨a, ha0, ha1, hd, hz⟩ := hf b
  let v := fun i => x i + gain f b i
  obtain ⟨z, _, hze, htrial⟩ := attained hm hb hmb lam A v
  have hdiff : value β lam A v - value β lam A x ≤
      conjK lam A (fun i => u i + gain f b i) - conjK lam A u := by
    rw [← hze, ← hye]
    refine le_trans (sub_le_sub_right (htrial y hy) _) ?_
    have heq : (fun i => v i - y i) = fun i => u i + gain f b i := by
      ext i; unfold v u; ring
    unfold cost
    rw [heq, add_sub_add_left_eq_sub]
  refine le_trans hdiff (le_trans (tilted_bound hm hl ha hw he hmax S f b ha0 ha1) ?_)
  refine add_le_add (add_le_add hd ?_) hcnt
  change lam⁻¹ * (Real.exp (-lam*a) * (T + (Real.exp lam - 1) * load Sᶜ w f b) - T) ≤ _
  rw [inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hl.le
  have hsmall : Real.exp (-lam*a) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) ha0)
  have hmul : Real.exp (-lam*a) * Real.exp (lam*a) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hr : 0 ≤ (Real.exp lam - 1) * η :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.2 hl.le)) het.le
  change (Real.exp lam - 1) * load Sᶜ w f b ≤ T * _ + _ at hz
  linarith only [mul_le_mul_of_nonneg_left hz (Real.exp_pos (-lam*a)).le,
    mul_le_mul_of_nonneg_right hsmall hr, congrArg (fun z : ℝ => z * T) hmul]

end G5.Qary
