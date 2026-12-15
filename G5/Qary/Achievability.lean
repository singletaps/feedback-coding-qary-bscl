module

public import G5.Qary.Step
public import G5.Qary.Game

/-!
# Achievability with one common action per prefix

The potential controls the count of surviving labels at the leaf. To bound
the best possible rate from below we test exactly one more message than
the maximum, which avoids rounding an exponentially growing message set.
-/

@[expose] public section

namespace G5.Qary

variable {q K m n r : ℕ} {lam H e : ℝ}

noncomputable def cap (K : ℕ) : ℝ := 1 / (K : ℝ)
noncomputable def radius (K : ℕ) : ℝ := 1 - cap K

noncomputable def rate (q K : ℕ) (e : ℝ) (n : ℕ) : ℝ :=
  Real.log (messages q K n e : ℝ) / (n : ℝ)

lemma cap_pos (hk : 0 < K) : 0 < cap K := by unfold cap; positivity

lemma cap_size (hk : 0 < K) (hm : K ≤ m) : 1 ≤ (m : ℝ) * cap K := by
  rw [cap, ← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.2 hk : 0 < (K : ℝ))]
  exact_mod_cast hm

lemma cap_room (hk : 0 < K) (hc : 2*K ≤ q+1) : 2 ≤ ((q : ℝ)+1) * cap K := by
  rw [cap, ← mul_div_assoc, mul_one, le_div_iff₀ (Nat.cast_pos.2 hk : 0 < (K : ℝ))]
  exact_mod_cast hc

noncomputable def overhead (lam A η : ℝ) := (Real.exp lam - 1)*η/lam + 1/(2*A*η)

noncomputable def score (t : ℕ) (c : Fin m → ℕ) (i : Fin m) : ℝ :=
  (t : ℝ) - c i

lemma score_update (c : Fin m → ℕ) (t : ℕ) (f : Fin m → Fin q) (b : Fin q) :
    score (t+1) (update c f b) = fun i => score t c i + gain f b i := by
  ext i
  unfold score update gain
  split <;> push_cast <;> ring

lemma win_from (hk : 0 < K) (hm : K ≤ m) (hc : 2*K ≤ q+1)
    (ht : Target q (cap K) lam H) (hl : 0 < lam)
    {A η : ℝ} (ha : 0 < A) (hη : 0 < η)
    (t : ℕ) (c : Fin m → ℕ)
    (hbudget : value (cap K) lam A (score t c) +
        n * (H + overhead lam A η) + A/(2*K) < (t : ℝ) + n - r) :
    Wins q K r n c := by
  induction n generalizing t c with
  | zero =>
    rw [Wins]
    simp only [Nat.cast_zero, zero_mul, add_zero] at hbudget
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (few_above hk hm hl A (score t c))
    intro i hi
    have hi' : (c i : ℝ) ≤ r := Nat.cast_le.2 (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold cap at hbudget
    unfold score at *
    linarith
  | succ n ih =>
    have hq : 0 < q := by omega
    obtain ⟨f, hf⟩ := one_step hq (hk.trans_le hm) (cap_pos hk) (cap_size hk hm)
      (cap_room hk hc) ht hl ha hη (score t c)
    rw [Wins]
    refine ⟨f, fun b => ih (t+1) (update c f b) ?_⟩
    rw [score_update]
    push_cast at hbudget ⊢
    unfold overhead at *
    linarith only [hbudget, hf b]

theorem finite_achievability (hk : 0 < K) (hm : K ≤ m) (hc : 2*K ≤ q+1)
    (ht : Target q (cap K) lam H) (hl : 0 < lam)
    {A η : ℝ} (ha : 0 < A) (hη : 0 < η) (he : 0 ≤ e)
    (hbudget : lam⁻¹ * Real.log m + n * (H + overhead lam A η) + A/(2*K) <
      (n : ℝ) * (1-e)) :
    Admissible q K n e m := by
  unfold Admissible
  apply win_from hk hm hc ht hl ha hη 0
  have h0 := at_zero (hk.trans_le hm) (cap_pos hk) (cap_size hk hm) hl ha
  have hfloor := Nat.floor_le (show 0 ≤ e * (n : ℝ) by positivity)
  unfold score
  simp only [Nat.cast_zero, sub_zero, zero_add]
  linarith

lemma base_size (hq : 0 < q) (hk : 2 ≤ K) (e : ℝ) (n : ℕ) :
    K-1 ≤ messages q K n e :=
  below_max (by omega) (show Admissible q K n e (K-1) from small_wins hq (by omega) n _ _)

lemma one_message (hq : 0 < q) (hk : 2 ≤ K) (e : ℝ) (n : ℕ) :
    (1 : ℝ) ≤ messages q K n e := by
  exact_mod_cast (show 1 ≤ messages q K n e by have := base_size hq hk e n; omega)

lemma rate_nonneg (hq : 0 < q) (hk : 2 ≤ K) (e : ℝ) (n : ℕ) : 0 ≤ rate q K e n :=
  div_nonneg (Real.log_nonneg (one_message hq hk e n)) (Nat.cast_nonneg _)

lemma lower_finite (hk : 2 ≤ K) (hc : 2*K ≤ q+1)
    (ht : Target q (cap K) lam H) (hl : 0 < lam)
    {A η : ℝ} (ha : 0 < A) (hη : 0 < η) (he : 0 ≤ e) (hn : 0 < n) :
    (1-e-H-overhead lam A η)*lam - (Real.log 2 + lam*(A/(2*K))) / n ≤ rate q K e n := by
  have hq : 0 < q := by omega
  let M := messages q K n e
  have hm : K ≤ M+1 := by have : K-1 ≤ M := base_size hq hk e n; omega
  have hk' : 0 < K := by omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hmiss : (n : ℝ) * (1-e) ≤ lam⁻¹ * Real.log ((M+1 : ℕ) : ℝ) +
      n * (H + overhead lam A η) + A/(2*K) := by
    by_contra! h
    have hh : M+1 ≤ M := below_max hk' (finite_achievability hk' hm hc ht hl ha hη he h)
    omega
  have hm1 : 1 ≤ (M : ℝ) := one_message hq hk e n
  have hu : Real.log ((M+1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (M : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmiss hl.le
  rw [mul_add, mul_add, mul_inv_cancel_left₀ hl.ne'] at hmul
  unfold rate
  rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
  change _ ≤ Real.log (M : ℝ)
  linarith only [hu, hmul]

theorem achievable (hk : 2 ≤ K) (hc : 2*K ≤ q+1)
    (ht : Target q (cap K) lam H) (hl : 0 < lam) (he : 0 ≤ e)
    {R : ℝ} (hr : R < (1-e-H)*lam) :
    ∀ᶠ n : ℕ in Filter.atTop, R ≤ rate q K e n := by
  have hcst : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.2 hl)
  let δ := ((1-e-H)*lam-R)/3
  have hd : 0 < δ := by unfold δ; linarith
  let η := δ / (Real.exp lam - 1)
  have hη : 0 < η := div_pos hd hcst
  let A := lam / (2*η*δ)
  have ha : 0 < A := by unfold A; positivity
  have hsmall : overhead lam A η * lam = 2*δ := by
    have h1 : 1/(2*A*η) = δ/lam := by unfold A; field_simp
    unfold overhead
    rw [h1, add_mul, div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hl.ne']
    unfold η
    rw [mul_div_cancel₀ _ hcst.ne']
    ring
  have hlim := (tendsto_const_nhds (x := Real.log 2 + lam*(A/(2*K)))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Filter.eventually_ge_atTop 1, hlim.eventually (Iic_mem_nhds hd)] with n hn hh
  apply le_trans _ (lower_finite hk hc ht hl ha hη he hn)
  unfold δ at hsmall hh
  linarith only [hh, hsmall]

end G5.Qary
