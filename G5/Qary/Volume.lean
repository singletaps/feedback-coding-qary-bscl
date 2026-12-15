module

public import G5.Qary.Game

/-!
# Finite prefix bound with the full q-ary ball volume
-/

@[expose] public section

namespace G5.Qary

lemma empty_ball (q j a c : ℕ) (h : a < c) : volume q a j c = 0 := by
  induction j generalizing c with
  | zero => simp [volume, h.not_ge]
  | succ j ih => rw [volume, ih c h, ih (c+1) (by omega), mul_zero, add_zero]

lemma volume_eq (q j a c : ℕ) :
    volume q (c+a) j c = ∑ k ∈ Finset.range (a+1), Nat.choose j k * (q-1)^k := by
  induction j generalizing a c with
  | zero =>
    rw [volume, Finset.sum_range_succ']
    simp
  | succ j ih =>
    rw [volume, ih a c]
    cases a with
    | zero => simp [empty_ball q j c (c+1) (by omega)]
    | succ a =>
      rw [show c + a.succ = c+1 + a by omega, ih a (c+1)]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_succ_succ,
        add_mul, Finset.sum_add_distrib]
      have he (k : ℕ) :
          (q-1)*(Nat.choose j k * (q-1)^k) = Nat.choose j k * (q-1)^(k+1) := by ring
      simp only [he, Nat.succ_eq_add_one]
      omega

theorem full_ball_converse {m n q K j a : ℕ} {e : ℝ}
    (hK : 0 < K) (hm : Admissible q K n e m)
    (hj : j ≤ n) (ha : a + ((n-j) - (n-j)/K) ≤ ⌊e * (n : ℝ)⌋₊) :
    m * (∑ k ∈ Finset.range (a+1), Nat.choose j k * (q-1)^k) ≤ (K-1)*q^j := by
  have h := prefix_volume (c := fun _ : Fin m => 0) (j := j) (n := n-j) (q := q)
    hK (by rw [Nat.add_sub_of_le hj]; exact hm) ha
  have hx := volume_eq q j a 0
  rw [zero_add] at hx
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hx] using h

end G5.Qary
