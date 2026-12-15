module

public import G5.Qary.Code
public import G5.Qary.Limit

/-!
# G5-QARY. Exact feedback list capacity for q ≥ 2L+1

Here `K` is the first forbidden list size L+1. The public rate has
denominator n log q. The list size and alphabet stay fixed in the limit.
-/

@[expose] public section

namespace G5.Qary

open Filter BscFeedbackReliability

variable {q K L : ℕ} {y e : ℝ}

noncomputable def capacityNats (q K : ℕ) (y e : ℝ) : ℝ :=
  if e ≤ junction q K y then entropyRate q e
  else if e < radius K then (radius K-e)*slope K y else 0

/-- The q-ary entropy with the continuous endpoint convention. -/
noncomputable def qEntropy (q : ℕ) (e : ℝ) : ℝ :=
  (-(e*Real.log e + (1-e)*Real.log (1-e)) + e*Real.log ((q : ℝ)-1)) / Real.log q

lemma entropy_unit (hq : 2 ≤ q) (e : ℝ) :
    entropyRate q e / Real.log q = 1 - qEntropy q e := by
  have hlog : 0 < Real.log q := Real.log_pos (by linarith [alphabet hq])
  have := log2_pos_denom
  unfold entropyRate qEntropy binEntropy log2
  field_simp
  ring

theorem limit_nats (hk : 2 ≤ K) (hc : 2*K ≤ q+1) (hy : Root q K y) (he : 0 ≤ e) :
    Tendsto (rate q K e) atTop (nhds (capacityNats q K y e)) := by
  unfold capacityNats
  split
  next h =>
    rcases he.eq_or_lt with rfl | he'
    · exact zero_limit hk hc hy
    · exact low_limit hk hc hy he' h
  next h =>
    split
    next he' => exact line_limit hk hc hy (le_of_not_ge h) he'
    next he' => exact high_limit hk (by omega) (le_of_not_gt he')

/-- Fixed-list capacity in q-ary symbols, including both endpoints. -/
theorem exact_qary_capacity (hL : 1 ≤ L) (hq : 2*L+1 ≤ q) (hy : Root q (L+1) y)
    (he : 0 ≤ e) :
    Tendsto (fun n : ℕ => Real.log (messages q (L+1) n e : ℝ) / (n * Real.log q))
      atTop (nhds (if e ≤ junction q (L+1) y then 1 - qEntropy q e
        else if e < radius (L+1) then (radius (L+1)-e)*slope (L+1) y / Real.log q
        else 0)) := by
  have h := (limit_nats (by omega) (by omega) hy he).div_const (Real.log q)
  simpa only [rate, div_div, capacityNats, ite_div,
    entropy_unit (q := q) (by omega), zero_div] using h

/-- A root and a single junction working simultaneously for every error fraction. -/
theorem exact_qary_piecewise (hL : 1 ≤ L) (hq : 2*L+1 ≤ q) :
    ∃ y : ℝ, Root q (L+1) y ∧ 0 < junction q (L+1) y ∧
      junction q (L+1) y < radius (L+1) ∧
      ∀ e : ℝ, 0 ≤ e →
        Tendsto (fun n : ℕ => Real.log (messages q (L+1) n e : ℝ) / (n * Real.log q))
          atTop (nhds (if e ≤ junction q (L+1) y then 1 - qEntropy q e
            else if e < radius (L+1) then (radius (L+1)-e)*slope (L+1) y / Real.log q
            else 0)) := by
  obtain ⟨y, hy, _⟩ := unique_root (K := L+1) (q := q) (by omega) (by omega)
  exact ⟨y, hy, junction_pos (by omega) hy, junction_lt (by omega) (by omega) hy,
    fun _ he => exact_qary_capacity hL hq hy he⟩

/-- For unique decoding the junction is exactly 1/q for every q ≥ 3. -/
theorem exact_unique_decoding (hq : 3 ≤ q) (he : 0 ≤ e) :
    Tendsto (fun n : ℕ => Real.log (messages q 2 n e : ℝ) / (n * Real.log q))
      atTop (nhds (if e ≤ 1/(q : ℝ) then 1 - qEntropy q e
        else if e < 1/2 then (1-2*e)*Real.log ((q : ℝ)-1) / Real.log q else 0)) := by
  have hc : 1 < (q : ℝ)-1 := by
    have : 3 ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hy : Root q 2 ((q : ℝ)-1) := by
    refine ⟨hc, ?_⟩
    simp [Finset.sum_range_succ]
  have hj : junction q 2 ((q : ℝ)-1) = 1/(q : ℝ) := by
    rw [junction, root_eq hy]
    have hp : 0 < (q : ℝ) := by linarith
    have hp' : 0 < (q : ℝ)-1 := by linarith
    field_simp
  have hr : radius 2 = 1/2 := by norm_num [radius, cap]
  have hs : (1/2-e)*slope 2 ((q : ℝ)-1) = (1-2*e)*Real.log ((q : ℝ)-1) := by
    unfold slope
    push_cast
    ring
  have h := exact_qary_capacity (L := 1) le_rfl hq hy he
  rw [show 1+1 = (2 : ℕ) by rfl, hj, hr, hs] at h
  exact h

end G5.Qary
