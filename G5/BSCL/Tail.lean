module

public import G5.BSCL.Step
public import BscFeedbackReliability.HybridPotential

/-!
# A list covering the full exponential tail at every leaf
-/

@[expose] public section

namespace G5.BSCL

open BscFeedbackReliability

open FeedbackListDecoding (totalWeight totalWeight_pos listHybridPot dyadicOrderPotH)

theorem tail_cover {m L : ℕ} (hm : L + 1 ≤ m) {lam κ A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (ha : lam ≤ κ) (x : Fin m → ℝ) :
    ∃ d : Finset (Fin m), d.card ≤ L ∧
      ∑ i ∈ dᶜ, Real.exp (κ * x i) ≤
        Real.exp (κ * (pot hm lam A x + A * totalWeight L / 2)) := by
  let W : ℝ := totalWeight L
  have hw : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  have hm0 : 0 < m := by omega
  obtain ⟨y, hy, _⟩ := FeedbackListDecoding.exists_minimizer_listHybridPot hm hlam hA x
  let b := FeedbackListDecoding.sortedDesc y ⟨L, hm⟩
  let d := Finset.univ.filter fun i : Fin m => b < y i
  have hd : d.card ≤ L :=
    FeedbackListDecoding.card_filter_gt_le_of_sortedDesc_le y L hm le_rfl
  refine ⟨d, hd, ?_⟩
  let S := dᶜ
  have hS_ne : S.Nonempty := by
    apply Finset.card_pos.mp
    unfold S
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hlam_bound : ∑ i ∈ S, Real.exp (lam * x i) ≤
      Real.exp (lam * (pot hm lam A x + A * W / 2)) := by
    let Z : ℝ := ∑ i ∈ S, Real.exp (lam * x i)
    have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) hS_ne
    -- Test the Gibbs distribution on the entire complement of the selected list.
    let πs : Fin m → ℝ := fun i => if i ∈ S then Real.exp (lam * x i) / Z else 0
    have hπs_mem : πs ∈ simplex m := by
      constructor
      · intro i; dsimp [πs]; split_ifs
        · exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)
        · exact le_rfl
      · dsimp [πs]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_div, div_self (ne_of_gt hZ_pos)]
    have hy_le : W * b ≤ dyadicOrderPotH L y :=
      FeedbackListDecoding.totalWeight_mul_sortedDesc_le_dyadicOrderPotH hm y
    have hy_le_F : ∀ i ∈ S, y i ≤ b := by
      intro i hi
      simpa [S, d] using hi
    have hdot_y : ∑ i : Fin m, πs i * y i ≤ b := by
      calc ∑ i : Fin m, πs i * y i
          ≤ ∑ i : Fin m, πs i * b := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp [πs]
            split_ifs with hi
            · exact mul_le_mul_of_nonneg_left (hy_le_F i hi)
                (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos))
            · simp
        _ = b := by rw [← Finset.sum_mul, hπs_mem.2, one_mul]
    have hsq_le1 : ∑ i : Fin m, (πs i) ^ 2 ≤ 1 := by
      calc ∑ i : Fin m, (πs i) ^ 2 ≤ ∑ i : Fin m, πs i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle1 : πs i ≤ 1 := by
              calc πs i ≤ ∑ k : Fin m, πs k :=
                  Finset.single_le_sum (fun k _ => hπs_mem.1 k) (Finset.mem_univ i)
                _ = 1 := hπs_mem.2
            nlinarith [hπs_mem.1 i]
        _ = 1 := hπs_mem.2
    -- Compute `∑ πs i * x i - lam⁻¹ * ∑ πs i * log (πs i) = lam⁻¹ * log Z`
    have hgibbs : (∑ i : Fin m, πs i * x i) - lam⁻¹ * (∑ i : Fin m, πs i * Real.log (πs i)) =
        lam⁻¹ * Real.log Z := by
      have hent : ∑ i : Fin m, πs i * Real.log (πs i) =
          lam * (∑ i : Fin m, πs i * x i) - Real.log Z := by
        have hterm : ∀ i : Fin m,
            πs i * Real.log (πs i) = lam * (πs i * x i) - πs i * Real.log Z := by
          intro i
          dsimp [πs]
          split_ifs with hi
          · rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos), Real.log_exp]; ring
          · simp
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hπs_mem.2, one_mul]
      rw [hent]
      field_simp [ne_of_gt hlam]
      ring
    let q : Fin m → ℝ := fun i => W * πs i
    have hq : q ∈ FeedbackListDecoding.wSimplex L m := by
      refine ⟨fun i => mul_nonneg hw.le (hπs_mem.1 i), ?_⟩
      unfold q
      rw [← Finset.mul_sum, hπs_mem.2, mul_one]
    have hK := FeedbackListDecoding.conjObj_le_conjK L hm0 lam A (fun i => x i - y i) hq
    have hobj : FeedbackListDecoding.conjObj L lam A (fun i => x i - y i) q =
        W * ((∑ i, πs i * x i) - lam⁻¹ * (∑ i, πs i * Real.log (πs i))) -
        W * (∑ i, πs i * y i) - A / 2 * W^2 * (∑ i, πs i ^ 2) := by
      have hr (i) : q i / (totalWeight L : ℝ) = πs i := mul_div_cancel_left₀ _ hw.ne'
      unfold FeedbackListDecoding.conjObj FeedbackListDecoding.regJ
      simp_rw [hr, q, mul_assoc, mul_sub, mul_pow, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hobj, hgibbs] at hK
    have hle : lam⁻¹ * Real.log Z ≤ pot hm lam A x + A * W / 2 := by
      unfold pot
      rw [← sub_le_iff_le_add, le_div_iff₀ hw, ← hy]
      linarith only [hK, hy_le, mul_le_mul_of_nonneg_left hdot_y hw.le,
        mul_le_mul_of_nonneg_left hsq_le1 (show 0 ≤ A / 2 * W^2 by positivity)]
    apply (Real.log_le_iff_le_exp hZ_pos).mp
    have := mul_le_mul_of_nonneg_left hle hlam.le
    rwa [mul_inv_cancel_left₀ hlam.ne'] at this
  -- Raise `hlam_bound` to power `a = κ / lam ≥ 1` using `∑ u_k^a ≤ (∑ u_k)^a`.
  let a := κ / lam
  have ha1 : 1 ≤ a := (one_le_div hlam).2 ha
  let Tset := S
  have hTset_ne : Tset.Nonempty := hS_ne
  let S_lam := ∑ k ∈ Tset, Real.exp (lam * x k)
  have hS_pos : 0 < S_lam := Finset.sum_pos (fun _ _ => Real.exp_pos _) hTset_ne
  have hpow_sum : ∑ k ∈ Tset, Real.exp (κ * x k) ≤ S_lam ^ a := by
    have hterm : ∀ k ∈ Tset, Real.exp (κ * x k) ≤ (Real.exp (lam *
        x k) / S_lam) * S_lam ^ a := by
      intro k hk
      have hu_pos : 0 < Real.exp (lam * x k) := Real.exp_pos _
      have hu_le : Real.exp (lam * x k) ≤ S_lam :=
        Finset.single_le_sum (fun j _ => (Real.exp_pos (lam * x j)).le) hk
      have hrat_le1 : Real.exp (lam * x k) / S_lam ≤ 1 := (div_le_one hS_pos).2 hu_le
      have hrat_pos : 0 < Real.exp (lam * x k) / S_lam := div_pos hu_pos hS_pos
      have hrpow_le : (Real.exp (lam * x k) / S_lam) ^ a ≤
          Real.exp (lam * x k) / S_lam :=
        Real.rpow_le_self_of_le_one (le_of_lt hrat_pos) hrat_le1 ha1
      have hmul := mul_le_mul_of_nonneg_right hrpow_le (le_of_lt (Real.rpow_pos_of_pos hS_pos a))
      rw [Real.div_rpow (le_of_lt hu_pos) (le_of_lt hS_pos),
          div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hS_pos a))] at hmul
      have hexp_a : Real.exp (lam * x k) ^ a = Real.exp (κ * x k) := by
        rw [← Real.exp_mul]
        congr 1; dsimp [a]; field_simp [ne_of_gt hlam]
      rwa [hexp_a] at hmul
    calc ∑ k ∈ Tset, Real.exp (κ * x k)
        ≤ ∑ k ∈ Tset, (Real.exp (lam * x k) / S_lam) * S_lam ^ a :=
            Finset.sum_le_sum hterm
      _ = (∑ k ∈ Tset, Real.exp (lam * x k) / S_lam) * S_lam ^ a :=
          (Finset.sum_mul _ _ _).symm
      _ = S_lam ^ a := by rw [← Finset.sum_div, div_self (ne_of_gt hS_pos), one_mul]
  calc ∑ k ∈ Tset, Real.exp (κ * x k)
      ≤ S_lam ^ a := hpow_sum
    _ ≤ (Real.exp (lam * (pot hm lam A x + A * W / 2))) ^ a :=
        Real.rpow_le_rpow (le_of_lt hS_pos) hlam_bound (by linarith)
    _ = Real.exp (κ * (pot hm lam A x + A * W / 2)) := by
        rw [← Real.exp_mul]; congr 1; dsimp [a]; field_simp [ne_of_gt hlam]

theorem leaf_bound {L m n : ℕ} (hm : L + 1 ≤ m) {p lam A : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hlam : 0 < lam) (hA : 0 < A)
    (ha : lam ≤ kappa p) (enc : FeedbackEncoder m n) :
    best L p n m ≤
      ((2 * Real.sqrt (p * (1-p))) ^ n / (m : ℝ)) *
        (Real.exp (kappa p * (A * totalWeight L / 2)) *
          ((1 / (2 : ℝ) ^ n) *
            ∑ y : Fin n → Bool, Real.exp (kappa p * pot hm lam A (scoreOf enc y)))) := by
  choose d hd ht using fun y => tail_cover hm hlam hA ha (scoreOf enc y)
  let dec : ListRule L m n := fun y => ⟨d y, hd y⟩
  refine le_trans (best_le hp0.le (by linarith) enc dec) ?_
  unfold miss
  rw [Finset.sum_comm]
  have hm' : 0 < m := by omega
  let R := (Real.sqrt (p * (1-p)))^n
  have h (y : Fin n → Bool) :
      (∑ i, if i ∉ (dec y).val then bscProb p enc i y else 0) ≤
        R * (Real.exp (kappa p * (A * totalWeight L / 2)) *
          Real.exp (kappa p * pot hm lam A (scoreOf enc y))) := by
    have he : Finset.univ.filter (fun i => i ∉ (dec y).val) = (d y)ᶜ := by
      ext i; simp [dec]
    rw [← Finset.sum_filter, he, ← Real.exp_add, ← mul_add, add_comm (A * _ / 2)]
    simp_rw [bscProb_eq_exp_score hp0 hp1, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ht y) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y)
    (by positivity)) (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow]
  unfold R
  field_simp

end G5.BSCL
