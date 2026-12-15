module

public import G5.BSCL.Model
public import FeedbackListDecoding.HybridListPotential

/-!
# Heavy signed drift or light conditional entropy
-/

@[expose] public section

namespace G5.BSCL

open FeedbackListDecoding

theorem split_step {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) (x : Fin m → ℝ) :
    let W : ℝ := (totalWeight L : ℝ)
    let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
    let err := 2 * W / (A * η) + K_lam * η
    let gain := fun (s : Fin m → Bool) (b : Bool) =>
      listHybridPot L lam A (fun i => x i + signVal b * signVal (s i)) - listHybridPot L lam A x
    ∃ s, (∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ ∀ b, gain s b ≤ signVal b * d + err) ∨
      (∀ b, gain s b ≤ W / lam * Real.log (Real.cosh lam) + err) := by
  intro W K_lam err gain
  have hm0 : 0 < m := by omega
  have hW_pos : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  obtain ⟨y, hy_eq, hy_min⟩ := exists_minimizer_listHybridPot hm hlam hA x
  let u : Fin m → ℝ := fun i => x i - y i
  obtain ⟨p, hp, hp_eq, hp_max⟩ := exists_maximizer_conjK L hm0 lam A u
  have hpi_pos : ∀ i, 0 < p i := maximizer_pos hlam hA hp hp_max
  let H : Finset (Fin m) := Finset.univ.filter fun i => η ≤ p i
  let B : Finset (Fin m) := Hᶜ
  let T : ℝ := ∑ i ∈ B, p i
  have hH_card : (H.card : ℝ) ≤ W / η := by
    have h1 : (H.card : ℝ) * η ≤ ∑ i ∈ H, p i := by
      calc (H.card : ℝ) * η = ∑ _i ∈ H, η := by simp
        _ ≤ ∑ i ∈ H, p i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ H, p i ≤ W := by
      dsimp [W]; rw [← hp.2]; exact Finset.sum_le_univ_sum_of_nonneg fun i => hp.1 i
    rw [le_div_iff₀ hη0]; linarith
  -- Choose heavy signs with imbalance in [0,1] by the dyadic greedy lemma.
  have hex_sH : ∃ sH : Fin m → ℝ, (∀ i, sH i = 1 ∨ sH i = -1) ∧
      0 ≤ ∑ i ∈ H, p i * sH i ∧ ∑ i ∈ H, p i * sH i ≤ 1 := by
    obtain ⟨d, hdL, hhead, htail⟩ := minimizer_dyadic_structure hm hlam hA hy_min hp hp_eq hp_max
    have hdm : d ≤ m := by omega
    -- Restrict weights to `H` in sorted coordinates `q k = if descPerm y k ∈ H then p (descPerm y
    -- k) else 0`
    let q : Fin m → ℝ := fun k => if descPerm y k ∈ H then p (descPerm y k) else 0
    have hq_head : ∀ k : Fin m, k.val < d → q k = (2 : ℝ) ^ k.val := by
      intro k hk
      have hpk := hhead k hk
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k.val := one_le_pow₀ (by norm_num)
      have hmem : descPerm y k ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      simp [q, hmem, hpk]
    have hq_tail : ∀ k : Fin m, d ≤ k.val → 0 ≤ q k ∧ q k ≤ (2 : ℝ) ^ d := by
      intro k hk
      have hpk := htail k hk
      dsimp [q]; split_ifs
      · exact hpk
      · exact ⟨le_rfl, by positivity⟩
    let sG_sorted : Fin m → Bool := greedySignsSorted q d hdm
    have habs_sorted : |∑ k : Fin m, q k * signVal (sG_sorted k)| ≤ 1 :=
      abs_sum_greedySignsSorted_le_one q d hdm hq_head hq_tail
    let s0 : Fin m → ℝ := fun i => signVal (sG_sorted ((descPerm y).symm i))
    have hs0_pm : ∀ i, s0 i = 1 ∨ s0 i = -1 := fun i => by
      dsimp [s0]; cases sG_sorted ((descPerm y).symm i) <;> simp [signVal]
    have hsum_eq : ∑ i ∈ H, p i * s0 i = ∑ k : Fin m, q k * signVal (sG_sorted k) := by
      have hfilt : ∑ k : Fin m, q k * signVal (sG_sorted k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => descPerm y k ∈ H),
            p (descPerm y k) * signVal (sG_sorted k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [q]; split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun i _ => (descPerm y).symm i) ?_ ?_ ?_ ?_
      · intro i hi; simp [hi]
      · intro i1 _ i2 _ h; exact (descPerm y).symm.injective h
      · intro k hk
        have hmem : descPerm y k ∈ H := (Finset.mem_filter.mp hk).2
        exact ⟨descPerm y k, hmem, by simp⟩
      · intro i _; simp [s0]
    rw [← hsum_eq] at habs_sorted
    by_cases hnn : 0 ≤ ∑ i ∈ H, p i * s0 i
    · exact ⟨s0, hs0_pm, hnn, (abs_le.mp habs_sorted).2⟩
    · refine ⟨fun i => -s0 i, fun i => by rcases hs0_pm i with h | h <;> simp [h], ?_, ?_⟩
      · have hneg : ∑ i ∈ H, p i * (-s0 i) = -(∑ i ∈ H, p i * s0 i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hneg]; linarith
      · have hneg : ∑ i ∈ H, p i * (-s0 i) = -(∑ i ∈ H, p i * s0 i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hneg]; linarith [(abs_le.mp habs_sorted).1]
  obtain ⟨sH, hsH_pm, hD0, hD1⟩ := hex_sH
  let D := ∑ i ∈ H, p i * sH i
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ => hp.1 i
  have hT_leW : T ≤ W := by
    dsimp [W]; rw [← hp.2]; exact Finset.sum_le_univ_sum_of_nonneg fun i => hp.1 i
  have hK_lam_nn : 0 ≤ K_lam := by
    dsimp [K_lam]
    have hs0 : 0 ≤ Real.sinh lam := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -lam ≤ lam by linarith)]
    exact div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hs0) (le_of_lt hlam)
  have hKη_nn : 0 ≤ K_lam * η := mul_nonneg hK_lam_nn (le_of_lt hη0)
  -- Apply the heavy and light estimates before choosing the signs on the light set.
  have hstep_G : ∀ (s : Fin m → ℝ), (∀ i, s i = 1 ∨ s i = -1) → (∀ i ∈ H, s i = sH i) →
      ∀ b : ℝ, (b = 1 ∨ b = -1) →
      listHybridPot L lam A (fun i => x i + b * s i) - listHybridPot L lam A x ≤
        b * D + (if T = 0 then 0 else
          (T / lam) * Real.log (Real.cosh lam + b * ((∑ i ∈ B, p i * s i) / T) * Real.sinh lam)) +
        2 * W / (A * η) := by
    intro s hs_pm hs_H b hb
    have hG_le : listHybridPot L lam A (fun i => x i + b * s i) - listHybridPot L lam A x ≤
        conjK L lam A (fun i => u i + b * s i) - conjK L lam A u := by
      have h1 := listHybridPot_le hm hlam hA (fun i => x i + b * s i) y
      have hrew : (fun i => x i + b * s i - y i) = fun i => u i + b * s i := by
        ext i; dsimp [u]; ring
      rw [hrew] at h1; linarith only [h1, hy_eq]
    have hsplit := conjK_step_split hm0 hlam hA hp hp_eq hp_max H s hs_pm b hb
    have hD_eq : ∑ i ∈ H, p i * s i = D := Finset.sum_congr rfl fun i hi => by rw [hs_H i hi]
    have h2H_le : 2 * (H.card : ℝ) / A ≤ 2 * W / (A * η) := by
      calc 2 * (H.card : ℝ) / A ≤ 2 * (W / η) / A :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_card
                (by norm_num)) (le_of_lt hA)
        _ = 2 * W / (A * η) := by field_simp [ne_of_gt hA, ne_of_gt hη0]
    rw [hD_eq] at hsplit
    linarith only [hG_le, hsplit, h2H_le]
  -- Helper converting `s : Fin m → ℝ` (`±1`) to `s_b : Fin m → Bool`
  have to_bool : ∀ (s : Fin m → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      ∃ s_b : Fin m → Bool, ∀ i, signVal (s_b i) = s i := fun s hs_pm =>
    ⟨fun i => decide (s i = 1), fun i => by
      by_cases h1 : s i = 1
      · simp [signVal, h1]
      · rcases hs_pm i with h | h
        · exact absurd h h1
        · simp [signVal, h]; norm_num⟩
  -- Step 3: Case split `T ≤ D` vs `D < T`
  by_cases hTD : T ≤ D
  · -- Case 1: `T ≤ D` (includes `T = 0`), set `s = -1` on `B` -> gain `b(D - T) ≤ 1`
    let s : Fin m → ℝ := fun i => if i ∈ H then sH i else -1
    have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
      dsimp [s]; split_ifs
      · exact hsH_pm i
      · exact Or.inr rfl
    obtain ⟨s_b, hs_b⟩ := to_bool s hs_pm
    refine ⟨s_b, Or.inl ⟨D-T, sub_nonneg.mpr hTD, by linarith only [hD1, hT_nn], fun b => ?_⟩⟩
    dsimp only [gain, err]
    have hb_pm : signVal b = 1 ∨ signVal b = -1 := by cases b <;> simp [signVal]
    have harg : (fun i => x i + signVal b * signVal (s_b i)) = fun i => x i + signVal b * s i := by
      ext i; rw [hs_b i]
    rw [harg]
    have hst := hstep_G s hs_pm (fun i hi => by simp [s, hi]) (signVal b) hb_pm
    have hmain : listHybridPot L lam A (fun i => x i + signVal b * s i) - listHybridPot L lam A x ≤
        signVal b * (D - T) + 2 * W / (A * η) := by
      by_cases hT0 : T = 0
      · simp only [hT0, ↓reduceIte, add_zero] at hst
        rw [hT0, sub_zero]; exact hst
      · simp only [hT0, ↓reduceIte] at hst
        have hzB : ∑ i ∈ B, p i * s i = -T := by
          dsimp [T, s]; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hnotH : i ∉ H := Finset.mem_compl.mp hi
          simp [hnotH]
        rw [hzB, neg_div, div_self hT0] at hst
        have hlog_eq : Real.log (Real.cosh lam + signVal b * (-1) *
            Real.sinh lam) = -signVal b * lam := by
          rcases hb_pm with h1 | h1
          · rw [h1]
            have : Real.cosh lam + 1 * (-1) * Real.sinh lam = Real.exp (-lam) := by
              rw [Real.cosh_eq, Real.sinh_eq]; ring
            rw [this, Real.log_exp]; ring
          · rw [h1]
            have : Real.cosh lam + (-1) * (-1) * Real.sinh lam = Real.exp lam := by
              rw [Real.cosh_eq, Real.sinh_eq]; ring
            rw [this, Real.log_exp]; ring
        rw [hlog_eq] at hst
        have hcancel : T / lam * (-signVal b * lam) = -(signVal b * T) := by
          field_simp [ne_of_gt hlam]
        rw [hcancel] at hst
        linarith only [hst]
    linarith only [hmain, hKη_nn]
  · -- Case 2: `D < T` (so `0 < T`), cancel with `zStar` via `exists_signs_near_target` +
    -- `light_cancel_bound_W`
    push Not at hTD
    have hTpos : 0 < T := by linarith only [hD0, hTD]
    have hTne : T ≠ 0 := ne_of_gt hTpos
    have hsh_pos : 0 < Real.sinh lam := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.2 (show -lam < lam by linarith)]
    have hth_pos : 0 < Real.tanh lam := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh_pos (Real.cosh_pos lam)
    have harg_le : lam * D / T ≤ lam := by rw [div_le_iff₀ hTpos]; nlinarith
    have harg_nn : 0 ≤ lam * D / T := div_nonneg (mul_nonneg (le_of_lt hlam) hD0) (le_of_lt hTpos)
    have hth_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.tanh u ≤ Real.tanh v := by
      intro u v _ huv
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v)]
      have hdiff : Real.sinh v * Real.cosh u - Real.sinh u * Real.cosh v = Real.sinh (v - u) := by
        rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
        have h1 : Real.exp (v - u) = Real.exp v * Real.exp (-u) := by rw [← Real.exp_add]; rfl
        have h2 : Real.exp (-(v - u)) = Real.exp (-v) * Real.exp u := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h1, h2]; ring
      have hsh_nn : 0 ≤ Real.sinh (v - u) := by
        rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -(v - u) ≤ v - u by linarith)]
      linarith
    have hth_nn : 0 ≤ Real.tanh (lam * D / T) := by
      have := hth_mono 0 (lam * D / T) le_rfl harg_nn; simpa using this
    have hth_le : Real.tanh (lam * D / T) ≤ Real.tanh lam := hth_mono _ _ harg_nn harg_le
    let zStar : ℝ := -T * (Real.tanh (lam * D / T) / Real.tanh lam)
    have hz1 : -T ≤ zStar := by
      have hrat : Real.tanh (lam * D / T) / Real.tanh lam ≤ 1 := (div_le_one hth_pos).2 hth_le
      dsimp [zStar]; nlinarith
    have hz2 : zStar ≤ T := by
      have hrat : 0 ≤ Real.tanh (lam * D / T) / Real.tanh lam :=
          div_nonneg hth_nn (le_of_lt hth_pos)
      dsimp [zStar]; nlinarith
    have hwB_le : ∀ i ∈ B, p i ≤ η := fun i hi => by
      have hnotH : i ∉ H := Finset.mem_compl.mp hi
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotH
      exact le_of_lt hnotH
    obtain ⟨sB, hsB_pm, hdist_z⟩ :=
      exists_signs_near_target B p (le_of_lt hη0) (fun i _ => hp.1 i) hwB_le zStar hz1 hz2
    let s : Fin m → ℝ := fun i => if i ∈ H then sH i else sB i
    have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
      dsimp [s]; split_ifs
      · exact hsH_pm i
      · exact hsB_pm i
    obtain ⟨s_b, hs_b⟩ := to_bool s hs_pm
    refine ⟨s_b, Or.inr (fun b => ?_)⟩
    dsimp only [gain, err]
    have hb_pm : signVal b = 1 ∨ signVal b = -1 := by cases b <;> simp [signVal]
    have harg : (fun i => x i + signVal b * signVal (s_b i)) = fun i => x i + signVal b * s i := by
      ext i; rw [hs_b i]
    rw [harg]
    let z := ∑ i ∈ B, p i * s i
    have hz_eq_sB : z = ∑ i ∈ B, p i * sB i := Finset.sum_congr rfl fun i hi => by
      simp [s, Finset.mem_compl.mp hi]
    rw [← hz_eq_sB] at hdist_z
    have hz_bounds : |z| ≤ T := by
      dsimp [z, T]
      calc |∑ i ∈ B, p i * s i| ≤ ∑ i ∈ B, |p i * s i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ B, p i := Finset.sum_congr rfl fun i _ => by
            rw [abs_mul, abs_of_nonneg (hp.1 i)]
            rcases hs_pm i with h | h <;> simp [h]
    have hst := hstep_G s hs_pm (fun i hi => by simp [s, hi]) (signVal b) hb_pm
    simp only [hTne, ↓reduceIte] at hst
    have hfb := light_cancel_bound_W hlam hD0 (le_of_lt hTD) hTpos hT_leW hz_bounds hdist_z
        (signVal b) hb_pm
    dsimp only [K_lam]
    linarith only [hst, hfb]

noncomputable def pot {m L : ℕ} (_hm : L + 1 ≤ m) (lam A : ℝ) (x : Fin m → ℝ) : ℝ :=
  listHybridPot L lam A x / (totalWeight L : ℝ)

lemma pot_zero_le {m L : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A) :
    pot hm lam A (fun _ => 0) ≤ lam⁻¹ * Real.log (m : ℝ) := by
  have hw : 0 < (totalWeight L : ℝ) := Nat.cast_pos.2 (totalWeight_pos L)
  refine le_trans (div_le_div_of_nonneg_right (listHybridPot_zero_le hm hlam hA) hw.le) ?_
  field_simp
  exact le_rfl

theorem pot_step {m L : ℕ} (hm : L + 1 ≤ m) {lam κ A η : ℝ}
    (hlam : 0 < lam) (hk : lam ≤ κ) (hA : 0 < A) (hη : 0 < η) (hη1 : η < 1 / 3)
    (x : Fin m → ℝ) :
    let K_lam := Real.exp lam * Real.sinh lam / lam
    let eps := 2 / (A * η) + K_lam / (totalWeight L : ℝ) * η
    ∃ s_b : Fin m → Bool,
      let s : Fin m → ℝ := fun i => if s_b i then 1 else -1
      (Real.exp (κ * pot hm lam A (fun i => x i + s i)) +
       Real.exp (κ * pot hm lam A (fun i => x i - s i))) / 2 ≤
      Real.exp (κ * pot hm lam A x + κ * eps) *
        max (Real.cosh (κ / (totalWeight L : ℝ))) ((Real.cosh lam) ^ (κ / lam)) := by
  intro K_lam eps
  let W : ℝ := totalWeight L
  have hw : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  have hκ := lt_of_lt_of_le hlam hk
  have herr : 2 * W / (A * η) + K_lam * η ≤ eps * W := by
    change _ ≤ (2 / (A * η) + K_lam / W * η) * W
    rw [add_mul, mul_right_comm (K_lam/W), div_mul_cancel₀ _ hw.ne']
    exact le_of_eq (by ring)
  obtain ⟨s, hs⟩ := split_step hm hlam hA hη (by linarith) x
  refine ⟨s, ?_⟩
  let y (b : Bool) := fun i => x i + signVal b * signVal (s i)
  let E := Real.exp (κ * pot hm lam A x + κ * eps)
  have hE : 0 < E := Real.exp_pos _
  have hn : (fun i => x i - (if s i then (1 : ℝ) else -1)) = y false := by
    ext i
    cases h : s i <;> simp [y, signVal, h, sub_eq_add_neg]
  have hp : (fun i => x i + (if s i then (1 : ℝ) else -1)) = y true := by
    ext i
    simp [y, signVal]
  have hbound (b : Bool) (d : ℝ)
      (h : listHybridPot L lam A (y b) - listHybridPot L lam A x ≤
        d * W + (2 * W / (A * η) + K_lam * η)) :
      Real.exp (κ * pot hm lam A (y b)) ≤ E * Real.exp (κ * d) := by
    have hV : pot hm lam A (y b) - pot hm lam A x ≤ d + eps := by
      unfold pot
      rw [← sub_div, div_le_iff₀ hw, add_mul]
      exact le_trans h (add_le_add_right herr _)
    unfold E
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hV hκ.le]
  dsimp only
  rw [hn, hp]
  rcases hs with ⟨d, hd, hd1, hd'⟩ | ht
  · have h (b : Bool) := hbound b (signVal b * d / W) (by
      rw [div_mul_cancel₀ _ hw.ne']; exact hd' b)
    have h1 := h true
    have h2 := h false
    rw [signVal_true, one_mul] at h1
    rw [signVal_false, neg_one_mul, neg_div, mul_neg] at h2
    have hc : Real.cosh (κ * (d / W)) ≤ Real.cosh (κ / W) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hκ.le hd1) hw.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_trans hc (le_max_left _ _)) hE.le)
    rw [Real.cosh_eq]
    linarith only [h1, h2]
  · have h (b : Bool) := hbound b (Real.log (Real.cosh lam) / lam) (by
      rw [show Real.log (Real.cosh lam) / lam * W = W / lam * Real.log (Real.cosh lam) by ring]
      exact ht b)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hE.le)
    rw [Real.rpow_def_of_pos (Real.cosh_pos _),
      show Real.log (Real.cosh lam) * (κ / lam) = κ * (Real.log (Real.cosh lam) / lam) by ring]
    linarith only [h true, h false]

end G5.BSCL
