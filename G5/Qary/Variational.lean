module

public import G5.Qary.Main

/-!
# Two variational characterizations

For 0 ≤ e < ρ, the prefix infimum and potential supremum both give the
same value. All three expressions use natural logarithms in this file.
-/

@[expose] public section

namespace G5.Qary

open Filter

variable {q K : ℕ} {y e t : ℝ}

noncomputable def prefixValue (q K : ℕ) (e t : ℝ) : ℝ :=
  (radius K-e)/(radius K-t) * entropyRate q t

noncomputable def potentialValue (q K : ℕ) (e lam : ℝ) : ℝ :=
  (1-e)*lam - max (lam * cap K) (Real.log (((q : ℝ)-1 + Real.exp lam)/q))

lemma endpoint_le {f : ℝ → ℝ} {u b : ℝ} (hb : 0 < b)
    (hf : ContinuousWithinAt f (Set.Icc 0 1) 0)
    (h : ∀ t, 0 < t → t ≤ b → u ≤ f t) : u ≤ f 0 := by
  by_contra! hu
  rw [Metric.continuousWithinAt_iff] at hf
  obtain ⟨δ, hd, hnear⟩ := hf _ (sub_pos.mpr hu)
  let a := min (δ/2) (min 1 b)
  have ha : 0 < a := lt_min (half_pos hd) (lt_min one_pos hb)
  have ha' : a ≤ min 1 b := min_le_right _ _
  have hn := hnear (x := a) ⟨ha.le, ha'.trans (min_le_left _ _)⟩ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd))
  rw [Real.dist_eq, abs_lt] at hn
  linarith [h a ha (ha'.trans (min_le_right _ _))]

lemma prefix_opt (hk : 2 ≤ K) (hc : 2*K ≤ q+1) (hy : Root q K y)
    (he : 0 ≤ e) (her : e < radius K) :
    IsLeast (prefixValue q K e '' Set.Icc 0 e) (capacityNats q K y e) := by
  have hq : 2 ≤ q := by omega
  have heq : prefixValue q K e e = entropyRate q e := by
    rw [prefixValue, div_self (sub_pos.2 her).ne', one_mul]
  have hle (t : ℝ) (ht : 0 < t) (hte : t ≤ e) :
      capacityNats q K y e ≤ prefixValue q K e t := by
    by_contra! h
    obtain ⟨r, hr, hr'⟩ := exists_between h
    have ht' := hte.trans_lt her
    have hd := sub_pos.2 ht'
    have hu := converse hk hq ht ht' (div_pos (sub_pos.mpr her) hd)
      ((div_le_one hd).mpr (by linarith)) (div_mul_cancel₀ _ hd.ne').symm.le hr
    have hl := (limit_nats hk hc hy he).eventually (Ioi_mem_nhds hr')
    obtain ⟨_, hu', hl'⟩ := (hu.and hl).exists
    exact hu'.not_ge (le_of_lt hl')
  constructor
  · rw [capacityNats]
    split
    · exact ⟨e, ⟨he, le_rfl⟩, heq⟩
    next h =>
      have hd := sub_pos.mpr (junction_lt hk hq hy)
      refine ⟨junction q K y, ⟨(junction_pos hq hy).le, le_of_not_ge h⟩, ?_⟩
      rw [prefixValue, entropy_junction hk hq hy, ← mul_assoc,
        div_mul_cancel₀ _ hd.ne']
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | ht'
    · rcases he.eq_or_lt with rfl | he'
      · rw [heq, capacityNats, ite_eq_left (junction_pos hq hy).le]
      have hd : radius K - 0 ≠ 0 := (sub_pos.2 (he'.trans her)).ne'
      have hf : ContinuousWithinAt (prefixValue q K e) (Set.Icc 0 1) 0 :=
        (continuousWithinAt_const.div (continuousWithinAt_const.sub continuousWithinAt_id) hd).mul
          (entropy_continuous q 0 (by simp))
      exact endpoint_le he' hf hle
    · exact hle t ht' ht.2

theorem capacity_eq_inf (hk : 2 ≤ K) (hc : 2*K ≤ q+1) (hy : Root q K y)
    (he : 0 ≤ e) (her : e < radius K) :
    capacityNats q K y e = sInf (prefixValue q K e '' Set.Icc 0 e) :=
  (prefix_opt hk hc hy he her).csInf_eq.symm

lemma potential_le (hk : 2 ≤ K) (hc : 2*K ≤ q+1) (hy : Root q K y)
    (he : 0 ≤ e) {lam : ℝ} (hl : 0 < lam) :
    potentialValue q K e lam ≤ capacityNats q K y e := by
  let u := ((q : ℝ)-1 + Real.exp lam)/q
  let b := max (lam*cap K) (Real.log u)
  let H := b/lam
  have hp := alphabet (q := q) (by omega)
  have hq : 0 < (q : ℝ) := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hH : lam * H = b := mul_div_cancel₀ _ hl.ne'
  have ht : Target q (cap K) lam H := by
    constructor
    · apply le_of_mul_le_mul_left _ hl
      rw [hH]
      exact le_max_left _ _
    · have h : u ≤ Real.exp b := (Real.exp_log hu).symm.le.trans
        (Real.exp_le_exp.mpr (le_max_right _ _))
      have hh := (div_le_iff₀ hq).mp h
      rw [hH]
      linarith
  have heq : potentialValue q K e lam = (1-e-H)*lam := by
    change (1-e)*lam-b = _
    linarith only [hH]
  rw [heq]
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  have hu' := (limit_nats hk hc hy he).eventually (Iio_mem_nhds hr)
  obtain ⟨_, h1, h2⟩ := (hu'.and (achievable hk hc ht hl he hr')).exists
  exact h2.not_gt h1

lemma target_le {lam H : ℝ} (hq : 2 ≤ q) (ht : Target q (cap K) lam H)
    (hl : 0 < lam) (e : ℝ) : (1-e-H)*lam ≤ potentialValue q K e lam := by
  have hp := alphabet hq
  have hq' : 0 < (q : ℝ) := by linarith
  have hu : 0 < ((q : ℝ)-1 + Real.exp lam)/q := by positivity
  have hb : Real.log (((q : ℝ)-1 + Real.exp lam)/q) ≤ lam*H := by
    rw [Real.log_le_iff_le_exp hu, div_le_iff₀ hq']
    linarith [ht.moment]
  have h := max_le (mul_le_mul_of_nonneg_left ht.size hl.le) hb
  unfold potentialValue
  linarith

theorem capacity_eq_dual (hk : 2 ≤ K) (hc : 2*K ≤ q+1) (hy : Root q K y)
    (he : 0 ≤ e) (her : e < radius K) :
    capacityNats q K y e = sSup (potentialValue q K e '' Set.Ioi 0) := by
  have hq : 2 ≤ q := by omega
  let S := potentialValue q K e '' Set.Ioi 0
  have hu : capacityNats q K y e ∈ upperBounds S := by
    rintro _ ⟨lam, hl, rfl⟩
    exact potential_le hk hc hy he hl
  have hbb : BddAbove S := ⟨_, hu⟩
  have hbound {lam H : ℝ} (hl : 0 < lam) (ht : Target q (cap K) lam H) :
      (1-e-H)*lam ≤ sSup S :=
    (target_le hq ht hl e).trans (le_csSup hbb ⟨lam, hl, rfl⟩)
  have hne : S.Nonempty := ⟨_, 1, one_pos, rfl⟩
  apply le_antisymm _ (csSup_le hne hu)
  change capacityNats q K y e ≤ sSup S
  rw [capacityNats]
  split
  next hcut =>
    rcases he.eq_or_lt with rfl | he'
    · have hf : ContinuousWithinAt (fun t => -entropyRate q t) (Set.Icc 0 1) 0 :=
        (entropy_continuous q 0 (by simp)).neg
      apply neg_le_neg_iff.mp
      refine endpoint_le (junction_pos hq hy) hf ?_
      intro t ht htj
      obtain ⟨lam, H, hl, hT, hv⟩ := entropy_target hk hq hy ht htj
      exact neg_le_neg (by linarith [hbound hl hT, mul_pos ht hl])
    · obtain ⟨_, _, hl, hT, hv⟩ := entropy_target hk hq hy he' hcut
      rw [← hv]
      exact hbound hl hT
  next =>
    rw [radius]
    have h := hbound (slope_pos hk hy) (linear_target hk hy)
    linarith

end G5.Qary
