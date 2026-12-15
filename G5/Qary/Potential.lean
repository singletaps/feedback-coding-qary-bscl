module

public import BscFeedbackReliability.HybridPotential

/-!
# A dual representation enforcing a cap on the optimizing weights

Charge β per unit of nonnegative coordinate discount. At a minimizing
discount the unconstrained conjugate has no coordinate of mass larger
than β. This avoids differentiating an entropy at a boundary point.
-/

@[expose] public section

namespace G5.Qary

open BscFeedbackReliability

variable {m : ℕ} {β lam A : ℝ}

noncomputable def cost (β lam A : ℝ) (x y : Fin m → ℝ) : ℝ :=
  β * (∑ i, y i) + conjK lam A (fun i => x i - y i)

noncomputable def value (β lam A : ℝ) (x : Fin m → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ y, (∀ i, 0 ≤ y i) ∧ r = cost β lam A x y}

lemma atom (hm : 0 < m) (lam A : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    x i - A / 2 ≤ conjK lam A x := by
  have h := conjK_ge_neg_half_A hm lam A (u := fun k => x k + (-x i)) (i₀ := i) (by simp)
  rw [conjK_add_const hm lam A (-x i)] at h
  linarith

lemma attained (hm : 0 < m) (hb : 0 < β) (hmb : 1 ≤ (m : ℝ) * β)
    (lam A : ℝ) (x : Fin m → ℝ) :
    ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ cost β lam A x y = value β lam A x ∧
      ∀ z : Fin m → ℝ, (∀ i, 0 ≤ z i) → cost β lam A x y ≤ cost β lam A x z := by
  let F := cost β lam A x
  have hf : Continuous F := by
    exact (continuous_const.mul (continuous_finset_sum_local Finset.univ _
      fun i _ => continuous_apply i)).add
      ((continuous_conjK hm lam A).comp (continuous_pi fun i =>
        continuous_const.sub (continuous_apply i)))
  have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image _ x hn
  let M := max 0 ((F 0 - x i₀ + A / 2) / β)
  let box := Set.pi (Set.univ : Set (Fin m)) fun _ => Set.Icc 0 M
  have hcompact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hzero : (0 : Fin m → ℝ) ∈ box := fun _ _ => ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨y, hy, hymin⟩ := hcompact.exists_isMinOn ⟨_, hzero⟩ hf.continuousOn
  have hy0 : ∀ i, 0 ≤ y i := fun i => (hy i (Set.mem_univ i)).1
  have hall : ∀ z : Fin m → ℝ, (∀ i, 0 ≤ z i) → F y ≤ F z := by
    intro z hz
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image _ z hn
    let u := fun k => z k - z i
    have hu : ∀ k, 0 ≤ u k := fun k => sub_nonneg.mpr (hi k (Finset.mem_univ _))
    have hshift : F u ≤ F z := by
      have he : (fun k => x k - u k) = fun k => (x k - z k) + z i := by
        ext k; unfold u; ring
      unfold F cost
      rw [he, conjK_add_const hm lam A (z i)]
      have hsum : ∑ k, u k = ∑ k, z k - (m : ℝ) * z i := by
        simp [u, Finset.sum_sub_distrib]
      rw [hsum]
      linarith only [mul_le_mul_of_nonneg_right hmb (hz i)]
    refine le_trans ?_ hshift
    by_cases hmem : u ∈ box
    · exact hymin hmem
    have hex : ∃ j, M < u j := by
      by_contra! h
      exact hmem fun k _ => ⟨hu k, h k⟩
    obtain ⟨j, hj⟩ := hex
    have hlow := atom hm lam A (fun k => x k - u k) i
    have hui : u i = 0 := sub_self _
    rw [hui, sub_zero] at hlow
    have hs : (F 0 - x i₀ + A / 2) / β < ∑ k, u k :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hj)
        (Finset.single_le_sum (fun k _ => hu k) (Finset.mem_univ j))
    have hs' := (div_lt_iff₀ hb).mp hs
    refine le_trans (hymin hzero) ?_
    change F 0 ≤ β * (∑ k, u k) + conjK lam A (fun k => x k - u k)
    linarith only [hs', hi₀ i (Finset.mem_univ i), hlow]
  refine ⟨y, hy0, ?_, hall⟩
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨y, hy0, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hall z hz

lemma cap_at_min {x y w : Fin m → ℝ} (hm : 0 < m)
    (hl : 0 < lam) (ha : 0 < A) (hy : ∀ i, 0 ≤ y i)
    (hmin : ∀ z : Fin m → ℝ, (∀ i, 0 ≤ z i) → cost β lam A x y ≤ cost β lam A x z)
    (hw : w ∈ simplex m)
    (he : conjObj lam A (fun i => x i - y i) w = conjK lam A (fun i => x i - y i))
    (hmax : ∀ ν ∈ simplex m, conjObj lam A (fun i => x i - y i) ν ≤
      conjObj lam A (fun i => x i - y i) w) (i : Fin m) :
    w i ≤ β := by
  by_contra! hgt
  let δ := A * (w i - β)
  have hd : 0 < δ := mul_pos ha (sub_pos.mpr hgt)
  let d (k : Fin m) := if k = i then δ else (0 : ℝ)
  have hdn (k) : 0 ≤ d k := by unfold d; split <;> positivity
  have hopt := hmin (fun k => y k + d k) (fun k => add_nonneg (hy k) (hdn k))
  have hsm := conjK_smooth hm hl ha hw he hmax (fun k => -d k)
  have hv : (fun k => x k - (y k + d k)) = fun k => x k - y k + -d k := by ext k; ring
  have hd1 : (∑ k, d k) = δ := by simp [d]
  have hd2 : (∑ k, (-d k)^2) = δ^2 := by
    simp only [d, neg_sq, ite_pow, zero_pow (by decide : 2 ≠ 0)]
    simp
  have hd3 : (∑ k, w k * (-d k)) = -(w i * δ) := by
    simp [d, mul_ite]
  unfold cost at hopt
  rw [hv, Finset.sum_add_distrib, hd1] at hopt
  rw [hd2, hd3] at hsm
  have hf : 1 / (2 * A) * δ ^ 2 = (w i - β) * δ / 2 := by
    unfold δ
    field_simp
  rw [hf] at hsm
  linarith only [hopt, hsm, mul_pos (sub_pos.mpr hgt) hd]

/-- Test a uniform distribution on the K surviving labels. -/
lemma few_above {K : ℕ} (hk : 0 < K) (hm : K ≤ m) (hl : 0 < lam) (A : ℝ) (x : Fin m → ℝ) :
    (Finset.univ.filter fun i => value (1/(K : ℝ)) lam A x + A/(2*K) < x i).card < K := by
  have hk' : 0 < (K : ℝ) := Nat.cast_pos.2 hk
  let b : ℝ := 1 / K
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1 := (div_le_one hk').2 (Nat.one_le_cast.mpr hk)
  have hkb : (K : ℝ)*b = 1 := by unfold b; field_simp
  have hm' : 1 ≤ (m : ℝ) * b := hkb.symm.le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hb.le)
  obtain ⟨y, hy, he, _⟩ := attained (hk.trans_le hm) hb hm' lam A x
  by_contra! h
  obtain ⟨S, hs, hcard⟩ := Finset.exists_subset_card_eq h
  let w (i : Fin m) := if i ∈ S then b else 0
  have hw (i) : 0 ≤ w i := by unfold w; split <;> positivity
  have hwb (i) : w i ≤ b := by unfold w; split <;> linarith
  have hws : ∑ i, w i = 1 := by
    unfold w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simpa [hcard] using hkb
  have hq : ∑ i, w i ^ 2 ≤ b := by
    calc
      _ ≤ ∑ i, w i * b := Finset.sum_le_sum fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_left (hwb i) (hw i)
      _ = b := by rw [← Finset.sum_mul, hws, one_mul]
  have hq' : ∑ i, w i ^ 2 = b := by
    refine le_antisymm hq ?_
    have hh (i) : w i * b ≤ w i ^ 2 := by unfold w; split <;> simp [sq]
    have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
    rwa [← Finset.sum_mul, hws, one_mul] at hle
  have hj : regJ lam A w ≤ A/(2*K) := by
    have hn : ∑ i, w i * Real.log (w i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
        (Real.log_nonpos (hw i) ((hwb i).trans hb1))
    rw [regJ, hq', show A/2*b = A/(2*K) by unfold b; ring]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
  have hxy : ∑ i, w i * y i ≤ b * ∑ i, y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwb i) (hy i)
  have hobj := conjObj_le_conjK (hk.trans_le hm) lam A (fun i => x i - y i) (ν := w)
    ⟨hw, hws⟩
  unfold conjObj at hobj
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hobj
  have hx : value b lam A x + A/(2*K) < ∑ i, w i * x i := by
    let u := value b lam A x + A/(2*K)
    have hn := Finset.card_pos.mp (show 0 < S.card by omega)
    have hs' : ∑ i ∈ S, b*u < ∑ i ∈ S, b*x i :=
      Finset.sum_lt_sum_of_nonempty hn fun i hi =>
        mul_lt_mul_of_pos_left (Finset.mem_filter.mp (hs hi)).2 hb
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc, hkb, one_mul] at hs'
    simpa [w, ite_mul, ← Finset.sum_filter, u] using hs'
  rw [← he, cost] at hx
  linarith only [hxy, hx, hj, hobj]

end G5.Qary
