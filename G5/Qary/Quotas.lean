module

public import G5.Qary.Packing

/-!
# Common quotas for every possible output

A single assignment must work for all received symbols. For the continuous
relaxation, compare the exponential with its tangent at λH. One saturated
offset already supplies enough room for the entire light mass.
-/

@[expose] public section

namespace G5.Qary

variable {m q : ℕ} {lam β H T : ℝ}

/-- Conditions on an admissible bound on the increment of the potential. -/
structure Target (q : ℕ) (β lam H : ℝ) : Prop where
  size : β ≤ H
  moment : Real.exp lam - 1 ≤ q * (Real.exp (lam * H) - 1)

lemma offsets (_hq : 0 < q) (hlam : 0 < lam) (ht : 0 ≤ T) (hTle : T ≤ 1)
    (hβ : 1 ≤ q * β) (htarget : Target q β lam H)
    (D : Fin q → ℝ) (hD : ∀ b, D b ≤ β) (hsum : ∑ b, D b + T = 1) :
    ∃ h : Fin q → ℝ, (∀ b, 0 ≤ h b ∧ h b ≤ 1 ∧ D b + T * h b ≤ H) ∧
      T * (Real.exp lam - 1) ≤ ∑ b, T * (Real.exp (lam * h b) - 1) := by
  by_cases hz : T = 0
  · refine ⟨fun _ => 0, fun b => ⟨le_rfl, zero_le_one, ?_⟩, ?_⟩
    · simpa using (hD b).trans htarget.size
    · simp [hz]
  have hT := lt_of_le_of_ne ht (Ne.symm hz)
  let h (b : Fin q) := min 1 ((H - D b) / T)
  have hn (b) : 0 ≤ h b :=
    le_min zero_le_one (div_nonneg (sub_nonneg.mpr ((hD b).trans htarget.size)) ht)
  refine ⟨h, fun b => ⟨hn b, min_le_left _ _, ?_⟩, ?_⟩
  · have hh := (le_div_iff₀ hT).mp (show h b ≤ (H - D b) / T from min_le_right _ _)
    linarith
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ ht
  by_cases full : ∃ b, h b = 1
  · obtain ⟨b, hb⟩ := full
    have he : ∀ c, 0 ≤ Real.exp (lam * h c) - 1 :=
      fun c => sub_nonneg.mpr (Real.one_le_exp_iff.2 (mul_nonneg hlam.le (hn c)))
    simpa only [hb, mul_one] using
      Finset.single_le_sum (s := Finset.univ) (fun c _ => he c) (Finset.mem_univ b)
  push Not at full
  have heq (b) : h b * T = H - D b := by
    have hx : (H - D b) / T < 1 := by
      by_contra! hn'
      exact full b (min_eq_left hn')
    unfold h
    rw [min_eq_right hx.le, div_mul_cancel₀ _ hz]
  have hqH : 1 ≤ (q : ℝ) * H :=
    hβ.trans (mul_le_mul_of_nonneg_left htarget.size (by positivity))
  have hlin : 0 ≤ ∑ b, (h b - H) := by
    apply nonneg_of_mul_nonneg_left _ hT
    rw [Finset.sum_mul]
    simp_rw [sub_mul, heq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  let c := Real.exp (lam * H) * lam
  have htangent (b : Fin q) :
      (Real.exp (lam * H) - 1) + c * (h b - H) ≤ Real.exp (lam * h b) - 1 := by
    have htang := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (lam*h b - lam*H))
      (Real.exp_pos (lam*H)).le
    rw [← Real.exp_add, show lam*H + (lam*h b - lam*H) = lam*h b by ring] at htang
    unfold c
    linarith
  have hu := Finset.sum_le_sum (s := Finset.univ) fun b _ => htangent b
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hu
  exact htarget.moment.trans (le_trans
    (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ c by unfold c; positivity) hlin)) hu)

theorem assign (hq : 0 < q) (hlam : 0 < lam) (hβ : 0 < β)
    (hc : 2 ≤ ((q : ℝ) + 1) * β) (htarget : Target q β lam H)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (hmax : ∀ i, w i ≤ β)
    (hs : ∑ i, w i = 1) {η : ℝ} (hη : 0 < η) :
    let S := Finset.univ.filter fun i => η ≤ w i
    let T := ∑ i ∈ Sᶜ, w i
    ∃ f : Fin m → Fin q, ∀ b, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ load S w f b + T*a ≤ H ∧
      (Real.exp lam-1) * load Sᶜ w f b ≤
        T * (Real.exp (lam*a)-1) + (Real.exp lam-1) * η := by
  intro S T
  have ht : 0 ≤ T := Finset.sum_nonneg fun i _ => hw i
  have hsplit : (∑ i ∈ S, w i) + T = 1 := (Finset.sum_add_sum_compl S w).trans hs
  obtain ⟨g, hg⟩ := heavy_packing hq hβ hc S w hw hmax (by linarith)
  have hq' : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  have hqb : 1 ≤ (q : ℝ) * β := by nlinarith
  obtain ⟨h, h1, h2⟩ := offsets hq hlam ht
      (by linarith [Finset.sum_nonneg (s := S) (fun i _ => hw i)]) hqb htarget (load S w g) hg
    (by rw [load_total]; exact hsplit)
  let E := Real.exp lam - 1
  have he : 0 < E := sub_pos.mpr (Real.one_lt_exp_iff.2 hlam)
  let C (b : Fin q) := T * (Real.exp (lam*h b)-1) / E
  have hcn (b) : 0 ≤ C b :=
    div_nonneg (mul_nonneg ht (sub_nonneg.mpr
      (Real.one_le_exp_iff.2 (mul_nonneg hlam.le (h1 b).1)))) he.le
  have hbound : ∑ i ∈ Sᶜ, w i ≤ ∑ b, C b := by
    unfold C
    rw [← Finset.sum_div, le_div_iff₀ he]
    exact h2
  have hlight (i) (hi : i ∈ Sᶜ) : w i ≤ η := by
    exact le_of_not_gt (fun h =>
      (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩))
  obtain ⟨l, hl⟩ := light_packing hq Sᶜ w hw hη hlight C hcn hbound
  let f (i) := if i ∈ S then g i else l i
  refine ⟨f, fun b => ⟨h b, (h1 b).1, (h1 b).2.1, ?_, ?_⟩⟩
  · have ha : load S w f b = load S w g b := by
      exact Finset.sum_congr rfl fun i hi => by simp [f, hi]
    rw [ha]
    exact (h1 b).2.2
  · have ha : load Sᶜ w f b = load Sᶜ w l b := by
      exact Finset.sum_congr rfl fun i hi => by simp [f, Finset.mem_compl.mp hi]
    rw [ha]
    refine le_trans (mul_le_mul_of_nonneg_left (hl b) he.le) ?_
    change E * (T * _ / E + η) ≤ T * _ + E * η
    rw [mul_add, mul_div_cancel₀ _ he.ne']

end G5.Qary
