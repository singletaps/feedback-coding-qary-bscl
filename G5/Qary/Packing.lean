module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# Packing indivisible posterior masses

The heavy rule inserts the lightest item last. The light rule needs no sorting,
and its error is an additive bound for each receiving bin.
-/

@[expose] public section

namespace G5.Qary

variable {m q : ℕ}

noncomputable def load (S : Finset (Fin m)) (w : Fin m → ℝ)
    (f : Fin m → Fin q) (b : Fin q) : ℝ :=
  ∑ i ∈ S, if f i = b then w i else 0

lemma load_total (S : Finset (Fin m)) (w : Fin m → ℝ) (f : Fin m → Fin q) :
    ∑ b, load S w f b = ∑ i ∈ S, w i := by
  unfold load
  rw [Finset.sum_comm]
  simp

lemma load_nonneg (S : Finset (Fin m)) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : Fin m → Fin q) (b : Fin q) : 0 ≤ load S w f b :=
  Finset.sum_nonneg fun i _ => by split <;> simp [hw]

lemma load_update (S : Finset (Fin m)) (w : Fin m → ℝ) (f : Fin m → Fin q)
    {i : Fin m} (hi : i ∈ S) (b c : Fin q) :
    load S w (Function.update f i b) c =
      (if b = c then w i else 0) + load (S.erase i) w f c := by
  unfold load
  rw [← Finset.add_sum_erase _ _ hi, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- For q+1 ≥ 2K, a load of at most 1/K per bin always suffices. -/
theorem heavy_packing (hq : 0 < q) {β : ℝ} (hβ : 0 < β)
    (hcap : 2 ≤ ((q : ℝ) + 1) * β) (S : Finset (Fin m))
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hmax : ∀ i, w i ≤ β) (ht : ∑ i ∈ S, w i ≤ 1) :
    ∃ f : Fin m → Fin q, ∀ b, load S w f b ≤ β := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S w hs
      let U := S.erase i
      have he : w i + ∑ j ∈ U, w j = ∑ j ∈ S, w j := Finset.add_sum_erase _ _ hi
      obtain ⟨f, hf⟩ := ih U (Finset.erase_ssubset hi) (by linarith [hw i])
      have hex : ∃ b, w i + load U w f b ≤ β := by
        by_cases hsmall : U.card < q
        · have hne : ∃ b, b ∉ U.image f := by
            by_contra! hall
            have heq := Finset.eq_univ_of_forall hall
            have hcard := Finset.card_image_le (s := U) (f := f)
            rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
            omega
          obtain ⟨b, hb⟩ := hne
          have hzero : load U w f b = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            exact ite_eq_right (fun e => hb (Finset.mem_image.mpr ⟨j, hj, e⟩))
          exact ⟨b, by simpa [hzero] using hmax i⟩
        · have hq' : (q : ℝ) ≤ U.card := by exact_mod_cast (le_of_not_gt hsmall)
          have hle : (q : ℝ) * w i ≤ ∑ j ∈ U, w j := by
            calc
              _ ≤ U.card * w i := mul_le_mul_of_nonneg_right hq' (hw i)
              _ = ∑ _j ∈ U, w i := by simp
              _ ≤ _ := Finset.sum_le_sum fun j hj => hmin j (Finset.mem_erase.mp hj).2
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
          have hwβ : 2 * w i ≤ β := by
            by_contra! h
            nlinarith [mul_lt_mul_of_pos_left h (show 0 < (q : ℝ) + 1 by positivity)]
          by_contra! hall
          have hsum := Finset.sum_lt_sum_of_nonempty
            (show (Finset.univ : Finset (Fin q)).Nonempty from ⟨⟨0, hq⟩, Finset.mem_univ _⟩)
            (fun b _ => hall b)
          rw [Finset.sum_add_distrib, load_total] at hsum
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          nlinarith [mul_le_mul_of_nonneg_left hwβ (sub_nonneg.mpr hq1)]
      obtain ⟨b, hb⟩ := hex
      refine ⟨Function.update f i b, fun c => ?_⟩
      rw [load_update S w f hi]
      split
      · subst c; exact hb
      · rw [zero_add]; exact hf c
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => ⟨0, hq⟩, fun _ => by simpa [load] using hβ.le⟩

/-- A light atom may overshoot a fractional quota by at most η. -/
theorem light_packing (hq : 0 < q) (S : Finset (Fin m))
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) {η : ℝ} (hη : 0 < η)
    (hsmall : ∀ i ∈ S, w i ≤ η) (C : Fin q → ℝ) (hc : ∀ b, 0 ≤ C b)
    (ht : ∑ i ∈ S, w i ≤ ∑ b, C b) :
    ∃ f : Fin m → Fin q, ∀ b, load S w f b ≤ C b + η := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, hq⟩, fun b => by simp [load]; linarith [hc b]⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi] at ht
    obtain ⟨f, hf⟩ := ih (fun j hj => hsmall j (Finset.mem_insert_of_mem hj)) (by linarith [hw i])
    have hex : ∃ b, load S w f b ≤ C b := by
      by_contra! hall
      have hsum := Finset.sum_lt_sum_of_nonempty
        (show (Finset.univ : Finset (Fin q)).Nonempty from ⟨⟨0, hq⟩, Finset.mem_univ _⟩)
        (fun b _ => hall b)
      rw [load_total] at hsum
      linarith [hw i]
    obtain ⟨b, hb⟩ := hex
    refine ⟨Function.update f i b, fun c => ?_⟩
    rw [load_update _ _ _ (Finset.mem_insert_self i S), Finset.erase_insert hi]
    split
    · subst c; linarith [hsmall i (Finset.mem_insert_self i S)]
    · rw [zero_add]; exact hf c

end G5.Qary
