module

public import G5.BSCL.Main

/-!
# Maximal list error has the same reliability function

A subcode keeps the messages with small conditional miss probability.
The discarded labels are removed from every output list. A dual witness
at the target rate controls the loss at a slightly larger rate.
-/

@[expose] public section

namespace G5.BSCL

open BscFeedbackReliability Filter

variable {L m M n : ℕ} {p R S : ℝ}

def budgets (L : ℕ) (p : ℝ) (n m : ℕ) : Set ℝ :=
  {v | ∃ (enc : FeedbackEncoder m n) (dec : ListRule L m n), ∀ i, conditional p enc dec i ≤ v}

noncomputable def bestMax (L : ℕ) (p : ℝ) (n m : ℕ) := sInf (budgets L p n m)

lemma avg_le_budget (hp0 : 0 < p) (hp1 : p < 1/2) (hm : 0 < m)
    {v : ℝ} (hv : v ∈ budgets L p n m) : best L p n m ≤ v := by
  obtain ⟨enc, dec, h⟩ := hv
  apply le_trans (best_le hp0.le (by linarith) enc dec)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change 1 / (m : ℝ) * (∑ i, conditional p enc dec i) ≤ v
  rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.2 hm : 0 < (m : ℝ))]
  exact hs

theorem expurgation (hp0 : 0 < p) (hp1 : p < 1/2) (hL : L+1 ≤ m) (hm : 2*m ≤ M) :
    2 * best L p n M ∈ budgets L p n m := by
  obtain ⟨enc, dec, he⟩ := best_attained L M n p
  let b := best L p n M
  let u := conditional p enc dec
  have hM : 0 < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hp : 0 < b := best_pos (by omega) hp0 hp1
  have hsum : (∑ i, u i) = (M : ℝ)*b := by
    change b = 1 / (M : ℝ) * (∑ i, u i) at he
    rw [he, one_div, mul_inv_cancel_left₀ hM.ne']
  let good := Finset.univ.filter fun i => u i ≤ 2*b
  have hcount : m ≤ good.card := by
    have hpoint (i : Fin M) : 2*b - (if u i ≤ 2*b then 2*b else 0) ≤ u i := by
      have hn : 0 ≤ u i := by
        refine Finset.sum_nonneg fun y _ => ?_
        split
        · exact bscProb_nonneg hp0.le (by linarith) _ _ _
        · exact le_rfl
      split <;> linarith
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hsum] at hs
    change (M : ℝ)*(2*b) - (good.card : ℝ)*(2*b) ≤ _ at hs
    have hh : (M : ℝ) ≤ 2 * good.card := by
      apply le_of_mul_le_mul_right _ hp
      linarith
    have hh' : M ≤ 2*good.card := by exact_mod_cast hh
    omega
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hcount
  let em : Fin m ↪ Fin M :=
    ((Fin.castOrderIso hc.symm).toEquiv.toEmbedding.trans s.equivFin.symm.toEmbedding).trans
      (Function.Embedding.subtype _)
  let f : FeedbackEncoder m n := fun j i z => enc j (em i) z
  let g : ListRule L m n := fun y => ⟨Finset.univ.filter fun i => em i ∈ (dec y).val, by
    refine le_trans (Finset.card_le_card_of_injOn em ?_ em.injective.injOn) (dec y).property
    intro i hi
    exact (Finset.mem_filter.mp hi).2⟩
  refine ⟨f, g, fun i => ?_⟩
  have hi : em i ∈ s := (s.equivFin.symm ((Fin.castOrderIso hc.symm) i)).property
  have hh := (Finset.mem_filter.mp (hs hi)).2
  have heq : conditional p f g i = u (em i) := by
    simp [conditional, u, g, bscProb, f]
  rw [heq]
  exact hh

theorem maximal_sandwich (hp0 : 0 < p) (hp1 : p < 1/2) (hL : L+1 ≤ m) (hm : 2*m ≤ M) :
    best L p n m ≤ bestMax L p n m ∧ bestMax L p n m ≤ 2 * best L p n M := by
  have hv := expurgation (n := n) hp0 hp1 hL hm
  have hb : best L p n m ∈ lowerBounds (budgets L p n m) :=
    fun _ h => avg_le_budget hp0 hp1 (by omega) h
  exact ⟨le_csInf ⟨_, hv⟩ hb, csInf_le ⟨_, hb⟩ hv⟩

lemma room (L : ℕ) (hR : 0 < R) (hRS : R < S) :
    ∀ᶠ n : ℕ in atTop, L+1 ≤ msgCount n R ∧ 2 * msgCount n R ≤ msgCount n S := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(ht.atTop_mul_const hR).eventually (eventually_ge_atTop (log2 (L+1 : ℝ))),
    (ht.atTop_mul_const (sub_pos.2 hRS)).eventually (eventually_ge_atTop 2)] with n hn hs
  have hl : (L : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    by_contra! h
    have hh := log2_lt_log2 (Real.rpow_pos_of_pos (by norm_num) _) h
    rw [log2_two_rpow] at hh
    exact hh.not_ge hn
  have hm : (L : ℝ) + 1 ≤ (msgCount n R : ℝ) := le_trans hl (Nat.le_ceil _)
  refine ⟨by exact_mod_cast hm, ?_⟩
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) ^ ((n : ℝ)*R) by positivity)
  have hpow : (2 : ℝ) ^ ((n : ℝ)*R+2) ≤ (2 : ℝ) ^ ((n : ℝ)*S) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_add (by norm_num), Real.rpow_two] at hpow
  have hS : (2 : ℝ)^((n : ℝ)*S) ≤ (msgCount n S : ℝ) := Nat.le_ceil _
  have hh : 2 * (msgCount n R : ℝ) ≤ (msgCount n S : ℝ) := by
    unfold msgCount at *
    linarith [Nat.cast_nonneg (α := ℝ) L]
  exact_mod_cast hh

lemma right_rate (hL : 1 ≤ L) (hp0 : 0 < p) (hp1 : p < 1/2)
    (hR : 0 < R) (hC : R < bscCapacity p) {u : ℝ} (hu : u < curve L p R) :
    ∃ S, R < S ∧ S < bscCapacity p ∧ u < curve L p S := by
  obtain ⟨a, ha, h⟩ := dual_witness hL hp0 hp1 hR hC
  let f (s : ℝ) := min (zeroL L p) (B_func p a) - (a-1)*s
  have hf : Continuous f := by unfold f; fun_prop
  have hg : u < f R := hu.trans_eq h.symm
  have he := (hf.continuousAt.eventually (Ioi_mem_nhds hg)).and
    (show ∀ᶠ s in nhds R, s < bscCapacity p from Iio_mem_nhds hC)
  obtain ⟨S, hs, hv, hs'⟩ := ((frequently_gt_nhds R).and_eventually he).exists
  refine ⟨S, hs, hs', lt_of_lt_of_le hv ?_⟩
  have hS := hR.trans hs
  apply le_csInf
  · have ht := (div_le_one (bscCapacity_pos hp0 hp1)).2 (le_of_lt hs')
    exact ⟨_, 1, ⟨ht, le_rfl⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact weak_duality L hp0 hp1 hS hs' ht.1 ht.2 ha

theorem exact_bscl_maximal {L : ℕ} (hL : 1 ≤ L) {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1/2) (hR : 0 < R) (hC : R < bscCapacity p) :
    Tendsto (fun n : ℕ => -log2 (bestMax L p n (msgCount n R)) / n)
      atTop (nhds (curve L p R)) := by
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨S, hs, hc, hv⟩ := right_rate hL hp0 hp1 hR hC hr
    have hi := exact_bscl_reliability hL hp0 hp1 (hR.trans hs) hc
    have hz := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim := hi.sub hz
    rw [sub_zero] at hlim
    filter_upwards [room L hR hs, hlim.eventually (Ioi_mem_nhds hv)] with n hn hl
    obtain ⟨h1, h2⟩ := maximal_sandwich (n := n) hp0 hp1 hn.1 hn.2
    have hp := (best_pos hn.1 hp0 hp1).trans_le h1
    have hp' := best_pos (n := n) (m := msgCount n S) (L := L) (by omega) hp0 hp1
    have hh := log2_le_log2 hp h2
    rw [log2_mul (by norm_num) hp'.ne', log2_two] at hh
    refine lt_of_lt_of_le hl ?_
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · have hi := exact_bscl_reliability hL hp0 hp1 hR hC
    filter_upwards [room L hR hC, hi.eventually (Iio_mem_nhds hr)] with n hn hh
    have h1 := (maximal_sandwich (n := n) hp0 hp1 hn.1 hn.2).1
    have hl := log2_le_log2 (best_pos hn.1 hp0 hp1) h1
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (neg_le_neg hl) (Nat.cast_nonneg _)) hh

end G5.BSCL
