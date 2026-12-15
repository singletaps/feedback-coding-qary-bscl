module

public import G5.BSCL.Model
public import FeedbackListDecoding.RandomNoise
public import BscFeedbackReliability.Converse

/-!
# The suffix obstruction for a fixed list

Any W messages yield a G3 subcode. Thus at most W-1 messages can have small
conditional miss probability, without a loss from partitioning into groups.
-/

@[expose] public section

namespace G5.BSCL

open BscFeedbackReliability
open FeedbackListDecoding (totalWeight totalWeight_pos bscTheta bscMissProb
  bscTranscriptProb FeedbackStrategy ListDecoder)

/-- Extend a finite-horizon rule by an arbitrary constant after the horizon. -/
def asStrategy {m n : ℕ} (enc : FeedbackEncoder m n) : FeedbackStrategy m :=
  fun ys i => if h : ys.length < n then
    enc ⟨ys.length, h⟩ i (fun t => ys[t.val]) else false

lemma agree_on_prefix {m n : ℕ} (enc : FeedbackEncoder m n) (y : Fin n → Bool)
    (i : Fin m) (t : Fin n) :
    asStrategy enc ((List.ofFn y).take t.val) i = enc t i (prefixOf y t) := by
  have hlen : ((List.ofFn y).take t.val).length = t.val := by
    simp [List.length_take]
  unfold asStrategy
  rw [dite_eq_left (show ((List.ofFn y).take t.val).length < n by rw [hlen]; exact t.isLt)]
  refine enc_eq_of_fin_eq enc i (Fin.ext hlen) ?_
  intro k h1 h2
  simp [prefixOf]

lemma count_agrees {m n : ℕ} (enc : FeedbackEncoder m n) (y : Fin n → Bool) (i : Fin m) :
    FeedbackListDecoding.mismatchCount (asStrategy enc) (List.ofFn y) i =
      mismatchCount enc i y := by
  unfold FeedbackListDecoding.mismatchCount mismatchCount
  refine Finset.card_bij
    (fun t _ => (⟨t.val, by simpa using t.isLt⟩ : Fin n)) ?_ ?_ ?_
  · intro t ht
    have hx : t.val < n := by simpa using t.isLt
    have ha := agree_on_prefix enc y i ⟨t.val, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [← ha]
    change asStrategy enc ((List.ofFn y).take t.val) i ≠ (List.ofFn y)[t.val] at ht
    rw [List.getElem_ofFn] at ht
    exact ht
  · intro x _ z _ he
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) he)
  · intro t ht
    have hx : t.val < (List.ofFn y).length := by simp
    refine ⟨⟨t.val, hx⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [agree_on_prefix enc y i t]
    change enc t i (prefixOf y t) ≠ (List.ofFn y)[t.val]'hx
    rw [List.getElem_ofFn]
    exact ht

def asDecoder {m n L : ℕ} (dec : ListRule L m n) : ListDecoder m :=
  fun ys => if h : ys.length = n then
    (dec (fun i => ys[i.val]'(by rw [h]; exact i.isLt))).val else ∅

lemma asDecoder_ok {m n L : ℕ} (dec : ListRule L m n) (ys : List Bool) :
    (asDecoder dec ys).card ≤ L := by
  unfold asDecoder
  split
  · rename_i h
    exact (dec (fun i => ys[i.val]'(by rw [h]; exact i.isLt))).property
  · simp

lemma asDecoder_eval {m n L : ℕ} (dec : ListRule L m n) (y : Fin n → Bool) :
    asDecoder dec (List.ofFn y) = (dec y).val := by
  unfold asDecoder
  rw [dite_eq_left (List.length_ofFn (f := y))]
  congr 2
  ext i
  simp

noncomputable def conditional {m n L : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (dec : ListRule L m n) (i : Fin m) : ℝ :=
  ∑ y : Fin n → Bool, if i ∉ (dec y).val then bscProb p enc i y else 0

lemma bridge {m n L : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (dec : ListRule L m n) (i : Fin m) :
    bscMissProb (N := n) (asStrategy enc) (asDecoder dec) p i = conditional p enc dec i := by
  unfold bscMissProb conditional
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [asDecoder_eval, bscProb_eq_pow]
  unfold bscTranscriptProb
  rw [count_agrees]

noncomputable def lower (L : ℕ) (p : ℝ) (h : ℕ) : ℝ :=
  (1 / (totalWeight L : ℝ)) *
    Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (h : ℝ)) + 1)) *
    (2 : ℝ) ^ (-(h : ℝ) * zeroL L p)

lemma lower_pos (L : ℕ) (p : ℝ) (h : ℕ) : 0 < lower L p h := by
  have hw := totalWeight_pos L
  unfold lower
  positivity

lemma zeroL_base (L : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (2 : ℝ) ^ (-zeroL L p) =
      p ^ FeedbackListDecoding.optRadius L * (1-p) ^ (1-FeedbackListDecoding.optRadius L) +
      p ^ (1-FeedbackListDecoding.optRadius L) * (1-p) ^ FeedbackListDecoding.optRadius L := by
  rw [← FeedbackListDecoding.two_sqrt_cosh_eq_bscBase L hp0 (by linarith)]
  have he : bscTheta p = kappa p := by unfold bscTheta kappa; ring
  rw [he, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold zeroL logCosh
  rw [mul_neg, mul_div_cancel₀ _ log2_pos_denom.ne', neg_sub, Real.exp_sub,
    Real.exp_log (Real.cosh_pos _), Real.exp_log (Real.cosh_pos _)]
  rw [eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hp0 hp1), div_eq_inv_mul]

theorem few_exceptions {m n L : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (enc : FeedbackEncoder m n) (dec : ListRule L m n) :
    (Finset.univ.filter fun i => conditional p enc dec i < lower L p n).card <
      totalWeight L := by
  by_contra! h
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq h
  let em : Fin s.card ↪ Fin m := (s.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  let f : FeedbackStrategy s.card := fun ys i => asStrategy enc ys (em i)
  let g : ListDecoder s.card := fun ys => Finset.univ.filter fun i => em i ∈ asDecoder dec ys
  have hg : ∀ ys, ys.length = n → (g ys).card ≤ L := by
    intro ys _
    refine le_trans (Finset.card_le_card_of_injOn em ?_ em.injective.injOn) (asDecoder_ok dec ys)
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨i, hi⟩ :=
      FeedbackListDecoding.bsc_list_decoding_converse (le_of_eq hc.symm) hp0 hp1 f g hg
  have hmem : em i ∈ s := (s.equivFin.symm i).property
  have ht := (Finset.mem_filter.mp (hs hmem)).2
  have hsame : bscMissProb (N := n) f g p i = conditional p enc dec (em i) := by
    rw [← bridge]
    unfold bscMissProb
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hsame, ← zeroL_base L hp0 hp1] at hi
  apply ht.not_ge
  unfold lower
  rw [show -(n : ℝ) * zeroL L p = -zeroL L p * (n : ℝ) by ring,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  exact hi

end G5.BSCL
