module

public import BscFeedbackReliability.Defs
public import FeedbackListDecoding.Defs

/-!
# Fixed-length BSC feedback codes with list decoding

The encoder sees the strict received prefix. Lists need only have size at most L.
The probability is averaged under the uniform prior. Exponents use base two.
-/

@[expose] public section

namespace G5.BSCL

open BscFeedbackReliability
open FeedbackListDecoding (totalWeight)

abbrev ListRule (L m n : ℕ) :=
  (Fin n → Bool) → {s : Finset (Fin m) // s.card ≤ L}

noncomputable def miss {m n L : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (dec : ListRule L m n) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ y : Fin n → Bool,
    if i ∉ (dec y).val then bscProb p enc i y else 0

noncomputable def best (L : ℕ) (p : ℝ) (n m : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ (enc : FeedbackEncoder m n) (dec : ListRule L m n), e = miss p enc dec}

lemma miss_nn {L m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (enc : FeedbackEncoder m n) (dec : ListRule L m n) : 0 ≤ miss p enc dec := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => ?_)
  split
  · exact bscProb_nonneg hp0 hp1 enc i y
  · exact le_rfl

lemma best_le {L m n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (enc : FeedbackEncoder m n) (dec : ListRule L m n) :
    best L p n m ≤ miss p enc dec := by
  refine csInf_le ⟨0, ?_⟩ ⟨enc, dec, rfl⟩
  rintro _ ⟨f, g, rfl⟩
  exact miss_nn hp0 hp1 f g

lemma le_best {L m n : ℕ} {p c : ℝ}
    (h : ∀ (enc : FeedbackEncoder m n) (dec : ListRule L m n), c ≤ miss p enc dec) :
    c ≤ best L p n m := by
  refine le_csInf ⟨_, fun _ _ _ => false, fun _ => ⟨∅, by simp⟩, rfl⟩ ?_
  rintro _ ⟨enc, dec, rfl⟩
  exact h enc dec

theorem best_attained (L m n : ℕ) (p : ℝ) :
    ∃ (enc : FeedbackEncoder m n) (dec : ListRule L m n), best L p n m = miss p enc dec := by
  classical
  let codes : Finset (FeedbackEncoder m n × ListRule L m n) := Finset.univ
  have hne : codes.Nonempty :=
    ⟨⟨fun _ _ _ => false, fun _ => ⟨∅, by simp⟩⟩, Finset.mem_univ _⟩
  obtain ⟨⟨enc, dec⟩, _, hmin⟩ :=
    Finset.exists_min_image codes (fun c => miss p c.1 c.2) hne
  refine ⟨enc, dec, IsLeast.csInf_eq ⟨⟨enc, dec, rfl⟩, ?_⟩⟩
  rintro _ ⟨other, decode, rfl⟩
  exact hmin (other, decode) (Finset.mem_univ _)

lemma best_pos {L m n : ℕ} (hm : L + 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < best L p n m := by
  obtain ⟨enc, dec, he⟩ := best_attained L m n p
  rw [he, miss]
  have hm0 : 0 < m := by omega
  let y : Fin n → Bool := fun _ => false
  have hex : ∃ i : Fin m, i ∉ (dec y).val := by
    by_contra! hall
    have hs : (dec y).val = Finset.univ := Finset.eq_univ_of_forall hall
    have hc := (dec y).property
    rw [hs, Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨i, hi⟩ := hex
  have hn : ∀ i : Fin m, ∀ z : Fin n → Bool,
      0 ≤ if i ∉ (dec z).val then bscProb p enc i z else 0 := by
    intro i z
    split
    · exact bscProb_nonneg hp0.le (by linarith) enc i z
    · exact le_rfl
  refine mul_pos (by positivity) (Finset.sum_pos' (fun a _ =>
    Finset.sum_nonneg fun z _ => hn a z) ⟨i, Finset.mem_univ _, ?_⟩)
  refine Finset.sum_pos' (fun z _ => hn i z) ⟨y, Finset.mem_univ _, ?_⟩
  rw [ite_eq_left hi, bscProb_eq_pow]
  have : 0 < 1 - p := by linarith
  positivity

noncomputable def zeroL (L : ℕ) (p : ℝ) : ℝ :=
  (logCosh (kappa p) - logCosh (kappa p / (totalWeight L : ℝ))) / Real.log 2

noncomputable def curve (L : ℕ) (p R : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ t ∈ Set.Icc (R / bscCapacity p) 1,
    v = (1 - t) * zeroL L p + t * spherePackingExp p (R / t)}

end G5.BSCL
