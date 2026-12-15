module

public import G5.Qary.Game

/-!
# Operational semantics of the feedback game

A strategy acts on a chronological list of past outputs. A decoder sees
only the final received word. We quantify over every such word, since the
channel can replace a symbol by any of the other q-1 symbols.
-/

@[expose] public section

namespace G5.Qary

variable {m n K q r : ℕ}

abbrev Strategy (q m : ℕ) := List (Fin q) → Fin m → Fin q
abbrev Decoder (q m : ℕ) := List (Fin q) → Finset (Fin m)

/-- Mismatches for a fixed label, counting from the current node. -/
def errors (f : Strategy q m) (i : Fin m) : List (Fin q) → ℕ
  | [] => 0
  | b :: ys => (if f [] i = b then 0 else 1) + errors (fun u => f (b :: u)) i ys

theorem wins_iff_strategy [NeZero q] (c : Fin m → ℕ) :
    Wins q K r n c ↔ ∃ f : Strategy q m, ∀ ys : List (Fin q), ys.length = n →
      (Finset.univ.filter fun i => c i + errors f i ys ≤ r).card < K := by
  induction n generalizing c with
  | zero =>
    rw [Wins]
    constructor
    · intro hw
      -- With no rounds the strategy is never evaluated. A nonempty alphabet
      -- is needed only to extend it to all possible histories.
      refine ⟨fun _ _ => 0, fun ys hy => ?_⟩
      rw [List.length_eq_zero_iff.mp hy]
      simpa [errors] using hw
    · rintro ⟨f, hf⟩
      simpa [errors] using hf [] rfl
  | succ n ih =>
    rw [Wins]
    constructor
    · rintro ⟨g, h⟩
      choose F hF using fun b => (ih _).mp (h b)
      let f : Strategy q m := fun z => match z with
        | [] => g
        | b :: u => F b u
      refine ⟨f, fun ys hy => ?_⟩
      cases ys with
      | nil => simp at hy
      | cons b ys =>
        have hlen : ys.length = n := Nat.succ.inj hy
        refine lt_of_le_of_lt (Finset.card_le_card ?_) (hF b ys hlen)
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [update, errors, f, add_assoc] using (Finset.mem_filter.mp hi).2
    · rintro ⟨f, hf⟩
      refine ⟨f [], fun b => (ih _).mpr ⟨fun u => f (b :: u), fun ys hy => ?_⟩⟩
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hf (b :: ys) (by simp [hy]))
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [update, errors, add_assoc] using (Finset.mem_filter.mp hi).2

theorem admissible_iff_exists_decoder (q L n : ℕ) (e : ℝ) (m : ℕ) [NeZero q] :
    Admissible q (L+1) n e m ↔
      ∃ (f : Strategy q m) (dec : Decoder q m), ∀ ys : List (Fin q), ys.length = n →
        (dec ys).card ≤ L ∧ ∀ i, errors f i ys ≤ ⌊e * (n : ℝ)⌋₊ → i ∈ dec ys := by
  rw [Admissible, wins_iff_strategy]
  simp only [zero_add]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun ys => Finset.univ.filter fun i => errors f i ys ≤ ⌊e * (n : ℝ)⌋₊,
      fun ys hy => ⟨Nat.lt_succ_iff.mp (hf ys hy), ?_⟩⟩
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  · rintro ⟨f, dec, h⟩
    refine ⟨f, fun ys hy => Nat.lt_succ_iff.mpr (le_trans (Finset.card_le_card ?_) (h ys hy).1)⟩
    exact fun i hi => (h ys hy).2 i (Finset.mem_filter.mp hi).2

end G5.Qary
