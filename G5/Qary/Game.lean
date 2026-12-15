module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The q-ary feedback game

K is one more than the list budget. At a node the transmitter chooses one
symbol per message. All q outputs lead to subgames with the same horizon.
A leaf wins exactly when fewer than K labels are within the error budget.
-/

@[expose] public section

namespace G5.Qary

variable {m n q K a j r : ℕ}

def update (c : Fin m → ℕ) (f : Fin m → Fin q) (b : Fin q) (i : Fin m) : ℕ :=
  c i + if f i = b then 0 else 1

def Wins (q K r : ℕ) {m : ℕ} : ℕ → (Fin m → ℕ) → Prop
  | 0, c => (Finset.univ.filter fun i => c i ≤ r).card < K
  | n+1, c => ∃ f : Fin m → Fin q, ∀ b, Wins q K r n (update c f b)

def Admissible (q K n : ℕ) (e : ℝ) (m : ℕ) : Prop :=
  Wins q K ⌊e * (n : ℝ)⌋₊ n (fun _ : Fin m => 0)

noncomputable def messages (q K n : ℕ) (e : ℝ) : ℕ :=
  sSup {m : ℕ | Admissible q K n e m}

lemma small_wins (hq : 0 < q) (hm : m < K) (n r : ℕ) (c : Fin m → ℕ) :
    Wins q K r n c := by
  induction n generalizing c with
  | zero =>
    rw [Wins]
    exact lt_of_le_of_lt ((Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin _))) hm
  | succ n ih =>
    rw [Wins]
    exact ⟨fun _ => ⟨0, hq⟩, fun b => ih _⟩

/-- Force the specified labels to match on the rounds allocated to them. -/
lemma match_schedule {c : Fin m → ℕ} (xs : List (Fin m))
    (hw : Wins q K r xs.length c) :
    ∃ d : Fin m → ℕ, (Finset.univ.filter fun i => d i ≤ r).card < K ∧
      ∀ i, d i + xs.count i ≤ c i + xs.length := by
  induction xs generalizing c with
  | nil =>
    rw [List.length_nil, Wins] at hw
    exact ⟨c, hw, by simp⟩
  | cons i xs ih =>
    rw [List.length_cons, Wins] at hw
    obtain ⟨f, hf⟩ := hw
    obtain ⟨d, hd, he⟩ := ih (hf (f i))
    refine ⟨d, hd, fun k => ?_⟩
    have hk := he k
    rw [List.length_cons, List.count_cons]
    unfold update at hk
    by_cases h : i = k
    · subst k; simp at hk ⊢; omega
    · simp [h] at *
      split at hk <;> omega

lemma rounds (S : Finset (Fin m)) (s : ℕ) :
    ∃ xs : List (Fin m), xs.length = s * S.card ∧ ∀ i ∈ S, s ≤ xs.count i := by
  induction s with
  | zero => exact ⟨[], by simp⟩
  | succ s ih =>
    obtain ⟨xs, he, h⟩ := ih
    refine ⟨S.toList ++ xs, by simp [he, Nat.succ_mul, add_comm], fun i hi => ?_⟩
    have hpos : 0 < S.toList.count i := List.count_pos_iff.mpr (by simpa using hi)
    rw [List.count_append]
    have := h i hi
    omega

lemma suffix {c : Fin m → ℕ} (hK : 0 < K) (hw : Wins q K r n c)
    (ha : a + (n - n / K) ≤ r) :
    (Finset.univ.filter fun i => c i ≤ a).card < K := by
  by_contra! h
  obtain ⟨S, hs, hcard⟩ := Finset.exists_subset_card_eq h
  obtain ⟨i₀, _⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨xs, hlen, hfreq⟩ := rounds S (n / K)
  rw [hcard] at hlen
  let ys := xs ++ List.replicate (n - xs.length) i₀
  have hys : ys.length = n := by
    unfold ys
    rw [List.length_append, List.length_replicate]
    have := Nat.div_mul_le_self n K
    omega
  obtain ⟨d, hd, he⟩ := match_schedule ys (show Wins q K r ys.length c by rwa [hys])
  have hsub : S ⊆ Finset.univ.filter fun i => d i ≤ r := by
    intro i hi
    have hc := (Finset.mem_filter.mp (hs hi)).2
    have hf : n / K ≤ ys.count i := by
      unfold ys; rw [List.count_append]
      exact le_trans (hfreq i hi) (Nat.le_add_right _ _)
    have hdi := he i
    rw [hys] at hdi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  exact hd.not_ge (hcard ▸ Finset.card_le_card hsub)

/-- Number of compatible length-j continuations with initial count c. -/
def volume (q a : ℕ) : ℕ → ℕ → ℕ
  | 0, c => if c ≤ a then 1 else 0
  | j+1, c => volume q a j c + (q-1) * volume q a j (c+1)

lemma volume_ge (q a j c k : ℕ) (hk : c+k ≤ a) :
    Nat.choose j k * (q-1)^k ≤ volume q a j c := by
  induction j generalizing c k with
  | zero =>
    cases k with
    | zero => simp [volume, show c ≤ a by omega]
    | succ k => simp
  | succ j ih =>
    rw [volume]
    cases k with
    | zero =>
      rw [Nat.choose_zero_right, pow_zero, mul_one]
      exact le_trans (by simpa using ih c 0 hk) (Nat.le_add_right _ _)
    | succ k =>
      rw [Nat.choose_succ_succ, add_mul, add_comm]
      apply Nat.add_le_add (ih c (k+1) hk)
      rw [pow_succ', ← mul_assoc, mul_comm (Nat.choose j k), mul_assoc]
      exact Nat.mul_le_mul_left _ (ih (c+1) k (by omega))

lemma prefix_volume {c : Fin m → ℕ} (hK : 0 < K) (hw : Wins q K r (j+n) c)
    (ha : a + (n - n / K) ≤ r) :
    (∑ i, volume q a j (c i)) ≤ (K-1)*q^j := by
  induction j generalizing c with
  | zero =>
    rw [zero_add] at hw
    have ht := suffix hK hw ha
    simp only [volume, pow_zero, mul_one, ← Finset.card_filter]
    omega
  | succ j ih =>
    rw [Nat.succ_add, Wins] at hw
    obtain ⟨f, hf⟩ := hw
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun b _ => ih (hf b))
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    have he (i : Fin m) : ∑ b, volume q a j (update c f b i) = volume q a (j+1) (c i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f i))]
      have hx : ∑ b ∈ Finset.univ.erase (f i), volume q a j (update c f b i) =
          ∑ _b ∈ Finset.univ.erase (f i), volume q a j (c i + 1) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp [update, Ne.symm (Finset.mem_erase.mp hb).1]
      rw [hx, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp [update, volume]
    simp_rw [he] at hs
    rw [pow_succ', ← mul_assoc, mul_comm (K-1), mul_assoc]
    exact hs

theorem finite_converse {e : ℝ} (hK : 0 < K) (hm : Admissible q K n e m)
    (hj : j ≤ n) (ha : a + ((n-j) - (n-j)/K) ≤ ⌊e * (n : ℝ)⌋₊) :
    m * (Nat.choose j a * (q-1)^a) ≤ (K-1)*q^j := by
  have h := prefix_volume (c := fun _ : Fin m => 0) (j := j) (n := n-j) (q := q)
    hK (by rw [Nat.add_sub_of_le hj]; exact hm) ha
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact le_trans (Nat.mul_le_mul_left m (volume_ge q a j 0 a (by simp))) h

lemma bounded {e : ℝ} (hK : 0 < K) :
    BddAbove {m | Admissible q K n e m} := by
  refine ⟨(K-1)*q^n, fun m hm => ?_⟩
  simpa using finite_converse (a := 0) hK (show Admissible q K n e m from hm)
    (j := n) le_rfl (by simp)

lemma maximal (hq : 0 < q) (hK : 0 < K) (n : ℕ) (e : ℝ) :
    Admissible q K n e (messages q K n e) := by
  have hn : {m | Admissible q K n e m}.Nonempty := ⟨0, small_wins hq hK n _ _⟩
  exact Nat.sSup_mem hn (bounded hK)

lemma below_max {e : ℝ} (hK : 0 < K) (hm : Admissible q K n e m) :
    m ≤ messages q K n e := le_csSup (bounded hK) hm

end G5.Qary
