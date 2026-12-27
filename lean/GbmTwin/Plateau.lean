import Mathlib

/-!
# The combinatorial lemma

A non-increasing, bounded, non-negative integer valued function `κ` is identically equal to `n`
on the `n`-th interval `(b (n+1), b n)`, for some `n` not larger than the bound of `κ`.
The intervals are numbered backward in time.
-/

open Set
open scoped NNReal

namespace GbmTwin

noncomputable section

/-- **Plateau lemma.** Let `κ` be non-increasing with integer values in `[0, K]`, and let
`b 0, b 1, ...` be any sequence of points. Then for some `n ≤ K` the function `κ` is constantly
equal to `n` on the open interval `(b (n+1), b n)`. -/
theorem exists_plateau {α : Type*} [Preorder α] {κ : α → ℤ} (hκ : Antitone κ)
    (h0 : ∀ s, 0 ≤ κ s) {K : ℕ} (hK : ∀ s, κ s ≤ K) (b : ℕ → α) :
    ∃ n ≤ K, ∀ s ∈ Ioo (b (n + 1)) (b n), κ s = n := by
  by_contra! hcon
  have key : ∀ n : ℕ, n ≤ K → ∃ s ∈ Ioo (b (n + 1)) (b n), (n : ℤ) + 1 ≤ κ s := by
    intro n
    induction n with
    | zero =>
      intro hn
      obtain ⟨s, hs, hne⟩ := hcon 0 hn
      refine ⟨s, hs, ?_⟩
      have := h0 s
      push_cast at *
      omega
    | succ n ih =>
      intro hn
      obtain ⟨s, hs, hle⟩ := ih (by omega)
      obtain ⟨s', hs', hne⟩ := hcon (n + 1) hn
      refine ⟨s', hs', ?_⟩
      have : κ s ≤ κ s' := hκ (hs'.2.le.trans hs.1.le)
      push_cast at *
      omega
  obtain ⟨s, _, hs⟩ := key K le_rfl
  have := hK s
  omega

/-- The exponent function of a joint moment: `κ s` is the sum of the powers `k i` over the dates
`t i ≥ s`. -/
def kappa {ι : Type*} [Fintype ι] (t : ι → ℝ≥0) (k : ι → ℕ) (s : ℝ≥0) : ℤ :=
  ∑ i with s ≤ t i, (k i : ℤ)

variable {ι : Type*} [Fintype ι] (t : ι → ℝ≥0) (k : ι → ℕ)

lemma kappa_antitone : Antitone (kappa t k) := by
  intro s s' h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h.trans hi

lemma kappa_nonneg (s : ℝ≥0) : 0 ≤ kappa t k s := Finset.sum_nonneg fun _ _ ↦ by positivity

lemma kappa_le (s : ℝ≥0) : kappa t k s ≤ ((∑ i, k i : ℕ) : ℤ) := by
  push_cast
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)

/-- **Splitting of the dates.** For any finite family of dates with natural powers there is an
interval number `n`, at most the total degree, such that no date with a nonzero power lies strictly
inside the `n`-th interval and the powers of the dates at or after its right end add up to `n`. -/
theorem exists_split {b : ℕ → ℝ≥0} (hb : StrictAnti b) :
    ∃ n ≤ ∑ i, k i, (∀ i, k i ≠ 0 → t i ≤ b (n + 1) ∨ b n ≤ t i) ∧
      ∑ i with b n ≤ t i, k i = n := by
  classical
  obtain ⟨n, hn, hplat⟩ :=
    exists_plateau (kappa_antitone t k) (kappa_nonneg t k) (kappa_le t k) b
  have hlt : b (n + 1) < b n := hb (Nat.lt_succ_self n)
  have hout : ∀ i, k i ≠ 0 → t i ≤ b (n + 1) ∨ b n ≤ t i := by
    intro i hi
    by_contra! hcon
    obtain ⟨s', hs1, hs2⟩ := exists_between hcon.2
    have e1 := hplat (t i) ⟨hcon.1, hcon.2⟩
    have e2 := hplat s' ⟨hcon.1.trans hs1, hs2⟩
    have hle : kappa t k s' + k i ≤ kappa t k (t i) := by
      unfold kappa
      have hni : i ∉ Finset.univ.filter (fun j ↦ s' ≤ t j) := by simp [hs1]
      rw [add_comm, ← Finset.sum_insert (f := fun j ↦ (k j : ℤ)) hni]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj
      · exact le_rfl
      · exact hs1.le.trans hj
    omega
  refine ⟨n, hn, hout, ?_⟩
  obtain ⟨s, hs1, hs2⟩ := exists_between hlt
  have e := hplat s ⟨hs1, hs2⟩
  have hsum : kappa t k s = ∑ i with b n ≤ t i, (k i : ℤ) := by
    unfold kappa
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hs2.le.trans hj
    · intro j hj hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      by_contra h0
      rcases hout j (by exact_mod_cast h0) with h | h
      · exact absurd (hs1.trans_le (hj.trans h)) (lt_irrefl _)
      · exact hj' h
  rw [hsum] at e
  exact_mod_cast e

end

end GbmTwin
