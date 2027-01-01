import OMAReductions.R_oeis_a000041_R1_H2_R1

/-!
# Finite path criterion for shifted partition numbers
Credit: @witeg4 and @EmadY for the seed and growth rules in the parent tree.
A finite search at each depth may backtrack arbitrarily. The coordinate
bound puts the rows into a product of finite sets so one can extract
a single infinite path. Strict growth removes all reverse tests.
-/

namespace OMA.R_oeis_a000041_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a000041

/-- Growth and strict comparison of the shifted partition numbers. -/
def H1 : Prop :=
  (∀ k : ℕ, k ≤ a k + 2) ∧ ∀ k l : ℕ, 0 < k → k < l → a k + 2 < a l + 2

/-- The two different local growth rules imply a single uniform
coordinate bound, independent of the length of the finite path. -/
def H2 : Prop :=
  ∀ (w : ℕ → ℕ) (B T : ℕ), ∃ C : ℕ, ∀ (M : ℕ) (f : ℕ → ℕ),
    (∀ i j, i < j → j ≤ M → f i < f j) → f 0 ≤ B →
    (∀ i < M, f (i+1) ≤ B ∨ f (i+1) ≤ 2 * f i ∨
      f i < T ∧ f (i+1) ≤ ∑ j ∈ range (i+1), w (f j)) →
    ∀ i ≤ M, f i ≤ C * 2 ^ i

/-- A diagonal principle for triangular arrays with bounded columns. -/
def H3 : Prop :=
  ∀ (b : ℕ → ℕ) (F : ℕ → ℕ → ℕ),
    (∀ M i, i ≤ M → F M i ≤ b i) →
    ∃ f : ℕ → ℕ, ∀ n, ∃ M ≥ n, ∀ i ≤ n, F M i = f i

/-- Arbitrarily long finite paths with only forward divisibility tests.
The lists need neither agree nor admit extensions. -/
def H4 : Prop :=
  ∀ M : ℕ, ∃ L : List ℕ, M < L.length ∧
    let f := fun i : ℕ => L[i]?.getD 0
    let w := fun i => a (f i) + 2
    (∀ i ≤ M, 0 < f i) ∧
    (∀ i j, i < j → j ≤ M → f i < f j ∧ ¬ w i ∣ w j) ∧
    (∀ i ≤ M, i < 9 → w i = ([7,9,13,17,24,32,44,58,79] : List ℕ)[i]?.getD 0) ∧
    ∀ i < M, 8 ≤ i →
      if f i < 8191 then w (i+1) + 119 ≤ ∑ j ∈ range (i+1), w j
      else f (i+1) ≤ f i + Nat.sqrt (f i) / 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000041_R1_H2_R1.H1 := by
  rintro ⟨hdom, hstrict⟩ hbound hdiag hpaths
  unfold H4 at hpaths
  choose L hL using hpaths
  let F := fun M i : ℕ => (L M)[i]?.getD 0
  obtain ⟨C, hC⟩ := hbound (fun k => a k + 2) 79 8191
  have hB : ∀ M i, i ≤ M → F M i ≤ C * 2 ^ i := by
    intro M
    have hinit : ∀ i ≤ M, i < 9 → F M i ≤ 79 := by
      intro i hi hi9
      apply (hdom _).trans
      have he : a (F M i) + 2 = _ := (hL M).2.2.2.1 i hi hi9
      rw [he]
      interval_cases i <;> decide
    apply hC M (F M) (fun i j hij hj => ((hL M).2.2.1 i j hij hj).1)
      (hinit 0 (Nat.zero_le _) (by decide))
    intro i hi
    by_cases h : i+1 < 9
    · exact Or.inl (hinit _ hi h)
    have hg : if F M i < 8191 then a (F M (i+1)) + 2 + 119 ≤
        ∑ j ∈ range (i+1), (a (F M j) + 2)
        else F M (i+1) ≤ F M i + Nat.sqrt (F M i) / 2 :=
      (hL M).2.2.2.2 i hi (by omega)
    split at hg
    next ht =>
      exact Or.inr (Or.inr ⟨ht, (hdom _).trans ((Nat.le_add_right _ 119).trans hg)⟩)
    next =>
      have hsq := Nat.sqrt_le_self (F M i)
      exact Or.inr (Or.inl (by omega))
  obtain ⟨f, hf⟩ := hdiag (fun i => C * 2 ^ i) F hB
  have hpos : ∀ i, 0 < f i := by
    intro i
    obtain ⟨M, hM, hagree⟩ := hf i
    rw [← hagree i le_rfl]
    exact (hL M).2.1 i hM
  have hpair : ∀ i j, i < j → f i < f j ∧ ¬ a (f i) + 2 ∣ a (f j) + 2 := by
    intro i j hij
    obtain ⟨M, hM, hagree⟩ := hf j
    rw [← hagree i hij.le, ← hagree j le_rfl]
    exact (hL M).2.2.1 i j hij hM
  refine ⟨f, fun {i j} hij => (hpair i j hij).1, hpos, ?_, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hpair i j h).2
    · intro hd
      exact (hstrict _ _ (hpos j) (hpair j i h).1).not_ge
        (Nat.le_of_dvd (show 0 < a (f j) + 2 by omega) hd)
  · intro i hi
    obtain ⟨M, hM, hagree⟩ := hf i
    dsimp only
    rw [← hagree i le_rfl]
    exact (hL M).2.2.2.1 i hM hi
  · intro i hi
    obtain ⟨M, hM, hagree⟩ := hf (i+1)
    have hs : (∑ j ∈ range (i+1), (a (f j) + 2)) =
        ∑ j ∈ range (i+1), (a (F M j) + 2) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hagree j (mem_range.mp hj).le]
    dsimp only
    rw [hs, ← hagree i (by omega), ← hagree (i+1) le_rfl]
    exact (hL M).2.2.2.2 i hM hi

end OMA.R_oeis_a000041_R1_H2_R1_H1_R1
