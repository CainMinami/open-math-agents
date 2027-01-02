import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1

-- Credit: @leviathofnoesia
/-!
Jeffs, arXiv:2111.01010, Conjecture 6.2, closed case.
A missing face that is not a union of codewords remains missing after
sufficiently small uniform expansion. The maximal words needed for
the initial restriction can be counted by a strict set-pairs argument.
Equality would propagate a common deleted letter by one-letter exchanges.
Alternatively a chain of sets of letters permits successive expansion.
Every forbidden pattern must have a stage at which any witness for its
remaining letters already carries a protected letter outside the pattern.
For at most three simultaneous neurons, a distinct pair pays for each
required witness, giving the bound from eight neurons on. Counting levels then extends the
result to at most floor ((n+1)/3) active neurons.
Finally, when only singletons are missing, group the maxima by their
first missing singleton. Each previous singleton saves one coordinate
in the set-pairs count. This includes two missing singletons for n ≥ 9.
-/
namespace OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1
open OMA.S_neural_code_max_closed_dimension_grows
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ C : Set (Finset (Fin n)), ∅ ∈ C →
    (((∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i ∈ t, ∀ b ∈ C, i ∈ b → ¬ b ⊆ t) ∨
      (∃ J : ℕ → Finset (Fin n), Monotone J ∧ ∃ m : ℕ, ∀ t, t ∉ C →
        ∃ l ≤ m, ∀ b ∈ C, t \ J l ⊆ b → ∃ j ∈ J l, j ∉ t ∧ j ∈ b)) ∧
      ∀ M, Maximal (· ∈ C) M →
        (∃ i ∈ M, (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) ∧
          ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) ∨
        ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s → ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) →
    ∀ d : ℕ, RealizableIn C d → ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k

def H2 : Prop :=
  ∀ (n : ℕ), 8 ≤ n → ∀ C : Set (Finset (Fin n)), ∅ ∈ C →
    (∀ a ∈ C, 3*a.card ≤ n+1) →
    ∀ d : ℕ, RealizableIn C d → ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k

def H3 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ C : Set (Finset (Fin n)), ∅ ∈ C → Finset.univ ∉ C →
    (∃ P : Finset (Fin n), (∀ i ∈ P, ({i} : Finset (Fin n)) ∉ C) ∧
      (∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i ∈ P, t = {i}) ∧
      (∑ j ∈ Finset.range P.card, (n-2-j).choose ((n-2-j)/2)) + n ≤ (n-1).choose ((n-1)/2)) →
    ∀ d : ℕ, RealizableIn C d → ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k

def H4 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (C : Set (Finset (Fin n))) (hc : ∅ ∈ C),
    max n ((n-1).choose ((n-1)/2)) < Nat.card C → Finset.univ ∉ C →
    (∃ s : Finset (Fin n), 1 ≤ s.card ∧ s.card + 4 ≤ n ∧ s ∉ C ∧
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) ∧
      (∀ M, Maximal (· ∈ C) M → s ⊆ M → s.card + 2 ≤ M.card) ∧
      ∀ t : Finset (Fin n), t ⊂ s →
        (∀ i ∉ t, ∃ M, Maximal (· ∈ C) M ∧ t ⊆ M ∧ i ∉ M) → t ∈ C) →
    (8 ≤ n → ∃ a ∈ C, n+1 < 3*a.card) →
    (9 ≤ n → ¬ (∃ P : Finset (Fin n), (∀ i ∈ P, ({i} : Finset (Fin n)) ∉ C) ∧
      (∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i ∈ P, t = {i}) ∧
      (∑ j ∈ Finset.range P.card, (n-2-j).choose ((n-2-j)/2)) + n ≤ (n-1).choose ((n-1)/2))) →
    ¬ (((∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i ∈ t, ∀ b ∈ C, i ∈ b → ¬ b ⊆ t) ∨
      (∃ J : ℕ → Finset (Fin n), Monotone J ∧ ∃ m : ℕ, ∀ t, t ∉ C →
        ∃ l ≤ m, ∀ b ∈ C, t \ J l ⊆ b → ∃ j ∈ J l, j ∉ t ∧ j ∈ b)) ∧
      ∀ M, Maximal (· ∈ C) M →
        (∃ i ∈ M, (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) ∧
          ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) ∨
        ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s → ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) →
    ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Codes C U →
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) →
    (∀ p : C → EuclideanSpace ℝ (Fin d), (∀ a : C, ∀ i, p a ∈ U i ↔ i ∈ a.val) →
      Submodule.span ℝ (Set.range (fun a : C => p a - p ⟨∅,hc⟩)) = ⊤) →
    ∃ k < max n ((n-1).choose ((n-1)/2)), RealizableIn C k

theorem main : H1 → H2 → H3 → H4 → OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1.H3 := by
  intro good sparse ordered rest n hn C he dense nf witness d U codes geo span
  have real : RealizableIn C d := ⟨U,codes,geo⟩
  have raiseBound : (∃ k < (n-1).choose ((n-1)/2), RealizableIn C k) →
      ∃ k < max n ((n-1).choose ((n-1)/2)), RealizableIn C k := by
    rintro ⟨k,lt,hk⟩
    exact ⟨k,lt.trans_le (le_max_right _ _),hk⟩
  by_cases h : (((∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i ∈ t, ∀ b ∈ C, i ∈ b → ¬ b ⊆ t) ∨
      (∃ J : ℕ → Finset (Fin n), Monotone J ∧ ∃ m : ℕ, ∀ t, t ∉ C →
        ∃ l ≤ m, ∀ b ∈ C, t \ J l ⊆ b → ∃ j ∈ J l, j ∉ t ∧ j ∈ b)) ∧
      ∀ M, Maximal (· ∈ C) M →
        (∃ i ∈ M, (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) ∧
          ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) ∨
        ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s → ∃ N, Maximal (· ∈ C) N ∧ i ∉ N)
  · exact raiseBound (good n (by omega) C he h d real)
  · by_cases large : 8 ≤ n → ∃ a ∈ C, n+1 < 3*a.card
    · by_cases p : 9 ≤ n → ¬ (∃ P : Finset (Fin n), (∀ i ∈ P, ({i} : Finset (Fin n)) ∉ C) ∧
      (∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i ∈ P, t = {i}) ∧
      (∑ j ∈ Finset.range P.card, (n-2-j).choose ((n-2-j)/2)) + n ≤ (n-1).choose ((n-1)/2))
      · exact rest n hn C he dense nf witness large p h d U codes geo span
      rw [Classical.not_imp] at p
      exact raiseBound (ordered n p.1 C he nf (not_not.mp p.2) d real)
    push Not at large
    exact raiseBound (sparse n large.1 C he large.2 d real)

end OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1
