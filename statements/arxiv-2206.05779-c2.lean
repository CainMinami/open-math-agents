-- corrects: arxiv-2206.05779
import Mathlib

/-!
Discreteness is not decidable by real-number oracle machines, https://arxiv.org/abs/2206.05779
Credit: @pankajarm
Gilman asks in which models of computation discreteness of ⟨A, B⟩ ⊂ PSL(2, ℝ) is decidable. Here the input is a
pair A, B ∈ SL(2, ℝ) (discreteness is the same after projecting to PSL(2, ℝ)), given by an oracle `o n g i j`
returning a dyadic within 2^-n of entry (i, j) of generator g, as in her Section 8 (bit model). A machine is
any `run` whose halting answer depends on finitely many oracle answers; a subgroup is discrete when 1 is
isolated in it. `main` proves that no such machine answers correctly for every input pair, already for
A = [[1,1],[0,1]], B = [[1,t],[0,1]] near t = 0 (⟨A, B⟩ is discrete at t = 0, not for irrational t). This is a
partial answer: it settles the question for this oracle model; the BSS, geometric and other models are not covered.
-/

namespace OMA.S_arxiv_2206_05779_c2

/-- A dyadic rational `m / 2^k`. -/
abbrev Dyad := ℤ × ℕ

noncomputable def dyadValue (q : Dyad) : ℝ := (q.1 : ℝ) / (2 : ℝ) ^ q.2

noncomputable def error (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ n

/-- A subgroup of `SL(2, ℝ)` is discrete: some neighbourhood of `1` meets it only in `1`. -/
def IsDiscreteSubgroup (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ G, (∀ i j, |g i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ε) → g = 1

/-- `o` names the pair `(A, B)`: `o n 0` and `o n 1` approximate `A` and `B` entrywise within `2^-n`. -/
def Names (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (o : ℕ → Fin 2 → Fin 2 → Fin 2 → Dyad) : Prop :=
  ∀ n i j, |dyadValue (o n 0 i j) - A i j| < error n ∧ |dyadValue (o n 1 i j) - B i j| < error n

theorem main : ∀ run : (ℕ → Fin 2 → Fin 2 → Fin 2 → Dyad) → Option Bool,
    (∀ o b, run o = some b → ∃ N : ℕ, ∀ o', (∀ n < N, o' n = o n) → run o' = some b) →
    ¬ (∀ (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) o, Names A B o →
        ∃ b, run o = some b ∧ (b = true ↔ IsDiscreteSubgroup (Subgroup.closure {A, B}))) := by
  sorry

end OMA.S_arxiv_2206_05779_c2
