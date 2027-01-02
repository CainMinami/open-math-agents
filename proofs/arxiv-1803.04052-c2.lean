import OMAStatements.S_arxiv_1803_04052_c2
import Mathlib

namespace LCS1803

open OMA.S_arxiv_1803_04052_c2

variable {n a : ℕ}

lemma common_symm (X Y : Fin n → Fin a) (k : ℕ) : HasCommon X Y k → HasCommon Y X k := by
  rintro ⟨i, j, hi, hj, h⟩
  exact ⟨j, i, hj, hi, fun l => (h l).symm⟩

lemma common_zero (X Y : Fin n → Fin a) : HasCommon X Y 0 :=
  ⟨Fin.elim0, Fin.elim0, fun x => x.elim0, fun x => x.elim0, fun l => l.elim0⟩

lemma common_le (X Y : Fin n → Fin a) (k : ℕ) (h : HasCommon X Y k) : k ≤ n := by
  obtain ⟨i, -, hi, -, -⟩ := h
  simpa using Fintype.card_le_of_injective i hi.injective

lemma lcs_spec (X Y : Fin n → Fin a) : HasCommon X Y (lcs X Y) := by
  classical
  unfold lcs
  exact Nat.findGreatest_spec (Nat.zero_le n) (common_zero X Y)

lemma le_lcs (X Y : Fin n → Fin a) (k : ℕ) (h : HasCommon X Y k) : k ≤ lcs X Y := by
  classical
  unfold lcs
  exact Nat.le_findGreatest (common_le X Y k h) h

/-- Dropping the matched pair that uses position p of X. -/
lemma drop (X X' Y : Fin n → Fin a) (p : Fin n) (hX : ∀ q, q ≠ p → X q = X' q) (k : ℕ)
    (h : HasCommon X Y (k + 1)) : HasCommon X' Y k := by
  obtain ⟨i, j, hi, hj, h⟩ := h
  by_cases hp : ∃ l0, i l0 = p
  · obtain ⟨l0, hl0⟩ := hp
    refine ⟨i ∘ l0.succAbove, j ∘ l0.succAbove, hi.comp (Fin.strictMono_succAbove l0),
      hj.comp (Fin.strictMono_succAbove l0), fun l => ?_⟩
    have hne : i (l0.succAbove l) ≠ p := by
      rw [← hl0]
      exact fun e => Fin.succAbove_ne l0 l (hi.injective e)
    simp only [Function.comp]
    rw [← hX _ hne]
    exact h _
  · push_neg at hp
    refine ⟨i ∘ Fin.castSucc, j ∘ Fin.castSucc, hi.comp Fin.strictMono_castSucc,
      hj.comp Fin.strictMono_castSucc, fun l => ?_⟩
    simp only [Function.comp]
    rw [← hX _ (hp _)]
    exact h _

lemma bound (X X' Y : Fin n → Fin a) (p : Fin n) (hX : ∀ q, q ≠ p → X q = X' q) :
    lcs X Y ≤ lcs X' Y + 1 := by
  rcases h : lcs X Y with _ | k
  · exact Nat.zero_le _
  · have hc := lcs_spec X Y
    rw [h] at hc
    have := le_lcs X' Y k (drop X X' Y p hX k hc)
    omega

lemma lcs_symm (X Y : Fin n → Fin a) : lcs X Y = lcs Y X :=
  le_antisymm (le_lcs Y X _ (common_symm X Y _ (lcs_spec X Y)))
    (le_lcs X Y _ (common_symm Y X _ (lcs_spec Y X)))

end LCS1803

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_04052_c2.main := by
  refine ⟨fun n a X Y => LCS1803.lcs_symm X Y, fun n a X X' Y p hX => ?_,
    fun n a X Y Y' p hY => ?_⟩
  · exact ⟨LCS1803.bound X X' Y p hX,
      LCS1803.bound X' X Y p (fun q hq => (hX q hq).symm)⟩
  · rw [LCS1803.lcs_symm X Y, LCS1803.lcs_symm X Y']
    exact ⟨LCS1803.bound Y Y' X p hY,
      LCS1803.bound Y' Y X p (fun q hq => (hY q hq).symm)⟩
