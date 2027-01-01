import OMAStatements.S_mo_105711_c2
import Mathlib

namespace GaussPerm105711

open Matrix

theorem perm_ones (K : Type) [Field K] (n : ℕ) :
    permanent (Matrix.of (fun (_ : Fin n) (_ : Fin n) => (1 : K))) = (n.factorial : K) := by
  simp [permanent, Fintype.card_perm]

theorem perm_tJ (K : Type) [Field K] (n : ℕ) (i0 i1 : Fin n) (h : i0 ≠ i1) :
    permanent (transvection i0 i1 (1 : K) * Matrix.of (fun (_ : Fin n) (_ : Fin n) => (1 : K))) =
      2 * (n.factorial : K) := by
  have hentry : ∀ a b : Fin n,
      (transvection i0 i1 (1 : K) * Matrix.of (fun (_ : Fin n) (_ : Fin n) => (1 : K))) a b =
        if a = i0 then 2 else 1 := by
    intro a b
    by_cases ha : a = i0
    · subst ha
      rw [transvection_mul_apply_same]
      simp; norm_num
    · simp [transvection, Matrix.add_mul, ha]
  unfold permanent
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∏ k, (transvection i0 i1 (1 : K) * Matrix.of (fun (_ : Fin n) (_ : Fin n) => (1 : K))) (σ k) k
        = 2 := by
    intro σ
    simp_rw [hentry]
    rw [Equiv.prod_comp σ (fun a => if a = i0 then (2 : K) else 1)]
    simp
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  simp [Fintype.card_perm]
  ring

end GaussPerm105711

theorem OMA.solution : type_of% @OMA.S_mo_105711_c2.main := by
  intro K _ _ n
  refine ⟨fun M => Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M, ?_, ?_⟩
  · intro t A
    rw [Matrix.det_mul, Matrix.TransvectionStruct.toMatrix,
      Matrix.det_transvection_of_ne _ _ t.hij, one_mul]
  · intro hn
    have h0 : (0 : ℕ) < n := by omega
    have h1 : (1 : ℕ) < n := by omega
    let i0 : Fin n := ⟨0, h0⟩
    let i1 : Fin n := ⟨1, h1⟩
    have hne : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    refine ⟨⟨i0, i1, hne, 1⟩, Matrix.of (fun _ _ => (1 : K)), ?_, ?_⟩
    · show Matrix.permanent (Matrix.transvection i0 i1 (1 : K) * _) = _
      rw [GaussPerm105711.perm_tJ K n i0 i1 hne, GaussPerm105711.perm_ones]
    · show Matrix.permanent (Matrix.transvection i0 i1 (1 : K) * _) ≠ _
      rw [GaussPerm105711.perm_tJ K n i0 i1 hne, GaussPerm105711.perm_ones]
      have hf : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      intro h
      apply hf
      linear_combination h
