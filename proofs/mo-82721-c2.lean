import OMAStatements.S_mo_82721_c2

namespace Orrick
abbrev P := Fin 3 × Fin 3

def cells : List P := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

lemma mem (p : P) : p ∈ cells := by
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;> decide

def entry (a b c d p : P) : ℤ :=
  if p = a then 195520 else if p = b then -479984 else
  if p = c then -898326 else if p = d then -248886 else 1000000

def D (f : P → ℤ) : ℤ :=
  f (0,0) * (f (1,1)*f (2,2) - f (1,2)*f (2,1)) -
  f (0,1) * (f (1,0)*f (2,2) - f (1,2)*f (2,0)) +
  f (0,2) * (f (1,0)*f (2,1) - f (1,1)*f (2,0))

set_option maxHeartbeats 0 in
lemma bound (a b c d : P) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    185900000000000000 ≤ |D (entry a b c d)| := by
  have check : (cells.all fun w => cells.all fun x => cells.all fun y => cells.all fun z =>
    decide ((w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) →
      185900000000000000 ≤ |D (entry w x y z)|)) = true := by decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at check
  exact check a (mem a) b (mem b) c (mem c) d (mem d) h

lemma scale (f : P → ℤ) :
    (Matrix.of fun i j : Fin 3 => (f (i,j) : ℝ) / 1000000).det =
      (D f : ℝ) / 1000000000000000000 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, D]
  push_cast
  ring
end Orrick

open Orrick

theorem OMA.solution : type_of% @OMA.S_mo_82721_c2.main := by
  refine ⟨fun p => (entry (0,0) (0,1) (0,2) (1,0) p : ℝ) / 1000000, ?_, ?_⟩
  · intro p
    simp only [entry, Set.mem_Icc]
    split_ifs <;> norm_num [Set.mem_Icc]
  intro σ
  let f := entry (σ.symm (0,0)) (σ.symm (0,1)) (σ.symm (0,2)) (σ.symm (1,0))
  have e (p : P) : entry (0,0) (0,1) (0,2) (1,0) (σ p) = f p := by
    simp only [f, entry, ← Equiv.eq_symm_apply]
  simp_rw [e]
  rw [scale, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000000000000)]
  have h : 185900000000000000 ≤ |D f| := by
    unfold f
    apply bound
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    decide
  have hr : (185900000000000000 : ℝ) ≤ |(D f : ℝ)| := by exact_mod_cast h
  linarith
