import OMAStatements.S_arxiv_1811_10975_c2
import Mathlib

namespace OMA.P_arxiv_1811_10975_c2

open OMA.S_arxiv_1811_10975_c2 Polynomial

/-- Polynomial coefficients of the time steps at unit intensity. -/
noncomputable def Q {d : ℕ} (dt : ℝ) (D H : Fin d → Fin d → ℝ) (b : ℕ → Fin d → ℝ) :
    ℕ → Fin d → Polynomial ℝ
  | 0, _ => 0
  | t+1, i => Q dt D H b t i + C dt * (C (b t i) -
      ∑ j, (X * C (D i j) + C (H i j)) * Q dt D H b t j)

lemma temp_eq {d : ℕ} (dt : ℝ) (D H : Fin d → Fin d → ℝ) (b : ℕ → Fin d → ℝ)
    (p : ℝ × ℝ) : ∀ t i, temp dt D H b p t i = p.2 * (Q dt D H b t i).eval p.1 := by
  intro t
  induction t with
  | zero => intro i; simp [temp, Q]
  | succ t ih =>
    intro i
    simp only [temp, Q, ih, eval_add, eval_mul, eval_C, eval_sub, eval_finset_sum, eval_X]
    simp only [mul_add, mul_sub, Finset.mul_sum]
    congr 1
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring

lemma record_eq {d n : ℕ} (dt : ℝ) (D H : Fin d → Fin d → ℝ) (b : ℕ → Fin d → ℝ)
    (w : Fin d → ℝ) (times : Fin n → ℕ) (p : ℝ × ℝ) (k : Fin n) :
    record dt D H b w times p k =
      p.2 * (∑ i, C (w i) * Q dt D H b (times k) i).eval p.1 := by
  simp only [record, temp_eq, eval_finset_sum, eval_mul, eval_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end OMA.P_arxiv_1811_10975_c2

open OMA.S_arxiv_1811_10975_c2 OMA.P_arxiv_1811_10975_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_10975_c2.main := by
  intro d n dt D H b w times
  refine ⟨⟨fun k => ∑ i, Polynomial.C (w i) * Q dt D H b (times k) i,
    fun p k => record_eq dt D H b w times p k⟩, ?_⟩
  intro κ y g a0 hS a
  have hg : ∀ (a : ℝ) k, record dt D H b w times (κ, a) k = a * g k := by
    intro a k
    simp only [g, record_eq]
    ring
  set S := ∑ k, g k ^ 2 with hSdef
  set B := ∑ k, y k * g k with hBdef
  have ha0 : a0 * S = B := div_mul_cancel₀ _ hS
  have hm : ∀ c : ℝ, misfit dt D H b w times y (κ, c) =
      (∑ k, y k ^ 2) - 2 * c * B + c ^ 2 * S := by
    intro c
    simp only [misfit, hg, hSdef, hBdef]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have key : misfit dt D H b w times y (κ, a) =
      misfit dt D H b w times y (κ, a0) + S * (a - a0) ^ 2 := by
    rw [hm, hm, ← ha0]
    ring
  refine ⟨key, fun h => ?_⟩
  rw [key] at h
  have h2 : S * (a - a0) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hS
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    linarith
