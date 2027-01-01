import OMAStatements.S_arxiv_2303_12172_c2
import Mathlib

namespace Lane2SpinC2

open OMA.S_arxiv_2303_12172_c2 Finset

theorem xi_convex (c : ℕ → ℝ) (hc : ∀ p, 0 ≤ c p) :
    ∀ N : ℕ, ConvexOn ℝ (Set.Ici 0) (xi c N) := by
  intro N
  induction N with
  | zero =>
    have h : xi c 0 = fun _ => (0 : ℝ) := by
      funext q; simp [xi]
    rw [h]
    exact convexOn_const 0 (convex_Ici 0)
  | succ N ih =>
    have h : xi c (N + 1) = fun q => xi c N q + c N • q ^ N := by
      funext q; simp [xi, sum_range_succ, smul_eq_mul]
    rw [h]
    exact ih.add ((convexOn_pow N).smul (hc N))

theorem not_convex :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun x : ℝ × ℝ => x.1 * x.2) := by
  intro h
  have hx : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    simp
  have hy : ((0 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    simp
  have := h.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  norm_num at this

theorem edition_thm :
    (∀ (c : ℕ → ℝ) (N : ℕ), (∀ p, 0 ≤ c p) → ConvexOn ℝ (Set.Ici 0) (xi c N)) ∧
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun x : ℝ × ℝ => x.1 * x.2) :=
  ⟨fun c N hc => xi_convex c hc N, not_convex⟩

end Lane2SpinC2

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_12172_c2.main := Lane2SpinC2.edition_thm
