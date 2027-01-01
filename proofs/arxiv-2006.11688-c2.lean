import OMAStatements.S_arxiv_2006_11688_c2
import Mathlib

/-!
Proof for `arxiv-2006.11688-c2`: explicit one-parameter degenerations for the containments, and
for the non-containments a continuous invariant of the restriction to the line `(1, t, 0, 0)`
(the binary cubic `(a + bt)³` has `c₁² = 3c₀c₂`; a binary cubic with a double root has zero
discriminant).
-/

namespace Arxiv200611688C2

open OMA.S_arxiv_2006_11688_c2 Filter Topology

lemma closure_of (f target : Form) (g : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hdet : ∀ t ≠ 0, (g t).det ≠ 0) (F : ℂ → (Fin 4 → ℂ) → ℂ)
    (hF : ∀ t ≠ 0, ∀ v, f ((g t).mulVec v) = F t v) (hc : ∀ v, Continuous fun t => F t v)
    (h0 : ∀ v, F 0 v = target v) : target ∈ closure (orbit f) := by
  refine mem_closure_of_tendsto (f := fun t => fun v => F t v) (b := 𝓝[≠] (0 : ℂ)) ?_ ?_
  · refine tendsto_pi_nhds.2 fun v => ?_
    rw [← h0 v]
    exact ((hc v).tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨g t, hdet t ht, funext fun v => (hF t ht v).symm⟩

lemma not_closure (f target : Form) (Φ : Form → ℂ) (hΦc : Continuous Φ)
    (hΦ : ∀ h ∈ orbit f, Φ h = 0) (ht : Φ target ≠ 0) : target ∉ closure (orbit f) :=
  fun hm => ht (closure_minimal (s := orbit f) (t := {h | Φ h = 0}) (fun h hh => hΦ h hh)
    (isClosed_eq hΦc continuous_const) hm)

/-- Points of the line through `e₀` in direction `e₁`. -/
def p (t : ℂ) : Fin 4 → ℂ := ![1, t, 0, 0]

noncomputable def c0 (h : Form) : ℂ := h (p 0)
noncomputable def c2 (h : Form) : ℂ := (h (p 1) + h (p (-1))) / 2 - h (p 0)
noncomputable def c3 (h : Form) : ℂ :=
  (h (p 2) - h (p 0) - 4 * c2 h - (h (p 1) - h (p (-1)))) / 6
noncomputable def c1 (h : Form) : ℂ := (h (p 1) - h (p (-1))) / 2 - c3 h

noncomputable def Φ1 (h : Form) : ℂ := c1 h ^ 2 - 3 * c0 h * c2 h
noncomputable def Φ2 (h : Form) : ℂ :=
  c1 h ^ 2 * c2 h ^ 2 - 4 * c0 h * c2 h ^ 3 - 4 * c1 h ^ 3 * c3 h - 27 * c0 h ^ 2 * c3 h ^ 2 +
    18 * c0 h * c1 h * c2 h * c3 h

lemma cont1 : Continuous Φ1 := by
  unfold Φ1 c0 c1 c3 c2; fun_prop

lemma cont2 : Continuous Φ2 := by
  unfold Φ2 c0 c1 c3 c2; fun_prop

lemma mulVec_p (g : Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ) (i : Fin 4) :
    g.mulVec (p t) i = g i 0 + t * g i 1 := by
  simp [p, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

end Arxiv200611688C2

open Arxiv200611688C2 OMA.S_arxiv_2006_11688_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11688_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine closure_of _ _ (fun t => !![1, 0, 0, 0; 1, t, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])
      (fun t ht => ?_) (fun t v => v 0 ^ 2 * (v 0 + t * v 1)) (fun t ht v => ?_)
      (fun v => by fun_prop) (fun v => by simp [triplePlane]; ring)
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; exact ht
    · simp [doublePlane, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine closure_of _ _ (fun t => !![t⁻¹, 0, 0, 0; 0, t ^ 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])
      (fun t ht => ?_) (fun t v => v 0 ^ 2 * v 1 + t ^ 3 * v 0 * v 1 ^ 2) (fun t ht v => ?_)
      (fun v => by fun_prop) (fun v => by simp [doublePlane])
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; exact ht
    · simp [pencil, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      field_simp
  · refine closure_of _ _ (fun t => !![1, 0, 0, 0; 0, 1, 0, 0; 1, 1, t, 0; 0, 0, 0, 1])
      (fun t ht => ?_) (fun t v => v 0 * v 1 * (v 0 + v 1 + t * v 2)) (fun t ht v => ?_)
      (fun v => by fun_prop) (fun v => by simp [pencil])
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; exact ht
    · simp [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine not_closure _ _ Φ1 cont1 ?_ ?_
    · rintro h ⟨g, -, rfl⟩
      simp only [Φ1, c0, c1, c2, c3, triplePlane, mulVec_p]
      ring
    · simp [Φ1, c0, c1, c2, c3, doublePlane, p]; norm_num
  · refine not_closure _ _ Φ2 cont2 ?_ ?_
    · rintro h ⟨g, -, rfl⟩
      simp only [Φ2, c0, c1, c2, c3, doublePlane, mulVec_p]
      ring
    · simp [Φ2, c0, c1, c2, c3, pencil, p]; norm_num
