import OMAReductions.R_mo_376529_R1

-- Step mo-376529.R1.H1: hypothesis H1 of reduction mo-376529.R1
-- Credit: @chrisneeley
-- H1 := ∀ (K : Set (ℝ × ℝ)), IsCompact K → Convex ℝ K →   ∀ (u : ℕ → ℝ × ℝ → E 3 × ℂ), (∀ j, ContDiff ℝ ∞ (u j)) →     (∀ k : ℕ, ∃ C : ℝ≥0, ∀ j, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (u j) x‖₊ ≤ C) →     ∃ φ : ℕ → ℕ, StrictMono φ ∧       ∃ L : (k : ℕ) → ℝ × ℝ → (ℝ × ℝ) [×k]→L[ℝ] (E 3 × ℂ),         ∀ k, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (u (φ j))) (L k) atTop K

theorem OMA.solution : OMA.R_mo_376529_R1.H1 :=
  OMA.R_mo_376529_R1.extract_jets

