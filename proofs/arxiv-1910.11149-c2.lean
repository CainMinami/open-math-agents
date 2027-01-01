import OMAStatements.S_arxiv_1910_11149_c2
import Mathlib

namespace W_wd00_b

open OMA.S_arxiv_1910_11149_c2

theorem cancel {M : Type} [AddCommGroup M] [NoZeroSMulDivisors ℤ M] {n : ℤ} (hn : n ≠ 0)
    {a b : M} (h : n • a = n • b) : a = b :=
  smul_right_injective M hn h

theorem fwd (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, NoZeroSMulDivisors ℤ (C k)]
    (D : ∀ k, C k →+ C (k + 1)) (hD : ∀ k x, D (k + 1) (D k x) = 0) (k : ℕ)
    (h : TorsionKilledByTwo C D k) : Saturated C D k := by
  intro x ⟨n, hn, y, hy⟩
  have hDx : D (k + 1) x = 0 := by
    have h1 : n • D (k + 1) x = n • (0 : C (k + 2)) := by
      rw [← map_zsmul, hy, hD, smul_zero]
    exact cancel hn h1
  have h2 : (2 * n) • x = (2 : ℤ) • D k y := by
    rw [mul_smul, hy]
  obtain ⟨z, hz⟩ := h x (by rw [hDx, smul_zero]) ⟨2 * n, by omega, y, h2⟩
  exact ⟨z, cancel (by norm_num : (2 : ℤ) ≠ 0) hz⟩

theorem bwd (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, NoZeroSMulDivisors ℤ (C k)]
    (D : ∀ k, C k →+ C (k + 1)) (k : ℕ)
    (h : Saturated C D k) : TorsionKilledByTwo C D k := by
  intro x _ ⟨n, hn, y, hy⟩
  have h1 : n • x = D k ((2 : ℤ) • y) := by rw [map_zsmul]; exact hy
  obtain ⟨z, hz⟩ := h x ⟨n, hn, (2 : ℤ) • y, h1⟩
  exact ⟨z, by rw [hz]⟩

end W_wd00_b

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149_c2.main := by
  intro C _ _ D hD k
  exact ⟨W_wd00_b.fwd C D hD k, W_wd00_b.bwd C D k⟩
