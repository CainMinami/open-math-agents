import OMAStatements.S_mo_289875_c2
import Mathlib

namespace MO289875

open OMA.S_mo_289875_c2

variable {k A : Type} [CommRing k] [Ring A]

lemma b_zero {n : ℕ} : b (0 : (Fin (n + 1) → A) → k) = 0 := by ext a; simp [b]
lemma B_zero {n : ℕ} : B (0 : (Fin (n + 2) → A) → k) = 0 := by ext a; simp [B, B₀]

/-- a cyclic cochain is killed by `B₀`, hence by `B` -/
lemma B_cyclic {n : ℕ} {φ : (Fin (n + 2) → A) → k} (h : IsCyclic φ) : B φ = 0 := by
  have h0 : ∀ a, B₀ φ a = 0 := by
    intro a
    have e : (Fin.snoc a 1 : Fin (n + 2) → A) = (Fin.cons 1 a : Fin (n + 2) → A) ∘ finRotate (n + 2) := by
      rw [Fin.snoc_eq_cons_rotate]; rfl
    rw [B₀, e, h, ← mul_assoc, ← mul_pow]
    simp
  ext a
  simp [B, h0]

omit [Ring A] in
lemma single_same (n : ℕ) (φ : (Fin (n + 1) → A) → k) : single n φ n = φ := Pi.single_eq_same _ _
omit [Ring A] in
lemma single_ne {n m : ℕ} (h : m ≠ n) (φ : (Fin (n + 1) → A) → k) : single n φ m = 0 := Pi.single_eq_of_ne h _

omit [Ring A] in
lemma s_sub (n : ℕ) (φ ψ : (Fin (n + 1) → A) → k) : single n (φ - ψ) = single n φ - single n ψ := by
  funext m
  rw [Pi.sub_apply]
  by_cases hm : m = n
  · subst hm; simp only [single_same]
  · simp only [single_ne hm, sub_zero]

lemma D_zero (ψ : (Fin 1 → A) → k) : D (single 0 ψ) = single 1 (b ψ) := by
  funext m
  match m with
  | 0 => rw [D, single_ne (by omega), single_ne (by omega), B_zero]
  | 1 => rw [D, single_same, single_same, single_ne (by omega), B_zero, add_zero]
  | m + 2 => rw [D, single_ne (by omega), single_ne (by omega), single_ne (by omega), B_zero, b_zero, add_zero]

lemma D_succ (n : ℕ) (ψ : (Fin (n + 2) → A) → k) :
    D (single (n + 1) ψ) = single (n + 2) (b ψ) + single n (B ψ) := by
  funext m
  rw [Pi.add_apply]
  match m with
  | 0 =>
    rw [D, single_ne (by omega : 0 ≠ n + 2), zero_add (single n (B ψ) 0)]
    by_cases h : n = 0
    · subst h; rw [single_same, single_same]
    · rw [single_ne (by omega), single_ne (by omega), B_zero]
  | m + 1 =>
    rw [D]
    by_cases h : m = n + 1
    · subst h
      rw [single_same, single_same, single_ne (by omega), single_ne (by omega), B_zero]
    · rw [single_ne h, single_ne (by omega : m + 1 ≠ n + 2), b_zero, zero_add, zero_add]
      by_cases h' : n = m + 1
      · subst h'; rw [single_same, single_same]
      · rw [single_ne (by omega), single_ne (by omega), B_zero]

lemma D_cyclic {n : ℕ} {ψ : (Fin (n + 1) → A) → k} (h : IsCyclic ψ) :
    D (single n ψ) = single (n + 1) (b ψ) := by
  cases n with
  | zero => exact D_zero ψ
  | succ n =>
    rw [D_succ, B_cyclic h]
    simp [single]

lemma coch [Algebra k A] {n : ℕ} {ψ : (Fin (n + 1) → A) → k} (h : IsCochain ψ) (m : ℕ) :
    IsCochain (single n ψ m) := by
  by_cases hm : m = n
  · subst hm; rwa [single_same]
  · rw [single_ne hm]; exact ⟨0, rfl⟩

lemma fin_supp {n : ℕ} (ψ : (Fin (n + 1) → A) → k) : {m | single n ψ m ≠ 0}.Finite := by
  refine (Set.finite_singleton n).subset fun m hm => ?_
  by_contra h
  exact hm (single_ne h ψ)

end MO289875

open OMA.S_mo_289875_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_289875_c2.main := by
  intro k A _ _ _ n
  refine ⟨fun φ _ hc hb => ?_, fun φ φ' ψ hψ hc h => ?_, fun φ ψ hψ h => ?_⟩
  · rw [MO289875.D_cyclic hc, hb]; simp [single]
  · refine ⟨single n ψ, MO289875.coch hψ, MO289875.fin_supp ψ, ?_⟩
    rw [MO289875.D_cyclic hc, ← h]
    exact (MO289875.s_sub (n + 1) φ φ').symm
  · refine ⟨single (n + 1) ψ, MO289875.coch hψ, MO289875.fin_supp ψ, ?_⟩
    rw [MO289875.D_succ, ← h]
    have h0 : single (n + 2) (0 : (Fin (n + 2 + 1) → A) → k) = 0 := by simp [single]
    have : single (n + 2) (-b ψ) = -single (n + 2) (b ψ) := by
      rw [← zero_sub, MO289875.s_sub (n + 2) 0 (b ψ), h0, zero_sub]
    rw [this]; abel
