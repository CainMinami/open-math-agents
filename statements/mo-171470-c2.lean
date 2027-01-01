-- corrects: mo-171470
import Mathlib

/-!
https://mathoverflow.net/questions/171470

原题对给定 k 询问 Hilbert–Schmidt 范数球中的计数下界。
仅有原题的 primitive 条件时，即使在整个 GL₂(ℤ) 上也不能保证正下界。
这里 k 在选择多项式之前给定，不讨论对固定多项式增大 k 的问题。
-/
namespace OMA.S_mo_171470_c2

abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev Poly := MvPolynomial (Fin 2 × Fin 2) ℤ

noncomputable def val (f : Poly) (x : G) : ℤ :=
  MvPolynomial.eval (fun ij => x.val ij.1 ij.2) f

def orbit (b : G) (L : Subgroup G) : Set G := (fun x => b * x) '' (L : Set G)

def Primitive (O : Set G) (f : Poly) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ x ∈ O, (val f x).natAbs.Coprime q

def good (O : Set G) (f : Poly) (k : ℕ) : Set G :=
  {x ∈ O | ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ (val f x).natAbs}

def denseIn (s O : Set G) : Prop :=
  ∀ h : Poly, (∀ x ∈ s, val h x = 0) → ∀ x ∈ O, val h x = 0

noncomputable def hs (x : G) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (x.val i j : ℝ) ^ 2)

theorem main : ∀ k : ℕ, 2 ≤ k →
    let O := orbit 1 ⊤
    O.Infinite ∧ ∃ f : Poly, Primitive O f ∧
      (∀ T : ℝ, {x ∈ good O f k | hs x ≤ T}.ncard = 0) ∧
      good O f k = ∅ ∧ ¬ denseIn (good O f k) O := by sorry

end OMA.S_mo_171470_c2
