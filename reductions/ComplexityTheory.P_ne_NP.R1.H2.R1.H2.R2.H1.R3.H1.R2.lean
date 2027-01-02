import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R3.H1
-- Credit: @Zauberio

/-!
# Yao (1982) 2-Bit Next-Bit Unpredictability → 2 Simultaneous Hard-Core Bits (`R1.H2.R1.H2.R2.H1.R3.H1.R2`)

Reduces existence of a one-way permutation `f` with two simultaneously indistinguishable hard-core
bits `(h₁, h₂)` (`R1.H2.R1.H2.R2.H1.R3.H1`) to Yao's two-bit next-bit unpredictability condition
(`H1`):
1. No polynomial-time predictor predicts `h₁(s)` from `f(s)` with probability `≥ 5 / 8`, and
2. No polynomial-time predictor predicts `h₂(s)` from `(f(s), h₁(s))` with probability `≥ 5 / 8`.

Averaging Yao's randomized predictor `if D(· ++ [b]) then b else !b` over `(b₁, b₂) ∈ Bool × Bool`
and `b₂ ∈ Bool` proves `8 * C₂ < 4 * C₁ + 2^n` and `4 * C₁ < 2 * C₀ + 2^n`, hence
`8 * C₂ < 2 * C₀ + 2^(n + 2)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3_H1_R2

open ComplexityTheory Finset

private lemma yao_bit_sum (α : Type*) [Fintype α] (h : α → Bool) (P : α → Bool → Bool) :
    ((univ.filter fun x : α => (if P x false then false else true) = h x).card +
     (univ.filter fun x : α => (if P x true then true else false) = h x).card) +
    (univ.filter fun p : α × Bool => P p.1 p.2 = true).card =
    Fintype.card α + 2 * (univ.filter fun x : α => P x (h x) = true).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  have hcard : Fintype.card α = ∑ _x : α, (1 : ℕ) := by simp
  rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h x <;> cases P x false <;> cases P x true <;> decide

/-- Yao (1982) two-bit next-bit unpredictability of `(h₁, h₂)` for a one-way permutation `f`. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (h₁ h₂ : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime h₁ ∧ IsPolyTime h₂ ∧
    (∀ x : List Bool, (f x).length = x.length) ∧
    (∀ x y : List Bool, x.length = y.length → f x = f y → x = y) ∧
    (∀ P₁ : List Bool → Bool, IsPolyTime P₁ → ∃ N : ℕ, ∀ n ≥ N,
      8 * (univ.filter fun s : Fin n → Bool => P₁ (f (List.ofFn s)) = h₁ (List.ofFn s)).card <
        5 * 2 ^ n) ∧
    (∀ P₂ : List Bool → Bool, IsPolyTime P₂ → ∃ N : ℕ, ∀ n ≥ N,
      8 * (univ.filter fun s : Fin n → Bool =>
        P₂ (f (List.ofFn s) ++ [h₁ (List.ofFn s)]) = h₂ (List.ofFn s)).card < 5 * 2 ^ n)

/-- Polynomial-time closure of Yao's 1-bit and 2-bit randomized predictors built from a distinguisher `D`. -/
def H2 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D → ∀ b₁ b₂ : Bool,
    IsPolyTime (fun y : List Bool => if D (y ++ [b₁, b₂]) then b₁ else !b₁) ∧
    IsPolyTime (fun z : List Bool => if D (z ++ [b₂]) then b₂ else !b₂)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3.H1 := by
  rintro ⟨f, h₁, h₂, hf, hh₁, hh₂, hlen, hinj, hU1, hU2⟩ hPred
  refine ⟨f, h₁, h₂, hf, hh₁, hh₂, hlen, hinj, fun D hD m => ?_⟩
  obtain ⟨N1ff, h1ff⟩ := hU1 _ (hPred D hD false false).1
  obtain ⟨N1ft, h1ft⟩ := hU1 _ (hPred D hD false true).1
  obtain ⟨N1tf, h1tf⟩ := hU1 _ (hPred D hD true false).1
  obtain ⟨N1tt, h1tt⟩ := hU1 _ (hPred D hD true true).1
  obtain ⟨N2f, h2f⟩ := hU2 _ (hPred D hD false false).2
  obtain ⟨N2t, h2t⟩ := hU2 _ (hPred D hD false true).2
  let n := max m (max (max N1ff N1ft) (max (max N1tf N1tt) (max N2f N2t)))
  refine ⟨n, le_max_left _ _, ?_⟩
  have hb1ff := h1ff n (by omega)
  have hb1ft := h1ft n (by omega)
  have hb1tf := h1tf n (by omega)
  have hb1tt := h1tt n (by omega)
  have hb2f := h2f n (by omega)
  have hb2t := h2t n (by omega)
  -- Step 2: Yao identity for h₂ given (f(s), h₁(s))
  have hy2 := yao_bit_sum (Fin n → Bool) (fun s => h₂ (List.ofFn s))
    (fun s b₂ => D ((f (List.ofFn s) ++ [h₁ (List.ofFn s)]) ++ [b₂]))
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, List.append_assoc,
    List.singleton_append] at hy2
  simp only [List.append_assoc, List.singleton_append, Bool.not_false, Bool.not_true] at hb2f hb2t
  -- Step 1: Yao identity for h₁ given f(s), for each fixed b₂ ∈ {false, true}
  have hy1f := yao_bit_sum (Fin n → Bool) (fun s => h₁ (List.ofFn s))
    (fun s b₁ => D (f (List.ofFn s) ++ [b₁, false]))
  have hy1t := yao_bit_sum (Fin n → Bool) (fun s => h₁ (List.ofFn s))
    (fun s b₁ => D (f (List.ofFn s) ++ [b₁, true]))
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hy1f hy1t
  simp only [Bool.not_false, Bool.not_true] at hb1ff hb1ft hb1tf hb1tt
  -- Identify C₁ and C₀
  have hC1 :
      (univ.filter fun p : (Fin n → Bool) × Bool => D (f (List.ofFn p.1) ++ [h₁ (List.ofFn p.1), p.2]) = true).card =
      (univ.filter fun s : Fin n → Bool => D (f (List.ofFn s) ++ [h₁ (List.ofFn s), false]) = true).card +
      (univ.filter fun s : Fin n → Bool => D (f (List.ofFn s) ++ [h₁ (List.ofFn s), true]) = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    simp only [Fintype.sum_bool, ← Finset.card_filter, add_comm]
  have hC0 :
      (univ.filter fun p : (Fin n → Bool) × (Bool × Bool) =>
        D (f (List.ofFn p.1) ++ [p.2.1, p.2.2]) = true).card =
      (univ.filter fun p : (Fin n → Bool) × Bool => D (f (List.ofFn p.1) ++ [p.2, false]) = true).card +
      (univ.filter fun p : (Fin n → Bool) × Bool => D (f (List.ofFn p.1) ++ [p.2, true]) = true).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
    omega
  have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; norm_num; ring
  rw [hC0, hpow]
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3_H1_R2
