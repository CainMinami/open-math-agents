import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1

/-
Reduction Erdos500.erdos_500.variants.turan_conjecture.R3.H2.R1.H2.R1
Credit: @granaria

Compensated KKT, Strict Negative-Definite Hessian, and Quantitative 2-Covering Reduction:
Replaces the global simplex-optimization and symmetric-chord hypotheses of R3.H2.R1.H2
by their exact finite algebraic consequences on a 3-uniform hypergraph G and weight w ∈ Δ_{n-1}:
  (1) First-order KKT compensated link-degree stationarity:
        18 * d_w(i) + 5 * w_i^2 ≤ F(w) for all i, with equality whenever w_i > 0;
  (2) Second-order strict negative definiteness of the compensated Hessian on all nonzero
      zero-sum directions v supported on supp(w);
  (3) Quantitative pair-codegree lower bound (strict 2-covering on supp(w)):
        5 * (w_p + w_q) < 18 * c_w(p, q) for all distinct p, q with w_p > 0 and w_q > 0.

H1 proves unconditionally (by pure polynomial algebra, no calculus) that every stable global
maximizer w satisfies (1)–(3).
H2 asks to deduce F(w) ≤ 5 for any K_4^(3)-free 3-graph G and simplex weight w satisfying (1)–(3).
-/

open Finset

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, ∀ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card = 3) →
    ∀ w ∈ stdSimplex ℝ (Fin n),
      (∀ x ∈ stdSimplex ℝ (Fin n),
        54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3 ≤
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) →
      (∀ x ∈ stdSimplex ℝ (Fin n), ∀ y ∈ stdSimplex ℝ (Fin n),
        (∀ i, x i + y i = 2 * w i) → x ≠ y →
        (54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3) +
        (54 * (∑ e ∈ G, ∏ i ∈ e, y i) + 5 * ∑ i, y i ^ 3) <
        2 * (54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3)) →
      (∀ j : Fin n,
        18 * (∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b) + 5 * w j ^ 2 ≤
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) ∧
      (∀ j : Fin n, 0 < w j →
        18 * (∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b) + 5 * w j ^ 2 =
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) ∧
      (∀ v : Fin n → ℝ, (∑ i, v i = 0) → (∀ i, w i = 0 → v i = 0) → v ≠ 0 →
        18 * (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b) + 5 * ∑ i, w i * v i ^ 2 < 0) ∧
      (∀ p q : Fin n, p ≠ q → 0 < w p → 0 < w q →
        5 * (w p + w q) <
        18 * ∑ e ∈ G.filter (fun e => p ∈ e ∧ q ∈ e), ∏ c ∈ (e.erase p).erase q, w c)

def H2 : Prop :=
  ∀ n : ℕ, ∀ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card = 3) →
    ¬ G.ContainsCompleteHypergraph 3 4 →
    ∀ w ∈ stdSimplex ℝ (Fin n),
      (∀ j : Fin n,
        18 * (∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b) + 5 * w j ^ 2 ≤
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) →
      (∀ j : Fin n, 0 < w j →
        18 * (∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b) + 5 * w j ^ 2 =
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) →
      (∀ v : Fin n → ℝ, (∑ i, v i = 0) → (∀ i, w i = 0 → v i = 0) → v ≠ 0 →
        18 * (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b) + 5 * ∑ i, w i * v i ^ 2 < 0) →
      (∀ p q : Fin n, p ≠ q → 0 < w p → 0 < w q →
        5 * (w p + w q) <
        18 * ∑ e ∈ G.filter (fun e => p ∈ e ∧ q ∈ e), ∏ c ∈ (e.erase p).erase q, w c) →
      54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3 ≤ 5

theorem main : H1 → H2 →
    OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1.H2 := by
  intro h1 h2 n G h3 hfree w hw hmax hstab
  obtain ⟨hle, heq, hhess, hcov⟩ := h1 n G h3 w hw hmax hstab
  exact h2 n G h3 hfree w hw hle heq hhess hcov

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1
