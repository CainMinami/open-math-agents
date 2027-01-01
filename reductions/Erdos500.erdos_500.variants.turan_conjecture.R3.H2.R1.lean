import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R3

/-
Reduction Erdos500.erdos_500.variants.turan_conjecture.R3.H2.R1
of step Erdos500.erdos_500.variants.turan_conjecture.R3.H2 (Turán's tetrahedron conjecture)
Credit: @granaria

Strategy (Compensated Recursive Cubic + Strict Second-Order Negative Curvature):
Every K_4^(3)-free 3-graph G on Fin n with simplex weights w ∈ Δ_{n-1} induces a
K_4^(3)-free blowup in which Turán's 5/9 construction can be inserted recursively
inside every independent blowup class, yielding asymptotic density
  6 * P_G(w) + (5/9) * ∑ i, w_i^3 = (1/9) * S_G(w),
where S_G(w) := 54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3.
Thus Turán's conjecture π(K_4^(3)) ≤ 5/9 reduces to the ε-free, n-free, finite
polynomial inequality `S_G(w) ≤ 5` on globally optimal, strictly symmetric-chord-stable
maximizers w ∈ Δ_{n-1} (which encode both exact modified first-order stationarity and
quantitative strict negative Hessian definiteness v^T M v < -(5/9) ∑ w_i v_i^2,
hence quantitative pair coverage M_{ij} > (5/18)(w_i + w_j)).

- H1 (Selection Theorem): Every finite 3-graph G and feasible simplex point u
  admits a globally optimal, strictly symmetric-chord-stable weighting w ∈ Δ_{n-1}.
- H2 (Residual Finite Compensated-Cubic Bound): Every K_4^(3)-free 3-graph G
  satisfies S_G(w) ≤ 5 at every globally optimal, strictly symmetric-chord-stable w.
- main: Unconditionally derives `54 * G.card ≤ 5 * n^3` via the uniform weighting
  and deduces the finite-witness bound `R3.H2`.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1

open Finset

private theorem compareChoose (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) (hn : 6 ≤ n) (hb : 5 / ε < (n : ℝ)) :
    5 * (n : ℝ) ^ 3 ≤ 54 * ((5 / 9 + ε) * (n.choose 3 : ℝ)) := by
  have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ] at hd
  have hc : ((n : ℝ) - 2) * (((n : ℝ) - 1) * n) = 6 * (n.choose 3 : ℝ) := by
    have hh := congrArg (fun t : ℕ => (t : ℝ)) hd
    push_cast [
      Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at hh
    exact hh
  have hbig := (div_lt_iff₀ hε).mp hb
  have ha : 0 ≤ (n : ℝ) * ((n : ℝ) - 6) :=
    mul_nonneg (by positivity) (by linarith)
  have hp : 0 ≤ ε * (n : ℝ) * (((n : ℝ) - 2) * ((n : ℝ) - 1) - (n : ℝ) ^ 2 / 2) :=
    mul_nonneg (by positivity) (by nlinarith)
  nlinarith [
    mul_pos (sub_pos.mpr hbig) (show 0 < (n : ℝ) ^ 2 by positivity),
    congrArg (fun t : ℝ => ε * t) hc]

def H1 : Prop :=
  ∀ n : ℕ, ∀ G : Finset (Finset (Fin n)),
    ∀ u ∈ stdSimplex ℝ (Fin n),
    ∃ w ∈ stdSimplex ℝ (Fin n),
      (∀ x ∈ stdSimplex ℝ (Fin n),
        54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3 ≤
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) ∧
      ∀ x ∈ stdSimplex ℝ (Fin n), ∀ y ∈ stdSimplex ℝ (Fin n),
        (∀ i, x i + y i = 2 * w i) → x ≠ y →
        (54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3) +
        (54 * (∑ e ∈ G, ∏ i ∈ e, y i) + 5 * ∑ i, y i ^ 3) <
        2 * (54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3)

def H2 : Prop :=
  ∀ n : ℕ, ∀ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card = 3) →
    ¬ G.ContainsCompleteHypergraph 3 4 →
    ∀ w ∈ stdSimplex ℝ (Fin n),
      (∀ x ∈ stdSimplex ℝ (Fin n),
        54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3 ≤
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) →
      (∀ x ∈ stdSimplex ℝ (Fin n), ∀ y ∈ stdSimplex ℝ (Fin n),
        (∀ i, x i + y i = 2 * w i) → x ≠ y →
        (54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3) +
        (54 * (∑ e ∈ G, ∏ i ∈ e, y i) + 5 * ∑ i, y i ^ 3) <
        2 * (54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3)) →
      54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3 ≤ 5

theorem main : H1 → H2 →
    OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3.H2 := by
  classical
  intro h1 h2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (5 / ε)
  let n := k + 6
  have hn : 6 ≤ n := by omega
  have hb : 5 / ε < (n : ℝ) :=
    hk.trans_le (by exact_mod_cast (show k ≤ n by omega))
  refine ⟨n, by omega, ?_⟩
  let A :=
    ((univ : Finset (Fin n)).powersetCard 3).powerset.filter
      (fun G => ¬ G.ContainsCompleteHypergraph 3 4)
  have he : Hypergraph.cliqueExtremalNumber n 3 4 = A.sup Finset.card := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    congr 1
    ext G
    simp [A]
  rw [he]
  by_cases ha : A.Nonempty
  · obtain ⟨G, hg, heq⟩ := exists_mem_eq_sup A ha Finset.card
    rw [heq]
    obtain ⟨hs, hf⟩ := mem_filter.mp hg
    have hu : ∀ e ∈ G, e.card = 3 :=
      fun e he' => (mem_powersetCard.mp (mem_powerset.mp hs he')).2
    have hfin : 54 * (G.card : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      let u := fun _ : Fin n => (n : ℝ)⁻¹
      have hsu : u ∈ stdSimplex ℝ (Fin n) := by
        refine ⟨fun _ => inv_nonneg.mpr hn'.le, ?_⟩
        simp [u, hn'.ne']
      obtain ⟨w, hw, htop, hcurv⟩ := h1 n G u hsu
      have h := (htop u hsu).trans (h2 n G hu hf w hw htop hcurv)
      have hsum : (∑ e ∈ G, ∏ i ∈ e, u i) = (G.card : ℝ) / (n : ℝ) ^ 3 := by
        calc
          _ = ∑ _e ∈ G, ((n : ℝ)⁻¹) ^ 3 := by
            apply sum_congr rfl
            intro e hmem
            simp [u, hu e hmem]
          _ = _ := by simp [div_eq_mul_inv]
      rw [hsum, ← mul_div_assoc] at h
      have hp : 0 ≤ ∑ i, u i ^ 3 :=
        sum_nonneg fun i _ => pow_nonneg (hsu.1 i) _
      exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 3)).mp (by linarith)
    exact le_of_mul_le_mul_left
      (hfin.trans (compareChoose ε hε n hn hb)) (by norm_num)
  · rw [not_nonempty_iff_eq_empty.mp ha, sup_empty]
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    positivity

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1
