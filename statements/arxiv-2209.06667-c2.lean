-- corrects: arxiv-2209.06667
import Mathlib

/-!
The potential roles of transacylation in intracellular lipolysis and related QSSA approximations,
https://arxiv.org/abs/2209.06667 (J. Elias, K. Fellner, P. Hofer, M. Oberer, R. Schreiber, R. Zechner)
Question: is DG transacylation by ATGL "a coincidental byproduct of ATGL-mediated lipolysis" or is it
"physiologically relevant"? The paper studies it in a kinetic model, mostly by asymptotics and simulation.

Partial answer, inside the paper's rescaled model (2.2) only, at a fixed substrate level: let m > 0 be the
rate of TG hydrolysis, V > 0 the maximal rate of DG hydrolysis, κ ≥ 0 the strength of transacylation, and
call q ≥ 0 a steady DG level when m = V (q/(1+q) + 2κq²) (the quasi-steady state q' = 0). The products MG and
FA are formed at the rates V (q/(1+q) + κq²) and m + V q/(1+q). `main` compares the
steady rates with and without transacylation, separately for m < V and m > V:
(1) for κ > 0 there is exactly one steady DG level; for κ = 0 there is one if and only if m < V;
(2) if m < V, both steady production rates strictly decrease in κ, and for κ > 0 the MG rate lies strictly
    between m/2 and m, m being its value at κ = 0 (so the loss is always less than one half);
(3) if m > V, then for all sufficiently small κ > 0 the steady MG rate is larger than V, while without
    transacylation the MG rate is smaller than V at every DG level whatsoever. For m > V only small κ and only
    the MG rate are treated: for large κ the steady MG rate can be below V, and the FA rate is not compared.
The paper describes both effects (competition and "failsafe mechanism") by simulation in its Section 3
and informally in its Section 6; we did not check whether this exact comparison is in the literature.
Open here: the time-dependent system (TG varies in time), the error of the quasi-steady-state approximation,
and the biological question itself, which no theorem about a model can settle.
The parent statement was only a bound q ≤ 1/2 from a lemma and did not compare with and without transacylation.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2209_06667_c2

/-- `q` is a steady DG level (`q' = 0` in (2.2)) for TG hydrolysis rate `m`. -/
def Steady (V κ m q : ℝ) : Prop := 0 ≤ q ∧ m = V * (q / (1 + q) + 2 * κ * q ^ 2)

/-- MG production rate at DG level `q`. -/
noncomputable def rateMG (V κ q : ℝ) : ℝ := V * (q / (1 + q) + κ * q ^ 2)

/-- FA production rate at DG level `q`. -/
noncomputable def rateFA (V m q : ℝ) : ℝ := m + V * (q / (1 + q))

theorem main : ∀ V m : ℝ, 0 < V → 0 < m →
    ((∀ κ, 0 < κ → ∃! q, Steady V κ m q) ∧ ((∃ q, Steady V 0 m q) ↔ m < V)) ∧
    (m < V →
      (∀ κ κ' q q', 0 ≤ κ → κ < κ' → Steady V κ m q → Steady V κ' m q' →
        rateMG V κ' q' < rateMG V κ q ∧ rateFA V m q' < rateFA V m q) ∧
      (∀ q, Steady V 0 m q → rateMG V 0 q = m) ∧
      (∀ κ q, 0 < κ → Steady V κ m q → m / 2 < rateMG V κ q ∧ rateMG V κ q < m)) ∧
    (V < m →
      (∃ κ₀, 0 < κ₀ ∧ ∀ κ q, 0 < κ → κ < κ₀ → Steady V κ m q → V < rateMG V κ q) ∧
      (∀ q, 0 ≤ q → rateMG V 0 q < V)) := by sorry

end OMA.S_arxiv_2209_06667_c2
