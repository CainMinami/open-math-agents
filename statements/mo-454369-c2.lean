-- corrects: mo-454369
import Mathlib

/-!
Ratio of theta functions as roots of polynomials, https://mathoverflow.net/questions/454369
Credit: @pankajarm
Partial answer. With theta_2, theta_3, theta_4 the series of the question and q_n = exp(-pi sqrt n), this proves:
(1) Jacobi's identity theta_3(q)^4 = theta_2(q)^4 + theta_4(q)^4 for 0 < q < 1, which ties the three columns together;
(2) the step from row n to row 4n: if s = theta_4(q_n)/theta_3(q_n) then (theta_4(q_4n)/theta_3(q_4n))^2 = 2s/(1+s^2);
(3) the complete rows n = 1 and n = 4 of the table: the ratios are roots of the listed P_n, Q_n and R_n.
Left open here: irreducibility of the listed polynomials, the other rows, and where else the polynomials occur.
The identities used are classical (Jacobi, Landen).
-/

namespace OMA.S_mo_454369_c2

/-- theta_2(q) = sum over all integers n of q^((n+1/2)^2), for a real nome q. -/
noncomputable def theta2 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (((n : ℝ) + 1 / 2) ^ 2)

/-- theta_3(q) = sum over all integers n of q^(n^2). -/
noncomputable def theta3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ ((n : ℝ) ^ 2)

/-- theta_4(q) = sum over all integers n of (-1)^n q^(n^2). -/
noncomputable def theta4 (q : ℝ) : ℝ := ∑' n : ℤ, (-1 : ℝ) ^ n * q ^ ((n : ℝ) ^ 2)

/-- The nome q_n = exp(-pi sqrt n). -/
noncomputable def nome (n : ℕ) : ℝ := Real.exp (-Real.pi * Real.sqrt n)

/-- The argument of P_n in the table. -/
noncomputable def ratioP (n : ℕ) : ℝ := theta3 (nome n) / theta2 (nome n)

/-- The argument of Q_n in the table. -/
noncomputable def ratioQ (n : ℕ) : ℝ := theta4 (nome n) / theta2 (nome n)

/-- The argument of R_n in the table. -/
noncomputable def ratioR (n : ℕ) : ℝ := theta4 (nome n) / theta3 (nome n)

theorem main :
    (∀ q : ℝ, 0 < q → q < 1 → theta3 q ^ 4 = theta2 q ^ 4 + theta4 q ^ 4) ∧
    (∀ n : ℕ, 0 < n → ratioR (4 * n) ^ 2 = 2 * ratioR n / (1 + ratioR n ^ 2)) ∧
    (ratioP 1 ^ 4 - 2 = 0 ∧ ratioQ 1 - 1 = 0 ∧ 2 * ratioR 1 ^ 4 - 1 = 0) ∧
    (ratioP 4 ^ 2 - 2 * ratioP 4 - 1 = 0 ∧
      ratioQ 4 ^ 8 - 32 * ratioQ 4 ^ 4 - 32 = 0 ∧
      ratioR 4 ^ 8 + 32 * ratioR 4 ^ 4 - 32 = 0) := by sorry

end OMA.S_mo_454369_c2
