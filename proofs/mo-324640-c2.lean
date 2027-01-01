import OMAStatements.S_mo_324640_c2
open OMA.S_mo_324640_c2 MvPolynomial
noncomputable section
variable {K : Type} [Field K]

private lemma stepF (n : ℕ) (a : ℕ → K) :
    form (n+1) a = X 0 * form n a + X 1 * form n (shift a) := by
  simp only [form, contract, shift]
  rfl

private lemma diffF (n : ℕ) (a : ℕ → K) :
    pderiv 0 (form (n+1) a) = ((n : P K)+1) * form n a ∧
    pderiv 1 (form (n+1) a) = ((n : P K)+1) * form n (shift a) := by
  induction n generalizing a with
  | zero => simp [form, contract, shift, Derivation.leibniz, pderiv_X, smul_eq_mul]
  | succ n ih =>
    rw [stepF (n+1)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, (ih a).1,
      (ih a).2, (ih (shift a)).1, (ih (shift a)).2, Nat.cast_succ]
    rw [stepF n a, stepF n (shift a)]
    constructor <;> norm_num <;> ring

private lemma lin (n : ℕ) (b c : ℕ → P K) (u v : P K) :
    (contract n fun i => b i * u - c i * v) =
    contract n b * u - contract n c * v := by
  induction n generalizing b c with
  | zero => simp [contract]
  | succ n ih =>
    simp only [contract]
    unfold shift
    rw [ih b c, ih (fun i => b (i+1)) (fun i => c (i+1))]
    ring

private lemma expandM (n : ℕ) (a : ℕ → K) :
    minors n a = form n a * form n (shift (shift a)) - form n (shift a) ^ 2 := by
  have row (i : ℕ) : (contract n fun j => C (bracket a i (j+1))) =
      C (a i) * form n (shift (shift a)) - C (a (i+1)) * form n (shift a) := by
    simp only [bracket, map_sub, map_mul]
    rw [mul_comm (C (a i)), mul_comm (C (a (i+1))), form, form]
    simp only [shift]
    rw [← lin]
    simp only [mul_comm (C (a i)), mul_comm (C (a (i+1)))]
  simp only [minors, row, form, shift, pow_two]
  exact lin n (fun i => C (a i)) (fun i => C (a (i+1))) _ _

theorem OMA.solution : type_of% @OMA.S_mo_324640_c2.main := by
  intro K _ _ a
  constructor
  · intro n
    unfold hess
    rw [(diffF (n+1) a).1, (diffF (n+1) a).2, Nat.cast_succ]
    simp only [mul_add, add_mul, mul_one, map_add, Derivation.leibniz, smul_eq_mul,
      Derivation.map_natCast, Derivation.map_one_eq_zero, (diffF n a).1,
      (diffF n (shift a)).2, (diffF n (shift a)).1, expandM]
    ring
  · norm_num [minors, contract, shift, bracket, g, Fin.sum_univ_succ]
    ring
