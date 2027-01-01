import OMAStatements.S_oeis_a160999

/-!
OEIS A160999 (R. J. Mathar, Jun 01 2009): Row sums of A027052.
Conjecture: (-n+2)*a(n) +(6*n-11)*a(n-1) +(-7*n+1)*a(n-2) +2*(-4*n+27)*a(n-3) +(5*n-28)*a(n-4) +(2*n-3)*a(n-5) +3*(n-5)*a(n-6)=0.

Proof (kernel method). With u(n, d) = T(n, 2n - d), the row polynomials E_n(y) = sum_d u(n, d) y^d
satisfy y E_n = (1 + y + y^2) E_(n-1) - (1 + u(n-1, 1) y + y^(2n) - y^(2n+1)) for n >= 2
(`row_poly`). At the kernel root y = X M, M the Motzkin series, the left side cancels after
telescoping (`telescope`, `kernel`), which gives the first diagonal F_1 = sum_n u(n, 1) X^n as R F_1
= P_1 + Q_1 M with R = (1 - X)(1 - 3X - X^2 - X^3) (`hF1`). 
Evaluating the row recursion at y = 1 gives the generating function G
in terms of M. Completing the square in the Motzkin equation then gives
a first-order differential equation for G.
-/

namespace MotzkinRows
open OMA.S_oeis_a160999 Finset PowerSeries

def mz : ℕ → ℚ
  | 0 => 1
  | n + 1 => mz n + ∑ k : Fin n, mz k * mz (n - 1 - k)

/-- The Motzkin series M = 1 + X M + X^2 M^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk mz

lemma M_quad : M = 1 + X * M + X ^ 2 * M ^ 2 := by
  ext n
  rcases n with _ | _ | m
  · simp [M, mz]
  · simp [M, mz, coeff_X_pow_mul', coeff_one]
  · have h1 : coeff (m + 1 + 1) (X * M) = mz (m + 1) := by
      rw [coeff_succ_X_mul]
      simp [M]
    have h2 : coeff (m + 1 + 1) (X ^ 2 * M ^ 2) = ∑ p ∈ antidiagonal m, mz p.1 * mz p.2 := by
      rw [coeff_X_pow_mul', if_pos (by omega), show m + 1 + 1 - 2 = m by omega, pow_two, coeff_mul]
      simp [M]
    rw [map_add, map_add, h1, h2, coeff_one, if_neg (by omega), zero_add]
    simp only [M, coeff_mk]
    rw [mz, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
    simp

lemma M_const : constantCoeff M = 1 := by
  simp [M, ← coeff_zero_eq_constantCoeff_apply, mz]

lemma M_ne_zero : M ≠ 0 := by
  intro h
  have := M_const
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The coefficients of A * B up to K only see those of B up to K. -/
lemma coeff_mul_low (A B : ℚ⟦X⟧) (K : ℕ) (h : ∀ j ≤ K, coeff j B = 0) : coeff K (A * B) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.2 (by omega), mul_zero]

lemma coeff_X_pow_mul_low (W : ℚ⟦X⟧) (K : ℕ) : coeff K (X ^ (K + 1) * W) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

/-- Telescoping X M E(m+2) = M E(m+1) - c(m). -/
lemma telescope (E c : ℕ → ℚ⟦X⟧) (h : ∀ m, X * M * E (m + 2) = M * E (m + 1) - c m) (N : ℕ) :
    X * M * E 1 = ∑ m ∈ range N, X ^ (m + 1) * c m + X ^ (N + 1) * (M * E (N + 1)) := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, pow_one]
    ring
  | succ N ih =>
    rw [ih, sum_range_succ]
    linear_combination (-X ^ (N + 1)) * h N

lemma ne_zero_of_constantCoeff {G : ℚ⟦X⟧} (h : constantCoeff G ≠ 0) : G ≠ 0 := by
  intro hG
  rw [hG, map_zero] at h
  exact h rfl

lemma T_one (n k : ℕ) (h1 : k ≤ 2 * n) (h2 : k = 0 ∨ k = 2 ∨ k = 2 * n) : T n k = 1 := by
  cases n with
  | zero => simp only [T]; rw [if_pos (by omega)]
  | succ n => rw [T, if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma T_zero_one (n : ℕ) (hn : 1 ≤ n) : T n 1 = 0 := by
  cases n with
  | zero => omega
  | succ n => rw [T, if_neg (by omega), if_pos rfl]

lemma T_rec (n k : ℕ) (h1 : 3 ≤ k) (h2 : k < 2 * (n + 1)) :
    T (n + 1) k = T n (k - 3) + T n (k - 2) + T n (k - 1) := by
  rw [T, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- u(n, d) = T(n, 2n - d): the d-th diagonal from the right edge (0 for d > 2n). -/
def u (n d : ℕ) : ℕ := if d ≤ 2 * n then T n (2 * n - d) else 0

lemma u_big (n d : ℕ) (h : 2 * n < d) : u n d = 0 := by
  rw [u, if_neg (by omega)]

lemma u_eqT (n d : ℕ) (h : d ≤ 2 * n) : u n d = T n (2 * n - d) := by
  rw [u, if_pos h]

lemma u_zero (n : ℕ) : u n 0 = 1 := by
  rw [u_eqT n 0 (by omega)]
  exact T_one n _ (by omega) (Or.inr (Or.inr (by omega)))

lemma u_rec (n d : ℕ) (h1 : 1 ≤ d) (h2 : d + 1 ≤ 2 * n) :
    u (n + 1) d = u n (d - 1) + u n d + u n (d + 1) := by
  rw [u, if_pos (by omega), T_rec n _ (by omega) (by omega), u, u, u, if_pos (by omega),
    if_pos (by omega), if_pos (by omega), show 2 * (n + 1) - d - 3 = 2 * n - (d + 1) by omega,
    show 2 * (n + 1) - d - 2 = 2 * n - d by omega, show 2 * (n + 1) - d - 1 = 2 * n - (d - 1) by omega]
  ring

/-- The row polynomial sum_d u(n, d) y^d. -/
noncomputable def rowP (n : ℕ) : Polynomial ℚ :=
  ∑ d ∈ range (2 * n + 1), Polynomial.C (u n d : ℚ) * Polynomial.X ^ d

lemma coeff_rowP (n e : ℕ) : (rowP n).coeff e = (u n e : ℚ) := by
  unfold rowP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [u_big n e (by omega)]
    simp

/-- The row recursion as a polynomial identity. -/
lemma row_poly (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.X ^ 1 * rowP (n + 1) + (1 + Polynomial.C (u n 1 : ℚ) * Polynomial.X ^ 1 +
      Polynomial.X ^ (2 * n + 2) - Polynomial.X ^ (2 * n + 3)) =
      rowP n + Polynomial.X ^ 1 * rowP n + Polynomial.X ^ 2 * rowP n := by
  ext e
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', coeff_rowP]
  have lo (m d : ℕ) (hd : d ≤ 2*m) (h : 2*m-d = 0 ∨ 2*m-d = 2) : u m d = 1 := by
    rw [u_eqT _ _ hd,T_one _ _ (by omega) (by omega)]
  have lo' (m d : ℕ) (hm : 1 ≤ m) (h : 2*m = d+1) : u m d = 0 := by
    rw [u_eqT _ _ (by omega),show 2*m-d=1 by omega,T_zero_one _ hm]
  rcases (show e = 0 ∨ e = 1 ∨ (2 ≤ e ∧ e ≤ 2 * n) ∨ e = 2 * n + 1 ∨ e = 2 * n + 2 ∨
      e = 2 * n + 3 ∨ 2 * n + 3 < e by omega) with h | h | h | h | h | h | h
  · subst h
    simp [u_zero]
  · subst h
    simp [u_zero, show n ≠ 0 by omega]
    ring
  · simp (disch := omega) only [if_pos,if_neg]
    rw [u_rec n (e-1) (by omega) (by omega),show e-1-1=e-2 by omega,show e-1+1=e by omega]
    push_cast
    ring
  all_goals
    simp (disch := omega) only [if_pos,if_neg,u_big,lo,lo']
    norm_num

/-- The row polynomial at the kernel root X M. -/
noncomputable def E (n : ℕ) : ℚ⟦X⟧ := Polynomial.aeval (X * M) (rowP n)

lemma XM_eq : X * M = X * (1 + X * M + (X * M) ^ 2) := by
  linear_combination X * M_quad

/-- The row recursion at the kernel root. -/
lemma row_ps (m : ℕ) : X * M * E (m + 2) = M * E (m + 1) -
    (1 + (u (m + 1) 1 : ℚ⟦X⟧) * (X * M) + (X * M) ^ (2 * m + 4) - (X * M) ^ (2 * m + 5)) := by
  have h := congrArg (Polynomial.aeval (X * M)) (row_poly (m + 1) (by omega))
  simp only [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, map_natCast] at h
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring, show 2 * (m + 1) + 3 = 2 * m + 5 by ring] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  unfold E
  linear_combination X * h - Polynomial.aeval (X * M) (rowP (m + 1)) * XM_eq

/-- The diagonal series F_d = sum_n u(n, d) X^n. -/
noncomputable def F (d : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (u n d : ℚ)

lemma E_one : E 1 = 1 + (X * M) ^ 2 := by
  have h0 : u 1 0 = 1 := by decide +kernel
  have h1 : u 1 1 = 0 := by decide +kernel
  have h2 : u 1 2 = 1 := by decide +kernel
  unfold E rowP
  simp only [show 2 * 1 + 1 = 3 by rfl, sum_range_succ, range_zero, sum_empty, zero_add, h0, h1, h2]
  simp only [map_add, map_pow, Polynomial.aeval_X, Nat.cast_one,
    Nat.cast_zero, map_one, map_zero, pow_zero, one_mul, zero_mul, add_zero, pow_one]

lemma geom1 (N : ℕ) : (1 - X) * ∑ m ∈ range N, (X : ℚ⟦X⟧) ^ (m + 1) = X - X ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

lemma geom3 (N : ℕ) : (1 - X * (X * M) ^ 2) *
    ∑ m ∈ range N, X ^ (m + 1) * ((X * M) ^ (2 * m + 4) - (X * M) ^ (2 * m + 5)) =
      X * ((X * M) ^ 4 - (X * M) ^ 5) -
        X ^ (N + 1) * ((X * M) ^ (2 * N + 4) - (X * M) ^ (2 * N + 5)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

lemma low1 (N j : ℕ) (hj : j ≤ N) :
    coeff j (∑ m ∈ range N, X ^ (m + 1) * ((u (m + 1) 1 : ℕ) : ℚ⟦X⟧)) = coeff j (F 1) := by
  rw [map_sum]
  simp only [F, coeff_mk]
  rcases j with _ | j
  · rw [sum_eq_zero (fun m _ => by rw [coeff_X_pow_mul', if_neg (by omega)])]
    rw [u_big 0 1 (by omega)]
    simp
  · rw [sum_eq_single j]
    · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← map_natCast C, coeff_zero_C]
    · intro m _ hm
      rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [← map_natCast C, coeff_C, if_neg (by omega)]
      · rfl
    · intro h
      rw [mem_range] at h
      omega

/-- The kernel identity: the boundary terms of the row recursion, summed. -/
lemma kernel : (1 - X) * (1 - X * (X * M) ^ 2) * (X * M * (1 + (X * M) ^ 2)) =
    (1 - X * (X * M) ^ 2) * X + (1 - X) * (1 - X * (X * M) ^ 2) * (X * M) * F 1 +
      (1 - X) * X * ((X * M) ^ 4 - (X * M) ^ 5) := by
  ext K
  have ht := telescope E (fun m => 1 + (u (m + 1) 1 : ℚ⟦X⟧) * (X * M) + (X * M) ^ (2 * m + 4) -
    (X * M) ^ (2 * m + 5)) row_ps K
  rw [E_one] at ht
  have hs : ∑ m ∈ range K, X ^ (m + 1) * (1 + (u (m + 1) 1 : ℚ⟦X⟧) * (X * M) +
      (X * M) ^ (2 * m + 4) - (X * M) ^ (2 * m + 5)) =
      ∑ m ∈ range K, (X : ℚ⟦X⟧) ^ (m + 1) +
        X * M * ∑ m ∈ range K, X ^ (m + 1) * ((u (m + 1) 1 : ℕ) : ℚ⟦X⟧) +
        ∑ m ∈ range K, X ^ (m + 1) * ((X * M) ^ (2 * m + 4) - (X * M) ^ (2 * m + 5)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun m _ => ?_)
    ring
  have hd : (1 - X) * (1 - X * (X * M) ^ 2) * (X * M * (1 + (X * M) ^ 2)) -
      ((1 - X * (X * M) ^ 2) * X + (1 - X) * (1 - X * (X * M) ^ 2) * (X * M) * F 1 +
        (1 - X) * X * ((X * M) ^ 4 - (X * M) ^ 5)) =
      (1 - X) * (1 - X * (X * M) ^ 2) * (X * M) *
          (∑ m ∈ range K, X ^ (m + 1) * ((u (m + 1) 1 : ℕ) : ℚ⟦X⟧) - F 1) +
        X ^ (K + 1) * (-(1 - X * (X * M) ^ 2) -
          (1 - X) * ((X * M) ^ (2 * K + 4) - (X * M) ^ (2 * K + 5)) +
          (1 - X) * (1 - X * (X * M) ^ 2) * (M * E (K + 1))) := by
    linear_combination (1 - X) * (1 - X * (X * M) ^ 2) * ht + (1 - X) * (1 - X * (X * M) ^ 2) * hs +
      (1 - X * (X * M) ^ 2) * geom1 K + (1 - X) * geom3 K
  have h0 : coeff K ((1 - X) * (1 - X * (X * M) ^ 2) * (X * M * (1 + (X * M) ^ 2)) -
      ((1 - X * (X * M) ^ 2) * X + (1 - X) * (1 - X * (X * M) ^ 2) * (X * M) * F 1 +
        (1 - X) * X * ((X * M) ^ 4 - (X * M) ^ 5))) = 0 := by
    rw [hd, map_add, coeff_X_pow_mul_low, add_zero]
    apply coeff_mul_low
    intro j hj
    rw [map_sub, low1 K j hj, sub_self]
  rwa [map_sub, sub_eq_zero] at h0

/-! ### The diagonals -/

/-- The first diagonal from the kernel identity: R F_1 = P_1 + Q_1 M. -/
lemma hF1 : (1 - 4 * X + 2 * X ^ 2 + X ^ 4) * F 1 = (2 * X ^ 2 - 2 * X ^ 3) + (-2 * X ^ 3 - 2 * X ^ 4) * M := by
  have hk := kernel
  have hA : (1 - X) * (1 - X * (X * M) ^ 2) * X * M ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) X_ne_zero) M_ne_zero
    · apply ne_zero_of_constantCoeff
      simp
    · apply ne_zero_of_constantCoeff
      simp
  apply mul_left_cancel₀ hA
  linear_combination (-(1 - 4 * X + 2 * X ^ 2 + X ^ 4)) * hk + ((X - 4 * X ^ 2 + 2 * X ^ 3 + X ^ 5) + (2 * X ^ 3 - 4 * X ^ 4 + 2 * X ^ 5) * M + (X ^ 3 - 5 * X ^ 4 + 8 * X ^ 5 - 2 * X ^ 6 - X ^ 7 - X ^ 8) * M ^ 2) * M_quad

/-- The row sums as a series. -/
noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

lemma a_eq (n : ℕ) : (a n : ℚ) = (rowP n).eval 1 := by
  unfold a rowP
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]
  push_cast
  rw [← sum_range_reflect]
  refine sum_congr rfl (fun d hd => ?_)
  rw [mem_range] at hd
  rw [u_eqT n d (by omega), show 2 * n + 1 - 1 - d = 2 * n - d by omega]

/-- The row recursion at y = 1. -/
lemma rowsum (n : ℕ) (hn : 1 ≤ n) : (a (n + 1) : ℚ) = 3 * a n - 1 - u n 1 := by
  have h := congrArg (Polynomial.eval 1) (row_poly n hn)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, one_pow, one_mul, mul_one] at h
  rw [a_eq, a_eq]
  linarith

lemma G_eq : (1 - X) * ((1 - 3 * X) * G + X * F 1) = 1 - 2 * X := by
  have a0 : a 0 = 1 := by decide +kernel
  have a1 : a 1 = 2 := by decide +kernel
  have u01 : u 0 1 = 0 := by decide +kernel
  have e3 : (C (3 : ℚ) : ℚ⟦X⟧) = 3 := map_ofNat C 3
  have hH : (1 - 3 * X) * G + X * F 1 = PowerSeries.mk (fun n => if n = 0 then (1 : ℚ) else -1) := by
    rw [show (1 - 3 * X) * G + X * F 1 = G - X * (C (3 : ℚ) * G - F 1) by rw [e3]; ring]
    ext n
    rcases n with _ | n
    · simp [G, a0]
    · rw [map_sub, coeff_succ_X_mul, map_sub, coeff_C_mul]
      simp only [G, F, coeff_mk, if_neg (Nat.succ_ne_zero n)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [a0, a1, u01]
        norm_num
      · rw [rowsum n hn]
        ring
  have e2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat C 2
  rw [hH, ← e2]
  ext n
  rcases n with _ | _ | n
  · simp
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, map_sub, coeff_C_mul, coeff_one, coeff_X]
    simp
    norm_num
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, map_sub, coeff_C_mul, coeff_one, coeff_X]
    simp

lemma hG : (1 - 7 * X + 14 * X ^ 2 - 6 * X ^ 3 + X ^ 4 - 3 * X ^ 5) * G = (1 - 5 * X + 5 * X ^ 2 - X ^ 3 + 4 * X ^ 4) + (2 * X ^ 4 + 2 * X ^ 5) * M := by
  linear_combination (1 - 3 * X - X ^ 2 - X ^ 3) * G_eq + (-X) * hF1


-- Separate the square-root term of the generating function.
private theorem ode :
    (-1+6*X-7*X^2-8*X^3+5*X^4+2*X^5+3*X^6)*(X*d⁄dX ℚ G) +
    (2-5*X-13*X^2+30*X^3-8*X^4+7*X^5+3*X^6)*G = 2-3*X-11*X^2+13*X^3-5*X^4 := by
  let B := 1-X-2*X^2*M
  let Q : ℚ⟦X⟧ := 1-2*X-3*X^2
  have sq : B^2 = Q := by
    unfold B Q
    linear_combination -4*X^2*M_quad
  let W := (1-5*X+6*X^2-X^3+3*X^4) - (1-7*X+14*X^2-6*X^3+X^4-3*X^5)*G
  have factor : W = X^2*(1+X)*B := by
    unfold W B
    linear_combination -hG
  have d : X*Q*d⁄dX ℚ W = (2*Q-6*X^2)*W := by
    have h : 2*Q*d⁄dX ℚ B = d⁄dX ℚ Q * B := by rw [← sq]; simp; ring
    rw [factor]
    simp [Q, ← map_ofNat C] at h ⊢
    simp only [map_ofNat] at h ⊢
    apply mul_left_cancel₀ (a := (2 : ℚ⟦X⟧)) (by simp [← map_ofNat C])
    linear_combination X^3*(1+X)*h
  simp [Q, W, ← map_ofNat C] at d
  simp only [map_ofNat] at d
  apply mul_left_cancel₀ (a := (1-3*X : ℚ⟦X⟧)) (ne_zero_of_constantCoeff (by simp))
  linear_combination d

theorem answer : type_of% @OMA.S_oeis_a160999.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have step (i : ℕ) : coeff i (X*d⁄dX ℚ G) = i*coeff i G := by
    cases i <;> simp [coeff_derivative,mul_comm]
  have h := congrArg (coeff (m+6)) ode
  simp [← map_ofNat C,add_mul,sub_mul,mul_assoc,pow_succ,step,coeff_X] at h
  simp [G] at h
  qify
  simp
  linear_combination h

end MotzkinRows

theorem OMA.solution : type_of% @OMA.S_oeis_a160999.main := MotzkinRows.answer
