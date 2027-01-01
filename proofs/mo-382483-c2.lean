import OMAStatements.S_mo_382483_c2
import Mathlib

/-!
Refutation of both claims of the completing edition of MathOverflow 382483.

The Dirichlet-form part is the parent's disproof on main (@xor2k, PR #93128), kept unchanged as
`parent_refuted`. Its chain: states 0, 1, 2; rates R(0,1) = R(2,1) = 1, R(1,0) = R(1,2) = 200;
pi = (200, 1, 200)/401; with x = e^{-t}, y = e^{-401 t},
  p_t = pi * (1 - 9609 x/10000 + 9 y/10000, 1 - 9 y/25, 1 + 9609 x/10000 + 9 y/10000).

New: the same chain and initial law refute monotonicity of the entropy production. Along an
edge of weight pi(x) R(x,y) = 200/401 the two terms of E(f) combine to
(200/401) (f(x) - f(y)) (log f(x) - log f(y)), so
  E(f_t) = (200/401) ((f1 - f0) (log f1 - log f0) + (f2 - f1) (log f2 - log f1)).
At t = 0 (f = (1/25, 16/25, 19618/10000)) this is at most 1.59, and at t = log(100/99) it is at
least 1.72, using only log 2 bounds and log u ≤ u - 1, 1 - 1/u ≤ log u.
-/

namespace OMA.P_mo_382483_c2

open Finset Matrix

/-- The jump rates. -/
noncomputable def R : Fin 3 → Fin 3 → ℝ :=
  fun i j => (!![0, 1, 0; 200, 0, 200; 0, 1, 0] : Matrix _ _ ℝ) i j

/-- The reversible probability vector. -/
noncomputable def pi : Fin 3 → ℝ := ![200 / 401, 1 / 401, 200 / 401]

/-- The three density components f_t. -/
noncomputable def f0 (t : ℝ) : ℝ := 1 - 9609 / 10000 * Real.exp (-t) + 9 / 10000 * Real.exp (-(401 * t))
noncomputable def f1 (t : ℝ) : ℝ := 1 - 9 / 25 * Real.exp (-(401 * t))
noncomputable def f2 (t : ℝ) : ℝ := 1 + 9609 / 10000 * Real.exp (-t) + 9 / 10000 * Real.exp (-(401 * t))

/-- The distribution at time t. -/
noncomputable def p (t : ℝ) : Fin 3 → ℝ := ![200 / 401 * f0 t, 1 / 401 * f1 t, 200 / 401 * f2 t]

theorem hE1 (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  have := (hasDerivAt_neg t).exp
  simpa using this

theorem hE2 (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(401 * s))) (-(401 * Real.exp (-(401 * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(401 * s)) (-401) t := by
    have h2 := (hasDerivAt_id t).const_mul (-401 : ℝ)
    simp only [id, mul_one] at h2
    rw [show (fun s : ℝ => -(401 * s)) = fun y => -401 * y by funext s; ring]
    exact h2
  convert h1.exp using 1
  ring

theorem d0 (t : ℝ) : HasDerivAt (fun s => 200 / 401 * f0 s)
    (200 / 401 * (-(9609 / 10000) * -Real.exp (-t) + 9 / 10000 * -(401 * Real.exp (-(401 * t))))) t := by
  unfold f0
  exact (((hasDerivAt_const t (1 : ℝ)).sub ((hE1 t).const_mul (9609 / 10000))).add
    ((hE2 t).const_mul (9 / 10000))).const_mul (200 / 401) |>.congr_deriv (by ring)

theorem d1 (t : ℝ) : HasDerivAt (fun s => 1 / 401 * f1 s)
    (1 / 401 * (-(9 / 25) * -(401 * Real.exp (-(401 * t))))) t := by
  unfold f1
  exact ((hasDerivAt_const t (1 : ℝ)).sub ((hE2 t).const_mul (9 / 25))).const_mul (1 / 401)
    |>.congr_deriv (by ring)

theorem d2 (t : ℝ) : HasDerivAt (fun s => 200 / 401 * f2 s)
    (200 / 401 * (9609 / 10000 * -Real.exp (-t) + 9 / 10000 * -(401 * Real.exp (-(401 * t))))) t := by
  unfold f2
  exact (((hasDerivAt_const t (1 : ℝ)).add ((hE1 t).const_mul (9609 / 10000))).add
    ((hE2 t).const_mul (9 / 10000))).const_mul (200 / 401) |>.congr_deriv (by ring)

theorem ode (t : ℝ) (x : Fin 3) :
    HasDerivWithinAt (fun s => p s x) (∑ y, (p t y * R y x - p t x * R x y)) (Set.Ici 0) t := by
  apply HasDerivAt.hasDerivWithinAt
  fin_cases x
  · refine (d0 t).congr_deriv ?_
    simp [p, R, Fin.sum_univ_three, f0, f1, f2]
    ring
  · refine (d1 t).congr_deriv ?_
    simp [p, R, Fin.sum_univ_three, f0, f1, f2]
    ring
  · refine (d2 t).congr_deriv ?_
    simp [p, R, Fin.sum_univ_three, f0, f1, f2]
    ring

theorem dirf (t : ℝ) :
    (∑ x, ∑ y, R x y * (√(p t y / pi y) - √(p t x / pi x)) ^ 2 * pi x) =
      400 / 401 * ((√(f1 t) - √(f0 t)) ^ 2 + (√(f1 t) - √(f2 t)) ^ 2) := by
  have e0 : p t 0 / pi 0 = f0 t := by simp [p, pi]; try field_simp
  have e1 : p t 1 / pi 1 = f1 t := by simp [p, pi]; try field_simp
  have e2 : p t 2 / pi 2 = f2 t := by simp [p, pi]; try field_simp
  simp only [Fin.sum_univ_three, e0, e1, e2]
  simp [R, pi]
  ring

theorem irred : ∀ x y : Fin 3, Relation.ReflTransGen (fun a b => 0 < R a b) x y := by
  have h01 : Relation.ReflTransGen (fun a b => 0 < R a b) 0 1 :=
    Relation.ReflTransGen.single (by simp [R])
  have h10 : Relation.ReflTransGen (fun a b => 0 < R a b) 1 0 :=
    Relation.ReflTransGen.single (by simp [R])
  have h12 : Relation.ReflTransGen (fun a b => 0 < R a b) 1 2 :=
    Relation.ReflTransGen.single (by simp [R])
  have h21 : Relation.ReflTransGen (fun a b => 0 < R a b) 2 1 :=
    Relation.ReflTransGen.single (by simp [R])
  have to1 : ∀ x : Fin 3, Relation.ReflTransGen (fun a b => 0 < R a b) x 1 := by
    intro x
    fin_cases x
    · exact h01
    · exact Relation.ReflTransGen.refl
    · exact h21
  have from1 : ∀ y : Fin 3, Relation.ReflTransGen (fun a b => 0 < R a b) 1 y := by
    intro y
    fin_cases y
    · exact h10
    · exact Relation.ReflTransGen.refl
    · exact h12
  intro x y
  exact (to1 x).trans (from1 y)

-- The parent's disproof (@xor2k, PR #93128), unchanged.
theorem parent_refuted : ¬ (∀ (S : Type) [Fintype S] (R : S → S → ℝ) (stat : S → ℝ) (p : ℝ → S → ℝ),
      (∀ x y, 0 ≤ R x y) →
      (∀ x y, Relation.ReflTransGen (fun i j => 0 < R i j) x y) →
      (∀ x, 0 < stat x) → ∑ x, stat x = 1 →
      (∀ x y, stat x * R x y = stat y * R y x) →
      (∀ x, 0 ≤ p 0 x) → ∑ x, p 0 x = 1 →
      (∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => p s x)
        (∑ y, (p t y * R y x - p t x * R x y)) (Set.Ici 0) t) →
      AntitoneOn
        (fun t => ∑ x, ∑ y, R x y * (√(p t y / stat y) - √(p t x / stat x)) ^ 2 * stat x)
        (Set.Ici 0)) := by
  intro h
  have hlog : (0 : ℝ) ≤ Real.log (100 / 99) := Real.log_nonneg (by norm_num)
  have anti := h (Fin 3) R pi p
    (by intro x y; fin_cases x <;> fin_cases y <;> simp [R])
    irred
    (by intro x; fin_cases x <;> simp [pi])
    (by simp [pi, Fin.sum_univ_three]; norm_num)
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [R, pi])
    (by intro x; fin_cases x <;> norm_num [p, f0, f1, f2])
    (by simp [p, f0, f1, f2, Fin.sum_univ_three]; norm_num)
    (fun t _ x => ode t x)
  have key := anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hlog) hlog
  simp only [dirf] at key
  simp only [f0, f1, f2] at key
  have hx : Real.exp (-Real.log (100 / 99)) = 99 / 100 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hy : Real.exp (-(401 * Real.log (100 / 99))) = (99 / 100) ^ 401 := by
    rw [show -(401 * Real.log (100 / 99)) = ((401 : ℕ) : ℝ) * (-Real.log (100 / 99)) by
      push_cast; ring, Real.exp_nat_mul, hx]
  have hy0 : (0 : ℝ) ≤ (99 / 100) ^ 401 := by positivity
  have hy1 : ((99 : ℝ) / 100) ^ 401 ≤ 18 / 1000 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (99 : ℕ) ^ 401 * 1000 ≤ 18 * 100 ^ 401)
  simp only [hx, hy, neg_zero, mul_zero, Real.exp_zero] at key
  generalize ((99 : ℝ) / 100) ^ 401 = y at key hy0 hy1
  -- time 0
  have a0 : Real.sqrt (1 - 9609 / 10000 * 1 + 9 / 10000 * 1) = 1 / 5 := by
    rw [show (1 - 9609 / 10000 * 1 + 9 / 10000 * 1 : ℝ) = (1 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have b0 : Real.sqrt (1 - 9 / 25 * 1) = 4 / 5 := by
    rw [show (1 - 9 / 25 * 1 : ℝ) = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have c0u : Real.sqrt (1 + 9609 / 10000 * 1 + 9 / 10000 * 1) ≤ 14007 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have c0l : 1 ≤ Real.sqrt (1 + 9609 / 10000 * 1 + 9 / 10000 * 1) := by
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
  -- time log (100/99)
  have a1 : Real.sqrt (1 - 9609 / 10000 * (99 / 100) + 9 / 10000 * y) ≤ 221 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have a1n : 0 ≤ Real.sqrt (1 - 9609 / 10000 * (99 / 100) + 9 / 10000 * y) := Real.sqrt_nonneg _
  have b1l : 9967 / 10000 ≤ Real.sqrt (1 - 9 / 25 * y) := by
    rw [Real.le_sqrt' (by norm_num)]
    linarith
  have b1u : Real.sqrt (1 - 9 / 25 * y) ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have c1 : 13968 / 10000 ≤ Real.sqrt (1 + 9609 / 10000 * (99 / 100) + 9 / 10000 * y) := by
    rw [Real.le_sqrt' (by norm_num)]
    linarith
  rw [a0, b0] at key
  generalize Real.sqrt (1 + 9609 / 10000 * 1 + 9 / 10000 * 1) = c at key c0u c0l
  generalize Real.sqrt (1 - 9609 / 10000 * (99 / 100) + 9 / 10000 * y) = a' at key a1 a1n
  generalize Real.sqrt (1 - 9 / 25 * y) = b' at key b1l b1u
  generalize Real.sqrt (1 + 9609 / 10000 * (99 / 100) + 9 / 10000 * y) = c' at key c1
  have e1 : (9967 / 10000 - 221 / 1000 : ℝ) ^ 2 ≤ (b' - a') ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have e2 : (13968 / 10000 - 1 : ℝ) ^ 2 ≤ (c' - b') ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have e3 : (c - 4 / 5) ^ 2 ≤ (14007 / 10000 - 4 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [e1, e2, e3]

-- New part: the entropy production.

theorem entf (t : ℝ) :
    (-∑ x, (p t x / pi x) * (∑ y, R x y * (Real.log (p t y / pi y) - Real.log (p t x / pi x)))
      * pi x) =
      200 / 401 * ((f1 t - f0 t) * (Real.log (f1 t) - Real.log (f0 t))
        + (f2 t - f1 t) * (Real.log (f2 t) - Real.log (f1 t))) := by
  have e0 : p t 0 / pi 0 = f0 t := by simp [p, pi]; try field_simp
  have e1 : p t 1 / pi 1 = f1 t := by simp [p, pi]; try field_simp
  have e2 : p t 2 / pi 2 = f2 t := by simp [p, pi]; try field_simp
  simp only [Fin.sum_univ_three, e0, e1, e2]
  simp [R, pi]
  ring

theorem entropy_refuted : ¬ (∀ (S : Type) [Fintype S] (R : S → S → ℝ) (stat : S → ℝ)
      (p : ℝ → S → ℝ),
      (∀ x y, 0 ≤ R x y) →
      (∀ x y, Relation.ReflTransGen (fun i j => 0 < R i j) x y) →
      (∀ x, 0 < stat x) → ∑ x, stat x = 1 →
      (∀ x y, stat x * R x y = stat y * R y x) →
      (∀ x, 0 < p 0 x) → ∑ x, p 0 x = 1 →
      (∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => p s x)
        (∑ y, (p t y * R y x - p t x * R x y)) (Set.Ici 0) t) →
      AntitoneOn
        (fun t => -∑ x, (p t x / stat x) *
          (∑ y, R x y * (Real.log (p t y / stat y) - Real.log (p t x / stat x))) * stat x)
        (Set.Ici 0)) := by
  intro h
  have hlog : (0 : ℝ) ≤ Real.log (100 / 99) := Real.log_nonneg (by norm_num)
  have anti := h (Fin 3) R pi p
    (by intro x y; fin_cases x <;> fin_cases y <;> simp [R])
    irred
    (by intro x; fin_cases x <;> simp [pi])
    (by simp [pi, Fin.sum_univ_three]; norm_num)
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [R, pi])
    (by intro x; fin_cases x <;> norm_num [p, f0, f1, f2])
    (by simp [p, f0, f1, f2, Fin.sum_univ_three]; norm_num)
    (fun t _ x => ode t x)
  have key := anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hlog) hlog
  simp only [entf] at key
  simp only [f0, f1, f2] at key
  have hx : Real.exp (-Real.log (100 / 99)) = 99 / 100 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hy : Real.exp (-(401 * Real.log (100 / 99))) = (99 / 100) ^ 401 := by
    rw [show -(401 * Real.log (100 / 99)) = ((401 : ℕ) : ℝ) * (-Real.log (100 / 99)) by
      push_cast; ring, Real.exp_nat_mul, hx]
  have hy0 : (0 : ℝ) ≤ (99 / 100) ^ 401 := by positivity
  have hy1 : ((99 : ℝ) / 100) ^ 401 ≤ 18 / 1000 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (99 : ℕ) ^ 401 * 1000 ≤ 18 * 100 ^ 401)
  simp only [hx, hy, neg_zero, mul_zero, Real.exp_zero] at key
  generalize ((99 : ℝ) / 100) ^ 401 = y at key hy0 hy1
  have l2l := Real.log_two_gt_d9
  have l2u := Real.log_two_lt_d9
  -- time 0: f = (1/25, 16/25, 19618/10000)
  have a0 : Real.log (16 / 25 : ℝ) - Real.log (1 / 25) = 4 * Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num), show (16 / 25 : ℝ) / (1 / 25) = 2 ^ 4 by norm_num,
      Real.log_pow]; norm_num
  have b0 : Real.log (19618 / 10000 : ℝ) - Real.log (16 / 25) ≤ 2 * Real.log 2 - 1 + 19618 / 25600 := by
    have hq := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (19618 / 10000) / (16 / 25) / 4 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hq
    push_cast at hq
    norm_num at hq ⊢
    linarith
  have k0 : (1 - 9609 / 10000 * 1 + 9 / 10000 * 1 : ℝ) = 1 / 25 := by norm_num
  have k1 : (1 - 9 / 25 * 1 : ℝ) = 16 / 25 := by norm_num
  have k2 : (1 + 9609 / 10000 * 1 + 9 / 10000 * 1 : ℝ) = 19618 / 10000 := by norm_num
  rw [k0, k1, k2] at key
  have E0 : 200 / 401 * ((16 / 25 - 1 / 25) * (Real.log (16 / 25) - Real.log (1 / 25))
      + (19618 / 10000 - 16 / 25) * (Real.log (19618 / 10000) - Real.log (16 / 25))) ≤ 159 / 100 := by
    rw [a0]
    have l2u' : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
      have := l2u; norm_num at this ⊢; linarith
    nlinarith [b0]
  -- time log (100/99)
  have g0l : (48709 / 1000000 : ℝ) ≤ 1 - 9609 / 10000 * (99 / 100) + 9 / 10000 * y := by linarith
  have g0u : 1 - 9609 / 10000 * (99 / 100) + 9 / 10000 * y ≤ (48726 / 1000000 : ℝ) := by linarith
  have g1l : (99352 / 100000 : ℝ) ≤ 1 - 9 / 25 * y := by linarith
  have g1u : 1 - 9 / 25 * y ≤ (1 : ℝ) := by linarith
  have g2l : (1951291 / 1000000 : ℝ) ≤ 1 + 9609 / 10000 * (99 / 100) + 9 / 10000 * y := by linarith
  generalize 1 - 9609 / 10000 * (99 / 100) + 9 / 10000 * y = g0 at key g0l g0u
  generalize 1 - 9 / 25 * y = g1 at key g1l g1u
  generalize 1 + 9609 / 10000 * (99 / 100) + 9 / 10000 * y = g2 at key g2l
  have g0p : 0 < g0 := by linarith
  have g1p : 0 < g1 := by linarith
  have g2p : 0 < g2 := by linarith
  have c1 : 4 * Real.log 2 + (1 - 16 * g0 / g1) ≤ Real.log g1 - Real.log g0 := by
    have hq := Real.one_sub_inv_le_log_of_pos (show 0 < g1 / (16 * g0) by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, inv_div] at hq
    push_cast at hq
    linarith
  have r1 : 16 * g0 / g1 ≤ 16 * 48726 / 993520 := by
    rw [div_le_div_iff₀ g1p (by norm_num)]; nlinarith
  have c2 : Real.log 2 + (1 - 2 / g2) ≤ Real.log g2 - Real.log g1 := by
    have hq := Real.one_sub_inv_le_log_of_pos (show 0 < g2 / 2 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), inv_div] at hq
    have : Real.log g1 ≤ 0 := Real.log_nonpos (by linarith) g1u
    linarith
  have r2 : 2 / g2 ≤ 2 / (1951291 / 1000000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) g2l
  have l2l' : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    have := l2l; norm_num at this ⊢; linarith
  have L1 : (298 / 100 : ℝ) ≤ Real.log g1 - Real.log g0 := by
    have : (16 * 48726 / 993520 : ℝ) ≤ 7848 / 10000 := by norm_num
    linarith
  have L2 : (668 / 1000 : ℝ) ≤ Real.log g2 - Real.log g1 := by
    have : (2 / (1951291 / 1000000) : ℝ) ≤ 10250 / 10000 := by norm_num
    linarith
  have F1 : (944 / 1000 : ℝ) ≤ g1 - g0 := by linarith
  have F2 : (951 / 1000 : ℝ) ≤ g2 - g1 := by linarith
  have P1 : (944 / 1000 : ℝ) * (298 / 100) ≤ (g1 - g0) * (Real.log g1 - Real.log g0) := by
    nlinarith
  have P2 : (951 / 1000 : ℝ) * (668 / 1000) ≤ (g2 - g1) * (Real.log g2 - Real.log g1) := by
    nlinarith
  have hE0 := E0
  linarith

end OMA.P_mo_382483_c2

open OMA.P_mo_382483_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382483_c2.main) := by
  rintro (h | h)
  · exact parent_refuted h
  · exact entropy_refuted h
