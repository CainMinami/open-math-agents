import OMAStatements.S_arxiv_2510_27142_c2
import Mathlib

/-!
Proof of arxiv-2510.27142-c2, the case N = 1 of Conjecture 1.6 of https://arxiv.org/abs/2510.27142.

Source of the statement: Awata, Hasegawa, Kanno, Ohkawa, Shakirov, Shiraishi, Yamada, who deduce the case N = 1 from the
product formula for the gl_1^ partition function (Ohkawa and Shiraishi). The argument here is self-contained.
The coefficients are polynomials in the two mass parameters, so it is enough to take d = kappa^(-n) and
dbar = kappa^(-m) with m > n. Then only partitions with at most n rows contribute, and the weights satisfy a Pieri type
relation under the removal of a vertical strip. Two determinants of Vandermonde type (as for the Macdonald operators)
turn it into a first order q-difference equation for the partition function, which has a unique solution with constant
term 1; the kappa-difference equation follows.
-/

namespace OMAC2

open Finset


section det
variable {R : Type*} [CommRing R] {n : ℕ}

theorem det_sum (y u : Fin n → R) (t : R) :
    ∑ I : Finset (Fin n), (∏ i ∈ I, u i) * (Matrix.vandermonde (fun i => if i ∈ I then t * y i else y i)).det
      = (Matrix.of fun i k : Fin n => y i ^ (k : ℕ) * (1 + u i * t ^ (k : ℕ))).det := by
  have h := MultilinearMap.map_add_univ (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap
    (fun i k => u i * (t * y i) ^ (k : ℕ)) (fun i k => y i ^ (k : ℕ))
  have h1 : (Matrix.of fun i k : Fin n => y i ^ (k : ℕ) * (1 + u i * t ^ (k : ℕ))).det
      = (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap
        ((fun i (k : Fin n) => u i * (t * y i) ^ (k : ℕ)) + (fun i (k : Fin n) => y i ^ (k : ℕ))) := by
    change _ = Matrix.det _
    congr 1
    ext i k
    simp only [Matrix.of_apply, Pi.add_apply, mul_pow]
    ring
  rw [h1, h]
  refine Finset.sum_congr rfl fun I _ => ?_
  change _ = Matrix.det _
  have h2 := Matrix.det_mul_column (fun i => if i ∈ I then u i else 1)
    (Matrix.vandermonde (fun i => if i ∈ I then t * y i else y i))
  have h3 : ∏ i, (if i ∈ I then u i else 1) = ∏ i ∈ I, u i := by simp
  rw [h3] at h2
  rw [← h2]
  congr 1
  ext i k
  by_cases hi : i ∈ I <;> simp [hi, Finset.piecewise, Matrix.vandermonde_apply]

theorem det_const (y : Fin n → R) (a : Fin n → R) :
    (Matrix.of fun i k : Fin n => y i ^ (k : ℕ) * a k).det = (∏ k, a k) * (Matrix.vandermonde y).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i k
  simp [Matrix.vandermonde_apply, mul_comm]

theorem det_low (y : Fin n → R) (a b : ℕ → R) (hb : ∀ k, k + 1 = n → b k = 0) :
    (Matrix.of fun i k : Fin n => y i ^ (k : ℕ) * (a k + b k * y i)).det
      = (∏ k : Fin n, a k) * (Matrix.vandermonde y).det := by
  set U : Matrix (Fin n) (Fin n) R := Matrix.of fun j k =>
    if (j : ℕ) = k then a k else if (j : ℕ) = k + 1 then b k else 0 with hU
  have h1 : (Matrix.of fun i k : Fin n => y i ^ (k : ℕ) * (a k + b k * y i)) = Matrix.vandermonde y * U := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, hU]
    have h2 : ∀ j : Fin n, y i ^ (j : ℕ) * (if (j : ℕ) = k then a k else if (j : ℕ) = k + 1 then b k else 0)
        = (if j = k then y i ^ (k : ℕ) * a k else 0) + (if (j : ℕ) = k + 1 then y i ^ ((k : ℕ) + 1) * b k else 0) := by
      intro j
      by_cases h : (j : ℕ) = k
      · have : j = k := Fin.ext h
        subst this
        simp
      · have : j ≠ k := fun h' => h (by rw [h'])
        by_cases h'' : (j : ℕ) = k + 1
        · simp [this, h'', h]
        · simp [this, h'', h]
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hk : (k : ℕ) + 1 < n
    · rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin n)]
      · simp; ring
      · intro j _ hj
        rw [if_neg]
        intro h; exact hj (Fin.ext h)
      · simp
    · have hk' : (k : ℕ) + 1 = n := by omega
      rw [Finset.sum_eq_zero]
      · rw [hb _ hk']; ring
      · intro j _
        rw [if_neg]; omega
  rw [h1, Matrix.det_mul, mul_comm]
  congr 1
  rw [Matrix.det_of_isLowerTriangular]
  · simp [hU]
  · intro i j hij
    have : (i : ℕ) < j := hij
    simp only [hU, Matrix.of_apply]
    rw [if_neg (by omega), if_neg (by omega)]

theorem det_up (y : Fin n → R) (a b : ℕ → R) (ha : a 0 = 0) :
    (Matrix.of fun i k : Fin n => y i ^ (k : ℕ) * (a k + b k * y i)).det
      = (∏ k : Fin n, b k) * (∏ i, y i) * (Matrix.vandermonde y).det := by
  set U : Matrix (Fin n) (Fin n) R := Matrix.of fun j k =>
    if (j : ℕ) = k then b k else if (j : ℕ) + 1 = k then a k else 0 with hU
  have h1 : (Matrix.of fun i k : Fin n => y i ^ (k : ℕ) * (a k + b k * y i))
      = Matrix.of fun i k => y i * (Matrix.vandermonde y * U) i k := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, hU]
    have h2 : ∀ j : Fin n, y i ^ (j : ℕ) * (if (j : ℕ) = k then b k else if (j : ℕ) + 1 = k then a k else 0)
        = (if j = k then y i ^ (k : ℕ) * b k else 0) + (if (j : ℕ) + 1 = k then y i ^ ((k : ℕ) - 1) * a k else 0) := by
      intro j
      by_cases h : (j : ℕ) = k
      · have : j = k := Fin.ext h
        subst this
        simp
      · have : j ≠ k := fun h' => h (by rw [h'])
        by_cases h'' : (j : ℕ) + 1 = k
        · have h4 : (k : ℕ) - 1 = j := by omega
          simp [this, h'', h, h4]
        · simp [this, h'', h]
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hk : 0 < (k : ℕ)
    · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)]
      · have h5 : (k : ℕ) - 1 + 1 = k := by omega
        simp only [h5, if_true]
        have h6 : y i ^ (k : ℕ) = y i * y i ^ ((k : ℕ) - 1) := by
          rw [← pow_succ', h5]
        rw [h6]; ring
      · intro j _ hj
        rw [if_neg]
        intro h; exact hj (Fin.ext (by simp; omega))
      · simp
    · have hk' : (k : ℕ) = 0 := by omega
      rw [Finset.sum_eq_zero]
      · rw [hk', ha]; ring
      · intro j _
        rw [if_neg]; omega
  rw [h1, Matrix.det_mul_column, Matrix.det_mul]
  have h7 : U.det = ∏ k : Fin n, b k := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU]
    · intro i j hij
      have : (j : ℕ) < i := hij
      simp only [hU, Matrix.of_apply]
      rw [if_neg (by omega), if_neg (by omega)]
  rw [h7]; ring
end det

section ps
variable {K : Type*} [Field K]

theorem uniq_aux (q : K) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (P Q D : PowerSeries K)
    (hP : PowerSeries.constantCoeff P = 1) (hQ : PowerSeries.constantCoeff Q = 1)
    (h : P * D = Q * PowerSeries.rescale q D) (h0 : PowerSeries.constantCoeff D = 0) : D = 0 := by
  ext k
  rw [map_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h0
    · have h1 := congrArg (PowerSeries.coeff k) h
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h1
      rw [Finset.sum_eq_single (0, k), Finset.sum_eq_single (0, k)] at h1
      · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, hQ, one_mul, PowerSeries.coeff_rescale] at h1
        have h2 : (q ^ k - 1) * PowerSeries.coeff k D = 0 := by linear_combination -h1
        exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hq k hk))
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        simp only at hab
        have : b < k := by
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · exact absurd (by simp at hab; simp [hab]) hne
          · omega
        simp [PowerSeries.coeff_rescale, ih b this]
      · simp
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        simp only at hab
        have : b < k := by
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · exact absurd (by simp at hab; simp [hab]) hne
          · omega
        simp [ih b this]
      · simp

theorem uniq (q : K) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (P Q H G : PowerSeries K)
    (hP : PowerSeries.constantCoeff P = 1) (hQ : PowerSeries.constantCoeff Q = 1)
    (h : P * H = Q * PowerSeries.rescale q H) (h' : P * G = Q * PowerSeries.rescale q G)
    (h0 : PowerSeries.constantCoeff H = PowerSeries.constantCoeff G) : H = G := by
  rw [← sub_eq_zero]
  apply uniq_aux q hq P Q _ hP hQ
  · rw [mul_sub, h, h', map_sub, mul_sub]
  · rw [map_sub, h0, sub_self]

def qF (q : K) (n : ℕ) : K := ∏ m ∈ range n, (1 - q ^ (m + 1))

noncomputable def Ph (q : K) : PowerSeries K := PowerSeries.mk fun n => (-1) ^ n * q ^ (n.choose 2) / qF q n
noncomputable def Ex (q : K) : PowerSeries K := PowerSeries.mk fun n => 1 / qF q n

theorem qF_ne (q : K) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (n : ℕ) : qF q n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ => sub_ne_zero.2 (hq _ (Nat.succ_pos m)).symm

/-- linear factor -/
noncomputable def lin (c : K) : PowerSeries K := 1 - PowerSeries.C c * PowerSeries.X

theorem coeff_lin_mul (c : K) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff (n + 1) (lin c * f) = PowerSeries.coeff (n + 1) f - c * PowerSeries.coeff n f := by
  rw [lin, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

theorem const_lin (c : K) : PowerSeries.constantCoeff (lin c) = 1 := by simp [lin]

theorem rescale_lin (a c : K) : PowerSeries.rescale a (lin c) = lin (a * c) := by
  ext n
  simp only [lin, PowerSeries.coeff_rescale, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one]
  rcases n with _ | _ | n <;> simp

theorem const_Ph (q : K) : PowerSeries.constantCoeff (Ph q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [Ph, qF]
theorem const_Ex (q : K) : PowerSeries.constantCoeff (Ex q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [Ex, qF]

theorem const_rescale (a : K) (f : PowerSeries K) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp

theorem Ph_eq (q : K) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    Ph q = lin 1 * PowerSeries.rescale q (Ph q) := by
  ext n
  rcases n with _ | n
  · simp [const_lin, const_rescale, const_Ph]
  · rw [coeff_lin_mul]
    simp only [PowerSeries.coeff_rescale, Ph, PowerSeries.coeff_mk]
    have h1 := qF_ne q hq n
    have h2 : (1 - q ^ (n + 1)) ≠ 0 := sub_ne_zero.2 (hq _ (Nat.succ_pos n)).symm
    have h3 : qF q (n + 1) = qF q n * (1 - q ^ (n + 1)) := Finset.prod_range_succ _ _
    have h4 : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ' n 1]; simp
    rw [h3, h4]
    field_simp
    ring

theorem Ex_eq (q : K) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    lin 1 * Ex q = PowerSeries.rescale q (Ex q) := by
  ext n
  rcases n with _ | n
  · simp [const_lin, const_rescale, const_Ex]
  · rw [coeff_lin_mul]
    simp only [PowerSeries.coeff_rescale, Ex, PowerSeries.coeff_mk]
    have h1 := qF_ne q hq n
    have h2 : (1 - q ^ (n + 1)) ≠ 0 := sub_ne_zero.2 (hq _ (Nat.succ_pos n)).symm
    have h3 : qF q (n + 1) = qF q n * (1 - q ^ (n + 1)) := Finset.prod_range_succ _ _
    rw [h3]
    field_simp
    ring

theorem Ph_Ex (q : K) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) : Ph q * Ex q = 1 := by
  apply uniq q hq 1 1 _ _ (by simp) (by simp)
  · rw [one_mul, one_mul, map_mul, ← Ex_eq q hq]
    conv_lhs => rw [Ph_eq q hq]
    ring
  · simp
  · rw [map_mul, const_Ph, const_Ex]; simp

theorem Ph_res (q : K) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (d : K) :
    PowerSeries.rescale d (Ph q) = lin d * PowerSeries.rescale q (PowerSeries.rescale d (Ph q)) := by
  conv_lhs => rw [Ph_eq q hq]
  rw [map_mul, rescale_lin, mul_one, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale, mul_comm q d]

theorem lin_ne (c : K) : lin c ≠ 0 := by
  intro h
  have := const_lin c
  rw [h] at this; simp at this

theorem chain (q κ : K) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hκ : κ ≠ 0) (n : ℕ) (d d' : K) (hd : d = κ⁻¹ ^ n)
    (F : PowerSeries K) (hF0 : PowerSeries.constantCoeff F = 1)
    (hF : (∏ j ∈ range n, lin (κ⁻¹ ^ (j + 1))) * F
      = (∏ j ∈ range n, lin (d' * κ⁻¹ ^ (j + 1))) * PowerSeries.rescale q F) :
    PowerSeries.rescale d (Ph q) * PowerSeries.rescale d' (Ph q) * F
      = Ph q * PowerSeries.rescale (d * d') (Ph q) * PowerSeries.rescale κ F := by
  set A := ∏ j ∈ range n, lin (κ⁻¹ ^ (j + 1)) with hA
  set B := ∏ j ∈ range n, lin (d' * κ⁻¹ ^ (j + 1)) with hB
  have cA : PowerSeries.constantCoeff A = 1 := by
    rw [hA, map_prod]; exact Finset.prod_eq_one fun j _ => const_lin _
  have cB : PowerSeries.constantCoeff B = 1 := by
    rw [hB, map_prod]; exact Finset.prod_eq_one fun j _ => const_lin _
  have key : ∀ c : K, PowerSeries.rescale κ (∏ j ∈ range n, lin (c * κ⁻¹ ^ (j + 1))) * lin (c * κ⁻¹ ^ n)
      = lin c * ∏ j ∈ range n, lin (c * κ⁻¹ ^ (j + 1)) := by
    intro c
    rw [map_prod]
    have h1 : ∀ j ∈ range n, PowerSeries.rescale κ (lin (c * κ⁻¹ ^ (j + 1))) = lin (c * κ⁻¹ ^ j) := by
      intro j _
      rw [rescale_lin]; congr 1
      rw [pow_succ]; field_simp
    rw [Finset.prod_congr rfl h1, ← Finset.prod_range_succ (fun j => lin (c * κ⁻¹ ^ j)),
      Finset.prod_range_succ' (fun j => lin (c * κ⁻¹ ^ j)), mul_comm]
    simp
  have kA := key 1
  have kB := key d'
  simp only [one_mul] at kA
  rw [← hA, ← hd] at kA
  rw [← hB, ← hd] at kB
  have hF' := congrArg (PowerSeries.rescale κ) hF
  rw [map_mul, map_mul, PowerSeries.rescale_rescale, mul_comm q κ, ← PowerSeries.rescale_rescale] at hF'
  apply uniq q hq A (lin d * lin d' * B) _ _ cA (by simp [const_lin, cB])
  · rw [map_mul, map_mul]
    conv_lhs => rw [Ph_res q hq d, Ph_res q hq d']
    linear_combination (lin d * lin d' * PowerSeries.rescale q (PowerSeries.rescale d (Ph q)) *
      PowerSeries.rescale q (PowerSeries.rescale d' (Ph q))) * hF
  · apply mul_left_cancel₀ (lin_ne 1)
    rw [map_mul, map_mul]
    have e1 := Ph_eq q hq
    have e2 := Ph_res q hq (d * d')
    rw [mul_comm d' d] at kB
    linear_combination (lin 1 * A * PowerSeries.rescale (d * d') (Ph q) * PowerSeries.rescale κ F) * e1
       + (lin 1 * A * lin 1 * PowerSeries.rescale q (Ph q) * PowerSeries.rescale κ F) * e2 + (-(lin 1 * lin (d * d') * PowerSeries.rescale q (Ph q) *
       PowerSeries.rescale q (PowerSeries.rescale (d * d') (Ph q)) * PowerSeries.rescale κ F)) * kA
       + (lin 1 * lin d * lin (d * d') * PowerSeries.rescale q (Ph q) *
       PowerSeries.rescale q (PowerSeries.rescale (d * d') (Ph q))) * hF'
       + (lin 1 * lin d * PowerSeries.rescale q (Ph q) *
       PowerSeries.rescale q (PowerSeries.rescale (d * d') (Ph q)) * PowerSeries.rescale q (PowerSeries.rescale κ F)) * kB
  · simp only [map_mul, const_rescale, const_Ph, hF0]

end ps

section wt
variable {K : Type*} [Field K]

def Gen (q κ : K) : Prop := ∀ m n : ℤ, q ^ m * κ ^ n = 1 → m = 0 ∧ n = 0

theorem gen1 {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (e k : ℕ) (hek : e ≠ 0 ∨ k ≠ 0) : q ^ e - κ ^ k ≠ 0 := by
  intro h1
  have h2 := h e (-k) (by
    rw [zpow_natCast, zpow_neg, zpow_natCast, sub_eq_zero.1 h1, mul_inv_cancel₀ (pow_ne_zero _ hκ)])
  omega

def hh (q κ : K) (e k : ℕ) : K := (q ^ e * κ ^ k)⁻¹ * ((q ^ (e + 1) - κ ^ k) * (κ ^ (k + 1) - q ^ e))

def NN (q κ d d' : K) (e i : ℕ) : K := (d * q ^ e * κ ^ i - 1) * (1 - d' * q ^ e * κ ^ i) / (q ^ e * κ ^ i)

theorem hh_ne {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (e k : ℕ) : hh q κ e k ≠ 0 := by
  have h1 := gen1 hq hκ h (e + 1) k (by omega)
  have h2 := gen1 hq hκ h e (k + 1) (by omega)
  have h3 : κ ^ (k + 1) - q ^ e ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h2
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hκ))) (mul_ne_zero h1 h3)

def HH (q κ : K) (k m : ℕ) : K := ∏ e ∈ range m, hh q κ e k

theorem HH_ne {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (k m : ℕ) : HH q κ k m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun e _ => hh_ne hq hκ h e k

def PP (q κ : K) (k m : ℕ) : K := HH q κ k m / HH q κ (k - 1) m

theorem PP_succ {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (k m : ℕ) :
    PP q κ (k + 1) (m + 1) = PP q κ (k + 1) m * (hh q κ m (k + 1) / hh q κ m k) := by
  simp only [PP, HH, Finset.prod_range_succ, Nat.add_sub_cancel]
  rw [mul_div_mul_comm]

theorem pair1 {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (k m a i : ℕ) :
    PP q κ (k + 1) m * ((q ^ a * κ ^ (i + k + 1) - κ⁻¹ * (q ^ (a + m) * κ ^ i)) / (q ^ a * κ ^ (i + k + 1) - q ^ (a + m) * κ ^ i))
      = PP q κ (k + 1) (m + 1) * ((q ^ a * κ ^ (i + k + 1) - κ * (q ^ (a + m + 1) * κ ^ i)) /
        (q ^ a * κ ^ (i + k + 1) - q ^ (a + m + 1) * κ ^ i)) * κ⁻¹ := by
  rw [PP_succ hq hκ h]
  generalize PP q κ (k + 1) m = p
  have e1 := gen1 hq hκ h (m + 1) k (by omega)
  have e2 := gen1 hq hκ h m (k + 1) (by omega)
  have e3 := gen1 hq hκ h (m + 1) (k + 1) (by omega)
  have hQ : q ^ m ≠ 0 := pow_ne_zero _ hq
  have hA : q ^ a ≠ 0 := pow_ne_zero _ hq
  have hT : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hI : κ ^ i ≠ 0 := pow_ne_zero _ hκ
  simp only [hh, pow_succ, pow_add] at *
  generalize q ^ m = Q at *
  generalize κ ^ k = T at *
  generalize q ^ a = A at *
  generalize κ ^ i = J at *
  have e2' : T * κ - Q ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 e2
  have f1 : A * (J * T * κ) - κ⁻¹ * (A * Q * J) = A * J * κ⁻¹ * (T * κ * κ - Q) := by field_simp
  have f2 : A * (J * T * κ) - A * Q * J = A * J * (T * κ - Q) := by ring
  have f3 : A * (J * T * κ) - κ * (A * Q * q * J) = - (A * J * κ * (Q * q - T)) := by ring
  have f4 : A * (J * T * κ) - A * Q * q * J = - (A * J * (Q * q - T * κ)) := by ring
  rw [f1, f2, f3, f4]
  have e3' : Q * q - κ * T ≠ 0 := by rwa [mul_comm κ T]
  field_simp
  try rw [mul_div_mul_right _ _ e3']

theorem pair2 {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (k m a i : ℕ) :
    PP q κ (k + 1) (m + 1) * ((κ⁻¹ * (q ^ a * κ ^ (i + k + 1)) - q ^ (a + 1 + m) * κ ^ i) / (q ^ a * κ ^ (i + k + 1) - q ^ (a + 1 + m) * κ ^ i))
      = PP q κ (k + 1) m * ((κ * (q ^ (a + 1) * κ ^ (i + k + 1)) - q ^ (a + 1 + m) * κ ^ i) /
        (q ^ (a + 1) * κ ^ (i + k + 1) - q ^ (a + 1 + m) * κ ^ i)) * κ⁻¹ := by
  rw [PP_succ hq hκ h]
  generalize PP q κ (k + 1) m = p
  have e1 := gen1 hq hκ h (m + 1) k (by omega)
  have e2 := gen1 hq hκ h m (k + 1) (by omega)
  have e3 := gen1 hq hκ h (m + 1) (k + 1) (by omega)
  have hQ : q ^ m ≠ 0 := pow_ne_zero _ hq
  have hA : q ^ a ≠ 0 := pow_ne_zero _ hq
  have hT : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hI : κ ^ i ≠ 0 := pow_ne_zero _ hκ
  simp only [hh, pow_succ, pow_add] at *
  generalize q ^ m = Q at *
  generalize κ ^ k = T at *
  generalize q ^ a = A at *
  generalize κ ^ i = J at *
  have e2' : T * κ - Q ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 e2
  have f1 : κ⁻¹ * (A * (J * T * κ)) - A * q * Q * J = - (A * J * (Q * q - T)) := by field_simp; ring
  have f2 : A * (J * T * κ) - A * q * Q * J = - (A * J * (Q * q - T * κ)) := by ring
  have f3 : κ * (A * q * (J * T * κ)) - A * q * Q * J = A * q * J * (T * κ * κ - Q) := by ring
  have f4 : A * q * (J * T * κ) - A * q * Q * J = A * q * J * (T * κ - Q) := by ring
  rw [f1, f2, f3, f4]
  field_simp

def SS (q κ d d' : K) (n i m : ℕ) : K := (∏ e ∈ range m, NN q κ d d' e i) / HH q κ (n - 1 - i) m

theorem single {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d' : K) (i k m : ℕ)
    (hd' : 1 - d' * q ^ m * κ ^ i ≠ 0) :
    SS q κ (κ⁻¹ ^ (i + k + 1)) d' (i + k + 1) i m = SS q κ (κ⁻¹ ^ (i + k + 1)) d' (i + k + 1) i (m + 1)
      * (κ * (1 - κ⁻¹ ^ (i + k) * (q ^ (m + 1) * κ ^ i)) / (1 - d' / q * (q ^ (m + 1) * κ ^ i))) * κ ^ (i + k) := by
  have hk : i + k + 1 - 1 - i = k := by omega
  simp only [SS, hk, HH, Finset.prod_range_succ]
  have h0 : ∏ e ∈ range m, hh q κ e k ≠ 0 := HH_ne hq hκ h k m
  have h1 := hh_ne hq hκ h m k
  generalize ∏ e ∈ range m, hh q κ e k = p at *
  generalize ∏ e ∈ range m, NN q κ (κ⁻¹ ^ (i + k + 1)) d' e i = p'
  have e1 := gen1 hq hκ h (m + 1) k (by omega)
  have e2 := gen1 hq hκ h m (k + 1) (by omega)
  have hQ : q ^ m ≠ 0 := pow_ne_zero _ hq
  have hT : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hI : κ ^ i ≠ 0 := pow_ne_zero _ hκ
  have g1 : d' / q * (q ^ (m + 1) * κ ^ i) = d' * q ^ m * κ ^ i := by rw [pow_succ]; field_simp
  rw [g1]
  simp only [hh, NN, pow_succ, pow_add, inv_pow] at *
  generalize q ^ m = Q at *
  generalize κ ^ k = T at *
  generalize κ ^ i = J at *
  have e2' : T * κ - Q ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 e2
  have f1 : J⁻¹ * T⁻¹ * κ⁻¹ * Q * J - 1 = (Q - T * κ) * (T * κ)⁻¹ := by field_simp
  have f2 : 1 - J⁻¹ * T⁻¹ * (Q * q * J) = - (Q * q - T) * T⁻¹ := by field_simp; ring
  rw [f1, f2]
  generalize hz : 1 - d' * Q * J = z at *
  have f5 : T * κ - Q = - (Q - T * κ) := by ring
  rw [f5] at *
  generalize Q - T * κ = w at *
  generalize Q * q - T = w' at *
  field_simp

end wt

section term
variable {K : Type*} [Field K]

def WF (q κ d d' : K) (n : ℕ) (l : Fin n → ℕ) : K :=
  (∏ i : Fin n, SS q κ d d' n i (l i)) * ∏ i : Fin n, ∏ j ∈ Ioi i, PP q κ ((j : ℕ) - i) (l i - l j)

def yy (q κ : K) {n : ℕ} (l : Fin n → ℕ) (i : Fin n) : K := q ^ (l i) * κ ^ (i : ℕ)

def VV {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) : R := ∏ i : Fin n, ∏ j ∈ Ioi i, (v j - v i)

theorem yy_ne {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) {n : ℕ} (l : Fin n → ℕ) (i j : Fin n) (hij : i < j) :
    yy q κ l j - yy q κ l i ≠ 0 := by
  intro h1
  have h2 := sub_eq_zero.1 h1
  have h3 := h ((l j : ℤ) - l i) ((j : ℤ) - i) (by
    unfold yy at h2
    rw [zpow_sub₀ hq, zpow_sub₀ hκ]
    simp only [zpow_natCast]
    have a1 := pow_ne_zero (l i) hq
    have a2 := pow_ne_zero (i : ℕ) hκ
    field_simp
    linear_combination h2)
  have : (i : ℕ) < j := hij
  omega

theorem VV_ne {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) {n : ℕ} (l : Fin n → ℕ) : VV (yy q κ l) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    yy_ne hq hκ h l i j (Finset.mem_Ioi.1 hj)

theorem prod_pairs {n : ℕ} (c : Fin n → K) : ∏ i : Fin n, ∏ j ∈ Ioi i, (c i * c j) = ∏ i, c i ^ (n - 1) := by
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Ioi]
  have h1 : ∏ i : Fin n, ∏ j ∈ Ioi i, c j = ∏ j : Fin n, ∏ i ∈ Iio j, c j := by
    apply Finset.prod_comm'
    intro x y; simp
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_const, Fin.card_Iio, ← pow_add]
  congr 1
  have := i.2
  omega

theorem term {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d' : K) {n : ℕ} (l μ : Fin n → ℕ) (I : Finset (Fin n))
    (hl : Antitone l) (hμ : Antitone μ) (hlm : ∀ i, l i = μ i + if i ∈ I then 1 else 0)
    (hd' : ∀ (i : Fin n) (e : ℕ), 1 - d' * q ^ e * κ ^ (i : ℕ) ≠ 0) :
    WF q κ (κ⁻¹ ^ n) d' n μ * (VV (fun i => if i ∈ I then κ⁻¹ * yy q κ μ i else yy q κ μ i) / VV (yy q κ μ))
      = WF q κ (κ⁻¹ ^ n) d' n l * (VV (fun i => if i ∈ I then κ * yy q κ l i else yy q κ l i) / VV (yy q κ l))
        * ∏ i ∈ I, (κ * (1 - κ⁻¹ ^ (n - 1) * yy q κ l i) / (1 - d' / q * yy q κ l i)) := by
  set c : Fin n → K := fun i => if i ∈ I then κ⁻¹ else 1 with hc
  have hS : ∀ i : Fin n, SS q κ (κ⁻¹ ^ n) d' n i (μ i) * c i ^ (n - 1) = SS q κ (κ⁻¹ ^ n) d' n i (l i) *
      (if i ∈ I then (κ * (1 - κ⁻¹ ^ (n - 1) * yy q κ l i) / (1 - d' / q * yy q κ l i)) else 1) := by
    intro i
    by_cases hi : i ∈ I
    · have h1 := hlm i
      simp only [hi, if_true, hc] at h1 ⊢
      obtain ⟨k, hk⟩ : ∃ k, n = (i : ℕ) + k + 1 := ⟨n - i - 1, by have := i.2; omega⟩
      have h2 := single hq hκ h d' i k (μ i) (hd' i _)
      rw [← hk] at h2
      have h3 : n - 1 = (i : ℕ) + k := by omega
      rw [h2, yy, h1, h3, mul_assoc, ← mul_pow, mul_inv_cancel₀ hκ, one_pow, mul_one]
    · have h1 := hlm i
      simp only [hi, if_false, hc, add_zero] at h1 ⊢
      simp [h1]
  have hP : ∀ i : Fin n, ∀ j ∈ Ioi i, PP q κ ((j : ℕ) - i) (μ i - μ j) *
      (((if j ∈ I then κ⁻¹ * yy q κ μ j else yy q κ μ j) - (if i ∈ I then κ⁻¹ * yy q κ μ i else yy q κ μ i)) /
        (yy q κ μ j - yy q κ μ i))
      = PP q κ ((j : ℕ) - i) (l i - l j) *
      (((if j ∈ I then κ * yy q κ l j else yy q κ l j) - (if i ∈ I then κ * yy q κ l i else yy q κ l i)) /
        (yy q κ l j - yy q κ l i)) * (c i * c j) := by
    intro i j hj
    have hij : i < j := Finset.mem_Ioi.1 hj
    have hij' : (i : ℕ) < j := hij
    obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = (i : ℕ) + k + 1 := ⟨j - i - 1, by omega⟩
    have hk' : (j : ℕ) - i = k + 1 := by omega
    have h1 := hlm i
    have h2 := hlm j
    have m1 := hl hij.le
    have m2 := hμ hij.le
    have n1 := yy_ne hq hκ h l i j hij
    have n2 := yy_ne hq hκ h μ i j hij
    rw [hk']
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp only [hi, hj, if_true, hc] at h1 h2 ⊢
      have e1 : l i - l j = μ i - μ j := by omega
      rw [e1, ← mul_sub, ← mul_sub, mul_div_assoc, mul_div_assoc, div_self n1, div_self n2]
      field_simp
    · simp only [hi, hj, if_true, if_false, hc, add_zero] at h1 h2 ⊢
      obtain ⟨m, hm⟩ : ∃ m, μ i = μ j + m := ⟨μ i - μ j, by omega⟩
      have e1 : l i - l j = m + 1 := by omega
      have e2 : μ i - μ j = m := by omega
      have := pair1 hq hκ h k m (μ j) i
      rw [e1, e2]
      simp only [yy, h1, h2, hm, hk, mul_one]
      exact this
    · simp only [hi, hj, if_true, if_false, hc, add_zero] at h1 h2 ⊢
      obtain ⟨m, hm⟩ : ∃ m, l i = l j + m := ⟨l i - l j, by omega⟩
      have e1 : l i - l j = m := by omega
      have e2 : μ i - μ j = m + 1 := by omega
      have := pair2 hq hκ h k m (μ j) i
      have e3 : μ i = μ j + 1 + m := by omega
      rw [e1, e2]
      simp only [yy, h1, h2, e3, hk, one_mul]
      exact this
    · simp only [hi, hj, if_false, hc, add_zero] at h1 h2 ⊢
      simp only [yy, h1, h2, mul_one]
  have hP2 := Finset.prod_congr (rfl : (univ : Finset (Fin n)) = univ) fun i _ => Finset.prod_congr rfl (hP i)
  have hS2 := Finset.prod_congr (rfl : (univ : Finset (Fin n)) = univ) fun i _ => hS i
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib] at hP2 hS2
  have hcc := prod_pairs c
  simp only [Finset.prod_mul_distrib] at hcc
  rw [hcc] at hP2
  have h5 : ∏ i : Fin n, (if i ∈ I then (κ * (1 - κ⁻¹ ^ (n - 1) * yy q κ l i) / (1 - d' / q * yy q κ l i)) else 1)
      = ∏ i ∈ I, (κ * (1 - κ⁻¹ ^ (n - 1) * yy q κ l i) / (1 - d' / q * yy q κ l i)) := by simp
  rw [h5] at hS2
  have hc0 : ∏ i, c i ^ (n - 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by
    simp only [hc]; split_ifs <;> simp [hκ])
  apply mul_right_cancel₀ hc0
  unfold WF VV
  generalize ∏ i ∈ I, (κ * (1 - κ⁻¹ ^ (n - 1) * yy q κ l i) / (1 - d' / q * yy q κ l i)) = z at *
  linear_combination (∏ i, c i ^ (n - 1)) * (∏ i : Fin n, SS q κ (κ⁻¹ ^ n) d' n i (μ i)) * hP2
    + (∏ i, c i ^ (n - 1)) * (∏ i : Fin n, ∏ j ∈ Ioi i, PP q κ ((j : ℕ) - i) (l i - l j)) *
      ((∏ i : Fin n, ∏ j ∈ Ioi i, ((if j ∈ I then κ * yy q κ l j else yy q κ l j) - (if i ∈ I then κ * yy q κ l i else yy q κ l i))) /
        ∏ i : Fin n, ∏ j ∈ Ioi i, (yy q κ l j - yy q κ l i)) * hS2

end term

section sums
variable {K : Type*} [Field K]

theorem VV_det {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) : (Matrix.vandermonde v).det = VV v :=
  Matrix.det_vandermonde v

theorem VV_zero {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (i j : Fin n) (hij : i < j) (h : v i = v j) : VV v = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.2 hij) (by rw [h, sub_self]))

def tw (t : K) {n : ℕ} (I : Finset (Fin n)) (y : Fin n → K) : Fin n → K := fun i => if i ∈ I then t * y i else y i

theorem idI {n : ℕ} (c0 t : K) (y : Fin n → K) :
    (∏ j ∈ range n, lin (c0 * t ^ j)) * PowerSeries.C (VV y)
      = ∑ I : Finset (Fin n), PowerSeries.X ^ I.card * PowerSeries.C ((-c0) ^ I.card * VV (tw t I y)) := by
  have h := det_sum (fun i => PowerSeries.C (y i)) (fun _ : Fin n => PowerSeries.C (-c0) * PowerSeries.X) (PowerSeries.C t)
  rw [det_const (fun i => PowerSeries.C (y i)) (fun k : Fin n => 1 + PowerSeries.C (-c0) * PowerSeries.X * PowerSeries.C t ^ (k : ℕ))] at h
  have hC : ∀ v : Fin n → K, VV (fun i => PowerSeries.C (v i)) = PowerSeries.C (VV v) := by
    intro v; simp [VV, map_prod, map_sub]
  rw [VV_det, hC] at h
  rw [Finset.prod_range]
  have h1 : ∏ k : Fin n, (1 + PowerSeries.C (-c0) * PowerSeries.X * PowerSeries.C t ^ (k : ℕ))
      = ∏ k : Fin n, lin (c0 * t ^ (k : ℕ)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [lin, map_neg, map_mul, map_pow]; ring
  rw [← h1, ← h]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [VV_det, Finset.prod_const, map_mul, ← hC, mul_pow, map_pow]
  have h2 : (fun i => if i ∈ I then PowerSeries.C t * PowerSeries.C (y i) else PowerSeries.C (y i))
      = fun i => PowerSeries.C (tw t I y i) := by
    funext i; simp only [tw]; split_ifs <;> simp
  rw [h2]; ring

theorem sum_ind {n : ℕ} (I : Finset (Fin n)) : ∑ i, (if i ∈ I then 1 else 0) = I.card := by simp

theorem shift {n : ℕ} (k : ℕ) (I : Finset (Fin n)) (G : (Fin n → ℕ) → K) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (if I.card = p.1 then ∑ l ∈ piAntidiag univ p.2, G l else 0)
      = ∑ L ∈ piAntidiag univ k, (if ∀ i ∈ I, 1 ≤ L i then G (fun i => L i - if i ∈ I then 1 else 0) else 0) := by
  have hc := sum_ind I
  by_cases hk : I.card ≤ k
  · rw [Finset.sum_eq_single (I.card, k - I.card)]
    · simp only [if_true]
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun l i => l i + if i ∈ I then 1 else 0) (fun L i => L i - if i ∈ I then 1 else 0) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        simp only [mem_piAntidiag, mem_filter, mem_univ, implies_true, and_true] at hl ⊢
        refine ⟨?_, ?_⟩
        · rw [Finset.sum_add_distrib, hl, hc]; omega
        · intro i hi; simp [hi]
      · intro L hL
        simp only [mem_piAntidiag, mem_filter, mem_univ, implies_true, and_true] at hL ⊢
        have h1 : ∑ i, (L i - if i ∈ I then 1 else 0) + ∑ i, (if i ∈ I then 1 else 0) = k := by
          rw [← Finset.sum_add_distrib, ← hL.1]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ I
          · have := hL.2 i hi; simp only [hi, if_true]; omega
          · simp [hi]
        omega
      · intro l _; funext i; simp
      · intro L hL
        simp only [mem_filter] at hL
        funext i
        by_cases hi : i ∈ I
        · have := hL.2 i hi; simp only [hi, if_true]; omega
        · simp [hi]
      · intro l _
        congr 1; funext i; simp
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [if_neg]
      rintro rfl
      apply hne
      simp only at hab ⊢
      rw [← hab, Nat.add_sub_cancel_left]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp; omega)) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro L hL
      rw [if_neg]
      intro h
      simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hL
      apply hk
      rw [← hc, ← hL]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ I
      · simpa [hi] using h i hi
      · simp [hi]
    · rintro ⟨a, b⟩ hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [if_neg]
      simp only at hab ⊢
      omega

open Classical in
noncomputable def WB (q κ d d' : K) (n : ℕ) (l : Fin n → ℕ) : K := if Antitone l then WF q κ d d' n l else 0

noncomputable def FF (q κ d d' : K) (n : ℕ) : PowerSeries K :=
  PowerSeries.mk fun k => ∑ l ∈ piAntidiag (univ : Finset (Fin n)) k, WB q κ d d' n l

theorem coeff_side {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d d' : K) (n : ℕ) (c0 p : K) (k : ℕ) :
    PowerSeries.coeff k ((∏ j ∈ range n, lin (c0 * κ⁻¹ ^ j)) * PowerSeries.rescale p (FF q κ d d' n))
      = ∑ L ∈ piAntidiag (univ : Finset (Fin n)) k, ∑ I : Finset (Fin n),
          (if ∀ i ∈ I, 1 ≤ L i then p ^ (∑ i, (L i - if i ∈ I then 1 else 0)) * (-c0) ^ I.card *
            (WB q κ d d' n (fun i => L i - if i ∈ I then 1 else 0) *
              (VV (tw κ⁻¹ I (yy q κ (fun i => L i - if i ∈ I then 1 else 0))) / VV (yy q κ (fun i => L i - if i ∈ I then 1 else 0)))) else 0) := by
  have hA : ∀ (l : Fin n → ℕ) (a : ℕ), PowerSeries.coeff a (∏ j ∈ range n, lin (c0 * κ⁻¹ ^ j))
      = ∑ I : Finset (Fin n), if I.card = a then (-c0) ^ I.card * (VV (tw κ⁻¹ I (yy q κ l)) / VV (yy q κ l)) else 0 := by
    intro l a
    have h0 := VV_ne hq hκ h l
    have h1 := congrArg (PowerSeries.coeff a) (idI c0 κ⁻¹ (yy q κ l))
    rw [PowerSeries.coeff_mul_C, map_sum] at h1
    rw [eq_div_of_mul_eq h0 h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow]
    by_cases ha : I.card = a
    · simp [ha, mul_div_assoc]
    · have : a ≠ I.card := fun h => ha h.symm
      simp [ha, this]
  rw [Finset.sum_comm]
  rw [← Finset.sum_congr rfl fun I _ => shift k I (fun l => p ^ (∑ i, l i) * (-c0) ^ I.card * (WB q κ d d' n l * (VV (tw κ⁻¹ I (yy q κ l)) / VV (yy q κ l))))]
  rw [Finset.sum_comm, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [PowerSeries.coeff_rescale, FF, PowerSeries.coeff_mk, Finset.mul_sum, Finset.mul_sum]
  have h2 : ∀ I : Finset (Fin n), (if I.card = x.1 then ∑ l ∈ piAntidiag univ x.2, p ^ (∑ i, l i) * (-c0) ^ I.card * (WB q κ d d' n l * (VV (tw κ⁻¹ I (yy q κ l)) / VV (yy q κ l))) else 0)
      = ∑ l ∈ piAntidiag univ x.2, (if I.card = x.1 then p ^ (∑ i, l i) * (-c0) ^ I.card * (WB q κ d d' n l * (VV (tw κ⁻¹ I (yy q κ l)) / VV (yy q κ l))) else 0) := by
    intro I; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun I _ => h2 I, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hl
  rw [hA l x.1, hl, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs <;> ring

theorem adj (P : ℕ → Prop) (i j : ℕ) (hij : i < j) (hi : P i) (hj : ¬ P j) : ∃ m, i ≤ m ∧ m < j ∧ P m ∧ ¬ P (m + 1) := by
  by_contra hcon
  push Not at hcon
  have : ∀ m, i ≤ m → m ≤ j → P m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact hi
    | succ m hm ih => intro h1; exact hcon m hm (by omega) (ih (by omega))
  exact hj (this j hij.le le_rfl)

/-- adjacent pair, the partition `l` constant between `i` and `j` -/
theorem adj' {n : ℕ} (l : Fin n → ℕ) (hl : Antitone l) (I : Finset (Fin n)) (i j : Fin n) (hij : i < j) (he : l i = l j)
    (hi : i ∈ I) (hj : j ∉ I) : ∃ a b : Fin n, a < b ∧ (b : ℕ) = a + 1 ∧ l a = l b ∧ a ∈ I ∧ b ∉ I := by
  obtain ⟨m, h1, h2, ⟨h3, h3'⟩, h4⟩ := adj (fun m => ∃ h : m < n, (⟨m, h⟩ : Fin n) ∈ I) i j hij ⟨i.2, hi⟩ (by rintro ⟨_, h⟩; exact hj h)
  have hm : m + 1 < n := by have := j.2; omega
  refine ⟨⟨m, h3⟩, ⟨m + 1, hm⟩, by simp, rfl, ?_, h3', fun h => h4 ⟨hm, h⟩⟩
  have a1 : l ⟨m, h3⟩ ≤ l i := hl (show i ≤ ⟨m, h3⟩ from h1)
  have a2 : l j ≤ l ⟨m + 1, hm⟩ := hl (show (⟨m + 1, hm⟩ : Fin n) ≤ j from h2)
  have a3 : l ⟨m + 1, hm⟩ ≤ l ⟨m, h3⟩ := hl (by simp)
  omega

theorem term_all {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d' : K) {n : ℕ} (L : Fin n → ℕ) (I : Finset (Fin n))
    (hd' : ∀ (i : Fin n) (e : ℕ), 1 - d' * q ^ e * κ ^ (i : ℕ) ≠ 0) :
    (if ∀ i ∈ I, 1 ≤ L i then WB q κ (κ⁻¹ ^ n) d' n (fun i => L i - if i ∈ I then 1 else 0) *
              (VV (tw κ⁻¹ I (yy q κ (fun i => L i - if i ∈ I then 1 else 0))) / VV (yy q κ (fun i => L i - if i ∈ I then 1 else 0))) else 0)
      = WB q κ (κ⁻¹ ^ n) d' n L * (VV (tw κ I (yy q κ L)) / VV (yy q κ L))
        * ∏ i ∈ I, (κ * (1 - κ⁻¹ ^ (n - 1) * yy q κ L i) / (1 - d' / q * yy q κ L i)) := by
  have zero1 : Antitone L → (∃ i j : Fin n, i < j ∧ L i = L j ∧ i ∈ I ∧ j ∉ I) → VV (tw κ I (yy q κ L)) = 0 := by
    rintro hL ⟨i, j, hij, he, hi, hj⟩
    obtain ⟨a, b, hab, hb, hl, ha, hb'⟩ := adj' L hL I i j hij he hi hj
    apply VV_zero _ a b hab
    simp only [tw, ha, hb', if_true, if_false, yy, hl, hb, pow_succ]; ring
  by_cases h1 : ∀ i ∈ I, 1 ≤ L i
  · rw [if_pos h1]
    set μ : Fin n → ℕ := fun i => L i - if i ∈ I then 1 else 0 with hμ
    have hlm : ∀ i, L i = μ i + if i ∈ I then 1 else 0 := by
      intro i
      by_cases hi : i ∈ I
      · have := h1 i hi; simp only [hμ, hi, if_true]; omega
      · simp [hμ, hi]
    by_cases hL : Antitone L
    · by_cases hM : Antitone μ
      · rw [WB, WB, if_pos hL, if_pos hM]
        exact term hq hκ h d' L μ I hL hM hlm hd'
      · rw [WB, if_neg hM, zero1 hL]
        · simp
        · unfold Antitone at hM
          push Not at hM
          obtain ⟨i, j, hij, hlt⟩ := hM
          have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
          have h2 := hL hij
          have h3 := hlm i
          have h4 := hlm j
          refine ⟨i, j, lt_of_le_of_ne hij hne, ?_, ?_, ?_⟩
          · split_ifs at h3 h4 <;> omega
          · by_contra hi; rw [if_neg hi] at h3; split_ifs at h4 <;> omega
          · intro hj; rw [if_pos hj] at h4; split_ifs at h3 <;> omega
    · rw [WB, WB, if_neg hL]
      by_cases hM : Antitone μ
      · have : VV (tw κ⁻¹ I (yy q κ μ)) = 0 := by
          unfold Antitone at hL
          push Not at hL
          obtain ⟨i, j, hij, hlt⟩ := hL
          have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
          have h2 := hM hij
          have h3 := hlm i
          have h4 := hlm j
          have hi : i ∉ I := by intro hi; rw [if_pos hi] at h3; split_ifs at h4 <;> omega
          have hj : j ∈ I := by by_contra hj; rw [if_neg hj] at h4; split_ifs at h3 <;> omega
          obtain ⟨a, b, hab, hb, hl, ha, hb'⟩ := adj' μ hM Iᶜ i j (lt_of_le_of_ne hij hne)
            (by rw [if_neg hi] at h3; rw [if_pos hj] at h4; omega) (by simpa using hi) (by simpa using hj)
          simp only [Finset.mem_compl, not_not] at ha hb'
          apply VV_zero _ a b hab
          simp only [tw, ha, hb', if_true, if_false, yy, hl, hb, pow_succ]
          field_simp
        rw [this]; simp
      · rw [if_neg hM]; simp
  · rw [if_neg h1]
    push Not at h1
    obtain ⟨i, hi, hi0⟩ := h1
    have hi0' : L i = 0 := by omega
    by_cases hL : Antitone L
    · have hn := i.2
      let z : Fin n := ⟨n - 1, by omega⟩
      have hiz : i ≤ z := by show (i : ℕ) ≤ n - 1; omega
      have hz0 : L z = 0 := by have := hL hiz; omega
      by_cases hz : z ∈ I
      · rw [Finset.prod_eq_zero hz]
        · simp
        · have : κ⁻¹ ^ (n - 1) * yy q κ L z = 1 := by
            rw [yy, hz0, pow_zero, one_mul]
            show κ⁻¹ ^ (n - 1) * κ ^ (n - 1) = 1
            rw [← mul_pow, inv_mul_cancel₀ hκ, one_pow]
          rw [this]; simp
      · rw [zero1 hL ⟨i, z, lt_of_le_of_ne hiz (fun he => hz (he ▸ hi)), by omega, hi, hz⟩]
        simp
    · rw [WB, if_neg hL]; simp

theorem Ssum {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d' : K) {n : ℕ} (L : Fin n → ℕ)
    (hd' : ∀ (i : Fin n), 1 - d' / q * yy q κ L i ≠ 0) :
    ∑ I : Finset (Fin n), (∏ i ∈ I, (-1 * ((1 - κ⁻¹ ^ (n - 1) * yy q κ L i) / (1 - d' / q * yy q κ L i)))) * VV (tw κ I (yy q κ L))
      = q ^ (∑ i, L i) * ∑ I : Finset (Fin n), (∏ i ∈ I, (-(d' / q) * ((1 - κ⁻¹ ^ (n - 1) * yy q κ L i) / (1 - d' / q * yy q κ L i))))
        * VV (tw κ I (yy q κ L)) := by
  set β := d' / q with hβ
  set α := κ⁻¹ ^ (n - 1) with hα
  have hk1 : ∀ k : ℕ, k + 1 = n → α * κ ^ k = 1 := by
    intro k hk
    have : n - 1 = k := by omega
    rw [hα, this, ← mul_pow, inv_mul_cancel₀ hκ, one_pow]
  have gen : ∀ Y : K, (∏ i, (1 - β * yy q κ L i)) * ∑ I : Finset (Fin n), (∏ i ∈ I, (Y * ((1 - α * yy q κ L i) / (1 - β * yy q κ L i)))) * VV (tw κ I (yy q κ L))
      = (Matrix.of fun i k : Fin n => yy q κ L i ^ (k : ℕ) * ((1 + Y * κ ^ (k : ℕ)) + (-(β + Y * α * κ ^ (k : ℕ))) * yy q κ L i)).det := by
    intro Y
    have h1 := det_sum (yy q κ L) (fun i => Y * ((1 - α * yy q κ L i) / (1 - β * yy q κ L i))) κ
    have h2 : ∑ I : Finset (Fin n), (∏ i ∈ I, (Y * ((1 - α * yy q κ L i) / (1 - β * yy q κ L i)))) * VV (tw κ I (yy q κ L))
      = ∑ I : Finset (Fin n), (∏ i ∈ I, (Y * ((1 - α * yy q κ L i) / (1 - β * yy q κ L i)))) * (Matrix.vandermonde (fun i => if i ∈ I then κ * yy q κ L i else yy q κ L i)).det := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [VV_det]; rfl
    rw [h2, h1, ← Matrix.det_mul_column]
    congr 1
    ext i k
    simp only [Matrix.of_apply]
    have := hd' i
    field_simp
    ring
  have g1 := gen (-1)
  have g2 := gen (-β)
  rw [det_up (yy q κ L) (fun k => 1 + (-1) * κ ^ k) (fun k => -(β + (-1) * α * κ ^ k)) (by simp)] at g1
  rw [det_low (yy q κ L) (fun k => 1 + (-β) * κ ^ k) (fun k => -(β + (-β) * α * κ ^ k)) (by
    intro k hk
    have := hk1 k hk
    linear_combination β * this)] at g2
  have hP : ∏ i, (1 - β * yy q κ L i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd' i
  have key : (∏ k : Fin n, (-(β + (-1) * α * κ ^ (k : ℕ)))) * ∏ i, yy q κ L i
      = q ^ (∑ i, L i) * ∏ k : Fin n, (1 + (-β) * κ ^ (k : ℕ)) := by
    have k1 : ∏ i, yy q κ L i = q ^ (∑ i, L i) * ∏ i : Fin n, κ ^ (i : ℕ) := by
      simp only [yy, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have k2 : ∏ k : Fin n, (-(β + (-1) * α * κ ^ (k : ℕ))) = ∏ k : Fin n, (κ⁻¹ ^ (k : ℕ) - β) := by
      rw [← Finset.prod_range (fun k => (-(β + (-1) * α * κ ^ k))), ← Finset.prod_range (fun k => (κ⁻¹ ^ k - β)),
        ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have : α * κ ^ (n - 1 - k) = κ⁻¹ ^ k := by
        have e : n - 1 = (n - 1 - k) + k := by omega
        rw [hα]
        nth_rewrite 1 [e]
        rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hκ, one_pow, one_mul]
      linear_combination this
    have k3 : (∏ k : Fin n, (κ⁻¹ ^ (k : ℕ) - β)) * ∏ i : Fin n, κ ^ (i : ℕ) = ∏ k : Fin n, (1 + (-β) * κ ^ (k : ℕ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      have : κ⁻¹ ^ (k : ℕ) * κ ^ (k : ℕ) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hκ, one_pow]
      linear_combination this
    rw [k1, k2, ← k3]; ring
  apply mul_left_cancel₀ hP
  rw [g1, mul_left_comm, g2, VV_det]
  linear_combination VV (yy q κ L) * key

theorem qshift {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d' : K) (n : ℕ)
    (hd' : ∀ (i : Fin n) (e : ℕ), 1 - d' * q ^ e * κ ^ (i : ℕ) ≠ 0) (hd'' : ∀ (i : Fin n), 1 - d' / q * κ ^ (i : ℕ) ≠ 0) :
    (∏ j ∈ range n, lin (κ⁻¹ ^ (j + 1))) * FF q κ (κ⁻¹ ^ n) d' n
      = (∏ j ∈ range n, lin (d' * κ⁻¹ ^ (j + 1))) * PowerSeries.rescale q (FF q κ (κ⁻¹ ^ n) d' n) := by
  ext k
  have e1 : ∏ j ∈ range n, lin (κ⁻¹ ^ (j + 1)) = ∏ j ∈ range n, lin (κ⁻¹ * κ⁻¹ ^ j) :=
    Finset.prod_congr rfl fun j _ => by rw [pow_succ']
  have e2 : ∏ j ∈ range n, lin (d' * κ⁻¹ ^ (j + 1)) = ∏ j ∈ range n, lin (d' * κ⁻¹ * κ⁻¹ ^ j) :=
    Finset.prod_congr rfl fun j _ => by rw [pow_succ', mul_assoc]
  have e3 : FF q κ (κ⁻¹ ^ n) d' n = PowerSeries.rescale 1 (FF q κ (κ⁻¹ ^ n) d' n) := by
    rw [PowerSeries.rescale_one]; rfl
  rw [e1, e2]
  nth_rewrite 1 [e3]
  rw [coeff_side hq hκ h, coeff_side hq hκ h]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hdL : ∀ i : Fin n, 1 - d' / q * yy q κ L i ≠ 0 := by
    intro i
    rcases Nat.eq_zero_or_pos (L i) with h0 | h0
    · rw [yy, h0, pow_zero, one_mul]; exact hd'' i
    · obtain ⟨e, he⟩ : ∃ e, L i = e + 1 := ⟨L i - 1, by omega⟩
      have := hd' i e
      have h2 : d' / q * yy q κ L i = d' * q ^ e * κ ^ (i : ℕ) := by
        rw [yy, he, pow_succ]; field_simp
      rwa [h2]
  have hS := Ssum hq hκ h d' L hdL
  have conv : ∀ (c0 p : K) (hp : p ≠ 0), ∑ I : Finset (Fin n),
          (if ∀ i ∈ I, 1 ≤ L i then p ^ (∑ i, (L i - if i ∈ I then 1 else 0)) * (-c0) ^ I.card *
            (WB q κ (κ⁻¹ ^ n) d' n (fun i => L i - if i ∈ I then 1 else 0) *
              (VV (tw κ⁻¹ I (yy q κ (fun i => L i - if i ∈ I then 1 else 0))) / VV (yy q κ (fun i => L i - if i ∈ I then 1 else 0)))) else 0)
      = WB q κ (κ⁻¹ ^ n) d' n L / VV (yy q κ L) * p ^ (∑ i, L i) * ∑ I : Finset (Fin n),
        (∏ i ∈ I, (-(c0 * κ / p) * ((1 - κ⁻¹ ^ (n - 1) * yy q κ L i) / (1 - d' / q * yy q κ L i)))) * VV (tw κ I (yy q κ L)) := by
    intro c0 p hp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have t1 := term_all hq hκ h d' L I hd'
    have t2 : (if ∀ i ∈ I, 1 ≤ L i then p ^ (∑ i, (L i - if i ∈ I then 1 else 0)) * (-c0) ^ I.card *
            (WB q κ (κ⁻¹ ^ n) d' n (fun i => L i - if i ∈ I then 1 else 0) *
              (VV (tw κ⁻¹ I (yy q κ (fun i => L i - if i ∈ I then 1 else 0))) / VV (yy q κ (fun i => L i - if i ∈ I then 1 else 0)))) else 0)
        = p ^ (∑ i, L i) * (p⁻¹) ^ I.card * (-c0) ^ I.card * (if ∀ i ∈ I, 1 ≤ L i then
            (WB q κ (κ⁻¹ ^ n) d' n (fun i => L i - if i ∈ I then 1 else 0) *
              (VV (tw κ⁻¹ I (yy q κ (fun i => L i - if i ∈ I then 1 else 0))) / VV (yy q κ (fun i => L i - if i ∈ I then 1 else 0)))) else 0) := by
      split_ifs with hI
      · have hs : ∑ i, L i = ∑ i, (L i - if i ∈ I then 1 else 0) + I.card := by
          rw [← sum_ind I, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ I
          · have := hI i hi; simp only [hi, if_true]; omega
          · simp [hi]
        have : p ^ (∑ i, L i) * (p⁻¹) ^ I.card = p ^ (∑ i, (L i - if i ∈ I then 1 else 0)) := by
          rw [hs, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hp, one_pow, mul_one]
        rw [this]
      · simp
    rw [t2, t1]
    have t3 : ∏ i ∈ I, (-(c0 * κ / p) * ((1 - κ⁻¹ ^ (n - 1) * yy q κ L i) / (1 - d' / q * yy q κ L i)))
        = (p⁻¹) ^ I.card * (-c0) ^ I.card * ∏ i ∈ I, (κ * (1 - κ⁻¹ ^ (n - 1) * yy q κ L i) / (1 - d' / q * yy q κ L i)) := by
      rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      ring
    rw [t3]; ring
  rw [conv κ⁻¹ 1 one_ne_zero, conv (d' * κ⁻¹) q hq]
  have c1 : -(κ⁻¹ * κ / 1) = (-1 : K) := by rw [inv_mul_cancel₀ hκ]; simp
  have c2 : -(d' * κ⁻¹ * κ / q) = -(d' / q) := by rw [mul_assoc, inv_mul_cancel₀ hκ, mul_one]
  rw [c1, c2, hS, one_pow]; ring

end sums

section nek
variable {K : Type*} [Field K]

theorem tel (f : ℕ → K) (l : ℕ → ℕ) (hl : Antitone l) (i n : ℕ) (hin : i ≤ n) :
    ∏ j ∈ Ico i n, ∏ m ∈ range (l j - l (j + 1)), f (l (j + 1) + m) = ∏ e ∈ range (l i - l n), f (l n + e) := by
  induction n, hin using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn, ih]
    have h1 := hl hn
    have h2 := hl (Nat.le_succ n)
    have h3 : l i - l (n + 1) = (l n - l (n + 1)) + (l i - l n) := by
      simp only [Nat.succ_eq_add_one] at h2; omega
    rw [h3, Finset.prod_range_add, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    congr 1
    simp only [Nat.succ_eq_add_one] at h2; omega

theorem swap (F : ℕ → ℕ → K) (n : ℕ) :
    ∏ j ∈ range n, ∏ i ∈ range (j + 1), F i j = ∏ i ∈ range n, ∏ j ∈ Ico i n, F i j := by
  apply Finset.prod_comm'
  intro x y; simp; omega

/-- product over boxes, `l` with at most `n` nonzero rows -/
theorem boxes (G : ℕ → ℕ → K) (l : ℕ → ℕ) (hl : Antitone l) (n : ℕ) (hn : l n = 0) :
    ∏ j ∈ range n, ∏ i ∈ range (j + 1), ∏ m ∈ range (l j - l (j + 1)), G (l (j + 1) + m) (j - i)
      = ∏ i ∈ range n, ∏ e ∈ range (l i), G e i := by
  have h1 : ∀ j ∈ range n, ∏ i ∈ range (j + 1), ∏ m ∈ range (l j - l (j + 1)), G (l (j + 1) + m) (j - i)
      = ∏ i ∈ range (j + 1), ∏ m ∈ range (l j - l (j + 1)), G (l (j + 1) + m) i := by
    intro j _
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h2 : j - (j + 1 - 1 - i) = i := by have := Finset.mem_range.1 hi; omega
    rw [h2]
  rw [Finset.prod_congr rfl h1, swap]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [tel (fun e => G e i) l hl i n (Finset.mem_range.1 hi).le, hn]
  simp

def bracket0 (v s : K) (n : ℕ) : K := ∏ m ∈ range n, ((v * s ^ m)⁻¹ - v * s ^ m)

def nekL (l l' : ℕ → ℕ) (n n' : ℕ) (v s r : K) : K :=
  (∏ j ∈ range n, ∏ i ∈ range (j + 1),
      bracket0 (v * s ^ (-(l' i : ℤ) + l (j + 1)) * r ^ (-(i : ℤ) + j)) s (l j - l (j + 1))) *
  ∏ j ∈ range n', ∏ i ∈ range (j + 1),
      bracket0 (v * s ^ ((l i : ℤ) - l' j) * r ^ ((i : ℤ) - j - 1)) s (l' j - l' (j + 1))

theorem nek_num2 (l : ℕ → ℕ) (hl : Antitone l) (n : ℕ) (hn : l n = 0) (v s r : K) (hs : s ≠ 0) (hr : r ≠ 0) :
    nekL l (fun _ => 0) n 0 v s r = ∏ i ∈ range n, ∏ e ∈ range (l i), ((v * s ^ e * r ^ i)⁻¹ - v * s ^ e * r ^ i) := by
  rw [← boxes (fun e i => (v * s ^ e * r ^ i)⁻¹ - v * s ^ e * r ^ i) l hl n hn]
  simp only [nekL, range_zero, Finset.prod_empty, mul_one, bracket0]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun m _ => ?_
  have h1 : v * s ^ (-((0 : ℕ) : ℤ) + l (j + 1)) * r ^ (-(i : ℤ) + j) * s ^ m = v * s ^ (l (j + 1) + m) * r ^ (j - i) := by
    have h2 : (-(i : ℤ) + j) = ((j - i : ℕ) : ℤ) := by have := Finset.mem_range.1 hi; omega
    rw [h2, zpow_natCast]
    simp only [Nat.cast_zero, neg_zero, zero_add, zpow_natCast, pow_add]
    ring
  rw [h1]

theorem nek_num1 (l : ℕ → ℕ) (hl : Antitone l) (n : ℕ) (hn : l n = 0) (v s r : K) (hs : s ≠ 0) (hr : r ≠ 0) :
    nekL (fun _ => 0) l 0 n v s r = ∏ i ∈ range n, ∏ e ∈ range (l i),
      ((v / (s ^ (e + 1) * r ^ (i + 1)))⁻¹ - v / (s ^ (e + 1) * r ^ (i + 1))) := by
  rw [← boxes (fun e i => (v / (s ^ (e + 1) * r ^ (i + 1)))⁻¹ - v / (s ^ (e + 1) * r ^ (i + 1))) l hl n hn]
  simp only [nekL, range_zero, Finset.prod_empty, one_mul, bracket0]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun m hm => ?_
  have h1 : v * s ^ (((0 : ℕ) : ℤ) - l j) * r ^ ((i : ℤ) - j - 1) * s ^ (l j - l (j + 1) - 1 - m)
      = v / (s ^ (l (j + 1) + m + 1) * r ^ (j - i + 1)) := by
    have h2 : ((i : ℤ) - j - 1) = -((j - i + 1 : ℕ) : ℤ) := by have := Finset.mem_range.1 hi; omega
    have h3 : s ^ (((0 : ℕ) : ℤ) - l j) * s ^ (l j - l (j + 1) - 1 - m) = (s ^ (l (j + 1) + m + 1))⁻¹ := by
      rw [← zpow_natCast s (l j - l (j + 1) - 1 - m), ← zpow_add₀ hs, ← zpow_natCast, ← zpow_neg]
      congr 1
      have := Finset.mem_range.1 hm
      omega
    rw [h2, zpow_neg, zpow_natCast, mul_right_comm, mul_assoc v, h3]
    field_simp
  rw [h1]

theorem nek_den (l : ℕ → ℕ) (hl : Antitone l) (n : ℕ) (s r : K) (hs : s ≠ 0) (hr : r ≠ 0) :
    nekL l l n n 1 s r * ∏ i ∈ range n, ∏ j ∈ Ico i n, ∏ m ∈ range (l j - l (j + 1)), (s * r)
      = ∏ i ∈ range n, ∏ j ∈ Ico i n, ∏ m ∈ range (l j - l (j + 1)),
        hh (s ^ 2) (r ^ 2) (l i - (l (j + 1) + m) - 1) (j - i) := by
  rw [nekL, swap, swap, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hij := (Finset.mem_Ico.1 hj).1
  have hlij := hl hij
  have hlj := hl (Nat.le_succ j)
  simp only [Nat.succ_eq_add_one] at hlj
  rw [bracket0, bracket0, ← Finset.prod_range_reflect (fun m => ((1 * s ^ ((l i : ℤ) - l j) * r ^ ((i : ℤ) - j - 1) * s ^ m)⁻¹ - _)),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  obtain ⟨e, he⟩ : ∃ e, e = l i - (l (j + 1) + m) - 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = j - i := ⟨_, rfl⟩
  rw [← he, ← hk]
  have h1 : 1 * s ^ (-(l i : ℤ) + l (j + 1)) * r ^ (-(i : ℤ) + j) * s ^ m = (s ^ (e + 1))⁻¹ * r ^ k := by
    have h2 : (-(i : ℤ) + j) = ((k : ℕ) : ℤ) := by omega
    have h3 : s ^ (-(l i : ℤ) + l (j + 1)) * s ^ m = (s ^ (e + 1))⁻¹ := by
      rw [← zpow_natCast s m, ← zpow_add₀ hs, ← zpow_natCast, ← zpow_neg]
      congr 1; omega
    rw [h2, zpow_natCast, mul_right_comm, one_mul, h3]
  have h1' : 1 * s ^ ((l i : ℤ) - l j) * r ^ ((i : ℤ) - j - 1) * s ^ (l j - l (j + 1) - 1 - m) = s ^ e * (r ^ (k + 1))⁻¹ := by
    have h2 : ((i : ℤ) - j - 1) = -((k + 1 : ℕ) : ℤ) := by omega
    have h3 : s ^ ((l i : ℤ) - l j) * s ^ (l j - l (j + 1) - 1 - m) = s ^ e := by
      rw [← zpow_natCast s (l j - l (j + 1) - 1 - m), ← zpow_add₀ hs, ← zpow_natCast]
      congr 1; omega
    rw [h2, zpow_neg, zpow_natCast, mul_right_comm, one_mul, h3]
  rw [h1, h1', hh]
  have a1 := pow_ne_zero e hs
  have a2 := pow_ne_zero k hr
  rw [show (s ^ 2) ^ (e + 1) = (s ^ e) ^ 2 * s ^ 2 by ring, show (s ^ 2) ^ e = (s ^ e) ^ 2 by ring,
    show (r ^ 2) ^ (k + 1) = (r ^ k) ^ 2 * r ^ 2 by ring, show (r ^ 2) ^ k = (r ^ k) ^ 2 by ring, pow_succ s e, pow_succ r k]
  generalize s ^ e = E at *
  generalize r ^ k = T at *
  field_simp
  try ring

def den (q κ : K) (l : ℕ → ℕ) (n : ℕ) : K := ∏ i ∈ range n, ∏ j ∈ Ico i n, ∏ m ∈ range (l j - l (j + 1)),
        hh q κ (l i - (l (j + 1) + m) - 1) (j - i)

def WW (q κ d d' : K) (l : ℕ → ℕ) (n : ℕ) : K := (∏ i ∈ range n, ∏ e ∈ range (l i), NN q κ d d' e i) / den q κ l n

theorem weight_eq (l : ℕ → ℕ) (hl : Antitone l) (n : ℕ) (hn : l n = 0) (s r b d d' : K) (hs : s ≠ 0) (hr : r ≠ 0)
    (hb : b ≠ 0) (hd : d ≠ 0) (hd' : d' ≠ 0) :
    nekL (fun _ => 0) l 0 n (s * r * b / d / b) s r * nekL l (fun _ => 0) n 0 (b / (b / d')) s r / nekL l l n n 1 s r
      * (b * d * d' / (s * r * b)) ^ (∑ i ∈ range n, l i) = WW (s ^ 2) (r ^ 2) (d ^ 2) (d' ^ 2) l n := by
  rw [nek_num1 l hl n hn _ s r hs hr, nek_num2 l hl n hn _ s r hs hr, WW, den, ← nek_den l hl n s r hs hr]
  have h1 : ∏ i ∈ range n, ∏ j ∈ Ico i n, ∏ m ∈ range (l j - l (j + 1)), (s * r)
      = ∏ i ∈ range n, ∏ e ∈ range (l i), (s * r) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [tel (fun _ => s * r) l hl i n (Finset.mem_range.1 hi).le, hn]; simp
  have h2 : (b * d * d' / (s * r * b)) ^ (∑ i ∈ range n, l i) = ∏ i ∈ range n, ∏ e ∈ range (l i), (b * d * d' / (s * r * b)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_const, Finset.card_range]
  rw [h1, h2]
  have h3 : (∏ i ∈ range n, ∏ e ∈ range (l i), ((s * r * b / d / b / (s ^ (e + 1) * r ^ (i + 1)))⁻¹ - s * r * b / d / b / (s ^ (e + 1) * r ^ (i + 1))))
      * (∏ i ∈ range n, ∏ e ∈ range (l i), ((b / (b / d') * s ^ e * r ^ i)⁻¹ - b / (b / d') * s ^ e * r ^ i))
      * (∏ i ∈ range n, ∏ e ∈ range (l i), (b * d * d' / (s * r * b))) * (∏ i ∈ range n, ∏ e ∈ range (l i), (s * r))
      = ∏ i ∈ range n, ∏ e ∈ range (l i), NN (s ^ 2) (r ^ 2) (d ^ 2) (d' ^ 2) e i := by
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
    have a1 := pow_ne_zero e hs
    have a2 := pow_ne_zero i hr
    rw [NN, ← pow_mul, ← pow_mul, pow_mul', pow_mul', pow_succ, pow_succ]
    simp only [pow_two]
    generalize s ^ e = E at *
    generalize r ^ i = T at *
    field_simp
    try ring
  have h4 : ∏ i ∈ range n, ∏ e ∈ range (l i), (s * r) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => mul_ne_zero hs hr
  rw [← h3, mul_div_mul_right _ _ h4]
  ring

end nek

section regroup
variable {K : Type*} [Field K]

theorem inner_prod {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (k a b L : ℕ) (hab : a ≤ b) (hbL : b ≤ L) :
    ∏ m ∈ range (b - a), hh q κ (L - (a + m) - 1) k = HH q κ k (L - a) / HH q κ k (L - b) := by
  rw [eq_div_iff (HH_ne hq hκ h k _)]
  have h1 : L - a = (L - b) + (b - a) := by omega
  rw [h1, HH, HH, Finset.prod_range_add, mul_comm]
  congr 1
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun m hm => ?_
  have := Finset.mem_range.1 hm
  congr 1; omega

theorem den_row {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (l : ℕ → ℕ) (hl : Antitone l) (n : ℕ) (hn : l n = 0)
    (i : ℕ) (hi : i < n) :
    ∏ j ∈ Ico i n, ∏ m ∈ range (l j - l (j + 1)), hh q κ (l i - (l (j + 1) + m) - 1) (j - i)
      = HH q κ (n - 1 - i) (l i) * ∏ j ∈ Ico (i + 1) n, (PP q κ (j - i) (l i - l j))⁻¹ := by
  have h1 : ∀ j ∈ Ico i n, ∏ m ∈ range (l j - l (j + 1)), hh q κ (l i - (l (j + 1) + m) - 1) (j - i)
      = HH q κ (j - i) (l i - l (j + 1)) / HH q κ (j - i) (l i - l j) := by
    intro j hj
    exact inner_prod hq hκ h _ _ _ _ (hl (Nat.le_succ j)) (hl (Finset.mem_Ico.1 hj).1)
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib]
  have h2 : ∏ j ∈ Ico i n, HH q κ (j - i) (l i - l (j + 1)) = ∏ j ∈ Ico (i + 1) (n + 1), HH q κ (j - 1 - i) (l i - l j) := by
    rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
    have : n + 1 - (i + 1) = n - i := by omega
    rw [this]
    refine Finset.prod_congr rfl fun x _ => ?_
    have a1 : i + 1 + x - 1 - i = i + x - i := by omega
    have a2 : i + 1 + x = i + x + 1 := by omega
    rw [a1, a2]
  rw [h2, Finset.prod_Ico_succ_top (by omega), Finset.prod_eq_prod_Ico_succ_bot hi, hn]
  have h3 : HH q κ (i - i) (l i - l i) = 1 := by simp [HH]
  rw [h3, one_mul, Nat.sub_zero, mul_comm (∏ j ∈ Ico (i + 1) n, HH q κ (j - 1 - i) (l i - l j)), mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [PP, inv_div]
  have : j - 1 - i = j - i - 1 := by omega
  rw [this]

theorem WW_eq_WF {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d d' : K) (l : ℕ → ℕ) (hl : Antitone l) (n : ℕ) (hn : l n = 0) :
    WW q κ d d' l n = WF q κ d d' n (fun i : Fin n => l i) := by
  have h1 : den q κ l n = ∏ i ∈ range n, (HH q κ (n - 1 - i) (l i) * ∏ j ∈ Ico (i + 1) n, (PP q κ (j - i) (l i - l j))⁻¹) :=
    Finset.prod_congr rfl fun i hi => den_row hq hκ h l hl n hn i (Finset.mem_range.1 hi)
  rw [WW, h1, ← Finset.prod_div_distrib, WF, ← Finset.prod_mul_distrib, Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : ∏ j ∈ Ioi i, PP q κ ((j : ℕ) - i) (l i - l j) = ∏ j ∈ Ico ((i : ℕ) + 1) n, PP q κ (j - i) (l i - l j) := by
    have h3 : (Ioi i).map Fin.valEmbedding = Ico ((i : ℕ) + 1) n := by
      rw [Fin.map_valEmbedding_Ioi]; ext x; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
    rw [← h3, Finset.prod_map]; rfl
  rw [h2, SS, Finset.prod_inv_distrib]
  field_simp

theorem WW_ext (q κ d d' : K) (l : ℕ → ℕ) (hl : Antitone l) (m n : ℕ) (hmn : m ≤ n) (hm : l m = 0) :
    WW q κ d d' l n = WW q κ d d' l m := by
  have h0 : ∀ j, m ≤ j → l j = 0 := fun j hj => by have := hl hj; omega
  have hsub : range m ⊆ range n := fun x hx => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) hmn)
  rw [WW, WW, den, den]
  congr 1
  · symm
    apply Finset.prod_subset hsub
    intro x _ hx
    rw [h0 x (by simpa using hx)]; simp
  · symm
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun i _ => ?_
      apply Finset.prod_subset
      · intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
      · intro x hx hx'
        rw [Finset.mem_Ico] at hx hx'
        rw [h0 x (by omega)]; simp
    · intro x _ hx
      apply Finset.prod_eq_one
      intro j hj
      rw [h0 j (by have := (Finset.mem_Ico.1 hj).1; simp at hx; omega)]; simp

end regroup

section young

theorem rowLen_zero_iff (Y : YoungDiagram) (j : ℕ) : Y.rowLen j = 0 ↔ Y.colLen 0 ≤ j := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen (μ := Y) (i := j) (j := 0)
  have h2 := YoungDiagram.mem_iff_lt_colLen (μ := Y) (i := j) (j := 0)
  rw [h1] at h2
  omega

theorem rowLen_anti' (Y : YoungDiagram) : Antitone Y.rowLen := fun _ _ h => Y.rowLen_anti _ _ h

def size (Y : YoungDiagram) : ℕ := ∑ p ∈ range (Y.colLen 0), Y.rowLen p

theorem size_eq (Y : YoungDiagram) (n : ℕ) (hn : Y.colLen 0 ≤ n) : ∑ p ∈ range n, Y.rowLen p = size Y := by
  symm
  apply Finset.sum_subset
  · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
  · intro x _ hx
    exact (rowLen_zero_iff Y x).2 (by simpa using hx)

theorem colLen_le_size (Y : YoungDiagram) : Y.colLen 0 ≤ size Y := by
  have : ∑ p ∈ range (Y.colLen 0), 1 ≤ size Y := by
    refine Finset.sum_le_sum fun p hp => ?_
    have h1 := (rowLen_zero_iff Y p).not.2 (by simpa using hp)
    omega
  simpa using this

theorem rows_inj (Y Z : YoungDiagram) (n : ℕ) (hY : Y.colLen 0 ≤ n) (hZ : Z.colLen 0 ≤ n)
    (h : ∀ i : Fin n, Y.rowLen i = Z.rowLen i) : Y = Z := by
  have h1 : ∀ i, Y.rowLen i = Z.rowLen i := by
    intro i
    by_cases hi : i < n
    · exact h ⟨i, hi⟩
    · rw [(rowLen_zero_iff Y i).2 (by omega), (rowLen_zero_iff Z i).2 (by omega)]
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, h1]

theorem exists_young {n : ℕ} (l : Fin n → ℕ) (hl : Antitone l) :
    ∃ Y : YoungDiagram, Y.colLen 0 ≤ n ∧ ∀ i : Fin n, Y.rowLen i = l i := by
  classical
  let Y : YoungDiagram :=
    { cells := (range n ×ˢ range (∑ i, l i)).filter (fun c => ∃ h : c.1 < n, c.2 < l ⟨c.1, h⟩)
      isLowerSet := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ hab hc
        have h1 : a' ≤ a := hab.1
        have h2 : b' ≤ b := hab.2
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hc ⊢
        obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hc
        have h7 : l ⟨a, h5⟩ ≤ l ⟨a', by omega⟩ := hl (show (⟨a', _⟩ : Fin n) ≤ ⟨a, h5⟩ from h1)
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩ }
  have hmem : ∀ a b : ℕ, (a, b) ∈ Y ↔ ∃ h : a < n, b < l ⟨a, h⟩ := by
    intro a b
    rw [← YoungDiagram.mem_cells]
    simp only [Y, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h, h'⟩
      refine ⟨⟨h, lt_of_lt_of_le h' ?_⟩, h, h'⟩
      exact Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  refine ⟨Y, ?_, ?_⟩
  · by_contra hcon
    have h1 := (YoungDiagram.mem_iff_lt_colLen (μ := Y) (i := n) (j := 0)).2 (by omega)
    obtain ⟨h2, _⟩ := (hmem _ _).1 h1
    exact lt_irrefl _ h2
  · intro i
    have h1 : ∀ j, j < Y.rowLen i ↔ j < l i := by
      intro j
      rw [← YoungDiagram.mem_iff_lt_rowLen, hmem]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩
    have a1 := h1 (l i)
    have a2 := h1 (Y.rowLen i)
    omega

abbrev YS (k : ℕ) := {Y : YoungDiagram // size Y = k}

theorem size_fin (Y : YoungDiagram) (n : ℕ) (hn : Y.colLen 0 ≤ n) : ∑ i : Fin n, Y.rowLen i = size Y := by
  rw [← size_eq Y n hn, Finset.sum_range]

instance (k : ℕ) : Finite (YS k) := by
  have h1 : ∀ Y : YS k, Y.1.colLen 0 ≤ k := fun Y => by
    have := colLen_le_size Y.1
    have h := Y.2
    omega
  let f : YS k → piAntidiag (univ : Finset (Fin k)) k := fun Y => ⟨fun i => Y.1.rowLen i, by
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true]
    rw [size_fin Y.1 k (h1 Y)]; exact Y.2⟩
  apply Finite.of_injective f
  intro Y Z h
  apply Subtype.ext
  apply rows_inj _ _ k (h1 Y) (h1 Z)
  intro i
  have := congrArg (fun g => (g : piAntidiag (univ : Finset (Fin k)) k).1 i) h
  exact this

noncomputable instance (k : ℕ) : Fintype (YS k) := Fintype.ofFinite _

variable {K : Type*} [Field K]

noncomputable def FY (q κ d d' : K) : PowerSeries K :=
  PowerSeries.mk fun k => ∑ Y : YS k, WW q κ d d' Y.1.rowLen (Y.1.colLen 0)

theorem FY_eq_FF {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d' : K) (n : ℕ) :
    FY q κ (κ⁻¹ ^ n) d' = FF q κ (κ⁻¹ ^ n) d' n := by
  classical
  ext k
  rw [FY, FF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have h1 : ∑ Y : YS k, WW q κ (κ⁻¹ ^ n) d' Y.1.rowLen (Y.1.colLen 0)
      = ∑ Y ∈ (univ : Finset (YS k)).filter (fun Y => Y.1.colLen 0 ≤ n), WW q κ (κ⁻¹ ^ n) d' Y.1.rowLen (Y.1.colLen 0) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro Y _ hY
    have hY' : n < Y.1.colLen 0 := by simpa using hY
    rw [WW, Finset.prod_eq_zero (Finset.mem_range.2 hY'), zero_div]
    have h2 := (rowLen_zero_iff Y.1 n).not.2 (by omega)
    apply Finset.prod_eq_zero (Finset.mem_range.2 (Nat.pos_of_ne_zero h2))
    rw [NN, pow_zero, mul_one, ← mul_pow, inv_mul_cancel₀ hκ, one_pow, sub_self, zero_mul, zero_div]
  have h2 : ∑ l ∈ piAntidiag (univ : Finset (Fin n)) k, WB q κ (κ⁻¹ ^ n) d' n l
      = ∑ l ∈ (piAntidiag (univ : Finset (Fin n)) k).filter (fun l => Antitone l), WF q κ (κ⁻¹ ^ n) d' n l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold WB; split_ifs <;> rfl
  rw [h1, h2]
  refine Finset.sum_bij (fun (Y : YS k) _ => fun i : Fin n => Y.1.rowLen i) ?_ ?_ ?_ ?_
  · intro Y hY
    have hY' : Y.1.colLen 0 ≤ n := by simpa using hY
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true]
    exact ⟨by rw [size_fin Y.1 n hY']; exact Y.2, fun i j hij => rowLen_anti' Y.1 hij⟩
  · intro Y hY Z hZ hYZ
    exact Subtype.ext (rows_inj _ _ n (by simpa using hY) (by simpa using hZ) fun i => congrFun hYZ i)
  · intro l hl
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hl
    obtain ⟨Y, hY, hYl⟩ := exists_young l hl.2
    refine ⟨⟨Y, ?_⟩, by simpa using hY, funext hYl⟩
    rw [← size_fin Y n hY, ← hl.1]
    exact Finset.sum_congr rfl fun i _ => hYl i
  · intro Y hY
    have hY' : Y.1.colLen 0 ≤ n := by simpa using hY
    rw [← WW_ext q κ _ d' Y.1.rowLen (rowLen_anti' Y.1) _ n hY' ((rowLen_zero_iff _ _).2 le_rfl)]
    exact WW_eq_WF hq hκ h _ d' _ (rowLen_anti' Y.1) n ((rowLen_zero_iff _ _).2 hY')

theorem FF_const (q κ d d' : K) (n : ℕ) : PowerSeries.constantCoeff (FF q κ d d' n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, FF, PowerSeries.coeff_mk]
  have h1 : piAntidiag (univ : Finset (Fin n)) 0 = {0} := by
    ext l; simp [mem_piAntidiag, funext_iff]
  rw [h1, Finset.sum_singleton, WB, if_pos (show Antitone (0 : Fin n → ℕ) from fun _ _ _ => le_rfl)]
  simp [WF, SS, PP, HH]

theorem FY_const (q κ d d' : K) : PowerSeries.constantCoeff (FY q κ d d') = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, FY, PowerSeries.coeff_mk]
  have hb : ∀ Y : YS 0, Y.1.colLen 0 = 0 := fun Y => by
    have := colLen_le_size Y.1
    have h := Y.2
    omega
  have hY : size (⊥ : YoungDiagram) = 0 := by
    have h1 : (⊥ : YoungDiagram).colLen 0 = 0 := by
      by_contra hcon
      have := (YoungDiagram.mem_iff_lt_colLen (μ := ⊥) (i := 0) (j := 0)).2 (by omega)
      exact YoungDiagram.notMem_bot _ this
    simp [size, h1]
  have hu : (univ : Finset (YS 0)) = {⟨⊥, hY⟩} := by
    ext Y
    simp only [mem_univ, mem_singleton, true_iff]
    exact Subtype.ext (rows_inj _ _ 0 (hb Y).le (hb ⟨⊥, hY⟩).le fun i => i.elim0)
  rw [hu, Finset.sum_singleton, hb]
  simp [WW, den]

/-! polynomial dependence -/
def IsP (f : K → K) : Prop := ∃ p : Polynomial K, ∀ x, f x = p.eval x

theorem IsP.const (c : K) : IsP (fun _ => c) := ⟨Polynomial.C c, by simp⟩
theorem IsP.id : IsP (fun x : K => x) := ⟨Polynomial.X, by simp⟩
theorem IsP.mul {f g : K → K} (hf : IsP f) (hg : IsP g) : IsP (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨r, hr⟩ := hg; exact ⟨p * r, by simp [hp, hr]⟩
theorem IsP.sub {f g : K → K} (hf : IsP f) (hg : IsP g) : IsP (fun x => f x - g x) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨r, hr⟩ := hg; exact ⟨p - r, by simp [hp, hr]⟩
theorem IsP.pow {f : K → K} (hf : IsP f) (n : ℕ) : IsP (fun x => f x ^ n) := by
  obtain ⟨p, hp⟩ := hf; exact ⟨p ^ n, by simp [hp]⟩
theorem IsP.sum {ι : Type*} (s : Finset ι) (f : ι → K → K) (hf : ∀ i ∈ s, IsP (f i)) : IsP (fun x => ∑ i ∈ s, f i x) := by
  classical
  choose! p hp using hf
  exact ⟨∑ i ∈ s, p i, fun x => by rw [Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun i hi => hp i hi x⟩
theorem IsP.prod {ι : Type*} (s : Finset ι) (f : ι → K → K) (hf : ∀ i ∈ s, IsP (f i)) : IsP (fun x => ∏ i ∈ s, f i x) := by
  classical
  choose! p hp using hf
  exact ⟨∏ i ∈ s, p i, fun x => by rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun i hi => hp i hi x⟩

def IsPS (F : K → PowerSeries K) : Prop := ∀ k, IsP (fun x => PowerSeries.coeff k (F x))

theorem IsPS.const (F : PowerSeries K) : IsPS (fun _ => F) := fun _ => IsP.const _
theorem IsPS.mul {F G : K → PowerSeries K} (hF : IsPS F) (hG : IsPS G) : IsPS (fun x => F x * G x) := by
  intro k
  simp only [PowerSeries.coeff_mul]
  exact IsP.sum _ _ fun p _ => (hF _).mul (hG _)
theorem IsPS.sub {F G : K → PowerSeries K} (hF : IsPS F) (hG : IsPS G) : IsPS (fun x => F x - G x) := by
  intro k
  simp only [map_sub]
  exact (hF k).sub (hG k)
theorem IsPS.resc {f : K → K} (hf : IsP f) (G : PowerSeries K) : IsPS (fun x => PowerSeries.rescale (f x) G) := by
  intro k
  simp only [PowerSeries.coeff_rescale]
  exact (hf.pow k).mul (IsP.const _)
theorem IsPS.resc' {F : K → PowerSeries K} (hF : IsPS F) (c : K) : IsPS (fun x => PowerSeries.rescale c (F x)) := by
  intro k
  simp only [PowerSeries.coeff_rescale]
  exact (IsP.const _).mul (hF k)

theorem FY_poly1 (q κ d' : K) : IsPS (fun d => FY q κ d d') := by
  intro k
  simp only [FY, PowerSeries.coeff_mk, WW, NN, div_eq_mul_inv]
  refine IsP.sum _ _ fun Y _ => (IsP.prod _ _ fun i _ => IsP.prod _ _ fun e _ => ?_).mul (IsP.const _)
  exact ((((IsP.id.mul (IsP.const _)).mul (IsP.const _)).sub (IsP.const _)).mul (IsP.const _)).mul (IsP.const _)

theorem FY_poly2 (q κ d : K) : IsPS (fun d' => FY q κ d d') := by
  intro k
  simp only [FY, PowerSeries.coeff_mk, WW, NN, div_eq_mul_inv]
  refine IsP.sum _ _ fun Y _ => (IsP.prod _ _ fun i _ => IsP.prod _ _ fun e _ => ?_).mul (IsP.const _)
  exact ((IsP.const _).mul ((IsP.const _).sub ((IsP.id.mul (IsP.const _)).mul (IsP.const _)))).mul (IsP.const _)

theorem gen_pow_inj {q κ : K} (hκ : κ ≠ 0) (h : Gen q κ) (n : ℕ) : Function.Injective (fun m : ℕ => κ⁻¹ ^ (n + 1 + m)) := by
  intro a b hab
  simp only [inv_pow, inv_inj] at hab
  have := h 0 (((n + 1 + a : ℕ) : ℤ) - ((n + 1 + b : ℕ) : ℤ)) (by
    rw [zpow_sub₀ hκ, zpow_natCast, zpow_natCast, hab, zpow_zero, one_mul, div_self (pow_ne_zero _ hκ)])
  omega

theorem IsPS.zero {q κ : K} (hκ : κ ≠ 0) (h : Gen q κ) (F : K → PowerSeries K) (hF : IsPS F) (n : ℕ)
    (h0 : ∀ m : ℕ, F (κ⁻¹ ^ (n + 1 + m)) = 0) (x : K) : F x = 0 := by
  ext k
  obtain ⟨p, hp⟩ := hF k
  have : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (gen_pow_inj hκ h n)
    intro m
    show p.eval _ = 0
    rw [← hp]; show PowerSeries.coeff k (F _) = 0; rw [h0 m, map_zero]
  have h1 := hp x
  rw [this] at h1
  simpa using h1

theorem main_eq {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d d' : K) :
    PowerSeries.rescale d (Ph q) * PowerSeries.rescale d' (Ph q) * FY q κ d d'
      = Ph q * PowerSeries.rescale (d * d') (Ph q) * PowerSeries.rescale κ (FY q κ d d') := by
  have hq1 : ∀ n : ℕ, 0 < n → q ^ n ≠ 1 := by
    intro n hn h1
    have := h n 0 (by rw [zpow_natCast, h1]; simp)
    omega
  have s1 : ∀ n m : ℕ, PowerSeries.rescale (κ⁻¹ ^ n) (Ph q) * PowerSeries.rescale (κ⁻¹ ^ (n + 1 + m)) (Ph q) * FY q κ (κ⁻¹ ^ n) (κ⁻¹ ^ (n + 1 + m))
      = Ph q * PowerSeries.rescale (κ⁻¹ ^ n * κ⁻¹ ^ (n + 1 + m)) (Ph q) * PowerSeries.rescale κ (FY q κ (κ⁻¹ ^ n) (κ⁻¹ ^ (n + 1 + m))) := by
    intro n m
    rw [FY_eq_FF hq hκ h]
    have e1 : ∀ (i : Fin n) (e : ℤ), 1 - κ⁻¹ ^ (n + 1 + m) * q ^ e * κ ^ (i : ℕ) ≠ 0 := by
      intro i e h1
      have h2 := h e ((i : ℤ) - ((n + 1 + m : ℕ) : ℤ)) (by
        rw [zpow_sub₀ hκ, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow]
        linear_combination -h1)
      have := i.2
      omega
    apply chain q κ hq1 hκ n _ _ rfl _ (FF_const _ _ _ _ _)
    apply qshift hq hκ h
    · intro i e
      have := e1 i e
      rwa [zpow_natCast] at this
    · intro i
      have := e1 i (-1)
      rwa [zpow_neg_one, ← div_eq_mul_inv] at this
  have s2 : ∀ (n : ℕ) (d' : K), PowerSeries.rescale (κ⁻¹ ^ n) (Ph q) * PowerSeries.rescale d' (Ph q) * FY q κ (κ⁻¹ ^ n) d'
      - Ph q * PowerSeries.rescale (κ⁻¹ ^ n * d') (Ph q) * PowerSeries.rescale κ (FY q κ (κ⁻¹ ^ n) d') = 0 := by
    intro n d'
    refine IsPS.zero hκ h (fun d' => PowerSeries.rescale (κ⁻¹ ^ n) (Ph q) * PowerSeries.rescale d' (Ph q) * FY q κ (κ⁻¹ ^ n) d'
      - Ph q * PowerSeries.rescale (κ⁻¹ ^ n * d') (Ph q) * PowerSeries.rescale κ (FY q κ (κ⁻¹ ^ n) d')) ?_ n (fun m => sub_eq_zero.2 (s1 n m)) d'
    exact (((IsPS.const _).mul (IsPS.resc IsP.id _)).mul (FY_poly2 q κ _)).sub
      (((IsPS.const _).mul (IsPS.resc ((IsP.const _).mul IsP.id) _)).mul ((FY_poly2 q κ _).resc' κ))
  rw [← sub_eq_zero]
  refine IsPS.zero hκ h (fun d => PowerSeries.rescale d (Ph q) * PowerSeries.rescale d' (Ph q) * FY q κ d d'
      - Ph q * PowerSeries.rescale (d * d') (Ph q) * PowerSeries.rescale κ (FY q κ d d')) ?_ 0 (fun m => s2 _ d') d
  exact (((IsPS.resc IsP.id _).mul (IsPS.const _)).mul (FY_poly1 q κ _)).sub
      (((IsPS.const _).mul (IsPS.resc (IsP.id.mul (IsP.const _)) _)).mul ((FY_poly1 q κ _).resc' κ))

theorem main_eq' {q κ : K} (hq : q ≠ 0) (hκ : κ ≠ 0) (h : Gen q κ) (d d' : K) :
    FY q κ d d' * Ex q = PowerSeries.rescale d (Ex q) * PowerSeries.rescale d' (Ex q) *
      (PowerSeries.rescale κ (FY q κ d d') * PowerSeries.rescale (d * d') (Ph q)) := by
  have hq1 : ∀ n : ℕ, 0 < n → q ^ n ≠ 1 := by
    intro n hn h1
    have := h n 0 (by rw [zpow_natCast, h1]; simp)
    omega
  have e := Ph_Ex q hq1
  have e1 := congrArg (PowerSeries.rescale d) e
  have e2 := congrArg (PowerSeries.rescale d') e
  rw [map_mul, map_one] at e1 e2
  have m := main_eq hq hκ h d d'
  generalize PowerSeries.rescale κ (FY q κ d d') = A at *
  generalize PowerSeries.rescale (d * d') (Ph q) = B at *
  generalize FY q κ d d' = F at *
  generalize PowerSeries.rescale d (Ph q) = a at *
  generalize PowerSeries.rescale d' (Ph q) = b at *
  generalize PowerSeries.rescale d (Ex q) = a' at *
  generalize PowerSeries.rescale d' (Ex q) = b' at *
  generalize Ph q = p at *
  generalize Ex q = x at *
  linear_combination a' * b' * x * m + a' * b' * B * A * e - F * x * e1 - a * a' * F * x * e2
end young

section transport
variable {K : Type*} [Field K]
open OMA.S_arxiv_2510_27142_c2

noncomputable def TT (f : PowerSeries K) : MvPowerSeries (ZMod 1) K := fun θ => PowerSeries.coeff (θ 0) f

theorem coeff_TT (f : PowerSeries K) (θ : ZMod 1 →₀ ℕ) : MvPowerSeries.coeff θ (TT f) = PowerSeries.coeff (θ 0) f := rfl

theorem anti1 (θ : ZMod 1 →₀ ℕ) (g : ℕ → ℕ → K) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal θ, g (p.1 0) (p.2 0) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (θ 0), g p.1 p.2 := by
  refine Finset.sum_nbij' (fun p => (p.1 0, p.2 0)) (fun p => (Finsupp.single 0 p.1, Finsupp.single 0 p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
    rw [← hab]; rfl
  · rintro ⟨a, b⟩ hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0, ← hab]; simp
  · rintro ⟨a, b⟩ _
    exact Prod.ext (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp)
      (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp)
  · rintro ⟨a, b⟩ _; simp
  · intro p _; rfl

theorem TT_mul (f g : PowerSeries K) : TT (f * g) = TT f * TT g := by
  ext θ
  rw [coeff_TT, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  exact (anti1 θ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g)).symm

theorem prod1 {M : Type*} [CommMonoid M] (f : ZMod 1 → M) : ∏ i, f i = f 0 :=
  Fintype.prod_eq_single 0 fun x hx => absurd (Subsingleton.elim _ _) hx
theorem sum1 {M : Type*} [AddCommMonoid M] (f : ZMod 1 → M) : ∑ i, f i = f 0 :=
  Fintype.sum_eq_single 0 fun x hx => absurd (Subsingleton.elim _ _) hx

theorem nek1 (k : ZMod 1) (lam mu : YoungDiagram) (v s r : K) :
    nekrasov 1 k lam mu v s r = nekL lam.rowLen mu.rowLen (lam.colLen 0) (mu.colLen 0) v s r := by
  unfold nekrasov nekL
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _]; rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _]; rfl

theorem bot_col : (⊥ : YoungDiagram).colLen 0 = 0 := by
  by_contra hcon
  have := (YoungDiagram.mem_iff_lt_colLen (μ := ⊥) (i := 0) (j := 0)).2 (by omega)
  exact YoungDiagram.notMem_bot _ this

theorem bot_row : (⊥ : YoungDiagram).rowLen = fun _ => 0 := by
  funext i
  exact (rowLen_zero_iff ⊥ i).2 (by rw [bot_col]; omega)

theorem box1 (lam : ZMod 1 → YoungDiagram) (i : ZMod 1) : boxCount 1 lam i = size (lam 0) := by
  unfold boxCount
  rw [sum1, Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _]; rfl

theorem psi1 (s r : K) (b d d' : ZMod 1 → K) (hs : s ≠ 0) (hr : r ≠ 0) (hb : ∀ i, b i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hd' : ∀ i, d' i ≠ 0) :
    laumonSeries 1 (fun i => s * r * b (i - 1) / d (i - 1)) b (fun i => b i / d' i)
        (fun i => b (i + 1) * d i * d' i / (s * r * b i)) s r = TT (FY (s ^ 2) (r ^ 2) (d 0 ^ 2) (d' 0 ^ 2)) := by
  ext θ
  rw [coeff_TT, FY, PowerSeries.coeff_mk]
  change (∑ᶠ lam : {lam : ZMod 1 → YoungDiagram // ∀ i, boxCount 1 lam i = θ i}, laumonSummand 1 _ _ _ s r lam.1) * _ = _
  let e : YS (θ 0) ≃ {lam : ZMod 1 → YoungDiagram // ∀ i, boxCount 1 lam i = θ i} :=
    { toFun := fun Y => ⟨fun _ => Y.1, fun i => by rw [box1, Subsingleton.elim i 0]; exact Y.2⟩
      invFun := fun lam => ⟨lam.1 0, by rw [← box1 lam.1 0]; exact lam.2 0⟩
      left_inv := fun Y => rfl
      right_inv := fun lam => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]) }
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Finset.sum_mul, prod1]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hw := weight_eq Y.1.rowLen (rowLen_anti' Y.1) (Y.1.colLen 0) ((rowLen_zero_iff _ _).2 le_rfl) s r (b 0) (d 0) (d' 0)
    hs hr (hb 0) (hd 0) (hd' 0)
  have hsz : ∑ i ∈ range (Y.1.colLen 0), Y.1.rowLen i = θ 0 := Y.2
  rw [hsz] at hw
  rw [← hw]
  have i1 : (0 : ZMod 1) - 1 = 0 := Subsingleton.elim _ _
  have i2 : (0 : ZMod 1) + 1 = 0 := Subsingleton.elim _ _
  unfold laumonSummand
  rw [prod1, prod1, nek1, nek1, nek1, bot_col, bot_row]
  beta_reduce
  rw [i1, i2, div_self (hb 0)]
  rfl

theorem delta1 (θ : ZMod 1 →₀ ℕ) : deltaEigenvalue θ = 0 := by
  unfold deltaEigenvalue
  rw [sum1, Subsingleton.elim ((0 : ZMod 1) - 1) 0]; ring

theorem prodS (f : ℕ → K) (c : ZMod 1 → K) : prodSeries f c = TT (PowerSeries.rescale (c 0) (PowerSeries.mk f)) := by
  ext θ
  rw [coeff_TT, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, mul_comm]
  exact prod1 (fun i => f (θ i) * c i ^ θ i)

theorem normal1 (F : (ZMod 1 →₀ ℕ) → MvPowerSeries (ZMod 1) K) (G f : PowerSeries K) (hF : ∀ ν, F ν = TT G) :
    normalOrdered F (TT f) = TT (f * G) := by
  rw [TT_mul]
  ext θ
  rw [MvPowerSeries.coeff_mul]
  change ∑ p ∈ _, _ = _
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hF]

theorem diag1 (g : (ZMod 1 →₀ ℕ) → K) (c : K) (f : PowerSeries K) (hg : ∀ θ, g θ = c ^ θ 0) :
    diagonalOp g (TT f) = TT (PowerSeries.rescale c f) := by
  ext θ
  rw [coeff_TT, PowerSeries.coeff_rescale, ← hg]; rfl

theorem final : LaumonConjecture K 1 := by
  intro s r b d d' hs hr hb hd hd' hgen
  have hG : Gen (s ^ 2) (r ^ 2) := by
    intro m n hmn
    exact (hgen 0 0 m n (by rw [hmn, div_self (pow_ne_zero _ (hb 0)), one_mul])).2
  have hq : s ^ 2 ≠ 0 := pow_ne_zero _ hs
  have hκ : r ^ 2 ≠ 0 := pow_ne_zero _ hr
  intro ψ
  have hψ : ψ = TT (FY (s ^ 2) (r ^ 2) (d 0 ^ 2) (d' 0 ^ 2)) := psi1 s r b d d' hs hr hb hd hd'
  rw [hψ]
  have i1 : ∀ i : ZMod 1, i = 0 := fun i => Subsingleton.elim _ _
  refine ⟨?_, ?_⟩
  · rw [coeff_TT]
    have := FY_const (s ^ 2) (r ^ 2) (d 0 ^ 2) (d' 0 ^ 2)
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  · unfold leftSide rightSide
    rw [diag1 _ 1 _ (fun θ => by rw [delta1]; simp), diag1 _ (r ^ 2) _ (fun θ => by
        rw [prod1, i1 (0 + 1), mul_div_assoc, div_self (pow_ne_zero _ (hb 0)), mul_one]),
      diag1 _ 1 _ (fun θ => by rw [delta1]; simp), PowerSeries.rescale_one, RingHom.id_apply, RingHom.id_apply,
      normal1 _ (Ex (s ^ 2)) _ (fun ν => by
        rw [prodS, i1 (0 - 1), neg_add_cancel, zpow_zero, PowerSeries.rescale_one]; rfl),
      normal1 _ (PowerSeries.rescale (d 0 ^ 2 * d' 0 ^ 2) (Ph (s ^ 2))) _ (fun ν => by
        rw [prodS, i1 (0 - 1), sub_self, zpow_zero, mul_one]; rfl),
      prodS, prodS, ← TT_mul, ← TT_mul]
    exact congrArg TT (main_eq' hq hκ hG _ _)
end transport


end OMAC2

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142_c2.main := by
  intro K _
  exact OMAC2.final
