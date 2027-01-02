import OMAStatements.S_oeis_a228005

/-!
The determinant evaluation follows the binomial and Vandermonde factorization of
Grinberg, Sun and Zhao, arXiv:2007.06453, Theorem 1.3. The full-size determinant
uses the binomial factorization of Sun, arXiv:1308.2900, Lemma 2.1.
-/

namespace Proof_S_oeis_a228005

open Finset Matrix
open scoped Nat
open OMA.S_oeis_a228005 (detS detD)

private lemma cast_det (p : ℕ) [Fact p.Prime] {m : ℕ} (f : Fin m → Fin m → ℤ) :
    ((Matrix.of fun i j => legendreSym p (f i j)).det : ZMod p) =
      (Matrix.of fun i j => (f i j : ZMod p) ^ (p / 2)).det := by
  rw [Int.cast_det]
  exact congrArg det (Matrix.ext fun _ _ => legendreSym.eq_pow _ _)

private lemma detD_modEq (p n : ℕ) [Fact p.Prime] (h : p = 2 * n + 1) (k : ℕ) (c d : ℤ) :
    detD p k c d ≡ detD p k 0 d [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, detD, detD, cast_det, cast_det,
    show (p + 1) / 2 = n + 1 by omega, show p / 2 = n by omega]
  push_cast
  simp only [add_assoc, add_zero]
  have e (x z : Fin (n + 1) → ZMod p) : (Matrix.of fun i j => (x i + z j) ^ n) =
      (Matrix.of fun i k : Fin (n + 1) => x i ^ (n - k) * n.choose k) * (vandermonde z)ᵀ := by
    ext i j
    rw [of_apply, add_comm, add_pow, sum_range]
    exact sum_congr rfl fun k _ => by simp; ring
  rw [e, e, det_mul, det_mul, det_transpose, det_transpose, det_vandermonde_add]

private lemma folded_det {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (x : Fin n → K) (hx : ∀ i, x i ^ n = 1) (c d : K) :
    (Matrix.of fun i j => (x i + (d * x j + c)) ^ n).det =
      (vandermonde fun i => (x i)⁻¹).det *
        ((1 - (-c) ^ n + d ^ n) * ∏ k ∈ range (n + 1), (n.choose k : K)) *
          (vandermonde fun j => d * x j + c).det := by
  let y : Fin n → K := fun j => d * x j + c
  let M : Matrix (Fin n) (Fin n) K := diagonal (fun k : Fin n => (n.choose k : K)) * (vandermonde y)ᵀ
  have hr : (fun j => 1 + y j ^ n) =
      ∑ k : Fin n, ((if k = 0 then 1 + d ^ n else 0) - (-c) ^ (n - k)) • M k := by
    ext j
    have h := add_pow (y j) (-c) n
    rw [show y j + -c = d * x j by simp [y], mul_pow, hx, mul_one, sum_range_succ, sum_range] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, diagonal_mul, transpose_apply,
      vandermonde_apply, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    simp [mul_comm, mul_left_comm, mul_assoc] at h ⊢
    linear_combination -h
  have hA : (Matrix.of fun i j => (x i + y j) ^ n) =
      (vandermonde fun i => (x i)⁻¹) * M.updateRow 0 (fun j => 1 + y j ^ n) := by
    ext i j
    have h0 := (IsUnit.of_pow_eq_one (hx i) (NeZero.ne n)).ne_zero
    have e (l) : M.updateRow 0 (fun j => 1 + y j ^ n) l j =
        n.choose l * y j ^ (l : ℕ) + if l = 0 then y j ^ n else 0 := by
      rw [updateRow_apply]; split_ifs with hl <;> simp [M, hl]
    rw [of_apply, show x i + y j = x i * (y j * (x i)⁻¹ + 1) by
      rw [mul_add, mul_one, mul_comm (y j), mul_inv_cancel_left₀ h0, add_comm],
      mul_pow, hx, one_mul, add_pow, sum_range_succ, sum_range, mul_apply]
    simp [e, mul_add, sum_add_distrib, mul_pow, hx, mul_comm, mul_left_comm, mul_assoc]
  change (Matrix.of fun i j => (x i + y j) ^ n).det = _
  rw [hA, det_mul, hr, det_updateRow_sum, det_mul, det_diagonal, det_transpose,
    Fin.prod_univ_eq_prod_range (fun k => (n.choose k : K))]
  simp [y, prod_range_succ]
  ring

private lemma vandermonde_pair_pow (p n : ℕ) [Fact p.Prime] (h : p = 2 * n + 1)
    (x : Fin n → ZMod p) (hx : ∀ i, x i ^ n = 1) (hinj : Function.Injective x) (c d : ZMod p) :
    ((vandermonde fun i => (x i)⁻¹).det * (vandermonde fun j => d * x j + c).det) ^ n =
      ((-d) ^ n) ^ ∑ i ∈ range n, i := by
  have hpair (i j : Fin n) (hij : i < j) :
      (((x j)⁻¹ - (x i)⁻¹) * ((d * x j + c) - (d * x i + c))) ^ n = (-d) ^ n := by
    have h0 (i) := (IsUnit.of_pow_eq_one (hx i) (Fin.pos i).ne').ne_zero
    have he : ((x j)⁻¹ - (x i)⁻¹) * ((d * x j + c) - (d * x i + c)) =
        (-d) * (x j - x i) ^ 2 / (x i * x j) := by
      field_simp [h0 i, h0 j]
      ring
    rw [he, div_pow, mul_pow, mul_pow, hx, hx, mul_one, div_one, ← pow_mul,
      show 2 * n = p - 1 by omega,
      ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (hinj.ne hij.ne')), mul_one]
  simp only [det_vandermonde, ← prod_mul_distrib, ← prod_pow]
  rw [prod_congr rfl fun i _ => prod_congr rfl fun j hj => hpair i j (mem_Ioi.mp hj)]
  simp only [prod_const, Fin.card_Ioi, prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (n - 1 - ·), sum_range_reflect (·)]

private lemma binom_product_pow (p n : ℕ) [Fact p.Prime] (h : p = 2 * n + 1) :
    (∏ k ∈ range (n + 1), (n.choose k : ZMod p)) ^ n = ((-1) ^ (n + 1)) ^ ∑ i ∈ range n, i := by
  have hw := ZMod.wilsons_lemma p
  rw [← Nat.factorial_mul_descFactorial (show n ≤ p - 1 by omega), Nat.cast_mul,
    ZMod.cast_descFactorial (by omega), show p - 1 - n = n by omega] at hw
  have h1 : (-1 : ZMod p) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hf2 : (n ! : ZMod p) ^ 2 = (-1) ^ (n + 1) := by
    linear_combination (-1 : ZMod p) ^ n * hw - (n ! : ZMod p) ^ 2 * h1
  have hf : (n ! : ZMod p) ≠ 0 := fun h => by simp [h] at hw
  have hr := prod_range_reflect (fun k => (k ! : ZMod p)) (n + 1)
  simp only [add_tsub_cancel_right] at hr
  have hB : (∏ k ∈ range (n + 1), (n.choose k : ZMod p)) *
      ((∏ k ∈ range (n + 1), (k ! : ZMod p)) * ∏ k ∈ range (n + 1), ((n - k)! : ZMod p)) =
        n ! ^ (n + 1) := by
    simp only [← prod_mul_distrib]
    rw [prod_congr rfl (g := fun _ => (n ! : ZMod p)) fun k hk => ?_, prod_const, card_range]
    simp only [← mul_assoc, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hk)]
  rw [hr, ← pow_two] at hB
  have hP : ∏ k ∈ range (n + 1), (k ! : ZMod p) ≠ 0 := fun h0 =>
    pow_ne_zero (n + 1) hf (by rw [← hB, h0, zero_pow two_ne_zero, mul_zero])
  have h2 : n * (n + 1) = 2 * (∑ i ∈ range n, i + n) := by
    have := sum_range_id_mul_two (n + 1)
    rw [sum_range_succ, add_tsub_cancel_right] at this
    linarith
  have := congrArg (· ^ n) hB
  simp only [mul_pow, ← pow_mul (∏ k ∈ range (n + 1), (k ! : ZMod p))] at this
  rwa [show 2 * n = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hP, mul_one, ← pow_mul (n ! : ZMod p),
    mul_comm (n + 1), h2, pow_mul, hf2, pow_add, ← pow_mul (-1 : ZMod p) (n + 1) n,
    mul_comm (n + 1), (Nat.even_mul_succ_self n).neg_one_pow, mul_one] at this

private lemma neg_two_pow (p n : ℕ) [Fact p.Prime] (h : p = 2 * n + 1) :
    (-2 : ZMod p) ^ n = (-1) ^ ∑ i ∈ range n, i := by
  have hS (m : ℕ) : (∑ i ∈ range m, i) % 2 = m / 2 % 2 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [sum_range_succ, Nat.add_mod, ih]; omega
  have ht := legendreSym.eq_pow p (-2)
  rw [show p / 2 = n by omega, legendreSym.at_neg_two (by omega), ZMod.χ₈'_nat_eq_if_mod_eight,
    if_neg (show p % 2 ≠ 0 by omega)] at ht
  push_cast at ht
  rw [neg_one_pow_eq_pow_mod_two, hS, show n / 2 % 2 = if p % 8 = 1 ∨ p % 8 = 3 then 0 else 1 by
    split_ifs <;> omega, pow_ite, pow_zero, pow_one, ht]

private lemma detS_pow (p n : ℕ) [Fact p.Prime] (h : p = 2 * n + 1) (c d : ℤ) :
    (detS p c d : ZMod p) ^ n =
      (-(legendreSym p d : ZMod p)) ^ (∑ i ∈ range n, i) *
        (1 - (-1) ^ n * (legendreSym p c : ZMod p) + (legendreSym p d : ZMod p)) ^ n := by
  have hpn := (Fact.out : p.Prime).two_le
  have : NeZero n := ⟨by omega⟩
  have hn : p / 2 = n := by omega
  have hz (m : ℕ) (hm : 0 < m) (hm' : m < p) : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hm hm'
  let x : Fin n → ZMod p := fun i => ((i.val : ZMod p) + 1) ^ 2
  have hx (i) : x i ^ n = 1 := by
    rw [← pow_mul, show 2 * n = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (by exact_mod_cast hz (i + 1) (by omega) (by omega))
  have hinj : Function.Injective x := fun i j hij => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with he | he
    · have := CharP.natCast_injOn_Iio (ZMod p) p (show (i : ℕ) + 1 < p by omega)
        (show (j : ℕ) + 1 < p by omega) (by exact_mod_cast he)
      exact Fin.ext (by omega)
    · exact (hz (i + 1 + (j + 1)) (by omega) (by omega)
        (by push_cast; rw [he, neg_add_cancel])).elim
  rw [detS, show (p - 1) / 2 = n by omega, cast_det, hn]
  push_cast
  simp only [add_assoc]
  change (Matrix.of fun i j => (x i + ((d : ZMod p) * x j + c)) ^ n).det ^ n = _
  rw [folded_det x hx, show ∀ a b q w : ZMod p, (a * (b * q) * w) ^ n = (a * w) ^ n * q ^ n * b ^ n
      by intros; ring, vandermonde_pair_pow p n h x hx hinj, binom_product_pow p n h,
    legendreSym.eq_pow, legendreSym.eq_pow, hn, ← mul_pow, neg_pow (c : ZMod p), pow_succ (-1 : ZMod p),
    ← mul_assoc, ← mul_pow, neg_mul_neg, mul_one, mul_neg_one]

private lemma legendre_of_pow (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {u v : ℤ}
    (h : (u : ZMod p) ^ (p / 2) = (v : ZMod p) ^ (p / 2)) : legendreSym p u = legendreSym p v := by
  simp only [← legendreSym.eq_pow] at h
  exact MulChar.IsQuadratic.eq_of_eq_coe (quadraticChar_isQuadratic _) (quadraticChar_isQuadratic _)
    (by rwa [ZMod.ringChar_zmod_n]) h

private lemma detS_nonsquare (p n : ℕ) [Fact p.Prime] (h : p = 2 * n + 1) (c d : ℤ)
    (hd : legendreSym p d = -1) :
    legendreSym p (detS p c d) = legendreSym p (legendreSym p c) := by
  apply legendre_of_pow p (by omega)
  rw [show p / 2 = n by omega, detS_pow p n h, hd]
  push_cast
  rw [neg_neg, one_pow, one_mul, show ∀ z : ZMod p, 1 - (-1) ^ n * z + -1 = (-1) ^ (n + 1) * z by
    intro z; ring, mul_pow, ← pow_mul, mul_comm (n + 1), (Nat.even_mul_succ_self n).neg_one_pow,
    one_mul]

private lemma detS_square (p n : ℕ) [Fact p.Prime] (h : p = 2 * n + 1) (c d : ℤ)
    (hd : legendreSym p d = 1) :
    legendreSym p (detS p c d) = legendreSym p (-2 * (2 - legendreSym p (-c))) := by
  have hn : p / 2 = n := by omega
  apply legendre_of_pow p (by omega)
  rw [hn, detS_pow p n h, hd]
  push_cast
  rw [legendreSym.eq_pow, legendreSym.eq_pow, hn, Int.cast_neg, neg_pow (c : ZMod p), mul_pow,
    neg_two_pow p n h]
  ring

end Proof_S_oeis_a228005

open Proof_S_oeis_a228005 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228005.main := by
  intro p inst hp
  obtain ⟨n, h⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  refine ⟨(detS_square p n h 1 1 (legendreSym.at_one p)).trans ?_, fun c d _ _ =>
    ⟨fun hc hd => (detS_nonsquare p n h c d hd).trans (by rw [hc, legendreSym.at_one]),
    fun hc hd => (detS_nonsquare p n h c d hd).trans (by rw [hc]),
    fun hc hd => (detS_square p n h c d hd).trans (by rw [hc]; rfl),
    fun hc hd => (detS_square p n h c d hd).trans (by rw [hc]; rfl)⟩,
    fun k _ d _ c => detD_modEq p n h k c d⟩
  rw [legendreSym.at_neg_one hp, ZMod.χ₄_eq_neg_one_pow (by omega),
    show (p - 1) / 2 = p / 2 by omega]
  ring_nf
