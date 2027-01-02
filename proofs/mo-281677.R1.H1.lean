import OMAReductions.R_mo_281677_R1
import Mathlib

-- Credit: @Qwert-ly
-- Source: https://mathoverflow.net/questions/281677
-- Credit: @chenyangsu
-- Preserves upstream credits: @chenyangsu (statement), reduction author
-- Hayashida–Nishi and Hoffmann–Reede (arXiv:1909.05541, Cor. 2.25)
-- are the background references in the reduction.

namespace OMA.MO281677

open OMA.S_mo_281677

noncomputable section

private abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

private def t : ℝ := Real.sqrt 2
private def k : ℝ := Real.sqrt t

private theorem tsq : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem ksq : k ^ 2 = t := Real.sq_sqrt (Real.sqrt_nonneg _)
private theorem kp : 0 < k := by unfold k t; positivity

-- √2 is irrational, so an integral relation with it is trivial.
private theorem splitT (a b : ℤ) (h : (a : ℝ) + t * b = 0) : a = 0 ∧ b = 0 := by
  obtain rfl : b = 0 := by_contra fun hn =>
    (irrational_sqrt_two.mul_intCast hn).ne_int (-a)
      (by push_cast; exact eq_neg_of_add_eq_zero_right h)
  simpa using h

-- x² - 3y² has no non-trivial integral zero.
private theorem aniso (a b : ℤ) (h : a ^ 2 = 3 * b ^ 2) : a = 0 ∧ b = 0 :=
  Zsqrtd.ext_iff.1 ((Zsqrtd.norm_eq_zero (d := 3)
    (fun n hn => Int.prime_three.not_isSquare ⟨n, hn⟩) ⟨a, b⟩).1
    (by rw [Zsqrtd.norm_def]; linear_combination h))

private def z (x : ℝ) : ℂ := ⟨0, k * x⟩
private def period (x y u : ℝ) : Mat ℂ := !![z x, z y; z y, z u]
private def τ₁ : Mat ℂ := period 1 t 3
private def τ₂ : Mat ℂ := period (2 + t) (3 + 2 * t) (6 + 3 * t)

private theorem siegel (x y u : ℝ) (hx : 0 < x) (hd : x * u - y ^ 2 = 1) :
    InSiegelUpperHalfSpace (period x y u) := by
  refine ⟨Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl, fun v hv => ?_⟩
  have hp : 0 < (x * v 0 + y * v 1) ^ 2 + v 1 ^ 2 := by
    by_cases h : v 1 = 0
    · have : v 0 ≠ 0 := fun e => hv (by ext i; fin_cases i <;> assumption)
      simp [h]; positivity
    · positivity
  refine pos_of_mul_pos_right (a := x) ((mul_pos kp hp).trans_eq ?_) hx.le
  simp [Fin.sum_univ_two, period, z]
  linear_combination -k * v 1 ^ 2 * hd

-- Two lattice points on one complex line have vanishing determinant. Its real part gives
-- det[n,q] = √2 det[m,p]; its imaginary part leaves the mixed minors n i p j - q i m j
-- on an anisotropic binary form, so they all vanish.
private theorem simplicity : IsSimpleAbelianSurface τ₁ := by
  rintro ⟨w, hw, a, b, hab, ⟨m, n, ha⟩, ⟨p, q, hb⟩⟩
  have h : (a • w) 0 * (b • w) 1 = (a • w) 1 * (b • w) 0 := by simp; ring
  rw [ha, hb] at h
  simp [τ₁, period, z, dotProduct, Complex.ext_iff] at h
  obtain ⟨hr, hi⟩ := h
  have h₁ := (splitT (n 0 * q 1 - n 1 * q 0) (m 1 * p 0 - m 0 * p 1) (by
    push_cast
    linear_combination hr + (m 0 * p 1 - m 1 * p 0 : ℝ) * ((3 - t ^ 2) * ksq - t * tsq))).1
  obtain ⟨h₂, h₃⟩ := splitT (3 * (n 0 * p 1 - q 0 * m 1) - (n 1 * p 0 - q 1 * m 0))
    (n 0 * p 0 - q 0 * m 0 - (n 1 * p 1 - q 1 * m 1))
    (mul_left_cancel₀ kp.ne' (by push_cast; linear_combination hi))
  obtain ⟨c, d⟩ := aniso (n 0 * p 0 - q 0 * m 0) (n 0 * p 1 - q 0 * m 1) (by
    linear_combination (m 0 * p 1 - m 1 * p 0) * h₁ + (n 0 * p 0 - q 0 * m 0) * h₃ -
      (n 0 * p 1 - q 0 * m 1) * h₂)
  have e : n 1 * p 0 - q 1 * m 0 = 0 := by omega
  have f : n 1 * p 1 - q 1 * m 1 = 0 := by omega
  rify at c d e f
  refine hw (funext fun i => ?_)
  have hz : ((a • w) i * starRingEnd ℂ ((b • w) i)).im = 0 := by
    rw [ha, hb]
    fin_cases i <;> simp [τ₁, period, z, dotProduct]
    · linear_combination -k * c - k * t * d
    · linear_combination -k * t * e - 3 * k * f
  refine Complex.normSq_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hab)
  rw [← Complex.im_mul_ofReal, ← Complex.mul_conj, ← hz]
  congr 1
  simp
  ring

private def liftZ (A : Mat ℤ) : Mat ℂ := A.map (Int.cast : ℤ → ℂ)

private def W : Mat ℤ := !![2, 1; 3, 2]

private theorem periods : liftZ W * τ₁ = τ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [liftZ, W, τ₁, τ₂, period, z, Matrix.mul_apply] <;> ring

-- An integral matrix P carries the lattice of τ into the lattice of P τ.
private theorem move (P : Mat ℤ) (τ : Mat ℂ) (v : Fin 2 → ℂ) (hv : v ∈ periodLattice τ) :
    (liftZ P).mulVec v ∈ periodLattice (liftZ P * τ) := by
  obtain ⟨m, n, rfl⟩ := hv
  refine ⟨m, P.mulVec n, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  congr 1
  ext i
  exact ((Int.castRingHom ℂ).map_mulVec P n i).symm

private theorem iso : IsIsomorphicAbelianSurface τ₁ τ₂ := by
  have h : liftZ !![2, -1; -3, 2] * liftZ W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [liftZ, W, Matrix.mul_apply]
  refine ⟨⟨_, _, mul_eq_one_comm.1 h, h⟩, fun v => ⟨fun hv => periods ▸ move W _ v hv,
    fun hv => ?_⟩⟩
  have := move !![2, -1; -3, 2] _ _ hv
  rwa [Matrix.mulVec_mulVec, ← periods, ← mul_assoc, h, one_mul, Matrix.one_mulVec] at this

-- The real part of the block equation forces the first column of C to be even,
-- so A^T D - C^T B = 1 fails modulo 2.
private theorem evenC (u v w c : ℤ)
    (h : k ^ 2 * ((u : ℝ) + t * v + t ^ 2 * w) + c = 0) : c + 2 * v = 0 := by
  rw [ksq] at h
  refine (splitT (c + 2 * v) (u + 2 * w) ?_).1
  push_cast
  linear_combination h - (v + t * w : ℝ) * tsq

private theorem inequivalent : ¬ IsIsomorphicPPAS τ₁ τ₂ := by
  rintro ⟨M, A, B, C, D, _, _, hs, h₁, h₂⟩
  rw [h₂] at h₁
  have e₀ := congrFun₂ h₁ 0 0
  have e₁ := congrFun₂ h₁ 1 0
  simp [Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, τ₁, τ₂, period, z, Complex.ext_iff] at e₀ e₁
  obtain ⟨r₀, i₀⟩ := e₀
  obtain ⟨r₁, i₁⟩ := e₁
  have c₀ := evenC (2 * B 0 0 + 3 * B 1 0) (B 0 0 + 2 * B 0 1 + 2 * B 1 0 + 3 * B 1 1)
    (B 0 1 + 2 * B 1 1) (C 0 0) (by push_cast; linarith only [r₀])
  have c₁ := evenC (3 * B 0 0 + 6 * B 1 0) (2 * B 0 0 + 3 * B 0 1 + 3 * B 1 0 + 6 * B 1 1)
    (2 * B 0 1 + 3 * B 1 1) (C 1 0) (by push_cast; linarith only [r₁])
  have d₀ := (splitT (D 0 0 - (2 * A 0 0 + 3 * A 1 0)) (D 0 1 - (A 0 0 + 2 * A 1 0))
    (mul_left_cancel₀ kp.ne' (by push_cast; linear_combination i₀))).1
  have d₁ := (splitT (D 1 0 - (3 * A 0 0 + 6 * A 1 0)) (D 1 1 - (2 * A 0 0 + 3 * A 1 0))
    (mul_left_cancel₀ kp.ne' (by push_cast; linear_combination i₁))).1
  have e := congrFun₂ hs 0 0
  simp [Matrix.mul_apply] at e
  rw [sub_eq_zero.1 d₀, sub_eq_zero.1 d₁, eq_neg_of_add_eq_zero_left c₀,
    eq_neg_of_add_eq_zero_left c₁] at e
  ring_nf at e
  omega

end

end OMA.MO281677

theorem OMA.solution : OMA.R_mo_281677_R1.H1 := by
  open OMA.MO281677 in
  exact ⟨τ₁, τ₂, siegel 1 t 3 one_pos (by linarith [tsq]),
    siegel (2 + t) (3 + 2 * t) (6 + 3 * t) (by unfold t; positivity) (by linear_combination -tsq),
    simplicity, iso, inequivalent⟩
