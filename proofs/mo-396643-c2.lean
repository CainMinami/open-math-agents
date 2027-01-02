import OMAStatements.S_mo_396643_c2
import Mathlib

namespace MO396643

open Matrix OMA.S_mo_396643_c2 Finset

/-- `1` if `p.1` and `p.2` both divide `a`, else `0`. -/
noncomputable def ind (p : ℕ × ℕ) (a : ℕ) : ℝ := if p.1 ∣ a ∧ p.2 ∣ a then 1 else 0

lemma gcd_eq (N a b : ℕ) (ha : 0 < a) (haN : a ≤ N) :
    (Nat.gcd a b : ℝ) = ∑ d ∈ range (N + 1), if d ∣ a ∧ d ∣ b then (Nat.totient d : ℝ) else 0 := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  rw [← sum_filter]
  have h1 : (range (N + 1)).filter (fun d => d ∣ a ∧ d ∣ b) = (Nat.gcd a b).divisors := by
    ext d
    simp only [mem_filter, mem_range, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨h.2, hg.ne'⟩
    · exact fun h => ⟨by have := Nat.le_of_dvd ha h.1.1; omega, h.1⟩
  rw [h1, ← Nat.cast_sum, Nat.sum_totient]

lemma gcd_sq (N a b : ℕ) (ha : 0 < a) (haN : a ≤ N) :
    (Nat.gcd a b : ℝ) ^ 2 = ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
      (Nat.totient p.1 * Nat.totient p.2 : ℝ) * (ind p a * ind p b) := by
  rw [pow_two, gcd_eq N a b ha haN, sum_mul_sum, sum_product]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  simp only [ind]
  by_cases h1 : d ∣ a <;> by_cases h2 : d ∣ b <;> by_cases h3 : e ∣ a <;> by_cases h4 : e ∣ b <;>
    simp [h1, h2, h3, h4]

variable {n : ℕ}

lemma quad (x : Fin n → ℕ) (hx : ∀ i, 0 < x i) (N : ℕ) (hN : ∀ i, x i ≤ N) (c : Fin n → ℝ) :
    star c ⬝ᵥ (gcdGram x *ᵥ c) = ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
      (Nat.totient p.1 * Nat.totient p.2 : ℝ) * (∑ i, ind p (x i) * (c i / x i)) ^ 2 := by
  have h1 : star c ⬝ᵥ (gcdGram x *ᵥ c) = ∑ i, ∑ j, ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
      (Nat.totient p.1 * Nat.totient p.2 : ℝ) *
        ((ind p (x i) * (c i / x i)) * (ind p (x j) * (c j / x j))) := by
    simp only [dotProduct, mulVec, mul_sum, gcdGram, of_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h2 : star c i * ((Nat.gcd (x i) (x j) : ℝ) ^ 2 / ((x i : ℝ) * (x j : ℝ)) * c j) =
        (Nat.gcd (x i) (x j) : ℝ) ^ 2 * ((c i / x i) * (c j / x j)) := by
      simp only [Pi.star_apply, star_trivial]
      ring
    rw [h2, gcd_sq N _ _ (hx i) (hN i), sum_mul]
    exact sum_congr rfl fun p _ => by ring
  rw [h1]
  simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := range (N + 1) ×ˢ range (N + 1))]
  refine sum_congr rfl fun p _ => ?_
  rw [pow_two, sum_mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum]

lemma gram_herm (x : Fin n → ℕ) : (gcdGram x).IsHermitian := by
  ext i j
  simp only [gcdGram, conjTranspose_apply, of_apply, star_trivial]
  rw [Nat.gcd_comm, mul_comm (x j : ℝ)]

lemma bound (x : Fin n → ℕ) (i : Fin n) : x i ≤ ∑ j, x j :=
  single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma gram_psd (x : Fin n → ℕ) (hx : ∀ i, 0 < x i) : (gcdGram x).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (gram_herm x) fun c => ?_
  rw [quad x hx _ (bound x)]
  exact sum_nonneg fun p _ => by positivity

lemma gram_pd (x : Fin n → ℕ) (hx : ∀ i, 0 < x i) (hinj : Function.Injective x) :
    (gcdGram x).PosDef := by
  refine .of_dotProduct_mulVec_pos (gram_herm x) fun c hc => ?_
  rw [quad x hx _ (bound x)]
  obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.1 hc
  obtain ⟨i, hi, hmax⟩ := exists_max_image (univ.filter fun i => c i ≠ 0) x ⟨i₀, by simpa using hi₀⟩
  simp only [mem_filter, mem_univ, true_and] at hi hmax
  refine sum_pos' (fun p _ => by positivity) ⟨(x i, x i), ?_, ?_⟩
  · have := bound x i
    simp only [mem_product, mem_range]
    omega
  · have h1 : ∑ j, ind (x i, x i) (x j) * (c j / x j) = c i / x i := by
      rw [sum_eq_single i]
      · simp [ind]
      · intro j _ hji
        by_cases hd : x i ∣ x j
        · have h2 : x i ≤ x j := Nat.le_of_dvd (hx j) hd
          have h3 : c j = 0 := by
            by_contra h
            exact hji (hinj (le_antisymm (hmax j h) h2))
          rw [h3, zero_div, mul_zero]
        · simp [ind, hd]
      · intro h; exact absurd (mem_univ i) h
    rw [h1]
    have h4 : (0 : ℝ) < Nat.totient (x i) := Nat.cast_pos.2 (Nat.totient_pos.2 (hx i))
    have h5 : (0 : ℝ) < x i := Nat.cast_pos.2 (hx i)
    positivity

lemma gram_diag (x : Fin n → ℕ) (hx : ∀ i, 0 < x i) (i : Fin n) : gcdGram x i i = 1 := by
  have h5 : (x i : ℝ) ≠ 0 := (Nat.cast_pos.2 (hx i)).ne'
  simp only [gcdGram, of_apply, Nat.gcd_self]
  field_simp

open scoped MatrixOrder in
lemma factor {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, M = Bᵀ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨B, hB.trans ?_⟩
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

lemma mixture (hn : 0 < n) (x : Fin n → ℕ) (hx : ∀ i, 0 < x i) :
    ∃ φ : Fin n → (Fin n → ℝ), (∀ i j, φ i ⬝ᵥ φ j = gcdGram x i j) ∧ (∀ i, φ i ⬝ᵥ φ i = 1) ∧
      IsDensity ((n : ℝ)⁻¹ • gcdGram x) ∧ IsDensity ((n : ℝ)⁻¹ • ∑ i, vecMulVec (φ i) (φ i)) ∧
      ((n : ℝ)⁻¹ • gcdGram x).charpoly = ((n : ℝ)⁻¹ • ∑ i, vecMulVec (φ i) (φ i)).charpoly := by
  obtain ⟨B, hB⟩ := factor (gram_psd x hx)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have h1 : ∀ i j, Bᵀ i ⬝ᵥ Bᵀ j = gcdGram x i j := fun i j => by
    rw [hB, mul_apply]
    rfl
  have h2 : ∑ i, vecMulVec (Bᵀ i) (Bᵀ i) = B * Bᵀ := by
    ext a b
    rw [Matrix.sum_apply, mul_apply]
    rfl
  have t1 : (gcdGram x).trace = n := by
    simp [trace, gram_diag x hx]
  have t2 : (B * Bᵀ).trace = n := by rw [trace_mul_comm, ← hB, t1]
  have p2 : (B * Bᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨fun i => Bᵀ i, h1, fun i => (h1 i i).trans (gram_diag x hx i),
    ⟨(gram_psd x hx).smul hn0, by rw [trace_smul, t1, smul_eq_mul, inv_mul_cancel₀ hn']⟩, ?_, ?_⟩
  · rw [h2]
    exact ⟨p2.smul hn0, by rw [trace_smul, t2, smul_eq_mul, inv_mul_cancel₀ hn']⟩
  · rw [h2, hB, ← smul_mul, charpoly_mul_comm, Matrix.mul_smul]

end MO396643

open MO396643 OMA.S_mo_396643_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_396643_c2.main := by
  intro n x hn hx
  refine ⟨gram_pd x hx, mixture hn x hx, fun σ => ?_, fun c hc => ?_⟩
  · exact Matrix.charpoly_reindex σ.symm (gcdGram x)
  · ext i j
    have h1 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
    simp only [gcdGram, Matrix.of_apply, Nat.gcd_mul_left, Nat.cast_mul]
    rw [show (c : ℝ) * x i * (c * x j) = c ^ 2 * (x i * x j) by ring, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 h1)]
