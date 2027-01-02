import OMAStatements.S_arxiv_2508_01301_c2
import Mathlib

/-!
Proof of arxiv-2508.01301-c2. Source of the statement and of the overall argument: D. Levin, H.-G. Shin, A. Zuevsky,
https://arxiv.org/abs/2508.01301, Proposition 1. The ingredients the paper quotes are proved here from scratch:
* Jacobi's identity `theta_1'(0) = i eta^3`, through moments of the finite form of the triple product;
* the expansion of the twisted Weierstrass function as a theta quotient (Kronecker), by comparing the coefficients
  of the product of the series with `theta_1`, and the identity theorem off the lattice;
* the Frobenius-Fay determinant identity, by Schur complements from the three-term identity for `theta_1`;
* the bordered version for the untwisted case, by letting the twist tend to zero.
-/

open Complex Finset

namespace G2508


/-- The three-term identity in the form of a `2 × 2` determinant. -/
theorem two_id (T : ℂ → ℂ) (hodd : ∀ z, T (-z) = - T z)
    (h3 : ∀ a b c d, T (a+b)*T (a-b)*(T (c+d)*T (c-d)) + T (b+c)*T (b-c)*(T (a+d)*T (a-d))
      + T (c+a)*T (c-a)*(T (b+d)*T (b-d)) = 0) (X Y x y t : ℂ) :
    T (X-Y+t) * T (x-y+t) * (T (X-y) * T (x-Y)) - T (x-Y+t) * T (X-y+t) * (T (X-Y) * T (x-y))
      = - (T t * T (X-Y+t+(x-y)) * (T (X-x) * T (Y-y))) := by
  have h := h3 ((X-Y+(x-y))/2+t) ((X-Y+(x-y))/2) ((X-x+(Y-y))/2) ((X-x-(Y-y))/2)
  have e1 : (X-Y+(x-y))/2+t + (X-Y+(x-y))/2 = X-Y+t+(x-y) := by ring
  have e2 : (X-Y+(x-y))/2+t - (X-Y+(x-y))/2 = t := by ring
  have e3 : (X-x+(Y-y))/2 + (X-x-(Y-y))/2 = X-x := by ring
  have e4 : (X-x+(Y-y))/2 - (X-x-(Y-y))/2 = Y-y := by ring
  have e5 : (X-Y+(x-y))/2 + (X-x+(Y-y))/2 = X-y := by ring
  have e6 : (X-Y+(x-y))/2 - (X-x+(Y-y))/2 = x-Y := by ring
  have e7 : (X-Y+(x-y))/2+t + (X-x-(Y-y))/2 = X-Y+t := by ring
  have e8 : (X-Y+(x-y))/2+t - (X-x-(Y-y))/2 = x-y+t := by ring
  have e9 : (X-x+(Y-y))/2 + ((X-Y+(x-y))/2+t) = X-y+t := by ring
  have e10 : (X-x+(Y-y))/2 - ((X-Y+(x-y))/2+t) = -(x-Y+t) := by ring
  have e11 : (X-Y+(x-y))/2 + (X-x-(Y-y))/2 = X-Y := by ring
  have e12 : (X-Y+(x-y))/2 - (X-x-(Y-y))/2 = x-y := by ring
  rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,hodd] at h
  linear_combination h

theorem schur {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (h : M 0 0 ≠ 0) :
    M.det = M 0 0 * (Matrix.of fun i j : Fin n => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0).det := by
  let c : Fin (n+1) → ℂ := Fin.cons 0 fun i => M i.succ 0 / M 0 0
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of fun i j => M i j - c i * M 0 j
  have h1 : M.det = B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
    intro i j
    simp [B, c]
  rw [h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
    have h2 : B 0 0 = M 0 0 := by simp [B, c]
    rw [h2]
    congr 2
    ext i j
    simp [B, c]
    ring
  · intro i _
    have h2 : B i.succ 0 = 0 := by simp [B, c, h]
    rw [h2]; ring

theorem frob (T : ℂ → ℂ) (hc : Continuous T) (hodd : ∀ z, T (-z) = - T z)
    (h3 : ∀ a b c d, T (a+b)*T (a-b)*(T (c+d)*T (c-d)) + T (b+c)*T (b-c)*(T (a+d)*T (a-d))
      + T (c+a)*T (c-a)*(T (b+d)*T (b-d)) = 0)
    (hd : Dense {z | T z ≠ 0}) :
    ∀ n : ℕ, ∀ (x y : Fin (n+1) → ℂ) (t : ℂ), (∀ i j, T (x i - y j) ≠ 0) →
      (Matrix.of fun i j => T (x i - y j + t) / T (x i - y j)).det * ∏ i, ∏ j, T (x i - y j) =
      (-1)^((n+1)*n/2) * T t ^ n * T (∑ i, (x i - y i) + t) *
        ((∏ i, ∏ k ∈ Ioi i, T (x i - x k)) * ∏ i, ∏ k ∈ Ioi i, T (y i - y k)) := by
  intro n
  induction n with
  | zero =>
    intro x y t h
    simp [h 0 0]
  | succ m ih =>
    intro x y t h
    revert t
    rw [← funext_iff (f := fun t => (Matrix.of fun i j => T (x i - y j + t) / T (x i - y j)).det * ∏ i, ∏ j, T (x i - y j))
      (g := fun t => (-1)^((m+1+1)*(m+1)/2) * T t ^ (m+1) * T (∑ i, (x i - y i) + t) *
        ((∏ i, ∏ k ∈ Ioi i, T (x i - x k)) * ∏ i, ∏ k ∈ Ioi i, T (y i - y k)))]
    refine Continuous.ext_on (s := (fun t => x 0 - y 0 + t) ⁻¹' {z | T z ≠ 0})
      (hd.preimage (isOpenMap_add_left _)) ?_ ?_ ?_
    · refine Continuous.mul (Continuous.matrix_det ?_) continuous_const
      refine continuous_matrix fun i j => ?_
      simp only [Matrix.of_apply]
      fun_prop
    · fun_prop
    · intro t ht
      have ht' : T (x 0 - y 0 + t) ≠ 0 := ht
      simp only
      have hM : (Matrix.of fun i j => T (x i - y j + t) / T (x i - y j)) 0 0 ≠ 0 := by
        simp only [Matrix.of_apply]
        exact div_ne_zero ht' (h 0 0)
      rw [schur _ hM]
      have key : (Matrix.of fun i j : Fin (m+1) =>
          (Matrix.of fun i j => T (x i - y j + t) / T (x i - y j)) i.succ j.succ -
          (Matrix.of fun i j => T (x i - y j + t) / T (x i - y j)) i.succ 0 *
          (Matrix.of fun i j => T (x i - y j + t) / T (x i - y j)) 0 j.succ /
          (Matrix.of fun i j => T (x i - y j + t) / T (x i - y j)) 0 0) =
          Matrix.of fun i j : Fin (m+1) => (T (x 0 - x i.succ) / T (x i.succ - y 0) * (T t / T (x 0 - y 0 + t))) *
            (Matrix.of fun i j : Fin (m+1) => (-(T (y 0 - y j.succ) / T (x 0 - y j.succ))) *
              (Matrix.of fun i j : Fin (m+1) => T (x i.succ - y j.succ + (x 0 - y 0 + t)) / T (x i.succ - y j.succ)) i j) i j := by
        ext i j
        simp only [Matrix.of_apply]
        have h2 := two_id T hodd h3 (x 0) (y 0) (x i.succ) (y j.succ) t
        have a1 := h 0 0
        have a2 := h i.succ j.succ
        have a3 := h 0 j.succ
        have a4 := h i.succ 0
        rw [show x i.succ - y j.succ + (x 0 - y 0 + t) = x 0 - y 0 + t + (x i.succ - y j.succ) by ring]
        field_simp
        linear_combination h2
      rw [key, Matrix.det_mul_column, Matrix.det_mul_row]
      have hih := ih (fun i => x i.succ) (fun i => y i.succ) (x 0 - y 0 + t) (fun i j => h _ _)
      have hs : ∑ i : Fin (m+1+1), (x i - y i) + t = ∑ i : Fin (m+1), (x i.succ - y i.succ) + (x 0 - y 0 + t) := by
        rw [Fin.sum_univ_succ]; ring
      have hsgn : ((-1:ℂ))^((m+1+1)*(m+1)/2) = (-1)^((m+1)*m/2) * (-1)^(m+1) := by
        rw [← pow_add]; congr 1
        have : (m+1+1)*(m+1) = (m+1)*m + 2*(m+1) := by ring
        rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
      have hp : ∏ i : Fin (m+1+1), ∏ j : Fin (m+1+1), T (x i - y j) =
          T (x 0 - y 0) * (∏ j : Fin (m+1), T (x 0 - y j.succ)) * (∏ i : Fin (m+1), T (x i.succ - y 0)) *
           ∏ i : Fin (m+1), ∏ j : Fin (m+1), T (x i.succ - y j.succ) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp_rw [fun i : Fin (m+1) => Fin.prod_univ_succ (fun j => T (x i.succ - y j))]
        rw [Finset.prod_mul_distrib]; ring
      have hv : ∀ u : Fin (m+1+1) → ℂ, ∏ i, ∏ k ∈ Ioi i, T (u i - u k) =
          (∏ j : Fin (m+1), T (u 0 - u j.succ)) * ∏ i : Fin (m+1), ∏ k ∈ Ioi i, T (u i.succ - u k.succ) := by
        intro u
        rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
        simp_rw [Fin.prod_Ioi_succ]
      rw [hs, hsgn, hp, hv x, hv y]
      simp only [Finset.prod_mul_distrib, Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Matrix.of_apply]
      have n1 : ∏ j : Fin (m+1), T (x 0 - y j.succ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h _ _
      have n2 : ∏ j : Fin (m+1), T (x j.succ - y 0) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h _ _
      have n3 := h 0 0
      generalize (Matrix.of fun i j : Fin (m+1) => T (x i.succ - y j.succ + (x 0 - y 0 + t)) / T (x i.succ - y j.succ)).det = Δ at hih ⊢
      generalize ∏ j : Fin (m+1), T (x 0 - y j.succ) = a1 at *
      generalize ∏ j : Fin (m+1), T (x j.succ - y 0) = a2 at *
      generalize T (∑ i : Fin (m+1), (x i.succ - y i.succ) + (x 0 - y 0 + t)) = a3 at *
      generalize ∏ i : Fin (m+1), ∏ j : Fin (m+1), T (x i.succ - y j.succ) = a4 at *
      generalize T (x 0 - y 0 + t) = a5 at *
      generalize T (x 0 - y 0) = a6 at *
      have e : ∀ u v _w : ℂ, a5 / a6 * ((u / a2 * (T t^(m+1) / a5^(m+1))) * ((-1)^(m+1) * (v/a1) * Δ)) * (a6 * a1 * a2 * a4)
          = (-1)^(m+1) * u * v * T t^(m+1) / a5^m * (Δ * a4) := by
        intro u v _
        rw [pow_succ a5 m]
        field_simp
      rw [e _ _ 0, hih]
      field_simp

theorem border {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : ℂ) (hd : d ≠ 0) :
    (Matrix.fromBlocks A (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1)
      (Matrix.of fun _ _ => d : Matrix Unit Unit ℂ)).det = d * (Matrix.of fun i j => A i j - d⁻¹).det := by
  let i1 : Invertible (Matrix.of fun _ _ => d : Matrix Unit Unit ℂ) :=
      ⟨Matrix.of fun _ _ => d⁻¹, by ext; simp [Matrix.mul_apply, hd], by ext; simp [Matrix.mul_apply, hd]⟩
  rw [Matrix.det_fromBlocks₂₂]
  have h1 : ⅟(Matrix.of fun _ _ => d : Matrix Unit Unit ℂ) = Matrix.of fun _ _ => d⁻¹ := rfl
  rw [h1]
  congr 1
  · simp
  · congr 1
    ext i j
    simp [Matrix.mul_apply]

theorem frobQ (T : ℂ → ℂ) (hc : Continuous T) (hodd : ∀ z, T (-z) = - T z)
    (h3 : ∀ a b c d, T (a+b)*T (a-b)*(T (c+d)*T (c-d)) + T (b+c)*T (b-c)*(T (a+d)*T (a-d))
      + T (c+a)*T (c-a)*(T (b+d)*T (b-d)) = 0)
    (hd : Dense {z | T z ≠ 0}) (T' : ℂ → ℂ) (hT' : ∀ z, HasDerivAt T (T' z) z) (hD : T' 0 ≠ 0)
    (n : ℕ) (x y : Fin (n+1) → ℂ) (h : ∀ i j, T (x i - y j) ≠ 0) :
    (Matrix.fromBlocks (Matrix.of fun i j => T' (x i - y j) / T (x i - y j)) (Matrix.of fun _ _ => 1)
      (Matrix.of fun _ _ => 1) (0 : Matrix Unit Unit ℂ)).det * ∏ i, ∏ j, T (x i - y j) =
      -((-1)^((n+1)*n/2) * T' 0 ^ n * T (∑ i, (x i - y i)) *
        ((∏ i, ∏ k ∈ Ioi i, T (x i - x k)) * ∏ i, ∏ k ∈ Ioi i, T (y i - y k))) := by
  have hT0 : T 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linear_combination this / 2
  have hev : ∀ᶠ t in nhdsWithin (0:ℂ) {0}ᶜ, T t ≠ 0 := by
    have := (hT' 0).eventually_ne (c := 0) hD
    simpa using this
  let G : ℂ → ℂ := fun t => (Matrix.fromBlocks
    (Matrix.of fun i j => ((T (x i - y j + t) - T (x i - y j)) * T' 0 / (T t * T (x i - y j))))
    (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => -(T t / T' 0) : Matrix Unit Unit ℂ)).det
      * ∏ i, ∏ j, T (x i - y j)
  have hG1 : ∀ᶠ t in nhdsWithin (0:ℂ) {0}ᶜ, G t = -((-1)^((n+1)*n/2) * T' 0 ^ n * T (∑ i, (x i - y i) + t) *
        ((∏ i, ∏ k ∈ Ioi i, T (x i - x k)) * ∏ i, ∏ k ∈ Ioi i, T (y i - y k))) := by
    filter_upwards [hev] with t ht
    have hf := frob T hc hodd h3 hd n x y t h
    have h1 : (Matrix.of fun i j => (Matrix.of fun i j => ((T (x i - y j + t) - T (x i - y j)) * T' 0 / (T t * T (x i - y j)))) i j - (-(T t / T' 0))⁻¹) =
        (T' 0 / T t) • Matrix.of fun i j => T (x i - y j + t) / T (x i - y j) := by
      ext i j
      have := h i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
    have h2 : G t = -(T t / T' 0) * ((T' 0 / T t)^(n+1) *
        ((Matrix.of fun i j => T (x i - y j + t) / T (x i - y j)).det * ∏ i, ∏ j, T (x i - y j))) := by
      simp only [G]
      rw [border _ _ (neg_ne_zero.2 (div_ne_zero ht hD)), h1, Matrix.det_smul, Fintype.card_fin]
      ring
    rw [h2, hf, div_pow, pow_succ (T t) n, pow_succ (T' 0) n]
    field_simp
  have hG2 : Filter.Tendsto G (nhdsWithin (0:ℂ) {0}ᶜ) (nhds ((Matrix.fromBlocks (Matrix.of fun i j => T' (x i - y j) / T (x i - y j)) (Matrix.of fun _ _ => 1)
      (Matrix.of fun _ _ => 1) (0 : Matrix Unit Unit ℂ)).det * ∏ i, ∏ j, T (x i - y j))) := by
    refine Filter.Tendsto.mul_const _ ?_
    refine ((continuous_id.matrix_det).tendsto _).comp ?_
    have hs0 := (hT' 0).tendsto_slope_zero
    simp only [zero_add, hT0, sub_zero, smul_eq_mul] at hs0
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rcases i with i | i <;> rcases j with j | j
    · change Filter.Tendsto (fun t => (T (x i - y j + t) - T (x i - y j)) * T' 0 / (T t * T (x i - y j))) _
        (nhds (T' (x i - y j) / T (x i - y j)))
      have hs := (hT' (x i - y j)).tendsto_slope_zero
      simp only [smul_eq_mul] at hs
      have := ((hs.div hs0 hD).mul_const (T' 0 / T (x i - y j)))
      have e : T' (x i - y j) / T' 0 * (T' 0 / T (x i - y j)) = T' (x i - y j) / T (x i - y j) := by
        field_simp
      rw [e] at this
      refine this.congr' ?_
      filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
      have ht0 : t ≠ 0 := ht0
      have := h i j
      simp only [Pi.div_apply]
      field_simp
    · simp
    · simp
    · change Filter.Tendsto (fun t => -(T t / T' 0)) _ (nhds 0)
      have : Filter.Tendsto (fun t => -(T t / T' 0)) (nhds 0) (nhds (-(T 0 / T' 0))) :=
        ((hc.div_const _).neg).tendsto 0
      rw [hT0] at this
      simpa using this.mono_left nhdsWithin_le_nhds
  have hG3 : Filter.Tendsto G (nhdsWithin (0:ℂ) {0}ᶜ) (nhds (-((-1)^((n+1)*n/2) * T' 0 ^ n * T (∑ i, (x i - y i)) *
        ((∏ i, ∏ k ∈ Ioi i, T (x i - x k)) * ∏ i, ∏ k ∈ Ioi i, T (y i - y k))))) := by
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hG1) ?_
    have : Continuous fun t => -((-1)^((n+1)*n/2) * T' 0 ^ n * T (∑ i, (x i - y i) + t) *
        ((∏ i, ∏ k ∈ Ioi i, T (x i - x k)) * ∏ i, ∏ k ∈ Ioi i, T (y i - y k))) := by fun_prop
    have h2 := this.tendsto 0
    rw [add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hG2 hG3



/-- Coefficients of the odd theta function. -/
noncomputable def g (τ : ℂ) (n : ℤ) : ℂ := cexp (I * Real.pi * (n + 1/2) ^ 2 * τ + (n + 1/2) * (Real.pi * I))

/-- The odd theta function. -/
noncomputable def Th (τ z : ℂ) : ℂ := ∑' n : ℤ, g τ n * cexp ((n + 1/2) * z)

/-- Its derivative. -/
noncomputable def Th' (τ z : ℂ) : ℂ := ∑' n : ℤ, (n + 1/2) * (g τ n * cexp ((n + 1/2) * z))

lemma piI : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero

lemma exp_int_two_pi (n : ℤ) : cexp (n * (2 * Real.pi * I)) = 1 := Complex.exp_int_mul_two_pi_mul_I n

lemma exp_shift (a b : ℂ) (k : ℤ) (h : a = b + k * (2 * Real.pi * I)) : cexp a = cexp b := by
  rw [h, Complex.exp_add, exp_int_two_pi, mul_one]

lemma exp_shift_neg (a b : ℂ) (k : ℤ) (h : a = b + k * (2 * Real.pi * I) + Real.pi * I) :
    cexp a = -cexp b := by
  rw [h, Complex.exp_add, Complex.exp_add, exp_int_two_pi, mul_one, Complex.exp_pi_mul_I, mul_neg_one]

lemma term_eq (τ z : ℂ) (n : ℤ) : g τ n * cexp ((n + 1/2) * z) =
    cexp (I * Real.pi * τ / 4 + (z + Real.pi * I) / 2) *
      jacobiTheta₂_term n ((z + Real.pi * I) / (2 * (Real.pi * I)) + τ / 2) τ := by
  rw [g, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have := piI
  have h : 2 * (Real.pi:ℂ) * I * n * ((z + Real.pi * I) / (2 * (Real.pi * I)) + τ / 2) =
    n * (z + Real.pi * I) + Real.pi * I * n * τ := by
    field_simp
  rw [h]; ring

lemma hasSum_Th {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun n : ℤ => g τ n * cexp ((n + 1/2) * z)) (Th τ z) := by
  refine Summable.hasSum ?_
  simp_rw [term_eq]
  exact ((summable_jacobiTheta₂_term_iff _ τ).2 hτ).mul_left _

lemma Th_eq (τ z : ℂ) : Th τ z = cexp (I * Real.pi * τ / 4 + (z + Real.pi * I) / 2) *
      jacobiTheta₂ ((z + Real.pi * I) / (2 * (Real.pi * I)) + τ / 2) τ := by
  rw [Th, jacobiTheta₂, ← tsum_mul_left]
  simp_rw [term_eq]

lemma hasSum_Th' {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun n : ℤ => (n + 1/2) * (g τ n * cexp ((n + 1/2) * z))) 
     (cexp (I * Real.pi * τ / 4 + (z + Real.pi * I) / 2) * 
      (jacobiTheta₂' ((z + Real.pi * I) / (2 * (Real.pi * I)) + τ / 2) τ / (2 * (Real.pi * I))) + 
      1/2 * Th τ z) := by
  have h1 := ((hasSum_jacobiTheta₂'_term ((z + Real.pi * I) / (2 * (Real.pi * I)) + τ / 2) hτ).div_const (2 * (Real.pi * I))).mul_left
    (cexp (I * Real.pi * τ / 4 + (z + Real.pi * I) / 2))
  have h2 := h1.add ((hasSum_Th hτ z).mul_left (1/2))
  refine h2.congr_fun ?_
  intro n
  have := piI
  rw [term_eq, jacobiTheta₂'_term, jacobiTheta₂_term]
  field_simp

lemma hasDerivAt_Th {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : HasDerivAt (Th τ) (Th' τ z) z := by
  have h1 : Th' τ z = _ := (hasSum_Th' hτ z).tsum_eq
  have h2 : Th τ = fun z => _ := funext fun z => Th_eq τ z
  rw [h1, Th_eq τ z, h2]
  have := piI
  have a1 : HasDerivAt (fun z : ℂ => I * Real.pi * τ / 4 + (z + Real.pi * I) / 2) (1/2) z := by
    simpa using (((hasDerivAt_id z).add_const (Real.pi * I)).div_const 2).const_add (I * Real.pi * τ / 4)
  have a2 : HasDerivAt (fun z : ℂ => (z + Real.pi * I) / (2 * (Real.pi * I)) + τ / 2) (1/(2 * (Real.pi * I))) z := by
    simpa using (((hasDerivAt_id z).add_const (Real.pi * I)).div_const (2 * (Real.pi * I))).add_const (τ/2)
  have a3 := (hasDerivAt_jacobiTheta₂_fst ((z + Real.pi * I) / (2 * (Real.pi * I)) + τ / 2) hτ).comp z a2
  have a4 := a1.cexp.mul a3
  refine HasDerivAt.congr_deriv a4 ?_
  simp only [Function.comp_def]
  ring

lemma g_symm (τ : ℂ) (n : ℤ) : g τ (-1 - n) = - g τ n := by
  rw [g, g]
  refine exp_shift_neg _ _ (-n - 1) ?_
  push_cast
  ring

lemma Th_odd (τ z : ℂ) : Th τ (-z) = - Th τ z := by
  rw [Th, Th, ← tsum_neg, ← (Equiv.subLeft (-1:ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.subLeft_apply]
  rw [g_symm]
  have : (((-1 - n : ℤ):ℂ) + 1/2) * (-z) = (n + 1/2) * z := by push_cast; ring
  rw [this]; ring

lemma Th_zero (τ : ℂ) : Th τ 0 = 0 := by
  have := Th_odd τ 0
  rw [neg_zero] at this
  linear_combination this / 2

lemma Th_add_lattice (τ z : ℂ) (m n : ℤ) : Th τ (z + 2 * Real.pi * I * (m + n * τ)) =
    cexp (-(I * Real.pi * n^2 * τ) - n * (z + Real.pi * I) + m * (Real.pi * I)) * Th τ z := by
  rw [Th, Th, ← tsum_mul_left, ← (Equiv.addRight n).tsum_eq (fun k : ℤ => _ * (g τ k * cexp ((k + 1/2) * z)))]
  refine tsum_congr fun k => ?_
  simp only [Equiv.coe_addRight, g]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  refine exp_shift _ _ (m * k) ?_
  push_cast
  ring

/-- Even part. -/
noncomputable def Aa (τ x : ℂ) : ℂ := ∑' k : ℤ, cexp (2 * Real.pi * I * k^2 * τ + 2 * k * x)
/-- Odd part. -/
noncomputable def Bb (τ x : ℂ) : ℂ := ∑' k : ℤ, cexp (2 * Real.pi * I * (k + 1/2)^2 * τ + (2 * k + 1) * x)

lemma hasSum_Aa {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    HasSum (fun k : ℤ => cexp (2 * Real.pi * I * k^2 * τ + 2 * k * x)) (Aa τ x) := by
  refine Summable.hasSum ?_
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  refine ((summable_jacobiTheta₂_term_iff (x / (Real.pi * I)) (2*τ)).2 h2).congr fun k => ?_
  rw [jacobiTheta₂_term]
  congr 1
  have := piI
  have h : 2 * (Real.pi:ℂ) * I * k * (x / (Real.pi * I)) = 2 * k * x := by field_simp
  rw [h]; ring

lemma hasSum_Bb {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    HasSum (fun k : ℤ => cexp (2 * Real.pi * I * (k + 1/2)^2 * τ + (2 * k + 1) * x)) (Bb τ x) := by
  refine Summable.hasSum ?_
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  refine (((summable_jacobiTheta₂_term_iff (x / (Real.pi * I) + τ) (2*τ)).2 h2).mul_left (cexp (Real.pi * I * τ / 2 + x))).congr fun k => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  have := piI
  have h : 2 * (Real.pi:ℂ) * I * k * (x / (Real.pi * I) + τ) = 2 * k * x + 2 * Real.pi * I * k * τ := by field_simp
  rw [h]; ring

lemma hasSum_mul' {f h : ℤ → ℂ} {a b : ℂ} (hf : HasSum f a) (hh : HasSum h b) :
    HasSum (fun p : ℤ × ℤ => f p.1 * h p.2) (a * b) :=
  hf.mul hh (summable_mul_of_summable_norm hf.summable.norm hh.summable.norm)

lemma Th_mul {τ : ℂ} (hτ : 0 < τ.im) (x y : ℂ) :
    Th τ (x + y) * Th τ (x - y) = Aa τ x * Bb τ y - Bb τ x * Aa τ y := by
  let F : ℤ × ℤ → ℂ := fun p => (g τ p.1 * cexp ((p.1 + 1/2) * (x+y))) * (g τ p.2 * cexp ((p.2 + 1/2) * (x-y)))
  have h1 : HasSum F (Th τ (x + y) * Th τ (x - y)) :=
    by have h := hasSum_mul' (hasSum_Th hτ (x+y)) (hasSum_Th hτ (x-y)); exact h
  let i1 : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 + p.2, p.1 - p.2 - 1)
  let i2 : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 + p.2, p.1 - p.2)
  have hi1 : Function.Injective i1 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [i1, Prod.mk.injEq] at h ⊢
    omega
  have hi2 : Function.Injective i2 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [i2, Prod.mk.injEq] at h ⊢
    omega
  have hc : IsCompl (Set.range i1) (Set.range i2) := by
    constructor
    · rw [Set.disjoint_iff]
      rintro ⟨a, b⟩ ⟨⟨⟨c, d⟩, h⟩, ⟨⟨e, f⟩, h'⟩⟩
      simp only [i1, i2, Prod.mk.injEq] at h h'
      omega
    · rw [codisjoint_iff_le_sup]
      rintro ⟨a, b⟩ -
      rcases Int.even_or_odd' (a - b) with ⟨k, hk | hk⟩
      · right; exact ⟨(b + k, k), by simp only [i2, Prod.mk.injEq]; omega⟩
      · left; exact ⟨(b + k + 1, k), by simp only [i1, Prod.mk.injEq]; omega⟩
  have e1 : HasSum (F ∘ i1) (Aa τ x * Bb τ y) := by
    refine (hasSum_mul' (hasSum_Aa hτ x) (hasSum_Bb hτ y)).congr_fun ?_
    rintro ⟨k, l⟩
    simp only [F, i1, Function.comp, g]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine exp_shift _ _ k ?_
    push_cast
    ring
  have e2 : HasSum (F ∘ i2) (-(Bb τ x * Aa τ y)) := by
    refine (hasSum_mul' (hasSum_Bb hτ x) (hasSum_Aa hτ y)).neg.congr_fun ?_
    rintro ⟨k, l⟩
    simp only [F, i2, Function.comp, g]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine exp_shift_neg _ _ k ?_
    push_cast
    ring
  have := HasSum.add_isCompl hc (hi1.hasSum_range_iff.2 e1) (hi2.hasSum_range_iff.2 e2)
  rw [h1.unique this]; ring

lemma Th_three {τ : ℂ} (hτ : 0 < τ.im) (a b c d : ℂ) :
    Th τ (a+b)*Th τ (a-b)*(Th τ (c+d)*Th τ (c-d)) + Th τ (b+c)*Th τ (b-c)*(Th τ (a+d)*Th τ (a-d))
      + Th τ (c+a)*Th τ (c-a)*(Th τ (b+d)*Th τ (b-d)) = 0 := by
  simp only [Th_mul hτ]
  ring


/-! ### Jacobi's identity for the derivative at zero -/

noncomputable def qq (τ : ℂ) : ℂ := cexp (2 * Real.pi * I * τ)

lemma qq_ne (τ : ℂ) : qq τ ≠ 0 := Complex.exp_ne_zero _

lemma norm_qq (τ : ℂ) : ‖qq τ‖ = Real.exp (-(2 * Real.pi * τ.im)) := by
  rw [qq, Complex.norm_exp]
  congr 1
  simp

lemma norm_qq_lt {τ : ℂ} (hτ : 0 < τ.im) : ‖qq τ‖ < 1 := by
  rw [norm_qq, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith [mul_pos this hτ]

lemma qq_zpow (τ : ℂ) (n : ℤ) : qq τ ^ n = cexp (2 * Real.pi * I * τ * n) := by
  rw [qq, ← Complex.exp_int_mul]; congr 1; ring

lemma g_succ (τ : ℂ) (n : ℤ) : g τ (n + 1) = -(qq τ ^ (n + 1)) * g τ n := by
  rw [qq_zpow, g, g, neg_mul, ← Complex.exp_add]
  refine exp_shift_neg _ _ 0 ?_
  push_cast
  ring

noncomputable def qp (q : ℂ) (n : ℕ) : ℂ := ∏ k ∈ range n, (1 - q ^ (k + 1))

noncomputable def rr (q : ℂ) (j : ℤ) : ℂ := if j < 0 then 0 else (qp q j.toNat)⁻¹

lemma one_sub_pow_ne {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : 1 - q ^ (k + 1) ≠ 0 := by
  intro h
  have h1 : q ^ (k+1) = 1 := by linear_combination -h
  have h2 : ‖q‖ ^ (k+1) = 1 := by rw [← norm_pow, h1, norm_one]
  exact absurd h2 (pow_lt_one₀ (norm_nonneg _) hq (by omega)).ne

lemma qp_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : qp q n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => one_sub_pow_ne hq k

lemma qp_succ (q : ℂ) (n : ℕ) : qp q (n + 1) = qp q n * (1 - q ^ (n + 1)) := by
  rw [qp, Finset.prod_range_succ, qp]

lemma rr_rec {q : ℂ} (hq : ‖q‖ < 1) (j : ℤ) : rr q (j - 1) = (1 - q ^ j) * rr q j := by
  rcases lt_trichotomy j 0 with h | h | h
  · simp [rr, h, show j < 1 by omega]
  · subst h; simp [rr]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨(j-1).toNat, by omega⟩
    have e1 : ((n:ℤ) + 1 - 1) = n := by ring
    have e2 : ((n:ℤ)+1).toNat = n + 1 := by omega
    rw [e1, rr, rr, if_neg (by omega), if_neg (by omega), e2, Int.toNat_natCast, qp_succ]
    have h1 := one_sub_pow_ne hq n
    have h2 := qp_ne hq n
    have e3 : q ^ ((n:ℤ)+1) = q ^ (n+1) := by exact_mod_cast zpow_natCast q (n+1)
    rw [e3]
    field_simp

noncomputable def cc (τ : ℂ) (N : ℕ) (m : ℤ) : ℂ := qp (qq τ) (2*N) * rr (qq τ) (N + m) * rr (qq τ) (N - m) * g τ m

lemma cc_succ {τ : ℂ} (hτ : 0 < τ.im) (N : ℕ) (m : ℤ) : cc τ (N+1) m =
    (1 + qq τ ^ (2*N+1)) * cc τ N m - qq τ ^ (N+1) * cc τ N (m-1) - qq τ ^ N * cc τ N (m+1) := by
  have hq := norm_qq_lt hτ
  have hq0 := qq_ne τ
  have g1 : g τ (m+1) = -(qq τ ^ (m+1)) * g τ m := g_succ τ m
  have g2 : g τ (m-1) = -(qq τ ^ (-m)) * g τ m := by
    have h := g_succ τ (m-1)
    rw [sub_add_cancel] at h
    rw [h, zpow_neg]
    have := zpow_ne_zero m hq0
    field_simp
  have r1 := rr_rec hq (N + 1 + m)
  have r2 := rr_rec hq (N + m)
  have r3 := rr_rec hq (N + 1 - m)
  have r4 := rr_rec hq (N - m)
  rw [show (N:ℤ) + 1 + m - 1 = N + m by ring] at r1
  rw [show (N:ℤ) + 1 - m - 1 = N - m by ring] at r3
  have q1 : qp (qq τ) (2*(N+1)) = qp (qq τ) (2*N) * (1 - qq τ ^ (2*N+1)) * (1 - qq τ ^ (2*N+2)) := by
    rw [show 2*(N+1) = 2*N+1+1 by ring, qp_succ, qp_succ]
  simp only [cc]
  rw [g1, g2, q1]
  rw [show (N:ℤ) + (m-1) = N + m - 1 by ring, show (N:ℤ) - (m-1) = N + 1 - m by ring,
    show (N:ℤ) + (m+1) = N + 1 + m by ring, show (N:ℤ) - (m+1) = N - m - 1 by ring]
  push_cast
  rw [r2, r4, r1, r3]
  generalize rr (qq τ) (N + 1 + m) = R
  generalize rr (qq τ) (N + 1 - m) = S
  have p1 : qq τ ^ ((N:ℤ) + 1 + m) = qq τ * qq τ ^ N * qq τ ^ m := by
    rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_natCast, zpow_one]; ring
  have p2 : qq τ ^ ((N:ℤ) + m) = qq τ ^ N * qq τ ^ m := by
    rw [zpow_add₀ hq0, zpow_natCast]
  have p3 : qq τ ^ ((N:ℤ) + 1 - m) = qq τ * qq τ ^ N / qq τ ^ m := by
    rw [zpow_sub₀ hq0, zpow_add₀ hq0, zpow_natCast, zpow_one]; ring
  have p4 : qq τ ^ ((N:ℤ) - m) = qq τ ^ N / qq τ ^ m := by
    rw [zpow_sub₀ hq0, zpow_natCast]
  have p5 : qq τ ^ (m+1) = qq τ * qq τ ^ m := by rw [zpow_add₀ hq0, zpow_one]; ring
  rw [p1, p2, p3, p4, p5, zpow_neg]
  have hm := zpow_ne_zero m hq0
  generalize qq τ ^ m = M at *
  field_simp
  ring

lemma cc_moments {τ : ℂ} (hτ : 0 < τ.im) (N : ℕ) : HasSum (fun m : ℤ => cc τ (N+1) m) 0 ∧
    HasSum (fun m : ℤ => (m:ℂ) * cc τ (N+1) m) (g τ 0 * qp (qq τ) N * qp (qq τ) (N+1)) := by
  have step : ∀ (N : ℕ) (a b : ℂ), HasSum (fun m : ℤ => cc τ N m) a → HasSum (fun m : ℤ => (m:ℂ) * cc τ N m) b →
      HasSum (fun m : ℤ => cc τ (N+1) m) ((1 + qq τ ^ (2*N+1)) * a - qq τ ^ (N+1) * a - qq τ ^ N * a) ∧
      HasSum (fun m : ℤ => (m:ℂ) * cc τ (N+1) m) ((1 + qq τ ^ (2*N+1)) * b - qq τ ^ (N+1) * (b + a) - qq τ ^ N * (b - a)) := by
    intro N a b ha hb
    have ha1 : HasSum (fun m : ℤ => cc τ N (m-1)) a := by
      have h := (Equiv.subRight (1:ℤ)).hasSum_iff.2 ha; exact h
    have ha2 : HasSum (fun m : ℤ => cc τ N (m+1)) a := by
      have h := (Equiv.addRight (1:ℤ)).hasSum_iff.2 ha; exact h
    have hb1 : HasSum (fun m : ℤ => ((m-1:ℤ):ℂ) * cc τ N (m-1)) b := by
      have h := (Equiv.subRight (1:ℤ)).hasSum_iff.2 hb; exact h
    have hb2 : HasSum (fun m : ℤ => ((m+1:ℤ):ℂ) * cc τ N (m+1)) b := by
      have h := (Equiv.addRight (1:ℤ)).hasSum_iff.2 hb; exact h
    constructor
    · refine (((ha.mul_left _).sub (ha1.mul_left _)).sub (ha2.mul_left _)).congr_fun fun m => ?_
      exact cc_succ hτ N m
    · refine (((hb.mul_left _).sub ((hb1.add ha1).mul_left _)).sub ((hb2.sub ha2).mul_left _)).congr_fun fun m => ?_
      rw [cc_succ hτ N m]
      push_cast
      ring
  induction N with
  | zero =>
    have h0 : ∀ m : ℤ, m ≠ 0 → cc τ 0 m = 0 := by
      intro m hm
      rcases lt_or_gt_of_ne hm with h | h
      · simp [cc, rr, h]
      · simp [cc, rr, h]
    have a0 : HasSum (fun m : ℤ => cc τ 0 m) (g τ 0) := by
      have := hasSum_single (f := fun m : ℤ => cc τ 0 m) 0 h0
      simpa [cc, rr, qp] using this
    have b0 : HasSum (fun m : ℤ => (m:ℂ) * cc τ 0 m) 0 := by
      have := hasSum_single (f := fun m : ℤ => (m:ℂ) * cc τ 0 m) 0 (fun m hm => by simp [h0 m hm])
      simpa using this
    obtain ⟨h1, h2⟩ := step 0 _ _ a0 b0
    constructor
    · convert h1 using 1; ring
    · convert h2 using 1; simp [qp]; ring
  | succ N ih =>
    obtain ⟨h1, h2⟩ := step (N+1) _ _ ih.1 ih.2
    constructor
    · convert h1 using 1; ring
    · convert h2 using 1
      rw [qp_succ _ (N+1), qp_succ _ N]; ring

lemma rr_tendsto {q Q : ℂ} (hQ : Filter.Tendsto (qp q) Filter.atTop (nhds Q)) (hQ0 : Q ≠ 0)
    (f : ℕ → ℤ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun N => rr q (f N)) Filter.atTop (nhds Q⁻¹) := by
  have h1 : Filter.Tendsto (fun N => (f N).toNat) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun b => ?_
    filter_upwards [Filter.tendsto_atTop.1 hf (b:ℤ)] with N hN
    omega
  refine ((hQ.comp h1).inv₀ hQ0).congr' ?_
  filter_upwards [Filter.tendsto_atTop.1 hf 0] with N hN
  rw [rr, if_neg (by omega)]
  rfl

lemma Th'_zero {τ : ℂ} (hτ : 0 < τ.im) : Th' τ 0 = I * ModularForm.eta τ ^ 3 := by
  have hq := norm_qq_lt hτ
  set q := qq τ with hqdef
  have hmul := ModularForm.multipliable_one_sub_pow hq
  set Q : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1)) with hQdef
  have hQ : Filter.Tendsto (qp q) Filter.atTop (nhds Q) := hmul.hasProd.tendsto_prod_nat
  have heta : ModularForm.eta τ = cexp (2 * Real.pi * I * τ / 24) * Q := by
    rw [ModularForm.eta]
    refine congrArg₂ (· * ·) ?_ (tprod_congr fun n => ?_)
    · simp [Function.Periodic.qParam]
    · rw [ModularForm.eta_q_eq_pow]
      rfl
  have hQ0 : Q ≠ 0 := by
    have := ModularForm.eta_ne_zero (z := τ) hτ
    rw [heta] at this
    exact right_ne_zero_of_mul this
  obtain ⟨C1, hC1⟩ := hQ.norm.bddAbove_range
  obtain ⟨C2, hC2⟩ := (hQ.inv₀ hQ0).norm.bddAbove_range
  have hC1' : ∀ n, ‖qp q n‖ ≤ C1 := fun n => hC1 ⟨n, rfl⟩
  have hC2' : ∀ j, ‖rr q j‖ ≤ C2 := by
    intro j
    rw [rr]
    split_ifs
    · rw [norm_zero]; exact (norm_nonneg _).trans (hC2 ⟨0, rfl⟩)
    · exact hC2 ⟨_, rfl⟩
  have hC1n : 0 ≤ C1 := (norm_nonneg _).trans (hC1' 0)
  have hC2n : 0 ≤ C2 := (norm_nonneg _).trans (hC2' 0)
  have s1 : HasSum (fun n : ℤ => g τ n) 0 := by
    have := hasSum_Th hτ 0
    rw [Th_zero] at this
    simpa using this
  have s2 : HasSum (fun n : ℤ => ((n:ℂ) + 1/2) * g τ n) (Th' τ 0) := by
    have := (hasSum_Th' hτ 0).summable.hasSum
    simpa [Th'] using this
  have s3 : HasSum (fun n : ℤ => (n:ℂ) * g τ n) (Th' τ 0) := by
    have := s2.sub (s1.mul_left (1/2))
    simp only [mul_zero, sub_zero] at this
    refine this.congr_fun fun n => ?_
    ring
  have hlim : Filter.Tendsto (fun N : ℕ => ∑' m : ℤ, (m:ℂ) * cc τ (N+1) m) Filter.atTop
      (nhds (∑' m : ℤ, Q⁻¹ * ((m:ℂ) * g τ m))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℤ => C1 * C2 * C2 * ‖(m:ℂ) * g τ m‖)
      (s3.summable.norm.mul_left _) ?_ ?_
    · intro m
      have t1 : Filter.Tendsto (fun N : ℕ => qp q (2*(N+1))) Filter.atTop (nhds Q) :=
        hQ.comp (Filter.tendsto_atTop.2 fun b => by
          filter_upwards [Filter.eventually_ge_atTop b] with N hN; omega)
      have t2 := rr_tendsto hQ hQ0 (fun N : ℕ => ((N+1:ℕ):ℤ) + m) (Filter.tendsto_atTop.2 fun b => by
          filter_upwards [Filter.eventually_ge_atTop (b - m).toNat] with N hN; omega)
      have t3 := rr_tendsto hQ hQ0 (fun N : ℕ => ((N+1:ℕ):ℤ) - m) (Filter.tendsto_atTop.2 fun b => by
          filter_upwards [Filter.eventually_ge_atTop (b + m).toNat] with N hN; omega)
      have := (((t1.mul t2).mul t3).mul_const (g τ m)).const_mul (m:ℂ)
      have e : (m:ℂ) * (Q * Q⁻¹ * Q⁻¹ * g τ m) = Q⁻¹ * ((m:ℂ) * g τ m) := by
        field_simp
      rw [e] at this
      exact this
    · refine Filter.Eventually.of_forall fun N m => ?_
      have : (m:ℂ) * cc τ (N+1) m = qp q (2*(N+1)) * rr q ((N+1:ℕ) + m) * rr q ((N+1:ℕ) - m) * ((m:ℂ) * g τ m) := by
        rw [cc]; ring
      rw [this, norm_mul, norm_mul, norm_mul]
      have b1 := hC1' (2*(N+1))
      have b2 := hC2' ((N+1:ℕ) + m)
      have b3 := hC2' ((N+1:ℕ) - m)
      gcongr
  have hlim2 : Filter.Tendsto (fun N : ℕ => ∑' m : ℤ, (m:ℂ) * cc τ (N+1) m) Filter.atTop (nhds (g τ 0 * Q * Q)) := by
    have : (fun N : ℕ => ∑' m : ℤ, (m:ℂ) * cc τ (N+1) m) = fun N => g τ 0 * qp q N * qp q (N+1) :=
      funext fun N => (cc_moments hτ N).2.tsum_eq
    rw [this]
    exact (hQ.const_mul _).mul (hQ.comp (Filter.tendsto_add_atTop_nat 1))
  have h := tendsto_nhds_unique hlim hlim2
  rw [tsum_mul_left, s3.tsum_eq] at h
  have h2 : Th' τ 0 = g τ 0 * Q^3 := by
    field_simp at h
    linear_combination h
  rw [h2, heta, mul_pow, ← Complex.exp_nat_mul, g]
  have : cexp (I * Real.pi * ((0:ℤ) + 1/2)^2 * τ + ((0:ℤ) + 1/2) * (Real.pi * I)) =
      cexp (Real.pi / 2 * I) * cexp ((3:ℕ) * (2 * Real.pi * I * τ / 24)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [this, Complex.exp_pi_div_two_mul_I]; ring


/-! ### The Kronecker type series -/

/-- Coefficients `1 / (1 - v q^n)` (zero when the denominator vanishes). -/
noncomputable def ww (τ v : ℂ) (n : ℤ) : ℂ := (1 - v * qq τ ^ n)⁻¹

noncomputable def Ee (τ v : ℂ) (N : ℤ) : ℂ := ∑' m : ℤ, ww τ v (N - m) * g τ m

lemma ww_bound1 {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖ww τ v n‖ ≤ C := by
  have h0 : Filter.Tendsto (fun n : ℕ => qq τ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_qq_lt hτ)
  have h1 : Filter.Tendsto (fun n : ℕ => ww τ v n) Filter.atTop (nhds (1 - v * 0)⁻¹) := by
    simp only [ww, zpow_natCast]
    exact ((h0.const_mul v).const_sub 1).inv₀ (by simp)
  obtain ⟨C, hC⟩ := h1.norm.bddAbove_range
  exact ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun n => hC ⟨n, rfl⟩⟩

lemma ww_bound2 {τ : ℂ} (hτ : 0 < τ.im) {v : ℂ} (hv : v ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖ww τ v (-n)‖ ≤ C * ‖qq τ‖ ^ n := by
  have h0 : Filter.Tendsto (fun n : ℕ => qq τ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_qq_lt hτ)
  have h1 : Filter.Tendsto (fun n : ℕ => (qq τ ^ n - v)⁻¹) Filter.atTop (nhds (0 - v)⁻¹) :=
    (h0.sub_const v).inv₀ (by simpa using hv)
  obtain ⟨C, hC⟩ := h1.norm.bddAbove_range
  refine ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun n => ?_⟩
  have e : ww τ v (-n) = (qq τ ^ n - v)⁻¹ * qq τ ^ n := by
    have hq := pow_ne_zero n (qq_ne τ)
    rw [ww, zpow_neg, zpow_natCast, show 1 - v * (qq τ ^ n)⁻¹ = (qq τ ^ n - v) / qq τ ^ n by field_simp,
      inv_div, div_eq_inv_mul]
  rw [e, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) (by positivity)

lemma ww_summable {τ : ℂ} (hτ : 0 < τ.im) {v : ℂ} (hv : v ≠ 0) {z : ℂ}
    (h1 : -(2 * Real.pi * τ.im) < z.re) (h2 : z.re < 0) :
    Summable fun n : ℤ => ww τ v n * cexp (n * z) := by
  obtain ⟨C1, hC1, b1⟩ := ww_bound1 hτ v
  obtain ⟨C2, hC2, b2⟩ := ww_bound2 hτ hv
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_norm_bounded (g := fun n : ℕ => C1 * (Real.exp z.re) ^ n)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 h2)).mul_left _) fun n => ?_
    rw [norm_mul, Complex.norm_exp, ← Real.exp_nat_mul]
    have : (((n:ℤ):ℂ) * z).re = n * z.re := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (b1 n) (Real.exp_pos _).le
  · refine Summable.of_norm_bounded (g := fun n : ℕ => C2 * (‖qq τ‖ * Real.exp (-z.re)) ^ n)
      ((summable_geometric_of_lt_one (by positivity) ?_).mul_left _) fun n => ?_
    · rw [norm_qq, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
    · rw [norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
      have : (((-(n:ℤ):ℤ):ℂ) * z).re = n * -z.re := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (b2 n) (Real.exp_pos _).le

lemma conv {τ : ℂ} (hτ : 0 < τ.im) {v z : ℂ} (hs : Summable fun n : ℤ => ww τ v n * cexp (n * z)) :
    HasSum (fun N : ℤ => cexp ((N + 1/2) * z) * Ee τ v N) ((∑' n : ℤ, ww τ v n * cexp (n * z)) * Th τ z) ∧
    ∀ N : ℤ, Summable fun m : ℤ => ww τ v (N - m) * g τ m := by
  have H := hasSum_mul' hs.hasSum (hasSum_Th hτ z)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have H2 := e.hasSum_iff.2 H
  have e1 : ∀ N m : ℤ, ((fun p : ℤ × ℤ => ww τ v p.1 * cexp (p.1 * z) * (g τ p.2 * cexp ((p.2 + 1/2) * z))) ∘ e) (N, m)
      = cexp ((N + 1/2) * z) * (ww τ v (N - m) * g τ m) := by
    intro N m
    have : cexp ((N + 1/2) * z) = cexp (((N - m : ℤ):ℂ) * z) * cexp ((m + 1/2) * z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]
    simp only [Function.comp_def, e, Equiv.coe_fn_mk]
    ring
  have hN : ∀ N : ℤ, Summable fun m : ℤ => ww τ v (N - m) * g τ m := by
    intro N
    have h3 := H2.summable.prod_factor N
    simp_rw [e1] at h3
    exact (summable_mul_left_iff (Complex.exp_ne_zero _)).1 h3
  refine ⟨H2.prod_fiberwise fun N => ?_, hN⟩
  simp_rw [e1]
  exact (hN N).hasSum.mul_left _

lemma Ee_succ (τ : ℂ) {v : ℂ} (N : ℤ) (hN : Summable fun m : ℤ => ww τ v (N - m) * g τ m) {D : ℂ}
    (hD : HasSum (fun m : ℤ => (ww τ v (N - m) * (1 - v * qq τ ^ (N - m))) * g τ (m + 1)) D) :
    Ee τ v (N + 1) = D - v * qq τ ^ (N + 1) * Ee τ v N := by
  have h1 : HasSum _ (D - v * qq τ ^ (N + 1) * Ee τ v N) := hD.sub (hN.hasSum.mul_left (v * qq τ ^ (N + 1)))
  rw [← h1.tsum_eq, Ee, ← (Equiv.addRight (1:ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight]
  have hq := qq_ne τ
  rw [show N + 1 - (m + 1) = N - m by ring, g_succ, zpow_sub₀ hq, zpow_add₀ hq N, zpow_add₀ hq m, zpow_one]
  have := zpow_ne_zero m hq
  field_simp
  ring

lemma const_of_succ (f : ℤ → ℂ) (h : ∀ n, f (n + 1) = f n) (n : ℤ) : f n = f 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [h, ih]
  | pred n ih => rw [← ih, ← h (-n - 1)]; congr 1; ring

lemma hasSum_g {τ : ℂ} (hτ : 0 < τ.im) : HasSum (fun n : ℤ => g τ n) 0 := by
  have := hasSum_Th hτ 0
  rw [Th_zero] at this
  simpa using this

lemma hasSum_g1 {τ : ℂ} (hτ : 0 < τ.im) : HasSum (fun n : ℤ => g τ (n + 1)) 0 := by
  have h := (Equiv.addRight (1:ℤ)).hasSum_iff.2 (hasSum_g hτ)
  exact h

lemma g_ne (τ : ℂ) (n : ℤ) : g τ n ≠ 0 := Complex.exp_ne_zero _

lemma strip_point {τ : ℂ} (hτ : 0 < τ.im) : ∃ z : ℂ, -(2 * Real.pi * τ.im) < z.re ∧ z.re < 0 := by
  have := mul_pos Real.pi_pos hτ
  exact ⟨((-(Real.pi * τ.im) : ℝ) : ℂ), by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_re]; linarith⟩

lemma kron_reg {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) (hu : ∀ n : ℤ, 1 - cexp u * qq τ ^ n ≠ 0) :
    ∃ c : ℂ, ∀ z : ℂ, -(2 * Real.pi * τ.im) < z.re → z.re < 0 →
      (∑' n : ℤ, ww τ (cexp u) n * cexp (n * z)) * Th τ z = c * Th τ (z + u) := by
  have hv := Complex.exp_ne_zero u
  have hS : ∀ N : ℤ, Summable fun m : ℤ => ww τ (cexp u) (N - m) * g τ m := by
    obtain ⟨z, h1, h2⟩ := strip_point hτ
    exact (conv hτ (ww_summable hτ hv h1 h2)).2
  have hrec : ∀ N : ℤ, Ee τ (cexp u) (N + 1) = - (cexp u * qq τ ^ (N + 1) * Ee τ (cexp u) N) := by
    intro N
    have hD : HasSum (fun m : ℤ => (ww τ (cexp u) (N - m) * (1 - cexp u * qq τ ^ (N - m))) * g τ (m + 1)) 0 := by
      refine (hasSum_g1 hτ).congr_fun fun m => ?_
      rw [ww, inv_mul_cancel₀ (hu _), one_mul]
    rw [Ee_succ τ N (hS N) hD]; ring
  have hE : ∀ N : ℤ, Ee τ (cexp u) N = Ee τ (cexp u) 0 / g τ 0 * (g τ N * cexp (N * u)) := by
    intro N
    have h := const_of_succ (fun N => Ee τ (cexp u) N / (g τ N * cexp (N * u))) (fun N => by
      have a1 := g_ne τ N
      have a2 := Complex.exp_ne_zero (N * u)
      have a3 := zpow_ne_zero (N+1) (qq_ne τ)
      have a4 : cexp (((N + 1 : ℤ):ℂ) * u) = cexp (N * u) * cexp u := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hrec, g_succ, a4]
      field_simp) N
    have a1 := g_ne τ N
    have a2 := Complex.exp_ne_zero (N * u)
    have a3 := g_ne τ 0
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one] at h
    rw [← h]
    field_simp
  refine ⟨Ee τ (cexp u) 0 / g τ 0 * cexp (-(u/2)), fun z h1 h2 => ?_⟩
  have H := (conv hτ (ww_summable hτ hv h1 h2)).1
  refine H.unique ?_
  refine ((hasSum_Th hτ (z + u)).mul_left _).congr_fun fun N => ?_
  rw [hE N]
  have : cexp ((N + 1/2) * (z + u)) = cexp ((N + 1/2) * z) * cexp (N * u) * cexp (u/2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [this, Complex.exp_neg]
  have := Complex.exp_ne_zero (u/2)
  field_simp

lemma kron_sing {τ : ℂ} (hτ : 0 < τ.im) (hu : ∀ n : ℤ, n ≠ 0 → 1 - 1 * qq τ ^ n ≠ 0) :
    ∃ c : ℂ, ∀ z : ℂ, -(2 * Real.pi * τ.im) < z.re → z.re < 0 →
      (∑' n : ℤ, ww τ 1 n * cexp (n * z)) * Th τ z = c * Th τ z - Th' τ z := by
  have hS : ∀ N : ℤ, Summable fun m : ℤ => ww τ 1 (N - m) * g τ m := by
    obtain ⟨z, h1, h2⟩ := strip_point hτ
    exact (conv hτ (ww_summable hτ one_ne_zero h1 h2)).2
  have hrec : ∀ N : ℤ, Ee τ 1 (N + 1) = - g τ (N + 1) - qq τ ^ (N + 1) * Ee τ 1 N := by
    intro N
    have hD : HasSum (fun m : ℤ => (ww τ 1 (N - m) * (1 - 1 * qq τ ^ (N - m))) * g τ (m + 1)) (0 - g τ (N + 1)) := by
      refine ((hasSum_g1 hτ).sub (hasSum_ite_eq N (g τ (N + 1)))).congr_fun fun m => ?_
      by_cases h : m = N
      · subst h; simp
      · rw [ww, inv_mul_cancel₀ (hu _ (by omega)), one_mul, if_neg h, sub_zero]
    rw [Ee_succ τ N (hS N) hD]; ring
  have hE : ∀ N : ℤ, Ee τ 1 N = (Ee τ 1 0 / g τ 0 - N) * g τ N := by
    intro N
    have h := const_of_succ (fun N => Ee τ 1 N / g τ N + N) (fun N => by
      have a1 := g_ne τ N
      have a3 := zpow_ne_zero (N+1) (qq_ne τ)
      rw [hrec, g_succ]
      push_cast
      field_simp
      ring) N
    have a1 := g_ne τ N
    simp only [Int.cast_zero, add_zero] at h
    rw [← h]
    field_simp
    ring
  refine ⟨Ee τ 1 0 / g τ 0 + 1/2, fun z h1 h2 => ?_⟩
  have H := (conv hτ (ww_summable hτ one_ne_zero h1 h2)).1
  refine H.unique ?_
  refine (((hasSum_Th hτ z).mul_left _).sub (hasSum_Th' hτ z).summable.hasSum).congr_fun fun N => ?_
  rw [hE N]
  ring

lemma tsum_split (f : ℤ → ℂ) (hf : Summable f) :
    ∑' n : ℤ, f n = ∑' n : ℕ, f (n:ℤ) + ∑' n : ℕ, f (-((n:ℤ) + 1)) :=
  tsum_of_nat_of_neg_add_one (f := f) (hf.comp_injective Nat.cast_injective)
    (hf.comp_injective (i := fun n : ℕ => -((n:ℤ)+1)) (fun a b h => by simpa using h))

lemma kron_const {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) (hu : ∀ n : ℤ, 1 - cexp u * qq τ ^ n ≠ 0) (c : ℂ)
    (hc : ∀ z : ℂ, -(2 * Real.pi * τ.im) < z.re → z.re < 0 →
      (∑' n : ℤ, ww τ (cexp u) n * cexp (n * z)) * Th τ z = c * Th τ (z + u)) :
    c * Th τ u = - Th' τ 0 := by
  have hv := Complex.exp_ne_zero u
  obtain ⟨C1, hC1, b1⟩ := ww_bound1 hτ (cexp u)
  obtain ⟨C2, hC2, b2⟩ := ww_bound2 hτ hv
  have hpi : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
  set δ : ℝ := Real.pi * τ.im with hδ
  set r : ℝ := ‖qq τ‖ * Real.exp δ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, norm_qq, ← Real.exp_add, Real.exp_lt_one_iff, hδ]; linarith
  have hq1 := norm_qq_lt hτ
  have bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 < s → s < δ →
      ‖(∑' n : ℤ, ww τ (cexp u) n * cexp (n * (-(s:ℂ)))) - (1 - cexp (-(s:ℂ)))⁻¹‖ ≤ B := by
    refine ⟨∑' n : ℕ, (‖cexp u‖ * C1) * ‖qq τ‖ ^ n + ∑' n : ℕ, (C2 * r) * r ^ n, by positivity, ?_⟩
    intro s hs hsδ
    have hsum := ww_summable hτ hv (z := -(s:ℂ)) (by simp; linarith) (by simpa using hs)
    have hgeo : HasSum (fun n : ℕ => cexp (-(s:ℂ)) ^ n) (1 - cexp (-(s:ℂ)))⁻¹ := by
      refine hasSum_geometric_of_norm_lt_one ?_
      rw [Complex.norm_exp]; simpa using hs
    have hs1 : Summable fun n : ℕ => ww τ (cexp u) (n:ℤ) * cexp (((n:ℤ):ℂ) * (-(s:ℂ))) :=
      by have h := hsum.comp_injective (i := fun n : ℕ => (n:ℤ)) Nat.cast_injective; exact h
    have hsp := tsum_split (fun n : ℤ => ww τ (cexp u) n * cexp (n * (-(s:ℂ)))) hsum
    beta_reduce at hsp
    rw [hsp, add_sub_right_comm, ← hgeo.tsum_eq, ← hs1.tsum_sub hgeo.summable]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine tsum_of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hq1).mul_left _).hasSum fun n => ?_
      have e1 : ww τ (cexp u) (n:ℤ) * cexp (((n:ℤ):ℂ) * (-(s:ℂ))) - cexp (-(s:ℂ)) ^ n =
          cexp u * ww τ (cexp u) n * qq τ ^ n * cexp (n * (-(s:ℂ))) := by
        rw [← Complex.exp_nat_mul]
        have h := hu n
        have h3 : ww τ (cexp u) n * (1 - cexp u * qq τ ^ (n:ℤ)) = 1 := by rw [ww, inv_mul_cancel₀ h]
        rw [zpow_natCast] at h3
        push_cast
        linear_combination (cexp (n * (-(s:ℂ)))) * h3
      rw [e1, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_exp (n * (-(s:ℂ)))]
      have h5 : Real.exp ((n * (-(s:ℂ))).re) ≤ 1 := by
        rw [Real.exp_le_one_iff]; simp; positivity
      calc _ ≤ ‖cexp u‖ * C1 * ‖qq τ‖ ^ n * 1 := by
            have := b1 n
            gcongr
        _ = _ := by ring
    · refine tsum_of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left _).hasSum fun n => ?_
      rw [norm_mul, Complex.norm_exp]
      have h4 := b2 (n+1)
      have h5 : ((((-((n:ℤ)+1) : ℤ):ℂ) * (-(s:ℂ)))).re ≤ ((n+1:ℕ):ℝ) * δ := by
        simp
        nlinarith [hsδ.le, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have h6 : ww τ (cexp u) (-((n:ℤ)+1)) = ww τ (cexp u) (-((n+1:ℕ):ℤ)) := by push_cast; rfl
      rw [h6]
      calc _ ≤ (C2 * ‖qq τ‖ ^ (n+1)) * Real.exp (((n+1:ℕ):ℝ) * δ) := by gcongr
        _ = _ := by rw [Real.exp_nat_mul, hr]; ring
  obtain ⟨B, hB0, hB⟩ := bound
  let l := nhdsWithin (0:ℝ) (Set.Ioi 0)
  have hz0 : Filter.Tendsto (fun s : ℝ => -(s:ℂ)) l (nhds 0) := by
    have : Continuous fun s : ℝ => -(s:ℂ) := by fun_prop
    have h := this.tendsto 0
    simp only [Complex.ofReal_zero, neg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hz : Filter.Tendsto (fun s : ℝ => -(s:ℂ)) l (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hz0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : (0:ℝ) < s := hs
    simp [this.ne']
  have hcont : Continuous (Th τ) := continuous_iff_continuousAt.2 fun z => (hasDerivAt_Th hτ z).continuousAt
  have hev : ∀ᶠ s : ℝ in l, 0 < s ∧ s < δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpi)] with s h1 h2
    exact ⟨h1, h2⟩
  have L1 : Filter.Tendsto (fun s : ℝ => c * Th τ (-(s:ℂ) + u)) l (nhds (c * Th τ u)) := by
    have : Continuous fun z => c * Th τ (z + u) := by fun_prop
    have h := (this.tendsto 0).comp hz0
    rw [zero_add] at h
    exact h
  have L2 : Filter.Tendsto (fun s : ℝ => ((∑' n : ℤ, ww τ (cexp u) n * cexp (n * (-(s:ℂ)))) - (1 - cexp (-(s:ℂ)))⁻¹) * Th τ (-(s:ℂ))) l (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℝ => B * ‖Th τ (-(s:ℂ))‖) l (nhds 0) := by
      have h := (((hcont.tendsto 0).comp hz0).norm).const_mul B
      rw [Th_zero, norm_zero, mul_zero] at h
      exact h
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB s hs.1 hs.2) (norm_nonneg _)
  have L3 : Filter.Tendsto (fun s : ℝ => (1 - cexp (-(s:ℂ)))⁻¹ * Th τ (-(s:ℂ))) l (nhds (- Th' τ 0)) := by
    have d1 := (hasDerivAt_Th hτ 0).tendsto_slope_zero
    have d2 := ((Complex.hasDerivAt_exp 0).const_sub 1).tendsto_slope_zero
    have h := ((d1.div d2 (by simp)).comp hz)
    simp only [zero_add, Complex.exp_zero, Th_zero, sub_zero, sub_self, smul_eq_mul, div_neg, div_one] at h
    refine h.congr' ?_
    filter_upwards [hev] with s hs
    have : (s:ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
    simp only [Function.comp, Pi.div_apply]
    rw [mul_div_mul_left _ _ (inv_ne_zero (neg_ne_zero.2 this)), div_eq_inv_mul]
  have L4 := L2.add L3
  rw [zero_add] at L4
  refine tendsto_nhds_unique L1 (L4.congr' ?_)
  filter_upwards [hev] with s hs
  rw [← hc (-(s:ℂ)) (by simp; linarith [hs.2]) (by simpa using hs.1)]
  ring


theorem border_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    (Matrix.fromBlocks (Matrix.of fun i j => A i j - c) (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1)
      (0 : Matrix Unit Unit ℂ)).det =
    (Matrix.fromBlocks A (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) (0 : Matrix Unit Unit ℂ)).det := by
  have h : Matrix.fromBlocks (Matrix.of fun i j => A i j - c) (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1)
      (0 : Matrix Unit Unit ℂ) =
      Matrix.fromBlocks A (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) (0 : Matrix Unit Unit ℂ) *
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 (Matrix.of fun _ _ => -c) (1 : Matrix Unit Unit ℂ) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j; simp [Matrix.mul_apply]; ring
    · simp
    · simp
    · simp
  rw [h, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂]
  simp

open OMA.S_arxiv_2508_01301_c2

lemma thetaChar_half (τ z : ℂ) : thetaChar (1/2) (1/2) z τ = Th τ z := by
  rw [thetaChar, Th]
  refine tsum_congr fun n => ?_
  rw [g, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma thetaChar_eq (α β : ℝ) (τ z : ℂ) : thetaChar (1/2 - β) (1/2 + α) z τ =
    cexp (I * Real.pi * (Int.fract (-β) : ℝ)^2 * τ + (Int.fract (-β) : ℝ) * (Real.pi * I + 2 * Real.pi * I * α)) *
      cexp ((Int.fract (-β) : ℝ) * z) * Th τ (z + 2 * Real.pi * I * (α + (Int.fract (-β) : ℝ) * τ)) := by
  rw [thetaChar, Th, ← tsum_mul_left, ← (Equiv.addRight ⌊-β⌋).tsum_eq
    (fun N : ℤ => _ * (g τ N * cexp ((N + 1/2) * (z + 2 * Real.pi * I * (α + (Int.fract (-β) : ℝ) * τ)))))]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight, g]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h : (β : ℂ) = -((⌊-β⌋ : ℤ) : ℂ) - ((Int.fract (-β) : ℝ) : ℂ) := by
    have h1 : β = -(⌊-β⌋ : ℝ) - Int.fract (-β) := by
      have := Int.floor_add_fract (-β)
      linarith
    exact_mod_cast congrArg (fun r : ℝ => (r:ℂ)) h1
  push_cast
  generalize hl : ((Int.fract (-β) : ℝ) : ℂ) = l at *
  rw [h]
  ring

lemma Th_lattice {τ z : ℂ} (hz : z ∈ lattice τ) : Th τ z = 0 := by
  obtain ⟨m, n, rfl⟩ := hz
  have := Th_add_lattice τ 0 m n
  rw [Th_zero, mul_zero, zero_add] at this
  exact this

lemma ne_of_not_lattice {τ z : ℂ} (hz : z ∉ lattice τ) (n : ℤ) : 1 - cexp z * qq τ ^ n ≠ 0 := by
  intro h
  rw [qq_zpow, ← Complex.exp_add] at h
  have h1 : cexp (z + 2 * Real.pi * I * τ * n) = 1 := by linear_combination -h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
  refine hz ⟨m, -n, ?_⟩
  push_cast
  linear_combination hm

lemma Th'_zero_ne {τ : ℂ} (hτ : 0 < τ.im) : Th' τ 0 ≠ 0 := by
  rw [Th'_zero hτ]
  exact mul_ne_zero I_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero hτ))

lemma kron {τ : ℂ} (hτ : 0 < τ.im) {u : ℂ} (hu : u ∉ lattice τ) : Th τ u ≠ 0 ∧
    ∀ z : ℂ, -(2 * Real.pi * τ.im) < z.re → z.re < 0 →
      (∑' n : ℤ, ww τ (cexp u) n * cexp (n * z)) * Th τ z = -(Th' τ 0) / Th τ u * Th τ (z + u) := by
  obtain ⟨c, hc⟩ := kron_reg hτ u (ne_of_not_lattice hu)
  have h := kron_const hτ u (ne_of_not_lattice hu) c hc
  have h0 : Th τ u ≠ 0 := by
    intro h1
    rw [h1, mul_zero] at h
    exact Th'_zero_ne hτ (by linear_combination h)
  refine ⟨h0, fun z h1 h2 => ?_⟩
  rw [hc z h1 h2, ← h]
  field_simp

lemma Th_ne {τ : ℂ} (hτ : 0 < τ.im) {u : ℂ} (hu : u ∉ lattice τ) : Th τ u ≠ 0 := (kron hτ hu).1

lemma lattice_countable (τ : ℂ) : (lattice τ).Countable := by
  have : lattice τ = Set.range (fun p : ℤ × ℤ => 2 * (Real.pi:ℂ) * I * (p.1 + p.2 * τ)) := by
    ext z
    constructor
    · rintro ⟨m, n, h⟩; exact ⟨(m, n), h.symm⟩
    · rintro ⟨⟨m, n⟩, h⟩; exact ⟨m, n, h.symm⟩
  rw [this]
  exact Set.countable_range _

lemma Th_diff {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (Th τ) := fun z => (hasDerivAt_Th hτ z).differentiableAt

lemma Th'_diff {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (Th' τ) := by
  have h : Th' τ = deriv (Th τ) := funext fun z => (hasDerivAt_Th hτ z).deriv.symm
  rw [h]
  exact (Th_diff hτ).contDiff.differentiable_deriv_two

lemma lattice_open {τ : ℂ} (hτ : 0 < τ.im) : IsOpen (lattice τ)ᶜ := by
  have : (lattice τ)ᶜ = (Th τ) ⁻¹' {0}ᶜ := by
    ext z
    constructor
    · intro h; exact Th_ne hτ h
    · intro h h'; exact h (Th_lattice h')
  rw [this]
  exact isOpen_compl_singleton.preimage (Th_diff hτ).continuous

lemma strip_not_lattice {τ z : ℂ} (hτ : 0 < τ.im) (h1 : -(2 * Real.pi * τ.im) < z.re) (h2 : z.re < 0) :
    z ∉ lattice τ := by
  rintro ⟨m, n, rfl⟩
  have e : (2 * (Real.pi:ℂ) * I * (m + n * τ)).re = -(n * (2 * Real.pi * τ.im)) := by
    simp; ring
  rw [e] at h1 h2
  have hp : 0 < 2 * Real.pi * τ.im := by have := Real.pi_pos; positivity
  have a1 : (n:ℝ) < 1 := by nlinarith
  have a2 : (0:ℝ) < n := by
    by_contra h
    push Not at h
    nlinarith
  have b1 : n < 1 := by exact_mod_cast a1
  have b2 : 0 < n := by exact_mod_cast a2
  omega

lemma unique_cont {τ : ℂ} (hτ : 0 < τ.im) {P F : ℂ → ℂ} (hP : DifferentiableOn ℂ P (lattice τ)ᶜ)
    (hF : DifferentiableOn ℂ F (lattice τ)ᶜ)
    (h : ∀ z : ℂ, -(2 * Real.pi * τ.im) < z.re → z.re < 0 → P z = F z) {z : ℂ} (hz : z ∉ lattice τ) :
    P z = F z := by
  obtain ⟨z0, h1, h2⟩ := strip_point hτ
  have hopen := lattice_open hτ
  have hconn : IsPreconnected (lattice τ)ᶜ :=
    ((lattice_countable τ).isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hP.analyticOnNhd hopen) (hF.analyticOnNhd hopen) hconn
    (strip_not_lattice hτ h1 h2) ?_ hz
  have ho : IsOpen {z : ℂ | -(2 * Real.pi * τ.im) < z.re ∧ z.re < 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  filter_upwards [ho.mem_nhds ⟨h1, h2⟩] with w hw
  exact h w hw.1 hw.2

/-- The shift attached to the multipliers. -/
noncomputable def uu (α β : ℝ) (τ : ℂ) : ℂ := 2 * Real.pi * I * (α + (Int.fract (-β) : ℝ) * τ)

lemma mult_int (t : ℝ) (k : ℤ) (h : t = k) : mult t = 1 := by
  rw [mult, h]
  have := exp_int_two_pi (-k)
  rw [← this]; congr 1; push_cast; ring

lemma int_of_mult {t : ℝ} (h : mult t = 1) : ∃ k : ℤ, t = k := by
  rw [mult] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨-k, ?_⟩
  have h1 : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h2 : (t:ℂ) = ((-k : ℤ) : ℂ) := by
    have : (2 * Real.pi * I : ℂ) * (t + k) = 0 := by linear_combination -hk
    have h3 := (mul_eq_zero.1 this).resolve_left h1
    push_cast
    linear_combination h3
  exact_mod_cast h2

lemma uu_not_lattice {α β : ℝ} {τ : ℂ} (hτ : 0 < τ.im) (h : ¬(mult α = 1 ∧ mult β = 1)) :
    uu α β τ ∉ lattice τ := by
  rintro ⟨m, n, hmn⟩
  apply h
  have h1 : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h2 : (α : ℂ) + (Int.fract (-β) : ℝ) * τ = m + n * τ := mul_left_cancel₀ h1 hmn
  have him := congrArg Complex.im h2
  have hre := congrArg Complex.re h2
  simp at him hre
  have hf : Int.fract (-β) = n := by
    rcases him with h | h
    · exact h
    · exact absurd h hτ.ne'
  have hn : n = 0 := by
    have a1 := Int.fract_nonneg (-β)
    have a2 := Int.fract_lt_one (-β)
    rw [hf] at a1 a2
    have b1 : 0 ≤ n := by exact_mod_cast a1
    have b2 : n < 1 := by exact_mod_cast a2
    omega
  subst hn
  rw [hf] at hre
  have hα : α = m := by simpa using hre
  have hβ : β = ((-⌊-β⌋ : ℤ) : ℝ) := by
    have := Int.floor_add_fract (-β)
    rw [hf] at this
    push_cast at this ⊢
    linarith
  exact ⟨mult_int α m hα, mult_int β _ hβ⟩

/-- Closed form, twisted case. -/
noncomputable def Freg (α β : ℝ) (τ z : ℂ) : ℂ :=
  cexp ((Int.fract (-β) : ℝ) * z) * (Th' τ 0 * Th τ (z + uu α β τ) / (Th τ (uu α β τ) * Th τ z))

lemma Freg_isP1 {α β : ℝ} {τ : ℂ} (hτ : 0 < τ.im) (h : ¬(mult α = 1 ∧ mult β = 1)) :
    IsP1 α β τ (Freg α β τ) := by
  have hu := uu_not_lattice hτ h
  obtain ⟨hu0, hk⟩ := kron hτ hu
  constructor
  · intro z hz
    have hz0 := Th_ne hτ hz
    have hd := Th_diff hτ
    have : DifferentiableAt ℂ (Freg α β τ) z := by
      unfold Freg
      refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.div ?_ ?_ (mul_ne_zero hu0 hz0))
      · exact ((hd _).comp z (by fun_prop)).const_mul _
      · exact (hd z).const_mul _
    exact this.differentiableWithinAt
  · intro z h1 h2
    have hz0 := Th_ne hτ (strip_not_lattice hτ h1 h2)
    have hs := (ww_summable hτ (Complex.exp_ne_zero (uu α β τ)) h1 h2).hasSum
    have hs2 := (hs.mul_left (-cexp ((Int.fract (-β) : ℝ) * z)))
    have e : -cexp ((Int.fract (-β) : ℝ) * z) * ∑' n : ℤ, ww τ (cexp (uu α β τ)) n * cexp (n * z) = Freg α β τ z := by
      have := hk z h1 h2
      rw [Freg]
      have h3 : ∑' n : ℤ, ww τ (cexp (uu α β τ)) n * cexp (n * z) =
          -(Th' τ 0) / Th τ (uu α β τ) * Th τ (z + uu α β τ) / Th τ z := by
        rw [eq_div_iff hz0]; exact this
      rw [h3]; field_simp
    rw [e] at hs2
    refine hs2.congr_fun fun n => ?_
    rw [p1Term, if_neg (fun hh => h hh.1)]
    have e1 : (mult α)⁻¹ * cexp (2 * Real.pi * I * τ * (n + (Int.fract (-β) : ℝ))) = cexp (uu α β τ) * qq τ ^ n := by
      rw [mult, ← Complex.exp_neg, qq_zpow, ← Complex.exp_add, ← Complex.exp_add, uu]
      congr 1; ring
    have e2 : cexp ((n + (Int.fract (-β) : ℝ)) * z) = cexp ((Int.fract (-β) : ℝ) * z) * cexp (n * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e1, e2, ww]
    ring

lemma Fsing_isP1 {α β : ℝ} {τ : ℂ} (hτ : 0 < τ.im) (h : mult α = 1 ∧ mult β = 1) :
    ∃ c : ℂ, IsP1 α β τ (fun z => Th' τ z / Th τ z - c) := by
  have hu : ∀ n : ℤ, n ≠ 0 → 1 - 1 * qq τ ^ n ≠ 0 := by
    intro n hn h
    have h1 : qq τ ^ n = 1 := by linear_combination -h
    have h2 : ‖qq τ‖ ^ n = 1 := by rw [← norm_zpow, h1, norm_one]
    have h3 := (zpow_eq_one_iff_right₀ (norm_nonneg _) (norm_qq_lt hτ).ne).1 h2
    exact hn h3
  obtain ⟨c, hc⟩ := kron_sing hτ hu
  refine ⟨c, ?_, ?_⟩
  · intro z hz
    have hz0 := Th_ne hτ hz
    have : DifferentiableAt ℂ (fun z => Th' τ z / Th τ z - c) z :=
      ((Th'_diff hτ z).div (Th_diff hτ z) hz0).sub_const c
    exact this.differentiableWithinAt
  · intro z h1 h2
    have hz0 := Th_ne hτ (strip_not_lattice hτ h1 h2)
    have hs := (ww_summable hτ one_ne_zero h1 h2).hasSum.neg
    have e : -∑' n : ℤ, ww τ 1 n * cexp (n * z) = Th' τ z / Th τ z - c := by
      have := hc z h1 h2
      field_simp
      linear_combination -this
    rw [e] at hs
    refine hs.congr_fun fun n => ?_
    have hl : Int.fract (-β) = 0 := by
      obtain ⟨k, hk⟩ := int_of_mult h.2
      rw [hk, ← Int.cast_neg, Int.fract_intCast]
    by_cases hn : n = 0
    · rw [p1Term, if_pos ⟨h, hn⟩, hn]; simp [ww]
    · rw [p1Term, if_neg (fun hh => hn hh.2), hl, h.1, ww, qq_zpow]
      simp
      ring

end G2508

open G2508 OMA.S_arxiv_2508_01301_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_01301_c2.main := by
  intro τ hτ α β
  have hdense : Dense {z | Th τ z ≠ 0} :=
    ((lattice_countable τ).dense_compl ℝ).mono fun z hz => Th_ne hτ hz
  have hcont := (Th_diff hτ).continuous
  have hJ := Th'_zero hτ
  have hJ0 := Th'_zero_ne hτ
  constructor
  · by_cases h : mult α = 1 ∧ mult β = 1
    · obtain ⟨c, hc⟩ := Fsing_isP1 hτ h
      exact ⟨_, hc⟩
    · exact ⟨_, Freg_isP1 hτ h⟩
  intro P hP n hn x y hx hy hxy
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hT : ∀ i j, Th τ (x i - y j) ≠ 0 := fun i j => Th_ne hτ (hxy i j)
  have hPi0 : ∏ i, ∏ j, Th τ (x i - y j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => hT i j
  have hVx : ∏ i, ∏ k ∈ Ioi i, Th τ (x i - x k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
      Th_ne hτ (hx i j (Finset.mem_Ioi.1 hj).ne)
  have hVy : ∏ i, ∏ k ∈ Ioi i, Th τ (y i - y k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
      Th_ne hτ (hy i j (Finset.mem_Ioi.1 hj).ne)
  have hbig : bigTheta x y τ = (∏ i, ∏ j, Th τ (x i - y j)) /
      ((∏ i, ∏ k ∈ Ioi i, Th τ (x i - x k)) * ∏ i, ∏ k ∈ Ioi i, Th τ (y i - y k)) := by
    rw [bigTheta]
    simp only [thetaChar_half]
  have hsq : ((-1:ℂ)) ^ ((m+1)*m/2) * (-1) ^ ((m+1)*m/2) = 1 := by
    rw [← mul_pow]; simp
  have hm1 : m + 1 - 1 = m := rfl
  rw [hbig, hm1]
  constructor
  · intro h hSg
    have hu := uu_not_lattice hτ h
    have hu0 := Th_ne hτ hu
    have hSg0 : Th τ (∑ i, (x i - y i) + uu α β τ) ≠ 0 := by
      refine Th_ne hτ ?_
      rintro ⟨a, b, hab⟩
      refine hSg ⟨a, b + ⌊-β⌋, ?_⟩
      have h1 : ((Int.fract (-β) : ℝ) : ℂ) = -(β:ℂ) - ((⌊-β⌋ : ℤ) : ℂ) := by
        rw [Int.fract]; push_cast; ring
      rw [uu, h1] at hab
      push_cast
      linear_combination hab
    have hPF : ∀ i j, P (x i - y j) = Freg α β τ (x i - y j) := fun i j =>
      unique_cont hτ hP.1 (Freg_isP1 hτ h).1
        (fun z h1 h2 => (hP.2 z h1 h2).unique ((Freg_isP1 hτ h).2 z h1 h2)) (hxy i j)
    have hf := frob (Th τ) hcont (Th_odd τ) (Th_three hτ) hdense m x y (uu α β τ) hT
    have hdet : (matP P x y).det = cexp ((Int.fract (-β) : ℝ) * ∑ i, (x i - y i)) * (Th' τ 0 / Th τ (uu α β τ)) ^ (m+1) *
        (Matrix.of fun i j => Th τ (x i - y j + uu α β τ) / Th τ (x i - y j)).det := by
      have e1 : matP P x y = Matrix.of fun i j => cexp ((Int.fract (-β) : ℝ) * x i) *
          (Matrix.of fun i j => (cexp (-((Int.fract (-β) : ℝ) * y j)) * (Th' τ 0 / Th τ (uu α β τ))) *
            (Matrix.of fun i j => Th τ (x i - y j + uu α β τ) / Th τ (x i - y j)) i j) i j := by
        ext i j
        simp only [matP, Matrix.of_apply, hPF, Freg]
        have : cexp ((Int.fract (-β) : ℝ) * (x i - y j)) = cexp ((Int.fract (-β) : ℝ) * x i) * cexp (-((Int.fract (-β) : ℝ) * y j)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [this]
        have := hT i j
        field_simp
      rw [e1, Matrix.det_mul_column, Matrix.det_mul_row, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Complex.exp_sum, ← Complex.exp_sum, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
      congr 3
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    rw [hdet, thetaChar_eq, thetaChar_eq]
    rw [show 2 * (Real.pi:ℂ) * I * (α + (Int.fract (-β) : ℝ) * τ) = uu α β τ from rfl, zero_add, mul_zero, Complex.exp_zero,
      mul_one, hJ]
    have hE := Complex.exp_ne_zero (I * Real.pi * (Int.fract (-β) : ℝ)^2 * τ + (Int.fract (-β) : ℝ) * (Real.pi * I + 2 * Real.pi * I * α))
    have hE2 := Complex.exp_ne_zero ((Int.fract (-β) : ℝ) * ∑ i, (x i - y i))
    have hI : I ^ (-((m+1 : ℕ):ℤ)) = (I ^ (m+1))⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hI0 : I ^ (m+1) ≠ 0 := pow_ne_zero _ I_ne_zero
    rw [hI, pow_mul, div_pow, mul_pow]
    generalize cexp (I * Real.pi * (Int.fract (-β) : ℝ)^2 * τ + (Int.fract (-β) : ℝ) * (Real.pi * I + 2 * Real.pi * I * α)) = E1 at *
    generalize cexp ((Int.fract (-β) : ℝ) * ∑ i, (x i - y i)) = E2 at *
    generalize Th τ (∑ i, (x i - y i) + uu α β τ) = T1 at *
    generalize Th τ (uu α β τ) = T2 at *
    generalize (Matrix.of fun i j => Th τ (x i - y j + uu α β τ) / Th τ (x i - y j)).det = D at *
    generalize ∏ i, ∏ j, Th τ (x i - y j) = Pi1 at *
    generalize ∏ i, ∏ k ∈ Ioi i, Th τ (x i - x k) = V1 at *
    generalize ∏ i, ∏ k ∈ Ioi i, Th τ (y i - y k) = V2 at *
    generalize ((-1:ℂ)) ^ ((m+1)*m/2) = s at *
    generalize I ^ (m+1) = J at *
    generalize (ModularForm.eta τ ^ 3) ^ (m+1) = H at *
    have hD : D = s * T2 ^ m * T1 * (V1 * V2) / Pi1 := by rw [eq_div_iff hPi0]; exact hf
    rw [hD, pow_succ]
    field_simp
    linear_combination -H * hsq
  · intro h hSg
    have hSg0 := Th_ne hτ hSg
    obtain ⟨c, hc⟩ := Fsing_isP1 hτ h
    have hPF : ∀ i j, P (x i - y j) = Th' τ (x i - y j) / Th τ (x i - y j) - c := fun i j =>
      unique_cont hτ hP.1 hc.1 (fun z h1 h2 => (hP.2 z h1 h2).unique (hc.2 z h1 h2)) (hxy i j)
    have hf := frobQ (Th τ) hcont (Th_odd τ) (Th_three hτ) hdense (Th' τ) (hasDerivAt_Th hτ) hJ0 m x y hT
    have hdet : (matQ P x y).det = (Matrix.fromBlocks (Matrix.of fun i j => Th' τ (x i - y j) / Th τ (x i - y j))
        (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) (0 : Matrix Unit Unit ℂ)).det := by
      rw [← border_shift _ c, matQ]
      congr 2
      ext i j
      simp only [matP, Matrix.of_apply, hPF]
    rw [hdet, thetaChar_half]
    have hI : I ^ (-(((m+1 : ℕ):ℤ) + 1)) = -(I ^ m)⁻¹ := by
      have e : -(((m+1 : ℕ):ℤ) + 1) = -(m:ℤ) + -2 := by push_cast; ring
      have e2 : I ^ (-2:ℤ) = -1 := by
        rw [zpow_neg, show (2:ℤ) = ((2:ℕ):ℤ) from rfl, zpow_natCast, I_sq]; norm_num
      rw [e, zpow_add₀ I_ne_zero, e2, zpow_neg, zpow_natCast]; ring
    have hI0 : I ^ m ≠ 0 := pow_ne_zero _ I_ne_zero
    rw [hJ, mul_pow] at hf
    rw [hI, pow_mul]
    generalize (Matrix.fromBlocks (Matrix.of fun i j => Th' τ (x i - y j) / Th τ (x i - y j))
        (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) (0 : Matrix Unit Unit ℂ)).det = D at *
    generalize Th τ (∑ i, (x i - y i)) = T1 at *
    generalize ∏ i, ∏ j, Th τ (x i - y j) = Pi1 at *
    generalize ∏ i, ∏ k ∈ Ioi i, Th τ (x i - x k) = V1 at *
    generalize ∏ i, ∏ k ∈ Ioi i, Th τ (y i - y k) = V2 at *
    generalize ((-1:ℂ)) ^ ((m+1)*m/2) = s at *
    generalize I ^ m = J at *
    generalize (ModularForm.eta τ ^ 3) ^ m = H at *
    have hD : D = -(s * (J * H) * T1 * (V1 * V2)) / Pi1 := by rw [eq_div_iff hPi0]; exact hf
    rw [hD]
    field_simp
    linear_combination -H * hsq
