import OMAStatements.S_mo_422139_c2
import Mathlib

open OMA.S_mo_422139_c2

noncomputable def tP : MvPolynomial (Fin 3 × Fin 3) ℤ :=
  MvPolynomial.X (2, 1) * MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) ^ 2
    - MvPolynomial.X (1, 1) ^ 2 * MvPolynomial.X (2, 0) * MvPolynomial.X (0, 0)

noncomputable def tQ : MvPolynomial (Fin 3 × Fin 3) ℤ :=
  MvPolynomial.X (0, 0) * (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)
    - MvPolynomial.X (1, 0) * MvPolynomial.X (0, 1))

lemma passes_iff (f : ℝ × ℝ → ℂ) : Passes tP tQ f ↔ ∀ x y h d : ℝ, h ≠ 0 → d ≠ 0 →
    (f (x + 2 * h, y + d) * f (x, y + d) * f (x + h, y) ^ 2
      - f (x + h, y + d) ^ 2 * f (x + 2 * h, y) * f (x, y) = 0) ∧
    f (x, y) * (f (x, y) * f (x + h, y + d) - f (x + h, y) * f (x, y + d)) ≠ 0 := by
  unfold Passes
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun h =>
    forall_congr' fun d => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  simp only [tP, tQ, map_sub, map_mul, map_pow, MvPolynomial.aeval_X]
  norm_num

lemma geo_seq (t : ℝ → ℂ) (h x0 : ℝ) (tnz : ∀ x, t x ≠ 0)
    (ht : ∀ x, t (x + 2 * h) * t x = t (x + h) ^ 2) :
    ∀ m : ℕ, t (x0 + (m : ℝ) * h) = t x0 * (t (x0 + h) / t x0) ^ m := by
  have step : ∀ m : ℕ, t (x0 + ((m : ℝ) + 1) * h) = t (x0 + (m : ℝ) * h) * (t (x0 + h) / t x0) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero]
      field_simp [tnz x0]
    | succ m ih =>
      have e := ht (x0 + (m : ℝ) * h)
      rw [show x0 + (m : ℝ) * h + 2 * h = x0 + ((m : ℝ) + 1 + 1) * h by ring,
        show x0 + (m : ℝ) * h + h = x0 + ((m : ℝ) + 1) * h by ring] at e
      push_cast
      apply mul_right_cancel₀ (tnz (x0 + (m : ℝ) * h))
      linear_combination e + t (x0 + ((m : ℝ) + 1) * h) * ih
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [step m, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_422139_c2.main := by
  refine ⟨3, by norm_num, tP, tQ, ?_, ?_⟩
  · refine ⟨fun p => Complex.exp ((p.1 : ℂ) * (p.2 : ℂ)), fun p => Complex.exp_ne_zero _, ?_⟩
    intro u v hu hv
    rw [passes_iff]
    intro x y h d hh hd
    dsimp only
    constructor
    · have e : Complex.exp (((x + 2 * h : ℝ) : ℂ) * ((y + d : ℝ) : ℂ))
          * Complex.exp ((x : ℂ) * ((y + d : ℝ) : ℂ))
          * Complex.exp (((x + h : ℝ) : ℂ) * (y : ℂ)) ^ 2
          = Complex.exp (((x + h : ℝ) : ℂ) * ((y + d : ℝ) : ℂ)) ^ 2
            * Complex.exp (((x + 2 * h : ℝ) : ℂ) * (y : ℂ)) * Complex.exp ((x : ℂ) * (y : ℂ)) := by
        simp only [sq, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination (u (x + 2 * h) * u x * u (x + h) ^ 2 * v (y + d) ^ 2 * v y ^ 2) * e
    · have e2 : Complex.exp ((x : ℂ) * (y : ℂ)) * Complex.exp (((x + h : ℝ) : ℂ) * ((y + d : ℝ) : ℂ))
          = Complex.exp (((x + h : ℝ) : ℂ) * (y : ℂ)) * Complex.exp ((x : ℂ) * ((y + d : ℝ) : ℂ))
            * Complex.exp ((h : ℂ) * (d : ℂ)) := by
        simp only [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hne : Complex.exp ((h : ℂ) * (d : ℂ)) ≠ 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
        intro hc
        have h1 : Real.exp (h * d) = 1 := by exact_mod_cast hc
        rw [Real.exp_eq_one_iff] at h1
        exact mul_ne_zero hh hd h1
      have hfac : u x * v y * Complex.exp ((x : ℂ) * (y : ℂ)) *
          (u x * v y * Complex.exp ((x : ℂ) * (y : ℂ)) *
            (u (x + h) * v (y + d) * Complex.exp (((x + h : ℝ) : ℂ) * ((y + d : ℝ) : ℂ))) -
           u (x + h) * v y * Complex.exp (((x + h : ℝ) : ℂ) * (y : ℂ)) *
            (u x * v (y + d) * Complex.exp ((x : ℂ) * ((y + d : ℝ) : ℂ))))
          = (u x * v y * Complex.exp ((x : ℂ) * (y : ℂ))) *
            (u x * u (x + h) * v y * v (y + d) *
              (Complex.exp (((x + h : ℝ) : ℂ) * (y : ℂ)) *
                Complex.exp ((x : ℂ) * ((y + d : ℝ) : ℂ)))) *
            (Complex.exp ((h : ℂ) * (d : ℂ)) - 1) := by
        linear_combination (u x * v y * Complex.exp ((x : ℂ) * (y : ℂ))) *
          (u x * u (x + h) * v y * v (y + d)) * e2
      rw [hfac]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (sub_ne_zero.mpr hne)
      · exact mul_ne_zero (mul_ne_zero (hu x) (hv y)) (Complex.exp_ne_zero _)
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hu x) (hu (x + h))) (hv y))
          (hv (y + d))) (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  · intro f hf n a b dx dy _ hdx hdy
    rw [passes_iff] at hf
    have nz : ∀ x y, f (x, y) ≠ 0 := by
      intro x y
      have := (hf x y 1 1 one_ne_zero one_ne_zero).2
      exact left_ne_zero_of_mul this
    have geo : ∀ x y h d : ℝ, h ≠ 0 → d ≠ 0 →
        f (x + 2 * h, y + d) * f (x, y + d) * f (x + h, y) ^ 2
          = f (x + h, y + d) ^ 2 * f (x + 2 * h, y) * f (x, y) := by
      intro x y h d hh hd
      exact sub_eq_zero.mp (hf x y h d hh hd).1
    have cr : ∀ x y h d : ℝ, h ≠ 0 → d ≠ 0 →
        f (x, y) * f (x + h, y + d) ≠ f (x + h, y) * f (x, y + d) := by
      intro x y h d hh hd
      exact sub_ne_zero.mp (right_ne_zero_of_mul (hf x y h d hh hd).2)
    set Y : Fin n → ℝ := fun j => b + ((j.val : ℝ) + 1) * dy with hYdef
    have hY : ∀ j, Y j - b ≠ 0 := by
      intro j
      simp only [hYdef]
      rw [show b + ((j.val : ℝ) + 1) * dy - b = ((j.val : ℝ) + 1) * dy by ring]
      exact mul_ne_zero (by positivity) hdy
    set ρ : Fin n → ℂ := fun j =>
      (f (a + dx + dx, Y j) / f (a + dx + dx, b)) / (f (a + dx, Y j) / f (a + dx, b)) with hρ
    set c : Fin n → ℂ := fun j => f (a + dx, Y j) / f (a + dx, b) with hc
    set α : Fin n → ℂ := fun i => f (a + ((i.val : ℝ) + 1) * dx, b) with hα
    have entry : ∀ i j : Fin n,
        f (a + ((i.val : ℝ) + 1) * dx, Y j) = α i * ρ j ^ (i.val) * c j := by
      intro i j
      have ht : ∀ x, (fun x => f (x, Y j) / f (x, b)) (x + 2 * dx) *
          (fun x => f (x, Y j) / f (x, b)) x = (fun x => f (x, Y j) / f (x, b)) (x + dx) ^ 2 := by
        intro x
        dsimp only
        rw [div_mul_div_comm, div_pow, div_eq_div_iff (mul_ne_zero (nz _ _) (nz _ _))
          (pow_ne_zero _ (nz _ _))]
        have g := geo x b dx (Y j - b) hdx (hY j)
        rw [show b + (Y j - b) = Y j by ring] at g
        linear_combination g
      have h1 := geo_seq (fun x => f (x, Y j) / f (x, b)) dx (a + dx)
        (fun x => div_ne_zero (nz _ _) (nz _ _)) ht i.val
      rw [show a + dx + (i.val : ℝ) * dx = a + ((i.val : ℝ) + 1) * dx by ring,
        div_eq_iff (nz _ _)] at h1
      rw [h1]
      simp only [hρ, hc, hα]
      ring
    have hM : Matrix.of (fun i j : Fin n =>
        f (a + ((i.val : ℝ) + 1) * dx, b + ((j.val : ℝ) + 1) * dy))
        = Matrix.diagonal α * (Matrix.vandermonde ρ).transpose * Matrix.diagonal c := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
        Matrix.vandermonde_apply, Matrix.of_apply]
      exact entry i j
    have inj : Function.Injective ρ := by
      intro j j' hjj'
      by_contra hne
      have hd : Y j' - Y j ≠ 0 := by
        intro h0
        apply hne
        simp only [hYdef] at h0
        have h2 : ((j'.val : ℝ) - j.val) * dy = 0 := by linarith
        have h3 : (j'.val : ℝ) - j.val = 0 := (mul_eq_zero.mp h2).resolve_right hdy
        have h4 : (j.val : ℝ) = j'.val := by linarith
        exact Fin.ext (by exact_mod_cast h4)
      have hn' := cr (a + dx) (Y j) dx (Y j' - Y j) hdx hd
      rw [show Y j + (Y j' - Y j) = Y j' by ring] at hn'
      apply hn'
      have key : ∀ j, ρ j * (f (a + dx, Y j) * f (a + dx + dx, b))
          = f (a + dx + dx, Y j) * f (a + dx, b) := by
        intro j
        simp only [hρ]
        field_simp [nz (a + dx) (Y j), nz (a + dx + dx) b, nz (a + dx) b]
      apply mul_left_cancel₀ (mul_ne_zero (nz (a + dx) b) (nz (a + dx + dx) b))
      linear_combination (-(f (a + dx + dx, b) * f (a + dx, Y j))) * key j'
        + (f (a + dx + dx, b) * f (a + dx, Y j')) * key j
        - (f (a + dx + dx, b) ^ 2 * f (a + dx, Y j) * f (a + dx, Y j')) * hjj'
    rw [hM]
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Matrix.det_transpose]
    refine isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => nz _ _)
    · exact Matrix.det_vandermonde_ne_zero_iff.mpr inj
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => div_ne_zero (nz _ _) (nz _ _))
