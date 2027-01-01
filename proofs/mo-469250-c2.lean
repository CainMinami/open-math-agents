import OMAStatements.S_mo_469250_c2

open OMA.S_mo_469250_c2
open scoped BigOperators
variable {m n : ℕ}

private theorem invariants (A W : Mat m n) (α : ℝ) (L : Mat n n) (h : L.IsSymm) :
    let X := run A W α L
    (∀ k, (X k).IsSymm) ∧
    (∀ k, X (k+1) = X k → ∀ j : ℕ, X (k+j) = X k) := by
  dsimp only
  constructor
  · intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [run]
      apply ih.sub
      apply Matrix.IsSymm.smul
      ext p q
      rw [Matrix.transpose_apply]; unfold grad; dsimp only; rw [add_comm]
  · intro k hk j
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc, run, ih]; exact hk

private theorem gs (A W : Mat m n) (L : Mat n n) : (grad A W L).IsSymm := by
  ext p q
  rw [Matrix.transpose_apply]; unfold grad; dsimp only; rw [add_comm]

private theorem pairing (A : Mat m n) (w : Fin m → Fin n → ℝ) (L H : Mat n n)
    (h : H.IsSymm) :
    (∑ p, ∑ q, (star (H p q) * grad A (weights w) L p q).re) =
    ∑ i, ∑ q, w i q * (star ((A * H) i q) * (A * L) i q).re := by
  let D : Mat n n := fun p q => ∑ i, (w i q : ℂ) * star (A i p) * (A * L) i q
  have swap : (∑ p, ∑ q, star (H p q) * D q p) =
      ∑ p, ∑ q, star (H p q) * D p q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [h.apply q p]
  have e : (∑ p, ∑ q, star (H p q) * grad A (weights w) L p q) =
      ∑ i, ∑ q, (w i q : ℂ) * (star ((A * H) i q) * (A * L) i q) := by
    change (∑ p, ∑ q, star (H p q) * ((D p q + D q p) / 2)) = _
    simp only [← mul_div_assoc, mul_add, Finset.sum_add_distrib, ← Finset.sum_div, swap]
    rw [add_self_div_two, Finset.sum_comm, Finset.sum_comm (f := fun i q =>
      (w i q : ℂ) * (star ((A * H) i q) * (A * L) i q))]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [D, Matrix.mul_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun j _ => by ring
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re e

private theorem sqstep (x y : ℂ) (a : ℝ) :
    ‖x - a * y‖ ^ 2 = ‖x‖ ^ 2 - 2 * a * (star y * x).re + a^2 * ‖y‖ ^ 2 := by
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem selfdot (x : ℂ) : (star x * x).re = ‖x‖ ^ 2 := by
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]

private theorem upper (A : Mat m n) (w : Fin m → Fin n → ℝ)
    (hw : ∀ i q, 0 ≤ w i q) (H : Mat n n) : loss A w H ≤ bound A w * energy H := by
  unfold loss bound
  simp only [Finset.sum_mul, mul_assoc]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_left ?_ (hw i q)
  rw [Matrix.mul_apply, ← Finset.sum_mul]
  calc
    _ ≤ (∑ p, ‖A i p‖ * ‖H p q‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le (Finset.univ) (fun p => A i p * H p q)
    _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq _ (fun p => ‖A i p‖) (fun p => ‖H p q‖)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
        Finset.single_le_sum (f := fun j => ‖H p j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q))
        (by positivity))

private theorem expandLoss (A : Mat m n) (w : Fin m → Fin n → ℝ)
    (L : Mat n n) (a : ℝ) :
    let G := grad A (weights w) L
    loss A w (L - (a : ℂ) • G) =
      loss A w L - 2*a * energy G + a^2 * loss A w G := by
  let G := grad A (weights w) L
  have e := pairing A w L G (gs _ _ _)
  change (∑ p, ∑ q, (star (G p q) * G p q).re) = _ at e
  simp only [selfdot] at e
  dsimp only
  unfold energy loss
  rw [e]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, sqstep, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by ring

private theorem expandEnergy (A : Mat m n) (w : Fin m → Fin n → ℝ)
    (L : Mat n n) (h : L.IsSymm) (a : ℝ) :
    let G := grad A (weights w) L
    energy (L - (a : ℂ) • G) =
      energy L - 2*a * loss A w L + a^2 * energy G := by
  have e := pairing A w L L h
  simp only [selfdot] at e
  have swap (x y : ℂ) : (star y * x).re = (star x * y).re := by
    simp [Complex.mul_re]; ring
  dsimp only
  unfold loss energy
  rw [← e]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sqstep, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by rw [swap]

private theorem exampleRun (z : ℂ) (a d : ℝ) (k : ℕ) :
    run 1 (diag 0 z) a (diag 1 d) k = diag 1 ((1 - (a : ℂ)*z)^k * d) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run, ih]
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [grad, diag, Matrix.one_apply, pow_succ] <;> ring

private theorem descent (A : Mat m n) (w : Fin m → Fin n → ℝ)
    (hw : ∀ i q, 0 ≤ w i q) (a : ℝ) (ha : 0 ≤ a) (hb : a * bound A w ≤ 2)
    (L : Mat n n) (h : L.IsSymm) :
    let G := grad A (weights w) L
    energy (L - (a : ℂ) • G) ≤ energy L ∧
    loss A w (L - (a : ℂ) • G) ≤ loss A w L - a * (2 - a * bound A w) * energy G := by
  let G := grad A (weights w) L
  have u := upper A w hw G
  have hp : 0 ≤ energy G := by unfold energy; positivity
  have hn : 0 ≤ loss A w (L - ((a/2 : ℝ) : ℂ) • G) := by
    unfold loss
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (hw i q) (sq_nonneg _)
  rw [expandLoss A w L (a/2)] at hn
  dsimp only
  constructor
  · rw [expandEnergy A w L h a]
    linear_combination 2*a*hn + (a^3/2)*u + (a^2*energy G/2)*hb
  · rw [expandLoss A w L a]
    linear_combination a^2*u

theorem OMA.solution : type_of% @OMA.S_mo_469250_c2.main := by
  refine ⟨fun A W a L h => invariants A W a L h, ?_, ?_⟩
  · intro m n A w hw a ha hb L h
    have hs := (invariants A (weights w) a L h).1
    constructor
    · apply antitone_nat_of_succ_le
      intro k
      exact (descent A w hw a ha hb _ (hs k)).1
    · intro k
      exact (descent A w hw a ha hb _ (hs k)).2
  · intro z a hz N ε he
    let r := ‖1 - (a : ℂ)*z‖
    have hr : 1 < r := hz
    have hr0 : 0 < r := by linarith
    let d := ε / (2*r^N)
    have hd : 0 < d := by unfold d; positivity
    refine ⟨d, hd, exampleRun z a d, ?_, ?_⟩
    · intro k hk
      rw [exampleRun]
      change ‖(1 - (a : ℂ)*z)^k * (d : ℂ)‖ < ε
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hd.le]
      calc
        _ ≤ r^N * d := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le hk) hd.le
        _ = ε / 2 := by unfold d; field_simp
        _ < ε := by linarith
    · simp_rw [exampleRun z a d]
      change Filter.Tendsto (fun k : ℕ => ‖(1 - (a : ℂ)*z)^k * (d : ℂ)‖) _ _
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hd.le]
      exact (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hd
