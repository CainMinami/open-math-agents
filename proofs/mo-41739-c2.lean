import OMAStatements.S_mo_41739_c2

open OMA.S_mo_41739_c2
open scoped ComplexConjugate
noncomputable section

private lemma cancelPhase {u : ℂ} (hu : ‖u‖ = 1) : conj u * u = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
  simp

private lemma phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = ↑‖z‖ := by
  let p := Complex.exp (z.arg * Complex.I)
  have hp : ‖p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨conj p, by simp [hp], ?_⟩
  calc
    conj p * z = conj p * (↑‖z‖ * p) := by rw [show ↑‖z‖ * p = z from Complex.norm_mul_exp_arg_mul_I z]
    _ = (conj p * p) * ↑‖z‖ := by ring
    _ = _ := by rw [cancelPhase hp, one_mul]

private def spin (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ ℂ :=
  Equiv.mulLeft₀ u (by intro h; simp [h] at hu)

-- Independent phase changes upstairs rotate the horizontal plane downstairs.
private lemma phases (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U R, Frame U R ∧ ∀ z, U z = (u * z.1, v * z.2) := by
  have hk : ‖conj u * v‖ = 1 := by simp [hu, hv]
  refine ⟨(spin u hu).prodCongr (spin v hv),
    (spin _ hk).prodCongr (Equiv.refl ℝ), ?_, fun _ => rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    change herm (u * x.1, v * x.2) (u * y.1, v * y.2) = _
    simp only [herm, Complex.star_def, map_mul]
    linear_combination conj x.1 * y.1 * cancelPhase hu + conj x.2 * y.2 * cancelPhase hv
  · intro x y
    change dot (conj u * v * x.1, x.2) (conj u * v * y.1, y.2) = _
    have aux (k : ℂ) (h : ‖k‖ = 1) : conj (k * x.1) * (k * y.1) = conj x.1 * y.1 := by
      rw [map_mul]
      linear_combination conj x.1 * y.1 * cancelPhase h
    simp only [dot, Complex.star_def, aux _ hk]
  · intro x
    change hopf (u * x.1, v * x.2) = (conj u * v * (hopf x).1, (hopf x).2)
    apply Prod.ext
    · simp only [hopf, Complex.star_def, map_mul]
      ring
    · simp [hopf, Complex.normSq_eq_norm_sq, hu, hv]

-- A rotation in the real coordinate plane and its double in the vertical plane.
private def turn (a b : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (a * z.1 + b * z.2, a * z.2 - b * z.1)

private def tilt (c s : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (⟨c * p.1.re + s * p.2, p.1.im⟩, c * p.2 - s * p.1.re)

private lemma turnInv (a b : ℝ) (h : a^2 + b^2 = 1) :
    Function.LeftInverse (turn a (-b)) (turn a b) := by
  have hc : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast h
  intro z
  apply Prod.ext <;> simp only [turn, Complex.ofReal_neg]
  · linear_combination z.1 * hc
  · linear_combination z.2 * hc

private lemma tiltInv (c s : ℝ) (h : c^2 + s^2 = 1) :
    Function.LeftInverse (tilt c (-s)) (tilt c s) := by
  intro p
  apply Prod.ext
  · apply Complex.ext
    · simp only [tilt]
      linear_combination p.1.re * h
    · rfl
  · simp only [tilt]
    linear_combination p.2 * h

private lemma turns (a b : ℝ) (h : a^2 + b^2 = 1) :
    ∃ U R, Frame U R ∧ ∀ z, U z = turn a b z := by
  let c := a^2 - b^2
  let s := 2*a*b
  have hs : c^2 + s^2 = 1 := by
    dsimp [c, s]
    linear_combination (a^2 + b^2 + 1) * h
  let U : (ℂ × ℂ) ≃ (ℂ × ℂ) :=
    ⟨turn a b, turn a (-b), turnInv a b h, by
      intro z; simpa using turnInv a (-b) (by simpa using h) z⟩
  let R : (ℂ × ℝ) ≃ (ℂ × ℝ) :=
    ⟨tilt c s, tilt c (-s), tiltInv c s hs, by
      intro z; simpa using tiltInv c (-s) (by simpa using hs) z⟩
  refine ⟨U, R, ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x y
    have hc : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast h
    change herm (turn a b x) (turn a b y) = _
    simp only [turn, herm, Complex.star_def, map_add, map_mul, map_sub, Complex.conj_ofReal]
    linear_combination (conj x.1 * y.1 + conj x.2 * y.2) * hc
  · intro p q
    change dot (tilt c s p) (tilt c s q) = _
    simp only [dot, tilt, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linear_combination (p.1.re * q.1.re + p.2 * q.2) * hs
  · intro z
    change hopf (turn a b z) = tilt c s (hopf z)
    apply Prod.ext
    · apply Complex.ext
      · simp [hopf, turn, tilt, c, s, Complex.normSq_apply]
        ring
      · simp [hopf, turn, tilt]
        linear_combination 2 * (z.1.re * z.2.im - z.1.im * z.2.re) * h
    · simp [hopf, turn, tilt, c, s, Complex.normSq_apply]
      ring

private lemma moveToPole (z : ℂ × ℂ) (hz : unitLift z) :
    ∃ U R, Frame U R ∧ U z = (1, 0) := by
  obtain ⟨u, hu, hx⟩ := phase z.1
  obtain ⟨v, hv, hy⟩ := phase z.2
  obtain ⟨P, Q, ⟨hp, hq, he⟩, hP⟩ := phases u v hu hv
  simp only [unitLift, Complex.normSq_eq_norm_sq] at hz
  obtain ⟨A, B, ⟨ha, hb, hf⟩, hA⟩ := turns _ _ hz
  refine ⟨P.trans A, Q.trans B, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    exact (ha _ _).trans (hp x y)
  · intro x y
    exact (hb _ _).trans (hq x y)
  · intro x
    exact (hf (P x)).trans (congrArg B (he x))
  · rw [Equiv.trans_apply, hA, hP, hx, hy]
    apply Prod.ext <;> simp only [turn]
    · rw [← sq, ← sq]
      exact_mod_cast hz
    · ring

private lemma meridian (u : ℂ) (hu : ‖u‖ = 1) (t : ℝ) :
    hopf ((Real.cos t : ℂ), (Real.sin t : ℂ) * u) =
        ((Real.sin (2 * t) : ℂ) * u, -Real.cos (2 * t)) := by
  apply Prod.ext
  · simp only [hopf, Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.star_def, Complex.conj_ofReal]
    ring
  · have h : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
    simp only [hopf, Complex.normSq_mul, Complex.normSq_ofReal, h, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq t]

private lemma hermSelf (z : ℂ × ℂ) : herm z z = ↑(Complex.normSq z.1 + Complex.normSq z.2) := by
  simp only [herm, Complex.star_def, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]

-- A common phase puts a lift on a meridian without moving its image.
private lemma polar (z : ℂ × ℂ) (hz : unitLift z) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ hopf z =
      ((Real.sin (2 * Real.arccos ‖z.1‖) : ℂ) * u, -Real.cos (2 * Real.arccos ‖z.1‖)) := by
  obtain ⟨p, hp, hx⟩ := phase z.1
  have eq : hopf (p * z.1, p * z.2) = hopf z := by
    apply Prod.ext
    · simp only [hopf, Complex.star_def, map_mul]
      linear_combination 2 * conj z.1 * z.2 * cancelPhase hp
    · simp [hopf, Complex.normSq_eq_norm_sq, hp]
  let u := Complex.exp ((p * z.2).arg * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hy : (↑‖z.2‖ : ℂ) * u = p * z.2 := by
    simpa only [norm_mul, hp, one_mul] using Complex.norm_mul_exp_arg_mul_I (p * z.2)
  simp only [unitLift, Complex.normSq_eq_norm_sq] at hz
  have hc := Real.cos_arccos (show -1 ≤ ‖z.1‖ by linarith [norm_nonneg z.1])
    (show ‖z.1‖ ≤ 1 by nlinarith [sq_nonneg ‖z.2‖])
  have hs : Real.sin (Real.arccos ‖z.1‖) = ‖z.2‖ := by
    rw [Real.sin_arccos, show 1 - ‖z.1‖ ^ 2 = ‖z.2‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  refine ⟨u, hu, ?_⟩
  rw [← meridian u hu, hc, hs, hy, ← eq, hx]

private lemma fromPole (z : ℂ × ℂ) (hz : unitLift z) :
    roundDist (hopf (1, 0)) (hopf z) = dFS (1, 0) z := by
  obtain ⟨u, _, h⟩ := polar z hz
  rw [roundDist, h]
  simp [dot, hopf, dFS, herm]
  exact Real.arccos_cos (mul_nonneg (by norm_num) (Real.arccos_nonneg _))
    (by linarith [Real.arccos_le_pi_div_two.mpr (norm_nonneg z.1)])

theorem OMA.solution : type_of% @OMA.S_mo_41739_c2.main := by
  refine ⟨?_, moveToPole, meridian, ?_⟩
  · intro v hv
    obtain ⟨U, R, ⟨_, hd, he⟩, h⟩ := moveToPole v hv
    rw [← hd, ← he, h]
    simp [dot, hopf]
  · intro v w hv hw
    obtain ⟨U, R, ⟨hi, hd, he⟩, h⟩ := moveToPole v hv
    have hw' : unitLift (U w) := by
      have e := hi w w
      rw [hermSelf, hermSelf, hw] at e
      unfold unitLift
      exact_mod_cast e
    unfold roundDist dFS
    rw [← hd, ← he, ← he, ← hi, h]
    exact fromPole _ hw'

end
