import OMAStatements.S_mo_396878_c2

open Filter Topology
namespace OMA.S_mo_396878_c2
noncomputable section
variable {n d : ℕ}

private lemma scaled (p : Poly n d) (r : ℝ) (x : Point n) :
    p.eval (r • x) = (r ^ d) • p.eval x := by
  induction p with
  | C => simp [Poly.eval]
  | X => simp [Poly.eval]
  | add p q hp hq => simp only [Poly.eval, hp, hq, smul_add]
  | mul p q hp hq =>
    simp only [Poly.eval, hp, hq, pow_add, mul_smul, smul_mul_assoc, mul_smul_comm]
    exact smul_comm _ _ _

private lemma cont (p : Poly n d) : Continuous p.eval := by
  induction p with
  | C => exact continuous_const
  | X i =>
    exact Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_apply i)
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

private lemma embedNorm (z : ℂ) : ‖Quaternion.ofComplex z‖ = ‖z‖ := by
  have h : ‖Quaternion.ofComplex z‖ * ‖Quaternion.ofComplex z‖ = ‖z‖ * ‖z‖ := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
    simp [sq]
  nlinarith [norm_nonneg (Quaternion.ofComplex z), norm_nonneg z]

private lemma bounded (p : Poly n d) {x : Point n} (hx : ‖x‖ ≤ 3) :
    ‖p.eval x‖ ≤ p.bound := by
  induction p with
  | C => simp [Poly.eval, Poly.bound]
  | X i =>
    rw [Poly.eval, Poly.bound, embedNorm]
    exact (norm_le_pi_norm x i).trans hx
  | add p q hp hq => exact (norm_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    exact (norm_mul_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp))

private lemma estimate (p : Poly n d) {x y : Point n} {ε : ℝ}
    (hx : ‖x‖ ≤ 3) (hy : ‖y‖ ≤ 3) (h : ‖x-y‖ ≤ ε) :
    ‖p.eval x - p.eval y‖ ≤ p.lip * ε := by
  induction p with
  | C => simp [Poly.eval, Poly.lip]
  | X i =>
    rw [Poly.eval, Poly.eval, ← map_sub, embedNorm, Poly.lip, one_mul]
    exact (norm_le_pi_norm (x-y) i).trans h
  | add p q hp hq =>
    rw [Poly.eval, Poly.eval, add_sub_add_comm, Poly.lip, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    rw [Poly.eval, Poly.eval, Poly.lip]
    calc
      _ = ‖(p.eval x - p.eval y) * q.eval x + p.eval y * (q.eval x - q.eval y)‖ := by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]
      _ ≤ p.lip * ε * q.bound + p.bound * (q.lip * ε) := by
        apply (norm_add_le _ _).trans
        exact add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul hp (bounded q hx) (norm_nonneg _)
            ((norm_nonneg _).trans hp)))
          ((norm_mul_le _ _).trans (mul_le_mul (bounded p hy) hq (norm_nonneg _)
            ((norm_nonneg _).trans (bounded p hy))))
      _ = _ := by ring

private lemma approx (x : Point n) (m : ℕ) (hm : 0 < m) :
    ∃ a b : Fin (n+1) → ℤ, ‖x - (m : ℝ)⁻¹ • lattice a b‖ ≤ (m : ℝ)⁻¹ := by
  let z := (m : ℝ) • x
  let a := fun i => round (z i).re
  let b := fun i => round (z i).im
  refine ⟨a, b, ?_⟩
  have hz : ‖z - lattice a b‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |(z i).re - ↑(round (z i).re)| + |(z i).im - ↑(round (z i).im)| ≤ 1
    linarith [abs_sub_round (z i).re, abs_sub_round (z i).im]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  calc
    _ = ‖(m : ℝ)⁻¹ • (z - lattice a b)‖ := by rw [smul_sub, show (m : ℝ)⁻¹ • z = x from inv_smul_smul₀ hm' x]
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hz

private lemma criterion {D : Fin n → ℕ} (P : System D) :
    Solvable P ↔ ∀ m : ℕ, 0 < m → GridTest P m := by
  constructor
  · rintro ⟨x, hx, hP⟩ m hm
    let u := (2 / ‖x‖ : ℝ) • x
    have hu : ‖u‖ = 2 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
    obtain ⟨a,b,h⟩ := approx u m hm
    let y := (m : ℝ)⁻¹ • lattice a b
    have h1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
    have hh := abs_le.mp ((abs_norm_sub_norm_le u y).trans (h.trans h1))
    have hy : ‖y‖ ≤ 3 := by linarith
    refine ⟨a,b,show 1 ≤ ‖y‖ by linarith,hy,?_⟩
    intro i
    have hz : (P i).eval u = 0 := by simp only [u, scaled, hP, smul_zero]
    have he := estimate (P i) (show ‖u‖ ≤ 3 by linarith) hy h
    rwa [hz, zero_sub, norm_neg] at he
  · intro h
    have pts (k : ℕ) : ∃ y : Point n, 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 ∧
        ∀ i, ‖(P i).eval y‖ ≤ (P i).lip * (↑(k+1 : ℕ) : ℝ)⁻¹ := by
      obtain ⟨a,b,hab⟩ := h (k+1) (Nat.succ_pos k)
      exact ⟨_,hab⟩
    choose y hy using pts
    obtain ⟨x,_,φ,hφ,ht⟩ := (isCompact_closedBall (0 : Point n) 3).tendsto_subseq
      (x := y) (fun k => by simpa [Metric.mem_closedBall] using (hy k).2.1)
    have lo : 1 ≤ ‖x‖ := ge_of_tendsto ht.norm (Eventually.of_forall fun k => (hy (φ k)).1)
    refine ⟨x,norm_pos_iff.mp (by linarith),fun i => ?_⟩
    have ht' : Tendsto (fun k => φ k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_succ (φ k)) hφ.tendsto_atTop
    have hl := ((cont (P i)).continuousAt.tendsto.comp ht).norm
    have hr := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht').const_mul (P i).lip
    rw [mul_zero] at hr
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hl hr
      (Eventually.of_forall fun k => (hy (φ k)).2.2 i))

private def power (i : Fin (n+1)) : (k : ℕ) → Poly n k
  | 0 => .C 1
  | k+1 => .mul (power i k) (.X i)

private lemma eval_power (i : Fin (n+1)) (k : ℕ) (x : Point n) :
    (power i k).eval x = Quaternion.ofComplex (x i ^ k) := by
  induction k with
  | zero => simp [power, Poly.eval]
  | succ k ih => rw [power, Poly.eval, ih, Poly.eval, pow_succ, map_mul]

private def J : H := ⟨0,0,1,0⟩

private lemma split_zero (z w : ℂ)
    (h : Quaternion.ofComplex z + Quaternion.ofComplex w * J = 0) :
    z = 0 ∧ w = 0 := by
  have hr := congrArg (fun q : H => q.re) h
  have hi := congrArg (fun q : H => q.imI) h
  have hj := congrArg (fun q : H => q.imJ) h
  have hk := congrArg (fun q : H => q.imK) h
  change z.re + (w.re * 0 + (-1) * w.im * 0 + (-1) * 0 * 1 +
    0 * (-1) * 0 * 0 - (-1) * (-1) * 0 * 0) = 0 at hr
  change z.im + (w.re * 0 + w.im * 0 + 0 * w.im * 0 -
    (-1) * 0 * 0 + (-1) * 0 * 1) = 0 at hi
  change (0 : ℝ) + (w.re * 1 + (-1) * w.im * 0 + 0 * 0 +
    0 * 0 * 0 - (-1) * 0 * 0) = 0 at hj
  change (0 : ℝ) + (w.re * 0 + w.im * 1 + 0 * w.im * 0 - 0 * 0 + 0 * 0) = 0 at hk
  simp at hr hi hj hk
  exact ⟨Complex.ext hr hi, Complex.ext hj hk⟩

private lemma contrast (hn : 0 < n) (D : Fin n → ℕ) (hd : ∀ i, 0 < D i) :
    ∃ P Q : System D, Solvable P ∧ ¬ Solvable Q := by
  let P : System D := fun i => power i.succ (D i)
  let Q : System D := fun i => .add (power 0 (D i)) (.mul (P i) (.C J))
  refine ⟨P,Q,?_,?_⟩
  · let x : Point n := Fin.cases 1 (fun _ => 0)
    refine ⟨x, ?_, fun i => ?_⟩
    · intro h
      have hh := congrFun h 0
      simp [x] at hh
    · simp [P, eval_power, x, zero_pow (hd i).ne']
  · rintro ⟨x,hx,hQ⟩
    have h (i : Fin n) : x 0 = 0 ∧ x i.succ = 0 := by
      have hi := hQ i
      simp only [Q, P, Poly.eval, eval_power] at hi
      obtain ⟨ha,hb⟩ := split_zero _ _ hi
      exact ⟨eq_zero_of_pow_eq_zero ha, eq_zero_of_pow_eq_zero hb⟩
    apply hx
    funext j
    exact Fin.cases (motive := fun j => x j = 0) (h ⟨0,hn⟩).1 (fun i => (h i).2) j

end
end OMA.S_mo_396878_c2

open OMA.S_mo_396878_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_396878_c2.main := by
  exact ⟨fun _ hn D hd => contrast hn D hd, fun _ _ P => criterion P⟩
