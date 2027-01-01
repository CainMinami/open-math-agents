import OMAStatements.S_mo_207382_c2

open MeasureTheory
open scoped ENNReal
namespace OMA.S_mo_207382_c2
noncomputable section
variable {n r s q : ℕ} {σ C : ℝ}

private lemma dens_meas (m : Obs n) : Measurable (density σ C m) := by
  unfold density
  fun_prop

private lemma dens_pos (hc : 0 < C) (m y : Obs n) : 0 < density σ C m y :=
  mul_pos hc (Real.exp_pos _)

/- Compare the Gaussian centered at an edge midpoint with the two endpoint densities. -/
private lemma mid_bound (hs : 0 < σ) (m u v y : Obs n)
    (hm : ∀ k, u k + v k = 2 * m k)
    (he : ∑ k, (u k - m k)^2 ≤ σ^2) :
    density σ C m y ^ 2 ≤ 4 * density σ C u y * density σ C v y := by
  let L (w : Obs n) := ∑ k, (y k - w k)^2
  have hid : L u + L v = L m + L m + 2 * ∑ k, (u k - m k)^2 := by
    unfold L
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [show v k = 2 * m k - u k by linarith [hm k]]
    ring
  let D := 2 * σ^2
  have hd : 0 < D := by unfold D; positivity
  have hx : -L m / D + -L m / D ≤ 1 + (-L u / D + -L v / D) := by
    rw [← add_div, ← add_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hd]
    unfold D
    linarith
  have h := Real.exp_le_exp.mpr hx
  rw [Real.exp_add, Real.exp_add, Real.exp_add] at h
  have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have hh := h.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  change (C * Real.exp (-L m / D))^2 ≤
    4 * (C * Real.exp (-L u / D)) * (C * Real.exp (-L v / D))
  calc
    _ = C^2 * (Real.exp (-L m / D) * Real.exp (-L m / D)) := by ring
    _ ≤ C^2 * (4 * (Real.exp (-L u / D) * Real.exp (-L v / D))) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg C)
    _ = _ := by ring

private lemma weighted (p q z a t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hz : z^2 ≤ 4 * p * q) :
    4 * (a^2 / 16) * z ≤
      ((t - a)^2 * p + (t - -a)^2 * q) + a^2 / 16 * (p + q) := by
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : z^2 ≤ 4*x*y) :
      4*z ≤ 16*x + y := by
    nlinarith [sq_nonneg (16*x-y)]
  rcases le_total (t*a) 0 with h|h
  · nlinarith only [mul_le_mul_of_nonneg_right (aux p q hp hq hz) (sq_nonneg a),
      mul_le_mul_of_nonneg_right (show a^2 ≤ (t-a)^2 by nlinarith [sq_nonneg t]) hp.le,
      mul_nonneg (sq_nonneg (t - -a)) hq.le, mul_nonneg (sq_nonneg a) hp.le]
  · nlinarith only [mul_le_mul_of_nonneg_right (aux q p hq hp (by linarith)) (sq_nonneg a),
      mul_le_mul_of_nonneg_right (show a^2 ≤ (t- -a)^2 by nlinarith [sq_nonneg t]) hq.le,
      mul_nonneg (sq_nonneg (t-a)) hp.le, mul_nonneg (sq_nonneg a) hq.le]

abbrev Bit (r q : ℕ) := Fin r × Fin q
abbrev Cube (r q : ℕ) := Bit r q → Bool

private def flipBit (b : Bit r q) : Equiv.Perm (Cube r q) where
  toFun w i := if i = b then !(w i) else w i
  invFun w i := if i = b then !(w i) else w i
  left_inv w := by funext i; by_cases h : i = b <;> simp [h]
  right_inv w := by funext i; by_cases h : i = b <;> simp [h]

private def vertex (s : ℕ) (a : ℝ) (w : Cube r q) : Mat r s q :=
  Matrix.of fun i j => Sum.elim (fun k => if w (k,j) then a else -a) (fun _ => 0) i

private lemma low_rank (a : ℝ) (w : Cube r q) : (vertex s a w).rank ≤ r := by
  let U : Matrix (Row r s) (Fin r) ℝ :=
    Matrix.of fun i k => if i = Sum.inl k then 1 else 0
  let V : Matrix (Fin r) (Fin q) ℝ := Matrix.of fun i j => vertex s a w (.inl i) j
  have h : vertex s a w = U * V := by
    ext i j
    cases i <;> simp [U, Matrix.mul_apply, ite_mul] <;> simp [V, vertex]
  rw [h]
  exact (Matrix.rank_mul_le_right U V).trans (by simpa using V.rank_le_card_height)

private lemma diff (X : Fin n → Mat r s q) (a : ℝ) (w : Cube r q)
    (b : Bit r q) (k : Fin n) :
    signal X (vertex s a w) k - signal X (vertex s a (flipBit b w)) k =
      2 * vertex s a w (.inl b.1) b.2 * X k (.inl b.1) b.2 := by
  unfold signal
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Sum.inl b.1)]
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b.2]
    · rcases b with ⟨i,j⟩
      cases h : w (i,j) <;> simp [vertex, flipBit, h] <;> ring
    · intro j _ hj
      have h : (b.1,j) ≠ b := fun e => hj (congrArg Prod.snd e)
      simp [vertex, flipBit, h]
    · simp
  · intro i _ hi
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro j _
    cases i with
    | inl x =>
      have h : (x,j) ≠ b := fun e => hi (congrArg Sum.inl (congrArg Prod.fst e))
      simp [vertex, flipBit, h]
    | inr x => simp [vertex]
  · simp

private def loss (σ C : ℝ) (u : Obs n) (t : Obs n → ℝ) (a : ℝ) (y : Obs n) :=
  ENNReal.ofReal ((t y - a)^2 * density σ C u y)

private lemma loss_meas (u : Obs n) {t : Obs n → ℝ} (ht : Measurable t) (a : ℝ) :
    Measurable (loss σ C u t a) :=
  (((ht.sub_const a).pow_const 2).mul (dens_meas u)).ennreal_ofReal

private lemma edge (hs : 0 < σ) (hc : 0 < C)
    (hN : ∀ m : Obs n, (∫⁻ y, ENNReal.ofReal (density σ C m y)) = 1)
    (u v : Obs n) {t : Obs n → ℝ} (ht : Measurable t) (a : ℝ)
    (he : ∑ k, ((u k - v k)/2)^2 ≤ σ^2) :
    ENNReal.ofReal (a^2/16) + ENNReal.ofReal (a^2/16) ≤
      (∫⁻ y, loss σ C u t a y) + (∫⁻ y, loss σ C v t (-a) y) := by
  let m : Obs n := fun k => (u k + v k)/2
  have hm : ∀ k, u k + v k = 2 * m k := by intro k; unfold m; ring
  have he' : ∑ k, (u k - m k)^2 ≤ σ^2 := by
    simpa only [show ∀ k, u k - m k = (u k - v k)/2 by intro k; unfold m; ring] using he
  let d := ENNReal.ofReal (a^2/16)
  let f (w : Obs n) (y : Obs n) := ENNReal.ofReal (density σ C w y)
  have hf (w : Obs n) : Measurable (f w) := (dens_meas w).ennreal_ofReal
  have hn (w : Obs n) : (∫⁻ y, f w y) = 1 := hN w
  have h : (∫⁻ y, ENNReal.ofReal (4*(a^2/16)) * f m y) ≤
      ∫⁻ y, (loss σ C u t a y + loss σ C v t (-a) y) + d * (f u y + f v y) := by
    apply lintegral_mono
    intro y
    have hp := dens_pos hc u y (σ := σ)
    have hq := dens_pos hc v y (σ := σ)
    dsimp only [f, d, loss]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hp.le hq.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (weighted _ _ _ a (t y) hp hq
      (mid_bound hs m u v y hm he'))
  have hu := loss_meas (σ := σ) (C := C) u ht a
  have hv := loss_meas (σ := σ) (C := C) v ht (-a)
  rw [lintegral_const_mul _ (hf m), hn, mul_one, lintegral_add_left (show Measurable (fun y => loss σ C u t a y + loss σ C v t (-a) y) from hu.add hv),
    lintegral_add_left hu, lintegral_const_mul _ (show Measurable (fun y => f u y + f v y) from (hf u).add (hf v)),
    lintegral_add_left (hf u), hn, hn, mul_add, mul_one] at h
  apply ENNReal.le_of_add_le_add_right (a := d+d) (by unfold d; finiteness)
  refine le_trans ?_ h
  unfold d
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

private lemma cube_bound (R : Cube r q → ℝ≥0∞) (L : Bit r q → Cube r q → ℝ≥0∞)
    (d : ℝ≥0∞) (hL : ∀ w, ∑ b, L b w ≤ R w)
    (hedge : ∀ b w, d + d ≤ L b w + L b (flipBit b w)) :
    ∃ w, (r : ℝ≥0∞) * q * d ≤ R w := by
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ R Finset.univ_nonempty
  refine ⟨w, ?_⟩
  have hi (b : Bit r q) : ∑ _ : Cube r q, d ≤ ∑ v, L b v := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hedge b v)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp (flipBit b) (L b),
      ← two_mul, ← two_mul] at h
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp h
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hi b)
  rw [Finset.sum_comm, Finset.sum_comm (f := L)] at hall
  have h := hall.trans (Finset.sum_le_sum (fun v hv => (hL v).trans (hw v hv)))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hpos : 0 < Fintype.card (Cube r q) := Fintype.card_pos
  have h' := (ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).mp h
  simpa [Bit] using h'

private def coordinate (X : Fin n → Mat r s q) (σ C : ℝ) (T : Obs n → Mat r s q)
    (B : Mat r s q) (b : Bit r q) :=
  loss σ C (signal X B) (fun y => T y (.inl b.1) b.2) (B (.inl b.1) b.2)

private lemma total (X : Fin n → Mat r s q) (hc : 0 < C) (T : Obs n → Mat r s q)
    (ht : ∀ i j, Measurable fun y => T y i j) (B : Mat r s q) :
    (∑ b, ∫⁻ y, coordinate X σ C T B b y) ≤ risk X σ C T B := by
  rw [← lintegral_finsetSum _ (f := coordinate X σ C T B)
    (fun b _ => loss_meas _ (ht _ _) _)]
  apply lintegral_mono
  intro y
  have hp := dens_pos (σ := σ) hc (signal X B) y
  dsimp only [coordinate, loss]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_mul,
    Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hp.le
  exact le_add_of_nonneg_right (by positivity)

end
end OMA.S_mo_207382_c2
open OMA.S_mo_207382_c2

theorem OMA.solution : type_of% @OMA.S_mo_207382_c2.main := by
  intro n r s q hn X hX σ C hs hc hN T ht
  let a := σ / Real.sqrt n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : a^2 = σ^2 / n := by unfold a; rw [div_pow, Real.sq_sqrt hn'.le]
  let B := fun w : Cube r q => vertex s a w
  let R := fun w => risk X σ C T (B w)
  let L := fun b w => ∫⁻ y, coordinate X σ C T (B w) b y
  have hL : ∀ w, ∑ b, L b w ≤ R w := fun w => total X hc T ht (B w)
  have hed : ∀ b w, ENNReal.ofReal (a^2/16) + ENNReal.ofReal (a^2/16) ≤
      L b w + L b (flipBit b w) := by
    intro b w
    let z := B w (.inl b.1) b.2
    have hz : z^2 = a^2 := by simp [z, B, vertex]
    have hf : B (flipBit b w) (.inl b.1) b.2 = -z := by
      rcases b with ⟨i,j⟩
      cases h : w (i,j) <;> simp [z, B, vertex, flipBit, h]
    unfold L coordinate
    rw [hf, ← hz]
    apply edge hs hc hN _ _ (ht _ _) z
    calc
      _ = z^2 * ∑ k, (X k (.inl b.1) b.2)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        unfold B
        rw [diff]
        unfold z B
        ring
      _ ≤ z^2 * n := mul_le_mul_of_nonneg_left (hX _ _) (sq_nonneg _)
      _ = σ^2 := by rw [hz, ha, div_mul_cancel₀ _ hn'.ne']
  obtain ⟨w, hw⟩ := cube_bound R L _ hL hed
  refine ⟨B w, low_rank a w, ?_⟩
  refine le_trans ?_ hw
  rw [ha, show σ^2 * r * q / (16 * n) = (r : ℝ) * q * (σ^2 / n / 16) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp
