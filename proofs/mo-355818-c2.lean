import OMAStatements.S_mo_355818_c2

open OMA.S_mo_355818_c2 Set Metric Complex
open scoped ComplexConjugate

namespace JordanExample

private theorem disk (a : ℂ) {r : ℝ} (hr : 0 < r) : OpenJordan (ball a r) := by
  let e := (Homeomorph.addLeft (-a)).trans
    (Homeomorph.mulLeft₀ (r : ℂ)⁻¹ (by exact inv_ne_zero (by exact_mod_cast hr.ne')))
  have hd (x : ℂ) : dist (e x) 0 = dist x a / r := by
    change dist ((r : ℂ)⁻¹ * (-a + x)) 0 = _
    rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, add_comm, ← sub_eq_add_neg, dist_eq_norm, div_eq_inv_mul]
  have he (x : ℂ) : x ∈ closure (ball a r) ↔ e x ∈ closedBall (0 : ℂ) 1 := by
    rw [closure_ball a hr.ne', mem_closedBall, mem_closedBall, hd, div_le_iff₀ hr, one_mul]
  refine ⟨isOpen_ball, e.subtype he, fun x => ?_⟩
  change x.val ∈ ball a r ↔ e x.val ∈ ball (0 : ℂ) 1
  rw [mem_ball, mem_ball, hd, div_lt_iff₀ hr, one_mul]

private theorem circleEq {z a : ℂ} {r : ℝ} (h : z ∈ sphere a r) :
    (z-a) * (conj z - conj a) = ↑(r^2 : ℝ) := by
  rw [← map_sub, mul_conj, normSq_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp h]

-- Eliminate the conjugate coordinate. Three distinct roots would force
-- the leading coefficient of the resulting quadratic to vanish.
private theorem circles {a b : ℂ} {r s : ℝ} (hab : a ≠ b) :
    (sphere a r ∩ sphere b s).Finite := by
  let S := sphere a r ∩ sphere b s
  have poly (z : ℂ) (hz : z ∈ S) :
      (conj b - conj a) * (z-a) * (z-b) =
        ↑(r^2 : ℝ) * (z-b) - ↑(s^2 : ℝ) * (z-a) := by
    rw [← circleEq hz.1, ← circleEq hz.2]
    ring
  have diff (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      (conj b - conj a) * (x+y-a-b) = ↑(r^2 : ℝ) - ↑(s^2 : ℝ) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination poly x hx - poly y hy
  change S.Finite
  by_cases h : S.Subsingleton
  · exact h.finite
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp h
  apply ((Set.finite_singleton y).insert x).subset
  intro z hz
  by_cases hxz : x = z
  · exact Or.inl hxz.symm
  have eq := mul_left_cancel₀ (sub_ne_zero.mpr (show conj b ≠ conj a from
    fun e => hab (by simpa using congrArg (starRingEnd ℂ) e.symm)))
    ((diff x y hx hy hxy).trans (diff x z hx hz hxz).symm)
  exact Or.inr (show z = y by linear_combination -eq)

private abbrev Idx := (ℤ × ℤ) ⊕ ℕ

noncomputable section

private def t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private def center : Idx → ℂ
  | .inl p => ⟨p.1, p.2⟩
  | .inr n => ↑(t n)

private def scale : Idx → ℝ
  | .inl _ => 1
  | .inr n => t n / 8

private theorem tpos (n : ℕ) : 0 < t n := by unfold t; positivity

private theorem pos (i : Idx) : 0 < scale i := by
  cases i with
  | inl p => exact zero_lt_one
  | inr n => exact div_pos (tpos n) (by norm_num)

private theorem different (p : ℤ × ℤ) (n : ℕ) :
    center (.inl p) ≠ center (.inr n) := by
  intro h
  have e : (p.1 : ℝ) = t n := congrArg Complex.re h
  have lo : (0 : ℤ) < p.1 := by exact_mod_cast (e.symm ▸ tpos n : 0 < (p.1 : ℝ))
  have hi : (p.1 : ℝ) < 1 := by
    rw [e, t, div_lt_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  exact (not_lt_of_ge (show (1 : ℤ) ≤ p.1 by omega)) (by exact_mod_cast hi)

private theorem inj : Function.Injective center := by
  intro i j h
  match i, j with
  | .inl p, .inl q =>
    have e : (p.1 : ℝ) = q.1 := congrArg Complex.re h
    have f : (p.2 : ℝ) = q.2 := congrArg Complex.im h
    exact congrArg Sum.inl (Prod.ext (by exact_mod_cast e) (by exact_mod_cast f))
  | .inl p, .inr n => exact (different p n h).elim
  | .inr n, .inl p => exact (different p n h.symm).elim
  | .inr n, .inr m =>
    have e : t n = t m := congrArg Complex.re h
    simpa [t, one_div] using e

private theorem cover (x : ℂ) : ∃ i, x ∈ ball (center i) (2 * scale i) := by
  refine ⟨.inl (⌊x.re⌋, ⌊x.im⌋), ?_⟩
  rw [mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
  change |x.re - ↑⌊x.re⌋| + |x.im - ↑⌊x.im⌋| < 2 * (1 : ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _)),
    abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one x.re, Int.lt_floor_add_one x.im]

private theorem boundInt {x : ℝ} {m : ℤ} (h : |x - m| ≤ 4) :
    m ∈ Icc ⌊x-4⌋ ⌈x+4⌉ := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor
  · exact_mod_cast (show (↑⌊x-4⌋ : ℝ) ≤ ↑m by linarith [Int.floor_le (x-4)])
  · exact_mod_cast (show (m : ℝ) ≤ ↑⌈x+4⌉ by linarith [Int.le_ceil (x+4)])

private theorem smallFinite (x : ℂ) :
    {n : ℕ | dist x (↑(t n) : ℂ) ≤ 4 * (t n / 8)}.Finite := by
  by_cases hx : x = 0
  · subst x
    apply (Set.finite_empty).subset
    intro n hn
    change dist (0 : ℂ) ↑(t n) ≤ 4 * (t n / 8) at hn
    rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (tpos n)] at hn
    exfalso
    linarith [tpos n]
  have hp := norm_pos_iff.mpr hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖x‖)
  apply (Set.finite_le_nat N).subset
  intro n hn
  change dist x (↑(t n) : ℂ) ≤ 4 * (t n / 8) at hn
  have hd := dist_triangle x (↑(t n) : ℂ) 0
  rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (tpos n)] at hd
  have he : ‖x‖ ≤ 2 * t n := by linarith [tpos n]
  rw [t, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at he
  have hn' : (n : ℝ) ≤ N := by
    by_contra! h
    nlinarith [(div_lt_iff₀ hp).mp hN]
  exact_mod_cast hn'

private theorem pointFinite (x : ℂ) :
    {i | x ∈ closedBall (center i) (4 * scale i)}.Finite := by
  have grid := (Set.finite_Icc ⌊x.re-4⌋ ⌈x.re+4⌉).prod
    (Set.finite_Icc ⌊x.im-4⌋ ⌈x.im+4⌉)
  apply ((grid.image (Sum.inl : ℤ × ℤ → Idx)).union
    ((smallFinite x).image (Sum.inr : ℕ → Idx))).subset
  rintro (p | n) h
  · have hd : ‖x - center (.inl p)‖ ≤ 4 := by
      simpa [mem_closedBall, dist_eq_norm, scale] using h
    exact Or.inl ⟨p, ⟨boundInt ((abs_re_le_norm _).trans hd),
      boundInt ((abs_im_le_norm _).trans hd)⟩, rfl⟩
  · exact Or.inr ⟨n, mem_closedBall.mp h, rfl⟩

private def enum : ℕ ≃ Idx := (Denumerable.eqv Idx).symm

private def V (n : ℕ) := ball (center (enum n)) (2 * scale (enum n))
private def J (n : ℕ) := closedBall (center (enum n)) (3 * scale (enum n))
private def W (n : ℕ) := ball (center (enum n)) (4 * scale (enum n))

private theorem Vcover (x : ℂ) : ∃ n, x ∈ V n := by
  obtain ⟨i, h⟩ := cover x
  exact ⟨enum.symm i, by simpa [V] using h⟩

private theorem Wfinite (x : ℂ) : {n | x ∈ closure (W n)}.Finite := by
  apply Set.Finite.of_injOn (f := enum) _ enum.injective.injOn (pointFinite x)
  intro n h
  have hp := pos (enum n)
  change x ∈ closure (ball _ _) at h
  rw [closure_ball _ (by positivity)] at h
  exact h

private theorem nested (n : ℕ) : V n ⊆ J n ∧ J n ⊆ W n := by
  have hp := pos (enum n)
  exact ⟨ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)),
    closedBall_subset_ball (by linarith)⟩

private theorem failure :
    ¬ ∀ n, {m | m ≠ n ∧ (J n ∩ J m).Nonempty}.Finite := by
  intro h
  let root : Idx := .inl (0,0)
  let f : ℕ → ℕ := fun k => enum.symm (.inr k)
  have hf : Function.Injective f := fun _ _ e => Sum.inr.inj (enum.symm.injective e)
  apply Set.infinite_univ (α := ℕ)
  apply Set.Finite.of_injOn (f := f) _ hf.injOn (h (enum.symm root))
  intro k _
  constructor
  · intro e
    have he : (Sum.inr k : Idx) = .inl (0,0) := enum.symm.injective e
    cases he
  · refine ⟨center (.inr k), ?_, ?_⟩
    · simp only [J, Equiv.apply_symm_apply, mem_closedBall]
      have hz : center root = 0 := by apply Complex.ext <;> simp [root, center]
      rw [hz, dist_zero_right]
      change ‖(↑(t k) : ℂ)‖ ≤ 3 * (1 : ℝ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (tpos k), t,
        div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · simp only [J, f, Equiv.apply_symm_apply, mem_closedBall, dist_self]
      exact (mul_pos (by norm_num) (pos _)).le

end
end JordanExample

open JordanExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355818_c2.main) := by
  intro h
  apply JordanExample.failure
  refine h ℂ (.inl ⟨inferInstance⟩) V W J ?_ ?_ ?_ ?_ Vcover Wfinite nested ?_ ?_
  · intro n
    exact disk _ (mul_pos (by norm_num) (pos _))
  · intro n
    exact disk _ (mul_pos (by norm_num) (pos _))
  · intro n
    have hp := pos (enum n)
    exact ⟨ball (center (enum n)) (3 * scale (enum n)), disk _ (by positivity),
      (closure_ball _ (by positivity)).symm⟩
  · intro n
    have hp := pos (enum n)
    unfold V W
    rw [closure_ball _ (by positivity)]
    exact closedBall_subset_ball (by linarith)
  · intro x
    obtain ⟨n, hn⟩ := Vcover x
    exact ⟨n, interior_maximal (nested n).1 isOpen_ball hn⟩
  · intro m n hmn
    have hm := pos (enum m)
    have hn := pos (enum n)
    unfold J
    rw [frontier_closedBall _ (by positivity), frontier_closedBall _ (by positivity)]
    exact circles (fun he => hmn (enum.injective (inj he)))
