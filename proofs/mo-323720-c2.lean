import OMAStatements.S_mo_323720_c2

open MvPolynomial OMA.S_mo_323720_c2

noncomputable section

private def F : Bivariate := 1 + C 2 * X 0 + C 2 * X 1

private lemma ct : constantCoeff F = 1 := by simp [F]

private lemma supportF (m : Fin 2 →₀ ℕ) :
    m ∈ F.support ↔ m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
  rw [mem_support_iff]
  simp only [F, coeff_add, coeff_one, coeff_C_mul, coeff_X]
  split_ifs <;> simp_all; grind

private lemma posDeg (i : Fin 2) : 1 ≤ F.degreeOf i := by
  have h : Finsupp.single i 1 ∈ F.support := by
    rw [supportF]
    fin_cases i <;> simp
  simpa using le_degreeOf_of_mem_support i h

private lemma deg : F.totalDegree = 1 := by
  refine le_antisymm ?_ ((posDeg 0).trans (degreeOf_le_totalDegree F 0))
  unfold F
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · simp
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private lemma rev : constantCoeff (reversal F) = 0 := by
  unfold reversal
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [constantCoeff_monomial, if_neg]
  obtain ⟨i, hi⟩ : ∃ i, m i = 0 := by
    rcases (supportF m).mp hm with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  intro h
  have e := DFunLike.congr_fun h i
  simp [hi] at e
  exact (Nat.ne_of_gt (posDeg i)) e

private lemma irr : Irreducible F := by
  have hn : F ≠ 0 := fun h => by simpa [h] using ct
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hu
    have gn : g ≠ 0 := fun h => by simp [h] at hg
    have e := totalDegree_mul_of_isDomain hn gn
    simp [hg, deg] at e
    omega
  · intro a b h
    have hn' : a * b ≠ 0 := h ▸ hn
    have e := totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')
    rw [← h, deg] at e
    have u : IsUnit (constantCoeff a * constantCoeff b) := by
      rw [← map_mul, ← h, ct]
      exact isUnit_one
    rcases show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega with ha | hb
    · left
      rw [totalDegree_eq_zero_iff_eq_C.mp ha]
      exact (isUnit_of_mul_isUnit_left u).map C
    · right
      rw [totalDegree_eq_zero_iff_eq_C.mp hb]
      exact (isUnit_of_mul_isUnit_right u).map C

private def pt (t : ℝ) : ℂ × ℂ := (⟨-1/4, t⟩, ⟨-1/4, -t⟩)

private lemma unitEq (z : ℂ) : ‖z‖ = 1 ↔ z.re * z.re + z.im * z.im = 1 := by
  rw [← Complex.normSq_apply, ← Complex.sq_norm]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg z]

private lemma torus (x y : ℂ) : (x,y) ∈ toricPoints F ↔
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ 1 + 2 * x + 2 * y = 0 := by
  simp [toricPoints, F, eval₂_add, eval₂_mul]

private lemma onCurve (t : ℝ) (h : t ^ 2 = 15/16) : pt t ∈ toricPoints F := by
  unfold pt
  rw [torus, unitEq, unitEq]
  refine ⟨by dsimp; nlinarith, by dsimp; nlinarith, ?_⟩
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

private lemma allPoints (t : ℝ) (ht : t ^ 2 = 15/16) :
    toricPoints F = {pt t, pt (-t)} := by
  ext ⟨x,y⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [torus, unitEq, unitEq] at h
    obtain ⟨hx, hy, he⟩ := h
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    norm_num [Complex.mul_re, Complex.mul_im] at hr hi
    have yr : y.re = -1/2 - x.re := by linarith
    have yi : y.im = -x.im := by linarith
    rw [yr, yi] at hy
    have xr : x.re = -1/4 := by nlinarith
    rw [xr] at hx yr
    have e : x.im = t ∨ x.im = -t := by
      apply eq_or_eq_neg_of_sq_eq_sq
      nlinarith
    rcases e with e | e
    · left
      exact Prod.ext (Complex.ext xr e) (Complex.ext (by dsimp [pt]; linarith) (by rw [yi,e]; rfl))
    · right
      exact Prod.ext (Complex.ext xr e) (Complex.ext (by dsimp [pt]; linarith) (by rw [yi,e]; rfl))
  · rintro (h | h) <;> rw [h]
    · exact onCurve t ht
    · exact onCurve (-t) (by rw [neg_sq, ht])

private lemma integralRoot {z : ℂ} (h : ∃ n : ℕ, 0 < n ∧ z ^ n = 1) :
    IsIntegral ℤ z := by
  obtain ⟨n, hn, he⟩ := h
  exact IsIntegral.of_pow hn (by rw [he]; exact isIntegral_one)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323720_c2.main) := by
  intro claim
  let t : ℝ := Real.sqrt (15/16)
  have ht : t ^ 2 = 15/16 := Real.sq_sqrt (by norm_num)
  have ne : pt t ≠ pt (-t) := by
    intro h
    have e : t = -t := congrArg (fun z : ℂ × ℂ => z.1.im) h
    nlinarith
  have nr : reversal F ≠ F ∧ reversal F ≠ -F := by
    constructor <;> intro h <;> have e := rev <;> simp [h, ct] at e
  have count : (toricPoints F).ncard = 2 * F.totalDegree ^ 2 := by
    rw [allPoints t ht, Set.ncard_pair ne, deg]
    norm_num
  have roots := claim F irr (by rw [deg]; decide) nr count
  have a := integralRoot (roots _ (onCurve t ht)).1
  have b := integralRoot (roots _ (onCurve (-t) (by rw [neg_sq, ht]))).1
  have eq : (pt t).1 + (pt (-t)).1 = algebraMap ℚ ℂ (-1/2) := by
    apply Complex.ext <;> norm_num [pt]
  have hab := a.add b
  rw [eq] at hab
  have rat := IsIntegral.tower_bot (algebraMap ℚ ℂ).injective hab
  obtain ⟨k, hk⟩ := (isIntegrallyClosed_iff ℚ).mp (inferInstance : IsIntegrallyClosed ℤ) rat
  have hk' : (k : ℚ) * 2 = -1 := by rw [← eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)]; exact hk
  have : k * 2 = -1 := by exact_mod_cast hk'
  omega

end
