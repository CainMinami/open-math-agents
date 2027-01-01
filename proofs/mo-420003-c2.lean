import OMAStatements.S_mo_420003_c2

open OMA.S_mo_420003_c2 MvPolynomial

namespace PlaneExample
noncomputable section

/-- 射影平面及其三个标准仿射开集。 -/
def plane : SmoothQP 3 3 where
  eqs := ∅
  homogeneous := by simp
  irreducible := by
    intro p q h
    have hpq : p * q = 0 := MvPolynomial.funext fun x => by
      rw [map_zero]
      exact h x (by simp [cone])
    rcases mul_eq_zero.mp hpq with hp | hq
    · left
      simp [hp]
    · right
      simp [hq]
  f := X
  deg := fun _ => 1
  positive := fun _ => Nat.zero_lt_one
  basic := isHomogeneous_X ℂ
  inhabited := ⟨0, fun _ => 1, by simp [cone]⟩
  smooth := by
    intro i
    refine ⟨0, Fin.elim0, ?_, ?_⟩
    · simp [cone]
    · exact fun _ _ _ => linearIndependent_empty_type

lemma on_plane (i : Fin 3) (x : Vec 3) : chart plane i x ↔ x i ≠ 0 := by
  simp [chart, plane, cone]

/-- 超平面丛的两份直和。在第 i 个开集上用线性形式除以 Xᵢ 表示截面。 -/
def doubleTwist : BundleData plane 2 where
  g := fun i j x => (x j / x i) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  regular := by
    intro i j a b
    by_cases hab : a = b
    · subst b
      refine ⟨1, X j ^ 2, isHomogeneous_X_pow _ _, ?_⟩
      intro x hx
      have hi := (on_plane i x).mp hx.1
      have hj := (on_plane j x).mp hx.2
      simp [plane, Matrix.smul_apply]
      field_simp
    · refine ⟨0, 0, isHomogeneous_zero _ _ _, ?_⟩
      intro x _
      simp [Matrix.smul_apply, hab]
  identity := by
    intro i x hx
    rw [div_self ((on_plane i x).mp hx), one_smul]
  cocycle := by
    intro i j k x hi hj _
    rw [smul_mul_assoc, one_mul, smul_smul]
    rw [show x j / x i * (x k / x j) = x k / x i by
      have := (on_plane j x).mp hj
      have := (on_plane i x).mp hi
      field_simp]

lemma transition (i j : Fin 3) (x : Vec 3) (v : Vec 2) :
    (doubleTwist.g i j x).mulVec v = (x j / x i) • v := by
  change ((x j / x i) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec v = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- 第 i 个坐标截面的倍数可在相应开集的每个纤维上取到任意值。 -/
lemma generated : GloballyGenerated doubleTwist := by
  intro i x hx v
  refine ⟨⟨fun j y a => (y i / y j) * v a, ?_, ?_⟩, ?_⟩
  · intro j a
    refine ⟨1, C (v a) * X i, isHomogeneous_C_mul_X _ _, ?_⟩
    intro y _
    simp [plane]
    ring
  · intro j k y hj hk
    rw [transition]
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    have hj' := (on_plane j y).mp hj
    have hk' := (on_plane k y).mp hk
    field_simp
  · funext a
    simp [div_self ((on_plane i x).mp hx)]

lemma linear_form (q : Poly 3) (hq : q.IsHomogeneous 1) :
    ∃ L : Vec 3 →ₗ[ℂ] ℂ, ∀ x, L x = eval x q := by
  have hm : q ∈ Submodule.span ℂ (Set.range (X : Fin 3 → Poly 3)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hq
  clear hq
  induction hm using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    exact ⟨LinearMap.proj i, fun x => (eval_X i).symm⟩
  | zero => exact ⟨0, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨L, hL⟩ := hp
    obtain ⟨M, hM⟩ := hq
    exact ⟨L + M, by simp [hL, hM]⟩
  | smul c p _ hp =>
    obtain ⟨L, hL⟩ := hp
    exact ⟨c • L, by simp [hL, smul_eval]⟩

lemma degree_one (q : Poly 3) (k : ℕ)
    (h : (X (0 : Fin 3) ^ k * q).IsHomogeneous (1 + k)) : q.IsHomogeneous 1 := by
  intro d hd
  have hc : coeff (Finsupp.single (0 : Fin 3) k + d) (X (0 : Fin 3) ^ k * q) ≠ 0 := by
    rwa [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  have he := h hc
  simp only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at he
  omega

/-- 在两个标准开集的交集上相等的多项式相等。 -/
lemma on_overlap (i j : Fin 3) (p q : Poly 3)
    (h : ∀ x : Vec 3, x i ≠ 0 → x j ≠ 0 → eval x p = eval x q) : p = q := by
  apply mul_left_cancel₀ (mul_ne_zero (X_ne_zero (R := ℂ) i) (X_ne_zero (R := ℂ) j))
  apply MvPolynomial.funext
  intro x
  simp only [map_mul, eval_X]
  by_cases hi : x i = 0
  · simp [hi]
  by_cases hj : x j = 0
  · simp [hj]
  rw [h x hi hj]

/-- 在交集上清除分母。由于 X₀ 和 X₁ 的幂互素，各局部表达式来自同一个一次齐次多项式。 -/
lemma glue_linear (p : Fin 3 → Poly 3) (k : Fin 3 → ℕ)
    (hp : ∀ i, (p i).IsHomogeneous (1 + k i))
    (h : ∀ i j, p i * X j ^ k j = p j * X i ^ k i) :
    ∃ q : Poly 3, q.IsHomogeneous 1 ∧ ∀ i, p i = X i ^ k i * q := by
  have prime : Prime (X (0 : Fin 3) : Poly 3) := X_prime
  have nd : ¬ (X (0 : Fin 3) : Poly 3) ∣ X (1 : Fin 3) ^ k 1 := by
    intro hd
    exact absurd (X_dvd_X.mp (prime.dvd_of_dvd_pow hd)) (by decide)
  have hd : X (0 : Fin 3) ^ k 0 ∣ p 0 * X (1 : Fin 3) ^ k 1 := by
    rw [h 0 1]
    exact dvd_mul_left _ _
  obtain ⟨q, hq⟩ := prime.pow_dvd_of_dvd_mul_right _ nd hd
  refine ⟨q, degree_one q (k 0) (hq ▸ hp 0), ?_⟩
  intro i
  apply mul_right_cancel₀ (pow_ne_zero (k 0) prime.ne_zero)
  rw [h i 0, hq]
  ring


/-- 每个全局截面的每个分量都来自一个线性形式，在第 i 个局部标架下表示为该形式除以 Xᵢ。 -/
lemma classify (s : H0 doubleTwist) (a : Fin 2) :
    ∃ L : Vec 3 →ₗ[ℂ] ℂ, ∀ i x, chart plane i x → L x = x i * s.val i x a := by
  have reg : ∀ i : Fin 3, ∃ (k : ℕ) (p : Poly 3), p.IsHomogeneous k ∧
      ∀ x : Vec 3, x i ≠ 0 → s.val i x a = eval x p / x i ^ k := by
    intro i
    obtain ⟨k, p, hp, he⟩ := s.regular i a
    refine ⟨k, p, ?_, ?_⟩
    · simpa [plane] using hp
    · intro x hi
      simpa [plane] using he x ((on_plane i x).mpr hi)
  choose k p hp he using reg
  let P : Fin 3 → Poly 3 := fun i => X i * p i
  have hP : ∀ i, (P i).IsHomogeneous (1 + k i) := fun i =>
    (isHomogeneous_X ℂ i).mul (hp i)
  have value (i : Fin 3) (x : Vec 3) (hi : x i ≠ 0) :
      eval x (P i) = x i ^ k i * (x i * s.val i x a) := by
    rw [he i x hi]
    simp only [P, map_mul, eval_X]
    field_simp
  have overlap : ∀ i j, P i * X j ^ k j = P j * X i ^ k i := by
    intro i j
    apply on_overlap i j
    intro x hi hj
    have hg := s.glue i j x ((on_plane i x).mpr hi) ((on_plane j x).mpr hj)
    rw [transition] at hg
    have eq : x i * s.val i x a = x j * s.val j x a := by
      rw [hg, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [map_mul (eval x) (P i) _, map_mul (eval x) (P j) _, value i x hi, value j x hj, eq]
    simp only [map_pow, eval_X]
    ring
  obtain ⟨q, hq, hgl⟩ := glue_linear P k hP overlap
  obtain ⟨L, hL⟩ := linear_form q hq
  refine ⟨L, ?_⟩
  intro i x hx
  have hi := (on_plane i x).mp hx
  have hv := value i x hi
  rw [hgl i, map_mul, map_pow, eval_X] at hv
  exact (hL x).trans (mul_left_cancel₀ (pow_ne_zero _ hi) hv)

lemma has_zero (s : H0 doubleTwist) :
    ∃ i x, chart plane i x ∧ s.val i x = 0 := by
  choose L hL using classify s
  let F : Vec 3 →ₗ[ℂ] Vec 2 := LinearMap.pi L
  have hker : LinearMap.ker F ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Vec]
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hFx := LinearMap.mem_ker.mp hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hc := (on_plane i x).mpr hi
  refine ⟨i, x, hc, ?_⟩
  funext a
  have hz : L a x = 0 := congrFun hFx a
  rw [hL a i x hc] at hz
  exact (mul_eq_zero.mp hz).resolve_left hi

lemma wedge_zero (s : Fin 1 → H0 doubleTwist) (i : Fin 3) (x : Vec 3)
    (hz : (s 0).val i x = 0) (v : Vec 2) : wedgeMap s i x v = 0 := by
  rw [wedgeMap, Matrix.det_fin_two]
  change v 0 * (s 0).val i x 1 - v 1 * (s 0).val i x 0 = 0
  simp [hz]

end
end PlaneExample

open PlaneExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420003_c2.main) := by
  intro h
  obtain ⟨s, hs⟩ := h 3 3 1 plane doubleTwist generated
  obtain ⟨i, x, hx, hz⟩ := has_zero (s 0)
  obtain ⟨v, hv⟩ := hs i x hx 1
  exact zero_ne_one ((wedge_zero s i x hz v).symm.trans hv)
