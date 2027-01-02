import OMAStatements.S_mo_366152_c2

open NumberField OMA.S_mo_366152_c2
open scoped nonZeroDivisors

namespace PellComparison

private theorem transport {G H : Type} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (m : ℕ) : Nonempty (torsion G m ≃* torsion H m) := by
  refine ⟨(e.subgroupMap (torsion G m)).trans (MulEquiv.subgroupCongr ?_)⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ^ m = 1 at hx
    change (e x) ^ m = 1
    rw [← map_pow, hx, map_one]
  · intro hy
    change y ^ m = 1 at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change (e.symm y) ^ m = 1
    rw [← map_pow, hy, map_one]

private theorem compareClasses {K : Type} [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) (hu : Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) :
    TorsionAgrees K := by
  let v : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  have hv : Algebra.norm ℚ (v : K) = -1 := hu
  have hunit : toPrincipalIdeal (𝓞 K) K v = 1 := by
    rw [toPrincipalIdeal_eq_iff, Units.val_one, ← FractionalIdeal.spanSingleton_one,
      FractionalIdeal.spanSingleton_eq_spanSingleton]
    refine ⟨u⁻¹, ?_⟩
    rw [Units.smul_def, Algebra.smul_def]
    exact v.inv_val
  have heq : (toPrincipalIdeal (𝓞 K) K).range =
      (positiveNorm K).map (toPrincipalIdeal (𝓞 K) K) := by
    ext I
    constructor
    · rintro ⟨x, rfl⟩
      have hx : Algebra.norm ℚ (x : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr x.ne_zero
      rcases lt_or_gt_of_ne hx with hn | hp
      · refine ⟨x * v, ?_, by rw [map_mul, hunit, mul_one]⟩
        change 0 < Algebra.norm ℚ ((x * v : Kˣ) : K)
        rw [Units.val_mul, map_mul, hv, mul_neg_one]
        exact neg_pos.mpr hn
      · exact ⟨x, hp, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
  intro k _
  exact transport ((ClassGroup.equiv (R := 𝓞 K) K).trans
    (QuotientGroup.quotientMulEquivOfEq heq)) (2 ^ k)

private theorem castPell {F : Type} [Field F] {d : ℕ} {x y : ℤ}
    (h : x ^ 2 - (d : ℤ) * y ^ 2 = -1) : (x : F) ^ 2 - (d : F) * (y : F) ^ 2 = -1 := by
  have hc := congrArg (fun z : ℤ => (z : F)) h
  push_cast at hc
  exact hc

theorem fromPell (d : ℕ) (hd : ¬ IsSquare d) (hp : NegativePell d) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsSqrtField d K ∧ TorsionAgrees K := by
  obtain ⟨x, y, hxy⟩ := hp
  have : Fact (∀ r : ℚ, r ^ 2 ≠ (d : ℚ) + 0 * r) := by
    constructor
    intro r hr
    simp only [zero_mul, add_zero, pow_two] at hr
    exact hd (Rat.isSquare_natCast_iff.mp ⟨r, hr.symm⟩)
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have : NumberField K := NumberField.of_module_finite ℚ K
  let r : K := ⟨0, 1⟩
  have hr : r ^ 2 = (d : K) := by
    ext <;> simp [r, K, pow_two]
  refine ⟨K, inferInstance, inferInstance, ⟨QuadraticAlgebra.finrank_eq_two _ _, r, hr⟩, ?_⟩
  have hir : IsIntegral ℤ r :=
    IsIntegral.of_pow (n := 2) (by decide) (by rw [hr]; exact isIntegral_natCast d)
  let a : 𝓞 K := ⟨(x : K) + y * r,
    (isIntegral_intCast x).add ((isIntegral_intCast y).mul hir)⟩
  let b : 𝓞 K := ⟨(y : K) * r - x,
    ((isIntegral_intCast y).mul hir).sub (isIntegral_intCast x)⟩
  have hab : a * b = 1 := by
    have h : (x : K) ^ 2 - (d : K) * (y : K) ^ 2 = -1 := castPell hxy
    apply RingOfIntegers.ext
    change ((x : K) + y * r) * (y * r - x) = 1
    linear_combination (y : K) ^ 2 * hr - h
  refine compareClasses (K := K) ⟨a, b, hab, (mul_comm _ _).trans hab⟩ ?_
  have hn : ∀ z : K, Algebra.norm ℚ z = QuadraticAlgebra.norm z :=
    fun z => QuadraticAlgebra.det_toLinearMap_eq_norm z
  change Algebra.norm ℚ ((x : K) + y * r) = -1
  rw [hn, QuadraticAlgebra.norm_def]
  have h : (x : ℚ) ^ 2 - (d : ℚ) * (y : ℚ) ^ 2 = -1 := by exact_mod_cast hxy
  simp [r, K]
  linarith

private theorem period_one {d : ℕ} {a : ℝ}
    (h : nextQuot (Real.sqrt d) = a) (ha : nextQuot a = a) : HasPeriod d 1 := by
  refine ⟨⟨by decide, 1, ?_⟩, fun q hq => hq.1⟩
  rintro (_ | i) hi
  · omega
  change ⌊nextQuot^[i.succ.succ] (Real.sqrt d)⌋ = ⌊nextQuot^[i.succ] (Real.sqrt d)⌋
  rw [Function.iterate_succ_apply nextQuot i.succ, Function.iterate_succ_apply nextQuot i (Real.sqrt d),
    h, Function.iterate_fixed ha, Function.iterate_fixed ha]

private theorem period_two {d : ℕ} {a b : ℝ}
    (h : nextQuot (Real.sqrt d) = a) (ha : nextQuot a = b) (hb : nextQuot b = a)
    (hne : ⌊a⌋ ≠ ⌊b⌋) : HasPeriod d 2 := by
  have tail (i : ℕ) : nextQuot^[i.succ] (Real.sqrt d) = a ∨
      nextQuot^[i.succ] (Real.sqrt d) = b := by
    induction i with
    | zero => exact Or.inl h
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | e
      · right; rw [e, ha]
      · left; rw [e, hb]
  constructor
  · refine ⟨by decide, 1, ?_⟩
    rintro (_ | i) hi
    · omega
    unfold digit
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases tail i with e | e
    · rw [e, ha, hb]
    · rw [e, hb, ha]
  · rintro q ⟨hq, N, hN⟩
    by_contra! hlt
    have : q = 1 := by omega
    subst q
    have he := hN (N + 1) (by omega)
    unfold digit at he
    rw [Function.iterate_succ_apply'] at he
    rcases tail N with e | e
    · rw [e, ha] at he
      exact hne he.symm
    · rw [e, hb] at he
      exact hne he

private theorem periods (n : ℕ) (hn : 0 < n) :
    HasPeriod (n ^ 2 + 1) 1 ∧ HasPeriod (4 * (n ^ 2 + 1)) 2 := by
  let s := Real.sqrt (↑(n ^ 2 + 1 : ℕ))
  have hsq : s ^ 2 = (n : ℝ) ^ 2 + 1 := by
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlo : (n : ℝ) < s := by nlinarith
  have hhi : s < (n : ℝ) + 1 / 2 := by nlinarith
  have hdouble : Real.sqrt (↑(4 * (n ^ 2 + 1) : ℕ)) = 2 * s := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    norm_num [s]
  have f₀ : ⌊s⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have f₁ : ⌊s + n⌋ = 2 * (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have f₂ : ⌊2 * s⌋ = 2 * (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have f₃ : ⌊(s + n) / 2⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have f₄ : ⌊2 * (s + n)⌋ = 4 * (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  constructor
  · apply period_one (a := s + n)
    · change nextQuot s = _
      rw [nextQuot, f₀]
      push_cast
      apply inv_eq_of_mul_eq_one_right
      nlinarith
    · rw [nextQuot, f₁]
      push_cast
      apply inv_eq_of_mul_eq_one_right
      nlinarith
  · apply period_two (a := (s + n) / 2) (b := 2 * (s + n))
    · rw [hdouble, nextQuot, f₂]
      push_cast
      apply inv_eq_of_mul_eq_one_right
      nlinarith
    · rw [nextQuot, f₃]
      push_cast
      apply inv_eq_of_mul_eq_one_right
      nlinarith
    · rw [nextQuot, f₄]
      push_cast
      apply inv_eq_of_mul_eq_one_right
      nlinarith
    · rw [f₃, f₄]
      omega

private theorem nonsquare_between (d n : ℕ) (h : n ^ 2 < d) (h' : d < (n + 1) ^ 2) :
    ¬ IsSquare d := by
  rintro ⟨m, rfl⟩
  rcases le_or_gt m n with hmn | hmn
  · nlinarith
  · have : n + 1 ≤ m := hmn
    nlinarith

private theorem noPell (d : ℕ) : ¬ NegativePell (4 * d) := by
  rintro ⟨x, y, he⟩
  have hm := congrArg (fun z : ℤ => (z : ZMod 4)) he
  have hx : (x : ZMod 4) ^ 2 = -1 := by
    simpa [show (4 : ZMod 4) = 0 by decide] using hm
  exact (by decide : ∀ t : ZMod 4, t ^ 2 ≠ -1) _ hx

end PellComparison

open PellComparison

theorem OMA.solution : type_of% @OMA.S_mo_366152_c2.main := by
  constructor
  · intro d _ hd hp
    exact fromPell d hd hp
  intro n hn
  let d := n ^ 2 + 1
  have hd : ¬ IsSquare d := nonsquare_between d n (by unfold d; omega) (by unfold d; nlinarith)
  have hd' : ¬ IsSquare (4 * d) :=
    nonsquare_between _ (2 * n) (by unfold d; nlinarith) (by unfold d; nlinarith)
  have hp : NegativePell d := by
    refine ⟨n, 1, ?_⟩
    unfold d
    push_cast
    ring
  obtain ⟨p, p'⟩ := periods n hn
  obtain ⟨K, hK, hN, hroot, ht⟩ := fromPell d hd hp
  refine ⟨hd, hd', p, p', hp, noPell d, K, hK, hN, hroot, ?_, ht⟩
  obtain ⟨hdeg, r, hr⟩ := hroot
  refine ⟨hdeg, 2 * r, ?_⟩
  change (2 * r) ^ 2 = ((4 * d : ℕ) : K)
  rw [mul_pow, hr, Nat.cast_mul]
  norm_num
