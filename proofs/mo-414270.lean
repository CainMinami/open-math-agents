import OMAStatements.S_mo_414270

namespace OMA.S_mo_414270_Proof

open OMA.S_mo_414270 Filter Topology

/-! ### Helper lemmas on real powers and norms -/

private lemma circle_norm_one (lam : Circle) : ‖lam.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp lam.2

private lemma circle_ne_zero (lam : Circle) : lam.1 ≠ 0 := by
  intro h0
  have h1 := circle_norm_one lam
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma norm_pow_rpow_two_div (n : ℕ) (z : ℂ) :
    ‖z ^ (n + 1)‖ ^ ((2 : ℝ) / (n + 1 : ℝ)) = ‖z‖ ^ 2 := by
  rw [norm_pow, ← Real.rpow_natCast ‖z‖ (n + 1), ← Real.rpow_mul (norm_nonneg z)]
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hexp : ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) / ((n : ℝ) + 1)) = 2 := by
    push_cast
    field_simp
  rw [hexp, Real.rpow_two]

/-! ### Part 1: Quotient `B / C_{n+1}` -/

private lemma part1_quotient (n : ℕ) :
    invariantMap n '' unitBallC2 = quotientBallAn n ∧
    (∀ z w : ℂ × ℂ, invariantMap n z = invariantMap n w ↔
      ∃ ζ : ℂ, ζ ^ (n + 1) = 1 ∧ w = cyclicSU2Action ζ z) ∧
    (∀ (lam : Circle) (z : ℂ × ℂ),
      invariantMap n (lam.1 * z.1, lam.1 * z.2) = circleActQuot n lam (invariantMap n z)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨u, v, w⟩
    constructor
    · rintro ⟨⟨z₁, z₂⟩, hz, hmap⟩
      have hu : u = z₁ ^ (n + 1) := (congrArg Prod.fst hmap).symm
      have hv : v = z₂ ^ (n + 1) := (congrArg (fun p => p.2.1) hmap).symm
      have hw : w = z₁ * z₂ := (congrArg (fun p => p.2.2) hmap).symm
      rw [hu, hv, hw]
      refine ⟨(mul_pow z₁ z₂ (n + 1)).symm, ?_⟩
      rw [norm_pow_rpow_two_div, norm_pow_rpow_two_div]
      exact hz
    · rintro ⟨huv, hnorm⟩
      by_cases hu0 : u = 0
      · subst hu0
        have hw0 : w = 0 := by
          have : w ^ (n + 1) = 0 := by simpa using huv.symm
          exact eq_zero_of_pow_eq_zero this
        subst hw0
        obtain ⟨z₂, hz₂⟩ := IsAlgClosed.exists_pow_nat_eq v (Nat.succ_pos n)
        refine ⟨(0, z₂), ?_, ?_⟩
        · dsimp [unitBallC2]
          rw [← hz₂, norm_pow_rpow_two_div, norm_zero, Real.zero_rpow (by positivity), zero_add] at hnorm
          simpa using hnorm
        · dsimp [invariantMap]
          rw [zero_pow (Nat.succ_ne_zero n), hz₂, zero_mul]
      · obtain ⟨z₁, hz₁⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.succ_pos n)
        have hz₁0 : z₁ ≠ 0 := by
          intro h0; rw [h0, zero_pow (Nat.succ_ne_zero n)] at hz₁; exact hu0 hz₁.symm
        let z₂ : ℂ := w / z₁
        have hz₂ : z₂ ^ (n + 1) = v := by
          dsimp [z₂]
          rw [div_pow, hz₁, ← huv, mul_div_cancel_left₀ v hu0]
        have hz12 : z₁ * z₂ = w := mul_div_cancel₀ w hz₁0
        refine ⟨(z₁, z₂), ?_, ?_⟩
        · dsimp [unitBallC2]
          rw [← hz₁, ← hz₂, norm_pow_rpow_two_div, norm_pow_rpow_two_div] at hnorm
          exact hnorm
        · dsimp [invariantMap]
          rw [hz₁, hz₂, hz12]
  · intro ⟨z₁, z₂⟩ ⟨w₁, w₂⟩
    constructor
    · intro h
      have h1 : z₁ ^ (n + 1) = w₁ ^ (n + 1) := congrArg Prod.fst h
      have h2 : z₂ ^ (n + 1) = w₂ ^ (n + 1) := congrArg (fun p => p.2.1) h
      have h12 : z₁ * z₂ = w₁ * w₂ := congrArg (fun p => p.2.2) h
      by_cases hz₁ : z₁ = 0
      · subst hz₁
        have hw₁ : w₁ = 0 := by simpa [zero_pow (Nat.succ_ne_zero n)] using h1.symm
        subst hw₁
        by_cases hz₂ : z₂ = 0
        · subst hz₂
          have hw₂ : w₂ = 0 := by simpa [zero_pow (Nat.succ_ne_zero n)] using h2.symm
          subst hw₂
          exact ⟨1, one_pow _, by simp [cyclicSU2Action]⟩
        · refine ⟨z₂ / w₂, ?_, ?_⟩
          · have hw₂ : w₂ ≠ 0 := by
              intro h0; rw [h0, zero_pow (Nat.succ_ne_zero n)] at h2; exact hz₂ (eq_zero_of_pow_eq_zero h2)
            rw [div_pow, h2, div_self (pow_ne_zero _ hw₂)]
          · have hw₂ : w₂ ≠ 0 := by
              intro h0; rw [h0, zero_pow (Nat.succ_ne_zero n)] at h2; exact hz₂ (eq_zero_of_pow_eq_zero h2)
            simp [cyclicSU2Action, inv_div, div_mul_cancel₀ _ hz₂]
      · refine ⟨w₁ / z₁, ?_, ?_⟩
        · rw [div_pow, ← h1, div_self (pow_ne_zero _ hz₁)]
        · have hw₁ : w₁ ≠ 0 := by
            intro h0; rw [h0, zero_pow (Nat.succ_ne_zero n)] at h1; exact hz₁ (eq_zero_of_pow_eq_zero h1)
          have hw₂ : w₂ = (w₁ / z₁)⁻¹ * z₂ := by
            rw [inv_div]
            apply mul_left_cancel₀ hw₁
            rw [← h12]
            field_simp [hw₁, hz₁]
          simp [cyclicSU2Action, div_mul_cancel₀ _ hz₁, hw₂]
    · rintro ⟨ζ, hζ, hw⟩
      have hζ0 : ζ ≠ 0 := by
        intro h0; rw [h0, zero_pow (Nat.succ_ne_zero n)] at hζ; exact zero_ne_one hζ
      rw [hw]
      dsimp [invariantMap, cyclicSU2Action]
      rw [mul_pow, mul_pow, inv_pow, hζ, inv_one, one_mul, one_mul]
      congr 2
      field_simp [hζ0]
  · intro lam ⟨z₁, z₂⟩
    dsimp [invariantMap, circleActQuot]
    rw [mul_pow, mul_pow]
    congr 2
    ring

/-! ### Part 2: Minimal resolution `r : ResSpace n → ℂ³` -/

private lemma resMap_continuous (n : ℕ) : Continuous (resMap n) := by
  apply continuous_quot_lift
  rw [continuous_prod_of_discrete_left]
  intro k
  dsimp [chartRes, chartU, chartV, chartW]
  exact ((continuous_fst.pow _).mul (continuous_snd.pow _)).prodMk
    (((continuous_fst.pow _).mul (continuous_snd.pow _)).prodMk (continuous_fst.mul continuous_snd))

private lemma resMap_circle_equiv (n : ℕ) (lam : Circle) (x : ResSpace n) :
    resMap n (resCircleAct n lam x) = circleActQuot n lam (resMap n x) := by
  induction x using Quot.ind with | _ p =>
  let z : ℂ := lam.1
  have hlam0 : z ≠ 0 := circle_ne_zero lam
  have hzpow_pow : ∀ (e : ℤ) (m : ℕ), (z ^ e) ^ m = z ^ (e * (m : ℤ)) := fun e m => by
    rw [← zpow_natCast (z ^ e), ← zpow_mul]
  dsimp [resMap, resCircleAct, chartRes, chartU, chartV, chartW, chartCircleAct, circleActQuot]
  have hU : (z ^ ((n : ℤ) + 1 - 2 * p.1.val) * p.2.1) ^ (p.1.val + 1) *
      (z ^ (2 * (p.1.val : ℤ) + 1 - n) * p.2.2) ^ p.1.val =
      z ^ (n + 1) * (p.2.1 ^ (p.1.val + 1) * p.2.2 ^ p.1.val) := by
    rw [mul_pow, mul_pow, hzpow_pow, hzpow_pow]
    have h1 : z ^ (((n : ℤ) + 1 - 2 * p.1.val) * (p.1.val + 1 : ℕ)) *
        z ^ ((2 * (p.1.val : ℤ) + 1 - n) * (p.1.val : ℕ)) = z ^ (n + 1) := by
      rw [← zpow_add₀ hlam0, ← zpow_natCast z (n + 1)]; congr 1; push_cast; ring
    calc _ = (z ^ (((n : ℤ) + 1 - 2 * p.1.val) * (p.1.val + 1 : ℕ)) *
          z ^ ((2 * (p.1.val : ℤ) + 1 - n) * (p.1.val : ℕ))) *
          (p.2.1 ^ (p.1.val + 1) * p.2.2 ^ p.1.val) := by ring
      _ = _ := by rw [h1]
  have hV : (z ^ ((n : ℤ) + 1 - 2 * p.1.val) * p.2.1) ^ (n - p.1.val) *
      (z ^ (2 * (p.1.val : ℤ) + 1 - n) * p.2.2) ^ (n + 1 - p.1.val) =
      z ^ (n + 1) * (p.2.1 ^ (n - p.1.val) * p.2.2 ^ (n + 1 - p.1.val)) := by
    rw [mul_pow, mul_pow, hzpow_pow, hzpow_pow]
    have hkn : p.1.val ≤ n := Nat.le_of_lt_succ p.1.isLt
    have h1 : z ^ (((n : ℤ) + 1 - 2 * p.1.val) * (n - p.1.val : ℕ)) *
        z ^ ((2 * (p.1.val : ℤ) + 1 - n) * (n + 1 - p.1.val : ℕ)) = z ^ (n + 1) := by
      rw [← zpow_add₀ hlam0, ← zpow_natCast z (n + 1)]
      congr 1
      have ha : ((n - p.1.val : ℕ) : ℤ) = (n : ℤ) - p.1.val := Nat.cast_sub hkn
      have hb : ((n + 1 - p.1.val : ℕ) : ℤ) = (n : ℤ) + 1 - p.1.val :=
        Nat.cast_sub (by omega)
      rw [ha, hb]
      push_cast
      ring
    calc _ = (z ^ (((n : ℤ) + 1 - 2 * p.1.val) * (n - p.1.val : ℕ)) *
          z ^ ((2 * (p.1.val : ℤ) + 1 - n) * (n + 1 - p.1.val : ℕ))) *
          (p.2.1 ^ (n - p.1.val) * p.2.2 ^ (n + 1 - p.1.val)) := by ring
      _ = _ := by rw [h1]
  have hW : (z ^ ((n : ℤ) + 1 - 2 * p.1.val) * p.2.1) *
      (z ^ (2 * (p.1.val : ℤ) + 1 - n) * p.2.2) =
      z ^ 2 * (p.2.1 * p.2.2) := by
    have h1 : z ^ ((n : ℤ) + 1 - 2 * p.1.val) *
        z ^ (2 * (p.1.val : ℤ) + 1 - n) = z ^ 2 := by
      rw [← zpow_add₀ hlam0, ← zpow_natCast z 2]; congr 1; ring
    calc _ = (z ^ ((n : ℤ) + 1 - 2 * p.1.val) *
          z ^ (2 * (p.1.val : ℤ) + 1 - n)) * (p.2.1 * p.2.2) := by ring
      _ = z ^ 2 * (p.2.1 * p.2.2) := by rw [h1]
  exact Prod.ext hU (Prod.ext hV hW)

private lemma resMap_image_resBall (n : ℕ) :
    resMap n '' resBall n = quotientBallAn n := by
  ext ⟨u, v, w⟩
  constructor
  · rintro ⟨x, hx, hEq⟩
    rw [← hEq]
    exact hx
  · intro hp
    rcases hp with ⟨huv, hnorm⟩
    dsimp only at huv hnorm
    by_cases hu0 : u = 0
    · subst hu0
      have hw0 : w = 0 := by simpa using huv.symm
      subst hw0
      let p : ChartSpace n := (⟨n, Nat.lt_succ_self n⟩, 0, v)
      have hres : resMap n (Quot.mk (AnRel n) p) = (0, v, 0) := by
        dsimp [resMap, chartRes, chartU, chartV, chartW, p]
        simp [zero_pow (Nat.succ_ne_zero n)]
      refine ⟨Quot.mk (AnRel n) p, ?_, hres⟩
      change resMap n (Quot.mk (AnRel n) p) ∈ quotientBallAn n
      rw [hres]
      exact ⟨huv, hnorm⟩
    · let p : ChartSpace n := (⟨0, Nat.succ_pos n⟩, u, w / u)
      have hres : resMap n (Quot.mk (AnRel n) p) = (u, v, w) := by
        dsimp [resMap, chartRes, chartU, chartV, chartW, p]
        refine Prod.ext (by simp) (Prod.ext ?_ (mul_div_cancel₀ w hu0))
        dsimp only
        rw [div_pow, ← huv]
        have hpow : u ^ (n + 1) = u ^ n * u := pow_succ u n
        rw [hpow]
        field_simp [hu0]
      refine ⟨Quot.mk (AnRel n) p, ?_, hres⟩
      change resMap n (Quot.mk (AnRel n) p) ∈ quotientBallAn n
      rw [hres]
      exact ⟨huv, hnorm⟩

private lemma resMap_injOn_outside (n : ℕ) :
    Set.InjOn (resMap n) (resBall n \ exceptionalDivisor n) := by
  intro x hx y hy hxy
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  have hne : chartRes n p ≠ (0, 0, 0) := hx.2
  have hu : chartU n p = chartU n q := congrArg Prod.fst hxy
  have hv : chartV n p = chartV n q := congrArg (fun r => r.2.1) hxy
  have hw : chartW n p = chartW n q := congrArg (fun r => r.2.2) hxy
  apply Quot.sound
  by_cases hw0 : chartW n p = 0
  · have hpxy : p.2.1 = 0 ∨ p.2.2 = 0 := mul_eq_zero.mp hw0
    have hqxy : q.2.1 = 0 ∨ q.2.2 = 0 := mul_eq_zero.mp (hw.symm.trans hw0)
    by_cases hu0 : chartU n p = 0
    · have hv0 : chartV n p ≠ 0 := by
        intro hv0; exact hne (Prod.ext hu0 (Prod.ext hv0 hw0))
      have hvq0 : chartV n q ≠ 0 := by rwa [← hv]
      have hpn : p.1.val = n := by
        by_contra hlt
        have hpos : n - p.1.val ≠ 0 := by omega
        have hpos2 : n + 1 - p.1.val ≠ 0 := by omega
        rcases hpxy with h1 | h2
        · exact hv0 (by dsimp [chartV]; rw [h1, zero_pow hpos, zero_mul])
        · exact hv0 (by dsimp [chartV]; rw [h2, zero_pow hpos2, mul_zero])
      have hqn : q.1.val = n := by
        by_contra hlt
        have hpos : n - q.1.val ≠ 0 := by omega
        have hpos2 : n + 1 - q.1.val ≠ 0 := by omega
        rcases hqxy with h1 | h2
        · exact hvq0 (by dsimp [chartV]; rw [h1, zero_pow hpos, zero_mul])
        · exact hvq0 (by dsimp [chartV]; rw [h2, zero_pow hpos2, mul_zero])
      have hpy0 : p.2.2 ≠ 0 := by
        intro h0; exact hv0 (by dsimp [chartV]; rw [hpn, h0]; simp)
      have hqy0 : q.2.2 ≠ 0 := by
        intro h0; exact hvq0 (by dsimp [chartV]; rw [hqn, h0]; simp)
      have hpx0 : p.2.1 = 0 := hpxy.resolve_right hpy0
      have hqx0 : q.2.1 = 0 := hqxy.resolve_right hqy0
      have hpyq : p.2.2 = q.2.2 := by
        dsimp [chartV] at hv
        rw [hpn, hqn, Nat.sub_self, show n + 1 - n = 1 by omega] at hv
        simpa using hv
      left
      exact ⟨Fin.ext (hpn.trans hqn.symm), Prod.ext (hpx0.trans hqx0.symm) hpyq⟩
    · have huq0 : chartU n q ≠ 0 := by rwa [← hu]
      have hp0 : p.1.val = 0 := by
        by_contra hpos
        rcases hpxy with h1 | h2
        · exact hu0 (by dsimp [chartU]; rw [h1, zero_pow (Nat.succ_ne_zero _), zero_mul])
        · exact hu0 (by dsimp [chartU]; rw [h2, zero_pow hpos, mul_zero])
      have hq0 : q.1.val = 0 := by
        by_contra hpos
        rcases hqxy with h1 | h2
        · exact huq0 (by dsimp [chartU]; rw [h1, zero_pow (Nat.succ_ne_zero _), zero_mul])
        · exact huq0 (by dsimp [chartU]; rw [h2, zero_pow hpos, mul_zero])
      have hpx0 : p.2.1 ≠ 0 := by
        intro h0; exact hu0 (by dsimp [chartU]; rw [hp0, h0]; simp)
      have hqx0 : q.2.1 ≠ 0 := by
        intro h0; exact huq0 (by dsimp [chartU]; rw [hq0, h0]; simp)
      have hpy0 : p.2.2 = 0 := hpxy.resolve_left hpx0
      have hqy0 : q.2.2 = 0 := hqxy.resolve_left hqx0
      have hpxq : p.2.1 = q.2.1 := by
        dsimp [chartU] at hu
        rw [hp0, hq0] at hu
        simpa using hu
      left
      exact ⟨Fin.ext (hp0.trans hq0.symm), Prod.ext hpxq (hpy0.trans hqy0.symm)⟩
  · have hpx : p.2.1 ≠ 0 := left_ne_zero_of_mul hw0
    have hpy : p.2.2 ≠ 0 := right_ne_zero_of_mul hw0
    have hwq0 : chartW n q ≠ 0 := by rwa [← hw]
    have hqx : q.2.1 ≠ 0 := left_ne_zero_of_mul hwq0
    have hqy : q.2.2 ≠ 0 := right_ne_zero_of_mul hwq0
    right; right; right
    exact ⟨hpx, hpy, hqx, hqy, hu, hw⟩

private lemma exceptionalDivisor_eq_unionZeroSections {n : ℕ} (hn : 1 ≤ n) :
    exceptionalDivisor n = unionZeroSections n := by
  ext x
  induction x using Quot.ind with | _ p =>
  constructor
  · intro hx
    have hu : chartU n p = 0 := congrArg Prod.fst hx
    have hv : chartV n p = 0 := congrArg (fun r => r.2.1) hx
    have hw : chartW n p = 0 := congrArg (fun r => r.2.2) hx
    rcases mul_eq_zero.mp hw with hpx | hpy
    · by_cases hkn : p.1.val < n
      · refine Set.mem_iUnion.mpr ⟨⟨p.1.val, hkn⟩, Or.inl ⟨p.2.2, ?_⟩⟩
        congr 1
        cases p with | mk k xy => cases xy; dsimp at hpx ⊢; subst hpx; rfl
      · have hkeq : p.1.val = n := by omega
        have hpy0 : p.2.2 = 0 := by
          dsimp [chartV] at hv
          rw [hkeq, Nat.sub_self, show n + 1 - n = 1 by omega] at hv
          simpa using hv
        refine Set.mem_iUnion.mpr ⟨⟨n - 1, by omega⟩, Or.inr ⟨0, ?_⟩⟩
        congr 1
        cases p with | mk k xy =>
        cases xy; dsimp at hpx hpy0 hkeq ⊢
        subst hpx; subst hpy0
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · by_cases hk0 : 0 < p.1.val
      · refine Set.mem_iUnion.mpr ⟨⟨p.1.val - 1, by omega⟩, Or.inr ⟨p.2.1, ?_⟩⟩
        congr 1
        cases p with | mk k xy =>
        cases xy; dsimp at hpy hk0 ⊢
        subst hpy
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · have hkeq : p.1.val = 0 := by omega
        have hpx0 : p.2.1 = 0 := by
          dsimp [chartU] at hu
          rw [hkeq] at hu
          simpa using hu
        refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, Or.inl ⟨0, ?_⟩⟩
        congr 1
        cases p with | mk k xy =>
        cases xy; dsimp at hpx0 hpy hkeq ⊢
        subst hpx0; subst hpy
        exact Prod.ext (Fin.ext hkeq) rfl
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    rcases hi with ⟨y, hxeq⟩ | ⟨w, hxeq⟩
    · change resMap n (Quot.mk (AnRel n) p) = (0, 0, 0)
      rw [hxeq]
      dsimp [resMap, chartRes, chartU, chartV, chartW]
      have hpos : n - i.val ≠ 0 := by omega
      simp [zero_pow (Nat.succ_ne_zero _), zero_pow hpos]
    · change resMap n (Quot.mk (AnRel n) p) = (0, 0, 0)
      rw [hxeq]
      dsimp [resMap, chartRes, chartU, chartV, chartW]
      have hpos : n - i.val ≠ 0 := by omega
      have hpos2 : n + 1 - (i.val + 1) = n - i.val := by omega
      rw [hpos2]
      simp [zero_pow (Nat.succ_ne_zero _), zero_pow hpos]

/-! ### Part 3: Norms `s, t`, plumbing characterization `N = { max s t ≤ 1 }`, and `S¹`-invariance -/

private noncomputable def sNorm (n : ℕ) (p : ChartSpace n) : ℝ :=
  ‖chartU n p‖ ^ ((2 : ℝ) / (n + 1 : ℝ))

private noncomputable def tNorm (n : ℕ) (p : ChartSpace n) : ℝ :=
  ‖chartV n p‖ ^ ((2 : ℝ) / (n + 1 : ℝ))

private lemma sNorm_nonneg (n : ℕ) (p : ChartSpace n) : 0 ≤ sNorm n p :=
  Real.rpow_nonneg (norm_nonneg _) _

private lemma tNorm_nonneg (n : ℕ) (p : ChartSpace n) : 0 ≤ tNorm n p :=
  Real.rpow_nonneg (norm_nonneg _) _

private lemma sNorm_eq_of_rel {n : ℕ} {p q : ChartSpace n} (h : AnRel n p q) :
    sNorm n p = sNorm n q := by
  have hres : resMap n (Quot.mk (AnRel n) p) = resMap n (Quot.mk (AnRel n) q) :=
    congrArg (resMap n) (Quot.sound h)
  have hu : chartU n p = chartU n q := congrArg Prod.fst hres
  simp [sNorm, hu]

private lemma tNorm_eq_of_rel {n : ℕ} {p q : ChartSpace n} (h : AnRel n p q) :
    tNorm n p = tNorm n q := by
  have hres : resMap n (Quot.mk (AnRel n) p) = resMap n (Quot.mk (AnRel n) q) :=
    congrArg (resMap n) (Quot.sound h)
  have hv : chartV n p = chartV n q := congrArg (fun r => r.2.1) hres
  simp [tNorm, hv]

private lemma plumbing_iff_max_le_one {n : ℕ} (hn : 1 ≤ n) (p : ChartSpace n) :
    Quot.mk (AnRel n) p ∈ plumbing n ↔ max (sNorm n p) (tNorm n p) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < (2 : ℝ) / (n + 1 : ℝ) := div_pos zero_lt_two hm_pos
  have hrpow_le_one : ∀ r : ℝ, 0 ≤ r → (r ^ ((2 : ℝ) / (n + 1 : ℝ)) ≤ 1 ↔ r ≤ 1) := by
    intro r hr
    constructor
    · intro h
      by_contra hgt
      push Not at hgt
      have : (1 : ℝ) < r ^ ((2 : ℝ) / (n + 1 : ℝ)) := Real.one_lt_rpow hgt hexp_pos
      linarith
    · intro h
      exact Real.rpow_le_one hr h (le_of_lt hexp_pos)
  have hmax_iff : max (sNorm n p) (tNorm n p) ≤ 1 ↔ ‖chartU n p‖ ≤ 1 ∧ ‖chartV n p‖ ≤ 1 := by
    rw [max_le_iff, sNorm, tNorm, hrpow_le_one _ (norm_nonneg _), hrpow_le_one _ (norm_nonneg _)]
  rw [hmax_iff]
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    have hbidisk : ∀ (k : Fin (n + 1)) (x y : ℂ), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        Quot.mk (AnRel n) p = Quot.mk (AnRel n) (k, x, y) →
        ‖chartU n p‖ ≤ 1 ∧ ‖chartV n p‖ ≤ 1 := by
      intro k x y hx hy heq
      have hres := congrArg (resMap n) heq
      have hu : chartU n p = chartU n (k, x, y) := congrArg Prod.fst hres
      have hv : chartV n p = chartV n (k, x, y) := congrArg (fun r => r.2.1) hres
      rw [hu, hv]
      dsimp [chartU, chartV]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
      exact ⟨mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (pow_nonneg (norm_nonneg _) _)
          (pow_le_one₀ (norm_nonneg _) hy),
        mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (pow_nonneg (norm_nonneg _) _)
          (pow_le_one₀ (norm_nonneg _) hy)⟩
    rcases hi with ⟨⟨x, y⟩, hx, hy, heq⟩ | ⟨⟨x, y⟩, hx, hy, heq⟩
    · exact hbidisk ⟨i.val, by omega⟩ x y hx hy heq
    · exact hbidisk ⟨i.val + 1, by omega⟩ x y hx hy heq
  · rintro ⟨hu1, hv1⟩
    -- Helper: any chart point (k, x, y) with ‖x‖ ≤ 1 and ‖y‖ ≤ 1 belongs to `plumbing n`.
    have mem_of_bidisk : ∀ (k : Fin (n + 1)) (x y : ℂ), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        Quot.mk (AnRel n) (k, x, y) ∈ plumbing n := by
      intro k x y hx hy
      by_cases hkn : k.val < n
      · refine Set.mem_iUnion.mpr ⟨⟨k.val, hkn⟩, Or.inl ⟨(x, y), hx, hy, rfl⟩⟩
      · have hkeq : k.val = n := by omega
        refine Set.mem_iUnion.mpr ⟨⟨n - 1, by omega⟩, Or.inr ⟨(x, y), hx, hy, ?_⟩⟩
        congr 1
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    -- Case 1: if x = 0 or y = 0, handle directly on chart p.1 (or adjacent chart).
    by_cases hpx : p.2.1 = 0
    · by_cases hy1 : ‖p.2.2‖ ≤ 1
      · exact mem_of_bidisk p.1 p.2.1 p.2.2 (by simp [hpx]) hy1
      · push Not at hy1
        have hpy0 : p.2.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hy1; linarith
        by_cases hkn : p.1.val < n
        · let q : ChartSpace n := (⟨p.1.val + 1, by omega⟩, p.2.2⁻¹, 0)
          have hrel : AnRel n p q := Or.inr (Or.inl ⟨rfl, hpy0, rfl, by simp [q, hpx]⟩)
          rw [Quot.sound hrel]
          refine mem_of_bidisk q.1 q.2.1 q.2.2 ?_ (by simp [q])
          dsimp [q]; rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt hy1)
        · exfalso
          have hkeq : p.1.val = n := by omega
          dsimp [chartV] at hv1
          rw [hkeq, Nat.sub_self, show n + 1 - n = 1 by omega] at hv1
          simp at hv1
          linarith
    · by_cases hpy : p.2.2 = 0
      · by_cases hx1 : ‖p.2.1‖ ≤ 1
        · exact mem_of_bidisk p.1 p.2.1 p.2.2 hx1 (by simp [hpy])
        · push Not at hx1
          by_cases hk0 : 0 < p.1.val
          · let q : ChartSpace n := (⟨p.1.val - 1, by omega⟩, 0, p.2.1⁻¹)
            have hrel : AnRel n p q :=
              Or.inr (Or.inr (Or.inl ⟨by dsimp [q]; omega, hpx, rfl, by simp [q, hpy]⟩))
            rw [Quot.sound hrel]
            refine mem_of_bidisk q.1 q.2.1 q.2.2 (by simp [q]) ?_
            dsimp [q]; rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt hx1)
          · exfalso
            have hkeq : p.1.val = 0 := by omega
            dsimp [chartU] at hu1
            rw [hkeq] at hu1
            simp at hu1
            linarith
      · -- Case 2: p.2.1 ≠ 0 and p.2.2 ≠ 0 (on the torus).
        -- Find largest k ≤ n with ‖u‖ ≤ ‖w‖^k; then on chart k, ‖x_k‖ ≤ 1 and ‖y_k‖ ≤ 1!
        let u := chartU n p
        let w := chartW n p
        have hw0 : w ≠ 0 := mul_ne_zero hpx hpy
        have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ hpx) (pow_ne_zero _ hpy)
        let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k => ‖u‖ ≤ ‖w‖ ^ k)
        have h0S : 0 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range, pow_zero]
          exact ⟨Nat.succ_pos n, hu1⟩
        let k : ℕ := S.max' ⟨0, h0S⟩
        have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
        have hk_lt : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
        have hk_le : ‖u‖ ≤ ‖w‖ ^ k := (Finset.mem_filter.mp hkS).2
        have hk_next : ‖w‖ ^ (k + 1) ≤ ‖u‖ := by
          by_cases hkn : k = n
          · rw [hkn]
            have huv : u * chartV n p = w ^ (n + 1) := by
              dsimp [u, w, chartU, chartV, chartW]
              have h1 : p.1.val + 1 + (n - p.1.val) = n + 1 := by omega
              have h2 : p.1.val + (n + 1 - p.1.val) = n + 1 := by omega
              calc p.2.1 ^ (p.1.val + 1) * p.2.2 ^ p.1.val *
                    (p.2.1 ^ (n - p.1.val) * p.2.2 ^ (n + 1 - p.1.val))
                  = (p.2.1 ^ (p.1.val + 1) * p.2.1 ^ (n - p.1.val)) *
                    (p.2.2 ^ p.1.val * p.2.2 ^ (n + 1 - p.1.val)) := by ring
                _ = p.2.1 ^ (p.1.val + 1 + (n - p.1.val)) *
                    p.2.2 ^ (p.1.val + (n + 1 - p.1.val)) := by rw [← pow_add, ← pow_add]
                _ = p.2.1 ^ (n + 1) * p.2.2 ^ (n + 1) := by rw [h1, h2]
                _ = (p.2.1 * p.2.2) ^ (n + 1) := (mul_pow _ _ _).symm
            have hnorm_uv : ‖w‖ ^ (n + 1) = ‖u‖ * ‖chartV n p‖ := by
              rw [← norm_pow, ← huv, norm_mul]
            rw [hnorm_uv]
            exact mul_le_of_le_one_right (norm_nonneg u) hv1
          · have hk1_not : k + 1 ∉ S := by
              intro hmem
              have := Finset.le_max' S (k + 1) hmem
              omega
            have hk1_range : k + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
            have hnot : ¬ (‖u‖ ≤ ‖w‖ ^ (k + 1)) := fun hle =>
              hk1_not (Finset.mem_filter.mpr ⟨hk1_range, hle⟩)
            linarith
        let xk : ℂ := u / w ^ k
        let yk : ℂ := w ^ (k + 1) / u
        let q : ChartSpace n := (⟨k, hk_lt⟩, xk, yk)
        have hxk0 : xk ≠ 0 := div_ne_zero hu0 (pow_ne_zero k hw0)
        have hyk0 : yk ≠ 0 := div_ne_zero (pow_ne_zero (k + 1) hw0) hu0
        have hxk1 : ‖xk‖ ≤ 1 := by
          dsimp [xk]; rw [norm_div, norm_pow]
          exact (div_le_one (pow_pos (norm_pos_iff.mpr hw0) k)).mpr hk_le
        have hyk1 : ‖yk‖ ≤ 1 := by
          dsimp [yk]; rw [norm_div, norm_pow]
          exact (div_le_one (norm_pos_iff.mpr hu0)).mpr hk_next
        have hrel : AnRel n p q := by
          right; right; right
          refine ⟨hpx, hpy, hxk0, hyk0, ?_, ?_⟩
          · dsimp [chartU, q, xk, yk]
            rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
            have hu_pow : u ^ (k + 1) = u * u ^ k := by rw [pow_succ, mul_comm]
            have hw_pow : w ^ ((k + 1) * k) = w ^ (k * (k + 1)) := by rw [mul_comm]
            rw [hu_pow, hw_pow]
            field_simp [hu0, hw0]
            rfl
          · dsimp [q, xk, yk, w, chartW]
            rw [pow_succ]
            field_simp [hu0, hw0]
        rw [Quot.sound hrel]
        exact mem_of_bidisk q.1 q.2.1 q.2.2 hxk1 hyk1

private lemma circleAct_preserves_resBall (n : ℕ) (lam : Circle) (x : ResSpace n)
    (hx : x ∈ resBall n) : resCircleAct n lam x ∈ resBall n := by
  change resMap n (resCircleAct n lam x) ∈ quotientBallAn n
  rw [resMap_circle_equiv]
  rcases hx with ⟨huv, hnorm⟩
  dsimp [quotientBallAn, circleActQuot] at huv hnorm ⊢
  constructor
  · calc lam.1 ^ (n + 1) * (resMap n x).1 * (lam.1 ^ (n + 1) * (resMap n x).2.1)
        = (lam.1 ^ 2) ^ (n + 1) * ((resMap n x).1 * (resMap n x).2.1) := by
            rw [← pow_mul, mul_comm 2 (n + 1), pow_mul]; ring
      _ = (lam.1 ^ 2) ^ (n + 1) * (resMap n x).2.2 ^ (n + 1) := by rw [huv]
      _ = (lam.1 ^ 2 * (resMap n x).2.2) ^ (n + 1) := (mul_pow _ _ _).symm
  · rw [norm_mul, norm_mul, norm_pow, circle_norm_one, one_pow, one_mul, one_mul]
    exact hnorm

private lemma circleAct_preserves_plumbing {n : ℕ} (hn : 1 ≤ n) (lam : Circle) (x : ResSpace n)
    (hx : x ∈ plumbing n) : resCircleAct n lam x ∈ plumbing n := by
  induction x using Quot.ind with | _ p =>
  change Quot.mk (AnRel n) (chartCircleAct n lam p) ∈ plumbing n
  rw [plumbing_iff_max_le_one hn] at hx ⊢
  have hnorm1 : ‖lam.1‖ = 1 := circle_norm_one lam
  have hres := resMap_circle_equiv n lam (Quot.mk (AnRel n) p)
  have hu : chartU n (chartCircleAct n lam p) = lam.1 ^ (n + 1) * chartU n p :=
    congrArg Prod.fst hres
  have hv : chartV n (chartCircleAct n lam p) = lam.1 ^ (n + 1) * chartV n p :=
    congrArg (fun r => r.2.1) hres
  have hs : sNorm n (chartCircleAct n lam p) = sNorm n p := by
    dsimp [sNorm]; rw [hu, norm_mul, norm_pow, hnorm1, one_pow, one_mul]
  have ht : tNorm n (chartCircleAct n lam p) = tNorm n p := by
    dsimp [tNorm]; rw [hv, norm_mul, norm_pow, hnorm1, one_pow, one_mul]
  change max (sNorm n (chartCircleAct n lam p)) (tNorm n (chartCircleAct n lam p)) ≤ 1
  rw [hs, ht]
  exact hx

/-! ### Part 4: Explicit `S¹`-equivariant global homeomorphism `F_n : ResSpace n ≃ₜ ResSpace n` -/

private noncomputable def scaleFactor (n : ℕ) (p : ChartSpace n) : ℝ :=
  let s := sNorm n p
  let t := tNorm n p
  if max s t = 0 then 1 else Real.sqrt ((s + t) / max s t)

private lemma scaleFactor_bounds (n : ℕ) (p : ChartSpace n) :
    1 ≤ scaleFactor n p ∧ scaleFactor n p ≤ Real.sqrt 2 := by
  dsimp only [scaleFactor]
  split_ifs with h0
  · exact ⟨le_refl 1, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)⟩
  · have hs : 0 ≤ sNorm n p := sNorm_nonneg n p
    have ht : 0 ≤ tNorm n p := tNorm_nonneg n p
    have hmax_pos : 0 < max (sNorm n p) (tNorm n p) :=
      lt_of_le_of_ne (le_max_of_le_left hs) (Ne.symm h0)
    have h1 : 1 ≤ (sNorm n p + tNorm n p) / max (sNorm n p) (tNorm n p) := by
      rw [one_le_div hmax_pos]
      exact max_le (le_add_of_nonneg_right ht) (le_add_of_nonneg_left hs)
    have h2 : (sNorm n p + tNorm n p) / max (sNorm n p) (tNorm n p) ≤ 2 := by
      rw [div_le_iff₀ hmax_pos]
      have := le_max_left (sNorm n p) (tNorm n p)
      have := le_max_right (sNorm n p) (tNorm n p)
      linarith
    exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1, Real.sqrt_le_sqrt h2⟩

private lemma scaleFactor_pos (n : ℕ) (p : ChartSpace n) : 0 < scaleFactor n p :=
  lt_of_lt_of_le zero_lt_one (scaleFactor_bounds n p).1

private lemma scaleFactor_eq_of_rel {n : ℕ} {p q : ChartSpace n} (h : AnRel n p q) :
    scaleFactor n p = scaleFactor n q := by
  simp only [scaleFactor, sNorm_eq_of_rel h, tNorm_eq_of_rel h]

private noncomputable def chartStretch (n : ℕ) (ε : ℤ) (p : ChartSpace n) : ChartSpace n :=
  let c := scaleFactor n p
  (p.1,
   ((c ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val)) : ℝ) : ℂ) * p.2.1,
   ((c ^ (ε * (2 * (p.1.val : ℤ) + 1 - n)) : ℝ) : ℂ) * p.2.2)

private lemma chartStretch_u_v_w (n : ℕ) (ε : ℤ) (p : ChartSpace n) :
    let c := scaleFactor n p
    chartU n (chartStretch n ε p) = ((c ^ (ε * (n + 1 : ℤ)) : ℝ) : ℂ) * chartU n p ∧
    chartV n (chartStretch n ε p) = ((c ^ (ε * (n + 1 : ℤ)) : ℝ) : ℂ) * chartV n p ∧
    chartW n (chartStretch n ε p) = ((c ^ (ε * 2) : ℝ) : ℂ) * chartW n p := by
  intro c
  have hc0 : c ≠ 0 := ne_of_gt (scaleFactor_pos n p)
  have hU : chartU n (chartStretch n ε p) = ((c ^ (ε * (n + 1 : ℤ)) : ℝ) : ℂ) * chartU n p := by
    dsimp [chartU, chartStretch, c]
    rw [mul_pow, mul_pow]
    have h1 : (((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val)) : ℝ) : ℂ)) ^ (p.1.val + 1) *
        (((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n)) : ℝ) : ℂ)) ^ p.1.val =
        ((scaleFactor n p ^ (ε * ((n : ℤ) + 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hc0]
      congr 1
      push_cast
      ring
    calc _ = ((((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val)) : ℝ) : ℂ)) ^ (p.1.val + 1) *
          (((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n)) : ℝ) : ℂ)) ^ p.1.val) *
          (p.2.1 ^ (p.1.val + 1) * p.2.2 ^ p.1.val) := by ring
      _ = _ := by rw [h1]
  have hV : chartV n (chartStretch n ε p) = ((c ^ (ε * (n + 1 : ℤ)) : ℝ) : ℂ) * chartV n p := by
    dsimp [chartV, chartStretch, c]
    rw [mul_pow, mul_pow]
    have hkn : p.1.val ≤ n := Nat.le_of_lt_succ p.1.isLt
    have h1 : (((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val)) : ℝ) : ℂ)) ^ (n - p.1.val) *
        (((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n)) : ℝ) : ℂ)) ^ (n + 1 - p.1.val) =
        ((scaleFactor n p ^ (ε * ((n : ℤ) + 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hc0]
      congr 1
      have ha : ((n - p.1.val : ℕ) : ℤ) = (n : ℤ) - p.1.val := Nat.cast_sub hkn
      have hb : ((n + 1 - p.1.val : ℕ) : ℤ) = (n : ℤ) + 1 - p.1.val := Nat.cast_sub (by omega)
      rw [ha, hb]
      ring
    calc _ = ((((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val)) : ℝ) : ℂ)) ^ (n - p.1.val) *
          (((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n)) : ℝ) : ℂ)) ^ (n + 1 - p.1.val)) *
          (p.2.1 ^ (n - p.1.val) * p.2.2 ^ (n + 1 - p.1.val)) := by ring
      _ = _ := by rw [h1]
  have hW : chartW n (chartStretch n ε p) = ((c ^ (ε * 2) : ℝ) : ℂ) * chartW n p := by
    dsimp [chartW, chartStretch, c]
    have h1 : ((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val)) : ℝ) : ℂ) *
        ((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n)) : ℝ) : ℂ) =
        ((scaleFactor n p ^ (ε * 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← zpow_add₀ hc0]
      congr 1
      ring
    calc _ = (((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val)) : ℝ) : ℂ) *
          ((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n)) : ℝ) : ℂ)) *
          (p.2.1 * p.2.2) := by ring
      _ = _ := by rw [h1]
  exact ⟨hU, hV, hW⟩

private lemma chartStretch_s_t (n : ℕ) (ε : ℤ) (p : ChartSpace n) :
    sNorm n (chartStretch n ε p) = (scaleFactor n p) ^ (2 * ε) * sNorm n p ∧
    tNorm n (chartStretch n ε p) = (scaleFactor n p) ^ (2 * ε) * tNorm n p := by
  obtain ⟨hU, hV, _⟩ := chartStretch_u_v_w n ε p
  have hc_pos : 0 < scaleFactor n p := scaleFactor_pos n p
  have hcpow_pos : 0 ≤ (scaleFactor n p) ^ (ε * ((n : ℤ) + 1)) := zpow_nonneg (le_of_lt hc_pos) _
  have hrpow : (scaleFactor n p ^ (ε * ((n : ℤ) + 1))) ^ ((2 : ℝ) / (n + 1 : ℝ)) =
      (scaleFactor n p) ^ (2 * ε) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (le_of_lt hc_pos)]
    congr 1
    have hm : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  constructor
  · dsimp [sNorm]
    rw [hU, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcpow_pos,
      Real.mul_rpow hcpow_pos (norm_nonneg _), hrpow]
  · dsimp [tNorm]
    rw [hV, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcpow_pos,
      Real.mul_rpow hcpow_pos (norm_nonneg _), hrpow]

private lemma scaleFactor_chartStretch (n : ℕ) (ε : ℤ) (p : ChartSpace n) :
    scaleFactor n (chartStretch n ε p) = scaleFactor n p := by
  obtain ⟨hs, ht⟩ := chartStretch_s_t n ε p
  have hα_pos : 0 < (scaleFactor n p) ^ (2 * ε) := zpow_pos (scaleFactor_pos n p) _
  have hmax : max (sNorm n (chartStretch n ε p)) (tNorm n (chartStretch n ε p)) =
      (scaleFactor n p) ^ (2 * ε) * max (sNorm n p) (tNorm n p) := by
    rw [hs, ht, mul_max_of_nonneg _ _ (le_of_lt hα_pos)]
  dsimp only [scaleFactor]
  rw [hmax]
  by_cases h0 : max (sNorm n p) (tNorm n p) = 0
  · rw [h0, mul_zero, if_pos rfl, if_pos rfl]
  · have hmul0 : (scaleFactor n p) ^ (2 * ε) * max (sNorm n p) (tNorm n p) ≠ 0 :=
      mul_ne_zero (ne_of_gt hα_pos) h0
    rw [if_neg hmul0, if_neg h0, hs, ht, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hα_pos)]

private lemma chartStretch_respects_rel (n : ℕ) (ε : ℤ) {p q : ChartSpace n} (hrel : AnRel n p q) :
    AnRel n (chartStretch n ε p) (chartStretch n ε q) := by
  have hc_eq : scaleFactor n p = scaleFactor n q := scaleFactor_eq_of_rel hrel
  have hc0 : scaleFactor n p ≠ 0 := ne_of_gt (scaleFactor_pos n p)
  have hcz : ∀ z : ℤ, (((scaleFactor n p ^ z : ℝ) : ℂ)) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.mpr (zpow_ne_zero z hc0)
  rcases hrel with ⟨h1, h2⟩ | ⟨hk, hy, hqx, hqy⟩ | ⟨hk, hx, hqy, hqx⟩ |
    ⟨hpx, hpy, hqx, hqy, hu, hw⟩
  · left
    cases p; cases q; dsimp at h1 h2; subst h1; subst h2; exact ⟨rfl, rfl⟩
  · right; left
    refine ⟨hk, mul_ne_zero (hcz _) hy, ?_, ?_⟩
    · dsimp [chartStretch]
      rw [← hc_eq, hqx, mul_inv, ← Complex.ofReal_inv, ← zpow_neg]
      congr 3
      have hkeq : (q.1.val : ℤ) = (p.1.val : ℤ) + 1 := by exact_mod_cast hk
      rw [hkeq]
      ring
    · dsimp [chartStretch]
      rw [← hc_eq, hqy, mul_pow, ← Complex.ofReal_pow]
      have hsq : (scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n))) ^ 2 =
          scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n) * (2 : ℕ)) := by
        rw [← zpow_natCast (scaleFactor n p ^ _), ← zpow_mul]
      rw [hsq]
      have h1 : (((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val)) : ℝ) : ℂ)) *
          (((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n) * (2 : ℕ)) : ℝ) : ℂ)) =
          (((scaleFactor n p ^ (ε * (2 * (q.1.val : ℤ) + 1 - n)) : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [← zpow_add₀ hc0]
        congr 1
        push_cast
        have hkeq : (q.1.val : ℤ) = (p.1.val : ℤ) + 1 := by exact_mod_cast hk
        rw [hkeq]
        ring
      calc _ = (((scaleFactor n p ^ (ε * (2 * (q.1.val : ℤ) + 1 - n)) : ℝ) : ℂ)) *
            (p.2.1 * p.2.2 ^ 2) := rfl
        _ = ((((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val)) : ℝ) : ℂ)) *
            (((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n) * (2 : ℕ)) : ℝ) : ℂ))) *
            (p.2.1 * p.2.2 ^ 2) := by rw [← h1]
        _ = _ := by ring
  · right; right; left
    refine ⟨hk, mul_ne_zero (hcz _) hx, ?_, ?_⟩
    · dsimp [chartStretch]
      rw [← hc_eq, hqy, mul_inv, ← Complex.ofReal_inv, ← zpow_neg]
      congr 3
      have hkeq : (p.1.val : ℤ) = (q.1.val : ℤ) + 1 := by exact_mod_cast hk
      rw [hkeq]
      ring
    · dsimp [chartStretch]
      rw [← hc_eq, hqx, mul_pow, ← Complex.ofReal_pow]
      have hsq : (scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val))) ^ 2 =
          scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val) * (2 : ℕ)) := by
        rw [← zpow_natCast (scaleFactor n p ^ _), ← zpow_mul]
      rw [hsq]
      have h1 : (((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n)) : ℝ) : ℂ)) *
          (((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val) * (2 : ℕ)) : ℝ) : ℂ)) =
          (((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * q.1.val)) : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [← zpow_add₀ hc0]
        congr 1
        push_cast
        have hkeq : (p.1.val : ℤ) = (q.1.val : ℤ) + 1 := by exact_mod_cast hk
        rw [hkeq]
        ring
      calc _ = (((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * q.1.val)) : ℝ) : ℂ)) *
            (p.2.2 * p.2.1 ^ 2) := rfl
        _ = ((((scaleFactor n p ^ (ε * (2 * (p.1.val : ℤ) + 1 - n)) : ℝ) : ℂ)) *
            (((scaleFactor n p ^ (ε * ((n : ℤ) + 1 - 2 * p.1.val) * (2 : ℕ)) : ℝ) : ℂ))) *
            (p.2.2 * p.2.1 ^ 2) := by rw [← h1]
        _ = _ := by ring
  · right; right; right
    obtain ⟨hUp, _, hWp⟩ := chartStretch_u_v_w n ε p
    obtain ⟨hUq, _, hWq⟩ := chartStretch_u_v_w n ε q
    refine ⟨mul_ne_zero (hcz _) hpx, mul_ne_zero (hcz _) hpy,
      mul_ne_zero (by rw [← hc_eq]; exact hcz _) hqx,
      mul_ne_zero (by rw [← hc_eq]; exact hcz _) hqy, ?_, ?_⟩
    · rw [hUp, hUq, hc_eq, hu]
    · change chartW n (chartStretch n ε p) = chartW n (chartStretch n ε q)
      rw [hWp, hWq, hc_eq]
      dsimp [chartW]
      rw [hw]

private noncomputable def resStretch (n : ℕ) (ε : ℤ) : ResSpace n → ResSpace n :=
  Quot.lift (fun p => Quot.mk (AnRel n) (chartStretch n ε p)) (fun _ _ h =>
    Quot.sound (chartStretch_respects_rel n ε h))

private lemma resStretch_inv (n : ℕ) (ε : ℤ) (x : ResSpace n) :
    resStretch n (-ε) (resStretch n ε x) = x := by
  induction x using Quot.ind with | _ p =>
  let q := chartStretch n ε p
  have hc_eq : scaleFactor n q = scaleFactor n p := scaleFactor_chartStretch n ε p
  have hc0 : scaleFactor n p ≠ 0 := ne_of_gt (scaleFactor_pos n p)
  change Quot.mk (AnRel n) (chartStretch n (-ε) q) = Quot.mk (AnRel n) p
  congr 1
  dsimp only [chartStretch]
  rw [hc_eq]
  dsimp only [q, chartStretch]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ hc0, neg_mul, neg_add_cancel,
      zpow_zero, Complex.ofReal_one, one_mul]
  · dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ hc0, neg_mul, neg_add_cancel,
      zpow_zero, Complex.ofReal_one, one_mul]

private lemma resStretch_circle_equiv (n : ℕ) (ε : ℤ) (lam : Circle) (x : ResSpace n) :
    resStretch n ε (resCircleAct n lam x) = resCircleAct n lam (resStretch n ε x) := by
  induction x using Quot.ind with | _ p =>
  change Quot.mk (AnRel n) (chartStretch n ε (chartCircleAct n lam p)) =
    Quot.mk (AnRel n) (chartCircleAct n lam (chartStretch n ε p))
  congr 1
  have hnorm1 : ‖lam.1‖ = 1 := circle_norm_one lam
  have hres := resMap_circle_equiv n lam (Quot.mk (AnRel n) p)
  have hu : chartU n (chartCircleAct n lam p) = lam.1 ^ (n + 1) * chartU n p :=
    congrArg Prod.fst hres
  have hv : chartV n (chartCircleAct n lam p) = lam.1 ^ (n + 1) * chartV n p :=
    congrArg (fun r => r.2.1) hres
  have hs : sNorm n (chartCircleAct n lam p) = sNorm n p := by
    dsimp [sNorm]; rw [hu, norm_mul, norm_pow, hnorm1, one_pow, one_mul]
  have ht : tNorm n (chartCircleAct n lam p) = tNorm n p := by
    dsimp [tNorm]; rw [hv, norm_mul, norm_pow, hnorm1, one_pow, one_mul]
  have hc : scaleFactor n (chartCircleAct n lam p) = scaleFactor n p := by
    simp only [scaleFactor, hs, ht]
  cases p with | mk k xy =>
  cases xy with | mk x y =>
  dsimp [chartStretch, chartCircleAct] at hc ⊢
  rw [hc]
  refine Prod.ext rfl (Prod.ext (by ring) (by ring))

/-! ### Continuity of `resStretch n ε` -/

private lemma scaleFactor_rpow_bound (n : ℕ) (z : ℤ) (p : ChartSpace n) :
    |scaleFactor n p ^ z| ≤ Real.sqrt 2 ^ z.natAbs := by
  obtain ⟨h1, h2⟩ := scaleFactor_bounds n p
  have hc_pos : 0 < scaleFactor n p := lt_of_lt_of_le zero_lt_one h1
  rw [abs_of_pos (zpow_pos hc_pos z)]
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    rw [zpow_natCast, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (le_of_lt hc_pos) h2 z
  · have hle1 : scaleFactor n p ^ z ≤ 1 := by
      have : z = -((z.natAbs : ℤ)) := by omega
      rw [this, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    have h1le : 1 ≤ Real.sqrt 2 ^ z.natAbs :=
      one_le_pow₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    exact hle1.trans h1le

private lemma tendsto_mul_bounded_zero {n : ℕ} (z : ℤ) (k : Fin (n + 1))
    {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (hf : Tendsto f (𝓝 p₀) (𝓝 0)) :
    Tendsto (fun p : ℂ × ℂ => ((scaleFactor n (k, p) ^ z : ℝ) : ℂ) * f p) (𝓝 p₀) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
  refine squeeze_zero (fun p => norm_nonneg _) (fun p => ?_) (by
    simpa using hf.const_mul (Real.sqrt 2 ^ z.natAbs))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (scaleFactor_rpow_bound n z (k, p)) (norm_nonneg _)

private lemma continuous_sNorm_chart (n : ℕ) (k : Fin (n + 1)) :
    Continuous (fun p : ℂ × ℂ => sNorm n (k, p)) := by
  dsimp only [sNorm, chartU]
  have hexp : 0 < (2 : ℝ) / (n + 1 : ℝ) := by positivity
  exact ((((continuous_fst.pow _).mul (continuous_snd.pow _)).norm).rpow_const
    (fun _ => Or.inr (le_of_lt hexp)))

private lemma continuous_tNorm_chart (n : ℕ) (k : Fin (n + 1)) :
    Continuous (fun p : ℂ × ℂ => tNorm n (k, p)) := by
  dsimp only [tNorm, chartV]
  have hexp : 0 < (2 : ℝ) / (n + 1 : ℝ) := by positivity
  exact ((((continuous_fst.pow _).mul (continuous_snd.pow _)).norm).rpow_const
    (fun _ => Or.inr (le_of_lt hexp)))

private lemma scaleFactor_continuousAt_of_ne_zero (n : ℕ) (k : Fin (n + 1))
    {x₀ y₀ : ℂ} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => scaleFactor n (k, p)) (x₀, y₀) := by
  have hs_pos : 0 < sNorm n (k, x₀, y₀) := by
    dsimp [sNorm, chartU]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hx₀) (pow_ne_zero _ hy₀))) _
  have hmax_pos : 0 < max (sNorm n (k, x₀, y₀)) (tNorm n (k, x₀, y₀)) :=
    lt_of_lt_of_le hs_pos (le_max_left _ _)
  have hcont_s := (continuous_sNorm_chart n k).continuousAt (x := (x₀, y₀))
  have hcont_t := (continuous_tNorm_chart n k).continuousAt (x := (x₀, y₀))
  have hcont_max := hcont_s.max hcont_t
  have hev : ∀ᶠ p in 𝓝 (x₀, y₀), max (sNorm n (k, p)) (tNorm n (k, p)) ≠ 0 :=
    (hcont_max.eventually (lt_mem_nhds hmax_pos)).mono (fun _ h => ne_of_gt h)
  have hcont_expr : ContinuousAt
      (fun p : ℂ × ℂ => Real.sqrt ((sNorm n (k, p) + tNorm n (k, p)) /
        max (sNorm n (k, p)) (tNorm n (k, p)))) (x₀, y₀) :=
    ((hcont_s.add hcont_t).div hcont_max (ne_of_gt hmax_pos)).sqrt
  exact hcont_expr.congr (hev.mono fun p hp => by simp [scaleFactor, hp])

private lemma sNorm_div_tNorm_eq (n : ℕ) (k : Fin (n + 1)) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let m : ℝ := (n : ℝ) + 1
    tNorm n (k, x, y) / sNorm n (k, x, y) =
      ‖x‖ ^ (2 * ((n : ℝ) - 2 * k.val - 1) / m) * ‖y‖ ^ (2 * ((n : ℝ) + 1 - 2 * k.val) / m) ∧
    sNorm n (k, x, y) / tNorm n (k, x, y) =
      ‖x‖ ^ (2 * (2 * (k.val : ℝ) + 1 - n) / m) * ‖y‖ ^ (2 * (2 * (k.val : ℝ) - 1 - n) / m) := by
  intro m
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hm : m ≠ 0 := by positivity
  have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hs : sNorm n (k, x, y) =
      ‖x‖ ^ (2 * ((k.val : ℝ) + 1) / m) * ‖y‖ ^ (2 * (k.val : ℝ) / m) := by
    dsimp [sNorm, chartU, m]
    rw [norm_mul, norm_pow, norm_pow, Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _),
      ← Real.rpow_natCast ‖x‖, ← Real.rpow_natCast ‖y‖,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    push_cast
    congr 2 <;> ring
  have ht : tNorm n (k, x, y) =
      ‖x‖ ^ (2 * ((n : ℝ) - k.val) / m) * ‖y‖ ^ (2 * ((n : ℝ) + 1 - k.val) / m) := by
    dsimp [tNorm, chartV, m]
    rw [norm_mul, norm_pow, norm_pow, Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _),
      ← Real.rpow_natCast ‖x‖, ← Real.rpow_natCast ‖y‖,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      Nat.cast_sub hkn, Nat.cast_sub (by omega : k.val ≤ n + 1)]
    push_cast
    congr 2 <;> ring
  constructor
  · rw [ht, hs, mul_div_mul_comm, ← Real.rpow_sub hxp, ← Real.rpow_sub hyp]
    congr 2 <;> field_simp <;> ring
  · rw [hs, ht, mul_div_mul_comm, ← Real.rpow_sub hxp, ← Real.rpow_sub hyp]
    congr 2 <;> field_simp <;> ring

private lemma scaleFactor_eq_of_ratio_t_div_s (n : ℕ) (k : Fin (n + 1)) (r : ℝ)
    {x y : ℂ} (hr : 0 ≤ r) (hrel : tNorm n (k, x, y) = r * sNorm n (k, x, y))
    (hz : sNorm n (k, x, y) = 0 → r = 0) :
    scaleFactor n (k, x, y) = Real.sqrt ((1 + r) / max 1 r) := by
  dsimp only [scaleFactor]
  by_cases hs0 : sNorm n (k, x, y) = 0
  · have hr0 : r = 0 := hz hs0
    have ht0 : tNorm n (k, x, y) = 0 := by rw [hrel, hs0, mul_zero]
    rw [hs0, ht0, max_self, if_pos rfl, hr0]
    norm_num
  · have hs_pos : 0 < sNorm n (k, x, y) := lt_of_le_of_ne (sNorm_nonneg n (k, x, y)) (Ne.symm hs0)
    have hmax_pos : 0 < max (sNorm n (k, x, y)) (tNorm n (k, x, y)) :=
      lt_of_lt_of_le hs_pos (le_max_left _ _)
    rw [if_neg (ne_of_gt hmax_pos), hrel]
    have h1 : sNorm n (k, x, y) + r * sNorm n (k, x, y) = (1 + r) * sNorm n (k, x, y) := by ring
    have h2 : max (sNorm n (k, x, y)) (r * sNorm n (k, x, y)) = max 1 r * sNorm n (k, x, y) := by
      rw [max_mul_of_nonneg 1 r (le_of_lt hs_pos), one_mul]
    rw [h1, h2, mul_div_mul_right _ _ (ne_of_gt hs_pos)]

private lemma scaleFactor_eq_of_ratio_s_div_t (n : ℕ) (k : Fin (n + 1)) (r : ℝ)
    {x y : ℂ} (hr : 0 ≤ r) (hrel : sNorm n (k, x, y) = r * tNorm n (k, x, y))
    (hz : tNorm n (k, x, y) = 0 → r = 0) :
    scaleFactor n (k, x, y) = Real.sqrt ((1 + r) / max 1 r) := by
  dsimp only [scaleFactor]
  by_cases ht0 : tNorm n (k, x, y) = 0
  · have hr0 : r = 0 := hz ht0
    have hs0 : sNorm n (k, x, y) = 0 := by rw [hrel, ht0, mul_zero]
    rw [hs0, ht0, max_self, if_pos rfl, hr0]
    norm_num
  · have ht_pos : 0 < tNorm n (k, x, y) := lt_of_le_of_ne (tNorm_nonneg n (k, x, y)) (Ne.symm ht0)
    have hmax_pos : 0 < max (sNorm n (k, x, y)) (tNorm n (k, x, y)) :=
      lt_of_lt_of_le ht_pos (le_max_right _ _)
    rw [if_neg (ne_of_gt hmax_pos), hrel]
    have h1 : r * tNorm n (k, x, y) + tNorm n (k, x, y) = (1 + r) * tNorm n (k, x, y) := by ring
    have h2 : max (r * tNorm n (k, x, y)) (tNorm n (k, x, y)) = max 1 r * tNorm n (k, x, y) := by
      rw [max_comm, max_mul_of_nonneg 1 r (le_of_lt ht_pos), one_mul]
    rw [h1, h2, mul_div_mul_right _ _ (ne_of_gt ht_pos)]

private lemma scaleFactor_continuousAt_y_zero (n : ℕ) (k : Fin (n + 1))
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hne : 2 * k.val ≠ n + 1) :
    ContinuousAt (fun p : ℂ × ℂ => scaleFactor n (k, p)) (x₀, 0) := by
  let m : ℝ := (n : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  have hEvX : ∀ᶠ p : ℂ × ℂ in 𝓝 (x₀, (0 : ℂ)), p.1 ≠ 0 :=
    (continuousAt_fst (p := (x₀, (0 : ℂ)))).eventually (isOpen_ne.mem_nhds hx₀)
  by_cases hlt : 2 * k.val < n + 1
  · let α : ℝ := 2 * ((n : ℝ) - 2 * k.val - 1) / m
    let β : ℝ := 2 * ((n : ℝ) + 1 - 2 * k.val) / m
    have hβ_pos : 0 < β := by
      dsimp [β]; apply div_pos _ hm_pos
      have : (2 * k.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast hlt
      linarith
    let r : ℂ × ℂ → ℝ := fun p => ‖p.1‖ ^ α * ‖p.2‖ ^ β
    have hr_cont : ContinuousAt r (x₀, 0) := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖ ^ α) (x₀, 0) :=
        continuousAt_fst.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx₀))
      have h2 : ContinuousAt (fun p : ℂ × ℂ => ‖p.2‖ ^ β) (x₀, 0) :=
        continuousAt_snd.norm.rpow_const (Or.inr (le_of_lt hβ_pos))
      exact h1.mul h2
    have hmain_cont : ContinuousAt (fun p : ℂ × ℂ => Real.sqrt ((1 + r p) / max 1 (r p))) (x₀, 0) := by
      have hmax0 : max (1 : ℝ) (r (x₀, 0)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      exact (((continuousAt_const.add hr_cont).div (continuousAt_const.max hr_cont) hmax0)).sqrt
    refine hmain_cont.congr (hEvX.mono fun ⟨x, y⟩ hx => ?_)
    symm
    apply scaleFactor_eq_of_ratio_t_div_s n k (r (x, y))
    · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    · by_cases hy : y = 0
      · subst hy
        have ht0 : tNorm n (k, x, 0) = 0 := by
          dsimp [tNorm, chartV]
          have hpos : n + 1 - k.val ≠ 0 := by omega
          rw [zero_pow hpos, mul_zero, norm_zero, Real.zero_rpow (by positivity)]
        have hr0 : r (x, 0) = 0 := by
          dsimp [r]; rw [norm_zero, Real.zero_rpow (ne_of_gt hβ_pos), mul_zero]
        rw [ht0, hr0, zero_mul]
      · have hs0 : sNorm n (k, x, y) ≠ 0 := by
          dsimp [sNorm, chartU]
          exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))) _)
        have hdiv := (sNorm_div_tNorm_eq n k hx hy).1
        exact (div_eq_iff hs0).mp hdiv
    · intro hs0
      have hy0 : y = 0 := by
        by_contra hy
        have : 0 < sNorm n (k, x, y) := by
          dsimp [sNorm, chartU]
          exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))) _
        linarith
      subst hy0
      dsimp [r]; rw [norm_zero, Real.zero_rpow (ne_of_gt hβ_pos), mul_zero]
  · have hgt : n + 1 < 2 * k.val := by omega
    let α : ℝ := 2 * (2 * (k.val : ℝ) + 1 - n) / m
    let β : ℝ := 2 * (2 * (k.val : ℝ) - 1 - n) / m
    have hβ_pos : 0 < β := by
      dsimp [β]; apply div_pos _ hm_pos
      have : (n : ℝ) + 1 < 2 * (k.val : ℝ) := by exact_mod_cast hgt
      linarith
    let r : ℂ × ℂ → ℝ := fun p => ‖p.1‖ ^ α * ‖p.2‖ ^ β
    have hr_cont : ContinuousAt r (x₀, 0) := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖ ^ α) (x₀, 0) :=
        continuousAt_fst.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx₀))
      have h2 : ContinuousAt (fun p : ℂ × ℂ => ‖p.2‖ ^ β) (x₀, 0) :=
        continuousAt_snd.norm.rpow_const (Or.inr (le_of_lt hβ_pos))
      exact h1.mul h2
    have hmain_cont : ContinuousAt (fun p : ℂ × ℂ => Real.sqrt ((1 + r p) / max 1 (r p))) (x₀, 0) := by
      have hmax0 : max (1 : ℝ) (r (x₀, 0)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      exact (((continuousAt_const.add hr_cont).div (continuousAt_const.max hr_cont) hmax0)).sqrt
    refine hmain_cont.congr (hEvX.mono fun ⟨x, y⟩ hx => ?_)
    symm
    apply scaleFactor_eq_of_ratio_s_div_t n k (r (x, y))
    · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    · by_cases hy : y = 0
      · subst hy
        have hs0 : sNorm n (k, x, 0) = 0 := by
          dsimp [sNorm, chartU]
          have hpos : k.val ≠ 0 := by omega
          rw [zero_pow hpos, mul_zero, norm_zero, Real.zero_rpow (by positivity)]
        have hr0 : r (x, 0) = 0 := by
          dsimp [r]; rw [norm_zero, Real.zero_rpow (ne_of_gt hβ_pos), mul_zero]
        rw [hs0, hr0, zero_mul]
      · have ht0 : tNorm n (k, x, y) ≠ 0 := by
          dsimp [tNorm, chartV]
          exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))) _)
        have hdiv := (sNorm_div_tNorm_eq n k hx hy).2
        exact (div_eq_iff ht0).mp hdiv
    · intro ht0
      have hy0 : y = 0 := by
        by_contra hy
        have : 0 < tNorm n (k, x, y) := by
          dsimp [tNorm, chartV]
          exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))) _
        linarith
      subst hy0
      dsimp [r]; rw [norm_zero, Real.zero_rpow (ne_of_gt hβ_pos), mul_zero]

private lemma scaleFactor_continuousAt_x_zero (n : ℕ) (k : Fin (n + 1))
    {y₀ : ℂ} (hy₀ : y₀ ≠ 0) (hne : 2 * k.val + 1 ≠ n) :
    ContinuousAt (fun p : ℂ × ℂ => scaleFactor n (k, p)) (0, y₀) := by
  let m : ℝ := (n : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  have hEvY : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), y₀), p.2 ≠ 0 :=
    (continuousAt_snd (p := ((0 : ℂ), y₀))).eventually (isOpen_ne.mem_nhds hy₀)
  by_cases hlt : 2 * k.val + 1 < n
  · let α : ℝ := 2 * ((n : ℝ) - 2 * k.val - 1) / m
    let β : ℝ := 2 * ((n : ℝ) + 1 - 2 * k.val) / m
    have hα_pos : 0 < α := by
      dsimp [α]; apply div_pos _ hm_pos
      have : 2 * (k.val : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hlt
      linarith
    let r : ℂ × ℂ → ℝ := fun p => ‖p.1‖ ^ α * ‖p.2‖ ^ β
    have hr_cont : ContinuousAt r (0, y₀) := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖ ^ α) (0, y₀) :=
        continuousAt_fst.norm.rpow_const (Or.inr (le_of_lt hα_pos))
      have h2 : ContinuousAt (fun p : ℂ × ℂ => ‖p.2‖ ^ β) (0, y₀) :=
        continuousAt_snd.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy₀))
      exact h1.mul h2
    have hmain_cont : ContinuousAt (fun p : ℂ × ℂ => Real.sqrt ((1 + r p) / max 1 (r p))) (0, y₀) := by
      have hmax0 : max (1 : ℝ) (r (0, y₀)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      exact (((continuousAt_const.add hr_cont).div (continuousAt_const.max hr_cont) hmax0)).sqrt
    refine hmain_cont.congr (hEvY.mono fun ⟨x, y⟩ hy => ?_)
    symm
    apply scaleFactor_eq_of_ratio_t_div_s n k (r (x, y))
    · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    · by_cases hx : x = 0
      · subst hx
        have ht0 : tNorm n (k, 0, y) = 0 := by
          dsimp [tNorm, chartV]
          have hpos : n - k.val ≠ 0 := by omega
          rw [zero_pow hpos, zero_mul, norm_zero, Real.zero_rpow (by positivity)]
        have hr0 : r (0, y) = 0 := by
          dsimp [r]; rw [norm_zero, Real.zero_rpow (ne_of_gt hα_pos), zero_mul]
        rw [ht0, hr0, zero_mul]
      · have hs0 : sNorm n (k, x, y) ≠ 0 := by
          dsimp [sNorm, chartU]
          exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))) _)
        have hdiv := (sNorm_div_tNorm_eq n k hx hy).1
        exact (div_eq_iff hs0).mp hdiv
    · intro hs0
      have hx0 : x = 0 := by
        by_contra hx
        have : 0 < sNorm n (k, x, y) := by
          dsimp [sNorm, chartU]
          exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))) _
        linarith
      subst hx0
      dsimp [r]; rw [norm_zero, Real.zero_rpow (ne_of_gt hα_pos), zero_mul]
  · have hgt : n < 2 * k.val + 1 := by omega
    let α : ℝ := 2 * (2 * (k.val : ℝ) + 1 - n) / m
    let β : ℝ := 2 * (2 * (k.val : ℝ) - 1 - n) / m
    have hα_pos : 0 < α := by
      dsimp [α]; apply div_pos _ hm_pos
      have : (n : ℝ) < 2 * (k.val : ℝ) + 1 := by exact_mod_cast hgt
      linarith
    let r : ℂ × ℂ → ℝ := fun p => ‖p.1‖ ^ α * ‖p.2‖ ^ β
    have hr_cont : ContinuousAt r (0, y₀) := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖ ^ α) (0, y₀) :=
        continuousAt_fst.norm.rpow_const (Or.inr (le_of_lt hα_pos))
      have h2 : ContinuousAt (fun p : ℂ × ℂ => ‖p.2‖ ^ β) (0, y₀) :=
        continuousAt_snd.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy₀))
      exact h1.mul h2
    have hmain_cont : ContinuousAt (fun p : ℂ × ℂ => Real.sqrt ((1 + r p) / max 1 (r p))) (0, y₀) := by
      have hmax0 : max (1 : ℝ) (r (0, y₀)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      exact (((continuousAt_const.add hr_cont).div (continuousAt_const.max hr_cont) hmax0)).sqrt
    refine hmain_cont.congr (hEvY.mono fun ⟨x, y⟩ hy => ?_)
    symm
    apply scaleFactor_eq_of_ratio_s_div_t n k (r (x, y))
    · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    · by_cases hx : x = 0
      · subst hx
        have hs0 : sNorm n (k, 0, y) = 0 := by
          dsimp [sNorm, chartU]
          rw [zero_pow (Nat.succ_ne_zero _), zero_mul, norm_zero, Real.zero_rpow (by positivity)]
        have hr0 : r (0, y) = 0 := by
          dsimp [r]; rw [norm_zero, Real.zero_rpow (ne_of_gt hα_pos), zero_mul]
        rw [hs0, hr0, zero_mul]
      · have ht0 : tNorm n (k, x, y) ≠ 0 := by
          dsimp [tNorm, chartV]
          exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))) _)
        have hdiv := (sNorm_div_tNorm_eq n k hx hy).2
        exact (div_eq_iff ht0).mp hdiv
    · intro ht0
      have hx0 : x = 0 := by
        by_contra hx
        have : 0 < tNorm n (k, x, y) := by
          dsimp [tNorm, chartV]
          exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))) _
        linarith
      subst hx0
      dsimp [r]; rw [norm_zero, Real.zero_rpow (ne_of_gt hα_pos), zero_mul]

private lemma resStretch_continuous (n : ℕ) (ε : ℤ) : Continuous (resStretch n ε) := by
  apply continuous_quot_lift
  refine continuous_quot_mk.comp ?_
  rw [continuous_prod_of_discrete_left]
  intro k
  refine continuous_const.prodMk ?_
  refine Continuous.prodMk ?_ ?_
  · rw [continuous_iff_continuousAt]
    intro ⟨x₀, y₀⟩
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      change Tendsto (fun p : ℂ × ℂ => ((scaleFactor n (k, p) ^ (ε * ((n : ℤ) + 1 - 2 * k.val)) : ℝ) : ℂ) * p.1)
        (𝓝 (0, y₀)) (𝓝 (((scaleFactor n (k, 0, y₀) ^ (ε * ((n : ℤ) + 1 - 2 * k.val)) : ℝ) : ℂ) * 0))
      rw [mul_zero]
      exact tendsto_mul_bounded_zero _ k (continuousAt_fst (p := ((0 : ℂ), y₀)))
    · by_cases hy₀ : y₀ = 0
      · subst hy₀
        by_cases hzero : 2 * k.val = n + 1
        · have h0 : (n : ℤ) + 1 - 2 * k.val = 0 := by omega
          have hexp : ε * ((n : ℤ) + 1 - 2 * k.val) = 0 := by rw [h0, mul_zero]
          simp_rw [hexp, zpow_zero, Complex.ofReal_one, one_mul]
          exact continuousAt_fst
        · have hc := scaleFactor_continuousAt_y_zero n k hx₀ hzero
          have hc0 : scaleFactor n (k, x₀, 0) ≠ 0 := ne_of_gt (scaleFactor_pos n (k, x₀, 0))
          exact (Complex.continuous_ofReal.continuousAt.comp (hc.zpow₀ _ (Or.inl hc0))).mul continuousAt_fst
      · have hc := scaleFactor_continuousAt_of_ne_zero n k hx₀ hy₀
        have hc0 : scaleFactor n (k, x₀, y₀) ≠ 0 := ne_of_gt (scaleFactor_pos n (k, x₀, y₀))
        exact (Complex.continuous_ofReal.continuousAt.comp (hc.zpow₀ _ (Or.inl hc0))).mul continuousAt_fst
  · rw [continuous_iff_continuousAt]
    intro ⟨x₀, y₀⟩
    by_cases hy₀ : y₀ = 0
    · subst hy₀
      change Tendsto (fun p : ℂ × ℂ => ((scaleFactor n (k, p) ^ (ε * (2 * (k.val : ℤ) + 1 - n)) : ℝ) : ℂ) * p.2)
        (𝓝 (x₀, 0)) (𝓝 (((scaleFactor n (k, x₀, 0) ^ (ε * (2 * (k.val : ℤ) + 1 - n)) : ℝ) : ℂ) * 0))
      rw [mul_zero]
      exact tendsto_mul_bounded_zero _ k (continuousAt_snd (p := (x₀, (0 : ℂ))))
    · by_cases hx₀ : x₀ = 0
      · subst hx₀
        by_cases hzero : 2 * k.val + 1 = n
        · have h0 : 2 * (k.val : ℤ) + 1 - n = 0 := by omega
          have hexp : ε * (2 * (k.val : ℤ) + 1 - n) = 0 := by rw [h0, mul_zero]
          simp_rw [hexp, zpow_zero, Complex.ofReal_one, one_mul]
          exact continuousAt_snd
        · have hc := scaleFactor_continuousAt_x_zero n k hy₀ hzero
          have hc0 : scaleFactor n (k, 0, y₀) ≠ 0 := ne_of_gt (scaleFactor_pos n (k, 0, y₀))
          exact (Complex.continuous_ofReal.continuousAt.comp (hc.zpow₀ _ (Or.inl hc0))).mul continuousAt_snd
      · have hc := scaleFactor_continuousAt_of_ne_zero n k hx₀ hy₀
        have hc0 : scaleFactor n (k, x₀, y₀) ≠ 0 := ne_of_gt (scaleFactor_pos n (k, x₀, y₀))
        exact (Complex.continuous_ofReal.continuousAt.comp (hc.zpow₀ _ (Or.inl hc0))).mul continuousAt_snd

/-! ### Restricting `resStretch` to `resBall n ≃ₜ plumbing n` -/

private lemma resStretch_mem_plumbing {n : ℕ} (hn : 1 ≤ n) {x : ResSpace n}
    (hx : x ∈ resBall n) : resStretch n 1 x ∈ plumbing n := by
  induction x using Quot.ind with | _ p =>
  change Quot.mk (AnRel n) (chartStretch n 1 p) ∈ plumbing n
  rw [plumbing_iff_max_le_one hn]
  obtain ⟨hs, ht⟩ := chartStretch_s_t n 1 p
  have hnorm : sNorm n p + tNorm n p ≤ 1 := hx.2
  have hc_pos : 0 < scaleFactor n p := scaleFactor_pos n p
  have hpow2 : (scaleFactor n p) ^ (2 * (1 : ℤ)) = (scaleFactor n p) ^ 2 := by norm_cast
  rw [hs, ht, hpow2, ← mul_max_of_nonneg _ _ (sq_nonneg _)]
  dsimp only [scaleFactor]
  by_cases h0 : max (sNorm n p) (tNorm n p) = 0
  · rw [if_pos h0, h0, mul_zero]; norm_num
  · rw [if_neg h0]
    have hmax_pos : 0 < max (sNorm n p) (tNorm n p) :=
      lt_of_le_of_ne (le_max_of_le_left (sNorm_nonneg n p)) (Ne.symm h0)
    have hdiv_nonneg : 0 ≤ (sNorm n p + tNorm n p) / max (sNorm n p) (tNorm n p) :=
      div_nonneg (add_nonneg (sNorm_nonneg n p) (tNorm_nonneg n p)) (le_of_lt hmax_pos)
    rw [Real.sq_sqrt hdiv_nonneg, div_mul_cancel₀ _ h0]
    exact hnorm

private lemma resStretch_neg_mem_resBall {n : ℕ} (hn : 1 ≤ n) {x : ResSpace n}
    (hx : x ∈ plumbing n) : resStretch n (-1) x ∈ resBall n := by
  induction x using Quot.ind with | _ p =>
  rw [plumbing_iff_max_le_one hn] at hx
  obtain ⟨hs, ht⟩ := chartStretch_s_t n (-1) p
  have huv : chartU n (chartStretch n (-1) p) * chartV n (chartStretch n (-1) p) =
      (chartW n (chartStretch n (-1) p)) ^ (n + 1) := by
    let q := chartStretch n (-1) p
    change chartU n q * chartV n q = (chartW n q) ^ (n + 1)
    dsimp [chartU, chartV, chartW]
    have h1 : q.1.val + 1 + (n - q.1.val) = n + 1 := by omega
    have h2 : q.1.val + (n + 1 - q.1.val) = n + 1 := by omega
    calc q.2.1 ^ (q.1.val + 1) * q.2.2 ^ q.1.val *
          (q.2.1 ^ (n - q.1.val) * q.2.2 ^ (n + 1 - q.1.val))
        = (q.2.1 ^ (q.1.val + 1) * q.2.1 ^ (n - q.1.val)) *
          (q.2.2 ^ q.1.val * q.2.2 ^ (n + 1 - q.1.val)) := by ring
      _ = q.2.1 ^ (q.1.val + 1 + (n - q.1.val)) *
          q.2.2 ^ (q.1.val + (n + 1 - q.1.val)) := by rw [← pow_add, ← pow_add]
      _ = q.2.1 ^ (n + 1) * q.2.2 ^ (n + 1) := by rw [h1, h2]
      _ = (q.2.1 * q.2.2) ^ (n + 1) := (mul_pow _ _ _).symm
  refine ⟨huv, ?_⟩
  change sNorm n (chartStretch n (-1) p) + tNorm n (chartStretch n (-1) p) ≤ 1
  rw [hs, ht, ← mul_add]
  have hpow : (scaleFactor n p) ^ (2 * (-1 : ℤ)) = ((scaleFactor n p) ^ 2)⁻¹ := by
    rw [show (2 : ℤ) * (-1 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  rw [hpow]
  dsimp only [scaleFactor]
  by_cases h0 : max (sNorm n p) (tNorm n p) = 0
  · have hs0 : sNorm n p = 0 := le_antisymm (h0 ▸ le_max_left _ _) (sNorm_nonneg n p)
    have ht0 : tNorm n p = 0 := le_antisymm (h0 ▸ le_max_right _ _) (tNorm_nonneg n p)
    rw [hs0, ht0, add_zero, mul_zero]; norm_num
  · rw [if_neg h0]
    have hmax_pos : 0 < max (sNorm n p) (tNorm n p) :=
      lt_of_le_of_ne (le_max_of_le_left (sNorm_nonneg n p)) (Ne.symm h0)
    have hsum_pos : 0 < sNorm n p + tNorm n p :=
      lt_of_lt_of_le hmax_pos (max_le (le_add_of_nonneg_right (tNorm_nonneg n p))
        (le_add_of_nonneg_left (sNorm_nonneg n p)))
    rw [Real.sq_sqrt (div_nonneg (le_of_lt hsum_pos) (le_of_lt hmax_pos)),
      inv_div, div_mul_cancel₀ _ (ne_of_gt hsum_pos)]
    exact hx

private lemma resStretch_fixes_exceptional (n : ℕ) (ε : ℤ) {x : ResSpace n}
    (hx : x ∈ exceptionalDivisor n) : resStretch n ε x = x := by
  induction x using Quot.ind with | _ p =>
  have hu : chartU n p = 0 := congrArg Prod.fst hx
  have hv : chartV n p = 0 := congrArg (fun r => r.2.1) hx
  have hs0 : sNorm n p = 0 := by
    dsimp [sNorm]; rw [hu, norm_zero, Real.zero_rpow (by positivity)]
  have ht0 : tNorm n p = 0 := by
    dsimp [tNorm]; rw [hv, norm_zero, Real.zero_rpow (by positivity)]
  have hc1 : scaleFactor n p = 1 := by
    simp [scaleFactor, hs0, ht0]
  change Quot.mk (AnRel n) (chartStretch n ε p) = Quot.mk (AnRel n) p
  congr 1
  cases p with | mk k xy =>
  cases xy with | mk a b =>
  dsimp [chartStretch] at hc1 ⊢
  rw [hc1]
  simp

private lemma resStretch_mem_exceptional_iff (n : ℕ) (ε : ℤ) (x : ResSpace n) :
    resStretch n ε x ∈ exceptionalDivisor n ↔ x ∈ exceptionalDivisor n := by
  constructor
  · intro h
    have hfix := resStretch_fixes_exceptional n (-ε) h
    rw [resStretch_inv] at hfix
    rwa [hfix]
  · intro h
    rwa [resStretch_fixes_exceptional n ε h]

private theorem part4_homeomorph {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : { x : ResSpace n // x ∈ resBall n } ≃ₜ { x : ResSpace n // x ∈ plumbing n },
      (∀ x : { x : ResSpace n // x ∈ resBall n },
        x.1 ∈ exceptionalDivisor n ↔ (f x).1 ∈ unionZeroSections n) ∧
      (∀ x : { x : ResSpace n // x ∈ resBall n },
        x.1 ∈ exceptionalDivisor n → (f x).1 = x.1) ∧
      (∀ (lam : Circle) (x : { x : ResSpace n // x ∈ resBall n })
        (hx' : resCircleAct n lam x.1 ∈ resBall n),
        (f ⟨resCircleAct n lam x.1, hx'⟩).1 = resCircleAct n lam (f x).1) := by
  let f : { x : ResSpace n // x ∈ resBall n } ≃ₜ { x : ResSpace n // x ∈ plumbing n } :=
    { toFun := fun x => ⟨resStretch n 1 x.1, resStretch_mem_plumbing hn x.2⟩
      invFun := fun y => ⟨resStretch n (-1) y.1, resStretch_neg_mem_resBall hn y.2⟩
      left_inv := fun x => Subtype.ext (resStretch_inv n 1 x.1)
      right_inv := fun y => Subtype.ext (by simpa using resStretch_inv n (-1) y.1)
      continuous_toFun := ((resStretch_continuous n 1).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((resStretch_continuous n (-1)).comp continuous_subtype_val).subtype_mk _ }
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    rw [← exceptionalDivisor_eq_unionZeroSections hn]
    exact (resStretch_mem_exceptional_iff n 1 x.1).symm
  · intro x hx
    exact resStretch_fixes_exceptional n 1 hx
  · intro lam x hx'
    exact resStretch_circle_equiv n 1 lam x.1

end OMA.S_mo_414270_Proof

theorem OMA.solution : type_of% @OMA.S_mo_414270.main := by
  intro n hn
  refine ⟨OMA.S_mo_414270_Proof.part1_quotient n,
    ⟨OMA.S_mo_414270_Proof.resMap_continuous n,
     OMA.S_mo_414270_Proof.resMap_circle_equiv n,
     OMA.S_mo_414270_Proof.resMap_image_resBall n,
     OMA.S_mo_414270_Proof.resMap_injOn_outside n,
     OMA.S_mo_414270_Proof.exceptionalDivisor_eq_unionZeroSections hn⟩,
    ⟨OMA.S_mo_414270_Proof.circleAct_preserves_resBall n,
     OMA.S_mo_414270_Proof.circleAct_preserves_plumbing hn⟩,
    OMA.S_mo_414270_Proof.part4_homeomorph hn⟩
