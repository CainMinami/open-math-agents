import OMAStatements.S_mo_484851_c2
/-
# Proof sketch

Notation: `e(t) = exp(2πit)`, `q = d q₁`, `r = d r₁`, `L = q₁ r = q r₁`, `r₁ v + q₁ u = 1`,
`τ = τ(χ) = ∑_{a<q} χ(a) e(a/q)`, `F̂ = 𝓕 F`.

1. Reindexing. Since `F` vanishes on `(-∞, 0)`, the sum over `n ∈ ℕ` equals the sum over `n ∈ ℤ`.
   The integers `n ≡ b (mod r)` are exactly `n = b + r s`, `s ∈ ℤ`, and writing `s = t + q₁ m`
   with `0 ≤ t < q₁` splits them into the classes `n = b + r t + L m`. As `q ∣ L`,
   `χ(b + r t + L m) = χ(b + r t)`. So the sum is `∑_{t<q₁} χ(b + r t) ∑_{m ∈ ℤ} F((b + r t + L m)/X)`
   (all series converge absolutely because `F` is Schwartz).
2. Poisson summation (Mathlib's `SchwartzMap.tsum_eq_tsum_fourier`) for the Schwartz function
   `g(y) = F(L y / X)` at the point `x₀/L`, `x₀ = b + r t`, together with `ĝ(k) = (X/L) F̂(k X/L)`,
   gives `∑_m F((x₀ + L m)/X) = (X/L) ∑_{k ∈ ℤ} F̂(k X/L) e(k x₀/L)`. Exchanging the finite `t`-sum
   with the absolutely convergent `k`-sum, the sum is `(X/L) ∑_k F̂(k X/L) G(k)` with
   `G(k) = ∑_{t<q₁} χ(b + r t) e(k(b + r t)/L)`.
3. Evaluation of `G(k)` (finite algebra in `ZMod q`):
   * `e(k(b + r t)/L) = e(k b/L) e(k v (r₁ t)/q₁)`, because `k t = k t (r₁ v + q₁ u)`.
     The map `t ↦ r₁ t` permutes the residues mod `q₁` (its inverse is `t ↦ v t`), so
     `G(k) = e(k b/L) ∑_{w<q₁} χ(b + d w) e(k v w/q₁)`.
   * For primitive `χ`, `∑_{n<q} χ(n) e(m n/q) = χ̄(m) τ` for every integer `m`
     (Mathlib's `gaussSum_mulShift_of_isPrimitive`). With `m_j = k v + j q₁`,
     `S := ∑_{j<d} e(-m_j b/q) ∑_{n<q} χ(n) e(m_j n/q) = τ ∑_{j<d} e(-m_j b/q) χ̄(m_j)`.
   * Also `S = ∑_{n<q} χ(n) ∑_{j<d} e(m_j (n - b)/q)`; shifting `n ↦ n + b` (periodicity mod `q`)
     and writing `n = x + d w` (`x < d`, `w < q₁`) the inner sum is
     `e(k v (x + d w)/q) ∑_{j<d} e(j x/d)`, which is `d e(k v w/q₁)` for `x = 0` and `0` otherwise.
     Hence `S = d ∑_{w<q₁} χ(b + d w) e(k v w/q₁)`.
   * Therefore `G(k) = (τ/d) ∑_{j<d} e(k b/L - m_j b/q) χ̄(m_j)`, and
     `k b/L - m_j b/q = b u k/r - b j/d` because `1 - r₁ v = q₁ u`.
4. Since `(X/L)(1/d) = X/(q r)`, this is the formula in `main`.
   The hypotheses `(q, r) ≠ 1` and `(b, r) = 1` of the question are not needed for the identity
   (it also holds without them); they are kept in `main` because the question has them.

Prior work: the twisted Poisson formula for primitive characters (e.g. N. Elkies, lecture notes
on L-functions, https://people.math.harvard.edu/~elkies/M229.15/lsx.pdf) covers the coprime
situation; in the MathOverflow comments tomos suggests expanding character and progression in
additive characters, and RGM gives the unsimplified Gauss-type sum. No published evaluation of
the non-coprime case was found; the computation above is elementary. Mathlib supplies
`gaussSum_mulShift_of_isPrimitive` and `SchwartzMap.tsum_eq_tsum_fourier`.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

section
open scoped FourierTransform SchwartzMap
open Finset OMA.S_mo_484851_c2

lemma mo851_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ← Complex.exp_add]; push_cast; ring_nf

lemma mo851_range (N : ℕ) [NeZero N] (g : ZMod N → ℂ) : ∑ t ∈ range N, g t = ∑ y, g y :=
  sum_nbij' (↑) ZMod.val (fun _ _ => mem_univ _) (fun y _ => mem_range.2 y.val_lt)
    (fun _ h => ZMod.val_cast_of_lt (mem_range.1 h)) (fun y _ => ZMod.natCast_zmod_val y) fun _ _ => rfl

lemma mo851_dil (F : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : c ≠ 0) : ∃ g : 𝓢(ℝ, ℂ), ⇑g = fun y => F (y / c) :=
  ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)⁻¹) F, rfl⟩

lemma mo851_sum (F : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : c ≠ 0) : Summable fun n : ℤ => F (n / c) := by
  obtain ⟨g, hg⟩ := mo851_dil F hc
  exact (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((g.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)).congr (by simp [hg])

lemma mo851_poisson (F : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ∑' m : ℤ, F ((x + m) / c) = ∑' k : ℤ, c * 𝓕 (⇑F) (k * c) * e (k * x) := by
  obtain ⟨g, hg⟩ := mo851_dil F hc.ne'
  have := g.tsum_eq_tsum_fourier x
  rw [SchwartzMap.fourier_coe, hg] at this
  refine this.trans (tsum_congr fun k => ?_)
  have h : 𝓕 (fun y => F (y / c)) k = c * 𝓕 (⇑F) (k * c) := by
    rw [Real.fourier_real_eq, Real.fourier_real_eq, ← Complex.real_smul]
    have := MeasureTheory.Measure.integral_comp_div
      (fun y => Real.fourierChar (-(y * (k * c))) • F y) c
    rw [abs_of_pos hc] at this
    rw [← this]; congr 1; ext y; congr 3; field_simp
  rw [h, fourier_coe_apply, e]; push_cast; ring_nf

theorem OMA.solution : type_of% @OMA.S_mo_484851_c2.main := by
  intro q r d q₁ r₁ hq hr _ hqd hrd χ hχ _ b _ F hF X hX v u hvu
  have hd0 : 0 < d := pos_of_mul_pos_left (hqd ▸ hq) (Nat.zero_le _)
  have hq₁0 : 0 < q₁ := pos_of_mul_pos_right (hqd ▸ hq) (Nat.zero_le _)
  have hr₁0 : 0 < r₁ := pos_of_mul_pos_right (hrd ▸ hr) (Nat.zero_le _)
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero q₁ := ⟨hq₁0.ne'⟩
  set L : ℝ := q₁ * r with hL
  have hc : 0 < X / L := by positivity
  set φ : ℤ → ℂ := fun n => if (n : ZMod r) = b then χ n * F (n / X) else 0
  have hφs : Summable φ := .of_norm_bounded (mo851_sum F hX.ne').norm fun n => by
    simp only [φ]; split_ifs
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    · simp
  have M1 : ∑' n : ℕ, φ n = ∑' n, φ n := Nat.cast_injective.tsum_eq fun n hn =>
    ⟨n.toNat, Int.toNat_of_nonneg <| not_lt.1 fun h => hn <| by
      simp [φ, hF _ (div_neg_of_neg_of_pos (Int.cast_lt_zero.2 h) hX)]⟩
  let g : Fin q₁ × ℤ → ℤ := fun p => b + r * (Int.divModEquiv q₁).symm p.swap
  have hg : g.Injective := fun _ _ h => Prod.swap_injective <| (Int.divModEquiv q₁).symm.injective <|
    mul_left_cancel₀ (Int.natCast_ne_zero.2 hr.ne') (add_left_cancel h)
  have hsupp : φ.support ⊆ Set.range g := fun n hn => by
    obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b n r).1
      (of_not_not fun h => hn <| if_neg <| Ne.symm h)
    exact ⟨(Int.divModEquiv q₁ s).swap, by
      simp only [g, Prod.swap_swap, Equiv.symm_apply_apply]; linarith⟩
  have hfib (t : Fin q₁) : ∑' m, φ (g (t, m)) =
      χ (b + r * t.1) * ∑' m : ℤ, F (((b + r * t.1) / L + m) / (X / L)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m => ?_
    have h : g (t, m) = b + r * t.1 + q * (r₁ * m) := by
      simp [g, hqd, hrd]; ring
    simp only [φ]
    rw [if_pos (by simp [g]), h]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    congr 2
    rw [hL, hqd, hrd]; push_cast; field_simp
  have hsum (x : ℝ) : Summable fun k : ℤ => (X / L : ℝ) * 𝓕 (⇑F) (k * (X / L)) * e (k * x) := by
    refine .of_norm ?_
    simpa [e, Complex.norm_exp, SchwartzMap.fourier_coe, div_div_eq_mul_div, mul_div_assoc] using
      (mo851_sum (𝓕 F) (c := L / X) (by positivity)).norm.mul_left ‖((X / L : ℝ) : ℂ)‖
  refine (tsum_congr fun n : ℕ => show _ = φ n by simp [φ]).trans (M1.trans ?_)
  rw [← hg.tsum_eq hsupp, Summable.tsum_prod (f := fun p => φ (g p)) (hφs.comp_injective hg), tsum_fintype]
  simp only [hfib, mo851_poisson F hc, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun t _ => (hsum _).mul_left _]
  refine tsum_congr fun k => ?_
  set ψ := ZMod.stdAddChar (N := q)
  have hψ (x : ℤ) : ψ x = e (x / q) := by
    rw [ZMod.stdAddChar_coe, e]; push_cast; ring_nf
  have hτ : tau χ = gaussSum χ ψ := by
    rw [gaussSum, ← mo851_range]
    exact sum_congr rfl fun n _ => by rw [← Int.cast_natCast n, hψ]; simp
  have hbij (H : ZMod q → ℂ) : ∑ t : Fin q₁, H (r * t.1) = ∑ w ∈ range q₁, H (d * w) := by
    have hd (x : ℕ) : (d : ZMod q) * (x : ZMod q₁).val = d * x := by
      rw [ZMod.val_natCast, ← Nat.cast_mul, ← Nat.mul_mod_mul_left, ← hqd, ZMod.natCast_mod, Nat.cast_mul]
    have hu : IsUnit (r₁ : ZMod q₁) := .of_mul_eq_one (v : ZMod q₁) <| by
      simpa using congrArg (Int.cast : ℤ → ZMod q₁) hvu
    have := Fintype.sum_bijective _ hu.unit.mulLeft_bijective (fun y => H (d * (r₁ * y).val))
      (fun y => H (d * y.val)) fun _ => rfl
    simp only [← mo851_range, ← Nat.cast_mul (α := ZMod q₁)] at this
    simp only [hd] at this
    rw [Fin.sum_univ_eq_sum_range fun t => H (r * t), hrd, ← this]
    simp only [Nat.cast_mul, mul_assoc]
  have hvu' : (r₁:ℝ) * v + q₁ * u = 1 := by exact_mod_cast hvu
  have hqR : (q:ℝ) = d * q₁ := by exact_mod_cast hqd
  have hrR : (r:ℝ) = d * r₁ := by exact_mod_cast hrd
  have step1 (t : ℕ) : e (k * ((b + r * t) / L)) = e (k * b / L) * ψ (k * v * (r * t)) := by
    have h : (k:ℝ) * ((b + r * t) / L) =
        k * b / L + ((k * v * (r * t) : ℤ) : ℝ) / q + (k * t * u : ℤ) := by
      rw [hL]; push_cast; rw [hqR, hrR]; field_simp; linear_combination (-(k * t * d * r₁ : ℝ)) * hvu'
    have h1 : e (k * t * u : ℤ) = 1 := Complex.exp_eq_one_iff.2 ⟨k * t * u, by push_cast; ring⟩
    rw [h, mo851_add, mo851_add, h1, mul_one, ← hψ]; push_cast; rfl
  have key (j : ℕ) : e (k * b / L) * ψ (-((k * v + j * q₁) * b)) =
      e (b * u * k / r) * e (-(b * j) / d) := by
    have h := hψ (-((k * v + j * q₁) * b))
    push_cast at h
    rw [h, ← mo851_add, ← mo851_add, hL, hqR, hrR]; congr 1; field_simp
    linear_combination (-(k * b : ℝ)) * hvu'
  have hq0 : (d : ZMod q) * q₁ = 0 := by rw [← Nat.cast_mul, ← hqd, ZMod.natCast_self]
  have step2 : gaussSum χ ψ * ∑ j ∈ range d, ψ (-((k * v + j * q₁) * b)) * χ⁻¹ (k * v + j * q₁) =
      d * ∑ w ∈ range q₁, χ (b + d * w) * ψ (k * v * (d * w)) := by
    have hm (n : ZMod q) : ∑ j ∈ range d, ψ ((k * v + j * q₁) * n) =
        ψ (k * v * n) * ∑ j ∈ range d, ψ (q₁ * n) ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by
        rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]; ring_nf
    calc _ = ∑ n : ZMod q, χ n * ∑ j ∈ range d, ψ ((k * v + j * q₁) * (n - b)) := by
          simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
          rw [mul_left_comm, mul_comm (gaussSum χ ψ), ← gaussSum_mulShift_of_isPrimitive ψ hχ,
            gaussSum, mul_sum]
          refine sum_congr rfl fun n _ => ?_
          rw [AddChar.mulShift_apply, mul_left_comm, ← AddChar.map_add_eq_mul]; ring_nf
      _ = ∑ n ∈ range (q₁ * d), χ (n + b) * ∑ j ∈ range d, ψ ((k * v + j * q₁) * n) := by
          rw [← Equiv.sum_comp (Equiv.addRight (b : ZMod q)), ← mo851_range, mul_comm q₁ d, ← hqd]
          simp
      _ = _ := by
          rw [← Fin.sum_univ_eq_sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
            ← Fin.sum_univ_eq_sum_range, mul_sum]
          refine sum_congr rfl fun w _ => ?_
          have h1 (x : ℕ) : (q₁ : ZMod q) * (x + d * w.1 : ℕ) = (q₁ * x : ℕ) := by
            push_cast; linear_combination (w.1 : ZMod q) * hq0
          simp only [finProdFinEquiv_apply_val, hm, h1]
          rw [Fin.sum_univ_eq_sum_range fun x : ℕ => χ ((x + d * w.1 : ℕ) + b) *
            (ψ (k * v * (x + d * w.1 : ℕ)) * ∑ j ∈ range d, ψ (q₁ * x : ℕ) ^ j),
            sum_eq_single_of_mem 0 (mem_range.2 hd0) fun x hx h0 => ?_]
          · simp; ring_nf
          · have h2 : ψ (q₁ * x : ℕ) ≠ 1 := fun h => h0 <| Nat.eq_zero_of_dvd_of_lt
              (Nat.dvd_of_mul_dvd_mul_left hq₁0 <| by
                rw [mul_comm q₁ d, ← hqd]
                exact (ZMod.natCast_eq_zero_iff _ _).1
                  (ZMod.injective_stdAddChar <| h.trans ψ.map_zero_eq_one.symm))
              (mem_range.1 hx)
            have h3 : ψ (q₁ * x : ℕ) ^ d = 1 := by
              rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc, hq0, zero_mul,
                AddChar.map_zero_eq_one]
            rw [geom_sum_eq h2, h3, sub_self, zero_div, mul_zero, mul_zero]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hC : ((X / L : ℝ) : ℂ) / d = X / (q * r) := by rw [hL, hqd]; push_cast; ring
  rw [sum_congr rfl fun t _ => show _ = ((X / L : ℝ) : ℂ) * 𝓕 (⇑F) (k * X / L) * e (k * b / L) *
      (χ (b + r * t.1) * ψ (k * v * (r * t.1))) by rw [step1, mul_div_assoc]; ring, ← mul_sum,
    hbij fun z => χ (b + z) * ψ (k * v * z), (eq_inv_mul_iff_mul_eq₀ hdC).2 step2.symm, hτ,
    mul_div_right_comm (X:ℂ), ← hC]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  linear_combination ((X:ℂ) / L / d * 𝓕 (⇑F) (k * X / L) * gaussSum χ ψ * χ⁻¹ (k * v + j * q₁)) * key j

end
