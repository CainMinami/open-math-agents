import OMAStatements.S_mo_242037_c2

open OMA.S_mo_242037_c2 Real
open scoped ContDiff

namespace Slab
variable {n : ℕ}

private theorem frequency (i j : Fin n) (p : ℝ) (hp : p ≠ 0) (hd : i = j → p < 0) :
    ∃ v : Fin n → ℝ, v i ≠ 0 ∧ (∑ k, v k ^ 2) ≠ 0 ∧
      (∑ k, v k ^ 2)^2 = -p * v i * v j := by
  by_cases hij : i = j
  · subst j
    have h := hd rfl
    let a := √(-p)
    have ha : a ^ 2 = -p := Real.sq_sqrt (by linarith)
    have hn : a ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    refine ⟨fun k => if k = i then a else 0, ?_⟩
    simp [ite_pow, hn, ha, hp]
    nlinarith [congrArg (fun t : ℝ => t * (-p)) ha]
  suffices ∃ a b : ℝ, a ≠ 0 ∧ b ^ 2 = a ^ 2 ∧ (a ^ 2 + b ^ 2)^2 = -p * a * b by
    obtain ⟨a,b,ha,hb,he⟩ := this
    let v := fun k => if k = i then a else if k = j then b else 0
    have hs : (∑ k, v k ^ 2) = a ^ 2 + b ^ 2 := by
      have ht (k : Fin n) : v k ^ 2 = (if k = i then a^2 else 0) +
          (if k = j then b^2 else 0) := by
        by_cases h : k = i
        · subst k; simp [v, hij]
        · simp [v, h, ite_pow]
      simp_rw [ht, Finset.sum_add_distrib]
      simp
    refine ⟨v, by simpa [v], ?_, ?_⟩
    · rw [hs, hb]; positivity
    · rw [hs]; simpa [v, Ne.symm hij] using he
  rcases lt_or_gt_of_ne hp with h | h
  · let a := √(-p/4)
    have ha : a ^ 2 = -p/4 := Real.sq_sqrt (by linarith)
    refine ⟨a,a,(Real.sqrt_pos.2 (by linarith)).ne',rfl,?_⟩
    linear_combination 4 * a^2 * ha
  · let a := √(p/4)
    have ha : a ^ 2 = p/4 := Real.sq_sqrt (by linarith)
    refine ⟨a,-a,(Real.sqrt_pos.2 (by linarith)).ne',by ring,?_⟩
    linear_combination 4 * a^2 * ha

private theorem second (L : (Fin n → ℝ) →L[ℝ] ℝ) (i j : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (partialDeriv j (fun y => c * sin (L y))) x =
      -c * sin (L x) * L (Pi.single i 1) * L (Pi.single j 1) := by
  have first : partialDeriv j (fun y => c * sin (L y)) =
      fun y => c * (cos (L y) * L (Pi.single j 1)) := by
    funext y
    unfold partialDeriv lineDeriv
    simp only [map_add, map_smul, smul_eq_mul]
    simp
  rw [first]
  unfold partialDeriv lineDeriv
  simp only [map_add, map_smul, smul_eq_mul]
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (L (Pi.single i 1))).const_add
    (L x)).cos.mul_const (L (Pi.single j 1))).const_mul c
  rw [h.deriv, zero_mul, add_zero]
  ring

private theorem smooth (L : (Fin n → ℝ) →L[ℝ] ℝ) (hs : Function.Surjective L)
    (hf : ∀ x, x ∈ frontier (L ⁻¹' Set.Ioo 0 π) ↔ L x = 0 ∨ L x = π) :
    HasSmoothBoundary (L ⁻¹' Set.Ioo 0 π) := by
  let g := fun x => π - L x
  refine ⟨fun x => L x * g x, L.contDiff.mul (contDiff_const.sub L.contDiff), ?_, ?_, ?_⟩
  · intro x
    change 0 < L x ∧ L x < π ↔ 0 < L x * (π - L x)
    rw [mul_pos_iff]
    have := Real.pi_pos
    constructor
    · rintro ⟨a,b⟩; exact Or.inl ⟨a, by linarith⟩
    · rintro (⟨a,b⟩ | ⟨a,b⟩) <;> constructor <;> linarith
  · intro x
    simp [hf, g, sub_eq_zero, eq_comm (a := π)]
  · intro x hx
    obtain ⟨y,hy⟩ := hs 1
    have hd := L.differentiableAt (x := x)
    have hg : DifferentiableAt ℝ g x := (differentiableAt_const π).sub hd
    change fderiv ℝ ((⇑L) * g) x ≠ 0
    rw [fderiv_mul hd hg, L.fderiv]
    have dg : fderiv ℝ g x = -L := by
      change fderiv ℝ ((fun _ : Fin n → ℝ => π) - ⇑L) x = -L
      rw [fderiv_sub (differentiableAt_const π) hd, L.fderiv]
      change fderiv ℝ (Function.const (Fin n → ℝ) π) x - L = -L
      rw [fderiv_const, Pi.zero_apply, zero_sub]
    rw [dg]
    intro he
    have t := DFunLike.congr_fun he y
    rcases (hf x).mp hx with h | h <;> simp [g, h, hy, Real.pi_ne_zero] at t

end Slab

open Slab in
theorem OMA.solution : type_of% @OMA.S_mo_242037_c2.main := by
  intro n i j C₀ C₁ h₀ h₁ hd
  obtain ⟨v, hi, hq, he⟩ := frequency i j (C₀ * C₁) (mul_ne_zero h₀ h₁) hd
  let q := ∑ k, v k ^ 2
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ∑ k, v k •
    (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)
  have hL (k : Fin n) : L (Pi.single k 1) = v k := by
    simp [L, Pi.single_apply]
  have hs : Function.Surjective L := by
    intro t
    refine ⟨(t / v i) • Pi.single i 1, ?_⟩
    rw [map_smul, hL, smul_eq_mul, div_mul_cancel₀ _ hi]
  have hf (x) : x ∈ frontier (L ⁻¹' Set.Ioo 0 π) ↔ L x = 0 ∨ L x = π := by
    rw [← (L.isOpenMap hs).preimage_frontier_eq_frontier_preimage L.continuous,
      frontier_Ioo Real.pi_pos]
    rfl
  obtain ⟨z,hz⟩ := hs (π / 2)
  have hz' : z ∈ L ⁻¹' Set.Ioo 0 π := by
    rw [Set.mem_preimage, hz, Set.mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  have lap (c : ℝ) (x : Fin n → ℝ) :
      laplacian (fun y => c * sin (L y)) x = -c * sin (L x) * q := by
    unfold laplacian q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [second, hL]
    ring
  refine ⟨L ⁻¹' Set.Ioo 0 π, fun x => C₀ * sin (L x), fun x => -q * sin (L x),
    isOpen_Ioo.preimage L.continuous, ⟨z,hz'⟩,
    (convex_Ioo 0 π).linear_preimage L.toLinearMap,
    ⟨0, (hf 0).mpr (.inl (map_zero L))⟩, smooth L hs hf,
    contDiff_const.mul L.contDiff.sin, contDiff_const.mul L.contDiff.sin,
    ⟨z,hz',by simp [hz, h₀]⟩, ⟨z,hz',by simp [hz, q, hq]⟩, ?_, ?_, ?_⟩
  · intro x hx
    rcases (hf x).mp hx with h | h <;> simp [h]
  · intro x _
    rw [lap, second, hL, hL]
    change q ^ 2 = _ at he
    linear_combination sin (L x) * he
  · intro x _
    rw [lap]
    ring
