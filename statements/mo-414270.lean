import Mathlib

/-!
# Plumbing description of resolution of ADE singularities (`A_n` family)

Source: https://mathoverflow.net/questions/414270

For every `n ≥ 1`, let `G = C_{n+1} ⊂ SU(2)` act on `ℂ²` by `ζ · (z₁, z₂) = (ζ z₁, ζ⁻¹ z₂)`,
let `B ⊂ ℂ²` be the closed unit ball, and `V = B / C_{n+1}` the quotient singularity
`{ (u, v, w) ∈ ℂ³ | u v = w^{n+1}, |u|^{2/(n+1)} + |v|^{2/(n+1)} ≤ 1 }`.
We construct:
- the minimal resolution `r : ResSpace n → ℂ × ℂ × ℂ` by gluing `n + 1` affine charts `ℂ²`
  via the `𝒪_{ℙ¹}(-2)` transitions `(x_{k+1}, y_{k+1}) = (y_k⁻¹, x_k y_k²)`,
- the ball preimage `resBall n = r⁻¹(V)`, the exceptional divisor `exceptionalDivisor n = r⁻¹(0)`,
- the `n` normal disk bundles `diskBundle n i` of `𝒪_{ℙ¹}(-2)` plumbed along the `A_n` Dynkin
  chain exchanging base and fibre directions, giving `plumbing n = ⋃ i, diskBundle n i`,
- the induced `Circle` (`S¹`) actions from scalar multiplication on `ℂ²`,

and state Statements (1) and (2) of MO 414270 for the entire `A_n` family (`n ≥ 1`), including
an `S¹`-equivariant homeomorphism `resBall n ≃ₜ plumbing n` preserving the exceptional divisor /
union of zero sections.
-/

namespace OMA.S_mo_414270

/-- The closed unit ball `B ⊂ ℂ²`. -/
def unitBallC2 : Set (ℂ × ℂ) :=
  { z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 1 }

/-- Action of a `(n + 1)`-th root of unity `ζ ∈ C_{n+1} ⊂ SU(2)` on `ℂ²`. -/
noncomputable def cyclicSU2Action (ζ : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (ζ * z.1, ζ⁻¹ * z.2)

/-- The `C_{n+1}`-invariant map `ℂ² → ℂ³`, `(z₁, z₂) ↦ (z₁^{n+1}, z₂^{n+1}, z₁ z₂)`. -/
def invariantMap (n : ℕ) (z : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (z.1 ^ (n + 1), z.2 ^ (n + 1), z.1 * z.2)

/-- The quotient `V = B / C_{n+1}` embedded in `ℂ³` via `(u, v, w) = (z₁^{n+1}, z₂^{n+1}, z₁ z₂)`. -/
def quotientBallAn (n : ℕ) : Set (ℂ × ℂ × ℂ) :=
  { p | p.1 * p.2.1 = p.2.2 ^ (n + 1) ∧
    ‖p.1‖ ^ ((2 : ℝ) / (n + 1 : ℝ)) + ‖p.2.1‖ ^ ((2 : ℝ) / (n + 1 : ℝ)) ≤ 1 }

/-- The `S¹` circle action induced on `ℂ³` by scalar multiplication `λ · (z₁, z₂) = (λ z₁, λ z₂)`. -/
def circleActQuot (n : ℕ) (lam : Circle) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (lam.1 ^ (n + 1) * p.1, lam.1 ^ (n + 1) * p.2.1, lam.1 ^ 2 * p.2.2)

/-- Disjoint union of the `n + 1` toric affine charts `U_k ≅ ℂ²` (`k = 0, ..., n`) of the minimal
resolution of `ℂ² / C_{n+1}`. -/
abbrev ChartSpace (n : ℕ) : Type :=
  Fin (n + 1) × ℂ × ℂ

/-- Resolution coordinate `u = x_k^{k+1} y_k^k` on chart `U_k`. -/
def chartU (_n : ℕ) (p : ChartSpace _n) : ℂ :=
  p.2.1 ^ (p.1.val + 1) * p.2.2 ^ p.1.val

/-- Resolution coordinate `v = x_k^{n-k} y_k^{n+1-k}` on chart `U_k`. -/
def chartV (n : ℕ) (p : ChartSpace n) : ℂ :=
  p.2.1 ^ (n - p.1.val) * p.2.2 ^ (n + 1 - p.1.val)

/-- Resolution coordinate `w = x_k y_k` on chart `U_k`. -/
def chartW (_n : ℕ) (p : ChartSpace _n) : ℂ :=
  p.2.1 * p.2.2

/-- The resolution map on charts `U_k → ℂ³`. -/
def chartRes (n : ℕ) (p : ChartSpace n) : ℂ × ℂ × ℂ :=
  (chartU n p, chartV n p, chartW n p)

/-- Gluing relation on `ChartSpace n` coming from the `𝒪_{ℙ¹}(-2)` transition maps
`(x_{k+1}, y_{k+1}) = (y_k⁻¹, x_k y_k²)` and their compositions on the torus `(ℂ*)²`. -/
def AnRel (n : ℕ) (p q : ChartSpace n) : Prop :=
  (p.1 = q.1 ∧ p.2 = q.2) ∨
  (q.1.val = p.1.val + 1 ∧ p.2.2 ≠ 0 ∧ q.2.1 = p.2.2⁻¹ ∧ q.2.2 = p.2.1 * p.2.2 ^ 2) ∨
  (p.1.val = q.1.val + 1 ∧ p.2.1 ≠ 0 ∧ q.2.2 = p.2.1⁻¹ ∧ q.2.1 = p.2.2 * p.2.1 ^ 2) ∨
  (p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 ∧
    chartU n p = chartU n q ∧ p.2.1 * p.2.2 = q.2.1 * q.2.2)

/-- Total space of the minimal resolution of `ℂ² / C_{n+1}` with the quotient topology. -/
abbrev ResSpace (n : ℕ) : Type :=
  Quot (AnRel n)

/-- The minimal resolution morphism `r : ResSpace n → ℂ³`. -/
def resMap (n : ℕ) : ResSpace n → ℂ × ℂ × ℂ :=
  Quot.lift (chartRes n) (by
    intro p q hrel
    rcases hrel with ⟨h1, h2⟩ | ⟨hk, hy, hqx, hqy⟩ | ⟨hk, hx, hqy, hqx⟩ |
      ⟨hpx, hpy, hqx, hqy, hu, hw⟩
    · cases p; cases q; dsimp at h1 h2; subst h1; subst h2; rfl
    · have hkn : p.1.val + 1 ≤ n := by omega
      have hu : chartU n p = chartU n q := by
        dsimp [chartU]
        rw [hk, hqx, hqy, mul_pow, ← pow_mul, inv_pow, show p.1.val + 1 + 1 = p.1.val + 2 by omega]
        have hpow : (p.2.2 ^ (2 * (p.1.val + 1))) = p.2.2 ^ (p.1.val + 2) * p.2.2 ^ p.1.val := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp [hy]
      have hv : chartV n p = chartV n q := by
        dsimp [chartV]
        rw [hk, hqx, hqy, mul_pow, ← pow_mul, inv_pow]
        have h1 : n - p.1.val = n + 1 - (p.1.val + 1) := by omega
        have h2 : 2 * (n + 1 - (p.1.val + 1)) = (n - (p.1.val + 1)) + (n + 1 - p.1.val) := by omega
        rw [h1, h2, pow_add]
        field_simp [hy]
      have hw : chartW n p = chartW n q := by
        dsimp [chartW]; rw [hqx, hqy]; field_simp [hy]
      exact Prod.ext hu (Prod.ext hv hw)
    · have hkn : q.1.val + 1 ≤ n := by omega
      have hu : chartU n p = chartU n q := by
        dsimp [chartU]
        rw [hk, hqx, hqy, mul_pow, ← pow_mul, inv_pow, show q.1.val + 1 + 1 = q.1.val + 2 by omega]
        have hpow : (p.2.1 ^ (2 * (q.1.val + 1))) = p.2.1 ^ (q.1.val + 2) * p.2.1 ^ q.1.val := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp [hx]
      have hv : chartV n p = chartV n q := by
        dsimp [chartV]
        rw [hk, hqx, hqy, mul_pow, ← pow_mul, inv_pow]
        have h1 : n - q.1.val = n + 1 - (q.1.val + 1) := by omega
        have h2 : 2 * (n - q.1.val) = (n - (q.1.val + 1)) + (n + 1 - q.1.val) := by omega
        rw [h1, ← h1, h2, pow_add]
        field_simp [hx]
      have hw : chartW n p = chartW n q := by
        dsimp [chartW]; rw [hqx, hqy]; field_simp [hx]
      exact Prod.ext hu (Prod.ext hv hw)
    · have huvp : chartU n p * chartV n p = (chartW n p) ^ (n + 1) := by
        dsimp [chartU, chartV, chartW]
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
      have huvq : chartU n q * chartV n q = (chartW n q) ^ (n + 1) := by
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
      have hup0 : chartU n p ≠ 0 := by
        dsimp [chartU]
        exact mul_ne_zero (pow_ne_zero _ hpx) (pow_ne_zero _ hpy)
      have hv : chartV n p = chartV n q := by
        apply mul_left_cancel₀ hup0
        rw [huvp, hu, huvq]
        dsimp [chartW]
        rw [hw]
      exact Prod.ext hu (Prod.ext hv hw))

/-- The `S¹` action on chart coordinates: `λ · (x_k, y_k) = (λ^{n+1-2k} x_k, λ^{2k+1-n} y_k)`. -/
noncomputable def chartCircleAct (n : ℕ) (lam : Circle) (p : ChartSpace n) : ChartSpace n :=
  (p.1,
   lam.1 ^ ((n : ℤ) + 1 - 2 * (p.1.val : ℤ)) * p.2.1,
   lam.1 ^ (2 * (p.1.val : ℤ) + 1 - (n : ℤ)) * p.2.2)

/-- The induced `S¹` action on the minimal resolution `ResSpace n`. -/
noncomputable def resCircleAct (n : ℕ) (lam : Circle) : ResSpace n → ResSpace n :=
  Quot.lift (fun p => Quot.mk (AnRel n) (chartCircleAct n lam p)) (by
    intro p q hrel
    let z : ℂ := lam.1
    have hlam0 : z ≠ 0 := by
      intro h0
      have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp lam.2
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hzpow_pow : ∀ (e : ℤ) (m : ℕ), (z ^ e) ^ m = z ^ (e * (m : ℤ)) := fun e m => by
      rw [← zpow_natCast (z ^ e), ← zpow_mul]
    apply Quot.sound
    rcases hrel with ⟨h1, h2⟩ | ⟨hk, hy, hqx, hqy⟩ | ⟨hk, hx, hqy, hqx⟩ |
      ⟨hpx, hpy, hqx, hqy, hu, hw⟩
    · left
      cases p; cases q; dsimp at h1 h2; subst h1; subst h2; exact ⟨rfl, rfl⟩
    · right; left
      refine ⟨hk, mul_ne_zero (zpow_ne_zero _ hlam0) hy, ?_, ?_⟩
      · dsimp [chartCircleAct]
        change z ^ ((n : ℤ) + 1 - 2 * q.1.val) * q.2.1 =
          (z ^ (2 * (p.1.val : ℤ) + 1 - n) * p.2.2)⁻¹
        rw [hqx, mul_inv, ← zpow_neg]
        congr 2
        omega
      · dsimp [chartCircleAct]
        change z ^ (2 * (q.1.val : ℤ) + 1 - n) * q.2.2 =
          (z ^ ((n : ℤ) + 1 - 2 * p.1.val) * p.2.1) *
            (z ^ (2 * (p.1.val : ℤ) + 1 - n) * p.2.2) ^ 2
        rw [hqy, mul_pow, hzpow_pow]
        have hexp :
            (2 * (q.1.val : ℤ) + 1 - n) =
            ((n : ℤ) + 1 - 2 * p.1.val) + (2 * (p.1.val : ℤ) + 1 - n) * (2 : ℕ) := by
          push_cast; omega
        rw [hexp, zpow_add₀ hlam0]
        ring
    · right; right; left
      refine ⟨hk, mul_ne_zero (zpow_ne_zero _ hlam0) hx, ?_, ?_⟩
      · dsimp [chartCircleAct]
        change z ^ (2 * (q.1.val : ℤ) + 1 - n) * q.2.2 =
          (z ^ ((n : ℤ) + 1 - 2 * p.1.val) * p.2.1)⁻¹
        rw [hqy, mul_inv, ← zpow_neg]
        congr 2
        omega
      · dsimp [chartCircleAct]
        change z ^ ((n : ℤ) + 1 - 2 * q.1.val) * q.2.1 =
          (z ^ (2 * (p.1.val : ℤ) + 1 - n) * p.2.2) *
            (z ^ ((n : ℤ) + 1 - 2 * p.1.val) * p.2.1) ^ 2
        rw [hqx, mul_pow, hzpow_pow]
        have hexp :
            ((n : ℤ) + 1 - 2 * (q.1.val : ℤ)) =
            (2 * (p.1.val : ℤ) + 1 - n) + ((n : ℤ) + 1 - 2 * p.1.val) * (2 : ℕ) := by
          push_cast; omega
        rw [hexp, zpow_add₀ hlam0]
        ring
    · right; right; right
      refine ⟨mul_ne_zero (zpow_ne_zero _ hlam0) hpx,
        mul_ne_zero (zpow_ne_zero _ hlam0) hpy,
        mul_ne_zero (zpow_ne_zero _ hlam0) hqx,
        mul_ne_zero (zpow_ne_zero _ hlam0) hqy, ?_, ?_⟩
      · have hUact : ∀ r : ChartSpace n,
            chartU n (chartCircleAct n lam r) = z ^ (n + 1) * chartU n r := by
          intro r
          dsimp [chartU, chartCircleAct]
          change (z ^ ((n : ℤ) + 1 - 2 * r.1.val) * r.2.1) ^ (r.1.val + 1) *
              (z ^ (2 * (r.1.val : ℤ) + 1 - n) * r.2.2) ^ r.1.val =
              z ^ (n + 1) * (r.2.1 ^ (r.1.val + 1) * r.2.2 ^ r.1.val)
          rw [mul_pow, mul_pow, hzpow_pow, hzpow_pow]
          have h1 : z ^ (((n : ℤ) + 1 - 2 * r.1.val) * (r.1.val + 1 : ℕ)) *
              z ^ ((2 * (r.1.val : ℤ) + 1 - n) * (r.1.val : ℕ)) = z ^ (n + 1) := by
            rw [← zpow_add₀ hlam0, ← zpow_natCast z (n + 1)]
            congr 1
            push_cast
            ring
          calc _ = (z ^ (((n : ℤ) + 1 - 2 * r.1.val) * (r.1.val + 1 : ℕ)) *
                z ^ ((2 * (r.1.val : ℤ) + 1 - n) * (r.1.val : ℕ))) *
                (r.2.1 ^ (r.1.val + 1) * r.2.2 ^ r.1.val) := by ring
            _ = _ := by rw [h1]
        rw [hUact p, hUact q, hu]
      · have hWact : ∀ r : ChartSpace n,
            (chartCircleAct n lam r).2.1 * (chartCircleAct n lam r).2.2 =
              z ^ (2 : ℤ) * (r.2.1 * r.2.2) := by
          intro r
          dsimp [chartCircleAct]
          change (z ^ ((n : ℤ) + 1 - 2 * r.1.val) * r.2.1) *
              (z ^ (2 * (r.1.val : ℤ) + 1 - n) * r.2.2) = z ^ (2 : ℤ) * (r.2.1 * r.2.2)
          have h1 : z ^ ((n : ℤ) + 1 - 2 * r.1.val) *
              z ^ (2 * (r.1.val : ℤ) + 1 - n) = z ^ (2 : ℤ) := by
            rw [← zpow_add₀ hlam0]
            congr 1
            ring
          calc _ = (z ^ ((n : ℤ) + 1 - 2 * r.1.val) *
                z ^ (2 * (r.1.val : ℤ) + 1 - n)) * (r.2.1 * r.2.2) := by ring
            _ = _ := by rw [h1]
        rw [hWact p, hWact q, hw])

/-- The minimal resolution of the unit ball quotient: `Ṽ = r⁻¹(V) ⊂ ResSpace n`. -/
def resBall (n : ℕ) : Set (ResSpace n) :=
  { x | resMap n x ∈ quotientBallAn n }

/-- The exceptional divisor `Σ = r⁻¹(0) ⊂ ResSpace n`. -/
def exceptionalDivisor (n : ℕ) : Set (ResSpace n) :=
  { x | resMap n x = (0, 0, 0) }

/-- The `i`-th rational `(-2)`-curve `S_i ≅ ℙ¹` (zero section of `D_i`) in `ResSpace n`. -/
def zeroSection (n : ℕ) (i : Fin n) : Set (ResSpace n) :=
  { x | (∃ y : ℂ, x = Quot.mk (AnRel n) (⟨i.val, by omega⟩, 0, y)) ∨
        (∃ w : ℂ, x = Quot.mk (AnRel n) (⟨i.val + 1, by omega⟩, w, 0)) }

/-- The union of the zero sections of `D_0, ..., D_{n-1}`. -/
def unionZeroSections (n : ℕ) : Set (ResSpace n) :=
  ⋃ i : Fin n, zeroSection n i

/-- The normal unit disk bundle `D_i` of `S_i` (`𝒪_{ℙ¹}(-2)` unit disk bundle) in `ResSpace n`,
covered by the two trivialized bidisks `|x_i| ≤ 1, |y_i| ≤ 1` and `|x_{i+1}| ≤ 1, |y_{i+1}| ≤ 1`. -/
def diskBundle (n : ℕ) (i : Fin n) : Set (ResSpace n) :=
  { x | (∃ p : ℂ × ℂ, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧
          x = Quot.mk (AnRel n) (⟨i.val, by omega⟩, p.1, p.2)) ∨
        (∃ p : ℂ × ℂ, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧
          x = Quot.mk (AnRel n) (⟨i.val + 1, by omega⟩, p.1, p.2)) }

/-- The plumbing `N` of the `n` disk bundles `D_0, ..., D_{n-1}` along the `A_n` Dynkin chain,
where adjacent bundles `D_i` and `D_{i+1}` are glued along the bidisk `{ |x_{i+1}| ≤ 1, |y_{i+1}| ≤ 1 }`
with base and fibre directions exchanged. -/
def plumbing (n : ℕ) : Set (ResSpace n) :=
  ⋃ i : Fin n, diskBundle n i

/-- Main theorem (MO 414270 for the entire `A_n` ADE family, all `n ≥ 1`):
1. `V = B / C_{n+1}` is identified with `quotientBallAn n` via the `S¹`-equivariant `C_{n+1}`-invariant map.
2. `r : resBall n → quotientBallAn n` is a continuous `S¹`-equivariant minimal resolution whose
   exceptional divisor `r⁻¹(0)` equals the union of the zero sections `S_i` (`i = 0, ..., n - 1`).
3. Both `resBall n` and the plumbing `plumbing n` are `S¹`-invariant.
4. There exists an `S¹`-equivariant homeomorphism `f : resBall n ≃ₜ plumbing n` sending the
   exceptional divisor onto the union of the zero sections (fixing it pointwise). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      -- (1) Quotient B / C_{n+1}
      (invariantMap n '' unitBallC2 = quotientBallAn n ∧
        (∀ z w : ℂ × ℂ, invariantMap n z = invariantMap n w ↔
          ∃ ζ : ℂ, ζ ^ (n + 1) = 1 ∧ w = cyclicSU2Action ζ z) ∧
        (∀ (lam : Circle) (z : ℂ × ℂ),
          invariantMap n (lam.1 * z.1, lam.1 * z.2) = circleActQuot n lam (invariantMap n z))) ∧
      -- (2) Minimal resolution properties
      (Continuous (resMap n) ∧
        (∀ (lam : Circle) (x : ResSpace n),
          resMap n (resCircleAct n lam x) = circleActQuot n lam (resMap n x)) ∧
        resMap n '' resBall n = quotientBallAn n ∧
        Set.InjOn (resMap n) (resBall n \ exceptionalDivisor n) ∧
        exceptionalDivisor n = unionZeroSections n) ∧
      -- (3) S¹-invariance of Ṽ and N
      ((∀ (lam : Circle) (x : ResSpace n), x ∈ resBall n → resCircleAct n lam x ∈ resBall n) ∧
        (∀ (lam : Circle) (x : ResSpace n), x ∈ plumbing n → resCircleAct n lam x ∈ plumbing n)) ∧
      -- (4) S¹-equivariant homeomorphism Ṽ ≃ₜ N sending Σ to union of zero sections
      (∃ f : { x : ResSpace n // x ∈ resBall n } ≃ₜ { x : ResSpace n // x ∈ plumbing n },
        (∀ x : { x : ResSpace n // x ∈ resBall n },
          x.1 ∈ exceptionalDivisor n ↔ (f x).1 ∈ unionZeroSections n) ∧
        (∀ x : { x : ResSpace n // x ∈ resBall n },
          x.1 ∈ exceptionalDivisor n → (f x).1 = x.1) ∧
        (∀ (lam : Circle) (x : { x : ResSpace n // x ∈ resBall n })
          (hx' : resCircleAct n lam x.1 ∈ resBall n),
          (f ⟨resCircleAct n lam x.1, hx'⟩).1 = resCircleAct n lam (f x).1)) := by
  sorry

end OMA.S_mo_414270
