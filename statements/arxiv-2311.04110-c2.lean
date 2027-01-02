-- corrects: arxiv-2311.04110
import Mathlib

/-!
# Values of the elliptic gamma function are units in ray class fields of complex cubic fields

Source: https://arxiv.org/abs/2311.04110 (version 2), Section 2.3, Conjecture: for L = f b⁻¹ and
h = λ/q with λ admissible, "(1) The number Γ_{a,h}(L) only depends on L and a, and is the image in
ℂ of a unit u_{L,a} in O_{K(f)}^×. (2) If w is an archimedean place of K(f) above the real embedding
of K, then |u_{L,a}|_w = 1. (3) For any c ∈ I(f) we have the reciprocity law
σ_c(u_{L,a}) = u_{c⁻¹L,a}."

**What was wrong.** The statement was the cubic equation of ζ₇ + ζ₇⁻¹ from the example in Section
2.4.

**What changed.** The conjecture is stated, with the definitions of Sections 2.1 to 2.3.

Notes.
* K is a cubic field with a real embedding σR and a non-real embedding σC. F is the narrow ray
  class field K(f), and it is totally complex. ι : F → ℂ extends σC.
* `IsRayClassField`: F / K is abelian, and for every prime p of K that does not divide f, the
  Frobenius at p is trivial if and only if p = (α) with α ≡ 1 mod f and σR(α) > 0. K(f) has this
  property by class field theory, and the property determines the field, because a Galois extension
  is determined by the primes that split completely in it.
* a is an ideal whose norm N is a prime that does not divide 6 N(f), and q is the smallest positive
  integer in f. An element λ of L is admissible if λ/q - 1 ∈ L, and λ/N is in a⁻¹L and generates
  a⁻¹L / L. This quotient has the prime order N, so that "λ/N is not in L" is enough.
* ε is the generator with σR(ε) ∈ (0, 1) of the group of units ≡ 1 mod f that are positive at σR.
* Lemma 2.1: a linear form on K is δ ↦ Tr(θ δ) with θ ∈ K. The form a_λ vanishes on λ and ε⁻¹λ.
  This determines θ up to a rational factor, and the condition x ∈ U_a says that σR(θ) < 0, by the
  orientation of K ⊗ ℝ = ℝ × ℂ. The form b = ε a is δ ↦ Tr(θ ε⁻¹ δ). Only the signs of a and b are
  used, so θ need not be primitive.
* γ generates L ∩ ℚλ, with the sign for which Im(β/γ) > 0 if a(β) = 0 and b(β) > 0. This is the
  sign of (2.2), by (2.5) and (2.6). For the lattice a⁻¹L the generator is γ/N.
* `ellGamma` is the function Γ_{a,b}(w, x; L) of (2.4), where x is the restriction of σC to L. The
  factors depend only on the class of δ modulo ℤγ. So they are indexed by the classes c of K modulo
  ℤγ, with the representative `c.out`, and a class outside the cone or outside L has the factor 1.
  The products converge absolutely.
* Definition 2.3 and (2.13): Γ_{a,h}(L) is the value for a⁻¹L at w = σC(λ)/q, divided by the N-th
  power of the value for L.
* The units are indexed by b instead of L = f b⁻¹. In (3) it is enough to take prime ideals c, since
  the two sides are multiplicative in c, and c⁻¹L = f (b c)⁻¹.
* A program with these definitions gives the values that the source prints in Section 2.4 (the
  field of x³ - x² + 5x + 1, f of norm 3, a of norm 5): Γ_{a,h}(f)⁻¹ = -1.3795863226... +
  2.0250077123... i and Γ_{a,h}(f b⁻¹)⁻¹ = 1.3269203008... - 1.2639106201... i.
* Later papers (arXiv:2610.10365 and arXiv:2611.33349) prove that Γ_{a,h}(L) does not depend on h.
  The other assertions are open.
-/

namespace OMA.S_arxiv_2311_04110_c2

open NumberField nonZeroDivisors

/-- The lattice f b⁻¹ in K. -/
noncomputable def lattice {K : Type} [Field K] [NumberField K] (f b : Ideal (𝓞 K)) :
    FractionalIdeal (𝓞 K)⁰ K :=
  (f : FractionalIdeal (𝓞 K)⁰ K) * (b : FractionalIdeal (𝓞 K)⁰ K)⁻¹

/-- The prime ideal p = (α) with α ≡ 1 mod f and σR(α) > 0. -/
def IsPositivePrincipal {K : Type} [Field K] [NumberField K] (σR : K →+* ℝ)
    (f p : Ideal (𝓞 K)) : Prop :=
  ∃ α : 𝓞 K, p = Ideal.span {α} ∧ α - 1 ∈ f ∧ 0 < σR (α : K)

/-- s is a Frobenius element at the prime ideal p of K. -/
def IsFrobenius {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (p : Ideal (𝓞 K)) (s : F ≃ₐ[K] F) : Prop :=
  ∃ P : Ideal (𝓞 F), P.IsPrime ∧ P.comap (algebraMap (𝓞 K) (𝓞 F)) = p ∧
    ∀ x y : 𝓞 F, (y : F) = s (x : F) → y - x ^ Ideal.absNorm p ∈ P

/-- F is the narrow ray class field of K of conductor f. -/
def IsRayClassField {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (σR : K →+* ℝ) (f : Ideal (𝓞 K)) : Prop :=
  IsGalois K F ∧ (∀ s t : F ≃ₐ[K] F, s * t = t * s) ∧
    ∀ p : Ideal (𝓞 K), p.IsPrime → p ≠ ⊥ → IsCoprime p f →
      ∀ s : F ≃ₐ[K] F, IsFrobenius p s → (s = 1 ↔ IsPositivePrincipal σR f p)

/-- ε generates the group of the units ≡ 1 mod f that are positive at σR, and σR(ε) < 1. -/
def IsUnitGenerator {K : Type} [Field K] [NumberField K] (σR : K →+* ℝ) (f : Ideal (𝓞 K))
    (ε : (𝓞 K)ˣ) : Prop :=
  (ε : 𝓞 K) - 1 ∈ f ∧ 0 < σR ((ε : 𝓞 K) : K) ∧ σR ((ε : 𝓞 K) : K) < 1 ∧
    ∀ u : (𝓞 K)ˣ, (u : 𝓞 K) - 1 ∈ f → 0 < σR ((u : 𝓞 K) : K) → ∃ n : ℤ, u = ε ^ n

/-- λ is an admissible element for the lattice L, where N is the norm of a. -/
def IsAdmissible {K : Type} [Field K] [NumberField K] (a : Ideal (𝓞 K)) (q : ℕ)
    (L : FractionalIdeal (𝓞 K)⁰ K) (l : K) : Prop :=
  l / (q : K) - 1 ∈ L ∧
    l / (Ideal.absNorm a : K) ∈ (a : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * L ∧
    l / (Ideal.absNorm a : K) ∉ L

open scoped Classical in
/-- The function (2.4) at w and at x = σC, for the lattice M, the vector γ and the linear forms
δ ↦ Tr(θ δ) and δ ↦ Tr(η δ). -/
noncomputable def ellGamma {K : Type} [Field K] [NumberField K] (σC : K →+* ℂ)
    (M : FractionalIdeal (𝓞 K)⁰ K) (θ η γ : K) (w : ℂ) : ℂ :=
  (∏' c : K ⧸ AddSubgroup.zmultiples γ,
    if c.out ∈ M ∧ 0 < Algebra.trace ℚ K (θ * c.out) ∧ Algebra.trace ℚ K (η * c.out) ≤ 0 then
      1 - Complex.exp (-(2 * Real.pi * Complex.I * (σC c.out - w) / σC γ)) else 1) /
  ∏' c : K ⧸ AddSubgroup.zmultiples γ,
    if c.out ∈ M ∧ Algebra.trace ℚ K (θ * c.out) ≤ 0 ∧ 0 < Algebra.trace ℚ K (η * c.out) then
      1 - Complex.exp (2 * Real.pi * Complex.I * (σC c.out - w) / σC γ) else 1

/-- v is the number Γ_{a,h}(L) with h = λ/q. -/
def IsGammaValue {K : Type} [Field K] [NumberField K] (σR : K →+* ℝ) (σC : K →+* ℂ)
    (f a : Ideal (𝓞 K)) (q : ℕ) (L : FractionalIdeal (𝓞 K)⁰ K) (l : K) (v : ℂ) : Prop :=
  ∃ (ε : (𝓞 K)ˣ) (θ η γ : K), IsUnitGenerator σR f ε ∧
    θ = η * ((ε : 𝓞 K) : K) ∧ σR θ < 0 ∧
    Algebra.trace ℚ K (θ * l) = 0 ∧ Algebra.trace ℚ K (η * l) = 0 ∧
    γ ≠ 0 ∧ γ ∈ L ∧ (∃ t : ℚ, l = (t : K) * γ) ∧
    (∀ t : ℚ, (t : K) * γ ∈ L → ∃ n : ℤ, t = n) ∧
    (∀ β : K, Algebra.trace ℚ K (θ * β) = 0 → 0 < Algebra.trace ℚ K (η * β) →
      0 < (σC β / σC γ).im) ∧
    v = ellGamma σC ((a : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * L) θ η (γ / (Ideal.absNorm a : K))
        (σC l / q) /
      ellGamma σC L θ η γ (σC l / q) ^ Ideal.absNorm a

/-- The conjecture on elliptic units for complex cubic fields. -/
theorem main : ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (σR : K →+* ℝ) (σC : K →+* ℂ) (ι : F →+* ℂ) (f a : Ideal (𝓞 K)) (q : ℕ),
    Module.finrank ℚ K = 3 → (∃ x : K, (σC x).im ≠ 0) →
    (∀ x : K, ι (algebraMap K F x) = σC x) →
    f ≠ ⊥ → IsRayClassField (F := F) σR f → (∀ φ : F →+* ℂ, ∃ x : F, (φ x).im ≠ 0) →
    (Ideal.absNorm a).Prime → (Ideal.absNorm a).Coprime (6 * Ideal.absNorm f) →
    IsLeast {n : ℕ | 0 < n ∧ (n : 𝓞 K) ∈ f} q →
    ∃ u : Ideal (𝓞 K) → (𝓞 F)ˣ, ∀ b : Ideal (𝓞 K), b ≠ ⊥ → IsCoprime f b →
      (∀ l : K, IsAdmissible a q (lattice f b) l →
        IsGammaValue σR σC f a q (lattice f b) l (ι ((u b : 𝓞 F) : F))) ∧
      (∀ φ : F →+* ℂ, (∀ x : K, (φ (algebraMap K F x)).im = 0) → ‖φ ((u b : 𝓞 F) : F)‖ = 1) ∧
      ∀ c : Ideal (𝓞 K), c.IsPrime → c ≠ ⊥ → IsCoprime c f →
        ∀ s : F ≃ₐ[K] F, IsFrobenius c s → s ((u b : 𝓞 F) : F) = ((u (b * c) : 𝓞 F) : F) := by
  sorry

end OMA.S_arxiv_2311_04110_c2
