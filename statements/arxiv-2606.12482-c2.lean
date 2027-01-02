-- corrects: arxiv-2606.12482
import Mathlib

/-!
Categorical Hopf map, https://arxiv.org/abs/2606.12482
Credit: @Harry-Jing

What the source asks. Ali Khalili Samani, *Categorical Hopf map*, conjectures (Section 6) that the categorical group
`String(3)` is equivalent to the categorical group of symmetries of the categorical Hopf map. The conjecture is
motivated by the classical case, which the thesis singles out and settles first (Remark 6.1 and Construction 6.5):
the group of symmetries of the Hopf map `η : S³ → S²` is the Lie group `Spin^c(3) = Spin(3) ×_{±1} U(1)`, a
non-trivial central extension of `SO(3)` by `U(1)`.

What this edition states. A PARTIAL ANSWER: the classical (decategorified) case just described, not the conjecture.
A symmetry of the Hopf map is, as in Remark 6.1, a pair `(A, ψ)` with `A ∈ SO(3)` and `ψ : S³ → S³` smooth such that
`η ∘ ψ = A ∘ η` and `ψ` preserves the connection form `ζ = -y dx + x dy - w dz + z dw` (equation (19)). The theorem:
1. the symmetries form a group isomorphic to `(Spin(3) × U(1)) / {±(1, 1)}`, the class of `(q, z)` acting on `S³` by
   `p ↦ q p z`; under this isomorphism, for each base point `a` of `S³`, the map `(A, ψ) ↦ (A, ψ a)` is a
   homeomorphism from `Spin^c(3)` onto the fibre product `{(A, b) ∈ SO(3) × S³ | η b = A (η a)}`, which is the
   description of the topology given in Construction 6.5;
2. every rotation `A` is covered by a symmetry `(A, ψ)`, and the symmetries over `A` are exactly the maps `p ↦ ψ p z`
   with `z ∈ U(1)` (a circle's worth of them), so that the group is an extension of `SO(3)` by `U(1)`;
3. this group is not isomorphic to `SO(3) × U(1)`, even as an abstract group.

Whose result. Construction 6.5 of the thesis (https://arxiv.org/abs/2606.12482), which specialises Propositions 4.4.2
and 4.5.3 of Pressley and Segal, *Loop groups*.

What the earlier statement got wrong. It stated only Lemma 5.2 (a morphism of crossed modules sends cocycles to
cocycles), a routine side lemma that mentions neither the Hopf map nor its symmetries.

What is NOT covered. The conjecture itself: nothing is said here about `String(3)`, about the categorical Hopf map, or
about anafunctors and their transformations. The claim of the thesis that `Spin^c(3)` and `SO(3) × U(1)` are not
homeomorphic is not covered either.

Conventions. `S³` is the unit sphere of the quaternions with Mathlib's smooth structure, and `(x, y, z, w)` is the
quaternion `x i + y j + z k + w`, as in Convention 1.1; `Spin(3)` is the group of unit quaternions. `U(1)` is `Circle`,
and `e^{iθ}` is placed in `S³` as `cos θ + (sin θ) k`, as in Remark 5.7. `S²` is the unit sphere of `ℝ³`; the map `η`
is written with values in `ℝ³`. In a symmetry `(A, ψ)` the map `ψ` is only assumed smooth: that it is bijective and
commutes with the action of `U(1)` is part of the conclusion. The product of pairs is
`(A, ψ) (B, φ) = (A B, ψ ∘ φ)`.
-/

namespace OMA.S_arxiv_2606_12482_c2

open scoped Quaternion Manifold ContDiff Matrix

/-- The quaternions have real dimension `3 + 1`; this gives the unit sphere its smooth structure. -/
instance finrankQuaternion : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

/-- The sphere `S³`, as the unit sphere of the quaternions. With quaternion multiplication it is `Spin(3)`. -/
abbrev S3 : Type := Metric.sphere (0 : ℍ[ℝ]) 1

/-- The rotation group `SO(3)`. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The Hopf map `η (x, y, z, w) = (2 (x z + y w), 2 (y z - x w), - x² - y² + z² + w²)`, where `(x, y, z, w)` is the
unit quaternion `x i + y j + z k + w`. Its values lie on the unit sphere `S²` of `ℝ³`. -/
def hopf (p : S3) : Fin 3 → ℝ :=
  ![2 * (p.1.imI * p.1.imK + p.1.imJ * p.1.re),
    2 * (p.1.imJ * p.1.imK - p.1.imI * p.1.re),
    - p.1.imI ^ 2 - p.1.imJ ^ 2 + p.1.imK ^ 2 + p.1.re ^ 2]

/-- The `1`-form `- y dx + x dy - w dz + z dw` on the space `ℝ⁴` of quaternions, at the point `p`, evaluated at the
vector `v`. -/
def ambientForm (p v : ℍ[ℝ]) : ℝ :=
  - p.imJ * v.imI + p.imI * v.imJ - p.re * v.imK + p.imK * v.re

/-- The connection `1`-form `ζ` of the Hopf map: the restriction of `- y dx + x dy - w dz + z dw` to `S³`, that is, its
pull-back along the inclusion of `S³` in the quaternions. -/
noncomputable def connectionForm (p : S3) (v : TangentSpace (𝓡 3) p) : ℝ :=
  ambientForm p.1 (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val : S3 → ℍ[ℝ]) p v)

/-- `(A, ψ)` is a symmetry of the Hopf map: `ψ` is a smooth map from `S³` to itself, it covers the rotation `A` of `S²`
(`η ∘ ψ = A ∘ η`), and it preserves the connection (`ψ^* ζ = ζ`). -/
def IsSymmetry (A : SO3) (ψ : S3 → S3) : Prop :=
  ContMDiff (𝓡 3) (𝓡 3) ∞ ψ ∧
  (∀ p : S3, hopf (ψ p) = A.1 *ᵥ hopf p) ∧
  ∀ (p : S3) (v : TangentSpace (𝓡 3) p),
    connectionForm (ψ p) (mfderiv (𝓡 3) (𝓡 3) ψ p v) = connectionForm p v

/-- The symmetries of the Hopf map, with the product `(A, ψ) (B, φ) = (A B, ψ ∘ φ)`. They are introduced as a
submonoid of the product of `SO(3)` and the monoid of all maps from `S³` to itself; that they form a group is part of
the theorem. -/
def hopfSymmetries : Submonoid (SO3 × Function.End S3) where
  carrier := {s | IsSymmetry s.1 s.2}
  one_mem' := by
    refine ⟨contMDiff_id, fun p => ?_, fun p v => ?_⟩
    · change hopf p = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ hopf p
      rw [Matrix.one_mulVec]
    · change connectionForm p (mfderiv (𝓡 3) (𝓡 3) (id : S3 → S3) p v) = connectionForm p v
      rw [mfderiv_id]
      rfl
  mul_mem' := by
    rintro ⟨A, ψ⟩ ⟨B, φ⟩ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨h1.comp k1, fun p => ?_, fun p v => ?_⟩
    · change hopf (ψ (φ p)) = (A.1 * B.1) *ᵥ hopf p
      rw [← Matrix.mulVec_mulVec]
      exact (h2 (φ p)).trans (congrArg _ (k2 p))
    · change connectionForm (ψ (φ p)) (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ φ : S3 → S3) p v) = connectionForm p v
      rw [mfderiv_comp p (h1.mdifferentiable (by simp) (φ p)) (k1.mdifferentiable (by simp) p)]
      exact (h3 (φ p) _).trans (k3 p v)

/-- The complex number `a + b i` of modulus `1` goes to the quaternion `a + b k`. -/
def circleToQuaternion (z : Circle) : ℍ[ℝ] := ⟨(z : ℂ).re, 0, 0, (z : ℂ).im⟩

/-- The circle `U(1)` inside `S³`, by `a + b i ↦ a + b k`. Right multiplication by these elements is the principal
action of `U(1)` on `S³`. -/
def circleToS3 (z : Circle) : S3 :=
  ⟨circleToQuaternion z, by
    have h := Circle.normSq_coe z
    have k := Quaternion.normSq_eq_norm_mul_self (circleToQuaternion z)
    rw [Quaternion.normSq_def'] at k
    rw [Complex.normSq_apply] at h
    have h' : (circleToQuaternion z).re ^ 2 + (circleToQuaternion z).imI ^ 2 + (circleToQuaternion z).imJ ^ 2 +
        (circleToQuaternion z).imK ^ 2 = 1 := by
      change (z : ℂ).re ^ 2 + 0 ^ 2 + 0 ^ 2 + (z : ℂ).im ^ 2 = 1
      linear_combination h
    exact mem_sphere_zero_iff_norm.2 ((mul_self_eq_one_iff.1 (k.symm.trans h')).resolve_right
      fun h0 => by linarith [norm_nonneg (circleToQuaternion z)])⟩

/-- The subgroup `{(1, 1), (-1, -1)}` of `Spin(3) × U(1)`. -/
noncomputable def signs : Subgroup (S3 × Circle) := Subgroup.zpowers (-1, -1)

/-- The subgroup `{(1, 1), (-1, -1)}` is central, hence normal. -/
instance signsNormal : signs.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hc : Commute g n := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    refine Commute.zpow_right ?_ m
    refine Prod.ext (Subtype.ext ?_) (Circle.ext ?_)
    · change g.1.1 * (-1 : ℍ[ℝ]) = (-1 : ℍ[ℝ]) * g.1.1
      rw [mul_neg, neg_mul, mul_one, one_mul]
    · change (g.2 : ℂ) * (-1 : ℂ) = (-1 : ℂ) * (g.2 : ℂ)
      rw [mul_neg, neg_mul, mul_one, one_mul]
  rw [hc.eq, mul_inv_cancel_right]
  exact hn

/-- The group `Spin^c(3) = Spin(3) ×_{±1} U(1)`, with the quotient topology. -/
abbrev SpinC3 : Type := (S3 × Circle) ⧸ signs

/-- The symmetries of the Hopf map form the group `Spin^c(3)`, they are a circle's worth over each rotation, and their
group is not `SO(3) × U(1)`. -/
theorem main :
    (∃ Φ : SpinC3 ≃* hopfSymmetries,
      (∀ (q : S3) (z : Circle) (p : S3),
        (Φ (QuotientGroup.mk (q, z))).1.2 p = q * p * circleToS3 z) ∧
      ∀ a : S3, ∃ h : SpinC3 ≃ₜ {x : SO3 × S3 // hopf x.2 = x.1.1 *ᵥ hopf a},
        ∀ g : SpinC3, (h g).1 = ((Φ g).1.1, (Φ g).1.2 a)) ∧
    (∀ A : SO3, ∃ ψ : S3 → S3, IsSymmetry A ψ ∧
      ∀ ψ' : S3 → S3, IsSymmetry A ψ' ↔ ∃ z : Circle, ∀ p : S3, ψ' p = ψ p * circleToS3 z) ∧
    IsEmpty (hopfSymmetries ≃* SO3 × Circle) := by sorry

end OMA.S_arxiv_2606_12482_c2
