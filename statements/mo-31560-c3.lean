-- corrects: mo-31560-c2
import Mathlib

/-!
Complement of an infinite union of hyperplanes
Source: https://mathoverflow.net/questions/31560

Let M = ⋃_{a ∈ S} H_a ⊆ ℂⁿ be an infinite (possibly uncountable) union of distinct complex
hyperplanes H_a = {z ∈ ℂⁿ : a · z = 0} through the origin, with M closed so that the complement
Mᶜ = ℂⁿ \ M is a nonempty open manifold. Assuming that the first complex de Rham cohomology
H¹(Mᶜ, ℂ) is finite-dimensional over ℂ, the source asks whether H¹(Mᶜ, ℂ) is spanned over ℂ by
the cohomology classes of the logarithmic 1-forms (a · dz) / (a · z) for a ∈ S.

What was missing in mo-31560-c2: mo-31560-c2 only formalized elementary topological properties
showing that M need not be closed for an infinite family; it did not define the complex de Rham
cohomology H¹(Mᶜ, ℂ), finite-dimensionality of H¹(Mᶜ, ℂ), or the logarithmic 1-forms
(a · dz) / (a · z). Here we reuse the hyperplane union definition M from mo-31560-c2 and
formalize the full de Rham cohomology question on open complements Mᶜ ⊆ ℂⁿ.
-/

namespace OMA.S_mo_31560_c3

open Matrix

/-- The union of the complex hyperplanes `a · z = 0` for `a ∈ S` (reused from mo-31560-c2). -/
def M (n : ℕ) (S : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  ⋃ a ∈ S, {z | a ⬝ᵥ z = 0}

/-- Extend a function on `U` by `0` outside `U`. -/
noncomputable def extendZero {E F : Type*} [Zero F] (U : Set E) (g : U → F) : E → F :=
  fun z => by
    classical
    exact if h : z ∈ U then g ⟨z, h⟩ else 0

/-- A smooth (`C^∞`) complex-valued 1-form on an open set `U ⊆ ℂⁿ` is closed if `dω = 0`. -/
def IsClosedForm1 (n : ℕ) (U : Set (Fin n → ℂ)) (ω : U → ((Fin n → ℂ) →L[ℝ] ℂ)) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (extendZero U ω) U ∧
  ∀ z ∈ U, ∀ u v : Fin n → ℂ,
    fderiv ℝ (extendZero U ω) z u v = fderiv ℝ (extendZero U ω) z v u

/-- A 1-form on `U ⊆ ℂⁿ` is exact if `ω = df` for some smooth (`C^∞`) function `f : ℂⁿ → ℂ` on `U`. -/
def IsExactForm1 (n : ℕ) (U : Set (Fin n → ℂ)) (ω : U → ((Fin n → ℂ) →L[ℝ] ℂ)) : Prop :=
  ∃ f : (Fin n → ℂ) → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ z : U, ω z = fderiv ℝ f z

/-- Complex scalar multiplication on `ℝ`-linear maps to `ℂ` as a continuous `ℝ`-linear map. -/
noncomputable def smulCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℂ) :
    (E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) :=
  (LinearMap.lsmul ℂ (E →L[ℝ] ℂ) c).restrictScalars ℝ |>.mkContinuous ‖c‖ fun L => by
    simp [norm_smul]

/-- Complex scalar multiplication on `ℂ` as a continuous `ℝ`-linear map. -/
noncomputable def mulCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (LinearMap.mul ℂ ℂ c).restrictScalars ℝ |>.mkContinuous ‖c‖ fun x => by
    simp

/-- The `ℂ`-vector space of smooth closed `ℂ`-valued 1-forms on an open set `U ⊆ ℂⁿ`. -/
noncomputable def closedForms1 (n : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U) :
    Submodule ℂ (U → ((Fin n → ℂ) →L[ℝ] ℂ)) where
  carrier := {ω | IsClosedForm1 n U ω}
  zero_mem' := by
    have h0 : extendZero U (0 : U → ((Fin n → ℂ) →L[ℝ] ℂ)) = 0 := by ext z; simp [extendZero]
    refine ⟨?_, ?_⟩
    · rw [h0]; exact contDiffOn_const
    · intro z _ u v; rw [h0]; simp
  add_mem' := by
    rintro α β ⟨hαs, hαc⟩ ⟨hβs, hβc⟩
    have hadd : extendZero U (α + β) = extendZero U α + extendZero U β := by
      ext z; by_cases h : z ∈ U <;> simp [extendZero, h]
    refine ⟨?_, ?_⟩
    · rw [hadd]; exact hαs.add hβs
    · intro z hz u v
      rw [hadd]
      have hαd : DifferentiableAt ℝ (extendZero U α) z :=
        (hαs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hβd : DifferentiableAt ℝ (extendZero U β) z :=
        (hβs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      rw [fderiv_add hαd hβd]
      simp [hαc z hz u v, hβc z hz u v]
  smul_mem' := by
    rintro c α ⟨hαs, hαc⟩
    have hsmul : extendZero U (c • α) = fun z => smulCLM c (extendZero U α z) := by
      ext z v
      by_cases h : z ∈ U
      · simp [extendZero, h]; rfl
      · simp [extendZero, h]
    refine ⟨?_, ?_⟩
    · rw [hsmul]
      exact (smulCLM c).contDiff.comp_contDiffOn hαs
    · intro z hz u v
      rw [hsmul]
      have hαd : DifferentiableAt ℝ (extendZero U α) z :=
        (hαs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hcomp : HasFDerivAt (fun x => smulCLM c (extendZero U α x))
          ((smulCLM c).comp (fderiv ℝ (extendZero U α) z)) z :=
        (smulCLM c).hasFDerivAt.comp z hαd.hasFDerivAt
      rw [hcomp.fderiv]
      change c * (fderiv ℝ (extendZero U α) z u v) = c * (fderiv ℝ (extendZero U α) z v u)
      rw [hαc z hz u v]

/-- The subspace of exact `ℂ`-valued 1-forms inside `closedForms1`. -/
noncomputable def exactForms1 (n : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U) :
    Submodule ℂ (closedForms1 n U hU) where
  carrier := {ω | IsExactForm1 n U ω.1}
  zero_mem' := ⟨0, contDiffOn_const, fun z => by simp⟩
  add_mem' := by
    rintro ⟨α, _⟩ ⟨β, _⟩ ⟨f, hf, hα⟩ ⟨g, hg, hβ⟩
    refine ⟨f + g, hf.add hg, fun z => ?_⟩
    have hfd : DifferentiableAt ℝ f z.1 :=
      (hf.contDiffAt (hU.mem_nhds z.2)).differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ g z.1 :=
      (hg.contDiffAt (hU.mem_nhds z.2)).differentiableAt (by simp)
    change α z + β z = fderiv ℝ (f + g) z.1
    rw [fderiv_add hfd hgd]
    dsimp at hα hβ
    rw [hα z, hβ z]
  smul_mem' := by
    rintro c ⟨α, _⟩ ⟨f, hf, hα⟩
    refine ⟨fun z => c * f z, (mulCLM c).contDiff.comp_contDiffOn hf, fun z => ?_⟩
    have hfd : DifferentiableAt ℝ f z.1 :=
      (hf.contDiffAt (hU.mem_nhds z.2)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun x => mulCLM c (f x)) ((mulCLM c).comp (fderiv ℝ f z.1)) z.1 :=
      (mulCLM c).hasFDerivAt.comp z.1 hfd.hasFDerivAt
    change c • α z = fderiv ℝ (fun x => mulCLM c (f x)) z.1
    rw [hcomp.fderiv]
    dsimp at hα
    rw [hα z]
    ext v
    rfl

noncomputable instance closedForms1AddCommGroup (n : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U) :
    AddCommGroup ↥(closedForms1 n U hU) :=
  Submodule.addCommGroup (closedForms1 n U hU)

/-- First de Rham cohomology `H¹(U, ℂ)` of an open set `U ⊆ ℂⁿ`. -/
abbrev DeRhamH1 (n : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U) :=
  ↥(closedForms1 n U hU) ⧸ exactForms1 n U hU

/-- The `ℝ`-linear functional `v ↦ a · v` on `ℂⁿ`. -/
noncomputable def dotCLM (n : ℕ) (a : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℂ :=
  (∑ i : Fin n, a i • (ContinuousLinearMap.proj (R := ℂ) i)).restrictScalars ℝ

/-- The logarithmic 1-form `(a · dz) / (a · z)` on `M(n, S)ᶜ`. -/
noncomputable def logForm1 (n : ℕ) (S : Set (Fin n → ℂ)) (hClosed : IsClosed (M n S))
    (a : Fin n → ℂ) (ha : a ∈ S) : closedForms1 n (M n S)ᶜ hClosed.isOpen_compl := by
  refine ⟨fun z => (a ⬝ᵥ z.1)⁻¹ • dotCLM n a, ?_⟩
  have hdotApply : ∀ v : Fin n → ℂ, dotCLM n a v = a ⬝ᵥ v := fun v => by
    simp [dotCLM, dotProduct]
  let g : (Fin n → ℂ) → ((Fin n → ℂ) →L[ℝ] ℂ) := fun z => (a ⬝ᵥ z)⁻¹ • dotCLM n a
  have hne : ∀ z ∈ (M n S)ᶜ, a ⬝ᵥ z ≠ 0 := by
    intro z hz h0
    exact hz (Set.mem_biUnion ha h0)
  have hEqOn : Set.EqOn (extendZero (M n S)ᶜ fun z => (a ⬝ᵥ z.1)⁻¹ • dotCLM n a) g (M n S)ᶜ := by
    intro z hz; simp [extendZero, hz, g]
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g (M n S)ᶜ := by
    have hdot : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → ℂ => a ⬝ᵥ z) := by
      have : (fun z : Fin n → ℂ => a ⬝ᵥ z) = (dotCLM n a : (Fin n → ℂ) → ℂ) := by
        ext z; exact (hdotApply z).symm
      rw [this]; exact (dotCLM n a).contDiff
    have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin n → ℂ => (a ⬝ᵥ z)⁻¹) (M n S)ᶜ :=
      hdot.contDiffOn.inv hne
    let L : ℂ →L[ℝ] ((Fin n → ℂ) →L[ℝ] ℂ) :=
      (LinearMap.smulRight (LinearMap.id (R := ℂ)) (dotCLM n a)).restrictScalars ℝ |>.mkContinuous
        ‖dotCLM n a‖ fun c => by simp [norm_smul, mul_comm]
    exact L.contDiff.comp_contDiffOn hinv
  refine ⟨hgs.congr hEqOn, ?_⟩
  intro z hz u v
  have hEqEv : extendZero (M n S)ᶜ (fun z => (a ⬝ᵥ z.1)⁻¹ • dotCLM n a) =ᶠ[nhds z] g :=
    Filter.eventuallyEq_of_mem (hClosed.isOpen_compl.mem_nhds hz) hEqOn
  rw [hEqEv.fderiv_eq]
  have hdot : HasFDerivAt (fun x : Fin n → ℂ => a ⬝ᵥ x) (dotCLM n a) z := by
    have : (fun x : Fin n → ℂ => a ⬝ᵥ x) = (dotCLM n a : (Fin n → ℂ) → ℂ) := by
      ext x; exact (hdotApply x).symm
    rw [this]; exact (dotCLM n a).hasFDerivAt
  have hinv : HasFDerivAt (fun x : Fin n → ℂ => (a ⬝ᵥ x)⁻¹)
      ((mulCLM (-((a ⬝ᵥ z) ^ 2)⁻¹)).comp (dotCLM n a)) z := by
    have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-((a ⬝ᵥ z) ^ 2)⁻¹) (a ⬝ᵥ z) :=
      hasDerivAt_inv (hne z hz)
    have h2 : HasFDerivAt (fun w : ℂ => w⁻¹) (mulCLM (-((a ⬝ᵥ z) ^ 2)⁻¹)) (a ⬝ᵥ z) := by
      have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-((a ⬝ᵥ z) ^ 2)⁻¹)).restrictScalars ℝ =
          mulCLM (-((a ⬝ᵥ z) ^ 2)⁻¹) := by
        ext w
        change w * (-((a ⬝ᵥ z) ^ 2)⁻¹) = (-((a ⬝ᵥ z) ^ 2)⁻¹) * w
        ring
      rw [← heq]
      exact h1.hasFDerivAt.restrictScalars ℝ
    exact h2.comp z hdot
  let L : ℂ →L[ℝ] ((Fin n → ℂ) →L[ℝ] ℂ) :=
    (LinearMap.smulRight (LinearMap.id (R := ℂ)) (dotCLM n a)).restrictScalars ℝ |>.mkContinuous
      ‖dotCLM n a‖ fun c => by simp [norm_smul, mul_comm]
  have hgderiv : HasFDerivAt g (L.comp ((mulCLM (-((a ⬝ᵥ z) ^ 2)⁻¹)).comp (dotCLM n a))) z :=
    L.hasFDerivAt.comp z hinv
  rw [hgderiv.fderiv]
  change ((-((a ⬝ᵥ z) ^ 2)⁻¹) * dotCLM n a u) * dotCLM n a v =
    ((-((a ⬝ᵥ z) ^ 2)⁻¹) * dotCLM n a v) * dotCLM n a u
  ring

/-- The cohomology class of `(a · dz) / (a · z)` in `H¹(M(n, S)ᶜ, ℂ)`. -/
noncomputable def logFormClass (n : ℕ) (S : Set (Fin n → ℂ)) (hClosed : IsClosed (M n S))
    (a : Fin n → ℂ) (ha : a ∈ S) : DeRhamH1 n (M n S)ᶜ hClosed.isOpen_compl :=
  Submodule.Quotient.mk (logForm1 n S hClosed a ha)

/-- For an infinite family of distinct complex hyperplanes through the origin in `ℂⁿ` whose union
`M` is closed with nonempty complement `Mᶜ` and finite-dimensional `H¹(Mᶜ, ℂ)`, is `H¹(Mᶜ, ℂ)`
spanned over `ℂ` by the classes of `(a · dz) / (a · z)`? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (S : Set (Fin n → ℂ)),
      S.Infinite →
      (∀ a ∈ S, a ≠ 0) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → {z : Fin n → ℂ | a ⬝ᵥ z = 0} ≠ {z : Fin n → ℂ | b ⬝ᵥ z = 0}) →
      ∀ (hClosed : IsClosed (M n S)),
      (M n S)ᶜ.Nonempty →
      Module.Finite ℂ (DeRhamH1 n (M n S)ᶜ hClosed.isOpen_compl) →
      Submodule.span ℂ
        (Set.range fun a : S => logFormClass n S hClosed a.1 a.2) = ⊤ := by
  sorry

end OMA.S_mo_31560_c3
