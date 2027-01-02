-- corrects: arxiv-1901.01746
import Mathlib

/-!
On the global Gan-Gross-Prasad conjecture for general spin groups, https://arxiv.org/abs/1901.01746
Credit: @Harry-Jing

What the source asks. M. Emory (Pacific J. Math. 306 (2020), 115-151) formulates a global Gan-Gross-Prasad conjecture
for GSpin_(n+1) x GSpin_n. It has two halves: Conjecture 1.4, a formula for the absolute square of the period integral
as Delta / 2^beta times a quotient of L-values times local factors, and Conjecture 1.5, which says what the constant
2^beta is: if phi_n and phi_(n+1) are the global Langlands parameters of pi_n and pi_(n+1), then
    2^beta = 4 |S(phi_n)| |S(phi_(n+1))| = (1/2) |S_sc(phi_n)| |S_sc(phi_(n+1))|,
where S(phi) = Cent(Im phi, G^) / Cent(Im phi, G^)^0 Z(G^)^Gamma is the component group of phi, and S_sc(phi) is the
component group of the preimage of Cent(Im phi, G^) in the simply connected cover G^_sc of the derived group of the
dual group G^.

What is stated here. This is a PARTIAL ANSWER, the part of Conjecture 1.5 which the paper itself settles: Emory's
lemma that the groups S(phi) are elementary abelian 2-groups, her lemma |S_sc(phi)| = 2 |S(phi)| for GSpin_(2m+1) and
|S_sc(phi)| = 4 |S(phi)| for GSpin_(2k), and her corollary, introduced there as `a part of Conjecture 1.5`, that the
two expressions proposed for 2^beta agree: 4 |S(phi_n)| |S(phi_(n+1))| = (1/2) |S_sc(phi_n)| |S_sc(phi_(n+1))|, and
that their common value is a power of 2, so that an exponent beta exists. All of this is in Section 2 of the paper.

What is NOT covered. The period formula itself (Conjecture 1.4), hence also the assertion that this number is the
constant occurring in that formula, which is the open problem; the cases n = 2, 3, 4 which the paper deduces from
theorems of Waldspurger, Ichino and Gan-Ichino; and the existence of global Langlands parameters.

What was wrong before. The earlier statement was only Lemma 2.1, that orthogonal vectors anticommute in a Clifford
algebra, which says nothing about the conjecture; the present one is about the conjectured constant 2^beta.

Conventions.
* The dual groups are those of the paper: GSp_(2m)(C) for GSpin_(2m+1), and GSO_(2k)(C) for GSpin_(2k). As in the
  paper (proof of the lemma that S(phi) is a 2-group), a parameter of GSpin_(2m+1) is a homomorphism to GSp_(2m)(C),
  and a parameter of GSpin_(2k), which takes values in the semidirect product of GSO_(2k)(C) with a Galois group acting
  through Gal(E/F), is regarded as a homomorphism to GO_(2k)(C). Symmetric forms are written in an orthonormal basis.
* The global Langlands group is hypothetical, so it is replaced by an arbitrary group `L` and an arbitrary homomorphism;
  the theorem therefore holds for whatever the true group is. Parameters of cuspidal tempered representations enter
  through the property used in the paper: the image is in no proper parabolic subgroup, that is, it stabilizes no
  nonzero totally isotropic subspace. For k = 1 this excludes the split plane V_2, as the paper does.
* `n`, `n+1` are `2m+1`, `2k` in one order or the other (k = m or k = m+1). The theorem holds for all m, k at least 1,
  so that restriction is not imposed.
* Identity components and connected components are taken for the complex topology (for complex algebraic groups they
  are the same as for the Zariski topology). Z(G^)^Gamma is the set of the elements of the centre of G^ which commute
  with the image of the parameter, because the Galois group acts on the centre through that image.
* For GSp_(2m)(C), G^_sc is Sp_(2m)(C). For GSO_(2k)(C) it is Spin_(2k)(C), here Mathlib's `spinGroup` inside the
  Clifford algebra, mapping to SO_(2k)(C). For k = 1, where GSO_2 is a torus with trivial derived group, this is not
  literally the definition, but it is the convention of the paper, whose lemma uses Spin_(2k) for every k.
-/

namespace OMA.S_arxiv_1901_01746_c2

open Matrix

/-- The group of similitudes of the bilinear form with matrix `J`: the invertible `g` with `gᵀ J g = c J` for a
nonzero scalar `c`. -/
def simGroup {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℂ) : Subgroup (GL ι ℂ) where
  carrier := {g | ∃ c : ℂˣ, (g : Matrix ι ι ℂ)ᵀ * J * (g : Matrix ι ι ℂ) = (c : ℂ) • J}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    calc ((a * b : GL ι ℂ) : Matrix ι ι ℂ)ᵀ * J * ((a * b : GL ι ℂ) : Matrix ι ι ℂ)
        = (b : Matrix ι ι ℂ)ᵀ * ((a : Matrix ι ι ℂ)ᵀ * J * (a : Matrix ι ι ℂ)) * (b : Matrix ι ι ℂ) := by
          simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
      _ = ((c * d : ℂˣ) : ℂ) • J := by
          rw [hc, Matrix.mul_smul, Matrix.smul_mul, hd, smul_smul, Units.val_mul]
  inv_mem' := by
    rintro a ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have h1 : (a : Matrix ι ι ℂ) * ((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 : ((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)ᵀ * (a : Matrix ι ι ℂ)ᵀ = 1 := by
      rw [← transpose_mul, h1, transpose_one]
    have h3 : (c : ℂ) • (((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)ᵀ * J * ((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)) = J := by
      calc (c : ℂ) • (((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)ᵀ * J * ((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ))
          = ((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)ᵀ * ((c : ℂ) • J) * ((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = (((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)ᵀ * (a : Matrix ι ι ℂ)ᵀ) * J *
              ((a : Matrix ι ι ℂ) * ((a⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)) := by
            rw [← hc]; simp only [Matrix.mul_assoc]
        _ = J := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [← h3, smul_smul, h3]
    simp

/-- `GSp_(2m)(ℂ)`, the dual group of `GSpin_(2m+1)`: the similitudes of the standard symplectic form. -/
abbrev GSp (m : ℕ) : Subgroup (GL (Fin m ⊕ Fin m) ℂ) := simGroup (Matrix.J (Fin m) ℂ)

/-- `GO_(2k)(ℂ)`: the similitudes of the nondegenerate symmetric form on `ℂ^(2k)`, in an orthonormal basis. -/
abbrev GO (k : ℕ) : Subgroup (GL (Fin (2 * k)) ℂ) := simGroup (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)

/-- `GSO_(2k)(ℂ)`, the dual group of `GSpin_(2k)`: the proper similitudes, that is the `g` with `gᵀ g = c` and
`det g = c ^ k`. -/
def GSO (k : ℕ) : Subgroup (GL (Fin (2 * k)) ℂ) where
  carrier := {g | ∃ c : ℂˣ, (g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)ᵀ * (g : Matrix _ _ ℂ) = (c : ℂ) • 1 ∧
    (g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ).det = (c : ℂ) ^ k}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
    refine ⟨c * d, ?_, ?_⟩
    · calc ((a * b : GL _ ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)ᵀ * ((a * b : GL _ ℂ) : Matrix _ _ ℂ)
          = (b : Matrix _ _ ℂ)ᵀ * ((a : Matrix _ _ ℂ)ᵀ * (a : Matrix _ _ ℂ)) * (b : Matrix _ _ ℂ) := by
            simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
        _ = ((c * d : ℂˣ) : ℂ) • 1 := by
            rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hd, smul_smul, Units.val_mul]
    · rw [Units.val_mul, det_mul, hc', hd', Units.val_mul, mul_pow]
  inv_mem' := by
    rintro a ⟨c, hc, hc'⟩
    refine ⟨c⁻¹, ?_, ?_⟩
    · have h1 : (a : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) * ((a⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : ((a⁻¹ : GL _ ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) = ((c⁻¹ : ℂˣ) : ℂ) • (a : Matrix _ _ ℂ)ᵀ := by
        calc ((a⁻¹ : GL _ ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)
            = ((c⁻¹ : ℂˣ) : ℂ) • (((c : ℂ) • 1) * ((a⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) := by
              rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]; simp
          _ = ((c⁻¹ : ℂˣ) : ℂ) • (a : Matrix _ _ ℂ)ᵀ := by
              rw [← hc, Matrix.mul_assoc, h1, Matrix.mul_one]
      rw [h2, transpose_smul, transpose_transpose, Matrix.smul_mul, ← h2, h1]
    · have h3 : (a : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ).det *
          ((a⁻¹ : GL _ ℂ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ).det = 1 := by
        rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
      rw [hc'] at h3
      rw [Units.val_inv_eq_inv_val, inv_pow]
      exact eq_inv_of_mul_eq_one_right h3

/-- The image of `H` is contained in no proper parabolic subgroup: no nonzero subspace is both stable under `H` and
totally isotropic for the form with matrix `J`. -/
def Elliptic {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℂ) (H : Subgroup (GL ι ℂ)) : Prop :=
  ∀ U : Submodule ℂ (ι → ℂ),
    (∀ g ∈ H, ∀ u ∈ U, (g : Matrix ι ι ℂ) *ᵥ u ∈ U) → (∀ u ∈ U, ∀ v ∈ U, u ⬝ᵥ (J *ᵥ v) = 0) → U = ⊥

/-- `S_φ = Cent(Im φ, Ĝ)`, where `H` is the image of `φ` and `G` is the dual group `Ĝ`. -/
def cent {ι : Type} [Fintype ι] [DecidableEq ι] (G H : Subgroup (GL ι ℂ)) : Subgroup (GL ι ℂ) :=
  G ⊓ Subgroup.centralizer (H : Set (GL ι ℂ))

/-- The subgroup `S_φ⁰ Z(Ĝ)^Γ` of `S_φ`: generated by the identity component of `S_φ` and by the elements of `S_φ` which
are central in `Ĝ`. -/
noncomputable def centZero {ι : Type} [Fintype ι] [DecidableEq ι] (G H : Subgroup (GL ι ℂ)) : Subgroup (cent G H) :=
  Subgroup.connectedComponentOfOne (cent G H) ⊔ ((Subgroup.center G).map G.subtype).subgroupOf (cent G H)

instance centZero_normal {ι : Type} [Fintype ι] [DecidableEq ι] (G H : Subgroup (GL ι ℂ)) :
    (centZero G H).Normal := by
  have h1 : (Subgroup.connectedComponentOfOne (cent G H)).Normal := by
    constructor
    intro z hz g
    have hc : Continuous fun x : cent G H => g * x * g⁻¹ := by fun_prop
    have h := hc.image_connectedComponent_subset 1 (Set.mem_image_of_mem _ hz)
    have e : g * 1 * g⁻¹ = 1 := by rw [mul_one, mul_inv_cancel]
    rw [e] at h
    exact h
  have h2 : (((Subgroup.center G).map G.subtype).subgroupOf (cent G H)).Normal := by
    constructor
    rintro z hz g
    have hz' := hz
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at hz'
    obtain ⟨y, hy, hyz⟩ := hz'
    have h3 : g * z = z * g := by
      have h4 := Subgroup.mem_center_iff.1 hy ⟨g, g.2.1⟩
      have h5 := congrArg G.subtype h4
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hyz]
      exact h5
    rw [h3, mul_inv_cancel_right]
    exact hz
  exact Subgroup.sup_normal _ _

/-- The component group `𝒮_φ = S_φ / S_φ⁰ Z(Ĝ)^Γ`. -/
abbrev CompGroup {ι : Type} [Fintype ι] [DecidableEq ι] (G H : Subgroup (GL ι ℂ)) : Type :=
  cent G H ⧸ centZero G H

/-- `Sp_(2m)(ℂ)` as a subgroup of `GL_(2m)(ℂ)`: the invertible `g` with `gᵀ J g = J`, where `J` is the matrix of the
standard symplectic form. -/
def Sp (m : ℕ) : Subgroup (GL (Fin m ⊕ Fin m) ℂ) where
  carrier := {g | (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * Matrix.J (Fin m) ℂ *
    (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) = Matrix.J (Fin m) ℂ}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    calc ((a * b : GL _ ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * Matrix.J (Fin m) ℂ *
          ((a * b : GL _ ℂ) : Matrix _ _ ℂ)
        = (b : Matrix _ _ ℂ)ᵀ * ((a : Matrix _ _ ℂ)ᵀ * Matrix.J (Fin m) ℂ * (a : Matrix _ _ ℂ)) *
            (b : Matrix _ _ ℂ) := by
          simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
      _ = Matrix.J (Fin m) ℂ := by rw [ha, hb]
  inv_mem' := by
    intro a ha
    have h1 : (a : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) * ((a⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 : ((a⁻¹ : GL _ ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * (a : Matrix _ _ ℂ)ᵀ = 1 := by
      rw [← transpose_mul, h1, transpose_one]
    calc ((a⁻¹ : GL _ ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * Matrix.J (Fin m) ℂ *
          ((a⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)
        = ((a⁻¹ : GL _ ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ *
            ((a : Matrix _ _ ℂ)ᵀ * Matrix.J (Fin m) ℂ * (a : Matrix _ _ ℂ)) *
            ((a⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) := by rw [ha]
      _ = (((a⁻¹ : GL _ ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)ᵀ * (a : Matrix _ _ ℂ)ᵀ) *
            Matrix.J (Fin m) ℂ * ((a : Matrix _ _ ℂ) * ((a⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.J (Fin m) ℂ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- `S_φ,sc` for `GSpin_(2m+1)`: the preimage of `S_φ` in `Sp_(2m)(ℂ)`, here the subgroup `Sp_(2m)(ℂ) ∩ S_φ`. -/
def centScOdd (m : ℕ) (H : Subgroup (GL (Fin m ⊕ Fin m) ℂ)) : Subgroup (GL (Fin m ⊕ Fin m) ℂ) :=
  Sp m ⊓ cent (GSp m) H

/-- The quadratic form `x ↦ ∑ xᵢ²` on `ℂ^(2k)`, the one whose similitude group is `GO k`. -/
abbrev sumSq (k : ℕ) : QuadraticForm ℂ (Fin (2 * k) → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (fun _ : Fin (2 * k) => (1 : ℂ))

/-- The complex topology of the finite-dimensional algebra `Cl(ℂ^(2k))`. -/
noncomputable instance cliffordTopology (k : ℕ) : TopologicalSpace (CliffordAlgebra (sumSq k)) :=
  moduleTopology ℂ (CliffordAlgebra (sumSq k))

/-- `S_φ,sc` for `GSpin_(2k)`: the preimage of `S_φ` under `Spin_(2k)(ℂ) → SO_(2k)(ℂ) ⊆ GSO_(2k)(ℂ)`, the map which
sends `x` to the transformation `v ↦ x v x⁻¹` of `ℂ^(2k)` (for `x` in the spin group, `x⁻¹ = star x`). -/
def centScEven (k : ℕ) (H : Subgroup (GL (Fin (2 * k)) ℂ)) : Set (spinGroup (sumSq k)) :=
  {x | ∃ g ∈ cent (GSO k) H, ∀ v : Fin (2 * k) → ℂ,
    (x : CliffordAlgebra (sumSq k)) * CliffordAlgebra.ι (sumSq k) v * star (x : CliffordAlgebra (sumSq k)) =
      CliffordAlgebra.ι (sumSq k) ((g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) *ᵥ v)}

/-- The image of a homomorphism to a subgroup `G` of `GL`, as a subgroup of `GL`. -/
abbrev image {ι L : Type} [Fintype ι] [DecidableEq ι] [Group L] {G : Subgroup (GL ι ℂ)} (φ : L →* G) :
    Subgroup (GL ι ℂ) := φ.range.map G.subtype

/-- Let `φ` be a parameter of `GSpin_(2m+1)` and `ψ` a parameter of `GSpin_(2k)`, neither with image in a proper
parabolic subgroup. Then `𝒮_φ` and `𝒮_ψ` are finite elementary abelian 2-groups, the component groups
`𝒮_φ,sc = π₀(S_φ,sc)` and `𝒮_ψ,sc = π₀(S_ψ,sc)` have `2 |𝒮_φ|` and `4 |𝒮_ψ|` elements, and the two expressions which
Conjecture 1.5 proposes for the constant `2 ^ β` are equal, and are a power of 2. -/
theorem main : ∀ (m k : ℕ), 0 < m → 0 < k → ∀ (L : Type) [Group L] (φ : L →* GSp m) (ψ : L →* GO k),
    Elliptic (Matrix.J (Fin m) ℂ) (image φ) → Elliptic 1 (image ψ) →
    (Finite (CompGroup (GSp m) (image φ)) ∧ ∀ x : CompGroup (GSp m) (image φ), x * x = 1) ∧
    (Finite (CompGroup (GSO k) (image ψ)) ∧ ∀ x : CompGroup (GSO k) (image ψ), x * x = 1) ∧
    Nat.card (ConnectedComponents (centScOdd m (image φ))) = 2 * Nat.card (CompGroup (GSp m) (image φ)) ∧
    Nat.card (ConnectedComponents (centScEven k (image ψ))) = 4 * Nat.card (CompGroup (GSO k) (image ψ)) ∧
    ∃ β : ℕ,
      (2 : ℚ) ^ β = 4 * Nat.card (CompGroup (GSp m) (image φ)) * Nat.card (CompGroup (GSO k) (image ψ)) ∧
      (2 : ℚ) ^ β = 1 / 2 * Nat.card (ConnectedComponents (centScOdd m (image φ))) *
        Nat.card (ConnectedComponents (centScEven k (image ψ))) := by sorry

end OMA.S_arxiv_1901_01746_c2
