import OMAStatements.S_mo_360516_c2
import Mathlib

/-!
Proof for the corrected edition mo-360516-c2: the matrix `L` with `L A B = q ^ (n dim Fix(A B))`,
indexed by the `n x n` matrices over a field with `q` elements, is invertible over `ℚ`.

The argument is direct linear algebra; it does not use the semisimplicity of the monoid algebra.
Write `V = F^n`.

1. `L A B` is the number of matrices `C` with `A B C = C` (the counting lemma of the earlier
   edition mo-360516, statement by bry789123-star, proof by Salofe, reproduced in `card_fix`), hence the
   number of pairs `(C, D)` with `B C = D` and `A D = C`.
2. Group the pairs `(C, D)` by the subspace `Γ = {(C y, D y)}` of `V × V`. Then `B C = D` says
   that `B` extends `Γ` (`B x = y` on `Γ`), and `A D = C` says that `A` extends the swapped
   subspace. Only graphs of injective partial linear maps contribute, so
   `L = ∑_Γ w(Γ) e_(swap Γ)(A) e_Γ(B)` with `w(Γ) > 0` and `e_Γ(B) = [B extends Γ]`.
3. `ClaimB`: the functions `e_Γ` are linearly independent. `claimA`: a function `h` with
   `∑_(B extends Γ) h B = 0` for every such `Γ` vanishes. Both go by induction on the rank: the
   diagonal blocks are the matrices `[s j = 1]` (`s` of size `r x n`, `j` of size `n x r`), and
   `key` inverts such a block on one side with the weights `ν (s j0)`, where `ν` solves
   `∑_(A extends Γ) ν A = [Γ = diagonal]` for graphs `Γ` in `F^r`. Such a `ν` exists by `ClaimB`
   for the smaller size `r` (`nu_exists`, by duality), so everything goes by induction on `n`.
4. If `L h = 0`, step 2 and `ClaimB` give `∑_(B extends Γ) h B = 0` for every partial-map graph
   `Γ`, and `claimA` gives `h = 0`; so `det L ≠ 0`.
-/

open Matrix

namespace OMA.Helpers.M360516c2

variable {F : Type} [Field F]

/-- The subspace `{(j y, u y)}` of `F^n × F^n`. -/
def graphOf {n r : ℕ} (j u : Matrix (Fin n) (Fin r) F) : Submodule F ((Fin n → F) × (Fin n → F)) :=
  LinearMap.range ((Matrix.toLin' j).prod (Matrix.toLin' u))

theorem mem_graphOf {n r : ℕ} (j u : Matrix (Fin n) (Fin r) F) (z : (Fin n → F) × (Fin n → F)) :
    z ∈ graphOf j u ↔ ∃ y, (j *ᵥ y, u *ᵥ y) = z := by
  simp [graphOf, Matrix.toLin'_apply]

/-- `Γ` is the graph of an injective partial linear map. -/
def IsPI {n : ℕ} (Γ : Submodule F ((Fin n → F) × (Fin n → F))) : Prop :=
  (∀ z ∈ Γ, z.1 = 0 → z.2 = 0) ∧ (∀ z ∈ Γ, z.2 = 0 → z.1 = 0)

/-- `B` extends the partial map with graph `Γ`. -/
def Fits {n : ℕ} (Γ : Submodule F ((Fin n → F) × (Fin n → F))) (B : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ z ∈ Γ, B *ᵥ z.1 = z.2

theorem mat_eq_of_mulVec {a b : ℕ} (M N : Matrix (Fin a) (Fin b) F) (h : ∀ y, M *ᵥ y = N *ᵥ y) :
    M = N :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simpa [Matrix.toLin'_apply] using h y)

theorem fits_graphOf_iff {n r : ℕ} (j u : Matrix (Fin n) (Fin r) F) (B : Matrix (Fin n) (Fin n) F) :
    Fits (graphOf j u) B ↔ B * j = u := by
  constructor
  · intro h
    apply mat_eq_of_mulVec
    intro y
    have := h _ ((mem_graphOf j u _).2 ⟨y, rfl⟩)
    simpa [Matrix.mulVec_mulVec] using this
  · rintro rfl z hz
    obtain ⟨y, rfl⟩ := (mem_graphOf j _ z).1 hz
    simp [Matrix.mulVec_mulVec]

theorem inj_of_left_inv {a b : ℕ} {j : Matrix (Fin a) (Fin b) F} {s : Matrix (Fin b) (Fin a) F}
    (h : s * j = 1) (y : Fin b → F) (hy : j *ᵥ y = 0) : y = 0 := by
  have : (s * j) *ᵥ y = 0 := by rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
  simpa [h] using this

theorem pi_graphOf {n r : ℕ} {j u : Matrix (Fin n) (Fin r) F}
    (hj : ∀ y, j *ᵥ y = 0 → y = 0) (hu : ∀ y, u *ᵥ y = 0 → y = 0) : IsPI (graphOf j u) := by
  constructor
  · intro z hz h1
    obtain ⟨y, rfl⟩ := (mem_graphOf j u z).1 hz
    simp only at h1 ⊢
    rw [hj y h1, Matrix.mulVec_zero]
  · intro z hz h2
    obtain ⟨y, rfl⟩ := (mem_graphOf j u z).1 hz
    simp only at h2 ⊢
    rw [hu y h2, Matrix.mulVec_zero]

theorem exists_left_inv {a b : ℕ} (j : Matrix (Fin a) (Fin b) F) (hj : ∀ y, j *ᵥ y = 0 → y = 0) :
    ∃ s : Matrix (Fin b) (Fin a) F, s * j = 1 := by
  have hker : LinearMap.ker (Matrix.toLin' j) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    exact hj y (by simpa [Matrix.toLin'_apply] using hy)
  obtain ⟨g, hg⟩ := (Matrix.toLin' j).exists_leftInverse_of_injective hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hg, Matrix.toLin'_one]

theorem exists_right_inv {a b : ℕ} (s : Matrix (Fin b) (Fin a) F)
    (hs : ∀ y, ∃ x, s *ᵥ x = y) : ∃ t : Matrix (Fin a) (Fin b) F, s * t = 1 := by
  have hr : LinearMap.range (Matrix.toLin' s) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨x, by simpa [Matrix.toLin'_apply] using hx⟩
  obtain ⟨g, hg⟩ := (Matrix.toLin' s).exists_rightInverse_of_surjective hr
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hg, Matrix.toLin'_one]

/-- If `ker Q ⊆ ker Z` then `Z = Y Q` for some `Y`. -/
theorem exists_factor {a b c : ℕ} (Q : Matrix (Fin a) (Fin b) F) (Z : Matrix (Fin c) (Fin b) F)
    (h : ∀ x, Q *ᵥ x = 0 → Z *ᵥ x = 0) : ∃ Y : Matrix (Fin c) (Fin a) F, Y * Q = Z := by
  set q := Matrix.toLin' Q
  set z := Matrix.toLin' Z
  have hk : LinearMap.ker q ≤ LinearMap.ker z := by
    intro x hx
    simp only [LinearMap.mem_ker] at hx ⊢
    simpa [z, Matrix.toLin'_apply] using h x (by simpa [q, Matrix.toLin'_apply] using hx)
  let z1 := (LinearMap.ker q).liftQ z hk
  let e := q.quotKerEquivRange
  obtain ⟨y, hy⟩ := LinearMap.exists_extend (z1.comp e.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' y, ?_⟩
  apply mat_eq_of_mulVec
  intro x
  rw [← Matrix.mulVec_mulVec]
  have h1 : Q *ᵥ x = ((⟨q x, LinearMap.mem_range_self q x⟩ : LinearMap.range q) : Fin a → F) := by
    simp [q, Matrix.toLin'_apply]
  rw [h1, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have h2 := congrArg (fun f => f ⟨q x, LinearMap.mem_range_self q x⟩) hy
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe] at h2
  rw [h2]
  have h3 : e.symm ⟨q x, LinearMap.mem_range_self q x⟩ = Submodule.Quotient.mk x := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h3]
  simp [z1, z, Matrix.toLin'_apply]

/-- A matrix whose columns form a basis of `U`. -/
theorem exists_basis_matrix {n : ℕ} (U : Submodule F (Fin n → F)) :
    ∃ u : Matrix (Fin n) (Fin (Module.finrank F U)) F,
      (∀ y, u *ᵥ y ∈ U) ∧ (∀ z ∈ U, ∃ y, u *ᵥ y = z) ∧ (∀ y, u *ᵥ y = 0 → y = 0) := by
  let b := Module.finBasis F U
  refine ⟨Matrix.of fun a i => (b i : Fin n → F) a, ?_, ?_, ?_⟩
  · intro y
    have : (Matrix.of fun a i => (b i : Fin n → F) a) *ᵥ y = ((∑ i, y i • b i : U) : Fin n → F) := by
      ext a
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [this]
    exact Submodule.coe_mem _
  · intro z hz
    refine ⟨fun i => b.repr ⟨z, hz⟩ i, ?_⟩
    have hsum := b.sum_repr ⟨z, hz⟩
    ext a
    have := congrArg (fun w : U => (w : Fin n → F) a) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro y hy
    have h0 : (∑ i, y i • b i : U) = 0 := by
      ext a
      have := congrFun hy a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have := (Fintype.linearIndependent_iff.1 b.linearIndependent) y h0
    funext i
    exact this i


open Classical in
/-- Indicator (in `ℚ`) that `B` extends the partial map with graph `Γ`. -/
noncomputable def E {n : ℕ} (Γ : Submodule F ((Fin n → F) × (Fin n → F))) (B : Matrix (Fin n) (Fin n) F) : ℚ :=
  if Fits Γ B then 1 else 0

theorem E_eq_one {n : ℕ} {Γ : Submodule F ((Fin n → F) × (Fin n → F))} {B : Matrix (Fin n) (Fin n) F}
    (h : Fits Γ B) : E Γ B = 1 := by
  classical
  simp [E, h]

theorem E_eq_zero {n : ℕ} {Γ : Submodule F ((Fin n → F) × (Fin n → F))} {B : Matrix (Fin n) (Fin n) F}
    (h : ¬ Fits Γ B) : E Γ B = 0 := by
  classical
  simp [E, h]

theorem E_graphOf [DecidableEq F] {n r : ℕ} (j u : Matrix (Fin n) (Fin r) F) (B : Matrix (Fin n) (Fin n) F) :
    E (graphOf j u) B = if B * j = u then 1 else 0 := by
  by_cases h : B * j = u
  · rw [if_pos h, E_eq_one ((fits_graphOf_iff j u B).2 h)]
  · rw [if_neg h, E_eq_zero (mt (fits_graphOf_iff j u B).1 h)]

/-- The diagonal `{(x, x)}`, the graph of the identity. -/
def diag (r : ℕ) : Submodule F ((Fin r → F) × (Fin r → F)) := graphOf (1 : Matrix (Fin r) (Fin r) F) 1

/-- The graph of `ψ` restricted to `K`. -/
def graphOn {r : ℕ} (K : Submodule F (Fin r → F)) (ψ : Matrix (Fin r) (Fin r) F) :
    Submodule F ((Fin r → F) × (Fin r → F)) :=
  K.map (LinearMap.id.prod (Matrix.toLin' ψ))

theorem mem_graphOn {r : ℕ} (K : Submodule F (Fin r → F)) (ψ : Matrix (Fin r) (Fin r) F)
    (z : (Fin r → F) × (Fin r → F)) : z ∈ graphOn K ψ ↔ ∃ x ∈ K, (x, ψ *ᵥ x) = z := by
  simp [graphOn, Matrix.toLin'_apply]

theorem fits_graphOn_iff {r : ℕ} (K : Submodule F (Fin r → F)) (ψ A : Matrix (Fin r) (Fin r) F) :
    Fits (graphOn K ψ) A ↔ ∀ x ∈ K, A *ᵥ x = ψ *ᵥ x := by
  constructor
  · intro h x hx
    exact h _ ((mem_graphOn K ψ _).2 ⟨x, hx, rfl⟩)
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := (mem_graphOn K ψ z).1 hz
    exact h x hx

section Key
variable [Fintype F] [DecidableEq F]

/-- `ν` is a left inverse row for the partial-map matrix of size `r`. -/
def NuProp {r : ℕ} (ν : Matrix (Fin r) (Fin r) F → ℚ) : Prop :=
  (∑ A, E (diag r) A * ν A = 1) ∧
    ∀ Γ : Submodule F ((Fin r → F) × (Fin r → F)), IsPI Γ → Γ ≠ diag r → ∑ A, E Γ A * ν A = 0

theorem nu_one {r : ℕ} (ν : Matrix (Fin r) (Fin r) F → ℚ) (hν : NuProp ν) : ν 1 = 1 := by
  have h := hν.1
  rw [Fintype.sum_eq_single 1] at h
  · rwa [diag, E_graphOf, if_pos (Matrix.mul_one 1), one_mul] at h
  · intro A hA
    rw [diag, E_graphOf, if_neg (by rwa [Matrix.mul_one]), zero_mul]

theorem inner_zero {n r : ℕ} (ν : Matrix (Fin r) (Fin r) F → ℚ) (hν : NuProp ν)
    (j j0 : Matrix (Fin n) (Fin r) F) (hj0 : ∃ s : Matrix (Fin r) (Fin n) F, s * j0 = 1) (hne : j ≠ j0) :
    ∑ s : Matrix (Fin r) (Fin n) F, (if s * j = 1 then ν (s * j0) else 0) = 0 := by
  classical
  by_cases hj : ∃ s1 : Matrix (Fin r) (Fin n) F, s1 * j = 1
  swap
  · push Not at hj
    exact Finset.sum_eq_zero fun s _ => by simp [hj s]
  obtain ⟨s1, hs1⟩ := hj
  obtain ⟨s0, hs0⟩ := hj0
  set P : Matrix (Fin n) (Fin n) F := 1 - j * s1 with hP
  set K : Submodule F (Fin r → F) := LinearMap.ker (Matrix.toLin' (P * j0)) with hK
  set ψ : Matrix (Fin r) (Fin r) F := s1 * j0 with hψ
  set Γ := graphOn K ψ with hΓ
  have memK : ∀ x, x ∈ K ↔ j0 *ᵥ x = j *ᵥ (ψ *ᵥ x) := by
    intro x
    rw [hK, LinearMap.mem_ker, Matrix.toLin'_apply, hP, hψ, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_mulVec, sub_eq_zero, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have memK' : ∀ x, (P * j0) *ᵥ x = 0 → x ∈ K := by
    intro x hx
    rw [hK, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact hx
  have hPj : P * j = 0 := by
    rw [hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hs1, Matrix.mul_one, sub_self]
  -- (K1)
  have K1 : ∀ s : Matrix (Fin r) (Fin n) F, s * j = 1 → Fits Γ (s * j0) := by
    intro s hs
    rw [hΓ, fits_graphOn_iff]
    intro x hx
    rw [← Matrix.mulVec_mulVec, (memK x).1 hx, Matrix.mulVec_mulVec, hs, Matrix.one_mulVec]
  -- (K2)
  have K2 : ∀ A : Matrix (Fin r) (Fin r) F, Fits Γ A → ∃ s : Matrix (Fin r) (Fin n) F,
      s * j = 1 ∧ s * j0 = A := by
    intro A hA
    rw [hΓ, fits_graphOn_iff] at hA
    obtain ⟨Y, hY⟩ := exists_factor (P * j0) (A - ψ) (fun x hx => by
      rw [Matrix.sub_mulVec, hA x (memK' x hx), sub_self])
    refine ⟨s1 + Y * P, ?_, ?_⟩
    · rw [Matrix.add_mul, Matrix.mul_assoc, hPj, Matrix.mul_zero, add_zero, hs1]
    · rw [Matrix.add_mul, Matrix.mul_assoc, hY, ← hψ, add_sub_cancel]
  -- (a)
  have hPI : IsPI Γ := by
    constructor
    · intro z hz h1
      obtain ⟨x, hx, rfl⟩ := (mem_graphOn K ψ z).1 hz
      simp only at h1 ⊢
      rw [h1, Matrix.mulVec_zero]
    · intro z hz h2
      obtain ⟨x, hx, rfl⟩ := (mem_graphOn K ψ z).1 hz
      simp only at h2 ⊢
      have h3 : j0 *ᵥ x = 0 := by rw [(memK x).1 hx, h2, Matrix.mulVec_zero]
      exact inj_of_left_inv hs0 x h3
  -- (b)
  have hΓne : Γ ≠ diag r := by
    intro heq
    apply hne
    apply mat_eq_of_mulVec
    intro y
    have hy : (y, y) ∈ Γ := by
      rw [heq, diag, mem_graphOf]
      exact ⟨y, by simp⟩
    obtain ⟨x, hx, hxy⟩ := (mem_graphOn K ψ _).1 hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, hψx⟩ := hxy
    rw [(memK x).1 hx, hψx]
  -- (c) fibres
  set T0 := (Finset.univ.filter fun t : Matrix (Fin r) (Fin n) F => t * j = 0 ∧ t * j0 = 0) with hT0
  have hfib : ∀ A : Matrix (Fin r) (Fin r) F,
      ((Finset.univ.filter fun s : Matrix (Fin r) (Fin n) F => s * j = 1).filter
        fun s : Matrix (Fin r) (Fin n) F => s * j0 = A).card = if Fits Γ A then T0.card else 0 := by
    intro A
    by_cases hA : Fits Γ A
    · rw [if_pos hA]
      obtain ⟨sA, hsA1, hsA2⟩ := K2 A hA
      symm
      refine Finset.card_nbij' (fun t => sA + t) (fun s => s - sA) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [hT0, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [Matrix.add_mul, Matrix.add_mul, ht.1, ht.2, hsA1, hsA2, add_zero, add_zero]
        exact ⟨rfl, rfl⟩
      · intro s hs
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hs
        simp only [hT0, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [Matrix.sub_mul, Matrix.sub_mul, hs.1, hs.2, hsA1, hsA2, sub_self, sub_self]
        exact ⟨rfl, rfl⟩
      · intro t _
        simp
      · intro s _
        simp
    · rw [if_neg hA, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hsA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact hA (hsA ▸ K1 s hs)
  -- assemble
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise' _ (fun s : Matrix (Fin r) (Fin n) F => s * j0) ν]
  have : ∀ A : Matrix (Fin r) (Fin r) F,
      (∑ s ∈ (Finset.univ.filter fun s : Matrix (Fin r) (Fin n) F => s * j = 1) with s * j0 = A, ν A)
        = (T0.card : ℚ) * (E Γ A * ν A) := by
    intro A
    rw [Finset.sum_const, hfib A, nsmul_eq_mul]
    by_cases hA : Fits Γ A
    · rw [if_pos hA, E_eq_one hA, one_mul]
    · rw [if_neg hA, E_eq_zero hA, zero_mul, mul_zero, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl fun A _ => this A, ← Finset.mul_sum, hν.2 Γ hPI hΓne, mul_zero]

theorem key {n r : ℕ} (ν : Matrix (Fin r) (Fin r) F → ℚ) (hν : NuProp ν)
    (g : Matrix (Fin n) (Fin r) F → ℚ)
    (hg : ∀ s : Matrix (Fin r) (Fin n) F, ∑ j : Matrix (Fin n) (Fin r) F, (if s * j = 1 then g j else 0) = 0)
    (j0 : Matrix (Fin n) (Fin r) F) (hj0 : ∃ s : Matrix (Fin r) (Fin n) F, s * j0 = 1) : g j0 = 0 := by
  have h1 : ∑ s : Matrix (Fin r) (Fin n) F, ν (s * j0) * ∑ j : Matrix (Fin n) (Fin r) F, (if s * j = 1 then g j else 0) = 0 := by
    simp [hg]
  have h2 : ∑ s : Matrix (Fin r) (Fin n) F, ν (s * j0) * ∑ j : Matrix (Fin n) (Fin r) F, (if s * j = 1 then g j else 0)
      = ∑ j : Matrix (Fin n) (Fin r) F, g j * ∑ s : Matrix (Fin r) (Fin n) F, (if s * j = 1 then ν (s * j0) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [h2, Fintype.sum_eq_single j0 (fun j hj => by rw [inner_zero ν hν j j0 hj0 hj, mul_zero])] at h1
  have h3 : ∑ s : Matrix (Fin r) (Fin n) F, (if s * j0 = 1 then ν (s * j0) else 0) ≠ 0 := by
    have hν1 : ν 1 = 1 := nu_one ν hν
    rw [show (∑ s : Matrix (Fin r) (Fin n) F, (if s * j0 = 1 then ν (s * j0) else 0)) =
        ∑ s : Matrix (Fin r) (Fin n) F, (if s * j0 = 1 then (1 : ℚ) else 0) from
        Finset.sum_congr rfl fun s _ => by split_ifs with h <;> simp [h, hν1]]
    rw [Finset.sum_boole]
    obtain ⟨s0, hs0⟩ := hj0
    have : 0 < (Finset.univ.filter fun s : Matrix (Fin r) (Fin n) F => s * j0 = 1).card :=
      Finset.card_pos.2 ⟨s0, by simp [hs0]⟩
    exact_mod_cast this.ne'
  exact (mul_eq_zero.1 h1).resolve_right h3

end Key

/-- Graphs of injective partial linear maps of `F^n`. -/
abbrev PI (F : Type) [Field F] (n : ℕ) := {Γ : Submodule F ((Fin n → F) × (Fin n → F)) // IsPI Γ}

section PIsec
variable [Fintype F] [DecidableEq F]

instance subFinite {n : ℕ} : Finite (Submodule F ((Fin n → F) × (Fin n → F))) :=
  Finite.of_injective (fun S : Submodule F ((Fin n → F) × (Fin n → F)) =>
    (S : Set ((Fin n → F) × (Fin n → F)))) SetLike.coe_injective

noncomputable instance subFintype {n : ℕ} : Fintype (Submodule F ((Fin n → F) × (Fin n → F))) :=
  Fintype.ofFinite _

noncomputable instance (priority := high) piFintype {n : ℕ} : Fintype (PI F n) := Fintype.ofFinite _

/-- The functions `B ↦ [B extends Γ]`, `Γ` a partial-map graph, are linearly independent. -/
def ClaimB (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Prop :=
  ∀ g : PI F n → ℚ, (∀ B : Matrix (Fin n) (Fin n) F, ∑ Γ : PI F n, E Γ.1 B * g Γ = 0) → ∀ Γ, g Γ = 0

theorem inj_one {r : ℕ} : ∀ y : Fin r → F, (1 : Matrix (Fin r) (Fin r) F) *ᵥ y = 0 → y = 0 := by
  intro y hy
  simpa using hy

theorem pi_diag {r : ℕ} : IsPI (diag (F := F) r) := pi_graphOf inj_one inj_one

theorem nu_exists {r : ℕ} (hB : ClaimB F r) : ∃ ν : Matrix (Fin r) (Fin r) F → ℚ, NuProp ν := by
  classical
  let X : Matrix (Matrix (Fin r) (Fin r) F) (PI F r) ℚ := Matrix.of fun A Γ => E Γ.1 A
  have hinj : Function.Injective X.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hX : ∀ B, (X.mulVecLin g) B = ∑ Γ : PI F r, E Γ.1 B * g Γ := fun B => rfl
    have := hB g (fun B => by
      have := congrFun hg B
      rwa [hX] at this)
    funext Γ
    exact this Γ
  have hrank : Xᵀ.rank = Fintype.card (PI F r) := by
    rw [Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card]
  have hsurj : Function.Surjective Xᵀ.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card]
  obtain ⟨ν, hν⟩ := hsurj (fun Γ => if Γ.1 = diag r then 1 else 0)
  have hXT : ∀ Γ : PI F r, (Xᵀ.mulVecLin ν) Γ = ∑ A, E Γ.1 A * ν A := fun Γ => rfl
  refine ⟨ν, ?_, ?_⟩
  · have := congrFun hν ⟨diag r, pi_diag⟩
    rw [hXT] at this
    simpa using this
  · intro Γ hΓ hne
    have := congrFun hν ⟨Γ, hΓ⟩
    rw [hXT] at this
    simpa [hne] using this

theorem key_sq {n r : ℕ} (hr : r = n) (g : Matrix (Fin n) (Fin r) F → ℚ)
    (hg : ∀ s : Matrix (Fin r) (Fin n) F,
      ∑ j : Matrix (Fin n) (Fin r) F, (if s * j = 1 then g j else 0) = 0)
    (j0 : Matrix (Fin n) (Fin r) F) (hj0 : ∃ s : Matrix (Fin r) (Fin n) F, s * j0 = 1) : g j0 = 0 := by
  subst hr
  obtain ⟨s0, hs0⟩ := hj0
  have h := hg s0
  rw [Fintype.sum_eq_single j0] at h
  · rwa [if_pos hs0] at h
  · intro j hj
    rw [if_neg]
    intro hsj
    apply hj
    have h1 : j0 * s0 = 1 := mul_eq_one_comm.1 hs0
    calc j = (j0 * s0) * j := by rw [h1, Matrix.one_mul]
      _ = j0 * (s0 * j) := Matrix.mul_assoc _ _ _
      _ = j0 := by rw [hsj, Matrix.mul_one]

theorem key_all {n r : ℕ} (hr : r ≤ n) (hB : r < n → ClaimB F r) (g : Matrix (Fin n) (Fin r) F → ℚ)
    (hg : ∀ s : Matrix (Fin r) (Fin n) F,
      ∑ j : Matrix (Fin n) (Fin r) F, (if s * j = 1 then g j else 0) = 0)
    (j0 : Matrix (Fin n) (Fin r) F) (hj0 : ∃ s : Matrix (Fin r) (Fin n) F, s * j0 = 1) : g j0 = 0 := by
  rcases lt_or_eq_of_le hr with h | h
  · obtain ⟨ν, hν⟩ := nu_exists (hB h)
    exact key ν hν g hg j0 hj0
  · exact key_sq h g hg j0 hj0

theorem mul_eq_one_iff_transpose {a b : ℕ} (s : Matrix (Fin a) (Fin b) F) (t : Matrix (Fin b) (Fin a) F) :
    s * t = 1 ↔ tᵀ * sᵀ = 1 := by
  rw [← Matrix.transpose_mul]
  constructor
  · intro h
    rw [h, Matrix.transpose_one]
  · intro h
    have := congrArg Matrix.transpose h
    rwa [Matrix.transpose_transpose, Matrix.transpose_one] at this

theorem key_all_T {n r : ℕ} (hr : r ≤ n) (hB : r < n → ClaimB F r) (H : Matrix (Fin r) (Fin n) F → ℚ)
    (hH : ∀ j : Matrix (Fin n) (Fin r) F, (∃ s : Matrix (Fin r) (Fin n) F, s * j = 1) →
      ∑ s : Matrix (Fin r) (Fin n) F, (if s * j = 1 then H s else 0) = 0)
    (s0 : Matrix (Fin r) (Fin n) F) (hs0 : ∃ t : Matrix (Fin n) (Fin r) F, s0 * t = 1) : H s0 = 0 := by
  have key' := key_all hr hB (fun t => H tᵀ) ?_ s0ᵀ ?_
  · simpa using key'
  · intro s'
    by_cases hs' : ∃ t : Matrix (Fin n) (Fin r) F, s' * t = 1
    · obtain ⟨t, ht⟩ := hs'
      have h := hH s'ᵀ ⟨tᵀ, (mul_eq_one_iff_transpose s' t).1 ht⟩
      refine Eq.trans ?_ h
      let e : Matrix (Fin n) (Fin r) F ≃ Matrix (Fin r) (Fin n) F :=
        ⟨Matrix.transpose, Matrix.transpose, fun M => Matrix.transpose_transpose M,
          fun M => Matrix.transpose_transpose M⟩
      refine Fintype.sum_equiv e _ _ ?_
      intro t'
      simp only [e, Equiv.coe_fn_mk]
      by_cases h1 : s' * t' = 1
      · rw [if_pos h1, if_pos ((mul_eq_one_iff_transpose s' t').1 h1)]
      · rw [if_neg h1, if_neg (mt (mul_eq_one_iff_transpose s' t').2 h1)]
    · push Not at hs'
      exact Finset.sum_eq_zero fun t _ => by rw [if_neg (hs' t)]
  · obtain ⟨t, ht⟩ := hs0
    exact ⟨tᵀ, (mul_eq_one_iff_transpose s0 t).1 ht⟩

end PIsec

section ClaimBsec
variable [Fintype F] [DecidableEq F]

/-- The dimension of the image side of `Γ`. -/
noncomputable def dimS {n : ℕ} (Γ : Submodule F ((Fin n → F) × (Fin n → F))) : ℕ :=
  Module.finrank F (Γ.map (LinearMap.snd F (Fin n → F) (Fin n → F)))

theorem exists_j_of {n r : ℕ} (Γ : Submodule F ((Fin n → F) × (Fin n → F))) (hΓ : IsPI Γ)
    (u : Matrix (Fin n) (Fin r) F) (hU : ∀ y, ∃ z ∈ Γ, z.2 = u *ᵥ y)
    (hsub : ∀ z ∈ Γ, ∃ y, z.2 = u *ᵥ y) : ∃ j : Matrix (Fin n) (Fin r) F, graphOf j u = Γ := by
  choose w hw using fun i : Fin r => hU (Pi.single i 1)
  let j : Matrix (Fin n) (Fin r) F := Matrix.of fun a i => (w i).1 a
  have hw2 : ∀ i a, (w i).2 a = u a i := by
    intro i a
    rw [(hw i).2]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hjy : ∀ y, (j *ᵥ y, u *ᵥ y) = ∑ i, y i • w i := by
    intro y
    refine Prod.ext ?_ ?_
    · funext a
      simp only [j, Matrix.mulVec, dotProduct, Matrix.of_apply, Prod.fst_sum, Prod.smul_fst,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · funext a
      simp only [Matrix.mulVec, dotProduct, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hw2]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmem : ∀ y, (j *ᵥ y, u *ᵥ y) ∈ Γ := by
    intro y
    rw [hjy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hw i).1
  refine ⟨j, le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := (mem_graphOf j u z).1 hz
    exact hmem y
  · intro z hz
    obtain ⟨y, hy⟩ := hsub z hz
    have hdiff : z - (j *ᵥ y, u *ᵥ y) ∈ Γ := Γ.sub_mem hz (hmem y)
    have h2 : (z - (j *ᵥ y, u *ᵥ y)).2 = 0 := by simp [hy]
    have h1 := hΓ.2 _ hdiff h2
    have hz' : z = (j *ᵥ y, u *ᵥ y) := by
      refine Prod.ext ?_ hy
      simpa [sub_eq_zero] using h1
    rw [hz', mem_graphOf]
    exact ⟨y, rfl⟩

theorem exists_basis_matrix' {n : ℕ} (U : Submodule F (Fin n → F)) (r : ℕ) (hr : Module.finrank F U = r) :
    ∃ u : Matrix (Fin n) (Fin r) F,
      (∀ y, u *ᵥ y ∈ U) ∧ (∀ z ∈ U, ∃ y, u *ᵥ y = z) ∧ (∀ y, u *ᵥ y = 0 → y = 0) := by
  subst hr
  exact exists_basis_matrix U

theorem claimB_step {n : ℕ} (hBr : ∀ r < n, ClaimB F r) : ClaimB F n := by
  classical
  intro g hg
  suffices h : ∀ m, ∀ Γ : PI F n, dimS Γ.1 = m → g Γ = 0 from fun Γ => h _ Γ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IHm =>
  intro Γ0 hΓ0
  set U := Γ0.1.map (LinearMap.snd F (Fin n → F) (Fin n → F)) with hUdef
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank F U = r := ⟨_, rfl⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_basis_matrix' U r hr
  have hrm : r = m := by rw [← hr]; exact hΓ0
  have hrn : r ≤ n := by
    have := Submodule.finrank_le U
    rwa [Module.finrank_fin_fun, hr] at this
  obtain ⟨u', hu'⟩ := exists_left_inv u hu3
  -- Γ0 is a graph over u
  have hU0 : ∀ y, ∃ z ∈ Γ0.1, z.2 = u *ᵥ y := by
    intro y
    obtain ⟨z, hz, hz2⟩ := (Submodule.mem_map).1 (hu1 y)
    exact ⟨z, hz, hz2⟩
  have hsub0 : ∀ z ∈ Γ0.1, ∃ y, z.2 = u *ᵥ y := by
    intro z hz
    obtain ⟨y, hy⟩ := hu2 z.2 ⟨z, hz, rfl⟩
    exact ⟨y, hy.symm⟩
  obtain ⟨j0, hj0⟩ := exists_j_of Γ0.1 Γ0.2 u hU0 hsub0
  have hj0inj : ∀ y, j0 *ᵥ y = 0 → y = 0 := by
    intro y hy
    have hmem : (j0 *ᵥ y, u *ᵥ y) ∈ Γ0.1 := by
      rw [← hj0, mem_graphOf]
      exact ⟨y, rfl⟩
    exact hu3 y (Γ0.2.1 _ hmem hy)
  let G : Matrix (Fin n) (Fin r) F → ℚ := fun j =>
    if hj : (∀ y, j *ᵥ y = 0 → y = 0) then g ⟨graphOf j u, pi_graphOf hj hu3⟩ else 0
  have hG0 : G j0 = g Γ0 := by
    simp only [G, dif_pos hj0inj]
    congr 1
    exact Subtype.ext hj0
  rw [← hG0]
  -- the fibre identity
  have hsnd : ∀ j : Matrix (Fin n) (Fin r) F,
      (graphOf j u).map (LinearMap.snd F (Fin n → F) (Fin n → F)) = U := by
    intro j
    apply le_antisymm
    · rintro w ⟨z, hz, rfl⟩
      obtain ⟨y, rfl⟩ := (mem_graphOf j u z).1 hz
      exact hu1 y
    · intro w hw
      obtain ⟨y, rfl⟩ := hu2 w hw
      exact ⟨(j *ᵥ y, u *ᵥ y), (mem_graphOf j u _).2 ⟨y, rfl⟩, rfl⟩
  have hle : ∀ (Γ : Submodule F ((Fin n → F) × (Fin n → F))) (s : Matrix (Fin r) (Fin n) F),
      Fits Γ (u * s) → Γ.map (LinearMap.snd F (Fin n → F) (Fin n → F)) ≤ U := by
    rintro Γ s hfit w ⟨z, hz, rfl⟩
    have := hfit z hz
    simp only [LinearMap.snd_apply]
    rw [← this, ← Matrix.mulVec_mulVec]
    exact hu1 _
  apply key_all hrn (fun h => hBr r h) G ?_ j0 (exists_left_inv j0 hj0inj)
  intro s
  have hgB := hg (u * s)
  refine Eq.trans ?_ hgB
  -- left side: sum over partial maps fitting `u * s` with full image
  have hL : ∑ Γ : PI F n, E Γ.1 (u * s) * g Γ =
      ∑ Γ ∈ Finset.univ.filter (fun Γ : PI F n => Fits Γ.1 (u * s) ∧ dimS Γ.1 = r), g Γ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    by_cases hf : Fits Γ.1 (u * s)
    · rw [E_eq_one hf, one_mul]
      by_cases hd : dimS Γ.1 = r
      · rw [if_pos ⟨hf, hd⟩]
      · rw [if_neg (fun h => hd h.2)]
        have hlt : dimS Γ.1 < m := by
          rw [← hrm]
          have := Submodule.finrank_mono (hle Γ.1 s hf)
          rw [hr] at this
          exact lt_of_le_of_ne this hd
        exact IHm _ hlt Γ rfl
    · rw [E_eq_zero hf, zero_mul, if_neg (fun h => hf h.1)]
  rw [hL, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj => (⟨graphOf j u, pi_graphOf
      (inj_of_left_inv (Finset.mem_filter.1 hj).2) hu3⟩ : PI F n)) ?_ ?_ ?_ ?_
  · intro j hj
    have hsj := (Finset.mem_filter.1 hj).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(fits_graphOf_iff j u _).2 (by rw [Matrix.mul_assoc, hsj, Matrix.mul_one]), ?_⟩
    simp only [dimS]
    rw [hsnd j, hr]
  · intro j1 _ j2 _ h
    have h' : graphOf j1 u = graphOf j2 u := congrArg Subtype.val h
    apply mat_eq_of_mulVec
    intro y
    have hmem : (j1 *ᵥ y, u *ᵥ y) ∈ graphOf j2 u := by
      rw [← h', mem_graphOf]
      exact ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := (mem_graphOf j2 u _).1 hmem
    simp only [Prod.mk.injEq] at hy'
    have hyy : y' = y := by
      have : u *ᵥ (y' - y) = 0 := by rw [Matrix.mulVec_sub, hy'.2, sub_self]
      exact sub_eq_zero.1 (hu3 _ this)
    rw [← hy'.1, hyy]
  · intro Γ hΓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΓ
    obtain ⟨hf, hd⟩ := hΓ
    have hEq : Γ.1.map (LinearMap.snd F (Fin n → F) (Fin n → F)) = U :=
      Submodule.eq_of_le_of_finrank_eq (hle Γ.1 s hf) (by rw [hr]; exact hd)
    have hUΓ : ∀ y, ∃ z ∈ Γ.1, z.2 = u *ᵥ y := by
      intro y
      have : u *ᵥ y ∈ Γ.1.map (LinearMap.snd F (Fin n → F) (Fin n → F)) := by
        rw [hEq]; exact hu1 y
      obtain ⟨z, hz, hz2⟩ := (Submodule.mem_map).1 this
      exact ⟨z, hz, hz2⟩
    have hsubΓ : ∀ z ∈ Γ.1, ∃ y, z.2 = u *ᵥ y := by
      intro z hz
      have : z.2 ∈ U := by rw [← hEq]; exact ⟨z, hz, rfl⟩
      obtain ⟨y, hy⟩ := hu2 z.2 this
      exact ⟨y, hy.symm⟩
    obtain ⟨j, hj⟩ := exists_j_of Γ.1 Γ.2 u hUΓ hsubΓ
    have hsj : s * j = 1 := by
      have h1 : u * s * j = u := (fits_graphOf_iff j u _).1 (hj ▸ hf)
      calc s * j = (u' * u) * (s * j) := by rw [hu', Matrix.one_mul]
        _ = u' * (u * s * j) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, hu']
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsj⟩, ?_⟩
    exact Subtype.ext hj
  · intro j hj
    have hinj := inj_of_left_inv (Finset.mem_filter.1 hj).2
    simp only [G, dif_pos hinj]

theorem claimB_all : ∀ n, ClaimB F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH => exact claimB_step IH

end ClaimBsec

section ClaimAsec
variable [Fintype F] [DecidableEq F]

/-- Rank of a square matrix. -/
noncomputable def rk {n : ℕ} (B : Matrix (Fin n) (Fin n) F) : ℕ :=
  Module.finrank F (LinearMap.range (Matrix.toLin' B))

theorem rk_le {n : ℕ} (B : Matrix (Fin n) (Fin n) F) : rk B ≤ n := by
  have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' B))
  rwa [Module.finrank_fin_fun] at this

theorem mem_range_toLin' {n : ℕ} (B : Matrix (Fin n) (Fin n) F) (x : Fin n → F) :
    B *ᵥ x ∈ LinearMap.range (Matrix.toLin' B) :=
  ⟨x, by simp [Matrix.toLin'_apply]⟩

/-- The functions `Γ ↦ ∑_{B extends Γ} h B` determine `h`. -/
theorem claimA {n : ℕ} (h : Matrix (Fin n) (Fin n) F → ℚ)
    (hh : ∀ C D : Matrix (Fin n) (Fin n) F, IsPI (graphOf C D) →
      ∑ B : Matrix (Fin n) (Fin n) F, (if B * C = D then h B else 0) = 0) :
    ∀ B, h B = 0 := by
  suffices H : ∀ m, ∀ B : Matrix (Fin n) (Fin n) F, n - rk B = m → h B = 0 from
    fun B => H _ B rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IHm =>
  intro B0 hB0
  have hhigh : ∀ B, rk B0 < rk B → h B = 0 := fun B hB =>
    IHm (n - rk B) (by have := rk_le B; have := rk_le B0; omega) B rfl
  set U := LinearMap.range (Matrix.toLin' B0) with hUdef
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank F U = r := ⟨_, rfl⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_basis_matrix' U r hr
  obtain ⟨u', hu'⟩ := exists_left_inv u hu3
  have hrn : r ≤ n := by rw [← hr]; exact rk_le B0
  have huu : ∀ w ∈ U, u *ᵥ (u' *ᵥ w) = w := by
    intro w hw
    obtain ⟨y, rfl⟩ := hu2 w hw
    have : u' *ᵥ (u *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, hu', Matrix.one_mulVec]
    rw [this]
  have hcancel : ∀ s t : Matrix (Fin r) (Fin n) F, u * s = u * t → s = t := by
    intro s t hst
    calc s = (u' * u) * s := by rw [hu', Matrix.one_mul]
      _ = u' * (u * s) := Matrix.mul_assoc _ _ _
      _ = u' * (u * t) := by rw [hst]
      _ = (u' * u) * t := (Matrix.mul_assoc _ _ _).symm
      _ = t := by rw [hu', Matrix.one_mul]
  have hj : ∀ j : Matrix (Fin n) (Fin r) F, (∃ s : Matrix (Fin r) (Fin n) F, s * j = 1) →
      ∑ s : Matrix (Fin r) (Fin n) F, (if s * j = 1 then h (u * s) else 0) = 0 := by
    rintro j ⟨s1, hs1⟩
    have hjinj := inj_of_left_inv hs1
    have hpi : IsPI (graphOf (j * u') (u * u')) := by
      constructor
      · intro z hz h1
        obtain ⟨y, rfl⟩ := (mem_graphOf _ _ z).1 hz
        simp only at h1 ⊢
        rw [← Matrix.mulVec_mulVec] at h1 ⊢
        rw [hjinj _ h1, Matrix.mulVec_zero]
      · intro z hz h2
        obtain ⟨y, rfl⟩ := (mem_graphOf _ _ z).1 hz
        simp only at h2 ⊢
        rw [← Matrix.mulVec_mulVec] at h2 ⊢
        rw [hu3 _ h2, Matrix.mulVec_zero]
    have h0 := hh (j * u') (u * u') hpi
    have e1 : ∀ B : Matrix (Fin n) (Fin n) F, (B * (j * u') = u * u' ↔ B * j = u) := by
      intro B
      constructor
      · intro hB
        calc B * j = B * j * (u' * u) := by rw [hu', Matrix.mul_one]
          _ = (B * (j * u')) * u := by simp only [Matrix.mul_assoc]
          _ = u := by rw [hB, Matrix.mul_assoc, hu', Matrix.mul_one]
      · intro hB
        rw [← Matrix.mul_assoc, hB]
    have e2 : ∀ s : Matrix (Fin r) (Fin n) F, (u * s * j = u ↔ s * j = 1) := by
      intro s
      constructor
      · intro hs
        calc s * j = (u' * u) * (s * j) := by rw [hu', Matrix.one_mul]
          _ = u' * (u * s * j) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hs, hu']
      · intro hs
        rw [Matrix.mul_assoc, hs, Matrix.mul_one]
    have hsum1 : ∑ B : Matrix (Fin n) (Fin n) F, (if B * (j * u') = u * u' then h B else 0) =
        ∑ B : Matrix (Fin n) (Fin n) F, (if B * j = u then h B else 0) :=
      Finset.sum_congr rfl fun B _ => by
        by_cases hB : B * j = u
        · rw [if_pos hB, if_pos ((e1 B).2 hB)]
        · rw [if_neg hB, if_neg (mt (e1 B).1 hB)]
    have hsum2 : ∑ s : Matrix (Fin r) (Fin n) F, (if s * j = 1 then h (u * s) else 0) =
        ∑ B ∈ Finset.univ.image (fun s : Matrix (Fin r) (Fin n) F => u * s),
          (if B * j = u then h B else 0) := by
      rw [Finset.sum_image (fun s _ t _ hst => hcancel s t hst)]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s * j = 1
      · rw [if_pos hs, if_pos ((e2 s).2 hs)]
      · rw [if_neg hs, if_neg (mt (e2 s).1 hs)]
    rw [hsum2]
    refine Eq.trans ?_ h0
    rw [hsum1]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro B _ hBim
    by_cases hBj : B * j = u
    · rw [if_pos hBj]
      apply hhigh
      have hUle : U ≤ LinearMap.range (Matrix.toLin' B) := by
        intro w hw
        obtain ⟨y, rfl⟩ := hu2 w hw
        rw [← hBj, ← Matrix.mulVec_mulVec]
        exact mem_range_toLin' B _
      have hnle : ¬ LinearMap.range (Matrix.toLin' B) ≤ U := by
        intro hle
        apply hBim
        refine Finset.mem_image.2 ⟨u' * B, Finset.mem_univ _, ?_⟩
        apply mat_eq_of_mulVec
        intro x
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact huu _ (hle (mem_range_toLin' B x))
      have hlt : U < LinearMap.range (Matrix.toLin' B) := lt_of_le_of_ne hUle (fun h => hnle (h ▸ le_rfl))
      exact Submodule.finrank_lt_finrank_of_lt hlt
    · rw [if_neg hBj]
  -- apply the transposed key lemma
  set s0 : Matrix (Fin r) (Fin n) F := u' * B0 with hs0def
  have hs0 : ∃ t : Matrix (Fin n) (Fin r) F, s0 * t = 1 := by
    apply exists_right_inv
    intro y
    obtain ⟨x, hx⟩ := hu1 y
    refine ⟨x, ?_⟩
    rw [hs0def, ← Matrix.mulVec_mulVec]
    have : B0 *ᵥ x = u *ᵥ y := by simpa [Matrix.toLin'_apply] using hx
    rw [this, Matrix.mulVec_mulVec, hu', Matrix.one_mulVec]
  have hB0 : B0 = u * s0 := by
    apply mat_eq_of_mulVec
    intro x
    rw [hs0def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (huu _ (mem_range_toLin' B0 x)).symm
  rw [hB0]
  exact key_all_T hrn (fun _ => claimB_all r) (fun s => h (u * s)) hj s0 hs0

end ClaimAsec

section Final
variable [Fintype F] [DecidableEq F]

/-- The swap `(x, y) ↦ (y, x)` applied to a subspace. -/
def sw {n : ℕ} (Γ : Submodule F ((Fin n → F) × (Fin n → F))) : Submodule F ((Fin n → F) × (Fin n → F)) :=
  Γ.map ((LinearMap.snd F (Fin n → F) (Fin n → F)).prod (LinearMap.fst F (Fin n → F) (Fin n → F)))

theorem mem_sw {n : ℕ} (Γ : Submodule F ((Fin n → F) × (Fin n → F))) (z : (Fin n → F) × (Fin n → F)) :
    z ∈ sw Γ ↔ (z.2, z.1) ∈ Γ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hz
    exact ⟨(z.2, z.1), hz, by simp⟩

theorem sw_sw {n : ℕ} (Γ : Submodule F ((Fin n → F) × (Fin n → F))) : sw (sw Γ) = Γ := by
  ext z
  rw [mem_sw, mem_sw]

theorem sw_graphOf {n r : ℕ} (C D : Matrix (Fin n) (Fin r) F) : sw (graphOf C D) = graphOf D C := by
  ext z
  rw [mem_sw, mem_graphOf, mem_graphOf]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simp only [Prod.mk.injEq] at hy ⊢
    exact Prod.ext hy.2 hy.1
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

theorem pi_sw {n : ℕ} {Γ : Submodule F ((Fin n → F) × (Fin n → F))} (h : IsPI Γ) : IsPI (sw Γ) := by
  constructor
  · intro z hz h1
    exact h.2 _ ((mem_sw Γ z).1 hz) h1
  · intro z hz h2
    exact h.1 _ ((mem_sw Γ z).1 hz) h2

/-- Columns of a solution of `M C = C` lie in the eigenspace of `M` for `1`. (This equivalence and the
count below are the statement and proof of the earlier edition mo-360516.) -/
def colsEquiv {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    {C : Matrix (Fin n) (Fin n) F // M * C = C} ≃
      (Fin n → Module.End.eigenspace (Matrix.toLin' M) 1) where
  toFun C j := ⟨fun i => C.1 i j, by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]
    ext i
    have := congrFun (congrFun C.2 i) j
    rw [Matrix.mul_apply] at this
    rw [Matrix.mulVec, dotProduct]
    exact this⟩
  invFun v := ⟨Matrix.of fun i j => (v j : Fin n → F) i, by
    ext i j
    have h := (v j).2
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul] at h
    have := congrFun h i
    rw [Matrix.mulVec, dotProduct] at this
    rw [Matrix.mul_apply]
    simpa using this⟩
  left_inv C := by
    ext i j
    rfl
  right_inv v := by
    funext j
    rfl

theorem card_fix {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    Nat.card {C : Matrix (Fin n) (Fin n) F // A * B * C = C} =
      Nat.card F ^ (n * Module.finrank F (Module.End.eigenspace (Matrix.toLin' (A * B)) 1)) := by
  classical
  rw [Nat.card_congr (colsEquiv (A * B)), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := F)]
  rw [Module.card_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    ← pow_mul, mul_comm]

theorem count_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    ((Nat.card F : ℚ) ^ (n * Module.finrank F (Module.End.eigenspace (Matrix.toLin' (A * B)) 1))) =
      ∑ C : Matrix (Fin n) (Fin n) F, ∑ D : Matrix (Fin n) (Fin n) F,
        (if B * C = D ∧ A * D = C then (1 : ℚ) else 0) := by
  have h1 : ∀ C : Matrix (Fin n) (Fin n) F,
      (∑ D : Matrix (Fin n) (Fin n) F, (if B * C = D ∧ A * D = C then (1 : ℚ) else 0)) =
        if A * B * C = C then 1 else 0 := by
    intro C
    rw [Fintype.sum_eq_single (B * C)]
    · by_cases hC : A * B * C = C
      · rw [if_pos ⟨rfl, by rw [← Matrix.mul_assoc]; exact hC⟩, if_pos hC]
      · rw [if_neg (fun h => hC (by rw [Matrix.mul_assoc]; exact h.2)), if_neg hC]
    · intro D hD
      rw [if_neg]
      rintro ⟨h, _⟩
      exact hD h.symm
  rw [Finset.sum_congr rfl fun C _ => h1 C, Finset.sum_boole]
  have h2 := card_fix A B
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
  rw [h2]
  push_cast
  rfl

theorem det_L_ne_zero {n : ℕ} :
    (Matrix.of fun A B : Matrix (Fin n) (Fin n) F =>
      ((Nat.card F : ℚ) ^ (n * Module.finrank F
        (Module.End.eigenspace (Matrix.toLin' (A * B)) 1)))).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨h, hne, hL⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hne
  funext B0
  refine claimA h ?_ B0
  -- the value of `V` on a subspace
  let V : Submodule F ((Fin n → F) × (Fin n → F)) → ℚ := fun Γ => ∑ B, E Γ B * h B
  have hV : ∀ C D : Matrix (Fin n) (Fin n) F,
      V (graphOf C D) = ∑ B : Matrix (Fin n) (Fin n) F, (if B * C = D then h B else 0) := by
    intro C D
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [E_graphOf]
    split_ifs <;> simp
  let w : Submodule F ((Fin n → F) × (Fin n → F)) → ℕ := fun Γ =>
    (Finset.univ.filter fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
      graphOf p.1 p.2 = Γ).card
  -- step 1: rewrite `L h = 0`
  have hA : ∀ A : Matrix (Fin n) (Fin n) F,
      ∑ Γ : Submodule F ((Fin n → F) × (Fin n → F)), (w Γ : ℚ) * (E (sw Γ) A * V Γ) = 0 := by
    intro A
    have h0 := congrFun hL A
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h0
    refine Eq.trans ?_ h0
    have e1 : ∀ B : Matrix (Fin n) (Fin n) F,
        ((Nat.card F : ℚ) ^ (n * Module.finrank F (Module.End.eigenspace (Matrix.toLin' (A * B)) 1))) * h B
          = ∑ p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F,
              E (graphOf p.2 p.1) A * (if B * p.1 = p.2 then h B else 0) := by
      intro B
      rw [count_eq]
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [E_graphOf]
      by_cases h1 : B * p.1 = p.2
      · by_cases h2 : A * p.2 = p.1
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl fun B _ => e1 B, Finset.sum_comm]
    have e2 : ∀ p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F,
        ∑ B : Matrix (Fin n) (Fin n) F, E (graphOf p.2 p.1) A * (if B * p.1 = p.2 then h B else 0)
          = E (sw (graphOf p.1 p.2)) A * V (graphOf p.1 p.2) := by
      intro p
      rw [← Finset.mul_sum, hV, sw_graphOf]
    rw [Finset.sum_congr rfl fun p _ => e2 p]
    rw [← Finset.sum_fiberwise' Finset.univ
      (fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F => graphOf p.1 p.2)
      (fun Γ => E (sw Γ) A * V Γ)]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  -- step 2: pass to partial-map graphs and apply `ClaimB`
  let g : PI F n → ℚ := fun Γ' => (w (sw Γ'.1) : ℚ) * V (sw Γ'.1)
  have hg : ∀ A : Matrix (Fin n) (Fin n) F, ∑ Γ' : PI F n, E Γ'.1 A * g Γ' = 0 := by
    intro A
    have h1 := hA A
    let e : Submodule F ((Fin n → F) × (Fin n → F)) ≃ Submodule F ((Fin n → F) × (Fin n → F)) :=
      ⟨sw, sw, sw_sw, sw_sw⟩
    have h2 := Fintype.sum_equiv e (fun Γ' => (w (sw Γ') : ℚ) * (E Γ' A * V (sw Γ')))
      (fun Γ => (w Γ : ℚ) * (E (sw Γ) A * V Γ)) (fun Γ' => by simp [e, sw_sw])
    rw [← h2] at h1
    refine Eq.trans ?_ h1
    have hvan : ∀ Γ' : Submodule F ((Fin n → F) × (Fin n → F)),
        (w (sw Γ') : ℚ) * (E Γ' A * V (sw Γ')) ≠ 0 → IsPI Γ' := by
      intro Γ' hΓ'
      have hE : E Γ' A ≠ 0 := fun h0 => hΓ' (by rw [h0, zero_mul, mul_zero])
      have hVn : V (sw Γ') ≠ 0 := fun h0 => hΓ' (by rw [h0, mul_zero, mul_zero])
      have hfit : Fits Γ' A := by
        by_contra hc
        exact hE (E_eq_zero hc)
      obtain ⟨B, _, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero hVn
      have hfitB : Fits (sw Γ') B := by
        by_contra hc
        exact hB (by rw [E_eq_zero hc, zero_mul])
      constructor
      · intro z hz h1
        rw [← hfit z hz, h1, Matrix.mulVec_zero]
      · intro z hz h2
        have := hfitB (z.2, z.1) ((mem_sw Γ' _).2 (by simpa using hz))
        simp only at this
        rw [← this, h2, Matrix.mulVec_zero]
    rw [← Finset.sum_filter_of_ne (p := IsPI) (fun Γ' _ hne => hvan Γ' hne)]
    rw [Finset.sum_subtype (Finset.univ.filter IsPI) (p := IsPI) (by simp)]
    refine Finset.sum_congr rfl fun Γ' _ => ?_
    simp only [g]
    ring
  have hg0 := claimB_all n g hg
  -- step 3: conclude
  intro C D hCD
  rw [← hV]
  have h1 := hg0 ⟨sw (graphOf C D), pi_sw hCD⟩
  simp only [g, sw_sw] at h1
  have hw : (w (graphOf C D) : ℚ) ≠ 0 := by
    have : 0 < w (graphOf C D) := Finset.card_pos.2 ⟨(C, D), by simp⟩
    exact_mod_cast this.ne'
  exact (mul_eq_zero.1 h1).resolve_left hw

end Final

end OMA.Helpers.M360516c2

theorem OMA.solution : type_of% @OMA.S_mo_360516_c2.main := by
  intro F _ _ _ n
  exact OMA.Helpers.M360516c2.det_L_ne_zero
