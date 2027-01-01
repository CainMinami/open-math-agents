import OMAStatements.S_mo_310173_c2
import Mathlib

open Matrix OMA.S_mo_310173_c2

namespace Mo310173c2

lemma exists_triangular_basis : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (_ : Module.finrank ℂ V = n) (f : V →ₗ[ℂ] V),
    ∃ b : Module.Basis (Fin n) ℂ V, ∀ i j, j < i → b.repr (f (b j)) i = 0 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ h f
    exact ⟨Module.finBasisOfFinrankEq ℂ V h, fun i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ h f
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (K := ℂ) (V := Module.Dual ℂ V)
      (Module.Dual.transpose (R := ℂ) f)
    obtain ⟨φ, hφ⟩ := hμ.exists_hasEigenvector
    have hφ1 : ∀ v, φ (f v) = μ * φ v := fun v => by
      have := LinearMap.congr_fun hφ.apply_eq_smul v
      simpa [Module.Dual.transpose_apply] using this
    have hφ0 : φ ≠ 0 := hφ.2
    obtain ⟨y, hy⟩ : ∃ y, φ y = 1 := by
      obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hφ0 (LinearMap.ext hc)
      exact ⟨(φ v)⁻¹ • v, by simp [hv]⟩
    have hsurj : LinearMap.range φ = ⊤ :=
      LinearMap.range_eq_top.2 fun c => ⟨c • y, by simp [hy]⟩
    have hdim : Module.finrank ℂ (LinearMap.ker φ) = n := by
      have := φ.finrank_range_add_finrank_ker
      rw [hsurj, finrank_top, Module.finrank_self] at this
      omega
    have hinv : ∀ v ∈ LinearMap.ker φ, f v ∈ LinearMap.ker φ := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hφ1, hv, mul_zero]
    obtain ⟨b, hb⟩ := ih (LinearMap.ker φ) hdim (f.restrict hinv)
    have hli : ∀ (c : ℂ), ∀ x ∈ LinearMap.ker φ, c • y + x = 0 → c = 0 := by
      intro c x hx hc
      have := congrArg φ hc
      rw [LinearMap.mem_ker] at hx
      simpa [hx, hy] using this
    have hsp : ∀ z : V, ∃ c : ℂ, z + c • y ∈ LinearMap.ker φ := fun z =>
      ⟨-φ z, by simp [hy]⟩
    let B := Module.Basis.mkFinSnoc b y hli hsp
    have hBc : ∀ j : Fin n, B j.castSucc = (b j : V) := fun j => by
      simp [B]
    refine ⟨B, fun i j hij => ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.castSucc :=
      ⟨j.castPred (ne_of_lt (lt_of_lt_of_le hij (Fin.le_last i))), by simp⟩
    have hexp : f (B j'.castSucc) =
        ∑ k : Fin n, (b.repr ((f.restrict hinv) (b j')) k) • B k.castSucc := by
      have h1 := congrArg (Subtype.val) (b.sum_repr ((f.restrict hinv) (b j')))
      rw [hBc]
      simp only [hBc]
      rw [LinearMap.coe_restrict_apply] at h1
      refine h1.symm.trans ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [hexp, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self]
    by_cases hk : j' < k
    · rw [hb k j' hk, zero_smul]
    · rw [Finsupp.single_apply, if_neg, smul_zero]
      intro h
      rw [← h] at hij
      exact hk (by simpa using hij)

lemma exists_triangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U V L : Matrix (Fin n) (Fin n) ℂ, U * V = 1 ∧ V * U = 1 ∧ L.IsUpperTriangular ∧
      M = U * L * V := by
  obtain ⟨b, hb⟩ := exists_triangular_basis n (Fin n → ℂ) (by simp) (Matrix.toLin' M)
  let e := Pi.basisFun ℂ (Fin n)
  refine ⟨e.toMatrix b, b.toMatrix e, LinearMap.toMatrix b b (Matrix.toLin' M), ?_, ?_, ?_, ?_⟩
  · exact e.toMatrix_mul_toMatrix_flip b
  · exact b.toMatrix_mul_toMatrix_flip e
  · intro i j hij
    rw [LinearMap.toMatrix_apply]
    exact hb i j hij
  · rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact (LinearMap.toMatrix'_toLin' M).symm

section hard
variable {K : Type} [Field K] {n : ℕ}

/-- Row sums over the blocks. -/
def sumBlock : Matrix (Fin n) (Fin n × Fin n) K := fun i p => if p.1 = i then 1 else 0

/-- Copy of the unknown `x j` in every place `(i, j)`. -/
def copyBlock : Matrix (Fin n × Fin n) (Fin n) K := fun p j => if p.2 = j then 1 else 0

lemma encode (M : Matrix (Fin n) (Fin n) K) :
    (sumBlock : Matrix (Fin n) (Fin n × Fin n) K) *
      (diagonal (fun p : Fin n × Fin n => M p.1 p.2) * (copyBlock : Matrix (Fin n × Fin n) (Fin n) K))
        = M := by
  ext i j
  rw [Matrix.mul_apply]
  simp [Matrix.diagonal_mul, sumBlock, copyBlock, Fintype.sum_prod_type]

lemma assembled (M : Matrix (Fin n) (Fin n) K) :
    fromBlocks (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) K) 0 (sumBlock (K := K) (n := n)) 0
      + diagonal (weight M) * fromBlocks 0 (-(copyBlock (K := K) (n := n))) 0 0
    = fromBlocks 1 (-(diagonal (fun p : Fin n × Fin n => M p.1 p.2) * (copyBlock (K := K) (n := n))))
        sumBlock 0 := by
  have : diagonal (weight M)
      = fromBlocks (diagonal (fun p : Fin n × Fin n => M p.1 p.2)) 0 0
          (0 : Matrix (Fin n) (Fin n) K) := by
    rw [← diagonal_zero, fromBlocks_diagonal]
    rfl
  rw [this, fromBlocks_multiply, fromBlocks_add]
  simp

end hard

end Mo310173c2

open Mo310173c2 in
theorem OMA.solution : type_of% @OMA.S_mo_310173_c2.main := by
  constructor
  · rintro n A B d ⟨t₀, ht⟩
    set D : Matrix (Fin n) (Fin n) ℂ := diagonal d * B with hD
    have hw : ∀ w : ℂ, diagonal (w • d) * B = w • D := by
      intro w
      rw [hD, ← Matrix.smul_mul, ← diagonal_smul]
    simp only [hw] at ht ⊢
    set C := A + t₀ • D with hC
    have hCd := (Matrix.isUnit_iff_isUnit_det _).1 ht
    obtain ⟨U, V, L, hUV, hVU, hL, hM⟩ := exists_triangular (C⁻¹ * D)
    have hU : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
    have hV : IsUnit V := ⟨⟨V, U, hVU, hUV⟩, rfl⟩
    refine ⟨C * U, V, 1 - t₀ • L, L, ht.mul hU, hV, ?_, hL, fun w => ?_⟩
    · intro i j hij
      have h1 : L i j = 0 := hL hij
      have h2 : i ≠ j := fun h => by simp [h] at hij
      simp [h1, h2]
    · have hCD : C * (U * L * V) = D := by
        rw [← hM, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCd, Matrix.one_mul]
      have hCU : C * U * V = C := by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
      have h3 : C * U * (1 - t₀ • L + w • L) * V = C * U * V + (w - t₀) • (C * (U * L * V)) := by
        have : 1 - t₀ • L + w • L = 1 + (w - t₀) • L := by rw [sub_smul]; abel
        rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      rw [h3, hCU, hCD, hC, sub_smul]
      abel
  · intro K _ n
    refine ⟨fromBlocks 1 0 (sumBlock (K := K) (n := n)) 0,
      fromBlocks 0 (-(copyBlock (K := K) (n := n))) 0 0, fun M => ?_⟩
    rw [assembled]
    refine ⟨?_, ?_, ?_⟩
    · rw [det_fromBlocks_one₁₁, Matrix.mul_neg, encode]
      simp
    · intro z y hz
      have hz' : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
      rw [hz', fromBlocks_mulVec] at hz
      have h1 := congrArg (fun g => g ∘ Sum.inl) hz
      have h2 := congrArg (fun g => g ∘ Sum.inr) hz
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, neg_mulVec, zero_mulVec,
        add_zero] at h1 h2
      rw [add_neg_eq_zero] at h1
      rw [h1, mulVec_mulVec, encode] at h2
      exact h2
    · rintro x y rfl
      refine ⟨Sum.elim ((diagonal (fun p : Fin n × Fin n => M p.1 p.2) * (copyBlock (K := K) (n := n))) *ᵥ x) x,
        by simp, ?_⟩
      rw [fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, neg_mulVec, zero_mulVec,
        add_zero, mulVec_mulVec]
      rw [encode, Matrix.one_mul, add_neg_cancel]
