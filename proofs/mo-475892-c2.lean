import OMAStatements.S_mo_475892_c2

open Polynomial Matrix Module
open OMA.S_mo_475892_c2

namespace SimpleSpectrum

variable {n : ℕ}

/- 由行列式判据取得每个根的特征向量。根互异，故这些向量线性无关。 -/
theorem eigenbasis {K : Type} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (hs : A.charpoly.Splits) (hd : A.charpoly.Separable) : SimpleEigenbasis A := by
  -- 显式取域自带的非平凡性，避免经正则局部环实例引入 Cayley–Hamilton。
  let : Nontrivial K := DivisionRing.toNontrivial
  classical
  let s := A.charpoly.roots.toFinset
  have hc : Fintype.card s = n := by
    unfold s
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hd),
      ← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let μ : Fin n → K := fun i => (e i).val
  have hi : Function.Injective μ := Subtype.coe_injective.comp e.injective
  have hev (i : Fin n) : Module.End.HasEigenvalue A.toLin' (μ i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact (mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp (e i).property)
  choose v hv using fun i => (hev i).exists_hasEigenvector
  have hl := Module.End.eigenvectors_linearIndependent' A.toLin' μ hi v hv
  have hdim : Fintype.card (Fin n) = finrank K (Fin n → K) :=
    (Module.finrank_fintype_fun_eq_card K).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hl hdim, μ, hi, ?_⟩
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv

/- 在特征基上计算多项式，标量因子正是特征多项式在相应根处的值。 -/
theorem onBasis {K : Type} [Field K] {A : Matrix (Fin n) (Fin n) K}
    (h : SimpleEigenbasis A) : aeval A A.charpoly = 0 := by
  obtain ⟨b, μ, _, hv⟩ := h
  apply (Matrix.toLinAlgEquiv' (n := Fin n) (R := K)).injective
  rw [← aeval_algHom_apply, map_zero]
  change aeval A.toLin' A.charpoly = 0
  apply b.ext
  intro i
  have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLin' (μ i)).mp
    (Module.End.hasEigenvalue_of_hasEigenvector (hv i))
  rw [Matrix.charpoly_toLin'] at hr
  rw [Module.End.aeval_apply_of_hasEigenvector (hv i), hr, zero_smul]
  rfl

theorem specialize {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    ∃ φ : MvPolynomial (Fin n × Fin n) ℤ →+* R, (generic n).map φ = A := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => A ij.1 ij.2), ?_⟩
  ext i j
  exact MvPolynomial.eval₂Hom_X' _ _ (i, j)

/- 用固定次数的 resultant 给出坐标环中的判别式（相差一个符号）。
   特征零域中导数的次数可精确计算，包括 n = 0 的情形。 -/
noncomputable def delta (n : ℕ) : MvPolynomial (Fin n × Fin n) ℤ :=
  let p := (generic n).charpoly
  resultant p p.derivative n (n - 1)

theorem delta_test {K : Type} [Field K] [CharZero K]
    (φ : MvPolynomial (Fin n × Fin n) ℤ →+* K) :
    φ (delta n) ≠ 0 ↔ ((generic n).map φ).charpoly.Separable := by
  let : Nontrivial K := DivisionRing.toNontrivial
  let p := ((generic n).map φ).charpoly
  have hd : p.natDegree = n := by simp [p]
  have he : φ (delta n) = resultant p p.derivative := by
    rw [natDegree_derivative, hd]
    unfold delta p
    rw [Matrix.charpoly_map, derivative_map, resultant_map_map]
  rw [he, ← isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)]
  exact (separable_def p).symm

theorem delta_ne_zero (n : ℕ) : delta n ≠ 0 := by
  let d : Fin n → ℚ := fun i => (i.val : ℚ)
  have hi : Function.Injective d := fun _ _ he => Fin.ext (Nat.cast_injective he)
  obtain ⟨φ, hφ⟩ := specialize (Matrix.diagonal d)
  have h : φ (delta n) ≠ 0 := by
    rw [delta_test, hφ, Matrix.charpoly_diagonal, separable_prod_X_sub_C_iff]
    exact hi
  exact fun he => h (by rw [he, map_zero])

/- 将坐标环嵌入分式域，再嵌入泛特征多项式的分裂域。
   一个这样的点已经能检测每个整系数多项式是否为零。 -/
theorem dense (p : MvPolynomial (Fin n × Fin n) ℤ)
    (h : ∀ (K : Type) [Field K] (φ : MvPolynomial (Fin n × Fin n) ℤ →+* K),
      SimpleEigenbasis ((generic n).map φ) → φ p = 0) : p = 0 := by
  let R := MvPolynomial (Fin n × Fin n) ℤ
  let F := FractionRing R
  let ι := algebraMap R F
  have hi : Function.Injective ι := IsFractionRing.injective R F
  let q := ((generic n).map ι).charpoly
  have hq : q.Separable :=
    (delta_test ι).mp (fun he => delta_ne_zero n (hi (he.trans (map_zero ι).symm)))
  let L := q.SplittingField
  let : Nontrivial L := DivisionRing.toNontrivial
  let j := algebraMap F L
  have he : ((generic n).map (j.comp ι)).charpoly = q.map j :=
    Matrix.charpoly_map ((generic n).map ι) j
  have hb : SimpleEigenbasis ((generic n).map (j.comp ι)) := by
    apply eigenbasis
    · rw [he]
      exact SplittingField.splits q
    · rw [he]
      exact hq.map
  exact (j.injective.comp hi) ((h L (j.comp ι) hb).trans (map_zero (j.comp ι)).symm)

theorem naturality {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    φ.mapMatrix (aeval A A.charpoly) = aeval (A.map φ) (A.map φ).charpoly := by
  rw [Matrix.charpoly_map]
  refine map_aeval_eq_aeval_map (φ := φ) (ψ := φ.mapMatrix) ?_ A.charpoly A
  apply RingHom.ext
  intro x
  change Matrix.scalar (Fin n) (φ x) = (Matrix.scalar (Fin n) x).map φ
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

theorem universal (n : ℕ) : aeval (generic n) (generic n).charpoly = 0 := by
  ext i j : 1
  apply dense
  intro K _ φ hb
  exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j)
    ((naturality φ (generic n)).trans (onBasis hb))

end SimpleSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_475892_c2.main := by
  intro n
  refine ⟨fun _ _ A => SimpleSpectrum.eigenbasis A, SimpleSpectrum.dense, ?_⟩
  intro R _ A
  obtain ⟨φ, rfl⟩ := SimpleSpectrum.specialize A
  rw [← SimpleSpectrum.naturality, SimpleSpectrum.universal, map_zero]
