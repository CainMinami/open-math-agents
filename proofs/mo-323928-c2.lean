import OMAStatements.S_mo_323928_c2
import Mathlib

/-!
Proof of the c2 edition.
* The last conjunct (question 1) is the earlier edition's proof (proofs/mo-323928.lean, PR 74060 by @ivillar),
  copied with credit: `star`, `descent` and `parent` below; `K`-independent solutions are `L`-independent.
* Question 2: `n` independent solutions are the columns of a matrix `B`; by `descent` they are `L`-independent, so
  `B` is invertible, and `A B = σ(B)` column by column. Conversely the columns of an invertible `B` with
  `A B = σ(B)` are `L`-independent solutions, hence independent over the fixed field.
* Question 3: if `A B = conj(B)` with `B` invertible, conjugating gives `conj(A) conj(B) = B`, so
  `A conj(A) conj(B) = conj(B)` and `A conj(A) = 1`. Conversely, if `A conj(A) = 1`, every
  `B = conj(μ) 1 + μ conj(A)` satisfies `A B = conj(B)`; it is invertible for `μ = t + i` with `t` a natural number
  such that `conj(μ)/μ` is not a root of the characteristic polynomial of `-conj(A)`, and such `t` exist because
  `t ↦ (t - i)/(t + i)` is injective.
-/

namespace OMA.P_mo_323928_c2

open OMA.S_mo_323928_c2 Module

variable {L : Type} [Field L] (σ : L →+* L) {n : ℕ}

/-- `σ` applied in each coordinate. -/
def sv (x : Fin n → L) : Fin n → L := fun k => σ (x k)

theorem star {ι : Type} (v : ι → Fin n → L) (s : Set ι) (hv : LinearIndepOn L v s) :
    LinearIndepOn L (fun i => sv σ (v i)) s := by
  classical
  rw [linearIndepOn_iff]
  intro l hl hcomb
  have hsupp : ∀ i ∈ l.support, i ∈ s := fun i hi => (Finsupp.mem_supported L l).1 hl hi
  have hS : LinearIndepOn L id (v '' s) := hv.id_image
  ext j
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hj : j ∈ s
  · have hjmem : v j ∈ hS.extend (Set.subset_univ _) :=
      hS.subset_extend (Set.subset_univ _) (Set.mem_image_of_mem v hj)
    let φ := (Basis.extend hS).coord ⟨v j, hjmem⟩
    have hφ : ∀ i ∈ s, φ (v i) = if i = j then 1 else 0 := by
      intro i hi
      have himem : v i ∈ hS.extend (Set.subset_univ _) :=
        hS.subset_extend (Set.subset_univ _) (Set.mem_image_of_mem v hi)
      have hvi : v i = Basis.extend hS ⟨v i, himem⟩ := by
        rw [Basis.extend_apply_self]
      rw [hvi, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : (⟨v i, himem⟩ : hS.extend (Set.subset_univ _)) ≠ ⟨v j, hjmem⟩ := by
          intro h
          exact hij (hv.injOn hi hj (congrArg Subtype.val h))
        rw [if_neg hne, if_neg hij]
    let B : Fin n → L := fun k => φ (fun m => if k = m then 1 else 0)
    have hφsum : ∀ x : Fin n → L, φ x = ∑ k, x k * B k := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ φ x]
      rfl
    have key : ∀ i ∈ s, ∑ k, σ (v i k) * σ (B k) = if i = j then 1 else 0 := by
      intro i hi
      have h1 := hφ i hi
      rw [hφsum] at h1
      have h2 := congrArg σ h1
      rw [map_sum] at h2
      simp only [map_mul] at h2
      rw [h2]
      split_ifs <;> simp
    have hk : ∀ k, ∑ i ∈ l.support, l i * σ (v i k) = 0 := by
      intro k
      have := congrFun hcomb k
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      simpa [sv, Finset.sum_apply] using this
    calc l j = ∑ i ∈ l.support, l i * (if i = j then 1 else 0) := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
          split_ifs with h
          · rfl
          · push_neg at h
            exact h
      _ = ∑ i ∈ l.support, l i * ∑ k, σ (v i k) * σ (B k) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [key i (hsupp i hi)]
      _ = ∑ k, σ (B k) * ∑ i ∈ l.support, l i * σ (v i k) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by simp [hk]
  · by_contra h
    exact hj (hsupp j (Finsupp.mem_support_iff.2 h))

theorem descent {ι : Type} (A : Matrix (Fin n) (Fin n) L) (v : ι → Fin n → L)
    (hsol : ∀ i, A.mulVec (v i) = sv σ (v i)) (s : Finset ι) :
    LinearIndepOn (fixedField σ) v ↑s → LinearIndepOn L v ↑s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.coe_empty]
    exact linearIndepOn_empty L v
  | insert a t ha ih =>
    intro hK
    rw [Finset.coe_insert] at hK ⊢
    have ha' : a ∉ (↑t : Set ι) := by simpa using ha
    rw [linearIndepOn_insert ha'] at hK ⊢
    obtain ⟨hKt, hKa⟩ := hK
    have hLt := ih hKt
    refine ⟨hLt, fun hmem => hKa ?_⟩
    obtain ⟨l, hl, hla⟩ := (Finsupp.mem_span_image_iff_linearCombination L).1 hmem
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hla
    have hsupp : ∀ i ∈ l.support, i ∈ (↑t : Set ι) := fun i hi => (Finsupp.mem_supported L l).1 hl hi
    have e1 : ∀ k, ∑ i ∈ l.support, σ (l i) * σ (v i k) = σ (v a k) := by
      intro k
      rw [← hla]
      simp [Finset.sum_apply, map_sum, map_mul]
    have hA : A.mulVec (v a) = ∑ i ∈ l.support, l i • sv σ (v i) := by
      rw [← hla, Matrix.mulVec_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mulVec_smul, hsol]
    have e2 : ∀ k, ∑ i ∈ l.support, l i * σ (v i k) = σ (v a k) := by
      intro k
      have h1 := congrFun (hsol a) k
      rw [hA] at h1
      simpa [sv, Finset.sum_apply] using h1
    have hfix : ∀ i ∈ l.support, σ (l i) = l i := by
      have hstar := star σ v _ hLt
      rw [linearIndepOn_iff] at hstar
      let l' : ι →₀ L := Finsupp.mapRange (fun x => σ x - x) (by simp) l
      have hl' : l' ∈ Finsupp.supported L L (↑t : Set ι) := by
        rw [Finsupp.mem_supported] at hl ⊢
        exact (Finsupp.support_mapRange).trans hl
      have hcomb : Finsupp.linearCombination L (fun i => sv σ (v i)) l' = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro i; simp)]
        rw [Finsupp.sum]
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sv, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, e1, e2, sub_self]
      have h0 := hstar l' hl' hcomb
      intro i _
      have := congrArg (fun f : ι →₀ L => f i) h0
      simp only [l', Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    rw [← hla]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have hiK : l i ∈ fixedField σ := by
      simp [fixedField, hfix i hi]
    have hvi : v i ∈ Submodule.span (fixedField σ) (v '' ↑t) :=
      Submodule.subset_span ⟨i, hsupp i hi, rfl⟩
    have := Submodule.smul_mem (Submodule.span (fixedField σ) (v '' ↑t))
      (⟨l i, hiK⟩ : fixedField σ) hvi
    exact this

theorem parent : ∀ (L : Type) [Field L] (σ : L →+* L) (n m : ℕ)
    (A : Matrix (Fin n) (Fin n) L) (v : Fin m → Fin n → L),
    (∀ i, A.mulVec (v i) = fun k => σ (v i k)) →
    LinearIndependent (fixedField σ) v → m ≤ n := by
  intro L _ σ n m A v hsol hK
  have hK' : LinearIndepOn (fixedField σ) v ↑(Finset.univ : Finset (Fin m)) := by
    rw [Finset.coe_univ]
    exact linearIndepOn_univ_iff.2 hK
  have hL := descent σ A v hsol Finset.univ hK'
  rw [Finset.coe_univ, linearIndepOn_univ_iff] at hL
  have := hL.fintype_card_le_finrank
  simpa using this

theorem q2 (L : Type) [Field L] (σ : L →+* L) (n : ℕ) (A : Matrix (Fin n) (Fin n) L) :
    (∃ v : Fin n → Fin n → L, (∀ i, A.mulVec (v i) = fun k => σ (v i k)) ∧
      LinearIndependent (fixedField σ) v) ↔
    ∃ B : Matrix (Fin n) (Fin n) L, IsUnit B ∧ A * B = B.map σ := by
  constructor
  · rintro ⟨v, hsol, hK⟩
    have hK' : LinearIndepOn (fixedField σ) v ↑(Finset.univ : Finset (Fin n)) := by
      rw [Finset.coe_univ]
      exact linearIndepOn_univ_iff.2 hK
    have hL := descent σ A v hsol Finset.univ hK'
    rw [Finset.coe_univ, linearIndepOn_univ_iff] at hL
    refine ⟨Matrix.of fun k i => v i k, ?_, ?_⟩
    · rw [← Matrix.linearIndependent_cols_iff_isUnit]
      exact hL
    · ext k i
      have h := congrFun (hsol i) k
      simp only [Matrix.mulVec, dotProduct] at h
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
      exact h
  · rintro ⟨B, hB, hAB⟩
    refine ⟨fun i k => B k i, fun i => ?_, ?_⟩
    · funext k
      have h := congrFun (congrFun hAB k) i
      simp only [Matrix.mul_apply, Matrix.map_apply] at h
      simp only [Matrix.mulVec, dotProduct]
      exact h
    · have hL : LinearIndependent L B.col := Matrix.linearIndependent_cols_iff_isUnit.2 hB
      exact LinearIndependent.restrict_scalars (R := fixedField σ) (K := L)
        (fun r s h => Subtype.ext (by simpa using h)) hL

lemma conj_conj_map {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (B.map (starRingEnd ℂ)).map (starRingEnd ℂ) = B := by
  ext i j
  simp

lemma exists_good (n : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) :
    ∃ μ : ℂ, μ ≠ 0 ∧ IsUnit ((starRingEnd ℂ μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + μ • C) := by
  classical
  set p := (-C).charpoly
  have hp : p ≠ 0 := (Matrix.charpoly_monic (-C)).ne_zero
  have hfin : {z : ℂ | p.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hp
  let f : ℕ → ℂ := fun t => ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I)
  have hden : ∀ t : ℕ, ((t : ℂ) + Complex.I) ≠ 0 := by
    intro t h
    have := congrArg Complex.im h
    simp at this
  have hinj : Function.Injective f := by
    intro s t h
    simp only [f] at h
    rw [div_eq_div_iff (hden s) (hden t)] at h
    have h2 := congrArg Complex.im h
    simp at h2
    exact_mod_cast (by linarith : (s : ℝ) = t)
  have hinf := Set.infinite_range_of_injective hinj
  obtain ⟨z, ⟨t, rfl⟩, hz⟩ : ∃ z ∈ Set.range f, z ∉ {z : ℂ | p.IsRoot z} := by
    by_contra h
    push_neg at h
    exact hinf (hfin.subset h)
  refine ⟨(t : ℂ) + Complex.I, hden t, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hconj : starRingEnd ℂ ((t : ℂ) + Complex.I) = f t * ((t : ℂ) + Complex.I) := by
    simp only [f, div_mul_cancel₀ _ (hden t)]
    simp [map_add, Complex.conj_I, sub_eq_add_neg]
  have hM : (starRingEnd ℂ ((t : ℂ) + Complex.I)) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      ((t : ℂ) + Complex.I) • C =
      ((t : ℂ) + Complex.I) • (Matrix.scalar (Fin n) (f t) - -C) := by
    rw [hconj, smul_sub, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, mul_smul]
    simp only [smul_neg, sub_neg_eq_add]
    rw [smul_comm (f t) ((t : ℂ) + Complex.I) (1 : Matrix (Fin n) (Fin n) ℂ)]
  rw [hM, Matrix.det_smul, ← Matrix.eval_charpoly]
  simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def] at hz
  exact mul_ne_zero (pow_ne_zero _ (hden t)) hz

theorem q3 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (∃ v : Fin n → Fin n → ℂ, (∀ i, A.mulVec (v i) = fun k => starRingEnd ℂ (v i k)) ∧
      LinearIndependent (fixedField (starRingEnd ℂ)) v) ↔
    A * A.map (starRingEnd ℂ) = 1 := by
  rw [q2 ℂ (starRingEnd ℂ) n A]
  constructor
  · rintro ⟨B, hB, hAB⟩
    have h1 : A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) = B := by
      have := congrArg (fun M => M.map (starRingEnd ℂ)) hAB
      simp only [Matrix.map_mul, conj_conj_map] at this
      exact this
    have hBc : IsUnit (B.map (starRingEnd ℂ)) := by
      have := hB.map (RingHom.mapMatrix (m := Fin n) (starRingEnd ℂ))
      simpa using this
    have h2 : (A * A.map (starRingEnd ℂ)) * B.map (starRingEnd ℂ) = 1 * B.map (starRingEnd ℂ) := by
      rw [mul_assoc, h1, one_mul, hAB]
    exact hBc.mul_left_inj.1 h2
  · intro h
    obtain ⟨μ, _, hU⟩ := exists_good n (A.map (starRingEnd ℂ))
    refine ⟨_, hU, ?_⟩
    rw [mul_add, mul_smul_comm, mul_smul_comm, h, mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [add_comm]

end OMA.P_mo_323928_c2

theorem OMA.solution : type_of% @OMA.S_mo_323928_c2.main :=
  ⟨OMA.P_mo_323928_c2.q2, OMA.P_mo_323928_c2.q3, OMA.P_mo_323928_c2.parent⟩
