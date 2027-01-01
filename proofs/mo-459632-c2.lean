import OMAStatements.S_mo_459632_c2

open OMA.S_mo_459632_c2 MvPolynomial
open scoped Classical
noncomputable section
namespace OMA.S_mo_459632_c2

variable {n : ℕ} (B : Coordinates n) (S : Finset (Part n))

def expand (a : Part n → ℚ) : Sym n := ∑ i ∈ S, a i • B i

lemma readEntry (a : Part n → ℚ) {p : Part n} (hp : p ∈ S) :
    B.repr (expand B S a) p = a p := by
  simp only [expand, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp
  · intro i _ hi
    simp [hi]

lemma product (a b : Part n → ℚ) :
    B.repr (expand B S a * expand B S b) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * b j) • table B i j := by
  unfold expand
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, map_sum, map_smul, smul_smul, table, mul_comm (b _) (a _)]

lemma reconstruct (f : Sym n) (hs : (B.repr f).support ⊆ S) :
    expand B S (B.repr f) = f := by
  have h := B.linearCombination_repr f
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at h
  exact h

lemma completeDegree (d : ℕ) :
    IsHomogeneous (hsymm (Fin n) ℚ d) d := by
  unfold hsymm
  apply IsHomogeneous.sum
  intro s _
  have aux (t : Multiset (Fin n)) :
      IsHomogeneous (t.map (X : Fin n → MvPolynomial (Fin n) ℚ)).prod t.card := by
    induction t using Multiset.induction_on with
    | empty => simpa using isHomogeneous_one (Fin n) ℚ
    | cons i t ih =>
      simpa [add_comm] using (isHomogeneous_X ℚ i).mul ih
  simpa only [s.property] using aux s.val

lemma schurDegree (p : Part n) : IsHomogeneous (schur p) (weight p) := by
  rw [schur, Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  simp only [Matrix.of_apply]
  rw [Units.smul_def]
  apply (homogeneousSubmodule (Fin n) ℚ (weight p)).smul_of_tower_mem
  change IsHomogeneous _ (weight p)
  by_cases h : ∀ i, (σ i).val ≤ p.val (σ i) + i.val
  · let d := fun i => p.val (σ i) + i.val - (σ i).val
    have hd : (∑ i, d i) = weight p := by
      apply Nat.add_right_cancel (m := ∑ i, (σ i).val)
      rw [← Finset.sum_add_distrib]
      simp only [d, Nat.sub_add_cancel (h _), Finset.sum_add_distrib,
        Equiv.sum_comp σ p.val, Equiv.sum_comp σ Fin.val, weight]
    rw [← hd]
    apply IsHomogeneous.prod
    intro i _
    rw [if_pos (h i)]
    exact completeDegree _
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
    exact isHomogeneous_zero _ _ _

lemma valExpand (a : Part n → ℚ) :
    (expand B S a).val = ∑ i ∈ S, a i • (B i).val := by
  let L := (symmetricSubalgebra (Fin n) ℚ).val.toLinearMap
  change L (∑ i ∈ S, a i • B i) = _
  simp only [map_sum, map_smul]
  rfl

lemma grading (jt : ∀ p, (B p).val = schur p) (f : Sym n) :
    f.val.totalDegree = (B.repr f).support.sup weight := by
  let T := (B.repr f).support
  have hf : f.val = ∑ i ∈ T, B.repr f i • (B i).val := by
    rw [← valExpand, reconstruct B T f (by exact fun _ h => h)]
  apply le_antisymm
  · conv_lhs => rw [hf]
    apply totalDegree_finsetSum_le
    intro i hi
    apply (totalDegree_smul_le _ _).trans
    have hn : (B i).val ≠ 0 := fun he => B.ne_zero i (Subtype.ext he)
    have hh : IsHomogeneous (B i).val (weight i) := jt i ▸ schurDegree i
    rw [hh.totalDegree hn]
    exact Finset.le_sup hi
  · apply Finset.sup_le
    intro p hp
    by_contra! h
    let a := fun i => if weight p = weight i then B.repr f i else 0
    have hz : expand B T a = 0 := by
      apply Subtype.ext
      change (expand B T a).val = (0 : MvPolynomial (Fin n) ℚ)
      rw [valExpand, ← homogeneousComponent_eq_zero _ _ h]
      conv_rhs => rw [hf, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (B i).val ∈ homogeneousSubmodule (Fin n) ℚ (weight i) := by
        rw [jt]; exact schurDegree i
      rw [map_smul, homogeneousComponent_of_mem hi]
      by_cases he : weight p = weight i <;> simp [a, he]
    have he := readEntry B T a (p := p) hp
    rw [hz, map_zero] at he
    exact (Finsupp.mem_support_iff.mp hp) (by simpa [a] using he.symm)

variable (graded : ∀ f : Sym n, f.val.totalDegree = (B.repr f).support.sup weight)
include graded

lemma bounded (f : Sym n) {D : ℕ} (h : f.val.totalDegree ≤ D) :
    (B.repr f).support ⊆ box n D := by
  rw [graded] at h
  intro p hp
  apply Finset.mem_subtype.mpr
  apply Finset.mem_Iic.mpr
  intro i
  exact (Finset.single_le_sum (f := p.val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans ((Finset.le_sup (f := weight) hp).trans h)

lemma witness (f : Sym n) (hf : 0 < f.val.totalDegree) :
    ∃ p ∈ (B.repr f).support, 0 < weight p := by
  rw [graded] at hf
  by_contra! h
  exact (not_le_of_gt hf) (Finset.sup_le h)

lemma positive (a : Part n → ℚ) {i : Part n} (hi : i ∈ S)
    (hw : 0 < weight i) (ha : a i ≠ 0) :
    0 < (expand B S a).val.totalDegree := by
  rw [graded]
  apply hw.trans_le
  apply Finset.le_sup
  rw [Finsupp.mem_support_iff, readEntry B S a hi]
  exact ha

end OMA.S_mo_459632_c2

theorem OMA.solution : type_of% @OMA.S_mo_459632_c2.main := by
  intro n B jt c
  have graded := grading B jt
  let D := c.support.sup weight
  let S := box n D
  constructor
  · rintro ⟨f,g,hf,hg,e⟩
    have df : f.val ≠ 0 := by intro h; simp [h] at hf
    have dg : g.val ≠ 0 := by intro h; simp [h] at hg
    have hd : f.val.totalDegree + g.val.totalDegree = D := by
      rw [← totalDegree_mul_of_isDomain df dg]
      change (f * g).val.totalDegree = D
      rw [e, graded, B.repr.apply_symm_apply]
    have sf := bounded B graded f (D := D) (by omega)
    have sg := bounded B graded g (D := D) (by omega)
    refine ⟨fun i j => B.repr f i * B.repr g j, ?_, ?_, ?_⟩
    · rw [← product B S, reconstruct B S f sf, reconstruct B S g sg, e,
        B.repr.apply_symm_apply]
    · intros
      ring
    · obtain ⟨i,hi,wi⟩ := witness B graded f hf
      obtain ⟨j,hj,wj⟩ := witness B graded g hg
      exact ⟨i,sf hi,j,sg hj,wi,wj,mul_ne_zero (Finsupp.mem_support_iff.mp hi)
        (Finsupp.mem_support_iff.mp hj)⟩
  · rintro ⟨M,he,hm,i,hi,j,hj,wi,wj,hij⟩
    let a := fun k => M k j
    let b := fun l => M i l / M i j
    refine ⟨expand B S a, expand B S b, positive B S graded a hi wi hij,
      positive B S graded b hj wj (div_ne_zero hij hij), ?_⟩
    apply B.repr.injective
    rw [product, B.repr.apply_symm_apply, ← he]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
    have h : a k * b l = M k l := by
      dsimp [a,b]
      rw [← mul_div_assoc, div_eq_iff hij]
      exact (hm k hk l hl i hi j hj).symm
    rw [h]
