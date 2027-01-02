import OMAStatements.S_mo_156854

-- Credit: @sashaMSU
namespace OMA.S_mo_156854
open Matrix
open scoped NNReal
variable {ι κ : Type*} [Fintype ι]
lemma entry_le_peak (B : Matrix ι κ ℝ) (i : ι) (j : κ) : B i j^2 ≤ coordPeak B j := by
  have h := Finset.le_sup (s:=Finset.univ) (f:=fun i => ‖B i j‖₊^2) (Finset.mem_univ i)
  simpa [coordPeak,Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr h)
lemma row_le_lev [Fintype κ] (B : Matrix ι κ ℝ) (i : ι) : ∑ j,B i j^2 ≤ leverage B := by
  have h := Finset.le_sup (s:=Finset.univ) (f:=fun i => ∑ j,‖B i j‖₊^2) (Finset.mem_univ i)
  simpa [leverage,NNReal.coe_sum,Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr h)
lemma lev_le [Fintype κ] (B : Matrix ι κ ℝ) {a : ℝ} (ha : 0≤a) (h : ∀ i,∑ j,B i j^2≤a) : leverage B≤a := by
  lift a to ℝ≥0 using ha
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simpa [NNReal.coe_sum,Real.norm_eq_abs] using h i
lemma peak_le (B : Matrix ι κ ℝ) (j : κ) {a : ℝ} (ha : 0≤a) (h : ∀ i,B i j^2≤a) : coordPeak B j≤a := by
  lift a to ℝ≥0 using ha
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simpa [Real.norm_eq_abs] using h i
lemma cost_bounds [Fintype κ] (B : Matrix ι κ ℝ) : leverage B≤cost B ∧ cost B ≤ Fintype.card κ * leverage B := by
  have hp (j : κ) : 0≤coordPeak B j := NNReal.coe_nonneg _
  constructor
  · exact lev_le B (Finset.sum_nonneg fun j _ => hp j) (fun i => Finset.sum_le_sum fun j _ => entry_le_peak B i j)
  · calc cost B ≤ ∑ _ : κ,leverage B := Finset.sum_le_sum fun j _ => peak_le B j (NNReal.coe_nonneg _) fun i =>
          (Finset.single_le_sum (f:=fun j => B i j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (row_le_lev B i)
         _ = _ := by simp
end OMA.S_mo_156854

namespace OMA.S_mo_156854
open Matrix Set
open scoped Matrix.Norms.Elementwise

-- Cover the whole orthogonal group: one block then controls every column.
private lemma blocks (d : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ (t : ℕ) (O : Fin t → Matrix (Fin d) (Fin d) ℝ), 0 < t ∧ (∀ a, (O a)ᵀ * O a = 1) ∧
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 → ∃ a, ∀ j, 1-η ≤ ((O a * Q) j j)^2 := by
  classical
  let S := {Q : Matrix (Fin d) (Fin d) ℝ | Qᵀ * Q = 1}
  have compact : IsCompact S := by
    refine (isCompact_closedBall 0 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro Q hQ
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
    intro i j
    have h : ∑ l, Q l j ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congrArg (fun M => M j j) (show Qᵀ * Q = 1 from hQ)
    have hle := Finset.single_le_sum (f := fun l => Q l j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  let cap (U : S) := ⋂ j, {Q : Matrix (Fin d) (Fin d) ℝ | 1-η < ((U.valᵀ * Q) j j)^2}
  have op (U : S) : IsOpen (cap U) :=
    isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
  have cover : S ⊆ ⋃ U, cap U := by
    intro Q hQ
    refine mem_iUnion.mpr ⟨⟨Q,hQ⟩, mem_iInter.mpr fun j => ?_⟩
    change 1-η < ((Qᵀ * Q) j j)^2
    rw [show Qᵀ * Q = 1 from hQ, Matrix.one_apply_eq, one_pow]
    linarith
  obtain ⟨F,hF⟩ := compact.elim_finite_subcover cap op cover
  obtain ⟨U,hU⟩ := mem_iUnion.mp (hF (show 1 ∈ S by simp [S]))
  let e := Fintype.equivFin F
  refine ⟨_, fun i => (e.symm i).val.valᵀ,
    Fintype.card_pos_iff.mpr ⟨⟨U,(mem_iUnion.mp hU).choose⟩⟩, ?_, ?_⟩
  · intro i
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp (e.symm i).val.property
  · intro Q hQ
    obtain ⟨V,hV⟩ := mem_iUnion.mp (hF hQ)
    obtain ⟨hf,hc⟩ := mem_iUnion.mp hV
    refine ⟨e ⟨V,hf⟩, fun j => ?_⟩
    simp only [e.symm_apply_apply]
    exact (show 1-η < ((V.valᵀ * Q) j j)^2 from mem_iInter.mp hc j).le


variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
lemma same_projection (B W : Matrix ι κ ℝ) (hB : Bᵀ*B=1) (hW : Wᵀ*W=1)
    (hr : LinearMap.range W.mulVecLin = LinearMap.range B.mulVecLin) : ∃ Q : Matrix κ κ ℝ,Qᵀ*Q=1 ∧ B*Q=W := by
  have hq : B*(Bᵀ*W)=W := by
    rw [←Matrix.mul_assoc]
    ext i j
    obtain ⟨x,hx⟩ : W.col j ∈ LinearMap.range B.mulVecLin := hr ▸ ⟨Pi.single j 1,W.mulVec_single_one j⟩
    change B *ᵥ x=W.col j at hx
    exact congrFun (by rw [←hx,mulVec_mulVec,Matrix.mul_assoc,hB,Matrix.mul_one] : (B*Bᵀ) *ᵥ W.col j=W.col j) i
  refine ⟨_,?_,hq⟩
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,hq,hW]
lemma projection_coord (B : Matrix ι κ ℝ) (hB : Bᵀ*B=1) (i : ι) :
    ∑ l,((B*Bᵀ) l i)^2=∑ j,B i j^2 := by
  have h : (B*Bᵀ)ᵀ*(B*Bᵀ)=B*Bᵀ := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,←Matrix.mul_assoc,Matrix.mul_assoc B Bᵀ B,hB,Matrix.mul_one]
  have hh := congrArg (fun M : Matrix ι ι ℝ => M i i) h
  change (∑ l,(B*Bᵀ) l i*(B*Bᵀ) l i)=∑ j,B i j*B i j at hh
  simpa only [pow_two] using hh

private noncomputable def stacked {t d : ℕ} (a : ℝ) (O : Fin t → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin t × Fin d) (Fin d) ℝ := .of fun i j => a*O i.1 i.2 j
private lemma stack_iso {t d : ℕ} {a : ℝ} (hscale : (t:ℝ)*a^2=1) (O : Fin t → Matrix (Fin d) (Fin d) ℝ)
    (ho : ∀ k,(O k)ᵀ*O k=1) : (stacked a O)ᵀ*(stacked a O)=1 := by
  ext i j
  change ∑ kl : Fin t × Fin d, (a*O kl.1 kl.2 i)*(a*O kl.1 kl.2 j) = _
  rw [Fintype.sum_prod_type]
  calc ∑ k,∑ l,(a*O k l i)*(a*O k l j) = ∑ k,a^2*((O k)ᵀ*O k) i j := by
         simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, sq,
           mul_mul_mul_comm a _ a]
       _ = _ := by simp only [ho,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
                   rw [←mul_assoc,hscale,one_mul]
private lemma stack_lev {t d : ℕ} {a : ℝ} (ht : 0<t) (hd : 0<d) (O : Fin t → Matrix (Fin d) (Fin d) ℝ)
    (ho : ∀ k,(O k)ᵀ*O k=1) : leverage (stacked a O)=a^2 := by
  have eqr (i : Fin t × Fin d) : ∑ j,(stacked a O i j)^2=a^2 := by
    have hor := mul_eq_one_comm.mp (ho i.1)
    have hdiag := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i.2 i.2) hor
    change ∑ j,(a*O i.1 i.2 j)^2=a^2
    simp only [mul_pow,← Finset.mul_sum]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,←pow_two] at hdiag
    rw [hdiag,mul_one]
  exact le_antisymm (lev_le _ (sq_nonneg _) fun i => (eqr i).le)
    ((eqr (⟨0,ht⟩,⟨0,hd⟩)).symm.le.trans (row_le_lev _ _))
end OMA.S_mo_156854

open OMA.S_mo_156854 Matrix
theorem OMA.solution : type_of% @OMA.S_mo_156854.main := by
  refine ⟨fun _ _ _ _ => cost_bounds,fun _ _ _ _ _ => projection_coord,?_⟩
  intro d hd η hη
  obtain ⟨t,O,ht,ho,hn⟩ := blocks d η hη
  let a := (Real.sqrt t)⁻¹
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have ha : 0<a := inv_pos.mpr (Real.sqrt_pos.mpr ht')
  have hscale : (t:ℝ)*a^2=1 := by simp [a,inv_pow,Real.sq_sqrt ht'.le,ht'.ne']
  have hlev := stack_lev (a:=a) ht hd O ho
  have hB := stack_iso hscale O ho
  refine ⟨t,ht,stacked a O,hB,hlev.symm ▸ (sq_pos_of_pos ha),fun W hW hr => ?_⟩
  obtain ⟨Q,hQ,rfl⟩ := same_projection _ W hB hW hr
  obtain ⟨k,hk⟩ := hn Q hQ
  rw [hlev]
  have hpeak (j : Fin d) : a^2*(1-η) ≤ coordPeak (stacked a O*Q) j := by
    have he : (stacked a O*Q) (k,j) j = a*((O k * Q) j j) := by
      simp [Matrix.mul_apply,stacked,Finset.mul_sum,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (hk j) (sq_nonneg a)).trans
    rw [←mul_pow,←he]
    exact entry_le_peak _ _ _
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun j _ => hpeak j)
  simp; ring

