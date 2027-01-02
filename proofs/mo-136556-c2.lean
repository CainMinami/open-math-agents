import OMAStatements.S_mo_136556_c2

open MeasureTheory OMA.S_mo_136556_c2
open scoped RealInnerProductSpace
noncomputable section
namespace Galerkin
def e (i : I) : E := lp.single 2 i 1
@[simp] lemma en (i : I) : ‖e i‖ = 1 := by
  simp [e, lp.norm_single (by norm_num : (0:ENNReal) < 2)]
@[simp] lemma ei (i : I) (x : E) : ⟪e i, x⟫ = x i := by
  simp [e, lp.inner_single_left]
@[simp] lemma ec (i j : I) : e i j = if i = j then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply, eq_comm]

def w (n : ℕ) : ℝ := n + 1
lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity
def a (i : I) : ℝ := if i.2 then (w i.1)⁻¹ else 1
lemma ap (i : I) : 0 < a i := by unfold a; split; exact inv_pos.mpr (wp _); norm_num
lemma contract (i : I) (x : ℝ) : ‖a i * x‖ ≤ ‖x‖ := by
  rw [norm_mul, Real.norm_of_nonneg (ap i).le]
  apply mul_le_of_le_one_left (norm_nonneg _)
  unfold a
  split
  · exact inv_le_one_of_one_le₀ (by unfold w; simp)
  · exact le_rfl

def L : E →ₗ[ℝ] E where
  toFun x := ⟨fun i => a i * x i, (lp.memℓp x).mono' (fun i => contract i (x i))⟩
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by ext i; exact mul_left_comm _ _ _
def J : E →L[ℝ] E := L.mkContinuous 1 fun x => by
  rw [one_mul]
  exact lp.norm_mono (by norm_num) fun i => contract i (x i)
lemma Jc (x : E) (i : I) : J x i = a i * x i := rfl
lemma inj : Function.Injective J := by
  intro x y h
  ext i
  exact mul_left_cancel₀ (ap i).ne' (congrArg (fun z : E => z i) h)
lemma Je (i : I) : J (e i) = a i • e i := by
  ext j
  rw [Jc]
  by_cases h : i = j <;> simp [h]
lemma fixE (n : ℕ) : J (e (n,false)) = e (n,false) := by simp [Je, a]

lemma nc : ¬ IsCompactOperator J := by
  intro h
  obtain ⟨K,hK,hsub⟩ := h.image_closedBall_subset_compact 1
  have he : ∀ n : ℕ, e (n,false) ∈ K :=
    fun n => hsub ⟨_, by simp [Metric.mem_closedBall], fixE n⟩
  obtain ⟨_,_,φ,hφ,ht⟩ := hK.tendsto_subseq he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq 1 one_pos
  have hlt := hN N le_rfl (N+1) (by omega)
  rw [dist_eq_norm] at hlt
  have bad := lt_of_le_of_lt (lp.norm_apply_le_norm (by norm_num) _ (φ N,false)) hlt
  simp [Function.comp, (hφ (Nat.lt_succ_self N)).ne'] at bad

def B (r : ℕ → ℝ) (i : I) : E :=
  e (i.1,false) + (if i.2 then -r i.1 else r i.1) • e (i.1,true)
def b := B w
lemma Jb (i : I) : J (b i) = B (fun _ => 1) i := by
  obtain ⟨n,s⟩ := i
  cases s <;> simp [b,B,Je,a,smul_smul,(wp n).ne']

lemma total (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    (Submodule.span ℝ (Set.range (B r))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  have h (i : I) : ⟪B r i,x⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self i)))
  ext ⟨n,s⟩
  have h₁ := h (n,false)
  have h₂ := h (n,true)
  simp [B, inner_add_left, real_inner_smul_left] at h₁ h₂
  cases s
  · change x (n,false) = 0
    linarith
  · change x (n,true) = 0
    exact (mul_eq_zero.mp (show r n * x (n,true) = 0 by linarith)).resolve_left (hr n).ne'

lemma fullH : (Submodule.span ℝ (Set.range (J ∘ b))).topologicalClosure = ⊤ := by
  rw [show J ∘ b = B (fun _ => 1) from funext Jb]
  exact total _ fun _ => one_pos
lemma denseJ : DenseRange J := by
  intro x
  have h : Submodule.span ℝ (Set.range (J ∘ b)) ≤ LinearMap.range J.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨b i,rfl⟩)
  change x ∈ (LinearMap.range J.toLinearMap).topologicalClosure
  exact (Submodule.topologicalClosure_mono h) (by rw [fullH]; trivial)

lemma orth (i j : I) : ⟪J (b i), J (b j)⟫ = if i = j then 2 else 0 := by
  rw [Jb,Jb]
  obtain ⟨n,s⟩ := i
  obtain ⟨k,t⟩ := j
  cases s <;> cases t <;> by_cases h : n = k <;>
    simp only [B,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,ei,ec] <;>
    norm_num [h] <;> grind

def G (m : ℕ) (f : D) : E := ∑ i ∈ first m, (f (b i) / 2) • b i
lemma gm (m : ℕ) (f : D) : G m f ∈ trial b m := by
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

lemma test (m : ℕ) (f : D) (v : E) (hv : v ∈ trial b m) :
    ⟪J (G m f), J v⟫ = f v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    change j ∈ first m at hj
    simp only [G,map_sum,map_smul,sum_inner,real_inner_smul_left,orth]
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i _ h
      simp [h]
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
  | smul c x _ hx => simp [real_inner_smul_right,hx]

def P (m : ℕ) (x : E) := G m (pivot J x)
lemma proj (m : ℕ) (x : E) : P m x ∈ trial b m ∧
    ∀ v ∈ trial b m, ⟪J (P m x) - x, J v⟫ = 0 := by
  refine ⟨gm _ _, fun v hv => ?_⟩
  rw [inner_sub_left, P, test _ _ _ hv]
  exact sub_self _

lemma large (C : ℝ) : ∃ n, C < ‖b (n,false)‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine ⟨n,lt_of_lt_of_le ?_ (lp.norm_apply_le_norm (by norm_num) _ (n,true))⟩
  change C < ‖e (n,false) (n,true) + w n * e (n,true) (n,true)‖
  rw [ec,ec,if_neg (by simp),if_pos rfl,zero_add,mul_one,Real.norm_of_nonneg (wp n).le]
  unfold w
  linarith

lemma force : ∃ f : D, ∀ C : ℝ, ∃ n, C < ‖f (b (n,false))‖ := by
  by_contra! h
  let g : ℕ → D := fun n => InnerProductSpace.toDual ℝ E (b (n,false))
  have H (x : E) : ∃ C, ∀ n, ‖g n x‖ ≤ C := by
    obtain ⟨C,hC⟩ := h (InnerProductSpace.toDual ℝ E x)
    refine ⟨C,fun n => ?_⟩
    change ‖⟪b (n,false), x⟫‖ ≤ C
    rw [real_inner_comm]
    exact hC n
  obtain ⟨C,hC⟩ := banach_steinhaus H
  obtain ⟨n,hn⟩ := large C
  exact hn.not_ge (by simpa [g] using hC n)

lemma cut (n : ℕ) (f : D) :
    pivot J (J (G (2*n+1) f)) (e (n,false)) = f (b (n,false)) / 2 := by
  change ⟪J (G (2*n+1) f), J (e (n,false))⟫ = _
  rw [fixE, real_inner_comm]
  simp only [G,map_sum,map_smul,inner_sum,real_inner_smul_right,Jb,ei]
  have hi : (n,false) ∈ first (2*n+1) := by simp [first]; omega
  rw [Finset.sum_eq_single_of_mem _ hi]
  · simp [B]
  · rintro ⟨k,s⟩ hk hne
    have h : k ≠ n := by
      rintro rfl
      cases s
      · exact hne rfl
      · simp [first] at hk
    cases s <;> simp [B,h]

lemma cutP (n : ℕ) :
    P (2*n+1) (J (e (n,false))) = (1/2:ℝ) • b (n,false) := by
  rw [fixE,P,G]
  have hi : (n,false) ∈ first (2*n+1) := by simp [first]; omega
  rw [Finset.sum_eq_single_of_mem _ hi]
  · simp [pivot,Jb,B]
  · rintro ⟨k,s⟩ hk hne
    have h : k ≠ n := by
      rintro rfl
      cases s
      · exact hne rfl
      · simp [first] at hk
    cases s <;> simp [pivot,Jb,B,h]

lemma timeLp (x : E) : MemLp (fun t : ℝ => t • x) 2 μ := by
  unfold μ
  apply MemLp.of_bound (continuous_id.smul continuous_const).aestronglyMeasurable ‖x‖
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change ‖t • x‖ ≤ ‖x‖
  rw [norm_smul, Real.norm_of_nonneg ht.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le

end Galerkin
open Galerkin
theorem OMA.solution : type_of% @OMA.S_mo_136556_c2.main := by
  obtain ⟨f,hf⟩ := force
  refine ⟨J,b,P,0,f,(fun m t => t • G m f),(fun m _ => G m f),
    inj,denseJ,nc,total w wp,fullH,orth,proj,?_,rfl,?_,?_,?_⟩
  · intro C
    obtain ⟨n,hn⟩ := large (2*C)
    refine ⟨2*n+1,e (n,false),?_⟩
    rw [cutP,en,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  · unfold μ
    exact memLp_const f
  · intro m
    refine ⟨zero_smul _ _,timeLp _,?_,fun t => ⟨Submodule.smul_mem _ _ (gm _ _),gm _ _,?_,?_⟩⟩
    · unfold μ
      exact memLp_const _
    · simpa using (hasDerivAt_id' t).smul_const (G m f)
    · intro v hv
      change pivot J (J (G m f)) v + 0 = f v
      rw [add_zero]
      exact test m f v hv
  · intro C
    obtain ⟨n,hn⟩ := hf (2*(|C|+1))
    refine ⟨2*n+1,?_⟩
    rw [μ,setIntegral_const,Real.volume_real_Ioo]
    norm_num
    have h := (pivot J (J (G (2*n+1) f))).le_opNorm (e (n,false))
    rw [cut,en,mul_one,norm_div] at h
    norm_num at h hn
    nlinarith [le_abs_self C, sq_nonneg (‖pivot J (J (G (2*n+1) f))‖ - 1)]
