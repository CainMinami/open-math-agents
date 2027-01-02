import OMAStatements.S_mo_495058

namespace OMA.S_mo_495058
open Matrix Finset Unitary
open scoped Matrix.Norms.L2Operator
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma conjugate_norm {n : ℕ} (U : unitary (Mat n)) (D : Mat n) :
    ‖conjStarAlgAut ℝ _ U D‖ = ‖D‖ :=
  (CStarRing.norm_mul_coe_unitary _ (star U)).trans (CStarRing.norm_coe_unitary_mul U D)

private lemma scale_diag {n : ℕ} (H : Mat n) (hs : H.IsHermitian) (u : ℝ) :
    (1:Mat n) - u • H = conjStarAlgAut ℝ _ hs.eigenvectorUnitary
      (diagonal (fun i => 1-u*hs.eigenvalues i)) := by
  conv_lhs => rw [hs.spectral_theorem]
  rw [show diagonal (fun i => 1-u*hs.eigenvalues i) = 1 - u • diagonal hs.eigenvalues by
    ext i j; by_cases h : i=j <;> simp [h],map_sub,map_one,map_smul]
  rfl

private lemma ev_norm {n : ℕ} (H : Mat n) (hs : H.IsHermitian) :
    ‖H‖ = ‖hs.eigenvalues‖ :=
  (congrArg norm hs.spectral_theorem).trans <| (conjugate_norm _ _).trans <| l2_opNorm_diagonal _

lemma norm_block {n m : ℕ} (A : Rect n m) :
    ‖A‖ ≤ 1 ↔ (fromBlocks (1:Mat n) A A.transpose (1:Mat m)).PosSemidef := by
  let : Invertible (1:Mat n) := invertibleOne
  change _ ↔ (fromBlocks _ A Aᴴ _).PosSemidef
  have hb := posSemidef_conjTranspose_mul_self A
  have ee := scale_diag _ hb.1 1
  rw [one_smul] at ee
  rw [PosDef.fromBlocks₁₁ A _ PosDef.one,inv_one,Matrix.mul_one,ee,conjStarAlgAut_apply,
    isUnit_coe.posSemidef_star_right_conjugate_iff,posSemidef_diagonal_iff,
    mul_self_le_mul_self_iff (norm_nonneg _) zero_le_one,mul_one,
    ← l2_opNorm_conjTranspose_mul_self,ev_norm _ hb.1,pi_norm_le_iff_of_nonneg zero_le_one]
  exact forall_congr' fun i => by rw [Real.norm_of_nonneg (hb.eigenvalues_nonneg i),one_mul,sub_nonneg]

lemma psd_norm {n : ℕ} (H : Mat n) (hs : H.IsHermitian) (c : ℝ) (hc : 0<c) (hb : ‖H‖ ≤ c) :
    H.PosSemidef ↔ ‖(1:Mat n) - c⁻¹ • H‖ ≤ 1 := by
  rw [hs.posSemidef_iff_eigenvalues_nonneg, scale_diag H hs c⁻¹, conjugate_norm,
    l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [ev_norm H hs] at hb
  refine forall_congr' fun i => ?_
  have hu := (div_le_one hc).2 ((le_abs_self _).trans ((norm_le_pi_norm _ i).trans hb))
  rw [Real.norm_eq_abs,abs_le,← div_eq_inv_mul,sub_le_self_iff,le_div_iff₀ hc,zero_mul]
  exact (and_iff_right (by linarith)).symm

private lemma op_sq {n m : ℕ} (A : Rect n m) (w : ℝ) (hw : 0≤w)
    (h : ∀ x : E m, ‖x‖=1 → ‖A.toEuclideanLin x‖^2 ≤ w) : ‖A‖^2 ≤ w :=
  (Real.le_sqrt (norm_nonneg _) hw).1 <| (l2_opNorm_def A).trans_le <|
    ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg w) fun x hx =>
      (Real.le_sqrt (norm_nonneg _) hw).2 (h x hx)

lemma decisionScale_spec {n : ℕ} (H : Mat n) :
    0 < decisionScale H ∧ ‖H‖ ≤ decisionScale H := by
  have h : ‖H‖^2 ≤ ∑ i, ∑ j, (H i j)^2 := op_sq H _ (by positivity) fun x hx => by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine sum_le_sum fun i _ => (sum_mul_sq_le_sq_mul_sq univ (H i) x).trans_eq ?_
    rw [← EuclideanSpace.real_norm_sq_eq,hx,one_pow,mul_one]
  unfold decisionScale
  exact ⟨by positivity,by linarith [Real.le_sqrt_of_sq_le h]⟩

private def rowOnly {n m : ℕ} (i : Fin n) (A : Rect n m) : Rect n m :=
  fun u v => if u=i then A i v else 0

private lemma rowOnly_norm {n m : ℕ} (i : Fin n) (A : Rect n m) :
    ‖rowOnly i A‖=Real.sqrt (rowSq (A i)) := by
  have he : rowOnly i A*(rowOnly i A)ᴴ = diagonal (Pi.single i (rowSq (A i))) := by
    ext u v
    by_cases hu : u=i <;> by_cases hv : v=i <;> simp_all [rowOnly,mul_apply,rowSq,sq,diagonal_apply]
    exact fun h => (hv h.symm).elim
  have h := l2_opNorm_conjTranspose_mul_self (rowOnly i A)ᴴ
  rw [conjTranspose_conjTranspose,he,l2_opNorm_diagonal,Pi.norm_single,l2_opNorm_conjTranspose,
    Real.norm_of_nonneg (by unfold rowSq; positivity)] at h
  rw [h,Real.sqrt_mul_self (norm_nonneg _)]

private lemma pair_exact {m : ℕ} (A : Rect 2 m) : ‖A‖^2 = pairTop (A 0) (A 1) := by
  have hG := posSemidef_self_mul_conjTranspose A
  have h := l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [conjTranspose_conjTranspose,ev_norm _ hG.1,l2_opNorm_conjTranspose,← sq] at h
  have t := hG.1.trace_eq_sum_eigenvalues
  have d := hG.1.det_eq_prod_eigenvalues
  have n0 := hG.eigenvalues_nonneg
  set l := hG.1.eigenvalues
  have e : ∀ i j, (A*Aᵀ) i j = rowDot (A i) (A j) := fun _ _ => rfl
  have s : ∀ i, rowDot (A i) (A i) = rowSq (A i) := fun _ => by simp [rowDot,rowSq,sq]
  have c : rowDot (A 1) (A 0) = rowDot (A 0) (A 1) := by simp [rowDot,mul_comm]
  simp [trace_fin_two,det_fin_two,e,s,c] at t d
  rw [← h,pairTop,show (rowSq (A 0)-rowSq (A 1))^2+4*(rowDot (A 0) (A 1))^2 = (l 0-l 1)^2 by
    linear_combination (rowSq (A 0)+rowSq (A 1)+l 0+l 1)*t-4*d,Real.sqrt_sq_eq_abs,t]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by linarith [n0 0,n0 1,abs_nonneg (l 0-l 1)])).2
    (Fin.forall_fin_two.2 ?_)) ?_
  · rw [Real.norm_of_nonneg (n0 0),Real.norm_of_nonneg (n0 1)]
    constructor <;> linarith [le_abs_self (l 0-l 1),neg_le_abs (l 0-l 1)]
  · have h0 := (le_abs_self _).trans (norm_le_pi_norm l 0)
    have h1 := (le_abs_self _).trans (norm_le_pi_norm l 1)
    rcases abs_cases (l 0-l 1) with ⟨a,_⟩|⟨a,_⟩ <;> linarith

private lemma single_exact {m : ℕ} (A : Rect 1 m) : ‖A‖^2 = rowSq (A 0) := by
  have h := rowOnly_norm 0 A
  rw [show rowOnly 0 A = A by ext i j; simp [rowOnly,Subsingleton.elim i 0]] at h
  rw [h,Real.sq_sqrt (by unfold rowSq; positivity)]

private lemma action_sq {n m : ℕ} (A : Rect n m) (x : E m) (h : ‖x‖=1) :
    ‖A.toEuclideanLin x‖^2 ≤ ‖A‖^2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((A.l2_opNorm_mulVec x).trans_eq (by rw [h,mul_one])) 2

private theorem upper_bounds {m : ℕ} : (n : ℕ) → (A : Rect n m) →
    ‖A‖^2 ≤ upperSq A ∧ upperSq A ≤ (((n+1)/2:ℕ):ℝ)*‖A‖^2
  | 0,A => by simp [Subsingleton.elim A 0,upperSq]
  | 1,A => by simp [upperSq,← single_exact A]
  | n+2,A => by
    let F : Rect 2 m := ![A 0,A 1]
    let T : Rect n m := fun i => A i.succ.succ
    have split (x : E m) : ‖A.toEuclideanLin x‖^2 =
        ‖F.toEuclideanLin x‖^2 + ‖T.toEuclideanLin x‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_two]
      exact (add_assoc _ _ _).symm
    have hF : ‖F‖^2 ≤ ‖A‖^2 := op_sq _ _ (sq_nonneg _) fun x hx => by
      linarith [action_sq A x hx,split x,sq_nonneg ‖T.toEuclideanLin x‖]
    have hT : ‖T‖^2 ≤ ‖A‖^2 := op_sq _ _ (sq_nonneg _) fun x hx => by
      linarith [action_sq A x hx,split x,sq_nonneg ‖F.toEuclideanLin x‖]
    have hstep : upperSq A = ‖F‖^2 + upperSq T := by rw [pair_exact]; rfl
    obtain ⟨htl,htu⟩ := upper_bounds n T
    rw [hstep]
    constructor
    · exact op_sq _ _ (by linarith [sq_nonneg ‖F‖,sq_nonneg ‖T‖]) fun x hx => by
        linarith [split x,action_sq F x hx,action_sq T x hx]
    · rw [show (n+2+1)/2 = (n+1)/2+1 by omega,Nat.cast_succ,add_one_mul]
      linarith [mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg ((n+1)/2) : (0:ℝ) ≤ _)]

lemma upperSq_orthonormal {m : ℕ} : ∀ {n : ℕ} (A : Rect n m), (∀ i, rowSq (A i)=1) →
    (∀ i j, i ≠ j → rowDot (A i) (A j)=0) → upperSq A = (((n+1)/2 : ℕ):ℝ)
  | 0, _, _, _ => by simp [upperSq]
  | 1, A, h, _ => by simp [upperSq,h]
  | n+2, A, h, ho => by
    rw [upperSq,upperSq_orthonormal _ (fun i => h i.succ.succ) fun i j hij => ho _ _ (by simpa),
      show (n+2+1)/2 = (n+1)/2+1 by omega]
    norm_num [pairTop,h,ho 0 1 Fin.zero_ne_one,add_comm]

lemma upperSq_one (n : ℕ) : upperSq (1 : Mat n) = (((n+1)/2 : ℕ):ℝ) :=
  upperSq_orthonormal _ (fun i => by simp [rowSq,one_apply]) fun i j h => by
    simp [rowDot,one_apply,h]

private lemma row_le_max {n : ℕ} (A : Mat n) (i : Fin n) : Real.sqrt (rowSq (A i)) ≤ maxRow n A :=
  (le_abs_self _).trans (norm_le_pi_norm (fun j => Real.sqrt (rowSq (A j))) i)

lemma maxRow_lower {n : ℕ} (A : Mat n) : maxRow n A ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun i => by
    have he : rowOnly i A = diagonal (Pi.single i (1:ℝ))*A := by
      ext u v
      by_cases h : u=i <;> simp [rowOnly,h]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),← rowOnly_norm i A,he]
    exact (norm_mul_le _ _).trans_eq (by simp [l2_opNorm_diagonal,Pi.norm_single])

lemma scale_lower {n : ℕ} (d c : Fin n → ℝ) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hd : ∀ i,a≤|d i|) (hc : ∀ i,b≤|c i|) (A : Mat n) : a*b*‖A‖ ≤ ‖scale d c A‖ := by
  have bound (f : Fin n → ℝ) (s : ℝ) (hs : 0<s) (hf : ∀ i,s≤|f i|) :
      ‖(diagonal (fun i => (f i)⁻¹) : Mat n)‖ ≤ s⁻¹ := by
    rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (inv_pos.2 hs).le]
    intro i
    simpa using inv_anti₀ hs (hf i)
  have he : diagonal (fun i => (d i)⁻¹)*scale d c A*diagonal (fun i => (c i)⁻¹)=A := by
    ext i j
    simp only [scale,mul_diagonal,diagonal_mul]
    field_simp [abs_pos.mp (ha.trans_le (hd i)),abs_pos.mp (hb.trans_le (hc j))]
  have hh : ‖A‖ ≤ a⁻¹*‖scale d c A‖*b⁻¹ := (congrArg norm he.symm).trans_le <| norm_mul₃_le.trans <| by
    gcongr
    exacts [bound _ _ ha hd,bound _ _ hb hc]
  refine (mul_le_mul_of_nonneg_left hh (mul_pos ha hb).le).trans_eq ?_
  field_simp

lemma scale_sharp {n : ℕ} (d c : Fin n → ℝ) (i j : Fin n) :
    ∃ A : Mat n, ‖A‖=1 ∧ ‖scale d c A‖= |d i| * |c j| := by
  let A : Mat n := fun u v => if u=i ∧ v=j then 1 else 0
  have ha : ‖A‖=1 := by
    rw [show A = rowOnly i A by ext u v; by_cases h : u=i <;> simp [rowOnly,A,h],rowOnly_norm]
    simp [A,rowSq]
  have he : scale d c A=(d i*c j) • A := by
    ext u v
    simp only [scale,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases h:u=i ∧ v=j <;> simp [A,h]
  exact ⟨A,ha,by simp [he,norm_smul,ha]⟩

lemma free_scaling {n : ℕ} (hn : 0<n) (A : Mat n) (ε : ℝ) (hε : 0<ε) :
    ∃ i : Fin n, Real.sqrt (rowSq (A i))=maxRow n A ∧
      let d : Fin n → ℝ := fun j => if j=i then 2+2*n/ε else 2
      (∀ j, 2≤d j) ∧ ‖scale d (fun _ => 2) A‖ ≤ (1+ε)*maxRow n (scale d (fun _ => 2) A) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,hi⟩ := Finite.exists_max fun j => Real.sqrt (rowSq (A j))
  have hR : Real.sqrt (rowSq (A i))=maxRow n A :=
    le_antisymm (row_le_max _ _) <| (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
      (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hi j)
  refine ⟨i,hR,?_⟩
  let t : ℝ := 2+2*n/ε
  let d : Fin n → ℝ := fun j => if j=i then t else 2
  let B := scale d (fun _ => 2) A
  have ht : 2≤t := le_add_of_nonneg_right (by positivity)
  change (∀ j,2≤d j) ∧ ‖B‖ ≤ (1+ε)*maxRow n B
  refine ⟨fun j => by dsimp [d]; split <;> linarith,?_⟩
  have he : B=(4:ℝ) • A+(2*(t-2)) • rowOnly i A := by
    ext u v
    by_cases h : u=i <;> simp [B,scale,d,h,rowOnly] <;> ring
  have hb : rowOnly i B=(2*t) • rowOnly i A := by
    ext u v
    by_cases h:u=i <;> simp [rowOnly,B,scale,d,h]
    ring
  have hrow : 2*t*maxRow n A ≤ maxRow n B := by
    have heq := congrArg norm hb
    rw [norm_smul,rowOnly_norm,rowOnly_norm,hR,Real.norm_of_nonneg (by linarith)] at heq
    rw [←heq]; exact row_le_max B i
  have ha : ‖B‖ ≤ 4*‖A‖+2*(t-2)*maxRow n A := by
    rw [he,← hR,← rowOnly_norm i A]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul,norm_smul,Real.norm_ofNat,Real.norm_of_nonneg (by linarith : 0≤2*(t-2))]
  have hA : ‖A‖ ≤ n*maxRow n A := by
    have hs : A = ∑ i,rowOnly i A := by ext u v; simp [Matrix.sum_apply,rowOnly]
    exact (congrArg norm hs).trans_le <| (norm_sum_le_of_le _ fun i _ =>
      (rowOnly_norm i A).trans_le (row_le_max A i)).trans_eq (by simp)
  have hte : (t-2)*ε*maxRow n A=2*n*maxRow n A := by simp [t,hε.ne']
  have hpos : 0 ≤ maxRow n A := norm_nonneg _
  nlinarith [mul_nonneg hε.le hpos,mul_le_mul_of_nonneg_left hrow (by linarith : 0≤1+ε)]

end OMA.S_mo_495058

open OMA.S_mo_495058
theorem OMA.solution : type_of% @OMA.S_mo_495058.main :=
  ⟨fun _ _ => norm_block,fun _ H hs =>
    psd_norm H hs _ (decisionScale_spec H).1 (decisionScale_spec H).2,
   fun n _ => upper_bounds n,upperSq_one,fun _ => maxRow_lower,
   fun _ => scale_lower,fun _ => scale_sharp,fun _ => free_scaling⟩
