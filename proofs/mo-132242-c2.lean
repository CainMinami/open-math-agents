import OMAStatements.S_mo_132242_c2
open Matrix
namespace OMA.S_mo_132242_c2
variable {m : ℕ}
private abbrev P (m : ℕ) := Fin m × Fin m
private def good (τ : Equiv.Perm (P m)) := ∀ i, (τ i).2 = i.2
open scoped Classical in
private noncomputable def count (m : ℕ) : ℝ :=
  ∑ τ : Equiv.Perm (P m), if good τ then (1 : ℝ) else 0

private lemma positive (m : ℕ) : 0 < count m := by
  classical
  unfold count
  apply Finset.sum_pos' (fun i _ => by split <;> norm_num)
  exact ⟨1, Finset.mem_univ _, by rw [if_pos (show good (1 : Equiv.Perm (P m)) from fun _ => rfl)]; norm_num⟩

private noncomputable def blocks (A : Matrix (P m) (P m) ℝ)
    (σ : Equiv.Perm (P m)) (b : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  of fun a c => A (σ (a,b)) (c,b)

private lemma grouped (A : Matrix (P m) (P m) ℝ) :
    (∑ σ : Equiv.Perm (P m), Equiv.Perm.sign σ • ∏ b, (blocks A σ b).det) =
      count m * A.det := by
  classical
  simp_rw [← det_blockDiagonal, det_apply (blockDiagonal _), Finset.smul_sum]
  rw [Finset.sum_comm, count, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : good τ
  · rw [if_pos h, one_mul, det_apply]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change _ = Equiv.Perm.sign (σ * τ) • ∏ i, A (σ (τ i)) i
    rw [← mul_smul, map_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [blockDiagonal_apply, if_pos (h i), blocks, of_apply, h i]
    congr 2
    exact Prod.ext rfl (h i).symm
  · rw [if_neg h, zero_mul]
    unfold good at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply Finset.sum_eq_zero
    intro σ _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [blockDiagonal_apply, if_neg hi]),
      smul_zero, smul_zero]

private noncomputable def flatV (x y : PointIdx m → ℝ) :=
  (vand x y).submatrix finProdFinEquiv.symm id

private lemma formula (x y : PointIdx m → ℝ) (j : PointIdx m) :
    weight x y j = (-1 : ℝ)^j.val * (count m *
      ((flatV x y).submatrix id j.succAbove).det) := by
  let B := (flatV x y).submatrix id j.succAbove
  let e : P m ≃ Fin (m*m) := finProdFinEquiv
  let A := Bᵀ.submatrix e e
  have ha : A.det = B.det := (det_submatrix_equiv_self e Bᵀ).trans (det_transpose B)
  change _ = _ * (count m * B.det)
  rw [← ha, ← grouped, weight]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  let p := fun a : Fin m => j.succAbove (e (σ (a,b)))
  have hb : blocks A σ b = of (fun a c =>
      y (p a) ^ b.val * vandermonde (fun k => x (p k)) a c) := by
    ext a c
    simp [blocks, A, B, flatV, vand, p, e]
  rw [hb, det_mul_column, det_vandermonde]

private lemma flat_zero (x y v : PointIdx m → ℝ) :
    vand x y *ᵥ v = 0 ↔ flatV x y *ᵥ v = 0 := by
  constructor
  · intro h
    funext i
    exact congrFun h (finProdFinEquiv.symm i)
  · intro h
    funext i
    obtain ⟨k,rfl⟩ := (finProdFinEquiv : P m ≃ Fin (m*m)).symm.surjective i
    exact congrFun h k

private lemma annihilate (x y : PointIdx m → ℝ) :
    flatV x y *ᵥ weight x y = 0 := by
  let V := flatV x y
  funext i
  let D : Matrix (PointIdx m) (PointIdx m) ℝ :=
    of (Fin.cons (α := fun _ => PointIdx m → ℝ) (V i) V)
  have h0 : D 0 = V i := Fin.cons_zero (α := fun _ => PointIdx m → ℝ) (V i) V
  have hS (k : Fin (m*m)) : D k.succ = V k :=
    Fin.cons_succ (α := fun _ => PointIdx m → ℝ) (V i) V k
  have hd : D.det = 0 := det_zero_of_row_eq (Fin.succ_ne_zero i) ((hS i).trans h0.symm)
  rw [det_succ_row_zero] at hd
  change (∑ j, V i j * weight x y j) = 0
  rw [← mul_zero (count m), ← hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : D.submatrix Fin.succ j.succAbove = V.submatrix id j.succAbove := by
    ext a b
    exact congrFun (hS a) (j.succAbove b)
  rw [formula, he]
  have hz : D 0 j = V i j := congrFun h0 j
  rw [hz]
  unfold V
  ring

variable {d : ℕ}
private lemma restrictZero (A : Matrix (Fin d) (Fin (d+1)) ℝ)
    (j : Fin (d+1)) (v : Fin (d+1) → ℝ) (hj : v j = 0) :
    A *ᵥ v = (A.submatrix id j.succAbove) *ᵥ (fun k => v (j.succAbove k)) := by
  funext i
  change (∑ k, A i k * v k) = _
  rw [Fin.sum_univ_succAbove _ j, hj, mul_zero, zero_add]
  rfl

private lemma minor_ok (A : Matrix (Fin d) (Fin (d+1)) ℝ) (j : Fin (d+1)) :
    (A.submatrix id j.succAbove).det ≠ 0 ↔
      ∀ v, A *ᵥ v = 0 → v j = 0 → v = 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  constructor
  · intro h v hv hj
    rw [restrictZero A j v hj] at hv
    have he := h (hv.trans (mulVec_zero _).symm)
    funext k
    refine Fin.succAboveCases j hj (fun i => ?_) k
    exact congrFun he i
  · intro h a b hab
    let v := j.insertNth (α := fun _ => ℝ) 0 (a - b)
    have hj : v j = 0 := Fin.insertNth_apply_same _ _ _
    have hs : (fun k => v (j.succAbove k)) = a - b := by
      funext k
      exact Fin.insertNth_apply_succAbove _ _ _ _
    have hv : A *ᵥ v = 0 := by
      rw [restrictZero A j v hj, hs, mulVec_sub, hab, sub_self]
    apply sub_eq_zero.mp
    rw [← hs, h v hv hj]
    rfl

private lemma criterion (x y : PointIdx m → ℝ) (j : PointIdx m) :
    weight x y j ≠ 0 ↔ ∀ v, vand x y *ᵥ v = 0 → v j = 0 → v = 0 := by
  simp_rw [flat_zero]
  rw [← minor_ok, formula]
  simp [ne_of_gt (positive m)]

private lemma description (x y : PointIdx m → ℝ) (hw : weight x y ≠ 0) :
    ∀ v, vand x y *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • weight x y := by
  have hk := (flat_zero x y _).mpr (annihilate x y)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  change weight x y j ≠ 0 at hj
  intro v
  constructor
  · intro hv
    refine ⟨v j / weight x y j, sub_eq_zero.mp ((criterion x y j).mp hj _ ?_ ?_)⟩
    · rw [mulVec_sub, mulVec_smul, hk, hv, smul_zero, sub_zero]
    · simp [div_mul_cancel₀ _ hj]
  · rintro ⟨t,rfl⟩
    rw [mulVec_smul, hk, smul_zero]

private lemma diagonal_zero (x : PointIdx 2 → ℝ) : weight x x = 0 := by
  funext j
  let e : P 2 ≃ Fin (2*2) := finProdFinEquiv
  have h : ((flatV x x).submatrix id j.succAbove).det = 0 := by
    apply det_zero_of_row_eq (i := e (0,1)) (j := e (1,0)) (e.injective.ne (by decide))
    funext k
    simp [flatV, vand, e]
  rw [formula, h, mul_zero, mul_zero]
  rfl

end OMA.S_mo_132242_c2

open OMA.S_mo_132242_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_132242_c2.main := by
  constructor
  · intro m x y _
    dsimp only
    refine ⟨(flat_zero x y _).mpr (annihilate x y), ⟨fun hw =>
      ⟨_, hw, description x y hw⟩, ?_⟩, description x y⟩
    rintro ⟨u,hu,hs⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
    change u j ≠ 0 at hj
    suffices h : weight x y j ≠ 0 from fun he => h (congrFun he j)
    apply (criterion x y j).mpr
    intro v hv
    obtain ⟨t,rfl⟩ := (hs v).mp hv
    simp [hj, hu]
  · let x : PointIdx 2 → ℝ := fun i => i.val
    have hi : Function.Injective x := by
      intro i j h
      apply Fin.ext
      exact_mod_cast (show (i.val : ℝ) = j.val from h)
    exact ⟨x,x,hi,hi,diagonal_zero x⟩
