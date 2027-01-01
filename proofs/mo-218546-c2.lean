import OMAStatements.S_mo_218546_c2

open Matrix OMA.S_mo_218546_c2
open scoped ComplexOrder Matrix.Norms.Operator

namespace CayleyProof
noncomputable section

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]

def encode (D : Sq n) := Complex.I • (D + D - 1)

omit [Fintype n] in
lemma decode (D : Sq n) : den (encode D) = D := by
  unfold den encode
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
      add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

omit [Fintype n] in
lemma recode (W : Sq n) : encode (den W) = W := by
  unfold encode den
  rw [← two_smul ℂ, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0),
      sub_right_comm, sub_self, zero_sub, smul_neg, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_neg]

lemma unit_of_realPart {M : Sq n} (h : (M + Mᴴ).PosDef) : IsUnit M := by
  by_contra hM
  obtain ⟨a, b, he, hab⟩ := Function.not_injective_iff.mp
    (mulVec_injective_iff_isUnit.not.mpr hM)
  have hz : M *ᵥ (a - b) = 0 := by rw [mulVec_sub, he, sub_self]
  have hp := h.dotProduct_mulVec_pos (sub_ne_zero.mpr hab)
  rw [add_mulVec, hz, zero_add, dotProduct_mulVec, vecMul_conjTranspose, star_star, hz] at hp
  simp at hp

lemma unit_ball {X : Sq n} {B : Matrix n k ℂ}
    (h : (1 - (X * Xᴴ + B * Bᴴ)).PosDef) : IsUnit (1 - X) := by
  apply unit_of_realPart
  have hp := (h.add_posSemidef (posSemidef_self_mul_conjTranspose B)).add_posSemidef
    (posSemidef_self_mul_conjTranspose (1 - X))
  rw [show 1 - (X * Xᴴ + B * Bᴴ) + B * Bᴴ + (1 - X) * (1 - X)ᴴ =
      (1 - X) + (1 - X)ᴴ by
        rw [conjTranspose_sub, conjTranspose_one]
        noncomm_ring] at hp
  exact hp

lemma unit_height {W : Sq n} {B : Matrix n k ℂ}
    (h : (height W - B * Bᴴ).PosDef) : IsUnit (den W) := by
  apply unit_of_realPart
  have hp := (h.add_posSemidef (posSemidef_self_mul_conjTranspose B)).add PosDef.one
  rwa [sub_add_cancel, height, sub_add_cancel] at hp

lemma diff_inv {p : Coord n k} {f : Coord n k → Sq n}
    (hf : DifferentiableAt ℂ f p) (hu : IsUnit (f p)) :
    DifferentiableAt ℂ (fun x => (f x)⁻¹) p := by
  simp_rw [nonsing_inv_eq_ringInverse]
  exact (differentiableAt_inverse hu).comp p hf

omit [DecidableEq n] in
lemma diff_mul {p : Coord n k} {f : Coord n k → Sq n}
    (hf : DifferentiableAt ℂ f p) :
    DifferentiableAt ℂ (fun x => f x * x.2) p := by
  have hb : IsBoundedBilinearMap ℂ (fun q : Coord n k => q.1 * q.2) :=
    ⟨Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, fun c x y => Matrix.mul_smul _ _ _,
      1, one_pos, fun x y => by simpa using linfty_opNorm_mul x y⟩
  exact (hb.differentiableAt (f p, p.2)).comp p (hf.prodMk differentiableAt_snd)

lemma diff_forward {J : Sq n} {p : Coord n k} (hu : IsUnit (1 - p.1 * J)) :
    DifferentiableAt ℂ (cayley J) p := by
  have hd : DifferentiableAt ℂ (fun x : Coord n k => (1 - x.1 * J)⁻¹) p :=
    diff_inv (by fun_prop) hu
  exact (((hd.add hd).sub (differentiableAt_const _)).const_smul Complex.I).prodMk (diff_mul hd)

lemma diff_backward (J : Sq n) {p : Coord n k} (hu : IsUnit (den p.1)) :
    DifferentiableAt ℂ (uncayley J) p := by
  have hd : DifferentiableAt ℂ (fun x : Coord n k => (den x.1)⁻¹) p :=
    diff_inv (by unfold den; fun_prop) hu
  exact (((differentiableAt_const _).sub hd).mul (differentiableAt_const Jᴴ)).prodMk (diff_mul hd)

lemma realize {J : Sq n} (h₁ : J * Jᴴ = 1) (h₂ : Jᴴ * J = 1)
    (S T : Coord n k → Prop)
    (hs : ∀ p, S p → IsUnit (1 - p.1 * J))
    (ht : ∀ q, T q → IsUnit (den q.1))
    (he : ∀ p, IsUnit (1 - p.1 * J) → (S p ↔ T (cayley J p))) :
    realizes J S T := by
  constructor
  · intro p hp
    have hu := hs p hp
    have hd := (isUnit_iff_isUnit_det _).mp hu
    refine ⟨(he p hu).mp hp, ?_, diff_forward hu⟩
    change ((1 - (den (encode (1 - p.1 * J)⁻¹))⁻¹) * Jᴴ,
      (den (encode (1 - p.1 * J)⁻¹))⁻¹ * ((1 - p.1 * J)⁻¹ * p.2)) = p
    rw [decode, nonsing_inv_nonsing_inv _ hd, sub_sub_cancel, Matrix.mul_assoc,
      h₁, Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hd]
  · intro q hq
    have hu := ht q hq
    have hd := (isUnit_iff_isUnit_det _).mp hu
    have e : 1 - (uncayley J q).1 * J = (den q.1)⁻¹ := by
      simp only [uncayley, Matrix.mul_assoc, h₂, Matrix.mul_one, sub_sub_cancel]
    have hret : cayley J (uncayley J q) = q := by
      change (encode (1 - (uncayley J q).1 * J)⁻¹,
        (1 - (uncayley J q).1 * J)⁻¹ * ((den q.1)⁻¹ * q.2)) = q
      rw [e, nonsing_inv_nonsing_inv _ hd, recode, mul_nonsing_inv_cancel_left _ _ hd]
    refine ⟨(he _ (by rw [e]; exact isUnit_nonsing_inv_iff.mpr hu)).mpr ?_, hret,
      diff_backward J hu⟩
    rwa [hret]

variable [DecidableEq k]

lemma schur (A : Sq n) (V : Matrix k n ℂ) :
    (fromBlocks A Vᴴ V (1 : Sq k)).PosDef ↔ (A - Vᴴ * V).PosDef := by
  let _ := (show IsUnit (1 : Sq k) from isUnit_one).invertible
  have hs : (fromBlocks A Vᴴ V (1 : Sq k)).PosSemidef ↔ (A - Vᴴ * V).PosSemidef := by
    simpa using PosDef.fromBlocks₂₂ A Vᴴ (PosDef.one (n := k))
  have hu : IsUnit (fromBlocks A Vᴴ V (1 : Sq k)) ↔ IsUnit (A - Vᴴ * V) := by
    rw [isUnit_fromBlocks_iff_of_invertible₂₂]
    simp
  exact ⟨fun h => (hs.mp h.posSemidef).posDef_iff_isUnit.mpr (hu.mp h.isUnit),
    fun h => (hs.mpr h.posSemidef).posDef_iff_isUnit.mpr (hu.mpr h.isUnit)⟩

def contracted (X : Sq n) (B : Matrix n k ℂ) (C : Matrix k n ℂ) : Prop :=
  let Z := fromBlocks X B C (0 : Sq k)
  (1 - Z * Zᴴ).PosDef

lemma top {X : Sq n} {B : Matrix n k ℂ} {C : Matrix k n ℂ} (h : contracted X B C) :
    IsUnit (1 - X) := by
  apply unit_ball (B := B)
  unfold contracted at h
  dsimp only at h
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one (l := n) (m := k),
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add] at h
  exact h.submatrix (e := Sum.inl) Sum.inl_injective

lemma pad (X : Sq n) (B : Matrix n k ℂ) :
    contracted X B 0 ↔ (1 - (X * Xᴴ + B * Bᴴ)).PosDef := by
  unfold contracted
  dsimp only
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one (l := n) (m := k),
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [← sub_eq_add_neg]
  simpa using schur (1 - (X * Xᴴ + B * Bᴴ)) (0 : Matrix k n ℂ)

lemma rotate {J : Sq n} (hj : J * Jᴴ = 1) (A : Sq n) (B : Matrix n k ℂ) (C : Matrix k n ℂ) :
    contracted A B C ↔ contracted (A * J) B (C * J) := by
  unfold contracted
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc J Jᴴ, hj, Matrix.one_mul]

omit [DecidableEq k] in
lemma corner (D : Sq n) (Y : Matrix n k ℂ) :
    D * Dᴴ - ((D - 1) * (D - 1)ᴴ + Y * Yᴴ) =
    D + Dᴴ - 1 - Y * Yᴴ := by
  rw [conjTranspose_sub, conjTranspose_one]
  noncomm_ring

/- 用 L 和 Lᴴ 进行合同变换，将右下角化为单位矩阵，再取 Schur 补。 -/
lemma transport (X : Sq n) (B : Matrix n k ℂ) (C : Matrix k n ℂ)
    (hu : IsUnit (1 - X)) (hz : C * (1 - X)⁻¹ * B = 0) :
    let D := (1 - X)⁻¹
    let Y := D * B
    let V := C * D
    contracted X B C ↔ (D + Dᴴ - 1 - Y * Yᴴ - Vᴴ * V).PosDef := by
  let D := (1 - X)⁻¹
  let V := C * D
  let Y := D * B
  let Z := fromBlocks X B C (0 : Sq k)
  let L := fromBlocks D 0 V (1 : Sq k)
  have hL : IsUnit L := isUnit_fromBlocks_zero₁₂.mpr
    ⟨isUnit_nonsing_inv_iff.mpr hu, isUnit_one⟩
  have dx : D * X = D - 1 := by
    have e : D * (1 - X) = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu)
    rw [Matrix.mul_sub, Matrix.mul_one] at e
    calc
      _ = D - (D - D * X) := (sub_sub_cancel _ _).symm
      _ = _ := by rw [e]
  have vx : V * X + C = V := by
    unfold V
    rw [Matrix.mul_assoc, dx, Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
  have e : L * Z = fromBlocks (D - 1) Y V (0 : Sq k) := by
    have vb : V * B = 0 := hz
    simp [L, Z, fromBlocks_multiply, dx, vx, vb, Y]
  change (1 - Z * Zᴴ).PosDef ↔ (D + Dᴴ - 1 - Y * Yᴴ - Vᴴ * V).PosDef
  rw [← hL.posDef_star_right_conjugate_iff, star_eq_conjTranspose, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc L Z, Matrix.mul_assoc (L * Z),
    ← conjTranspose_mul, e, ← schur]
  unfold L
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_conjTranspose,
    fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  apply iff_of_eq
  apply congrArg Matrix.PosDef
  rw [fromBlocks_inj]
  simp only [conjTranspose_zero, conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, add_zero, ← sub_eq_add_neg]
  rw [corner, conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, by abel, by abel, by abel⟩

lemma typeI : realizes (1 : Sq n) (ballI (k := k)) upperI := by
  apply realize (by simp) (by simp)
  · intro p hp
    rw [Matrix.mul_one]
    exact unit_ball hp
  · intro q hq
    exact unit_height hq
  · rintro ⟨A, B⟩ hu
    simp only [Matrix.mul_one] at hu
    change (1 - (A * Aᴴ + B * Bᴴ)).PosDef ↔
      (height (encode (1 - A * 1)⁻¹) - ((1 - A * 1)⁻¹ * B) * ((1 - A * 1)⁻¹ * B)ᴴ).PosDef
    rw [Matrix.mul_one, height, decode, ← pad]
    simpa using transport A B 0 hu (by simp)

def selfdual (J X : Sq n) := Xᵀ * J = J * X

lemma dual_sub (J X : Sq n) : selfdual J (1 - X) ↔ selfdual J X := by
  simp [selfdual, Matrix.sub_mul, Matrix.mul_sub]

lemma dual_inv {J X : Sq n} (hu : IsUnit X) (h : selfdual J X) : selfdual J X⁻¹ := by
  have hd := (isUnit_iff_isUnit_det _).mp hu
  unfold selfdual at *
  rw [transpose_nonsing_inv]
  calc
    _ = Xᵀ⁻¹ * (J * X) * X⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
    _ = _ := by rw [← h, nonsing_inv_mul_cancel_left _ _ (isUnit_det_transpose _ hd)]

omit [DecidableEq k] in
lemma dual_encode (J D : Sq n) : selfdual J (encode D) ↔ selfdual J D := by
  constructor
  · intro h
    have hh : selfdual J (den (encode D)) := by
      unfold selfdual at *
      simp only [den, transpose_smul, transpose_sub, transpose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h]
    rwa [decode] at hh
  · intro h
    unfold selfdual at *
    simp only [encode, transpose_smul, transpose_sub, transpose_add, transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h]

lemma skew_iff {J : Sq n} (hj : Jᵀ = -J) (hj₂ : J * J = -1) (A : Sq n) :
    Aᵀ = -A ↔ selfdual J (A * J) := by
  unfold selfdual
  rw [transpose_mul, hj, Matrix.neg_mul, Matrix.neg_mul]
  constructor
  · intro h
    rw [h, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  · intro h
    have e := congrArg (fun M => J * M * J) h
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hj₂, Matrix.mul_one,
      neg_neg] at e
    simpa only [← Matrix.mul_assoc, hj₂, Matrix.neg_mul, Matrix.one_mul, neg_neg] using congrArg Neg.neg e

lemma dual_iff {J X : Sq n} (hu : IsUnit X) : selfdual J X⁻¹ ↔ selfdual J X := by
  refine ⟨fun h => ?_, dual_inv hu⟩
  have ht := dual_inv (isUnit_nonsing_inv_iff.mpr hu) h
  rwa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)] at ht

/- 末块的维数为零或一，其上的交替双线性型恒为零。 -/
omit [DecidableEq k] [DecidableEq n] [Fintype k] in
lemma alternating [Subsingleton k] {J D : Sq n} (hj : Jᵀ = -J) (hd : selfdual J D)
    (B : Matrix n k ℂ) : -Bᵀ * J * D * B = 0 := by
  have hs : (J * D)ᵀ = -(J * D) := by
    rw [transpose_mul, hj, Matrix.mul_neg, show Dᵀ * J = J * D from hd]
  let M := Bᵀ * (J * D) * B
  have hm : Mᵀ = -M := by
    unfold M
    rw [transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.neg_mul,
      Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
  have hz : M = 0 := by
    ext i j
    obtain rfl := Subsingleton.elim i j
    have he : M i i = -M i i := congrArg (fun N : Sq k => N i i) hm
    change M i i = 0
    linear_combination he / 2
  unfold M at hz
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc Bᵀ J D, hz, neg_zero]

lemma typeIII [Subsingleton k] {J : Sq n} (hj : Jᵀ = -J) (ha : Jᴴ = -J)
    (hj₂ : J * J = -1) : realizes J (ballIII (k := k)) (upperIII J) := by
  have h₁ : J * Jᴴ = 1 := by rw [ha, Matrix.mul_neg, hj₂, neg_neg]
  have h₂ : Jᴴ * J = 1 := by rw [ha, Matrix.neg_mul, hj₂, neg_neg]
  apply realize h₁ h₂
  · intro p hp
    exact top ((rotate h₁ p.1 p.2 (-p.2ᵀ)).mp hp.2)
  · intro q hq
    have h := hq.2.add_posSemidef (posSemidef_conjTranspose_mul_self (q.2ᵀ * J))
    rw [sub_add_cancel] at h
    exact unit_height h
  · rintro ⟨A, B⟩ hu
    let D := (1 - A * J)⁻¹
    change IsUnit (1 - A * J) at hu
    change (Aᵀ = -A ∧ contracted A B (-Bᵀ)) ↔
      selfdual J (encode D) ∧ (height (encode D) - D * B * (D * B)ᴴ -
        ((D * B)ᵀ * J)ᴴ * ((D * B)ᵀ * J)).PosDef
    rw [skew_iff hj hj₂, rotate h₁, dual_encode, ← dual_sub J (A * J), ← dual_iff hu]
    apply and_congr_right
    intro hd
    have he : -Bᵀ * J * D = -((D * B)ᵀ * J) := by
      rw [transpose_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        show Dᵀ * J = J * D from hd]
    have ht := transport (A * J) B (-Bᵀ * J) hu (alternating hj hd B)
    change contracted (A * J) B (-Bᵀ * J) ↔
      (D + Dᴴ - 1 - D * B * (D * B)ᴴ - (-Bᵀ * J * D)ᴴ * (-Bᵀ * J * D)).PosDef at ht
    rw [he, conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul _ ((D * B)ᵀ * J), neg_neg] at ht
    rw [height, decode]
    exact ht

lemma omega_props (r : ℕ) :
    (omega r)ᵀ = -omega r ∧ (omega r)ᴴ = -omega r ∧ omega r * omega r = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [omega, fromBlocks_transpose, fromBlocks_neg]
  · simp [omega, fromBlocks_conjTranspose, fromBlocks_neg]
  · rw [← fromBlocks_one (l := Fin r) (m := Fin r) (α := ℂ), fromBlocks_neg]
    simp [omega, fromBlocks_multiply]

end
end CayleyProof

open CayleyProof

theorem OMA.solution : type_of% @OMA.S_mo_218546_c2.main := by
  refine ⟨fun _ _ => typeI, fun r => ?_⟩
  obtain ⟨ht, ha, hs⟩ := omega_props r
  exact ⟨typeIII ht ha hs, typeIII ht ha hs⟩
