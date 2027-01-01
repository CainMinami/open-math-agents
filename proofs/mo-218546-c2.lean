import OMAStatements.S_mo_218546_c2

section
open Matrix OMA.S_mo_218546_c2
open scoped ComplexOrder Matrix.Norms.Operator

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

lemma decode (D : Sq n) : den (Complex.I • (D + D - 1)) = D := by
  simp [den, smul_smul, ← two_smul ℂ]

lemma recode (W : Sq n) : Complex.I • (den W + den W - 1) = W := by
  simp [den, smul_smul, ← two_smul ℂ]

lemma unit_of_realPart {M : Sq n} (h : (M + Mᴴ).PosDef) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hM
  obtain ⟨v, hv, hz⟩ := exists_mulVec_eq_zero_iff.mpr hM
  have := h.dotProduct_mulVec_pos hv
  simp [add_mulVec, dotProduct_mulVec _ Mᴴ, vecMul_conjTranspose, hz] at this

lemma unit_ball {X : Sq n} {B : Matrix n k ℂ}
    (h : (1 - (X * Xᴴ + B * Bᴴ)).PosDef) : IsUnit (1 - X) := by
  apply unit_of_realPart
  convert (h.add_posSemidef (posSemidef_self_mul_conjTranspose B)).add_posSemidef
    (posSemidef_self_mul_conjTranspose (1 - X)) using 1
  simp [Matrix.mul_sub, Matrix.sub_mul]
  abel

lemma unit_height {W : Sq n} {B : Matrix n k ℂ}
    (h : (height W - B * Bᴴ).PosDef) : IsUnit (den W) :=
  unit_of_realPart (by simpa [height] using
    (h.add_posSemidef (posSemidef_self_mul_conjTranspose B)).add .one)

lemma diff_pair {p : Coord n k} {f : Coord n k → Sq n} {g : Sq n → Sq n}
    (hf : DifferentiableAt ℂ f p) (hu : IsUnit (f p)) (hg : Differentiable ℂ g) :
    DifferentiableAt ℂ (fun x => (g (f x)⁻¹, (f x)⁻¹ * x.2)) p := by
  have hb : IsBoundedBilinearMap ℂ (fun q : Coord n k => q.1 * q.2) :=
    ⟨Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, fun _ _ _ => Matrix.mul_smul _ _ _,
      1, one_pos, fun x y => by simpa using linfty_opNorm_mul x y⟩
  have hd : DifferentiableAt ℂ (fun x => (f x)⁻¹) p := by
    simp_rw [nonsing_inv_eq_ringInverse]
    exact hf.inverse hu
  exact ((hg _).comp p hd).prodMk
    ((hb.differentiableAt (_, _)).comp p (hd.prodMk differentiableAt_snd) :)

lemma realize {J : Sq n} (h₁ : J * Jᴴ = 1) (h₂ : Jᴴ * J = 1)
    {S T : Coord n k → Prop}
    (hs : ∀ p, S p → IsUnit (1 - p.1 * J))
    (ht : ∀ q, T q → IsUnit (den q.1))
    (he : ∀ p, IsUnit (1 - p.1 * J) → (S p ↔ T (cayley J p))) :
    realizes J S T := by
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · have hu := hs p hp
    have := hu.invertible
    refine ⟨(he p hu).mp hp, ?_, diff_pair (g := fun D => Complex.I • (D + D - 1))
      (by fun_prop) hu (by fun_prop)⟩
    simp [cayley, uncayley, decode, Matrix.mul_assoc, h₁]
  · have hu := ht q hq
    have := hu.invertible
    have e : 1 - (uncayley J q).1 * J = (den q.1)⁻¹ := by simp [uncayley, Matrix.mul_assoc, h₂]
    have r : cayley J (uncayley J q) = q := by
      simp only [cayley, e]
      simp [uncayley, recode]
    exact ⟨(he _ (by rw [e]; exact isUnit_nonsing_inv_iff.mpr hu)).mpr (by rwa [r]), r,
      diff_pair (g := fun E => (1 - E) * Jᴴ) (by fun_prop [den]) hu (by fun_prop)⟩

lemma schur (A : Sq n) (V : Matrix k n ℂ) :
    (fromBlocks A Vᴴ V (1 : Sq k)).PosDef ↔ (A - Vᴴ * V).PosDef := by
  have := invertibleOne (α := Sq k)
  have hs := PosDef.fromBlocks₂₂ A Vᴴ (PosDef.one (n := k))
  simp at hs
  exact ⟨fun h => (hs.1 h.posSemidef).posDef_iff_det_ne_zero.2 (by simpa using h.det_pos.ne'),
    fun h => (hs.2 h.posSemidef).posDef_iff_det_ne_zero.2 (by simpa using h.det_pos.ne')⟩

def contracted (X : Sq n) (B : Matrix n k ℂ) (C : Matrix k n ℂ) : Prop :=
  let Z := fromBlocks X B C (0 : Sq k)
  (1 - Z * Zᴴ).PosDef

lemma pad (X : Sq n) (B : Matrix n k ℂ) :
    contracted X B 0 ↔ (1 - (X * Xᴴ + B * Bᴴ)).PosDef := by
  have h := schur (1 - (X * Xᴴ + B * Bᴴ)) (0 : Matrix k n ℂ)
  simp at h
  rw [← h]
  refine iff_of_eq (congrArg PosDef ?_)
  ext (i | i) (j | j) <;> simp [mul_apply, one_apply]

lemma rotate {J : Sq n} (hj : J * Jᴴ = 1) (A : Sq n) (B : Matrix n k ℂ) (C : Matrix k n ℂ) :
    contracted A B C ↔ contracted (A * J) B (C * J) := by
  simp only [contracted, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc J Jᴴ, hj, Matrix.one_mul]

lemma transport (X D : Sq n) (B : Matrix n k ℂ) (C V : Matrix k n ℂ) (hu : IsUnit (1 - X))
    (hD : D = (1 - X)⁻¹) (hV : C * D = -V) (hz : C * D * B = 0) :
    contracted X B C ↔
      (height (Complex.I • (D + D - 1)) - D * B * (D * B)ᴴ - Vᴴ * V).PosDef := by
  have e : D * (1 - X) = 1 := hD ▸ nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu)
  let Z := fromBlocks X B C (0 : Sq k)
  let L := fromBlocks D 0 (C * D) (1 : Sq k)
  have dx : D * X = D - 1 := by rw [← e, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  have vx : C * D * X + C = C * D := by
    rw [Matrix.mul_assoc, dx, Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
  have e' : L * Z = fromBlocks (D - 1) (D * B) (C * D) 0 := by
    simp [L, Z, fromBlocks_multiply, dx, vx, hz]
  have key : L * (1 - Z * Zᴴ) * Lᴴ =
      fromBlocks (D + Dᴴ - 1 - D * B * (D * B)ᴴ) (C * D)ᴴ (C * D) 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc L Z,
      Matrix.mul_assoc (L * Z), ← conjTranspose_mul, e']
    simp only [L, fromBlocks_conjTranspose, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]
    congr 1 <;> simp [Matrix.mul_add, Matrix.add_mul] <;> abel
  rw [height, decode, show Vᴴ * V = (C * D)ᴴ * (C * D) by simp [hV], ← schur, ← key]
  exact (isUnit_fromBlocks_zero₁₂.mpr ⟨.of_mul_eq_one _ e, isUnit_one⟩ :
    IsUnit L).posDef_star_right_conjugate_iff.symm

lemma typeI : realizes (1 : Sq n) (ballI (k := k)) upperI :=
  realize (by simp) (by simp) (fun p hp => by simpa using unit_ball hp) (fun _ => unit_height)
    fun ⟨A, B⟩ hu => by
      simpa [ballI, upperI, cayley, ← pad] using
        transport A _ B 0 0 (by simpa using hu) rfl (by simp) (by simp)

def selfdual (J X : Sq n) := Xᵀ * J = J * X

lemma dual_sub (J X : Sq n) : selfdual J (1 - X) ↔ selfdual J X := by
  simp [selfdual, Matrix.sub_mul, Matrix.mul_sub]

lemma dual_encode (J D : Sq n) : selfdual J (Complex.I • (D + D - 1)) ↔ selfdual J D := by
  simp [selfdual, Matrix.sub_mul, Matrix.mul_sub, ← two_smul ℂ]

lemma skew_iff {J : Sq n} (hj : Jᵀ = -J) (hj₂ : J * J = -1) (A : Sq n) :
    Aᵀ = -A ↔ selfdual J (A * J) := by
  have u : IsUnit J := .of_mul_eq_one (-J) (by simp [hj₂])
  rw [selfdual, transpose_mul, hj, ← Matrix.mul_assoc, Matrix.neg_mul J, ← Matrix.mul_neg,
    u.mul_left_inj, u.mul_right_inj, neg_eq_iff_eq_neg]

lemma dual_iff {J X : Sq n} (hu : IsUnit X) : selfdual J X⁻¹ ↔ selfdual J X := by
  have := hu.invertible
  unfold selfdual
  rw [← ((isUnit_transpose X).mpr hu).mul_right_inj, ← hu.mul_left_inj]
  simp [transpose_nonsing_inv, Matrix.mul_assoc, eq_comm]

lemma typeIII [Subsingleton k] {J : Sq n} (hj : Jᵀ = -J) (ha : Jᴴ = -J)
    (hj₂ : J * J = -1) : realizes J (ballIII (k := k)) (upperIII J) := by
  have h₁ : J * Jᴴ = 1 := by simp [ha, hj₂]
  apply realize h₁ (by simp [ha, hj₂])
  · intro p hp
    apply unit_ball (B := p.2)
    convert PosDef.submatrix ((rotate h₁ p.1 p.2 (-p.2ᵀ)).mp hp.2) (e := Sum.inl) Sum.inl_injective
    ext i j
    simp [mul_apply, one_apply, mul_comm]
  · intro q hq
    exact unit_height (B := q.2)
      (by simpa using hq.2.add_posSemidef (posSemidef_conjTranspose_mul_self (q.2ᵀ * J)))
  · rintro ⟨A, B⟩ (hu : IsUnit (1 - A * J))
    let D := (1 - A * J)⁻¹
    change Aᵀ = -A ∧ contracted A B (-Bᵀ) ↔ _
    rw [skew_iff hj hj₂, rotate h₁, ← dual_sub J (A * J), ← dual_iff hu, ← dual_encode]
    refine and_congr_right fun hd => ?_
    replace hd : Dᵀ * J = J * D := (dual_encode _ _).mp hd
    refine transport (A * J) D B _ ((D * B)ᵀ * J) hu rfl (by simp [Matrix.mul_assoc, hd]) ?_
    have : ∀ M : Sq n, Mᵀ = -M → Bᵀ * M * B = 0 := fun M hm => by
      ext i j
      obtain rfl := Subsingleton.elim i j
      refine CharZero.eq_neg_self_iff.mp (congrFun₂ (?_ : (Bᵀ * M * B)ᵀ = -(Bᵀ * M * B)) i i)
      simp [hm, Matrix.mul_assoc]
    simpa [Matrix.mul_assoc] using this (J * D) (by simp [hj, hd])

theorem OMA.solution : type_of% @OMA.S_mo_218546_c2.main := by
  refine ⟨fun _ _ => typeI, fun r => ⟨?_, ?_⟩⟩ <;> apply typeIII <;>
    simp [omega, fromBlocks_transpose, fromBlocks_conjTranspose, fromBlocks_neg,
      fromBlocks_multiply, ← fromBlocks_one]

end
