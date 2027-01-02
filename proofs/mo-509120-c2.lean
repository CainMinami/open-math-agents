import OMAStatements.S_mo_509120_c2

open Matrix OMA.S_mo_509120_c2

noncomputable section
namespace EulerCriterion
variable {n : ℕ}

private theorem telescope (W : Mat n ℕ) (B Z : ℕ → Mat n ℕ) (d : ℕ)
    (hz : dims (Z d) = 0)
    (h : ∀ t < d, dims W * dims (B t) = dims (Z t) + dims (Z (t + 1)))
    (l t : ℕ) (ht : t + l = d) :
    dims W * euler B t l = dims (Z t) := by
  induction l generalizing t with
  | zero =>
    have : t = d := by omega
    rw [this, euler, mul_zero, hz]
  | succ l ih =>
    rw [euler, mul_sub, h t (by omega), ih (t+1) (by omega), add_sub_cancel_right]

private abbrev liftMat (A : Mat n ℚ) : Mat n ℝ := (Rat.castHom ℝ).mapMatrix A

private theorem liftTranspose (A : Mat n ℚ) : liftMat Aᵀ = (liftMat A)ᵀ := rfl

private def up (v : Fin n → ℚ) : Fin n → ℝ := fun i => v i

private theorem upMul (A : Mat n ℚ) (v : Fin n → ℚ) :
    up (A *ᵥ v) = liftMat A *ᵥ up v := by
  funext i
  change (↑(∑ j, A i j * v j : ℚ) : ℝ) = ∑ j, (A i j : ℝ) * (v j : ℝ)
  simp only [Rat.cast_sum, Rat.cast_mul]

private theorem downMul (f : ℝ →ₗ[ℚ] ℚ) (A : Mat n ℚ) (v : Fin n → ℝ) :
    f ∘ (liftMat A *ᵥ v) = A *ᵥ (f ∘ v) := by
  funext i
  change f (∑ j, (A i j : ℝ) * v j) = ∑ j, A i j * f (v j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Rat.smul_def, Rat.cast_id] using f.map_smul (A i j) (v j)

private def realWeights (D E : Mat n ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ y r : Fin n → ℝ, x = Dᵀ *ᵥ y ∧ Dᵀ *ᵥ r = 0 ∧ D *ᵥ x = E *ᵥ (1 - r)

private theorem descend (E : Mat n ℚ) (x : Fin n → ℝ)
    (h : realWeights (liftMat (1-E)) (liftMat E) x) :
    ∃ w, weights E w := by
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Rat.cast_injective (α := ℝ)))
  have hf1 : f 1 = 1 := by
    have h1 := LinearMap.congr_fun hf 1
    change f (↑(1 : ℚ) : ℝ) = 1 at h1
    simpa using h1
  obtain ⟨y,r,hx,hr,he⟩ := h
  refine ⟨f ∘ x, f ∘ y, f ∘ r, ?_, ?_, ?_⟩
  · rw [← downMul, hx, liftTranspose]
  · rw [← downMul, liftTranspose, hr]
    funext i
    exact map_zero f
  · have hs : 1 - f ∘ r = f ∘ (1 - r) := by
      funext i
      change 1 - f (r i) = f (1 - r i)
      rw [map_sub, hf1]
    rw [hs, ← downMul, ← downMul, he]

private theorem ascend (E : Mat n ℚ) (w : Fin n → ℚ) (h : weights E w) :
    realWeights (liftMat (1-E)) (liftMat E) (up w) := by
  obtain ⟨y,r,hx,hr,he⟩ := h
  refine ⟨up y, up r, ?_, ?_, ?_⟩
  · rw [hx, upMul, liftTranspose]
  · rw [← liftTranspose, ← upMul, hr]
    funext i
    exact Rat.cast_zero
  · have hs : 1 - up r = up (1 - r) := by
      funext i
      simp [up]
    rw [hs, ← upMul, ← upMul, he]

private theorem characterize (W E D M N : Mat n ℝ)
    (hWE : W * E = 1) (hD : D = 1 - E) (hM : M = W - 1)
    (h₁ : M * N * M = M) (h₂ : N * M * N = N)
    (h₃ : (M * N)ᵀ = M * N) (h₄ : (N * M)ᵀ = N * M)
    (x : Fin n → ℝ) : realWeights D E x ↔ x = N *ᵥ 1 := by
  have hEW := mul_eq_one_comm.mp hWE
  have hWD : W * D = M := by rw [hD, mul_sub, mul_one, hWE, hM]
  have hDW : D * W = M := by rw [hD, sub_mul, one_mul, hEW, hM]
  have hEM : E * M = D := by rw [hM, mul_sub, hEW, mul_one, hD]
  have hME : M * E = D := by rw [hM, sub_mul, hWE, one_mul, hD]
  constructor
  · rintro ⟨y,r,hx,hr,he⟩
    have hQ : (N * M) * Dᵀ = Dᵀ := by
      have h : D * (N * M) = D := by
        rw [← hEM, Matrix.mul_assoc, ← Matrix.mul_assoc M N M, h₁]
      simpa only [transpose_mul D, h₄] using congrArg Matrix.transpose h
    have hfix : (N * M) *ᵥ x = x := by rw [hx, mulVec_mulVec, hQ]
    have hmx : M *ᵥ x = 1 - r := by
      rw [← hWD, ← mulVec_mulVec, he, mulVec_mulVec, hWE, one_mulVec]
    have hmr : Mᵀ *ᵥ r = 0 := by
      rw [← hDW, transpose_mul, ← mulVec_mulVec, hr, mulVec_zero]
    have hnr : N *ᵥ r = 0 := by
      have h : N * (M * N) = N := by rw [← Matrix.mul_assoc, h₂]
      calc
        N *ᵥ r = (N * (M * N)ᵀ) *ᵥ r := by rw [h₃, h]
        _ = 0 := by rw [transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec,
                          hmr, mulVec_zero, mulVec_zero]
    rw [← mulVec_mulVec, hmx, mulVec_sub, hnr, sub_zero] at hfix
    exact hfix.symm
  · intro hx
    refine ⟨Wᵀ *ᵥ (Nᵀ *ᵥ x), 1 - M *ᵥ x, ?_, ?_, ?_⟩
    · rw [mulVec_mulVec _ Dᵀ, ← transpose_mul, hWD, mulVec_mulVec,
          ← transpose_mul, h₄, hx, mulVec_mulVec, h₂]
    · have hP : Dᵀ * (M * N) = Dᵀ := by
        have h : M * N * D = D := by rw [← hME, ← Matrix.mul_assoc, h₁]
        simpa only [transpose_mul (M * N), h₃] using congrArg Matrix.transpose h
      rw [hx, mulVec_mulVec _ M, mulVec_sub, mulVec_mulVec, hP, sub_self]
    · rw [sub_sub_cancel, mulVec_mulVec, hEM]

end EulerCriterion

open EulerCriterion

private theorem natCriterion (q : ℚ) :
    (∃ k : ℕ, (q : ℝ) = k) ↔ 0 ≤ q ∧ q.den = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have eq : q = k := Rat.cast_injective (α := ℝ) (by rw [hk, Rat.cast_natCast])
    rw [eq]
    exact ⟨by positivity, Rat.den_natCast k⟩
  · rintro ⟨hq,hd⟩
    have he := (Rat.den_eq_one_iff q).mp hd
    have hn : 0 ≤ q.num := by exact_mod_cast (show (0 : ℚ) ≤ q.num by rw [he]; exact hq)
    refine ⟨q.num.toNat, ?_⟩
    have hq' : (q.num.toNat : ℚ) = q := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, he]
    exact_mod_cast hq'.symm

theorem OMA.solution : type_of% @OMA.S_mo_509120_c2.main := by
  intro n d W B Z h0 hd hres M N hM h₁ h₂ h₃ h₄
  let E := euler B 0 d
  have hWE : dims W * E = 1 := (telescope W B Z d hd hres d 0 (by omega)).trans h0
  have hreal : liftMat (dims W) * liftMat E = 1 := by
    unfold liftMat
    rw [← map_mul, hWE, map_one]
  have hD : liftMat (1-E) = 1 - liftMat E := by
    unfold liftMat
    rw [map_sub, map_one]
  have hc := characterize _ _ _ _ _ hreal hD hM h₁ h₂ h₃ h₄
  obtain ⟨w,hw⟩ := descend E (N *ᵥ 1) ((hc _).mpr rfl)
  have hu : ∀ x, weights E x → up x = N *ᵥ 1 :=
    fun x hx => (hc _).mp (ascend E x hx)
  have uniq : ∀ x, weights E x → x = w := by
    intro x hx
    funext i
    exact Rat.cast_injective (α := ℝ) (congrFun ((hu x hx).trans (hu w hw).symm) i)
  have hs : ∀ x, weights E x → (∑ i, ∑ j, N i j) = ((∑ i, x i : ℚ) : ℝ) := by
    intro x hx
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he := congrFun (hu x hx) i
    change (x i : ℝ) = ∑ j, N i j * (1 : ℝ) at he
    simpa only [mul_one] using he.symm
  refine ⟨⟨w,hw,uniq⟩, hs, ?_⟩
  rw [hs w hw, natCriterion]
  constructor
  · exact fun h => ⟨w,hw,h⟩
  · rintro ⟨x,hx,h⟩
    rwa [uniq x hx] at h
