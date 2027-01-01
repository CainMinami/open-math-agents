import OMAStatements.S_mo_118954_c2

namespace QEP

open Matrix hiding J
open Module OMA.S_mo_118954_c2
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- 线性化后，除去 -1 对应的向量，第一分量只需取在包含两矩阵像的空间 U 中。 -/
private lemma count (D : Mat ι) (U : Submodule ℂ (ι → ℂ))
    (h1 : 1 ∈ U) (hD : ∀ x, D *ᵥ x ∈ U) :
    (qep D).encard ≤ ↑(finrank ℂ U + D.rank + 1 : ℕ) := by
  let V := LinearMap.range D.mulVecLin
  -- 对每个 z，把 x 提升到 (x, z • D x)，得到 T 的特征值 z⁻¹。
  let p := LinearMap.fst ℂ (ι → ℂ) (ι → ℂ)
  let T : End ℂ ((ι → ℂ) × (ι → ℂ)) :=
    ((J ι).mulVecLin ∘ₗ p - p - .snd ℂ _ _).prod (D.mulVecLin ∘ₗ p)
  let e := U.subtype.prodMap V.subtype
  let S := qep D \ {-1}
  have lifts : ∀ z : S, ∃ w : U × V, T.HasEigenvector z.1⁻¹ (e w) := by
    rintro ⟨z, ⟨x, hx, h⟩, h1z⟩
    simp only [add_mulVec, smul_mulVec, sub_mulVec, one_mulVec] at h
    have hz : z ≠ 0 := fun hz => hx (by simpa [hz] using h)
    have hu : x ∈ U := by
      refine (U.smul_mem_iff fun hn : 1 + z = 0 => h1z (eq_neg_of_add_eq_zero_right hn)).1 ?_
      rw [show (1 + z) • x = z • (J ι *ᵥ x) - z ^ 2 • (D *ᵥ x) by
        linear_combination (norm := module) h,
        show J ι *ᵥ x = (∑ i, x i) • 1 by ext; simp [J, mulVec, dotProduct]]
      exact U.sub_mem (U.smul_mem _ (U.smul_mem _ h1)) (U.smul_mem _ (hD x))
    refine ⟨(⟨x, hu⟩, ⟨_, V.smul_mem z ⟨x, rfl⟩⟩), End.mem_eigenspace_iff.2
      (Prod.ext ((eq_inv_smul_iff₀ hz).2 ?_) (inv_smul_smul₀ hz (D *ᵥ x)).symm),
      fun hw => hx (congrArg Prod.fst hw)⟩
    show z • (J ι *ᵥ x - x - z • (D *ᵥ x)) = x
    linear_combination (norm := module) -h
  choose w hw using lifts
  have li : LinearIndependent ℂ w := .of_comp e <|
    T.eigenvectors_linearIndependent' _ (inv_injective.comp Subtype.val_injective) _ hw
  have := li.finite
  have := Fintype.ofFinite S
  have hs : S.encard ≤ ↑(finrank ℂ U + D.rank : ℕ) := by
    rw [Set.encard, ENat.card_eq_coe_fintype_card]
    exact_mod_cast li.fintype_card_le_finrank.trans_eq finrank_prod
  refine (Set.encard_le_encard_sdiff_add_encard _ {-1}).trans ?_
  rw [Set.encard_singleton]
  exact add_le_add hs le_rfl

private lemma rank_bound (D : Mat ι) :
    (qep D).encard ≤ ↑(2 * D.rank + 2 : ℕ) := by
  refine (count D (LinearMap.range D.mulVecLin ⊔ .span ℂ {1})
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    fun x => Submodule.mem_sup_left ⟨x, rfl⟩).trans (Nat.cast_le.2 ?_)
  have := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range D.mulVecLin) (.span ℂ {1})
  have := finrank_span_le_card (R := ℂ) ({1} : Set (ι → ℂ))
  simp at *
  unfold Matrix.rank
  omega

private lemma small (D : Mat ι) (hr : D.rank ≤ 1) :
    (qep D).encard ≤ 4 ∧ ((∃ y : ι → ℂ, D *ᵥ y = fun _ => 1) → (qep D).encard ≤ 3) :=
  ⟨(rank_bound D).trans (Nat.cast_le.2 (by omega : _ ≤ 4)), fun ⟨y, hy⟩ =>
    (count D (LinearMap.range D.mulVecLin) ⟨y, hy⟩ fun x => ⟨x, rfl⟩).trans
      (Nat.cast_le.2 (show D.rank + D.rank + 1 ≤ 3 by omega))⟩

/-- 公共特征向量把特征值倒数的方程化成标量二次方程。 -/
private lemma common (D : Mat ι) {x : ι → ℂ} {a b t : ℂ} (hx : x ≠ 0)
    (hJ : J ι *ᵥ x = a • x) (hD : D *ᵥ x = b • x)
    (ht : t ≠ 0) (h : t ^ 2 + (1 - a) * t + b = 0) : t⁻¹ ∈ qep D := by
  refine ⟨x, hx, ?_⟩
  simp only [add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hJ, hD]
  match_scalars
  field_simp
  linear_combination h

-- 取负的加权 Gram 矩阵：第 k 对差向量的特征值为 -k(k+1)，倒数为 k 和 -(k+1)。
private lemma sharp (r : ℕ) : ∃ D : Mat (Option (Fin r) × Bool),
    (-D).PosSemidef ∧ D.rank = r ∧ (qep D).encard = ↑(2 * r + 2 : ℕ) := by
  let v : Option (Fin r) → Option (Fin r) × Bool → ℂ :=
    fun i => Pi.single (i, true) 1 - Pi.single (i, false) 1
  let B : Matrix (Fin r) _ ℂ := .of fun i => v (some i)
  let D := -Bᴴ * diagonal (fun i : Fin r => ((i.1 + 2).choose 2 : ℂ)) * B
  have hB : ∀ x, B *ᵥ x = fun i => x (some i, true) - x (some i, false) := fun x => by
    funext i
    show v (some i) ⬝ᵥ x = _
    simp [v, sub_dotProduct]
  have hD : ∀ x, B *ᵥ x = 0 → D *ᵥ x = (0 : ℂ) • x := fun x hx => by
    simp [D, neg_mulVec, ← mulVec_mulVec, hx]
  have hv : ∀ i, v i ≠ 0 := fun i h => by simpa [v] using congrFun h (i, true)
  have hJ : ∀ i, J _ *ᵥ v i = (0 : ℂ) • v i := fun i => by
    simp [v, mulVec_sub]
    ext
    simp [J]
  let f : Option (Fin r) × Bool → ℤ
    | (none, false) => -1
    | (none, true) => 2 * r + 1
    | (some i, false) => -(i + 2)
    | (some i, true) => i + 1
  have roots : ∀ p, (f p : ℂ)⁻¹ ∈ qep D := by
    rintro ⟨_ | i, b⟩
    · cases b
      · exact common D (hv none) (hJ _) (hD _ (by simp [hB, v, funext_iff])) (by norm_num [f])
          (by norm_num [f])
      · refine common D (x := 1) (a := 2 * r + 2) one_ne_zero ?_ (hD _ (by simp [hB, funext_iff]))
          (by simp [f]; norm_cast) (by simp [f]; ring)
        ext
        simp [J, mulVec, dotProduct]
        ring
    · have hDv : D *ᵥ v (some i) = (-((i.1 + 1) * (i.1 + 2)) : ℂ) • v (some i) := by
        have : B *ᵥ v (some i) = Pi.single i 2 := by
          funext j
          simp [hB, v, Pi.single_apply]
          split_ifs <;> norm_num
        simp only [D, ← mulVec_mulVec, this, mulVec_single]
        ext
        simp [B, v, Pi.single_apply, Nat.cast_choose_two]
        ring
      cases b <;> exact common D (hv _) (hJ _) hDv (Int.cast_ne_zero.2 (by simp [f]; omega))
        (by simp [f]; ring)
  have hf : Function.Injective f := by
    rintro ⟨_ | i, a⟩ ⟨_ | j, b⟩ h <;> cases a <;> cases b <;> simp [f] at h ⊢ <;> omega
  have lower : ↑(2 * r + 2 : ℕ) ≤ (qep D).encard := by
    refine le_trans ?_ ((inv_injective.comp (Int.cast_injective.comp hf)).encard_range.trans
      (Set.encard_mono (Set.range_subset_iff.2 roots)))
    rw [ENat.card_eq_coe_fintype_card]
    simp [mul_comm, add_mul]
  have upper := rank_bound D
  have hr : D.rank = r := by
    have := Nat.cast_le.1 (lower.trans upper)
    have : D.rank ≤ r := (rank_mul_le_right _ _).trans (B.rank_le_card_height.trans_eq (by simp))
    omega
  rw [hr] at upper
  exact ⟨D, by simpa [D] using (PosSemidef.diagonal fun _ => Nat.cast_nonneg _).conjTranspose_mul_mul_same B,
    hr, le_antisymm upper lower⟩

end QEP

theorem OMA.solution : type_of% @OMA.S_mo_118954_c2.main := by
  exact ⟨fun _ _ _ D _ => ⟨QEP.rank_bound D, QEP.small D⟩, QEP.sharp⟩
