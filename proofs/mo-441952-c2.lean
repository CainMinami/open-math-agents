import OMAStatements.S_mo_441952_c2

open Module Submodule OMA.S_mo_441952_c2
open scoped InnerProductSpace

namespace KrylovProof
variable {n : ℕ} (T : Vec n →ₗ[ℝ] Vec n) (b : Vec n)

lemma grow (k : ℕ) : (state T b k).2 ≤ (state T b (k+1)).2 := by
  simp only [state]
  exact le_sup_left

lemma inside (k : ℕ) : (state T b k).2 ≤ T.range := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    simp only [state]
    exact sup_le ih ((span_singleton_le_iff_mem _ _).mpr ⟨_, rfl⟩)

lemma step (k : ℕ) : (state T b (k+1)).2 = ℝ ∙ T b ⊔ ((state T b k).2).map T := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    change (state T b (k+1)).2 ⊔ ℝ ∙ T (state T b (k+1)).1 =
      ℝ ∙ T b ⊔ ((state T b (k+1)).2).map T
    conv_lhs => lhs; rw [ih]
    rw [sup_assoc]
    simp only [state, Submodule.map_sup, Submodule.map_span, Set.image_singleton]

lemma stable (k : ℕ) (hk : finrank ℝ T.range ≤ k) : (state T b (k+1)).2 = (state T b k).2 := by
  have aux (j : ℕ) : (state T b (j+1)).2 = (state T b j).2 ∨ j ≤ finrank ℝ ((state T b j).2) := by
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      rcases ih with h | h
      · left
        rw [step T b (j+1), h, ← step T b j]; assumption
      · by_cases he : (state T b (j+1)).2 = (state T b j).2
        · left
          rw [step T b (j+1), he, ← step T b j]; assumption
        · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt h
            (finrank_lt_finrank_of_lt (lt_of_le_of_ne (grow T b j) (Ne.symm he)))))
  rcases aux k with h | h
  · exact h
  by_contra hn
  exact (not_lt_of_ge ((finrank_mono (inside T b (k+1))).trans (hk.trans h)))
    (finrank_lt_finrank_of_lt (lt_of_le_of_ne (grow T b k) (Ne.symm hn)))

lemma image (k : ℕ) : T (residual T b k) ∈ (state T b (k+1)).2 := by
  rw [step, OMA.S_mo_441952_c2.residual, map_sub]
  exact sub_mem (mem_sup_left (mem_span_singleton_self _))
    (mem_sup_right (mem_map_of_mem (starProjection_apply_mem _ _)))

variable (hs : T.IsSymmetric)
include hs

lemma orth {v : Vec n} (hv : T v = 0) : v ∈ T.rangeᗮ := by
  rw [mem_orthogonal]
  rintro _ ⟨u, rfl⟩
  rw [hs u v, hv, inner_zero_right]

lemma terminal (k : ℕ) (hk : finrank ℝ T.range ≤ k) :
    T (residual T b k) = 0 := by
  have he := stable T b k hk
  have hm := image T b k
  rw [he] at hm
  have hle : ((state T b k).2).map T ≤ (state T b k).2 :=
    le_sup_right.trans (le_of_eq ((step T b k).symm.trans he))
  have hh := inner_right_of_mem_orthogonal (hle (mem_map_of_mem hm))
    (sub_starProjection_mem_orthogonal (K := (state T b k).2) b)
  rw [hs _ _] at hh
  exact inner_self_eq_zero.mp hh

lemma seed (hsing : T.ker ≠ ⊥) :
    ∃ i : Fin n, EuclideanSpace.single i (1 : ℝ) ∉ T.range := by
  obtain ⟨v, hv, hn⟩ := exists_mem_ne_zero_of_ne_bot hsing
  by_contra! hall
  apply hn
  ext i
  have hi := inner_right_of_mem_orthogonal (hall i) (orth T hs (v := v) hv)
  simpa [EuclideanSpace.inner_single_left] using hi

lemma best {y : Vec n} (hy : T y = 0) (k : ℕ) (w : Vec n) (hw : w ∈ (state T b k).2) :
    ‖residual T b k - y‖ ≤ ‖b - w - y‖ := by
  have ho : y ∈ ((state T b k).2)ᗮ := (mem_orthogonal _ _).mpr fun u hu =>
    inner_right_of_mem_orthogonal (inside T b k hu) (orth T hs hy)
  have hp : ((state T b k).2).starProjection (b-y) = ((state T b k).2).starProjection b := by
    rw [map_sub, (starProjection_apply_eq_zero_iff _).mpr ho, sub_zero]
  rw [OMA.S_mo_441952_c2.residual, sub_right_comm b _ y, sub_right_comm b w y, ← hp, starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : (state T b k).2)

end KrylovProof

open KrylovProof

theorem OMA.solution : type_of% @OMA.S_mo_441952_c2.main := by
  intro n A hA T hsing
  have hs : T.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp hA.isHermitian
  refine ⟨seed T hs hsing, ?_⟩
  intro b hb
  let P (k : ℕ) := (state T b k).2.starProjection b
  have pm (k : ℕ) : P k ∈ (state T b k).2 := starProjection_apply_mem _ _
  have pr (k : ℕ) : P k ∈ T.range := inside T b k (pm k)
  have hn (k : ℕ) : residual T b k ≠ 0 :=
    fun h => hb ((sub_eq_zero.mp h : b = P k).symm ▸ pr k)
  let d := finrank ℝ T.range
  let y := residual T b d
  have hy : T y = 0 := terminal T b hs d le_rfl
  have diff (k : ℕ) : residual T b k - y ∈ T.range := by
    change b - P k - (b - P d) ∈ T.range
    rw [sub_sub_sub_cancel_left]
    exact sub_mem (pr d) (pr k)
  refine ⟨y, hn d, hy, ?_, ?_⟩
  · intro k
    refine ⟨hn k, best T b hs hy k, ?_⟩
    intro hk
    have hz : T (residual T b k - y) = 0 := by
      rw [map_sub, terminal T b hs k hk, hy, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      (inner_right_of_mem_orthogonal (diff k) (orth T hs hz)))
  intro t q hq _ hcontract k
  induction k with
  | zero => simp [OMA.S_mo_441952_c2.residual, state]
  | succ k ih =>
    have hw := (state T b (k+1)).2.add_mem (grow T b k (pm k))
      ((state T b (k+1)).2.smul_mem t (image T b k))
    refine (best T b hs hy (k+1) _ hw).trans ?_
    calc
      _ = ‖(residual T b k - y) - t • T (residual T b k - y)‖ := by
        rw [map_sub, hy, sub_zero, ← sub_sub, sub_right_comm (b - P k) _ y]
        rfl
      _ ≤ q * ‖residual T b k - y‖ := hcontract _ (diff k)
      _ ≤ q * (q ^ k * ‖b - y‖) := mul_le_mul_of_nonneg_left ih hq
      _ = _ := by rw [pow_succ', mul_assoc]
