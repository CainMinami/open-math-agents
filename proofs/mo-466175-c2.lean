import OMAStatements.S_mo_466175_c2
open OMA.S_mo_466175_c2

namespace WeightProof
variable {F : Type} [NontriviallyNormedField F] {n : ℕ}

private theorem vanish (s : Finset ℤ) (P : ℤ → Mat n F)
    (h : ∀ t : Fˣ, (∑ i ∈ s, t.val ^ i • P i) = 0) :
    ∀ i ∈ s, P i = 0 := by
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
  let u := Units.mk0 a (by intro e; simp [e] at ha; exact (by norm_num : ¬ (1 : ℝ) < 0) ha)
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert k s hk ih =>
    let Q := fun i : ℤ => (a ^ i - a ^ k) • P i
    have hQ : ∀ t : Fˣ, (∑ i ∈ s, t.val ^ i • Q i) = 0 := by
      intro t
      have e : (∑ i ∈ insert k s, t.val ^ i • Q i) = 0 := by
        calc
          _ = (∑ i ∈ insert k s, (t*u).val ^ i • P i) -
              a ^ k • (∑ i ∈ insert k s, t.val ^ i • P i) := by
                rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro i _
                change _ = (t.val * a) ^ i • P i - _
                simp only [Q, mul_zpow, sub_smul, smul_sub, smul_smul, mul_comm (a ^ k)]
          _ = 0 := by rw [h, h, smul_zero, sub_zero]
      rw [Finset.sum_insert hk, show Q k = 0 by simp [Q], smul_zero, zero_add] at e
      exact e
    have hs : ∀ i ∈ s, P i = 0 := by
      intro i hi
      have ne : a ^ i ≠ a ^ k := by
        intro eq
        have he := congrArg norm eq
        rw [norm_zpow, norm_zpow] at he
        exact hk ((zpow_right_strictMono₀ ha).injective he ▸ hi)
      exact (smul_eq_zero.mp (ih Q hQ i hi)).resolve_left (sub_ne_zero.mpr ne)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have e := h 1
      rw [Finset.sum_insert hk, Finset.sum_eq_zero (fun j hj => by rw [hs j hj, smul_zero])] at e
      simpa using e
    · exact hs i hi

private theorem compareWeights (s : Finset ℤ) (P Q : ℤ → Mat n F)
    (h : ∀ t : Fˣ, (∑ i ∈ s, t.val ^ i • P i) = ∑ i ∈ s, t.val ^ i • Q i) :
    ∀ i ∈ s, P i = Q i := by
  intro i hi
  apply sub_eq_zero.mp
  exact vanish s (fun k => P k - Q k) (by
    intro t
    simp only [smul_sub, Finset.sum_sub_distrib, h t, sub_self]) i hi

private theorem diagonal (s : Finset ℤ) (P : ℤ → Mat n F) (i : ℤ) (hi : i ∈ s)
    (y : Fˣ) :
    (∑ j ∈ s, y.val ^ j • (if i = j then P i else 0)) = y.val ^ i • P i := by
  simp [smul_ite, hi]

end WeightProof
open WeightProof

theorem OMA.solution : type_of% @OMA.S_mo_466175_c2.main := by
  intro F _ _ _ n E _ f
  constructor
  · rintro ⟨⟨s, P, rfl, hE⟩, h1, hm⟩
    refine ⟨s, P, rfl, hE, by simpa [curve] using h1, ?_⟩
    intro i hi
    apply compareWeights s (fun j => P i * P j) (fun j => if i = j then P i else 0)
    intro y
    rw [diagonal s P i hi y]
    have hy : P i * curve s P y = y.val ^ i • P i := by
      refine compareWeights s (fun k => P k * curve s P y) (fun k => y.val ^ k • P k) ?_ i hi
      intro x
      simpa only [curve, Units.val_mul, mul_zpow, Finset.sum_mul, smul_mul_assoc,
        smul_smul] using (hm x y).symm
    simpa only [curve, Finset.mul_sum, mul_smul_comm] using hy

  · rintro ⟨s, P, rfl, hE, h1, hp⟩
    refine ⟨⟨s, P, rfl, hE⟩, by simpa [curve] using h1, ?_⟩
    intro x y
    unfold curve
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_mul_assoc, Finset.mul_sum]
    have e : (∑ j ∈ s, P i * (y.val ^ j • P j)) = y.val ^ i • P i := by
      rw [← diagonal s P i hi y]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_smul_comm, hp i hi j hj]
    rw [e, smul_smul, Units.val_mul, mul_zpow]
