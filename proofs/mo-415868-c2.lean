import OMAStatements.S_mo_415868_c2

-- Problem: mo-415868-c2
-- Upstream: open-math-agents statements/mo-415868-c2.lean (declaration OMA.S_mo_415868_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
For each `A ∈ F`, choose a minimum-cardinality set `minExcl F A ⊆ univ \ A` hitting every
`C ∈ F` properly containing `A`. Minimality and union-closedness inject
`{(A, x) | A ∈ F, x ∈ minExcl F A}` into `{(C, x) | C ∈ F, x ∈ C}`, bounding
`∑ (minExcl F A).card ≤ ∑ A.card`. Pairwise disjointness of the subcubes
`{X | A ⊆ X ∧ Disjoint X (minExcl F A)}` gives Kraft's inequality, and `1 + u ≤ exp u`
yields `(F.card / 2) * logb 2 F.card ≤ ∑ A.card`.
-/

namespace OMA.P1

open Finset

private def Hits {n : ℕ} (F : Finset (Finset (Fin n))) (A E : Finset (Fin n)) : Prop :=
  Disjoint A E ∧ ∀ C ∈ F, A ⊆ C → Disjoint C E → C = A

private lemma hits_compl {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Hits F A (univ \ A) := by
  refine ⟨disjoint_sdiff_self_right, ?_⟩
  intro C _ hAC hdisj
  apply Subset.antisymm _ hAC
  intro x hxC
  by_contra hxA
  exact Finset.disjoint_left.mp hdisj hxC (mem_sdiff.mpr ⟨mem_univ x, hxA⟩)

private noncomputable def minExcl {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  let candidates := (univ \ A).powerset.filter (fun E => Hits F A E)
  have hne : candidates.Nonempty :=
    ⟨univ \ A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hits_compl F A⟩⟩
  exact Classical.choose (Finset.exists_min_image candidates Finset.card hne)

private lemma minExcl_spec {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Hits F A (minExcl F A) ∧
    ∀ E : Finset (Fin n), E ⊆ univ \ A → Hits F A E → (minExcl F A).card ≤ E.card := by
  classical
  let candidates := (univ \ A).powerset.filter (fun E => Hits F A E)
  have hne : candidates.Nonempty :=
    ⟨univ \ A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hits_compl F A⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_min_image candidates Finset.card hne)
  change minExcl F A ∈ candidates ∧ _ at hspec
  rcases hspec with ⟨hmem, hmin⟩
  refine ⟨(mem_filter.mp hmem).2, ?_⟩
  intro E hEsub hEhits
  exact hmin E (mem_filter.mpr ⟨mem_powerset.mpr hEsub, hEhits⟩)

private lemma minExcl_witness {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n))
    {x : Fin n} (hx : x ∈ minExcl F A) :
    ∃ C ∈ F, A ⊆ C ∧ Disjoint C ((minExcl F A).erase x) ∧ x ∈ C := by
  obtain ⟨⟨hdisjAE, hhits⟩, hmin⟩ := minExcl_spec F A
  have hsub : (minExcl F A).erase x ⊆ univ \ A := by
    intro y hy
    have hyE := mem_of_mem_erase hy
    exact mem_sdiff.mpr ⟨mem_univ y, Finset.disjoint_right.mp hdisjAE hyE⟩
  have hcard_lt : ((minExcl F A).erase x).card < (minExcl F A).card := by
    rw [card_erase_of_mem hx]
    have : 0 < (minExcl F A).card := card_pos.mpr ⟨x, hx⟩
    omega
  have hnot_hits : ¬ Hits F A ((minExcl F A).erase x) := by
    intro hh
    have := hmin _ hsub hh
    omega
  unfold Hits at hnot_hits
  have hdisj_erase : Disjoint A ((minExcl F A).erase x) :=
    hdisjAE.mono_right (erase_subset x _)
  have hex : ∃ C ∈ F, A ⊆ C ∧ Disjoint C ((minExcl F A).erase x) ∧ C ≠ A := by
    by_contra hall
    push Not at hall
    exact hnot_hits ⟨hdisj_erase, hall⟩
  rcases hex with ⟨C, hCF, hAC, hCerase, hCA⟩
  refine ⟨C, hCF, hAC, hCerase, ?_⟩
  by_contra hxC
  have hCE : Disjoint C (minExcl F A) := by
    rw [Finset.disjoint_left]
    intro y hyC hyE
    by_cases hyx : y = x
    · subst hyx; exact hxC hyC
    · exact Finset.disjoint_left.mp hCerase hyC (mem_erase.mpr ⟨hyx, hyE⟩)
  exact hCA (hhits C hCF hAC hCE)

private lemma sum_minExcl_le {n : ℕ} (F : Finset (Finset (Fin n)))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∑ A ∈ F, (minExcl F A).card ≤ ∑ A ∈ F, A.card := by
  classical
  let S₁ := F.sigma (fun A => minExcl F A)
  let S₂ := F.sigma (fun A => A)
  have hcard1 : S₁.card = ∑ A ∈ F, (minExcl F A).card := card_sigma F _
  have hcard2 : S₂.card = ∑ A ∈ F, A.card := card_sigma F _
  rw [← hcard1, ← hcard2]
  let f : Finset (Fin n) × Fin n → Finset (Fin n) × Fin n := fun p =>
    if h : p.2 ∈ minExcl F p.1 then
      (Classical.choose (minExcl_witness F p.1 h), p.2)
    else p
  let φ : Sigma (fun _ : Finset (Fin n) => Fin n) → Sigma (fun _ : Finset (Fin n) => Fin n) :=
    fun p => ⟨(f (p.1, p.2)).1, (f (p.1, p.2)).2⟩
  have hmaps : Set.MapsTo φ (S₁ : Set _) (S₂ : Set _) := by
    intro p hp
    rw [mem_coe, mem_sigma] at hp ⊢
    dsimp only [φ, f]
    rw [dif_pos hp.2]
    have hspec := Classical.choose_spec (minExcl_witness F p.1 hp.2)
    exact ⟨hspec.1, hspec.2.2.2⟩
  have hinj : Set.InjOn φ (S₁ : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_coe, mem_sigma] at hp₁ hp₂
    dsimp only [φ, f] at heq
    rw [dif_pos hp₁.2, dif_pos hp₂.2] at heq
    injection heq with hC hx
    have hx' : p₁.2 = p₂.2 := hx
    rcases p₁ with ⟨A, x₁⟩
    rcases p₂ with ⟨B, x₂⟩
    dsimp only at hx' hC hp₁ hp₂
    subst hx'
    set C := Classical.choose (minExcl_witness F A hp₁.2)
    have hspecA := Classical.choose_spec (minExcl_witness F A hp₁.2)
    have hspecB := Classical.choose_spec (minExcl_witness F B hp₂.2)
    rw [← hC] at hspecB
    have hAB_mem : A ∪ B ∈ F := hclosed A hp₁.1 B hp₂.1
    have hAB_sub_C : A ∪ B ⊆ C := union_subset hspecA.2.1 hspecB.2.1
    obtain ⟨hdisjA, hhitsA⟩ := (minExcl_spec F A).1
    obtain ⟨hdisjB, hhitsB⟩ := (minExcl_spec F B).1
    have hx_not_A : x₁ ∉ A := Finset.disjoint_right.mp hdisjA hp₁.2
    have hx_not_B : x₁ ∉ B := Finset.disjoint_right.mp hdisjB hp₂.2
    have hx_not_AB : x₁ ∉ A ∪ B := by simp [hx_not_A, hx_not_B]
    have hAB_disj_EA : Disjoint (A ∪ B) (minExcl F A) := by
      rw [Finset.disjoint_left]
      intro y hyAB hyEA
      by_cases hyx : y = x₁
      · subst hyx; exact hx_not_AB hyAB
      · exact Finset.disjoint_left.mp hspecA.2.2.1 (hAB_sub_C hyAB) (mem_erase.mpr ⟨hyx, hyEA⟩)
    have hAB_disj_EB : Disjoint (A ∪ B) (minExcl F B) := by
      rw [Finset.disjoint_left]
      intro y hyAB hyEB
      by_cases hyx : y = x₁
      · subst hyx; exact hx_not_AB hyAB
      · exact Finset.disjoint_left.mp hspecB.2.2.1 (hAB_sub_C hyAB) (mem_erase.mpr ⟨hyx, hyEB⟩)
    have hEqA : A ∪ B = A := hhitsA (A ∪ B) hAB_mem subset_union_left hAB_disj_EA
    have hEqB : A ∪ B = B := hhitsB (A ∪ B) hAB_mem subset_union_right hAB_disj_EB
    have hAB : A = B := hEqA.symm.trans hEqB
    subst hAB
    rfl
  exact Finset.card_le_card_of_injOn φ hmaps hinj

private noncomputable def cube {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  univ.filter (fun X => A ⊆ X ∧ Disjoint X (minExcl F A))

private lemma cube_card {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    A.card + (minExcl F A).card ≤ n ∧
    (cube F A).card = 2 ^ (n - (A.card + (minExcl F A).card)) := by
  have hdisj : Disjoint A (minExcl F A) := (minExcl_spec F A).1.1
  have hcard_union : (A ∪ minExcl F A).card = A.card + (minExcl F A).card :=
    card_union_of_disjoint hdisj
  have hle_n : A.card + (minExcl F A).card ≤ n := by
    rw [← hcard_union]
    calc (A ∪ minExcl F A).card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      _ = n := by simp
  refine ⟨hle_n, ?_⟩
  let R := univ \ (A ∪ minExcl F A)
  have hR_card : R.card = n - (A.card + (minExcl F A).card) := by
    dsimp only [R]
    rw [card_sdiff_of_subset (subset_univ _), hcard_union]
    simp
  rw [← hR_card, ← card_powerset R]
  apply Finset.card_bij (fun X _ => X \ A)
  · intro X hX
    simp only [cube, mem_filter, mem_univ, true_and] at hX
    rw [mem_powerset]
    intro y hy
    rw [mem_sdiff] at hy ⊢
    refine ⟨mem_univ y, ?_⟩
    rw [mem_union, not_or]
    exact ⟨hy.2, Finset.disjoint_left.mp hX.2 hy.1⟩
  · intro X₁ hX₁ X₂ hX₂ heq
    simp only [cube, mem_filter, mem_univ, true_and] at hX₁ hX₂
    have h1 : A ∪ (X₁ \ A) = X₁ := union_sdiff_of_subset hX₁.1
    have h2 : A ∪ (X₂ \ A) = X₂ := union_sdiff_of_subset hX₂.1
    rw [← h1, ← h2, heq]
  · intro Y hY
    rw [mem_powerset] at hY
    refine ⟨A ∪ Y, ?_, ?_⟩
    · simp only [cube, mem_filter, mem_univ, true_and]
      refine ⟨subset_union_left, ?_⟩
      rw [disjoint_union_left]
      refine ⟨hdisj, ?_⟩
      rw [Finset.disjoint_left]
      intro y hyY hyE
      have hyR := hY hyY
      rw [mem_sdiff, mem_union] at hyR
      exact hyR.2 (Or.inr hyE)
    · have hYA : Disjoint Y A := by
        rw [Finset.disjoint_left]
        intro y hyY hyA
        have hyR := hY hyY
        rw [mem_sdiff, mem_union] at hyR
        exact hyR.2 (Or.inl hyA)
      exact union_sdiff_cancel_left hYA.symm

private lemma kraft_bound {n : ℕ} (F : Finset (Finset (Fin n)))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∑ A ∈ F, (2 : ℝ) ^ (-(((A.card + (minExcl F A).card : ℕ) : ℝ))) ≤ 1 := by
  have hpw : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) (cube F) := by
    intro A hAF B hBF hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro X hXA hXB
    simp only [cube, mem_filter, mem_univ, true_and] at hXA hXB
    have hAB_mem : A ∪ B ∈ F := hclosed A hAF B hBF
    have hAB_sub : A ∪ B ⊆ X := union_subset hXA.1 hXB.1
    have h1 : A ∪ B = A :=
      (minExcl_spec F A).1.2 (A ∪ B) hAB_mem subset_union_left (hXA.2.mono_left hAB_sub)
    have h2 : A ∪ B = B :=
      (minExcl_spec F B).1.2 (A ∪ B) hAB_mem subset_union_right (hXB.2.mono_left hAB_sub)
    exact hAB (h1.symm.trans h2)
  have hsum_nat : ∑ A ∈ F, 2 ^ (n - (A.card + (minExcl F A).card)) ≤ 2 ^ n := by
    have h1 : ∑ A ∈ F, (cube F A).card = (F.biUnion (cube F)).card :=
      (card_biUnion hpw).symm
    have h2 : ∑ A ∈ F, 2 ^ (n - (A.card + (minExcl F A).card)) = ∑ A ∈ F, (cube F A).card :=
      sum_congr rfl fun A _ => (cube_card F A).2.symm
    rw [h2, h1]
    calc (F.biUnion (cube F)).card ≤ (univ : Finset (Finset (Fin n))).card :=
          card_le_card (subset_univ _)
      _ = 2 ^ n := by simp
  have hsum_real : (∑ A ∈ F, (2 : ℝ) ^ (n - (A.card + (minExcl F A).card))) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hsum_nat
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [← mul_le_mul_iff_right₀ h2n_pos, mul_one, Finset.mul_sum]
  refine (Finset.sum_le_sum fun A _ => ?_).trans hsum_real
  have hle : A.card + (minExcl F A).card ≤ n := (cube_card F A).1
  rw [← Real.rpow_natCast 2 n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp : (n : ℝ) + -(((A.card + (minExcl F A).card : ℕ) : ℝ)) =
      ((n - (A.card + (minExcl F A).card) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle]; ring
  rw [hexp, Real.rpow_natCast]

theorem sol_aux : ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (F.card : ℝ) / 2 * Real.logb 2 F.card ≤ ∑ A ∈ F, (A.card : ℝ) := by
  intro n F hclosed
  by_cases hF : F.card = 0
  · simp [hF]; positivity
  · have hF_pos : (0 : ℝ) < (F.card : ℝ) := by
      have : 0 < F.card := Nat.pos_of_ne_zero hF
      exact_mod_cast this
    let c : Finset (Fin n) → ℝ := fun A => ((A.card + (minExcl F A).card : ℕ) : ℝ)
    let M : ℝ := (∑ A ∈ F, c A) / (F.card : ℝ)
    have hkraft : ∑ A ∈ F, (2 : ℝ) ^ (-c A) ≤ 1 := kraft_bound F hclosed
    have hsum_diff : ∑ A ∈ F, (M - c A) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [M]
      rw [mul_div_cancel₀ _ (ne_of_gt hF_pos), sub_self]
    have hexp_bound : (F.card : ℝ) ≤ (2 : ℝ) ^ M * ∑ A ∈ F, (2 : ℝ) ^ (-c A) := by
      rw [Finset.mul_sum]
      have hlin : (F.card : ℝ) = ∑ A ∈ F, (1 + (M - c A) * Real.log 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.sum_mul, hsum_diff, zero_mul, add_zero]
      rw [hlin]
      apply Finset.sum_le_sum
      intro A _
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show M + -c A = M - c A by ring,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
      rw [add_comm]
      exact Real.add_one_le_exp _
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := Real.rpow_pos_of_pos (by norm_num) M
    have hF_le_2M : (F.card : ℝ) ≤ (2 : ℝ) ^ M :=
      hexp_bound.trans (mul_le_of_le_one_right (le_of_lt h2M_pos) hkraft)
    have hlog : Real.logb 2 (F.card : ℝ) ≤ M := by
      have h1 : Real.logb 2 (F.card : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ M) :=
        Real.logb_le_logb_of_le (by norm_num) hF_pos hF_le_2M
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    have hmul : (F.card : ℝ) / 2 * Real.logb 2 (F.card : ℝ) ≤ (F.card : ℝ) / 2 * M :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hFM : (F.card : ℝ) / 2 * M = (∑ A ∈ F, c A) / 2 := by
      dsimp only [M]
      field_simp [ne_of_gt hF_pos]
    have hsum_c : ∑ A ∈ F, c A ≤ 2 * ∑ A ∈ F, (A.card : ℝ) := by
      have hE_le : (∑ A ∈ F, ((minExcl F A).card : ℝ)) ≤ ∑ A ∈ F, (A.card : ℝ) := by
        exact_mod_cast sum_minExcl_le F hclosed
      have hc_eq : ∑ A ∈ F, c A = (∑ A ∈ F, (A.card : ℝ)) + ∑ A ∈ F, ((minExcl F A).card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro A _; dsimp only [c]; push_cast; rfl
      linarith
    linarith

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_415868_c2.main := OMA.P1.sol_aux
