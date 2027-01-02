import OMAStatements.S_arxiv_2309_05149_c2
open Finset Filter OMA.S_arxiv_2309_05149_c2

namespace NeighborBound

lemma total {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) :
    (∑ g : I → Bool, ∏ i, weight p (g i)) = 1 := by
  classical
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun _ b => weight p b)]
  simp [weight]

lemma marginal {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) (j : I) :
    expectation p (fun g => if g j then 1 else 0) = p := by
  classical
  let f := fun (i : I) (b : Bool) => weight p b * (if j = i then (if b then 1 else 0) else 1)
  calc
    _ = ∑ g : I → Bool, ∏ i, f i (g i) := by
      unfold expectation
      apply sum_congr rfl
      intro g _
      simp only [f, prod_mul_distrib, prod_ite_eq, mem_univ, if_true]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum (κ := fun _ : I => Bool) f).symm
    _ = ∏ i : I, if j = i then p else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases h : j = i <;> simp [f, h, weight]
    _ = p := by simp

lemma separation {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (q : ℝ) :
    1/2 ≤ variation (edgeProb n 1) q (multipleNeighbor (n := n) m)
      (linialMeshulam (n := n) (k := 1)) := by
  classical
  let v : Fin n := ⟨0, by omega⟩
  let E : Family (n) → Prop := fun K => ({v} : Faces n) ∈ K
  let A : Finset (Family n) := univ.filter E
  let p := edgeProb n 1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have np : (n : ℝ) * p ≤ 1 := by
    have h : 0 < (1 : ℝ) - 1/n := sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < n)).2 (by linarith))
    have hp : p ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
      unfold p edgeProb density
      simp only [Nat.cast_one]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      apply neg_le_neg
      rw [← one_div, le_div_iff₀ h]
      have : (0 : ℝ) ≤ 1/n := by positivity
      linarith
    rw [Real.rpow_neg_one] at hp
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (le_of_eq (mul_inv_cancel₀ (by linarith)))
  have hp0 : 0 ≤ p := by unfold p edgeProb; positivity
  have hp1 : p ≤ 1 := by nlinarith
  have low : probability q (fun g => linialMeshulam (n := n) (k := 1) g ∈ A) = 1 := by
    unfold probability expectation
    simp [A, E, linialMeshulam, eventIndicator, total]
  have high : 2 * probability p (fun g => multipleNeighbor (n := n) m g ∈ A) ≤ 1 := by
    unfold probability expectation
    rw [mul_sum]
    calc
      _ ≤ ∑ g : Sym2 (Fin n) → Bool, ∑ u : Fin n,
          (∏ i, weight p (g i)) * (if g s(u,v) then 1 else 0) := by
        apply Finset.sum_le_sum
        intro g _
        rw [← mul_sum, mul_left_comm]
        apply mul_le_mul_of_nonneg_left
        · rw [sum_boole]
          by_cases h : multipleNeighbor m g ∈ A
          · simp only [eventIndicator, if_pos h, mul_one]
            change _ ∈ univ.filter E at h
            have hc : m ≤ (neighbors g {v}).card := (mem_filter.mp (mem_filter.mp h).2).2
            have hs : neighbors g {v} ⊆ univ.filter (fun u => g s(u,v) = true) := by
              intro u hu
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2 v (mem_singleton_self _)⟩
            exact_mod_cast hm.trans (hc.trans (card_le_card hs))
          · simp [eventIndicator, h]
        · apply prod_nonneg
          intro i _
          unfold weight
          split <;> linarith
      _ = ∑ u : Fin n, p := by
        rw [sum_comm]
        exact sum_congr rfl fun u _ => marginal p s(u,v)
      _ ≤ 1 := by simpa using np
  unfold variation
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove A)
  rw [low]
  change 1/2 ≤ |probability p (fun g => multipleNeighbor (n := n) m g ∈ A) - 1|
  exact le_trans (by linarith) (neg_le_abs _)

end NeighborBound

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_05149_c2.main) := by
  intro h
  obtain ⟨n, hn, _, ht⟩ := h 1 (by decide)
  obtain ⟨m, hm, hl⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))).exists
  exact (not_lt_of_ge (NeighborBound.separation (hn m) hm _)) hl
