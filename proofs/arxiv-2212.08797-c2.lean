import OMAStatements.S_arxiv_2212_08797_c2

open OMA.S_arxiv_2212_08797_c2
open scoped RealInnerProductSpace

private theorem loss_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a x y : E) (b : ℝ) (ha : a ≠ 0) (hy : ⟪a, y⟫ = b) :
    ‖step a b x - y‖ ^ 2 = ‖x - y‖ ^ 2 - score a b x := by
  have hn := norm_ne_zero_iff.mpr ha
  unfold step score
  rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
    real_inner_comm a (x - y), inner_sub_right, hy, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_08797_c2.main := by
  classical
  intro E _ _ _ m s k hs h hk
  have best (a : Fin s → E) (b : Fin s → Fin k → ℝ) (x : Fin k → E) (j : Fin k) :
      ∃ r : Fin s, ∀ i, score (a i) (b i j) (x j) ≤ score (a r) (b r j) (x j) := by
    obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ
      (fun i => score (a i) (b i j) (x j)) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    exact ⟨r, fun i => hr i (Finset.mem_univ _)⟩
  choose pick hp using best
  refine ⟨pick, ?_⟩
  intro A B X ha row chosen
  have opt (p : Equiv.Perm (Fin m)) (j : Fin k) (i : Fin s) :
      score (A (row p i)) (B (row p i) j) (X j) ≤
      score (A (row p (chosen p j))) (B (row p (chosen p j)) j) (X j) :=
    hp (A ∘ row p) (B ∘ row p) X j i
  refine ⟨opt, ?_⟩
  intro Y hy loss
  have bound (p : Equiv.Perm (Fin m)) (f : Fin k → Fin s) : loss p (chosen p) ≤ loss p f := by
    unfold loss
    apply Finset.sum_le_sum
    intro j _
    rw [loss_eq _ _ _ _ (ha _) (hy _ _), loss_eq _ _ _ _ (ha _) (hy _ _)]
    exact sub_le_sub_left (opt p j (f j)) _
  exact ⟨bound, Finset.sum_le_sum fun p _ => bound p _⟩
