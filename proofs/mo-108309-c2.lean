import OMAStatements.S_mo_108309_c2
open OMA.S_mo_108309_c2

private theorem moveIn (K : ℝ → ℝ → ℝ) (hi : inward K)
    (hc : ∀ u v a : ℝ, 0 ≤ u → a ≤ v →
      ContinuousOn (fun t => K (u+t) (v-t)) (Set.Icc 0 a))
    (u v a : ℝ) (hu : 0 ≤ u) (ha : 0 < a) (hv : u + a ≤ v - a) :
    K u v ≤ K (u+a) (v-a) := by
  by_contra! h
  let ε := (K u v - K (u+a) (v-a)) / (2*a)
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have heq : ε * (2*a) = K u v - K (u+a) (v-a) :=
    div_mul_cancel₀ _ (by positivity)
  let g := fun t : ℝ => K (u+t) (v-t) + ε*t
  have cg : ContinuousOn g (Set.Icc 0 a) :=
    (hc u v a hu (by linarith)).add (continuousOn_const.mul continuousOn_id)
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha.le) cg
  have ht0 := ht.1
  have hta : t < a := by
    apply lt_of_le_of_ne ht.2
    rintro rfl
    have hh : g 0 ≤ g t := hm (Set.left_mem_Icc.mpr ha.le)
    simp [g] at hh
    linarith
  obtain ⟨s, hs, hst, hk⟩ := hi (u+t) (v-t) (by linarith) (by linarith)
    ε (a-t) he (by linarith)
  have hh : g (t+s) ≤ g t := hm ⟨by linarith, by linarith⟩
  dsimp [g] at hh
  rw [← add_assoc, ← sub_sub] at hh
  linarith

private theorem characterize (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (w : ℕ → ℕ → ℝ) (hw : ∀ m i j, i + j = m → w m i = w m j) :
    sums w f ↔ criterion w f := by
  unfold sums
  simp only [mul_sub, Finset.sum_sub_distrib, sub_nonneg]
  change (∀ m : ℕ, 0 < m → ∀ x a b : ℝ, 0 ≤ x → 0 < a → 0 < b →
    kernel w f m x (x+a+b) ≤ kernel w f m (x+a) (x+b)) ↔ _
  constructor
  · intro H m hm u v hu huv ε δ he hd
    let s := min δ (v-u) / 2
    have hs : 0 < s := half_pos (lt_min hd (sub_pos.mpr huv))
    have h₁ : s < δ := by unfold s; linarith [min_le_left δ (v-u)]
    have h₂ : s < v-u := by unfold s; linarith [min_le_right δ (v-u)]
    refine ⟨s, hs, h₁, ?_⟩
    have hh := H m hm u s (v-u-s) hu hs (by linarith)
    rw [show u+s+(v-u-s) = v by ring, show u+(v-u-s) = v-s by ring] at hh
    exact lt_of_lt_of_le (sub_lt_self _ (mul_pos he hs)) hh
  intro H m hm x a b hx ha hb
  have symmK (u v : ℝ) : kernel w f m u v = kernel w f m v u := by
    unfold kernel
    apply Finset.sum_bij (fun p _ => p.swap)
    · intro p hp
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      exact (Nat.add_comm _ _).trans hp
    · intro p _ q _ he
      exact Prod.swap_injective he
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      exact (Nat.add_comm _ _).trans hp
    · intro p hp
      rw [hw m p.1 p.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)]
      simp [mul_comm]
  have hc (u v r : ℝ) (hu : 0 ≤ u) (hr : r ≤ v) :
      ContinuousOn (fun t => kernel w f m (u+t) (v-t)) (Set.Icc 0 r) := by
    unfold kernel
    apply continuousOn_finsetSum
    intro p _
    apply continuousOn_const.mul
    apply ContinuousOn.mul
    · apply hf.comp (f := fun t => u+t+p.1) (by fun_prop)
      intro t ht
      exact add_nonneg (add_nonneg hu ht.1) (Nat.cast_nonneg _)
    · apply hf.comp (f := fun t => v-t+p.2) (by fun_prop)
      intro t ht
      exact add_nonneg (sub_nonneg.mpr (ht.2.trans hr)) (Nat.cast_nonneg _)
  rcases le_total a b with hab | hab
  · have hh := moveIn _ (H m hm) hc x (x+a+b) a hx ha (by linarith)
    rwa [show x+a+b-a = x+b by ring] at hh
  · rw [symmK (x+a) (x+b)]
    have hh := moveIn _ (H m hm) hc x (x+a+b) b hx hb (by linarith)
    rwa [show x+a+b-b = x+a by ring] at hh

theorem OMA.solution : type_of% @OMA.S_mo_108309_c2.main := by
  intro f hf _
  refine ⟨characterize f hf _ (by intros; rfl), characterize f hf _ ?_⟩
  intro m i j hij
  subst m
  simpa using (Nat.choose_symm (show i ≤ i+j by omega)).symm
