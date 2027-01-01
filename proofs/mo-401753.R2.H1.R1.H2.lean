import OMAReductions.R_mo_401753_R2_H1_R1

-- Credit: @charlesbreeze with Gemini Neon (student proof draft), GPT-6 (review).
-- Parent: @qixingyiguan
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424600
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a827a2a289013ca1ec477ca2e922dd8bb007c84a/reductions/mo-401753.R2.H1.R1.lean

/-!
Proof of `OMA.R_mo_401753_R2_H1_R1.H2` via infinite pigeonhole / diagonalization
on indicator functions `ℕ → Bool`.

Credits:
- Original problem: Sudharsan Rajendiran (https://mathoverflow.net/questions/401753)
- Proof idea & reduction: @qixingyiguan (#424600), @MonMothma1ABY (R2)
-/

theorem OMA.solution : OMA.R_mo_401753_R2_H1_R1.H2 := by
  classical
  intro A hA
  -- Infinite pigeonhole: splitting an infinite set of indices by `m ∈ A n`
  -- leaves at least one infinite half.
  have hsplit : ∀ (J : Set ℕ) (m : ℕ), J.Infinite →
      {n ∈ J | m ∈ A n}.Infinite ∨ {n ∈ J | m ∉ A n}.Infinite := by
    intro J m hJ
    by_contra h
    have h1 : {n ∈ J | m ∈ A n}.Finite := by
      by_contra h1'
      exact h (Or.inl h1')
    have h2 : {n ∈ J | m ∉ A n}.Finite := by
      by_contra h2'
      exact h (Or.inr h2')
    apply hJ
    have hU : J = {n ∈ J | m ∈ A n} ∪ {n ∈ J | m ∉ A n} := by
      ext n
      by_cases hm : m ∈ A n <;> simp [hm]
    rw [hU]
    exact h1.union h2

  -- Nested sequence of infinite index sets `I m` stabilizing indicators up to `m - 1`.
  let step : ℕ → Set ℕ → Set ℕ := fun m J =>
    if {n ∈ J | m ∈ A n}.Infinite then {n ∈ J | m ∈ A n} else {n ∈ J | m ∉ A n}
  let I : ℕ → Set ℕ := Nat.rec Set.univ step
  let f : ℕ → Bool := fun m => decide ({n ∈ I m | m ∈ A n}.Infinite)

  have hI_inf : ∀ m, (I m).Infinite := by
    intro m
    induction m with
    | zero => exact Set.infinite_univ
    | succ m ih =>
      change (step m (I m)).Infinite
      dsimp only [step]
      split_ifs with h
      · exact h
      · exact (hsplit (I m) m ih).resolve_left h

  have hI_step_sub : ∀ m, I (m + 1) ⊆ I m := by
    intro m n hn
    change n ∈ step m (I m) at hn
    dsimp only [step] at hn
    split_ifs at hn <;> exact hn.1

  have hI_anti : ∀ {m₁ m₂}, m₁ ≤ m₂ → I m₂ ⊆ I m₁ := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hI_step_sub k).trans ih

  have hI_mem : ∀ m n, n ∈ I (m + 1) → (m ∈ A n ↔ f m = true) := by
    intro m n hn
    change n ∈ step m (I m) at hn
    dsimp only [step, f] at hn ⊢
    split_ifs at hn with h
    · simp [hn.2, h]
    · simp [hn.2, h]

  -- Any infinite subset of `ℕ` contains elements arbitrarily large.
  have hJ_ge : ∀ (J : Set ℕ), J.Infinite → ∀ k, ∃ n ∈ J, k ≤ n := by
    intro J hJ k
    by_contra h
    apply hJ
    refine (Finset.range k).finite_toSet.subset fun n hn => ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    exact h ⟨n, hn, Nat.le_of_not_lt hlt⟩

  refine ⟨{m | f m = true}, ?_, ?_⟩
  · -- `S` is infinite: otherwise `F.card + 1` contradicts the uniform density bound.
    intro hS_fin
    let F := hS_fin.toFinset
    obtain ⟨b, hb⟩ := hA (F.card + 1)
    obtain ⟨n, hnI, hnk⟩ := hJ_ge (I (b + 1)) (hI_inf (b + 1)) (F.card + 1)
    have hsub : (A n).filter (· ≤ b) ⊆ F := by
      intro m hm
      rw [Finset.mem_filter] at hm
      rw [Set.Finite.mem_toFinset]
      exact (hI_mem m n (hI_anti (Nat.add_le_add_right hm.2 1) hnI)).mp hm.1
    have hcard1 : F.card + 1 ≤ ((A n).filter (· ≤ b)).card := hb n hnk
    have hcard2 : ((A n).filter (· ≤ b)).card ≤ F.card := Finset.card_le_card hsub
    omega
  · -- Every finite subset `T ⊆ S` lies in `A n` for any `n ∈ I (T.sup id + 1)`.
    intro T hT
    let b := T.sup id
    obtain ⟨n, hnI, _⟩ := hJ_ge (I (b + 1)) (hI_inf (b + 1)) 0
    refine ⟨n, fun m hm => ?_⟩
    have hmb : m ≤ b := Finset.le_sup (f := id) hm
    have hfm : f m = true := hT (Finset.mem_coe.mpr hm)
    exact (hI_mem m n (hI_anti (Nat.add_le_add_right hmb 1) hnI)).mpr hfm
