import OMAReductions.R_arxiv_1809_10355_R1

-- Step arxiv-1809.10355.R1.H2: hypothesis H2 of reduction arxiv-1809.10355.R1
-- Credit: @CosmicCrusader23
-- Enumerate S with Finset.equivFin and assign each element block index val / n.

open scoped Classical

theorem OMA.solution : OMA.R_arxiv_1809_10355_R1.H2 := by
  intro α S n hn
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let g : α → ℕ := fun a => if h : a ∈ S then (e ⟨a, h⟩).val / n else 0
  have hcard (k : ℕ) :
      (S.filter (fun a => g a = k)).card =
        (Finset.Ico (k * n) (min ((k + 1) * n) S.card)).card := by
    refine Finset.card_bij
      (fun a ha => (e ⟨a, (Finset.mem_filter.mp ha).1⟩).val) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haS, hga⟩
      have hdiv : (e ⟨a, haS⟩).val / n = k := by simpa [g, haS] using hga
      have hlt : (e ⟨a, haS⟩).val < S.card := (e ⟨a, haS⟩).isLt
      rw [Finset.mem_Ico]
      constructor
      · have hle := Nat.div_mul_le_self (e ⟨a, haS⟩).val n
        rw [hdiv] at hle
        exact hle
      · refine lt_min ?_ hlt
        have h1 : (e ⟨a, haS⟩).val < ((e ⟨a, haS⟩).val / n + 1) * n := by
          have hmod := Nat.div_add_mod (e ⟨a, haS⟩).val n
          have hrm := Nat.mod_lt (e ⟨a, haS⟩).val hn
          nlinarith
        rw [hdiv] at h1
        exact h1
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ ∈ S := (Finset.mem_filter.mp ha₁).1
      have h2 : a₂ ∈ S := (Finset.mem_filter.mp ha₂).1
      have hfin : e ⟨a₁, h1⟩ = e ⟨a₂, h2⟩ := Fin.ext heq
      have hsub : (⟨a₁, h1⟩ : S) = ⟨a₂, h2⟩ := e.injective hfin
      exact congrArg Subtype.val hsub
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hm_lt : m < S.card := lt_of_lt_of_le hm.2 (min_le_right _ _)
      have hm_hi : m < (k + 1) * n := lt_of_lt_of_le hm.2 (min_le_left _ _)
      let x : S := e.symm ⟨m, hm_lt⟩
      refine ⟨x.1, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨x.2, ?_⟩
        have hex : e ⟨x.1, x.2⟩ = ⟨m, hm_lt⟩ := e.apply_symm_apply ⟨m, hm_lt⟩
        have hdiv : m / n = k := by
          have hlo : k ≤ m / n := (Nat.le_div_iff_mul_le hn).mpr hm.1
          have hlt : m / n < k + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hm_hi
          omega
        simp [g, x.2, hex, hdiv]
      · have hex : e ⟨x.1, x.2⟩ = ⟨m, hm_lt⟩ := e.apply_symm_apply ⟨m, hm_lt⟩
        simp [hex]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro k
    rw [hcard k, Nat.card_Ico]
    have hmin : min ((k + 1) * n) S.card ≤ (k + 1) * n := min_le_left _ _
    have hmul : (k + 1) * n = k * n + n := by ring
    omega
  · intro k hk
    rw [hcard k, Nat.card_Ico]
    have hle : (k + 1) * n ≤ S.card := by
      have hk1 : k + 1 ≤ S.card / n := hk
      calc
        (k + 1) * n ≤ (S.card / n) * n := Nat.mul_le_mul_right n hk1
        _ ≤ S.card := Nat.div_mul_le_self S.card n
    rw [min_eq_left hle]
    have hmul : (k + 1) * n = k * n + n := by ring
    omega
  · intro a ha
    simp only [g, dif_pos ha]
    exact Nat.div_le_div_right (le_of_lt (e ⟨a, ha⟩).isLt)
