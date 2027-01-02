import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R5
import Mathlib

/-
# Proof of H1 (Twin-pair symmetry theorem for the 1/3-2/3 conjecture)

If a finite partial order `(Fin n, R)` contains two distinct incomparable elements `x` and `y`
with identical strict lower and upper sets, then post-composing linear extensions by
`Equiv.swap x y` defines a bijection between `{σ ∈ E | σ x < σ y}` and `{σ ∈ E | σ y < σ x}`.
Hence `2 * |{σ ∈ E | σ x < σ y}| = |E|`, giving `|E| <= 3 * k <= 2 * |E|`.
-/

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R5.H1 := by
  intro n R _ _ _ _ htwin
  rcases htwin with ⟨x, y, hne, hxy, hyx, hsame⟩
  let E : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => ∀ a b : Fin n, R a b → (σ a).val ≤ (σ b).val)
  let A : Finset (Equiv.Perm (Fin n)) := E.filter (fun σ => (σ x).val < (σ y).val)
  let B : Finset (Equiv.Perm (Fin n)) := E.filter (fun σ => (σ y).val < (σ x).val)
  let sw : Equiv.Perm (Fin n) := Equiv.swap x y
  have hsw_x : sw x = y := Equiv.swap_apply_left x y
  have hsw_y : sw y = x := Equiv.swap_apply_right x y
  have hsw_other : ∀ z : Fin n, z ≠ x → z ≠ y → sw z = z :=
    fun z hzx hzy => Equiv.swap_apply_of_ne_of_ne hzx hzy
  have hsw_mem : ∀ σ ∈ E, sw.trans σ ∈ E := by
    intro σ hσ
    have hmono := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    change (σ (sw a)).val ≤ (σ (sw b)).val
    by_cases hax : a = x
    · rw [hax, hsw_x]
      by_cases hbx : b = x
      · rw [hbx, hsw_x]
      · by_cases hby : b = y
        · exact (hxy (hax ▸ hby ▸ hab)).elim
        · rw [hsw_other b hbx hby]
          exact hmono y b ((hsame b hbx hby).2.mp (hax ▸ hab))
    · by_cases hay : a = y
      · rw [hay, hsw_y]
        by_cases hbx : b = x
        · exact (hyx (hay ▸ hbx ▸ hab)).elim
        · by_cases hby : b = y
          · rw [hby, hsw_y]
          · rw [hsw_other b hbx hby]
            exact hmono x b ((hsame b hbx hby).2.mpr (hay ▸ hab))
      · rw [hsw_other a hax hay]
        by_cases hbx : b = x
        · rw [hbx, hsw_x]
          exact hmono a y ((hsame a hax hay).1.mp (hbx ▸ hab))
        · by_cases hby : b = y
          · rw [hby, hsw_y]
            exact hmono a x ((hsame a hax hay).1.mpr (hby ▸ hab))
          · rw [hsw_other b hbx hby]
            exact hmono a b hab
  have hAB_card : A.card = B.card := by
    refine Finset.card_bij (fun σ _ => sw.trans σ) ?_ ?_ ?_
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσE, hlt⟩
      refine Finset.mem_filter.mpr ⟨hsw_mem σ hσE, ?_⟩
      change (σ (sw y)).val < (σ (sw x)).val
      rw [hsw_x, hsw_y]
      exact hlt
    · intro σ1 _ σ2 _ heq
      ext z
      have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => τ (sw z)) heq
      have h2 : σ1 z = σ2 z := by simpa [sw] using h1
      exact congrArg Fin.val h2
    · intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτE, hlt⟩
      refine ⟨sw.trans τ, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hsw_mem τ hτE, ?_⟩
        change (τ (sw x)).val < (τ (sw y)).val
        rw [hsw_x, hsw_y]
        exact hlt
      · ext z
        simp [sw]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    omega
  have hunion : A ∪ B = E := by
    ext σ
    simp only [Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro (⟨hσ, _⟩ | ⟨hσ, _⟩) <;> exact hσ
    · intro hσ
      have hne' : (σ x).val ≠ (σ y).val := fun h => hne (σ.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨hσ, hlt⟩
      · exact Or.inr ⟨hσ, hgt⟩
  have hsum : A.card + B.card = E.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨x, y, ?_, ?_⟩
  · change E.card ≤ 3 * A.card; omega
  · change 3 * A.card ≤ 2 * E.card; omega
