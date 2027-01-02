import OMAStatements.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem_c2

open OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem_c2
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem_c2.main := by
  classical
  intro k hk
  have card_bound {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range N)
      (hfree : APFree k A) : A.card ≤ r k N := by
    unfold r
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hfree⟩)
  have ext_bound {N b : ℕ}
      (h : ∀ A : Finset ℕ, A ⊆ Finset.range N → APFree k A → A.card ≤ b) :
      r k N ≤ b := by
    unfold r
    apply Finset.sup_le
    intro A hA
    obtain ⟨hsub, hfree⟩ := Finset.mem_filter.mp hA
    exact h A (Finset.mem_powerset.mp hsub) hfree
  have hadd (m n : ℕ) : r k (m + n) ≤ r k m + r k n := by
    apply ext_bound
    intro A hA hfree
    let B := A.filter (fun x => x < m)
    let C := A.filter (fun x => ¬ x < m)
    let D := C.image (fun x => x - m)
    have hB : B ⊆ Finset.range m := fun x hx =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have hBfree : APFree k B := by
      intro a d hd h
      exact hfree a d hd fun i hi => (Finset.mem_filter.mp (h i hi)).1
    have hD : D ⊆ Finset.range n := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyA, hym⟩ := Finset.mem_filter.mp hy
      have hylt := Finset.mem_range.mp (hA hyA)
      exact Finset.mem_range.mpr (by omega)
    have hDfree : APFree k D := by
      intro a d hd h
      apply hfree (m + a) d hd
      intro i hi
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (h i hi)
      obtain ⟨hyA, hym⟩ := Finset.mem_filter.mp hy
      change y - m = a + i * d at heq
      have hy' : m + a + i * d = y := by omega
      rwa [hy']
    have hcard : D.card = C.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      have hxm : ¬ x < m := (Finset.mem_filter.mp (show x ∈ C from hx)).2
      have hym : ¬ y < m := (Finset.mem_filter.mp (show y ∈ C from hy)).2
      change x - m = y - m at hxy
      omega
    calc
      A.card = B.card + C.card :=
        (Finset.card_filter_add_card_filter_not (s := A) (fun x => x < m)).symm
      _ = B.card + D.card := by rw [hcard]
      _ ≤ r k m + r k n := Nat.add_le_add (card_bound hB hBfree) (card_bound hD hDfree)
  have hkk : r k k = k - 1 := by
    apply le_antisymm
    · apply ext_bound
      intro A hA hfree
      by_contra! hc
      have heq : A = Finset.range k :=
        Finset.eq_of_subset_of_card_le hA (by rw [Finset.card_range]; omega)
      apply hfree 0 1 (by decide)
      intro i hi
      simpa [heq] using hi
    · rw [← Finset.card_range (k - 1)]
      apply card_bound
      · intro x hx
        have hx' := Finset.mem_range.mp hx
        exact Finset.mem_range.mpr (by omega)
      · intro a d hd h
        have hlast := Finset.mem_range.mp (h (k - 1) (by omega))
        have hmul := Nat.le_mul_of_pos_right (k - 1) hd
        omega
  refine ⟨hadd, hkk, ?_⟩
  let u : ℕ → ℝ := fun n => r k n
  have hu : Subadditive u := by
    intro m n
    dsimp [u]
    exact_mod_cast hadd m n
  have hn (n : ℕ) : 0 ≤ u n / n := by
    dsimp [u]
    positivity
  have hbdd : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hn n
  have hlim := hu.tendsto_lim hbdd
  refine ⟨hu.lim, ge_of_tendsto hlim (Filter.Eventually.of_forall hn), ?_, hlim⟩
  have hupper := hu.lim_le_div hbdd (n := k) (by omega)
  simpa [u, hkk, Nat.cast_sub (show 1 ≤ k by omega)] using hupper
