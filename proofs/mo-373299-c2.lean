import OMAStatements.S_mo_373299_c2

namespace OMA.S_mo_373299_c2

private lemma infected_succ {V : Type} [Fintype V] [DecidableEq V] (M : ℕ → V → V) (v0 : V)
    (k : ℕ) (v : V) :
    v ∈ infected M v0 (k + 1) ↔ v ∈ infected M v0 k ∨ M k v ∈ infected M v0 k := by
  simp [infected]

private lemma infected_mono {V : Type} [Fintype V] [DecidableEq V] (M : ℕ → V → V) (v0 : V)
    (k l : ℕ) (hkl : k ≤ l) : infected M v0 k ⊆ infected M v0 l := by
  induction hkl with
  | refl => exact le_rfl
  | step _ ih =>
    intro v hv
    rw [infected_succ]
    exact Or.inl (ih hv)

private lemma v0_mem {V : Type} [Fintype V] [DecidableEq V] (M : ℕ → V → V) (v0 : V) (k : ℕ) :
    v0 ∈ infected M v0 k :=
  infected_mono M v0 0 k (Nat.zero_le k) (by simp [infected])

private lemma upper (n : ℕ) (hn : 2 ≤ n) (v0 : Fin (2 * n)) (M : ℕ → Fin (2 * n) → Fin (2 * n))
    (T : ℕ) (hV : Valid M T) (hF : FinishesAt M v0 T) : T ≤ 2 * n - 2 := by
  by_contra hT
  push Not at hT
  obtain ⟨hpm, hdisj⟩ := hV
  obtain ⟨-, hfirst⟩ := hF
  obtain ⟨i, rfl⟩ : ∃ i, T = i + 2 := ⟨T - 2, by omega⟩
  -- the infected set after i + 1 steps is not everything
  have hne := hfirst (i + 1) (by omega)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ infected M v0 (i + 1) := by
    by_contra h
    push Not at h
    exact hne (Finset.eq_univ_iff_forall.mpr h)
  -- the partners of v0 in steps 0, ..., i are distinct and infected after i + 1 steps
  set S := (Finset.range (i + 1)).image (fun s => M s v0) with hS
  have hSinj : Set.InjOn (fun s => M s v0) ↑(Finset.range (i + 1)) := by
    intro s hs t ht hst
    simp only [Finset.coe_range, Set.mem_Iio] at hs ht
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact hdisj s t h (by omega) v0 hst
    · exact hdisj t s h (by omega) v0 hst.symm
  have hScard : S.card = i + 1 := by
    rw [hS, Finset.card_image_of_injOn hSinj, Finset.card_range]
  have hSsub : insert v0 S ⊆ infected M v0 (i + 1) := by
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact v0_mem _ _ _
    · rw [hS, Finset.mem_image] at hv
      obtain ⟨s, hs, rfl⟩ := hv
      rw [Finset.mem_range] at hs
      have h1 : M s v0 ∈ infected M v0 (s + 1) := by
        rw [infected_succ]
        right
        rw [((hpm s (by omega)) v0).1]
        exact v0_mem M v0 s
      exact infected_mono M v0 (s + 1) (i + 1) (by omega) h1
  have hv0S : v0 ∉ S := by
    rw [hS, Finset.mem_image]
    rintro ⟨s, hs, hs'⟩
    rw [Finset.mem_range] at hs
    exact ((hpm s (by omega)) v0).2 hs'
  have hbig : i + 2 ≤ (infected M v0 (i + 1)).card := by
    have := Finset.card_le_card hSsub
    rw [Finset.card_insert_of_notMem hv0S, hScard] at this
    exact this
  -- the partner x of w at step i
  set x := M i w with hx
  have hxw : x ≠ w := ((hpm i (by omega)) w).2
  have hxin : x ∈ infected M v0 (i + 1) := by
    by_contra hxout
    have hsub : infected M v0 (i + 1) ⊆ (Finset.univ \ {w, x}) := by
      intro v hv
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (rfl | rfl)
      · exact hw hv
      · exact hxout hv
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hxw.symm] at hc
    omega
  rw [infected_succ] at hw hxin
  push Not at hw
  rcases hxin with h | h
  · exact hw.2 h
  · rw [hx, ((hpm i (by omega)) w).1] at h
    exact hw.1 h

private lemma card_ge (n : ℕ) (v0 : Fin (2 * n)) (M : ℕ → Fin (2 * n) → Fin (2 * n))
    (T : ℕ) (hV : Valid M T) (k : ℕ) (hk : k ≤ T) : k + 1 ≤ (infected M v0 k).card := by
  obtain ⟨hpm, hdisj⟩ := hV
  set S := (Finset.range k).image (fun s => M s v0) with hS
  have hSinj : Set.InjOn (fun s => M s v0) ↑(Finset.range k) := by
    intro s hs t ht hst
    simp only [Finset.coe_range, Set.mem_Iio] at hs ht
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact hdisj s t h (by omega) v0 hst
    · exact hdisj t s h (by omega) v0 hst.symm
  have hScard : S.card = k := by
    rw [hS, Finset.card_image_of_injOn hSinj, Finset.card_range]
  have hSsub : insert v0 S ⊆ infected M v0 k := by
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact v0_mem _ _ _
    · rw [hS, Finset.mem_image] at hv
      obtain ⟨s, hs, rfl⟩ := hv
      rw [Finset.mem_range] at hs
      have h1 : M s v0 ∈ infected M v0 (s + 1) := by
        rw [infected_succ]
        right
        rw [((hpm s (by omega)) v0).1]
        exact v0_mem M v0 s
      exact infected_mono M v0 (s + 1) k (by omega) h1
  have hv0S : v0 ∉ S := by
    rw [hS, Finset.mem_image]
    rintro ⟨s, hs, hs'⟩
    rw [Finset.mem_range] at hs
    exact ((hpm s (by omega)) v0).2 hs'
  have := Finset.card_le_card hSsub
  rw [Finset.card_insert_of_notMem hv0S, hScard] at this
  exact this

private lemma upper3 (n : ℕ) (hn : 3 ≤ n) (v0 : Fin (2 * n)) (M : ℕ → Fin (2 * n) → Fin (2 * n))
    (T : ℕ) (hV : Valid M T) (hF : FinishesAt M v0 T) : T ≤ 2 * n - 3 := by
  by_contra hT
  push Not at hT
  obtain ⟨i, rfl⟩ : ∃ i, T = i + 3 := ⟨T - 3, by omega⟩
  have hbig := card_ge n v0 M (i + 3) hV (i + 1) (by omega)
  obtain ⟨hpm, hdisj⟩ := hV
  obtain ⟨-, hfirst⟩ := hF
  have hne := hfirst (i + 2) (by omega)
  obtain ⟨a, ha⟩ : ∃ a, a ∉ infected M v0 (i + 2) := by
    by_contra h
    push Not at h
    exact hne (Finset.eq_univ_iff_forall.mpr h)
  have pm1 := hpm (i + 1) (by omega)
  have pm0 := hpm i (by omega)
  set b := M (i + 1) a with hb
  set c := M i a with hc
  set d := M i b with hd
  rw [infected_succ] at ha
  push Not at ha
  obtain ⟨ha1, hb1⟩ := ha
  have ha1' := ha1
  have hb1' := hb1
  rw [infected_succ] at ha1' hb1'
  push Not at ha1' hb1'
  have hc1 : c ∉ infected M v0 (i + 1) := by
    rw [infected_succ]
    push Not
    exact ⟨ha1'.2, by rw [hc, (pm0 a).1]; exact ha1'.1⟩
  have hd1 : d ∉ infected M v0 (i + 1) := by
    rw [infected_succ]
    push Not
    exact ⟨hb1'.2, by rw [hd, (pm0 b).1]; exact hb1'.1⟩
  have hab : a ≠ b := fun h => (pm1 a).2 h.symm
  have hac : a ≠ c := fun h => (pm0 a).2 h.symm
  have hbd : b ≠ d := fun h => (pm0 b).2 h.symm
  have hbc : b ≠ c := fun h => hdisj i (i + 1) (by omega) (by omega) a h.symm
  have had : a ≠ d := by
    intro h
    apply hdisj i (i + 1) (by omega) (by omega) a
    rw [← hb, h, hd, (pm0 b).1]
  have hcd : c ≠ d := by
    intro h
    apply hab
    rw [← (pm0 a).1, ← (pm0 b).1]
    exact congrArg (M i) h
  have hsub : infected M v0 (i + 1) ⊆ Finset.univ \ {a, b, c, d} := by
    intro v hv
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact ha1 hv
    · exact hb1 hv
    · exact hc1 hv
    · exact hd1 hv
  have h4 : ({a, b, c, d} : Finset (Fin (2 * n))).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h4] at hc
  omega

private instance decPM {V : Type} [Fintype V] [DecidableEq V] (m : V → V) : Decidable (IsPM m) := by
  unfold IsPM; infer_instance

private def M4 (t : ℕ) : Fin 4 → Fin 4 :=
  if t = 0 then ![1, 0, 3, 2] else if t = 1 then ![2, 3, 0, 1] else id

private lemma valid4 : Valid M4 2 := by
  refine ⟨?_, ?_⟩
  · intro t ht
    interval_cases t <;> decide
  · intro s t hst ht v
    interval_cases t <;> interval_cases s <;> revert v <;> decide

private lemma fin4 : FinishesAt M4 0 2 := by
  refine ⟨by decide, ?_⟩
  intro k hk
  interval_cases k <;> decide

private def tbl8 : Fin 5 → Fin 8 → Fin 8 :=
  ![![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 4, 0, 6, 1, 7, 3, 5],
    ![4, 2, 1, 7, 0, 6, 5, 3],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![3, 5, 6, 0, 7, 1, 2, 4]]

private def M8 (t : ℕ) : Fin 8 → Fin 8 := if h : t < 5 then tbl8 ⟨t, h⟩ else id

private lemma valid8 : Valid M8 5 := by
  refine ⟨?_, ?_⟩
  · intro t ht
    interval_cases t <;> decide
  · intro s t hst ht v
    interval_cases t <;> interval_cases s <;> revert v <;> decide

private lemma fin8 : FinishesAt M8 0 5 := by
  refine ⟨by decide, ?_⟩
  intro k hk
  interval_cases k <;> decide

/-- The six matchings of the 10-vertex process. -/
private def tbl : Fin 6 → Fin 10 → Fin 10 :=
  ![![1, 0, 3, 2, 5, 4, 7, 6, 9, 8],
    ![2, 4, 0, 5, 1, 3, 8, 9, 6, 7],
    ![4, 2, 1, 6, 0, 9, 3, 8, 7, 5],
    ![3, 7, 4, 0, 2, 8, 9, 1, 5, 6],
    ![7, 3, 8, 1, 9, 6, 5, 0, 2, 4],
    ![5, 6, 7, 9, 8, 0, 1, 2, 4, 3]]

private def M10 (t : ℕ) : Fin 10 → Fin 10 := if h : t < 6 then tbl ⟨t, h⟩ else id

private lemma valid10 : Valid M10 6 := by
  refine ⟨?_, ?_⟩
  · intro t ht
    interval_cases t <;> decide
  · intro s t hst ht v
    interval_cases t <;> interval_cases s <;> revert v <;> decide

private lemma fin10 : FinishesAt M10 0 6 := by
  refine ⟨by decide, ?_⟩
  intro k hk
  interval_cases k <;> decide

end OMA.S_mo_373299_c2

open OMA.S_mo_373299_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_373299_c2.main :=
  ⟨upper, upper3, ⟨M4, valid4, fin4⟩, ⟨M8, valid8, fin8⟩, ⟨M10, valid10, fin10⟩⟩
