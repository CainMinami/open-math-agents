import OMAStatements.S_mo_145776_c2

open MeasureTheory Filter OMA.S_mo_145776_c2
namespace Patch
variable {n k : ℕ} {s : ℕ → Set (X n)}

lemma onPiece (hd : Pairwise (fun j l => Disjoint (s j) (s l)))
    (g : ℕ → H n) {j : ℕ} {x : X n} (hx : x ∈ s j) : paste s g x = g j x := by
  have h : ∃ l, x ∈ s l := ⟨j, hx⟩
  have e : h.choose = j := by
    by_contra ne
    exact Set.disjoint_left.mp (hd ne) h.choose_spec hx
  simp only [paste, dif_pos h, e]

lemma ofMatch (hs : ∀ j, MeasurableSet (s j))
    (hd : Pairwise (fun j l => Disjoint (s j) (s l)))
    (g : ℕ → H n) (y : H n) (hy : ∀ j, agree (s j) y (g j)) :
    MemLp (paste s g) 2 volume := by
  apply MemLp.ae_eq _ ((Lp.memLp y).indicator (MeasurableSet.iUnion hs))
  have h : ∀ᵐ x ∂volume, ∀ j, x ∈ s j → y x = g j x := ae_all_iff.mpr hy
  filter_upwards [h] with x hx
  by_cases he : x ∈ ⋃ j, s j
  · rw [Set.indicator_of_mem he]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
    exact (hx j hj).trans (onPiece hd g hj).symm
  · rw [Set.indicator_of_notMem he]
    simp only [paste, dif_neg (mt Set.mem_iUnion.mpr he)]

variable (B : H n →ₗ[ℝ] (Fin k → H n)) (u : Fin k → H n)

structure Cover where
  sets : ℕ → Set (X n)
  signals : ℕ → H n
  meas : ∀ j, MeasurableSet (sets j)
  sep : Pairwise (fun j l => Disjoint (sets j) (sets l))
  matchesAt : ∀ j i, agree (sets j) (u i) (B (signals j) i)
  covers : ∀ t, MeasurableSet t → ∀ f, (∀ i, agree t (u i) (B f i)) →
    ∀ᵐ x ∂volume, x ∈ t → x ∈ ⋃ j, sets j

noncomputable def cover : Cover B u := by
  apply Classical.choice
  classical
  let S : Set (Set (X n)) := {t | MeasurableSet t ∧ ∃ f, ∀ i, agree t (u i) (B f i)}
  have emp : ∅ ∈ S := ⟨MeasurableSet.empty, 0, fun i => by simp [agree]⟩
  obtain ⟨D, sub, cnt, full⟩ := Measure.exists_ae_subset_biUnion_countable
    (volume : Measure (X n)) (C := S) (fun _ h => h.1)
  obtain ⟨r, hr⟩ := (cnt.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  have good (j : ℕ) : r j ∈ S := by
    have h : r j ∈ insert ∅ D := hr.symm ▸ Set.mem_range_self j
    rcases Set.mem_insert_iff.mp h with e | hd
    · exact e.symm ▸ emp
    · exact sub hd
  choose f hf using fun j => (good j).2
  refine ⟨⟨disjointed r, f, MeasurableSet.disjointed (fun j => (good j).1),
    disjoint_disjointed r, ?_, ?_⟩⟩
  · intro j i
    filter_upwards [hf j i] with x hx using fun h => hx (disjointed_subset r j h)
  · intro t ht g hg
    rw [iUnion_disjointed, ← Set.sUnion_range, ← hr]
    filter_upwards [full t ⟨ht, g, hg⟩] with x hx
    exact fun h => Set.sUnion_mono (Set.subset_insert _ _) (hx h)

end Patch

open Patch

theorem OMA.solution : type_of% @OMA.S_mo_145776_c2.main := by
  intro n k _ _ A
  constructor
  · rintro ⟨B, C, loc, fac⟩
    refine ⟨B, ?_, ?_⟩
    · intro f g s hs h
      rw [← fac f, ← fac g]
      exact loc _ _ _ hs h
    · intro s f hs hd h
      let u : Fin k → H n := fun i => (h i).toLp _
      apply ofMatch hs hd _ (C u)
      intro j
      rw [← fac]
      apply loc _ _ _ (hs j)
      intro i
      filter_upwards [(h i).coeFn_toLp] with x hx
      exact fun hj => hx.trans (onPiece hd _ hj)
  rintro ⟨B, compat, stable⟩
  let d := cover B
  have ok (u : Fin k → H n) :
      MemLp (paste (d u).sets (fun j => A ((d u).signals j))) 2 volume := by
    apply stable _ _ (d u).meas (d u).sep
    intro i
    exact ofMatch (d u).meas (d u).sep _ (u i) (fun j => (d u).matchesAt j i)
  let C : (Fin k → H n) → H n := fun u => (ok u).toLp _
  have realizes (u : Fin k → H n) (t : Set (X n)) (ht : MeasurableSet t)
      (f : H n) (h : ∀ i, agree t (u i) (B f i)) : agree t (C u) (A f) := by
    have each (j : ℕ) : agree (t ∩ (d u).sets j) (A ((d u).signals j)) (A f) := by
      apply compat _ _ _ (ht.inter ((d u).meas j))
      intro i
      filter_upwards [(d u).matchesAt j i, h i] with x he hg
      exact fun hx => (he hx.2).symm.trans (hg hx.1)
    have allj : ∀ᵐ x ∂volume, ∀ j, x ∈ t ∩ (d u).sets j →
        A ((d u).signals j) x = A f x := ae_all_iff.mpr each
    filter_upwards [(ok u).coeFn_toLp, (d u).covers t ht f h, allj] with x hx hc he
    intro hxt
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hc hxt)
    exact hx.trans ((onPiece (d u).sep _ hj).trans (he j ⟨hxt, hj⟩))
  have supported (u v : Fin k → H n) (t : Set (X n)) (ht : MeasurableSet t)
      (h : ∀ i, agree t (u i) (v i)) :
      ∀ᵐ x ∂volume, x ∈ t → C u x ≠ 0 → C u x = C v x := by
    have each (j : ℕ) : agree (t ∩ (d u).sets j) (C v) (A ((d u).signals j)) := by
      apply realizes _ _ (ht.inter ((d u).meas j))
      intro i
      filter_upwards [h i, (d u).matchesAt j i] with x he hg
      exact fun hx => (he hx.1).symm.trans (hg hx.2)
    have allj : ∀ᵐ x ∂volume, ∀ j, x ∈ t ∩ (d u).sets j →
        C v x = A ((d u).signals j) x := ae_all_iff.mpr each
    filter_upwards [(ok u).coeFn_toLp, allj] with x hx he
    intro hxt hn
    by_cases hh : ∃ j, x ∈ (d u).sets j
    · obtain ⟨j, hj⟩ := hh
      exact hx.trans ((onPiece (d u).sep _ hj).trans (he j ⟨hxt, hj⟩).symm)
    · exact (hn (hx.trans (by simp only [paste, dif_neg hh]))).elim
  refine ⟨B, C, ?_, ?_⟩
  · intro u v t ht h
    have rev (i : Fin k) : agree t (v i) (u i) := by
      filter_upwards [h i] with x hx using fun hxt => (hx hxt).symm
    filter_upwards [supported u v t ht h, supported v u t ht rev] with x hu hv
    intro hx
    by_cases hz : C u x = 0
    · by_cases hw : C v x = 0
      · exact hz.trans hw.symm
      · exact (hv hx hw).symm
    · exact hu hx hz
  · intro f
    apply Lp.ext
    filter_upwards [realizes (B f) Set.univ MeasurableSet.univ f
      (fun i => by simp [agree])] with x hx using hx (Set.mem_univ x)
