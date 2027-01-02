import OMAReductions.R_oeis_a000041_R1_H2_R1_H1_R1
import Mathlib

/-! A convergent subsequence in the product of the finite column alphabets stabilizes on each finite set of coordinates. -/

open Filter Finset

theorem OMA.solution : OMA.R_oeis_a000041_R1_H2_R1_H1_R1.H3 := by
  intro b F hb
  let u : ℕ → (i : ℕ) → Fin (b i + 1) := fun M i =>
    ⟨min (F M i) (b i), Nat.lt_succ_of_le (min_le_right _ _)⟩
  obtain ⟨x, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq u
  refine ⟨fun i => (x i).val, ?_⟩
  intro n
  have ha : ∀ᶠ j in atTop, ∀ i ∈ range (n+1), u (φ j) i = x i := by
    apply (eventually_all_finset _).mpr
    intro i _
    have ho : {x i} ∈ nhds (x i) := mem_nhds_discrete.mpr rfl
    exact (tendsto_pi_nhds.mp hlim i) ho
  obtain ⟨j, hj, he⟩ := ((eventually_ge_atTop n).and ha).exists
  have hnj := hj.trans (hφ.id_le j)
  refine ⟨φ j, hnj, ?_⟩
  intro i hi
  have h := congrArg Fin.val (he i (mem_range.mpr (by omega)))
  change min (F (φ j) i) (b i) = (x i).val at h
  rwa [min_eq_left (hb _ _ (hi.trans hnj))] at h
