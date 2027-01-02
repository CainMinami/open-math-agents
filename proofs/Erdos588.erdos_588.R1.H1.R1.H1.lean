import OMAReductions.R_Erdos588_erdos_588_R1_H1_R1
import Mathlib

-- Step Erdos588.erdos_588.R1.H1.R1.H1: hypothesis H1 of reduction Erdos588.erdos_588.R1.H1.R1
-- Credit: @MykhailoDmytriakha
-- Adapted from proofs/Erdos101.erdos_101.R2.H1.R3.H1.lean (Apache-2.0; added in commit c7d1350eb9); the first merged
-- version shared about 88% of its long lines with that file. Changes: four-point lines become
-- k-point lines (k ≥ 4); the third point on a line is found from k ≥ 4 > 2.

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos588_erdos_588_R1_H1_R1.H1 := by
  refine fun k hk δ hδ => ⟨δ, hδ, 0, fun S _ _ hL => ?_⟩
  let ℓ (e : S × S × S) := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
  have h : ∀ L : linesWithPointsFor k (S : Set ℝ²), ∃ e : S × S × S,
      e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ ℓ e = L ∧ (e.2.2 : ℝ²) ∈ ℓ e := by
    rintro ⟨_, ⟨p, hp, q, hq, hpq, rfl⟩, h4⟩
    obtain ⟨z, ⟨hzL, hzS⟩, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (s := {p, q}) (t := (line[ℝ, p, q] : Set ℝ²) ∩ S) (by rw [h4, Set.ncard_pair hpq]; omega)
    exact ⟨(⟨p, hp⟩, ⟨q, hq⟩, ⟨z, hzS⟩), by simp_all [ℓ, eq_comm]⟩
  choose g n1 n2 n3 hl hz using h
  have hc : (ℓ ∘ g).Injective := (funext hl : ℓ ∘ g = _) ▸ Subtype.val_injective
  let T := (Set.range g).toFinite.toFinset
  have hT : ∀ e ∈ T, (e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      ℓ e ∈ linesWithPointsFor k (S : Set ℝ²)) ∧ (e.2.2 : ℝ²) ∈ ℓ e := by
    intro e he
    obtain ⟨L, rfl⟩ := (Set.Finite.mem_toFinset _).1 he
    exact ⟨⟨n1 L, n2 L, n3 L, (hl L).symm ▸ L.2⟩, hz L⟩
  have hI : Set.InjOn ℓ T := by simpa [T] using hc.injOn_range
  have key : ∀ u v : S × S × S → S,
      (∀ e ∈ T, u e ≠ v e ∧ (u e : ℝ²) ∈ ℓ e ∧ (v e : ℝ²) ∈ ℓ e) →
      Set.InjOn (fun e => (u e, v e)) T := by
    intro u v h e he e' he' huv
    obtain ⟨hu, hv⟩ := Prod.mk.inj huv
    obtain ⟨n, m1, m2⟩ := h e he
    have m := h e' he'
    rw [← hu, ← hv] at m
    replace n := Subtype.coe_ne_coe.2 n
    exact hI he he' ((affineSpan_pair_eq_of_mem_of_mem_of_ne m1 m2 n).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne m.2.1 m.2.2 n))
  have i12 := key (·.1) (·.2.1) fun e he =>
    ⟨(hT e he).1.1, left_mem_affineSpan_pair .., right_mem_affineSpan_pair ..⟩
  have i13 := key (·.1) (·.2.2) fun e he =>
    ⟨(hT e he).1.2.1, left_mem_affineSpan_pair .., (hT e he).2⟩
  have i23 := key (·.2.1) (·.2.2) fun e he =>
    ⟨(hT e he).1.2.2.1, right_mem_affineSpan_pair .., (hT e he).2⟩
  choose r hr using fun e : T => mem_affineSpan_pair_iff_exists_lineMap_eq.1 (hT _ e.2).2
  have h0 (e : T) : r e ≠ 0 := fun c =>
    (hT _ e.2).1.2.1 (Subtype.ext (by simpa [c] using hr e))
  have h1 (e : T) : 1 - r e ≠ 0 := fun c =>
    (hT _ e.2).1.2.2.1 (Subtype.ext (by simpa [← sub_eq_zero.1 c] using hr e))
  have ext : ∀ (p : S × S × S → S × S) (c : T → ℝˣ), Set.InjOn p T →
      ∃ f : S → S → ℝˣ, ∀ e : T, f (p e.1).1 (p e.1).2 = c e :=
    fun p c hp => ⟨(Function.extend (fun e : T => p e.1) c 1).curry,
      fun e => hp.injective.extend_apply _ _ e⟩
  obtain ⟨a, ha⟩ := ext (fun e => (e.1, e.2.2)) (fun e => .mk0 _ (h1 e)) i13
  obtain ⟨b, hb⟩ := ext (·.2) (fun e => .mk0 _ (h0 e)) i23
  obtain ⟨d, hd⟩ := ext (fun e => (e.1, e.2.1)) (fun e => .mk0 _ (h0 e) / .mk0 _ (h1 e)) i12
  refine ⟨T, ⟨fun _ _ _ _ h h' => congrArg (·.1) (i23 h h' rfl),
    fun _ _ _ _ h h' => congrArg (·.2.1) (i13 h h' rfl),
    fun _ _ _ _ h h' => congrArg (·.2.2) (i12 h h' rfl)⟩, ?_, hI, fun e he => (hT e he).1,
    a, b, d, fun e he => ?_⟩
  · rwa [← Set.ncard_eq_toFinset_card, Set.ncard_range_of_injective hc.of_comp,
      Nat.card_coe_set_eq]
  · rw [ha ⟨e, he⟩, hb ⟨e, he⟩, hd ⟨e, he⟩]
    refine ⟨by simp, ?_, rfl⟩
    simpa [AffineMap.lineMap_apply_module] using hr ⟨e, he⟩
