import OMAStatements.S_mo_266591_c2
import Mathlib

namespace Moore266591

open Finset


variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sphere of radius `k` around `v`. -/
noncomputable def sph (v : V) (k : ℕ) : Finset V :=
  haveI := Classical.decPred (fun w => G.dist v w = k)
  univ.filter (fun w => G.dist v w = k)

lemma mem_sph (v w : V) (k : ℕ) : w ∈ sph G v k ↔ G.dist v w = k := by
  unfold sph; simp

lemma parent (v : V) (hr : ∀ w, G.Reachable v w) (w : V) (k : ℕ) (hw : G.dist v w = k + 1) :
    ∃ u, G.Adj u w ∧ G.dist v u = k := by
  obtain ⟨p, hp⟩ := (hr w).symm.exists_walk_length_eq_dist
  rw [SimpleGraph.dist_comm, hw] at hp
  cases p with
  | nil => simp at hp
  | cons h q =>
    rename_i u
    refine ⟨u, h.symm, le_antisymm ?_ ?_⟩
    · rw [SimpleGraph.dist_comm]
      have := SimpleGraph.dist_le q
      simp at hp; omega
    · obtain ⟨r, hr'⟩ := (hr u).exists_walk_length_eq_dist
      have := SimpleGraph.dist_le (r.concat h.symm)
      rw [SimpleGraph.Walk.length_concat, hr', hw] at this
      omega

lemma sph_succ_sub (v : V) (hr : ∀ w, G.Reachable v w) (k : ℕ) :
    sph G v (k + 1) ⊆ (sph G v k).biUnion
      (fun u => (G.neighborFinset u).filter (fun w => w ∈ sph G v (k + 1))) := by
  intro w hw
  obtain ⟨u, hu, hd⟩ := parent G v hr w k ((mem_sph G v w _).mp hw)
  rw [mem_biUnion]
  exact ⟨u, (mem_sph G v u k).mpr hd, mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hu, hw⟩⟩

lemma card_succ (v : V) (hr : ∀ w, G.Reachable v w) (c k : ℕ)
    (hc : ∀ u ∈ sph G v k, ((G.neighborFinset u).filter (fun w => w ∈ sph G v (k + 1))).card ≤ c) :
    (sph G v (k + 1)).card ≤ c * (sph G v k).card := by
  calc (sph G v (k + 1)).card ≤ _ := card_le_card (sph_succ_sub G v hr k)
    _ ≤ ∑ u ∈ sph G v k, ((G.neighborFinset u).filter (fun w => w ∈ sph G v (k + 1))).card :=
        card_biUnion_le
    _ ≤ ∑ u ∈ sph G v k, c := sum_le_sum hc
    _ = c * (sph G v k).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sph_zero_card (v : V) (hr : ∀ w, G.Reachable v w) : (sph G v 0).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  rw [mem_sph] at ha hb
  rw [← (hr a).dist_eq_zero_iff.mp ha, ← (hr b).dist_eq_zero_iff.mp hb]

lemma deg_two (v : V) (hr : ∀ w, G.Reachable v w) (hdeg : ∀ w, G.degree w ≤ 3) (k : ℕ) :
    ∀ u ∈ sph G v (k + 1),
      ((G.neighborFinset u).filter (fun w => w ∈ sph G v (k + 2))).card ≤ 2 := by
  intro u hu
  obtain ⟨x, hx, hxd⟩ := parent G v hr u k ((mem_sph G v u _).mp hu)
  have hsub : (G.neighborFinset u).filter (fun w => w ∈ sph G v (k + 2)) ⊆
      (G.neighborFinset u).erase x := by
    intro w hw
    rw [mem_filter] at hw
    rw [mem_erase]
    refine ⟨?_, hw.1⟩
    rintro rfl
    have := (mem_sph G v w _).mp hw.2
    omega
  have hxm : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr hx.symm
  have := card_le_card hsub
  rw [card_erase_of_mem hxm, G.card_neighborFinset_eq_degree] at this
  have := hdeg u
  omega

lemma deg_three (v : V) (hdeg : ∀ w, G.degree w ≤ 3) (k : ℕ) :
    ∀ u ∈ sph G v k, ((G.neighborFinset u).filter (fun w => w ∈ sph G v (k + 1))).card ≤ 3 := by
  intro u _
  exact (card_filter_le _ _).trans ((G.card_neighborFinset_eq_degree u).le.trans (hdeg u))

lemma sph_bound (v : V) (hr : ∀ w, G.Reachable v w) (hdeg : ∀ w, G.degree w ≤ 3) :
    ∀ k, (sph G v (k + 1)).card ≤ 3 * 2 ^ k := by
  intro k
  induction k with
  | zero =>
    have h1 := card_succ G v hr 3 0 (deg_three G v hdeg 0)
    have h0 := sph_zero_card G v hr
    simp only [pow_zero, mul_one]
    omega
  | succ k ih =>
    have h1 := card_succ G v hr 2 (k + 1) (deg_two G v hr hdeg k)
    rw [pow_succ]
    omega

lemma sum_bound (v : V) (hr : ∀ w, G.Reachable v w) (hdeg : ∀ w, G.degree w ≤ 3) :
    ∀ D, ∑ k ∈ range (D + 1), (sph G v k).card + 2 ≤ 3 * 2 ^ D := by
  intro D
  induction D with
  | zero =>
    have := sph_zero_card G v hr
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one]
    omega
  | succ D ih =>
    rw [sum_range_succ, pow_succ]
    have := sph_bound G v hr hdeg D
    omega

end Moore266591

theorem OMA.solution : type_of% @OMA.S_mo_266591_c2.main := by
  intro V _ _ G _ D v hdeg hwalk
  have hr : ∀ w, G.Reachable v w := fun w => (hwalk w).elim fun p _ => ⟨p⟩
  have hcover : (Finset.univ : Finset V) ⊆
      (Finset.range (D + 1)).biUnion (fun k => Moore266591.sph G v k) := by
    intro w _
    rw [Finset.mem_biUnion]
    obtain ⟨p, hp⟩ := hwalk w
    refine ⟨G.dist v w, Finset.mem_range.mpr ?_, (Moore266591.mem_sph G v w _).mpr rfl⟩
    have := SimpleGraph.dist_le p
    omega
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at h1
  have h2 := Moore266591.sum_bound G v hr hdeg D
  omega
