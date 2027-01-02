import OMAStatements.S_wp_disk_covering_problem_c2
import Mathlib

namespace WDisk
open OMA.S_wp_disk_covering_problem_c2 Metric

private lemma antipodal (c x : Plane) (r : ℝ) (hx : ‖x‖ = 1) (h1 : x ∈ closedBall c r)
    (h2 : -x ∈ closedBall c r) : 1 ≤ r := by
  rw [mem_closedBall] at h1 h2
  have hd : dist x (-x) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]; norm_num
  have := dist_triangle_right x (-x) c
  linarith

private lemma cover_all (n : ℕ) (hn : 0 < n) : IsCoveringRadius n 1 := by
  refine ⟨fun _ => 0, fun x hx => Set.mem_iUnion.mpr ⟨⟨0, hn⟩, hx⟩⟩

private lemma rank2 : 1 < Module.rank ℝ Plane := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
  norm_num

private lemma lower2 (r : ℝ) (h : IsCoveringRadius 2 r) : 1 ≤ r := by
  by_contra hr
  push Not at hr
  obtain ⟨c, hc⟩ := h
  have hS : ∀ x : Plane, ‖x‖ = 1 → x ∈ closedBall (c 0) r ∨ x ∈ closedBall (c 1) r := by
    intro x hx
    have hx' : x ∈ closedBall (0 : Plane) 1 := by rw [mem_closedBall, dist_zero_right, hx]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hx')
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hneg : ∀ x : Plane, ‖x‖ = 1 → ‖-x‖ = 1 := fun x hx => by rw [norm_neg, hx]
  have hpre := isPreconnected_sphere rank2 (0 : Plane) 1
  rw [isPreconnected_closed_iff] at hpre
  obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (x := (0 : Plane)) (r := (1 : ℝ))).mpr zero_le_one
  rw [mem_sphere_zero_iff_norm] at hx0
  have hne : ∀ i j : Fin 2, (∀ x : Plane, ‖x‖ = 1 → x ∈ closedBall (c i) r ∨ x ∈ closedBall (c j) r) →
      ∃ x : Plane, ‖x‖ = 1 ∧ x ∈ closedBall (c i) r := by
    intro i j hij
    by_contra hno
    push Not at hno
    have a := (hij x0 hx0).resolve_left (hno x0 hx0)
    have b := (hij (-x0) (hneg x0 hx0)).resolve_left (hno _ (hneg x0 hx0))
    linarith [antipodal (c j) x0 r hx0 a b]
  obtain ⟨y0, hy0, hy0'⟩ := hne 0 1 hS
  obtain ⟨y1, hy1, hy1'⟩ := hne 1 0 (fun x hx => (hS x hx).symm)
  obtain ⟨z, hz, hz0, hz1⟩ := hpre (closedBall (c 0) r) (closedBall (c 1) r) isClosed_closedBall
    isClosed_closedBall (fun x hx => hS x (by rwa [mem_sphere_zero_iff_norm] at hx))
    ⟨y0, by rwa [mem_sphere_zero_iff_norm], hy0'⟩ ⟨y1, by rwa [mem_sphere_zero_iff_norm], hy1'⟩
  rw [mem_sphere_zero_iff_norm] at hz
  rcases hS (-z) (hneg z hz) with h | h
  · linarith [antipodal (c 0) z r hz hz0 h]
  · linarith [antipodal (c 1) z r hz hz1 h]

private lemma one_to_two (r : ℝ) (h : IsCoveringRadius 1 r) : IsCoveringRadius 2 r := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun _ => c 0, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hx)
  exact Set.mem_iUnion.mpr ⟨0, by rwa [Subsingleton.elim i 0] at hi⟩

end WDisk

open WDisk in
theorem OMA.solution : type_of% @OMA.S_wp_disk_covering_problem_c2.main :=
  ⟨cover_all, ⟨cover_all 1 one_pos, fun r hr => lower2 r (one_to_two r hr)⟩,
    ⟨cover_all 2 two_pos, fun r hr => lower2 r hr⟩⟩
