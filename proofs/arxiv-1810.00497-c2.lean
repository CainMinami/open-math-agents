import OMAStatements.S_arxiv_1810_00497_c2
import Mathlib

namespace W1810a

open OMA.S_arxiv_1810_00497_c2

theorem diag {G X : Type} [Group G] [MetricSpace X] [MulAction G X] (n : ℕ) (x : Fin n → X)
    (hiso : ∀ g : G, Isometry (fun z : X => g • z))
    (hIN : IsINTuple (G := G) x) (i j : Fin n) : x i = x j := by
  classical
  by_contra hne
  set δ := dist (x i) (x j) with hδ
  have hδpos : 0 < δ := dist_pos.mpr hne
  obtain ⟨J, hJ, hf⟩ := hIN (fun k => Metric.ball (x k) (δ / 4))
    (fun k => Metric.isOpen_ball) (fun k => Metric.mem_ball_self (by linarith)) 2
  obtain ⟨g1, hg1, g2, hg2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  obtain ⟨y1, hy1⟩ := hf (fun _ => i)
  obtain ⟨y2, hy2⟩ := hf (fun g => if g = g2 then j else i)
  have a1 : dist (g1 • y1) (x i) < δ / 4 := by simpa using hy1 g1 hg1
  have a2 : dist (g2 • y1) (x i) < δ / 4 := by simpa using hy1 g2 hg2
  have b1 : dist (g1 • y2) (x i) < δ / 4 := by simpa [h12] using hy2 g1 hg1
  have b2 : dist (g2 • y2) (x j) < δ / 4 := by simpa using hy2 g2 hg2
  have e1 : dist (g1 • y1) (g1 • y2) = dist y1 y2 := (hiso g1).dist_eq y1 y2
  have e2 : dist (g2 • y1) (g2 • y2) = dist y1 y2 := (hiso g2).dist_eq y1 y2
  have t1 : dist (g1 • y1) (g1 • y2) ≤ dist (g1 • y1) (x i) + dist (x i) (g1 • y2) :=
    dist_triangle _ _ _
  rw [dist_comm (x i) (g1 • y2)] at t1
  have t2 : dist (x i) (x j) ≤ dist (x i) (g2 • y1) + dist (g2 • y1) (x j) := dist_triangle _ _ _
  have t3 : dist (g2 • y1) (x j) ≤ dist (g2 • y1) (g2 • y2) + dist (g2 • y2) (x j) :=
    dist_triangle _ _ _
  rw [dist_comm (x i) (g2 • y1)] at t2
  linarith

end W1810a

open W1810a OMA.S_arxiv_1810_00497_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00497_c2.main := by
  refine ⟨fun G X _ _ _ n x hiso hIN i j => diag n x hiso hIN i j, ?_⟩
  intro G X _ _ _ _ n x htriv hx U hU hxU k
  obtain ⟨J, hJ⟩ := Infinite.exists_subset_card_eq G k
  refine ⟨J, hJ.ge, fun f => ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact (Fin.elim0 (f 1))
  · refine ⟨x ⟨0, Nat.pos_of_ne_zero hn⟩, fun g _ => ?_⟩
    rw [htriv, hx _ (f g)]
    exact hxU _
