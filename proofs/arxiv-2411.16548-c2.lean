import OMAStatements.S_arxiv_2411_16548_c2

namespace OMA.P_2411

open OMA.S_arxiv_2411_16548_c2

private lemma exists_dist_walk {V : Type} {G : SimpleGraph V} (hC : G.Connected) (u v : V) :
    ∃ p : G.Walk u v, p.length = G.dist u v :=
  (hC u v).exists_walk_length_eq_dist

private lemma dist_tri_reach {V : Type} {G : SimpleGraph V} {u v w : V}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  exact (G.dist_le (p.append q)).trans_eq (by rw [SimpleGraph.Walk.length_append, hp, hq])

private lemma dist_triangle {V : Type} {G : SimpleGraph V} (hC : G.Connected) (u v w : V) :
    G.dist u w ≤ G.dist u v + G.dist v w :=
  dist_tri_reach (hC u v) (hC v w)

private lemma adj_dist_one {V : Type} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.dist u v = 1 := by
  have hle : G.dist u v ≤ 1 := G.dist_le (SimpleGraph.Walk.cons h .nil)
  have hne : G.dist u v ≠ 0 := by
    intro h0
    rcases G.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hn
    · exact h.ne rfl
    · exact hn h.reachable
  omega

private lemma dist_on_shortest_walk {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {w : V} (hw : w ∈ p.support) :
    G.dist u w + G.dist w v = G.dist u v := by
  classical
  have h1 : G.dist u w ≤ (p.takeUntil w hw).length := G.dist_le _
  have h2 : G.dist w v ≤ (p.dropUntil w hw).length := G.dist_le _
  have hsum : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
  have htri : G.dist u v ≤ G.dist u w + G.dist w v :=
    dist_tri_reach (p.takeUntil w hw).reachable (p.dropUntil w hw).reachable
  omega

private lemma exists_vertex_at_dist {V : Type} {G : SimpleGraph V} (hC : G.Connected)
    {u v : V} (k : ℕ) (hk : k ≤ G.dist u v) :
    ∃ w : V, G.dist u w = k ∧ G.dist w v = G.dist u v - k := by
  obtain ⟨p, hp⟩ := exists_dist_walk hC u v
  induction k generalizing u with
  | zero => exact ⟨u, G.dist_self, by simp⟩
  | succ k ih =>
    cases p with
    | nil => simp at hk
    | @cons _ a _ hadj q =>
      have hq : q.length = G.dist a v := by
        have h1 : G.dist a v ≤ q.length := G.dist_le q
        have h2 : G.dist u v ≤ 1 + G.dist a v := by
          calc G.dist u v ≤ G.dist u a + G.dist a v := dist_triangle hC u a v
            _ = 1 + G.dist a v := by rw [adj_dist_one hadj]
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      have hk' : k ≤ G.dist a v := by
        simp only [SimpleGraph.Walk.length_cons] at hp; omega
      obtain ⟨w, hwa, hwv⟩ := ih hk' q hq
      refine ⟨w, ?_, ?_⟩
      · have hle1 : G.dist u w ≤ 1 + G.dist a w := by
          calc G.dist u w ≤ G.dist u a + G.dist a w := dist_triangle hC u a w
            _ = 1 + G.dist a w := by rw [adj_dist_one hadj]
        have htri := dist_triangle hC u w v
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      · simp only [SimpleGraph.Walk.length_cons] at hp; omega

private lemma exists_walk_vertex_at_dist {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) (k : ℕ) (hk : k ≤ G.dist u v) :
    ∃ w ∈ p.support, G.dist u w = k ∧ G.dist w v = G.dist u v - k := by
  induction k generalizing u with
  | zero => exact ⟨u, p.start_mem_support, G.dist_self, by simp⟩
  | succ k ih =>
    cases p with
    | nil => simp at hk
    | @cons _ a _ hadj q =>
      have hq : q.length = G.dist a v := by
        have h1 : G.dist a v ≤ q.length := G.dist_le q
        have h2 : G.dist u v ≤ G.dist u a + G.dist a v :=
          dist_tri_reach hadj.reachable q.reachable
        rw [adj_dist_one hadj] at h2
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      have hk' : k ≤ G.dist a v := by
        simp only [SimpleGraph.Walk.length_cons] at hp; omega
      obtain ⟨w, hwq, hwa, hwv⟩ := ih q hq hk'
      have hmem : w ∈ (SimpleGraph.Walk.cons hadj q).support :=
        List.mem_cons_of_mem u hwq
      have hsum := dist_on_shortest_walk (SimpleGraph.Walk.cons hadj q) hp hmem
      have hle1 : G.dist u w ≤ 1 + G.dist a w := by
        classical
        have h := dist_tri_reach hadj.reachable (q.takeUntil w hwq).reachable
        rwa [adj_dist_one hadj] at h
      simp only [SimpleGraph.Walk.length_cons] at hp
      exact ⟨w, hmem, by omega, by omega⟩

private lemma exists_dist_walk_through {V : Type} {G : SimpleGraph V} (hC : G.Connected)
    {u v w : V} (hw : InInterval G u v w) :
    ∃ p : G.Walk u v, p.length = G.dist u v ∧ w ∈ p.support := by
  obtain ⟨p₁, hp₁⟩ := exists_dist_walk hC u w
  obtain ⟨p₂, hp₂⟩ := exists_dist_walk hC w v
  refine ⟨p₁.append p₂, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_append, hp₁, hp₂]; exact hw.symm
  · rw [SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ p₁.end_mem_support

private lemma bow_of_slim {V : Type} (G : SimpleGraph V) (s : ℕ)
    (hC : G.Connected) (hS : SlimTriangles G s) : BowMetric G s (2 * s) := by
  intro u v w x hvw hwx hgt
  obtain ⟨p, hp⟩ := exists_dist_walk hC u v
  obtain ⟨q, hq, hwq⟩ := exists_dist_walk_through hC hwx
  obtain ⟨r, hr⟩ := exists_dist_walk hC u x
  rcases hS u v x p q r hp hq hr w hwq with ⟨y, hyp, hwy⟩ | ⟨y, hyr, hwy⟩
  · have h1 := dist_on_shortest_walk p hp hyp
    have h2 := dist_triangle hC u y w
    have h3 := G.dist_comm (u := w) (v := y)
    omega
  · have h1 := dist_on_shortest_walk r hr hyr
    have h2 := dist_triangle hC u y w
    have h3 := dist_triangle hC x y w
    have h4 := G.dist_comm (u := w) (v := y)
    have h5 := G.dist_comm (u := u) (v := x)
    have h6 := G.dist_comm (u := w) (v := x)
    have h7 := G.dist_comm (u := y) (v := x)
    omega

private lemma bow_of_hyp {V : Type} (G : SimpleGraph V) (l d₂ : ℕ)
    (_hC : G.Connected) (hd : d₂ ≤ 2 * l) (hH : IsHyperbolic2 G d₂) : BowMetric G l d₂ := by
  intro u v w x hvw hwx hgt
  have := hH u w v x
  have h1 := G.dist_comm (u := u) (v := w)
  have h2 := G.dist_comm (u := v) (v := x)
  have h3 := G.dist_comm (u := u) (v := v)
  have h4 := G.dist_comm (u := w) (v := x)
  have h5 := G.dist_comm (u := u) (v := x)
  have h6 := G.dist_comm (u := v) (v := w)
  omega

private lemma hyp_of_slim_aux {V : Type} (G : SimpleGraph V) (s : ℕ)
    (hC : G.Connected) (hS : SlimTriangles G s) (u v w x : V) :
    G.dist u w + G.dist v x ≤ max (G.dist u v + G.dist w x) (G.dist u x + G.dist v w) + (4 * s + 2) := by
  classical
  obtain ⟨p_uw, hp_uw⟩ := exists_dist_walk hC u w
  obtain ⟨p_uv, hp_uv⟩ := exists_dist_walk hC u v
  obtain ⟨p_vw, hp_vw⟩ := exists_dist_walk hC v w
  obtain ⟨p_ux, hp_ux⟩ := exists_dist_walk hC u x
  obtain ⟨p_wx, hp_wx⟩ := exists_dist_walk hC w x
  let d := G.dist u w
  let P1 : ℕ → Prop := fun i => ∃ a ∈ p_uv.support, G.dist (p_uw.getVert i) a ≤ s
  let Q1 : ℕ → Prop := fun i => ∃ b ∈ p_vw.support, G.dist (p_uw.getVert i) b ≤ s
  let P2 : ℕ → Prop := fun i => ∃ a ∈ p_ux.support, G.dist (p_uw.getVert i) a ≤ s
  let Q2 : ℕ → Prop := fun i => ∃ b ∈ p_wx.support, G.dist (p_uw.getVert i) b ≤ s
  have h_case1 : ∀ i ≤ d, P1 i → Q2 i →
      G.dist u w + G.dist v x ≤ G.dist u v + G.dist w x + 4 * s := by
    intro i _ ⟨a, ha, hda⟩ ⟨b, hb, hdb⟩
    have hy := dist_on_shortest_walk p_uw hp_uw (p_uw.getVert_mem_support i)
    have h_a := dist_on_shortest_walk p_uv hp_uv ha
    have h_b := dist_on_shortest_walk p_wx hp_wx hb
    have h1 := dist_triangle hC u a (p_uw.getVert i)
    have h2 := dist_triangle hC w b (p_uw.getVert i)
    have h3 := dist_triangle hC v a (p_uw.getVert i)
    have h4 := dist_triangle hC v (p_uw.getVert i) x
    have h5 := dist_triangle hC (p_uw.getVert i) b x
    have hca := G.dist_comm (u := p_uw.getVert i) (v := a)
    have hcb := G.dist_comm (u := p_uw.getVert i) (v := b)
    have hcw := G.dist_comm (u := w) (v := p_uw.getVert i)
    have hcv := G.dist_comm (u := v) (v := a)
    have hcwb := G.dist_comm (u := w) (v := b)
    omega
  have h_case2 : ∀ i ≤ d, Q1 i → P2 i →
      G.dist u w + G.dist v x ≤ G.dist u x + G.dist v w + 4 * s := by
    intro i _ ⟨b, hb, hdb⟩ ⟨a, ha, hda⟩
    have hy := dist_on_shortest_walk p_uw hp_uw (p_uw.getVert_mem_support i)
    have h_a := dist_on_shortest_walk p_ux hp_ux ha
    have h_b := dist_on_shortest_walk p_vw hp_vw hb
    have h1 := dist_triangle hC u a (p_uw.getVert i)
    have h2 := dist_triangle hC w b (p_uw.getVert i)
    have h3 := dist_triangle hC x a (p_uw.getVert i)
    have h4 := dist_triangle hC x (p_uw.getVert i) v
    have h5 := dist_triangle hC (p_uw.getVert i) b v
    have hca := G.dist_comm (u := p_uw.getVert i) (v := a)
    have hcb := G.dist_comm (u := p_uw.getVert i) (v := b)
    have hcw := G.dist_comm (u := w) (v := p_uw.getVert i)
    have hcx := G.dist_comm (u := x) (v := a)
    have hcvb := G.dist_comm (u := v) (v := b)
    have hcxb := G.dist_comm (u := x) (v := v)
    have hcbw := G.dist_comm (u := b) (v := w)
    omega
  have h_cov1 : ∀ i ≤ d, P1 i ∨ Q1 i := by
    intro i _
    exact (hS v u w p_uv.reverse p_uw p_vw
      (by rw [SimpleGraph.Walk.length_reverse, hp_uv, G.dist_comm]) hp_uw hp_vw
      (p_uw.getVert i) (p_uw.getVert_mem_support i)).imp
      (fun ⟨a, ha, h⟩ => ⟨a, by simpa using ha, h⟩)
      (fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩)
  have h_cov2 : ∀ i ≤ d, P2 i ∨ Q2 i := by
    intro i _
    exact (hS x u w p_ux.reverse p_uw p_wx.reverse
      (by rw [SimpleGraph.Walk.length_reverse, hp_ux, G.dist_comm]) hp_uw
      (by rw [SimpleGraph.Walk.length_reverse, hp_wx, G.dist_comm])
      (p_uw.getVert i) (p_uw.getVert_mem_support i)).imp
      (fun ⟨a, ha, h⟩ => ⟨a, by simpa using ha, h⟩)
      (fun ⟨b, hb, h⟩ => ⟨b, by simpa using hb, h⟩)
  by_cases h12 : ∃ i ≤ d, P1 i ∧ Q2 i
  · obtain ⟨i, hi, hP, hQ⟩ := h12
    have := h_case1 i hi hP hQ; omega
  by_cases h21 : ∃ i ≤ d, Q1 i ∧ P2 i
  · obtain ⟨i, hi, hQ, hP⟩ := h21
    have := h_case2 i hi hQ hP; omega
  push Not at h12 h21
  have hP0 : P1 0 := ⟨u, p_uv.start_mem_support, by simp⟩
  have hQd : Q1 d := ⟨w, p_vw.end_mem_support, by
    rw [show p_uw.getVert d = w by dsimp [d]; rw [← hp_uw]; exact p_uw.getVert_length]; simp⟩
  have hex_k : ∃ k < d, P1 k ∧ Q1 (k + 1) := by
    by_contra hno
    push Not at hno
    have hall : ∀ i ≤ d, P1 i := by
      intro i hi
      induction i with
      | zero => exact hP0
      | succ i ih =>
        have hPi : P1 i := ih (by omega)
        rcases h_cov1 (i + 1) hi with hP' | hQ'
        · exact hP'
        · exact (hno i (by omega) hPi hQ').elim
    have hPd : P1 d := hall d le_rfl
    have hQ2d : Q2 d := ⟨w, p_wx.start_mem_support, by
      rw [show p_uw.getVert d = w by dsimp [d]; rw [← hp_uw]; exact p_uw.getVert_length]; simp⟩
    exact h12 d le_rfl hPd hQ2d
  obtain ⟨k, hk, ⟨a, ha, hda⟩, ⟨b₀, _, _⟩⟩ := hex_k
  have hP2k : P2 k := (h_cov2 k hk.le).resolve_right (h12 k hk.le ⟨a, ha, hda⟩)
  have hQ2k1 : Q2 (k + 1) := (h_cov2 (k + 1) hk).resolve_left (h21 (k + 1) hk ⟨b₀, ‹_›, ‹_›⟩)
  obtain ⟨b, hb, hdb⟩ := hQ2k1
  have hy1 := dist_on_shortest_walk p_uw hp_uw (p_uw.getVert_mem_support k)
  have hy2 := dist_on_shortest_walk p_uw hp_uw (p_uw.getVert_mem_support (k + 1))
  have hadj : G.dist (p_uw.getVert k) (p_uw.getVert (k + 1)) ≤ 1 := by
    have hp_lt : k < p_uw.length := by omega
    exact (adj_dist_one (p_uw.adj_getVert_succ hp_lt)).le
  have h_up : ∀ j ≤ p_uw.length, G.dist u (p_uw.getVert j) ≤ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := dist_triangle hC u (p_uw.getVert j) (p_uw.getVert (j + 1))
      have h2 := adj_dist_one (p_uw.adj_getVert_succ (by omega : j < p_uw.length))
      have := ih (by omega); omega
  have h_dn : ∀ j ≤ p_uw.length, G.dist (p_uw.getVert j) w ≤ p_uw.length - j := by
    intro j hj
    obtain ⟨m, hm⟩ : ∃ m, j + m = p_uw.length := ⟨p_uw.length - j, by omega⟩
    induction m generalizing j with
    | zero =>
      have : j = p_uw.length := by omega
      subst this; simp [p_uw.getVert_length]
    | succ m ih =>
      have h1 := dist_triangle hC (p_uw.getVert j) (p_uw.getVert (j + 1)) w
      have h2 := adj_dist_one (p_uw.adj_getVert_succ (by omega : j < p_uw.length))
      have := ih (j + 1) (by omega) (by omega); omega
  have hdk : G.dist u (p_uw.getVert k) = k := by
    have := h_up k (by omega)
    have := h_dn k (by omega)
    omega
  have hdk1 : G.dist (p_uw.getVert (k + 1)) w = d - (k + 1) := by
    have := h_up (k + 1) (by omega)
    have := h_dn (k + 1) (by omega)
    omega
  have h_a := dist_on_shortest_walk p_uv hp_uv ha
  have h_b := dist_on_shortest_walk p_wx hp_wx hb
  have h1 := dist_triangle hC u a (p_uw.getVert k)
  have h2 := dist_triangle hC w b (p_uw.getVert (k + 1))
  have h3 := dist_triangle hC v a (p_uw.getVert k)
  have h4 := dist_triangle hC v (p_uw.getVert k) (p_uw.getVert (k + 1))
  have h5 := dist_triangle hC v (p_uw.getVert (k + 1)) x
  have h6 := dist_triangle hC (p_uw.getVert (k + 1)) b x
  have hca := G.dist_comm (u := p_uw.getVert k) (v := a)
  have hcb := G.dist_comm (u := p_uw.getVert (k + 1)) (v := b)
  have hcv := G.dist_comm (u := v) (v := a)
  have hcwb := G.dist_comm (u := w) (v := b)
  have hck1 := G.dist_comm (u := w) (v := p_uw.getVert (k + 1))
  omega

private lemma slim_of_hyp {V : Type} (G : SimpleGraph V) (d₂ : ℕ)
    (hC : G.Connected) (hH : IsHyperbolic2 G d₂) : SlimTriangles G (2 * d₂) := by
  intro u v x p q r hp hq hr w hwq
  have hw := dist_on_shortest_walk q hq hwq
  by_cases hside : 2 * G.dist v w ≤ G.dist v u + G.dist v x - G.dist u x
  · left
    have hk : G.dist v w ≤ G.dist v u := by
      have := dist_triangle hC v u x
      have := G.dist_comm (u := u) (v := v)
      have := G.dist_comm (u := u) (v := x)
      have := G.dist_comm (u := v) (v := x)
      omega
    obtain ⟨y, hyp, hyv, hyu⟩ := exists_walk_vertex_at_dist p.reverse
      (by rw [SimpleGraph.Walk.length_reverse, hp, G.dist_comm]) (G.dist v w) hk
    refine ⟨y, by simpa using hyp, ?_⟩
    have h1 := hH u w v x
    have h2 := hH y w v u
    have := dist_triangle hC u v x
    have := G.dist_comm (u := u) (v := v)
    have := G.dist_comm (u := u) (v := x)
    have := G.dist_comm (u := u) (v := w)
    have := G.dist_comm (u := u) (v := y)
    have := G.dist_comm (u := v) (v := x)
    have := G.dist_comm (u := v) (v := w)
    have := G.dist_comm (u := v) (v := y)
    have := G.dist_comm (u := w) (v := x)
    have := G.dist_comm (u := w) (v := y)
    omega
  · right
    have hk : G.dist x w ≤ G.dist x u := by
      have := dist_triangle hC v u x
      have := G.dist_comm (u := u) (v := v)
      have := G.dist_comm (u := u) (v := x)
      have := G.dist_comm (u := v) (v := x)
      have := G.dist_comm (u := w) (v := x)
      omega
    obtain ⟨y, hyr, hyx, hyu⟩ := exists_walk_vertex_at_dist r.reverse
      (by rw [SimpleGraph.Walk.length_reverse, hr, G.dist_comm]) (G.dist x w) hk
    refine ⟨y, by simpa using hyr, ?_⟩
    have h1 := hH u w x v
    have h2 := hH y w x u
    have := dist_triangle hC v u x
    have := dist_triangle hC u v x
    have := G.dist_comm (u := u) (v := v)
    have := G.dist_comm (u := u) (v := x)
    have := G.dist_comm (u := u) (v := w)
    have := G.dist_comm (u := u) (v := y)
    have := G.dist_comm (u := v) (v := x)
    have := G.dist_comm (u := v) (v := w)
    have := G.dist_comm (u := x) (v := w)
    have := G.dist_comm (u := x) (v := y)
    have := G.dist_comm (u := w) (v := y)
    omega

private lemma exists_quasi_median {V : Type} {G : SimpleGraph V} (hC : G.Connected) (u v w : V) :
    ∃ u' v' w' : V, IsMetricTriangle G u' v' w' ∧
      G.dist u v = G.dist u u' + G.dist u' v' + G.dist v' v ∧
      G.dist v w = G.dist v v' + G.dist v' w' + G.dist w' w ∧
      G.dist w u = G.dist w w' + G.dist w' u' + G.dist u' u := by
  classical
  let P : ℕ → Prop := fun s =>
    ∃ u' v' w' : V,
      G.dist u v = G.dist u u' + G.dist u' v' + G.dist v' v ∧
      G.dist v w = G.dist v v' + G.dist v' w' + G.dist w' w ∧
      G.dist w u = G.dist w w' + G.dist w' u' + G.dist u' u ∧
      s = G.dist u u' + G.dist v v' + G.dist w w'
  let B := G.dist u v + G.dist v w + G.dist w u
  have h0 : P 0 := ⟨u, v, w, by simp, by simp, by simp, by simp⟩
  have hmax : ∃ s, P s ∧ ∀ t, P t → t ≤ s := by
    let s := Nat.findGreatest P B
    refine ⟨s, Nat.findGreatest_spec (Nat.zero_le B) h0, fun t ht => ?_⟩
    obtain ⟨u', v', w', h1, h2, h3, rfl⟩ := ht
    exact Nat.le_findGreatest (by omega : G.dist u u' + G.dist v v' + G.dist w w' ≤ B)
      (⟨u', v', w', h1, h2, h3, rfl⟩ : P _)
  obtain ⟨s, ⟨u', v', w', h1, h2, h3, hs⟩, hle⟩ := hmax
  refine ⟨u', v', w', ⟨?_, ?_, ?_⟩, h1, h2, h3⟩
  · intro z hz1 hz2
    unfold InInterval at hz1 hz2
    by_contra hne
    have hpos : 0 < G.dist u' z := Nat.pos_of_ne_zero (fun h0 => hne
      (((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr (hC u' z))).symm))
    have hzu' : G.dist z u' = G.dist u' z := G.dist_comm
    have ht_uv : G.dist u z ≤ G.dist u u' + G.dist u' z := dist_triangle hC u u' z
    have ht_zv : G.dist z v ≤ G.dist z v' + G.dist v' v := dist_triangle hC z v' v
    have ht_uzv : G.dist u v ≤ G.dist u z + G.dist z v := dist_triangle hC u z v
    have he1 : G.dist u v = G.dist u z + G.dist z v' + G.dist v' v := by linarith
    have huz_eq : G.dist u z = G.dist u u' + G.dist u' z := by linarith
    have hwu' : G.dist w' u' = G.dist u' w' := G.dist_comm
    have hu'u : G.dist u' u = G.dist u u' := G.dist_comm
    have hzu : G.dist z u = G.dist u z := G.dist_comm
    have ht_wwz : G.dist w z ≤ G.dist w w' + G.dist w' z := dist_triangle hC w w' z
    have ht_wzu : G.dist w u ≤ G.dist w z + G.dist z u := dist_triangle hC w z u
    have hzw' : G.dist z w' = G.dist w' z := G.dist_comm
    have he3 : G.dist w u = G.dist w w' + G.dist w' z + G.dist z u := by linarith
    have hle' := hle (G.dist u z + G.dist v v' + G.dist w w') ⟨z, v', w', he1, h2, he3, rfl⟩
    linarith
  · intro z hz1 hz2
    unfold InInterval at hz1 hz2
    by_contra hne
    have hpos : 0 < G.dist v' z := Nat.pos_of_ne_zero (fun h0 => hne
      (((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr (hC v' z))).symm))
    have hzv' : G.dist z v' = G.dist v' z := G.dist_comm
    have hv'u' : G.dist v' u' = G.dist u' v' := G.dist_comm
    have hzu' : G.dist z u' = G.dist u' z := G.dist_comm
    have ht_uz : G.dist u z ≤ G.dist u u' + G.dist u' z := dist_triangle hC u u' z
    have ht_zv : G.dist z v ≤ G.dist z v' + G.dist v' v := dist_triangle hC z v' v
    have ht_uzv : G.dist u v ≤ G.dist u z + G.dist z v := dist_triangle hC u z v
    have he1 : G.dist u v = G.dist u u' + G.dist u' z + G.dist z v := by linarith
    have hzv_eq : G.dist z v = G.dist z v' + G.dist v' v := by linarith
    have ht_vzw : G.dist v w ≤ G.dist v z + G.dist z w := dist_triangle hC v z w
    have ht_zw : G.dist z w ≤ G.dist z w' + G.dist w' w := dist_triangle hC z w' w
    have hvz : G.dist v z = G.dist z v := G.dist_comm
    have hvv' : G.dist v' v = G.dist v v' := G.dist_comm
    have he2 : G.dist v w = G.dist v z + G.dist z w' + G.dist w' w := by linarith
    have hle' := hle (G.dist u u' + G.dist v z + G.dist w w') ⟨u', z, w', he1, he2, h3, rfl⟩
    linarith
  · intro z hz1 hz2
    unfold InInterval at hz1 hz2
    by_contra hne
    have hpos : 0 < G.dist w' z := Nat.pos_of_ne_zero (fun h0 => hne
      (((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr (hC w' z))).symm))
    have hzw' : G.dist z w' = G.dist w' z := G.dist_comm
    have ht_zw : G.dist z w ≤ G.dist z w' + G.dist w' w := dist_triangle hC z w' w
    have ht_vz : G.dist v z ≤ G.dist v v' + G.dist v' z := dist_triangle hC v v' z
    have ht_vzw : G.dist v w ≤ G.dist v z + G.dist z w := dist_triangle hC v z w
    have he2 : G.dist v w = G.dist v v' + G.dist v' z + G.dist z w := by linarith
    have hzw_eq : G.dist z w = G.dist z w' + G.dist w' w := by linarith
    have hwz : G.dist w z = G.dist z w := G.dist_comm
    have hww' : G.dist w' w = G.dist w w' := G.dist_comm
    have hw'u' : G.dist w' u' = G.dist u' w' := G.dist_comm
    have hzu' : G.dist z u' = G.dist u' z := G.dist_comm
    have ht_zu : G.dist z u ≤ G.dist z u' + G.dist u' u := dist_triangle hC z u' u
    have ht_wzu : G.dist w u ≤ G.dist w z + G.dist z u := dist_triangle hC w z u
    have he3 : G.dist w u = G.dist w z + G.dist z u' + G.dist u' u := by linarith
    have hle' := hle (G.dist u u' + G.dist v v' + G.dist w z) ⟨u', v', z, h1, he2, he3, rfl⟩
    linarith

private lemma thin_of_bow_mt {V : Type} (G : SimpleGraph V) (l m q : ℕ)
    (hC : G.Connected) (hB : BowMetric G l m) (hM : MetricTrianglesBounded G q) :
    ThinIntervals G (max m (q + 2 * l)) := by
  intro u v x y hx hy hdx
  unfold InInterval at hx hy
  by_cases hxy : G.dist x y ≤ m
  · omega
  obtain ⟨x', y', v', hmt, h1, h2, h3⟩ := exists_quasi_median hC x y v
  obtain ⟨hxy', _, _⟩ := hM x' y' v' hmt
  have hxx' : G.dist x x' ≤ l := by
    by_contra hgt
    push Not at hgt
    have hxv_eq : G.dist x v = G.dist x x' + G.dist x' v := by
      have hvx : G.dist v x = G.dist x v := G.dist_comm
      have hvv' : G.dist v v' = G.dist v' v := G.dist_comm
      have hv'x' : G.dist v' x' = G.dist x' v' := G.dist_comm
      have hx'x : G.dist x' x = G.dist x x' := G.dist_comm
      have ht1 := dist_triangle hC x' v' v
      have ht2 := dist_triangle hC x x' v
      linarith
    have hux : G.dist u x' = G.dist u x + G.dist x x' := by
      have ht1 := dist_triangle hC u x' v
      have ht2 := dist_triangle hC u x x'
      linarith
    have hxy_in : G.dist x y = G.dist x x' + G.dist x' y := by
      have ht1 := dist_triangle hC x' y' y
      have ht2 := dist_triangle hC x x' y
      linarith
    have hbow := hB u x x' y hux hxy_in hgt
    linarith
  have hyy' : G.dist y y' ≤ l := by
    by_contra hgt
    push Not at hgt
    have hyv_eq : G.dist y v = G.dist y y' + G.dist y' v := by
      have ht1 := dist_triangle hC y' v' v
      have ht2 := dist_triangle hC y y' v
      linarith
    have huy : G.dist u y' = G.dist u y + G.dist y y' := by
      have ht1 := dist_triangle hC u y' v
      have ht2 := dist_triangle hC u y y'
      linarith
    have hyx_in : G.dist y x = G.dist y y' + G.dist y' x := by
      have hyx : G.dist y x = G.dist x y := G.dist_comm
      have hx'x : G.dist x' x = G.dist x x' := G.dist_comm
      have hy'x' : G.dist y' x' = G.dist x' y' := G.dist_comm
      have hy'y : G.dist y' y = G.dist y y' := G.dist_comm
      have ht1 := dist_triangle hC y' x' x
      have ht2 := dist_triangle hC y y' x
      linarith
    have hbow := hB u y y' x huy hyx_in hgt
    have hyx : G.dist y x = G.dist x y := G.dist_comm
    linarith
  have ht1 := dist_triangle hC x x' y'
  have ht2 := dist_triangle hC x y' y
  have hy'y : G.dist y' y = G.dist y y' := G.dist_comm
  omega

private lemma hyp_of_thin_mt {V : Type} (G : SimpleGraph V) (p q : ℕ)
    (hC : G.Connected) (hM : MetricTrianglesBounded G q) (hT : ThinIntervals G p) :
    IsHyperbolic2 G (4 * q + p) := by
  have haux : ∀ (U V₀ W X : V) (v1 w1 x1 v2 u2 x2 : V),
      IsMetricTriangle G v1 w1 x1 → IsMetricTriangle G v2 u2 x2 →
      G.dist V₀ W = G.dist V₀ v1 + G.dist v1 w1 + G.dist w1 W →
      G.dist W X = G.dist W w1 + G.dist w1 x1 + G.dist x1 X →
      G.dist V₀ X = G.dist V₀ v1 + G.dist v1 x1 + G.dist x1 X →
      G.dist V₀ U = G.dist V₀ v2 + G.dist v2 u2 + G.dist u2 U →
      G.dist U X = G.dist U u2 + G.dist u2 x2 + G.dist x2 X →
      G.dist V₀ X = G.dist V₀ v2 + G.dist v2 x2 + G.dist x2 X →
      G.dist V₀ v2 ≤ G.dist V₀ v1 →
      G.dist U W + G.dist V₀ X ≤
        max (G.dist V₀ W + G.dist U X) (G.dist U V₀ + G.dist W X) + (4 * q + p) := by
    intro U V₀ W X v1 w1 x1 v2 u2 x2 hm1 hm2 a1 a2 a3 b1 b2 b3 hle
    have ⟨hq1_vw, hq1_wx, hq1_vx⟩ := hM v1 w1 x1 hm1
    have ⟨hq2_vu, hq2_ux, hq2_vx⟩ := hM v2 u2 x2 hm2
    have hv1_in : InInterval G V₀ X v1 := by
      unfold InInterval
      have t1 := dist_triangle hC v1 x1 X
      have t2 := dist_triangle hC V₀ v1 X
      linarith
    have hx2_in : InInterval G V₀ X x2 := by
      unfold InInterval
      have t1 := dist_triangle hC V₀ v2 x2
      have t2 := dist_triangle hC V₀ x2 X
      linarith
    have hWw1 : G.dist W w1 = G.dist w1 W := G.dist_comm
    have hUu2 : G.dist U u2 = G.dist u2 U := G.dist_comm
    have hUV₀ : G.dist U V₀ = G.dist V₀ U := G.dist_comm
    unfold InInterval at hx2_in hv1_in
    by_cases hcmp : G.dist V₀ x2 ≤ G.dist V₀ v1
    · have hdist_le : G.dist V₀ v1 - G.dist V₀ x2 ≤ G.dist x2 X := by omega
      obtain ⟨z, hzx2, hzX⟩ := exists_vertex_at_dist hC (G.dist V₀ v1 - G.dist V₀ x2) hdist_le
      have t_Vxz := dist_triangle hC V₀ x2 z
      have t_VzX := dist_triangle hC V₀ z X
      have hVz : G.dist V₀ z = G.dist V₀ v1 := by omega
      have hz_in : InInterval G V₀ X z := by unfold InInterval; omega
      have hdzv1 : G.dist z v1 ≤ p := hT V₀ X z v1 hz_in (by exact hv1_in) hVz
      have t1 := dist_triangle hC U x2 z
      have t2 := dist_triangle hC U z v1
      have t3 := dist_triangle hC U v1 W
      have t4 := dist_triangle hC v1 w1 W
      have t5 := dist_triangle hC U u2 x2
      have hUW : G.dist U W ≤ G.dist U u2 + G.dist u2 x2 + G.dist x2 z + G.dist z v1 +
          G.dist v1 w1 + G.dist w1 W := by linarith
      have hmax_le : G.dist V₀ W + G.dist U X ≤
          max (G.dist V₀ W + G.dist U X) (G.dist U V₀ + G.dist W X) := le_max_left _ _
      omega
    · push Not at hcmp
      have hdist_le : G.dist V₀ v1 - G.dist V₀ v2 ≤ G.dist v2 x2 := by omega
      obtain ⟨z, hzv2, hzx2⟩ := exists_vertex_at_dist hC (G.dist V₀ v1 - G.dist V₀ v2) hdist_le
      have t_Vvz := dist_triangle hC V₀ v2 z
      have t_zxX := dist_triangle hC z x2 X
      have t_VzX := dist_triangle hC V₀ z X
      have hVz : G.dist V₀ z = G.dist V₀ v1 := by omega
      have hz_in : InInterval G V₀ X z := by unfold InInterval; omega
      have hdzv1 : G.dist z v1 ≤ p := hT V₀ X z v1 hz_in (by exact hv1_in) hVz
      have hv2z : G.dist v2 z = G.dist V₀ v1 - G.dist V₀ v2 := hzv2
      have hzx2_eq : G.dist z x2 = G.dist V₀ x2 - G.dist V₀ v1 := by omega
      by_cases hCB : G.dist V₀ W + G.dist U X < G.dist U V₀ + G.dist W X
      · have t1 := dist_triangle hC U v2 z
        have t2 := dist_triangle hC U z v1
        have t3 := dist_triangle hC U v1 x1
        have t4 := dist_triangle hC U x1 W
        have t5 := dist_triangle hC U u2 v2
        have t6 := dist_triangle hC x1 w1 W
        have hx1w1 : G.dist x1 w1 = G.dist w1 x1 := G.dist_comm
        have hUW : G.dist U W ≤ G.dist U u2 + G.dist u2 v2 + G.dist v2 z + G.dist z v1 +
            G.dist v1 x1 + G.dist x1 w1 + G.dist w1 W := by
          have : G.dist u2 v2 = G.dist v2 u2 := G.dist_comm
          linarith
        have hmax_le : G.dist U V₀ + G.dist W X ≤
            max (G.dist V₀ W + G.dist U X) (G.dist U V₀ + G.dist W X) := le_max_right _ _
        have : G.dist u2 v2 = G.dist v2 u2 := G.dist_comm
        linarith
      · have t1 := dist_triangle hC U x2 z
        have t2 := dist_triangle hC U z v1
        have t3 := dist_triangle hC U v1 W
        have t4 := dist_triangle hC v1 w1 W
        have t5 := dist_triangle hC U u2 x2
        have hx2z : G.dist x2 z = G.dist z x2 := G.dist_comm
        have hUW : G.dist U W ≤ G.dist U u2 + G.dist u2 x2 + G.dist z x2 + G.dist z v1 +
            G.dist v1 w1 + G.dist w1 W := by linarith
        have hmax_le : G.dist V₀ W + G.dist U X ≤
            max (G.dist V₀ W + G.dist U X) (G.dist U V₀ + G.dist W X) := le_max_left _ _
        have hzx2_le : G.dist z x2 ≤ q := by omega
        omega
  have hcore : ∀ u v w x : V,
      G.dist u w + G.dist v x ≤ max (G.dist v w + G.dist u x) (G.dist u v + G.dist w x) + (4 * q + p) := by
    intro u v w x
    obtain ⟨v', w', x', hmt1, h1a, h1b, h1c⟩ := exists_quasi_median hC v w x
    obtain ⟨v'', u'', x'', hmt2, h2a, h2b, h2c⟩ := exists_quasi_median hC v u x
    have h1c' : G.dist v x = G.dist v v' + G.dist v' x' + G.dist x' x := by
      have c1 : G.dist v x = G.dist x v := G.dist_comm
      have c2 : G.dist x' x = G.dist x x' := G.dist_comm
      have c3 : G.dist v' x' = G.dist x' v' := G.dist_comm
      have c4 : G.dist v v' = G.dist v' v := G.dist_comm
      linarith
    have h2c' : G.dist v x = G.dist v v'' + G.dist v'' x'' + G.dist x'' x := by
      have c1 : G.dist v x = G.dist x v := G.dist_comm
      have c2 : G.dist x'' x = G.dist x x'' := G.dist_comm
      have c3 : G.dist v'' x'' = G.dist x'' v'' := G.dist_comm
      have c4 : G.dist v v'' = G.dist v'' v := G.dist_comm
      linarith
    by_cases hle : G.dist v v'' ≤ G.dist v v'
    · exact haux u v w x v' w' x' v'' u'' x'' hmt1 hmt2 h1a h1b h1c' h2a h2b h2c' hle
    · have h := haux w v u x v'' u'' x'' v' w' x' hmt2 hmt1 h2a h2b h2c' h1a h1b h1c' (by omega)
      have c1 : G.dist w u = G.dist u w := G.dist_comm
      have c2 : G.dist v w = G.dist w v := G.dist_comm
      have c3 : G.dist v u = G.dist u v := G.dist_comm
      have c4 : G.dist w v = G.dist v w := G.dist_comm
      omega
  intro a b c d
  have s1 : G.dist a b = G.dist b a := G.dist_comm
  have s2 : G.dist a c = G.dist c a := G.dist_comm
  have s3 : G.dist a d = G.dist d a := G.dist_comm
  have s4 : G.dist b c = G.dist c b := G.dist_comm
  have s5 : G.dist b d = G.dist d b := G.dist_comm
  have s6 : G.dist c d = G.dist d c := G.dist_comm
  by_cases h1 : G.dist a c + G.dist b d ≤ G.dist a b + G.dist c d
  · by_cases h2 : G.dist a d + G.dist b c ≤ G.dist a b + G.dist c d
    · have := hcore a c b d; omega
    · omega
  · omega

-- === 1-subdivision ===

private lemma subdiv1_adj_inl {V : Type} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    ∃ e : G.edgeSet, (subdiv1 G).Adj (Sum.inl u) (Sum.inr e) ∧ (subdiv1 G).Adj (Sum.inr e) (Sum.inl v) := by
  refine ⟨⟨s(u, v), h⟩, ?_, ?_⟩ <;> simp [subdiv1]

private lemma subdiv1_connected {V : Type} {G : SimpleGraph V} (hC : G.Connected) :
    (subdiv1 G).Connected := by
  have hreach_inl : ∀ u v : V, (subdiv1 G).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨p⟩ := hC u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      obtain ⟨e, h1, h2⟩ := subdiv1_adj_inl hab
      exact (h1.reachable.trans h2.reachable).trans ih
  have hreach_inr : ∀ e : G.edgeSet, ∃ v : V, (subdiv1 G).Adj (Sum.inr e) (Sum.inl v) := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, by simp [subdiv1]⟩
  have : Nonempty (V ⊕ G.edgeSet) :=
    let ⟨v₀⟩ := hC.nonempty
    ⟨Sum.inl v₀⟩
  refine ⟨fun a b => ?_⟩
  cases a with
  | inl u =>
    cases b with
    | inl v => exact hreach_inl u v
    | inr e => obtain ⟨v, hv⟩ := hreach_inr e; exact (hreach_inl u v).trans hv.symm.reachable
  | inr e =>
    obtain ⟨u, hu⟩ := hreach_inr e
    cases b with
    | inl v => exact hu.reachable.trans (hreach_inl u v)
    | inr f => obtain ⟨v, hv⟩ := hreach_inr f; exact (hu.reachable.trans (hreach_inl u v)).trans hv.symm.reachable

private lemma subdiv1_dist_inl {V : Type} {G : SimpleGraph V} (hC : G.Connected) (u v : V) :
    (subdiv1 G).dist (Sum.inl u) (Sum.inl v) = 2 * G.dist u v := by
  apply le_antisymm
  · have hle : ∀ {x y : V} (p : G.Walk x y), (subdiv1 G).dist (Sum.inl x) (Sum.inl y) ≤ 2 * p.length := by
      intro x y p
      induction p with
      | nil => simp
      | @cons a b c hab q ih =>
        obtain ⟨e, h1, h2⟩ := subdiv1_adj_inl hab
        have hsC := subdiv1_connected hC
        have ht := dist_triangle hsC (Sum.inl a) (Sum.inr e) (Sum.inl c)
        have ht2 := dist_triangle hsC (Sum.inr e) (Sum.inl b) (Sum.inl c)
        simp only [SimpleGraph.Walk.length_cons]
        rw [adj_dist_one h1, adj_dist_one h2] at *
        omega
    obtain ⟨p, hp⟩ := exists_dist_walk hC u v
    exact (hle p).trans_eq (by rw [hp])
  · have hwalk : ∀ (n : ℕ) (a b : V ⊕ G.edgeSet) (p : (subdiv1 G).Walk a b),
        p.length = n → ∀ u v, a = Sum.inl u → b = Sum.inl v → 2 * G.dist u v ≤ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro a b p hlen u v ha hb
        subst ha hb
        cases p with
        | nil => simp
        | @cons _ y _ hxy q =>
          cases y with
          | inl _ => cases hxy
          | inr e =>
            cases q with
            | @cons _ w _ hyw r =>
              cases w with
              | inr _ => cases hyw
              | inl u' =>
                simp only [SimpleGraph.Walk.length_cons] at hlen
                have hr := ih r.length (by omega) (Sum.inl u') (Sum.inl v) r rfl u' v rfl rfl
                by_cases heq : u = u'
                · subst heq; omega
                · have hadj : G.Adj u u' := by
                    have hmem1 : u ∈ e.1 := hxy
                    have hmem2 : u' ∈ e.1 := hyw
                    rcases e with ⟨e₀, he₀⟩
                    induction e₀ using Sym2.ind with
                    | _ p₁ p₂ =>
                      simp only [Sym2.mem_iff] at hmem1 hmem2
                      rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
                      · exact (heq rfl).elim
                      · exact he₀
                      · exact he₀.symm
                      · exact (heq rfl).elim
                  have ht := dist_triangle hC u u' v
                  rw [adj_dist_one hadj] at ht
                  omega
    obtain ⟨p, hp⟩ := exists_dist_walk (subdiv1_connected hC) (Sum.inl u) (Sum.inl v)
    rw [← hp]
    exact hwalk p.length _ _ p rfl u v rfl rfl

private lemma subdiv1_near_inl {V : Type} {G : SimpleGraph V} (hC : G.Connected)
    (a b : V ⊕ G.edgeSet) (hne : a ≠ b) :
    ∃ u : V, (subdiv1 G).dist a (Sum.inl u) ≤ 1 ∧
      (subdiv1 G).dist a b = (subdiv1 G).dist a (Sum.inl u) + (subdiv1 G).dist (Sum.inl u) b := by
  cases a with
  | inl u => exact ⟨u, by simp, by simp⟩
  | inr e =>
    obtain ⟨p, hp⟩ := exists_dist_walk (subdiv1_connected hC) (Sum.inr e) b
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ y _ hxy q =>
      cases y with
      | inr _ => cases hxy
      | inl u =>
        refine ⟨u, (adj_dist_one hxy).le, ?_⟩
        have hmem : Sum.inl u ∈ (SimpleGraph.Walk.cons hxy q).support :=
          List.mem_cons_of_mem _ q.start_mem_support
        exact (dist_on_shortest_walk (SimpleGraph.Walk.cons hxy q) hp hmem).symm

private lemma walk_dist_eq {V : Type} {G : SimpleGraph V} (hC : G.Connected) {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i ∧ G.dist (p.getVert i) v = p.length - i := by
  have hup : ∀ j ≤ p.length, G.dist u (p.getVert j) ≤ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := dist_triangle hC u (p.getVert j) (p.getVert (j + 1))
      have ha := adj_dist_one (p.adj_getVert_succ (by omega : j < p.length))
      have := ih (by omega); omega
  have hdn : ∀ j ≤ p.length, G.dist (p.getVert j) v ≤ p.length - j := by
    intro j hj
    obtain ⟨m, hm⟩ : ∃ m, j + m = p.length := ⟨p.length - j, by omega⟩
    induction m generalizing j with
    | zero =>
      have : j = p.length := by omega
      subst this; simp [p.getVert_length]
    | succ m ih =>
      have ht := dist_triangle hC (p.getVert j) (p.getVert (j + 1)) v
      have ha := adj_dist_one (p.adj_getVert_succ (by omega : j < p.length))
      have := ih (j + 1) (by omega) (by omega); omega
  have hsum := dist_on_shortest_walk p hp (p.getVert_mem_support i)
  have := hup i hi
  have := hdn i hi
  omega

private lemma walk_subdist_eq {V : Type} {G : SimpleGraph V} (hC : G.Connected) {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hstep : ∀ a b, a ≤ b → b ≤ p.length → G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
    intro a b hab hb
    obtain ⟨m, hm⟩ : ∃ m, a + m = b := ⟨b - a, by omega⟩
    induction m generalizing b with
    | zero =>
      have : b = a := by omega
      subst this; simp
    | succ m ih =>
      have ht := dist_triangle hC (p.getVert a) (p.getVert (b - 1)) (p.getVert b)
      have ha := adj_dist_one (p.adj_getVert_succ (by omega : b - 1 < p.length))
      rw [show b - 1 + 1 = b by omega] at ha
      have := ih (b - 1) (by omega) (by omega) (by omega)
      omega
  have hi := (walk_dist_eq hC p hp (by omega : i ≤ p.length)).1
  have hjn := (walk_dist_eq hC p hp hj).2
  have h1 := hstep i j hij hj
  have ht1 := dist_triangle hC u (p.getVert i) (p.getVert j)
  have ht2 := dist_triangle hC u (p.getVert j) v
  omega

private lemma subdiv1_bow {V : Type} (G : SimpleGraph V) (l m : ℕ)
    (hC : G.Connected) (hB : BowMetric G l m) :
    (subdiv1 G).Connected ∧ BowMetric (subdiv1 G) (2 * l + 2) (2 * m + 4) := by
  have hsC := subdiv1_connected hC
  refine ⟨hsC, ?_⟩
  intro x' u' v' y' hxu hvy hgt
  by_cases hx_eq : x' = u'
  · subst hx_eq; simp at *; omega
  by_cases hy_eq : y' = v'
  · subst hy_eq; simp at *; omega
  obtain ⟨x, hxx', hxx_in⟩ := subdiv1_near_inl hC x' u' hx_eq
  obtain ⟨y, hyy', hyy_in⟩ := subdiv1_near_inl hC y' v' hy_eq
  have hvv'_in : (subdiv1 G).dist v' y' = (subdiv1 G).dist v' (Sum.inl y) + (subdiv1 G).dist (Sum.inl y) y' := by
    have := (subdiv1 G).dist_comm (u := y') (v := v')
    have := (subdiv1 G).dist_comm (u := y') (v := Sum.inl y)
    have := (subdiv1 G).dist_comm (u := Sum.inl y) (v := v')
    omega
  obtain ⟨pu, hpu⟩ := exists_dist_walk hsC u' v'
  have hpu_ge : 3 ≤ pu.length := by omega
  have hu_pick : ∃ (i : ℕ) (u : V), i ≤ 1 ∧ pu.getVert i = Sum.inl u := by
    cases u' with
    | inl u => exact ⟨0, u, Nat.zero_le 1, by simp⟩
    | inr e =>
      have hadj : (subdiv1 G).Adj (Sum.inr e) (pu.getVert 1) := by
        simpa using pu.adj_getVert_succ (by omega : 0 < pu.length)
      cases h1 : pu.getVert 1 with
      | inr _ => rw [h1] at hadj; cases hadj
      | inl u => exact ⟨1, u, le_rfl, h1⟩
  have hv_pick : ∃ (j : ℕ) (v : V), pu.length - 1 ≤ j ∧ j ≤ pu.length ∧ pu.getVert j = Sum.inl v := by
    cases v' with
    | inl v => exact ⟨pu.length, v, Nat.sub_le _ _, le_rfl, pu.getVert_length⟩
    | inr f =>
      have hadj : (subdiv1 G).Adj (pu.getVert (pu.length - 1)) (Sum.inr f) := by
        have h := pu.adj_getVert_succ (by omega : pu.length - 1 < pu.length)
        rwa [show pu.length - 1 + 1 = pu.length by omega, pu.getVert_length] at h
      cases h1 : pu.getVert (pu.length - 1) with
      | inr _ => rw [h1] at hadj; cases hadj
      | inl v => exact ⟨pu.length - 1, v, le_rfl, Nat.sub_le _ _, h1⟩
  obtain ⟨i, u, hi_le, hu_eq⟩ := hu_pick
  obtain ⟨j, v, hj_ge, hj_le, hv_eq⟩ := hv_pick
  have hij : i ≤ j := by omega
  have hd_u := walk_dist_eq hsC pu hpu (by omega : i ≤ pu.length)
  have hd_v := walk_dist_eq hsC pu hpu hj_le
  have hd_uv := walk_subdist_eq hsC pu hpu hij hj_le
  rw [hu_eq] at hd_u hd_uv
  rw [hv_eq] at hd_v hd_uv
  have hd_eq : ∀ a b : V, (subdiv1 G).dist (Sum.inl a) (Sum.inl b) = 2 * G.dist a b :=
    subdiv1_dist_inl hC
  have hx_u : (subdiv1 G).dist x' (Sum.inl u) = (subdiv1 G).dist x' u' + (subdiv1 G).dist u' (Sum.inl u) := by
    have ht1 := dist_triangle hsC x' (Sum.inl u) v'
    have ht2 := dist_triangle hsC x' u' (Sum.inl u)
    omega
  have hv_y : (subdiv1 G).dist (Sum.inl v) y' = (subdiv1 G).dist (Sum.inl v) v' + (subdiv1 G).dist v' y' := by
    have ht1 := dist_triangle hsC u' (Sum.inl v) y'
    have ht2 := dist_triangle hsC (Sum.inl v) v' y'
    omega
  have hxu_add : (subdiv1 G).dist (Sum.inl x) (Sum.inl u) =
      (subdiv1 G).dist (Sum.inl x) u' + (subdiv1 G).dist u' (Sum.inl u) := by
    have ht1 := dist_triangle hsC x' (Sum.inl x) (Sum.inl u)
    have ht2 := dist_triangle hsC (Sum.inl x) u' (Sum.inl u)
    omega
  have hvy_add : (subdiv1 G).dist (Sum.inl v) (Sum.inl y) =
      (subdiv1 G).dist (Sum.inl v) v' + (subdiv1 G).dist v' (Sum.inl y) := by
    have ht1 := dist_triangle hsC (Sum.inl v) (Sum.inl y) y'
    have ht2 := dist_triangle hsC (Sum.inl v) v' (Sum.inl y)
    have := (subdiv1 G).dist_comm (u := y') (v := Sum.inl y)
    omega
  have h_xv : (subdiv1 G).dist (Sum.inl x) (Sum.inl v) =
      (subdiv1 G).dist (Sum.inl x) (Sum.inl u) + (subdiv1 G).dist (Sum.inl u) (Sum.inl v) := by
    have ht1 := dist_triangle hsC x' (Sum.inl x) (Sum.inl v)
    have ht2 := dist_triangle hsC x' (Sum.inl v) v'
    have ht3 := dist_triangle hsC (Sum.inl x) (Sum.inl u) (Sum.inl v)
    omega
  have h_uy : (subdiv1 G).dist (Sum.inl u) (Sum.inl y) =
      (subdiv1 G).dist (Sum.inl u) (Sum.inl v) + (subdiv1 G).dist (Sum.inl v) (Sum.inl y) := by
    have ht1 := dist_triangle hsC u' (Sum.inl y) y'
    have ht2 := dist_triangle hsC u' (Sum.inl u) (Sum.inl y)
    have ht3 := dist_triangle hsC (Sum.inl u) (Sum.inl v) (Sum.inl y)
    have := (subdiv1 G).dist_comm (u := y') (v := Sum.inl y)
    omega
  have h1 := hd_eq x u; have h2 := hd_eq u v; have h3 := hd_eq v y; have h4 := hd_eq x y
  have h5 := hd_eq x v; have h6 := hd_eq u y
  have h_bow := hB x u v y (by omega) (by omega) (by omega)
  have ht_xy1 := dist_triangle hsC (Sum.inl x) x' (Sum.inl y)
  have ht_xy2 := dist_triangle hsC x' y' (Sum.inl y)
  have := (subdiv1 G).dist_comm (u := x') (v := Sum.inl x)
  have := (subdiv1 G).dist_comm (u := y') (v := Sum.inl y)
  omega

-- === Counterexample to published lm:1-subdiv constant (2l+2, 2m+2) ===

private def d8 : Fin 8 → Fin 8 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 2 | 0, 4 => 1 | 0, 5 => 2 | 0, 6 => 3 | 0, 7 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 2 | 1, 5 => 3 | 1, 6 => 4 | 1, 7 => 3
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 3 | 2, 6 => 3 | 2, 7 => 2
  | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, 6 => 2 | 3, 7 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, 7 => 2
  | 5, 0 => 2 | 5, 1 => 3 | 5, 2 => 3 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 1 | 5, 7 => 2
  | 6, 0 => 3 | 6, 1 => 4 | 6, 2 => 3 | 6, 3 => 2 | 6, 4 => 2 | 6, 5 => 1 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 3 | 7, 1 => 3 | 7, 2 => 2 | 7, 3 => 1 | 7, 4 => 2 | 7, 5 => 2 | 7, 6 => 1 | 7, 7 => 0

private lemma dist_ge_of_lip {V : Type} {G : SimpleGraph V} {a b : V}
    (hreach : G.Reachable a b) (f : V → ℕ) (h0 : f a = 0)
    (hlip : ∀ x y : V, G.Adj x y → f y ≤ f x + 1) : f b ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  have hwalk : ∀ {x y : V} (q : G.Walk x y), f y ≤ f x + q.length := by
    intro x y q
    induction q with
    | nil => simp
    | @cons u v w huv r ih =>
      have := hlip u v huv
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have := hwalk p
  omega

private instance instDecTwoC5Adj : DecidableRel twoC5.Adj := fun a b => by
  unfold twoC5; infer_instance

private lemma d8_lip : ∀ s a b : Fin 8, twoC5.Adj a b → d8 s b ≤ d8 s a + 1 := by
  intro s a b hab
  have hcheck : ((List.finRange 8).all fun s =>
      (List.finRange 8).all fun a =>
      (List.finRange 8).all fun b =>
        !(decide (twoC5.Adj a b)) || decide (d8 s b ≤ d8 s a + 1)) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck s (List.mem_finRange s)
  rw [List.all_eq_true] at h1
  have h2 := h1 a (List.mem_finRange a)
  rw [List.all_eq_true] at h2
  have h3 := h2 b (List.mem_finRange b)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3
  exact h3.resolve_left (by simp [hab])

private lemma d8_diag : ∀ s : Fin 8, d8 s s = 0 := by
  decide

private lemma d8_step : ∀ u v : Fin 8, 0 < d8 u v → ∃ w : Fin 8, twoC5.Adj u w ∧ d8 w v + 1 = d8 u v := by
  intro u v h
  have hcheck : ((List.finRange 8).all fun u =>
      (List.finRange 8).all fun v =>
        !(decide (0 < d8 u v)) ||
        (List.finRange 8).any fun w => decide (twoC5.Adj u w) && (d8 w v + 1 == d8 u v)) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck u (List.mem_finRange u)
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_finRange v)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  rcases h2 with hno | ⟨w, _, hw, hdw⟩
  · exact (hno h).elim
  · exact ⟨w, hw, hdw⟩

private lemma d8_symm : ∀ a b : Fin 8, d8 a b = d8 b a := by
  decide

private def checkBow10 : Bool :=
  (List.finRange 8).all fun u =>
  (List.finRange 8).all fun v =>
  (List.finRange 8).all fun w =>
  (List.finRange 8).all fun x =>
    (!(d8 u w == d8 u v + d8 v w) || !(d8 v x == d8 v w + d8 w x) ||
     !(1 < d8 v w) || (d8 u v + d8 v w + d8 w x ≤ d8 u x))

private lemma checkBow10_true : checkBow10 = true := by
  decide

private lemma d8_bow10 : ∀ u v w x : Fin 8,
    d8 u w = d8 u v + d8 v w → d8 v x = d8 v w + d8 w x → 1 < d8 v w →
    d8 u v + d8 v w + d8 w x ≤ d8 u x := by
  intro u v w x h1 h2 hgt
  have h := checkBow10_true
  unfold checkBow10 at h
  rw [List.all_eq_true] at h
  have hu := h u (List.mem_finRange u)
  rw [List.all_eq_true] at hu
  have hv := hu v (List.mem_finRange v)
  rw [List.all_eq_true] at hv
  have hw := hv w (List.mem_finRange w)
  rw [List.all_eq_true] at hw
  have hx := hw x (List.mem_finRange x)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_false_iff_not,
    decide_eq_true_eq] at hx
  rcases hx with ((h1' | h2') | h3') | h4'
  · exact (h1' h1).elim
  · exact (h2' h2).elim
  · exact (h3' hgt).elim
  · exact h4'

private lemma d8_eq_zero : ∀ u v : Fin 8, d8 u v = 0 → u = v := by
  decide

private lemma twoC5_dist_eq (u v : Fin 8) : twoC5.Reachable u v ∧ twoC5.dist u v = d8 u v := by
  have hle : ∀ n u v, d8 u v = n → ∃ p : twoC5.Walk u v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro u v h
      have heq := d8_eq_zero u v h
      subst heq
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      intro u v h
      obtain ⟨w, hw, hdw⟩ := d8_step u v (by omega)
      obtain ⟨q, hq⟩ := ih w v (by omega)
      exact ⟨.cons hw q, by simp [hq]⟩
  obtain ⟨p, hp⟩ := hle (d8 u v) u v rfl
  have hr : twoC5.Reachable u v := p.reachable
  have hlo : d8 u v ≤ twoC5.dist u v :=
    dist_ge_of_lip hr (fun w => d8 u w) (d8_diag u) (d8_lip u)
  have hhi : twoC5.dist u v ≤ d8 u v := (twoC5.dist_le p).trans_eq hp
  exact ⟨hr, le_antisymm hhi hlo⟩

private def potVert (u : Fin 8) : Fin 8 ⊕ twoC5.edgeSet → ℕ
  | Sum.inl w => 2 * d8 u w
  | Sum.inr e => 1 + 2 * Sym2.lift ⟨fun a b => min (d8 u a) (d8 u b), fun _ _ => Nat.min_comm _ _⟩ e.1

private lemma potVert_lip (u : Fin 8) : ∀ a b : Fin 8 ⊕ twoC5.edgeSet,
    (subdiv1 twoC5).Adj a b → potVert u b ≤ potVert u a + 1 := by
  intro a b hab
  cases a with
  | inl x =>
    cases b with
    | inl _ => cases hab
    | inr e =>
      have hmem : x ∈ e.1 := hab
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ p q =>
        simp only [Sym2.mem_iff] at hmem
        simp only [potVert, Sym2.lift_mk]
        rcases hmem with rfl | rfl <;> omega
  | inr e =>
    cases b with
    | inr _ => cases hab
    | inl x =>
      have hmem : x ∈ e.1 := hab
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ p q =>
        simp only [Sym2.mem_iff] at hmem
        simp only [potVert, Sym2.lift_mk]
        have h1 := d8_lip u p q he₀
        have h2 := d8_lip u q p he₀.symm
        rcases hmem with rfl | rfl <;> omega

private def potEdge (a₀ b₀ : Fin 8) (_hab₀ : twoC5.Adj a₀ b₀) : Fin 8 ⊕ twoC5.edgeSet → ℕ
  | Sum.inl w => 1 + 2 * min (d8 a₀ w) (d8 b₀ w)
  | Sum.inr e =>
    if e.1 = s(a₀, b₀) then 0
    else 2 + 2 * Sym2.lift ⟨fun p q => min (min (d8 a₀ p) (d8 b₀ p)) (min (d8 a₀ q) (d8 b₀ q)),
      fun _ _ => Nat.min_comm _ _⟩ e.1

private lemma potEdge_lip (a₀ b₀ : Fin 8) (hab₀ : twoC5.Adj a₀ b₀) :
    ∀ a b : Fin 8 ⊕ twoC5.edgeSet, (subdiv1 twoC5).Adj a b →
      potEdge a₀ b₀ hab₀ b ≤ potEdge a₀ b₀ hab₀ a + 1 := by
  intro a b hab
  cases a with
  | inl x =>
    cases b with
    | inl _ => cases hab
    | inr e =>
      have hmem : x ∈ e.1 := hab
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ p q =>
        simp only [potEdge, Sym2.lift_mk]
        by_cases heq : s(p, q) = s(a₀, b₀)
        · simp only [heq, if_true]; omega
        · simp only [heq, if_false]
          simp only [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl <;> omega
  | inr e =>
    cases b with
    | inr _ => cases hab
    | inl x =>
      have hmem : x ∈ e.1 := hab
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ p q =>
        simp only [potEdge, Sym2.lift_mk]
        simp only [Sym2.mem_iff] at hmem
        by_cases heq : s(p, q) = s(a₀, b₀)
        · simp only [heq, if_true]
          have hx : x ∈ s(a₀, b₀) := by rw [← heq]; exact Sym2.mem_iff.mpr hmem
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> simp [d8_diag]
        · simp only [heq, if_false]
          have h1a := d8_lip a₀ p q he₀
          have h2a := d8_lip a₀ q p he₀.symm
          have h1b := d8_lip b₀ p q he₀
          have h2b := d8_lip b₀ q p he₀.symm
          rcases hmem with rfl | rfl <;> omega

private lemma twoC5_counterexample :
    twoC5.Connected ∧ BowMetric twoC5 1 0 ∧ ¬ BowMetric (subdiv1 twoC5) 4 2 := by
  have hC : twoC5.Connected := by
    have : Nonempty (Fin 8) := ⟨0⟩
    exact ⟨fun u v => (twoC5_dist_eq u v).1⟩
  have hB : BowMetric twoC5 1 0 := by
    intro u v w x h1 h2 hgt
    rw [(twoC5_dist_eq u w).2, (twoC5_dist_eq u v).2, (twoC5_dist_eq v w).2] at h1
    rw [(twoC5_dist_eq v x).2, (twoC5_dist_eq v w).2, (twoC5_dist_eq w x).2] at h2
    rw [(twoC5_dist_eq v w).2] at hgt
    rw [(twoC5_dist_eq u v).2, (twoC5_dist_eq v w).2, (twoC5_dist_eq w x).2, (twoC5_dist_eq u x).2]
    have := d8_bow10 u v w x h1 h2 hgt
    omega
  refine ⟨hC, hB, ?_⟩
  intro hsub
  have hsC := subdiv1_connected hC
  have h01 : twoC5.Adj 0 1 := by simp [twoC5]
  have h12 : twoC5.Adj 1 2 := by simp [twoC5]
  have h23 : twoC5.Adj 2 3 := by simp [twoC5]
  have h37 : twoC5.Adj 3 7 := by simp [twoC5]
  have h67 : twoC5.Adj 6 7 := by simp [twoC5]
  have h56 : twoC5.Adj 5 6 := by simp [twoC5]
  have h04 : twoC5.Adj 0 4 := by simp [twoC5]
  have h45 : twoC5.Adj 4 5 := by simp [twoC5]
  let x' : Fin 8 ⊕ twoC5.edgeSet := Sum.inr ⟨s(0, 1), h01⟩
  let u' : Fin 8 ⊕ twoC5.edgeSet := Sum.inl 2
  let v' : Fin 8 ⊕ twoC5.edgeSet := Sum.inr ⟨s(6, 7), h67⟩
  let y' : Fin 8 ⊕ twoC5.edgeSet := Sum.inr ⟨s(5, 6), h56⟩
  let e12 : twoC5.edgeSet := ⟨s(1, 2), h12⟩
  let e23 : twoC5.edgeSet := ⟨s(2, 3), h23⟩
  let e37 : twoC5.edgeSet := ⟨s(3, 7), h37⟩
  let e04 : twoC5.edgeSet := ⟨s(0, 4), h04⟩
  let e45 : twoC5.edgeSet := ⟨s(4, 5), h45⟩
  let w_xu : (subdiv1 twoC5).Walk x' u' :=
    .cons (by simp [subdiv1, x'] : (subdiv1 twoC5).Adj x' (Sum.inl 1))
      (.cons (by simp [subdiv1, e12] : (subdiv1 twoC5).Adj (Sum.inl 1) (Sum.inr e12))
        (.cons (by simp [subdiv1, e12, u'] : (subdiv1 twoC5).Adj (Sum.inr e12) u') .nil))
  let w_uv : (subdiv1 twoC5).Walk u' v' :=
    .cons (by simp [subdiv1, u', e23] : (subdiv1 twoC5).Adj u' (Sum.inr e23))
      (.cons (by simp [subdiv1, e23] : (subdiv1 twoC5).Adj (Sum.inr e23) (Sum.inl 3))
        (.cons (by simp [subdiv1, e37] : (subdiv1 twoC5).Adj (Sum.inl 3) (Sum.inr e37))
          (.cons (by simp [subdiv1, e37] : (subdiv1 twoC5).Adj (Sum.inr e37) (Sum.inl 7))
            (.cons (by simp [subdiv1, v'] : (subdiv1 twoC5).Adj (Sum.inl 7) v') .nil))))
  let w_vy : (subdiv1 twoC5).Walk v' y' :=
    .cons (by simp [subdiv1, v'] : (subdiv1 twoC5).Adj v' (Sum.inl 6))
      (.cons (by simp [subdiv1, y'] : (subdiv1 twoC5).Adj (Sum.inl 6) y') .nil)
  let w_xy : (subdiv1 twoC5).Walk x' y' :=
    .cons (by simp [subdiv1, x'] : (subdiv1 twoC5).Adj x' (Sum.inl 0))
      (.cons (by simp [subdiv1, e04] : (subdiv1 twoC5).Adj (Sum.inl 0) (Sum.inr e04))
        (.cons (by simp [subdiv1, e04] : (subdiv1 twoC5).Adj (Sum.inr e04) (Sum.inl 4))
          (.cons (by simp [subdiv1, e45] : (subdiv1 twoC5).Adj (Sum.inl 4) (Sum.inr e45))
            (.cons (by simp [subdiv1, e45] : (subdiv1 twoC5).Adj (Sum.inr e45) (Sum.inl 5))
              (.cons (by simp [subdiv1, y'] : (subdiv1 twoC5).Adj (Sum.inl 5) y') .nil)))))
  have h_xu_le : (subdiv1 twoC5).dist x' u' ≤ 3 :=
    ((subdiv1 twoC5).dist_le w_xu).trans_eq rfl
  have h_uv_le : (subdiv1 twoC5).dist u' v' ≤ 5 :=
    ((subdiv1 twoC5).dist_le w_uv).trans_eq rfl
  have h_vy_le : (subdiv1 twoC5).dist v' y' ≤ 2 :=
    ((subdiv1 twoC5).dist_le w_vy).trans_eq rfl
  have h_xy_le : (subdiv1 twoC5).dist x' y' ≤ 6 :=
    ((subdiv1 twoC5).dist_le w_xy).trans_eq rfl
  have h_xu_ge : 3 ≤ (subdiv1 twoC5).dist x' u' := by
    have h := dist_ge_of_lip (hsC x' u') (potEdge 0 1 h01) (by simp [potEdge, x']) (potEdge_lip 0 1 h01)
    simpa [potEdge, u', d8] using h
  have h_xv_ge : 8 ≤ (subdiv1 twoC5).dist x' v' := by
    have h := dist_ge_of_lip (hsC x' v') (potEdge 0 1 h01) (by simp [potEdge, x']) (potEdge_lip 0 1 h01)
    have hne : s((6 : Fin 8), 7) ≠ s(0, 1) := by decide
    simpa [potEdge, v', hne, d8] using h
  have h_uv_ge : 5 ≤ (subdiv1 twoC5).dist u' v' := by
    have h := dist_ge_of_lip (hsC u' v') (potVert 2) (by simp [potVert, u', d8]) (potVert_lip 2)
    simpa [potVert, v', d8] using h
  have h_uy_ge : 7 ≤ (subdiv1 twoC5).dist u' y' := by
    have h := dist_ge_of_lip (hsC u' y') (potVert 2) (by simp [potVert, u', d8]) (potVert_lip 2)
    simpa [potVert, y', d8] using h
  have h_vy_ge : 2 ≤ (subdiv1 twoC5).dist v' y' := by
    have h := dist_ge_of_lip (hsC v' y') (potEdge 6 7 h67) (by simp [potEdge, v']) (potEdge_lip 6 7 h67)
    have hne : s((5 : Fin 8), 6) ≠ s(6, 7) := by decide
    simpa [potEdge, y', hne, d8] using h
  have ht_xv := dist_triangle hsC x' u' v'
  have ht_uy := dist_triangle hsC u' v' y'
  have hviol := hsub x' u' v' y' (by omega) (by omega) (by omega)
  omega

-- === Line graph of bipartite graph ===

private lemma bip_walk_parity {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v) {u v : V} (p : G.Walk u v) :
    (p.length % 2 = 0) ↔ col u = col v := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hne : col a ≠ col b := hcol a b hab
    simp only [SimpleGraph.Walk.length_cons]
    cases ha : col a <;> cases hb : col b <;> cases hc : col c <;> simp_all <;> omega

private lemma bip_dist_parity {V : Type} {G : SimpleGraph V} (hC : G.Connected)
    {col : V → Bool} (hcol : ∀ u v, G.Adj u v → col u ≠ col v) {u v : V} (k : ℕ)
    (hreach : ∃ p : G.Walk u v, p.length = k) :
    G.dist u v % 2 = k % 2 := by
  obtain ⟨p, hp⟩ := hreach
  obtain ⟨q, hq⟩ := exists_dist_walk hC u v
  have h1 := bip_walk_parity hcol p
  have h2 := bip_walk_parity hcol q
  rw [hp] at h1; rw [hq] at h2
  by_cases hp0 : k % 2 = 0
  · have hq0 : G.dist u v % 2 = 0 := h2.mpr (h1.mp hp0)
    omega
  · have hq1 : ¬ (G.dist u v % 2 = 0) := fun hq0 => hp0 (h1.mpr (h2.mp hq0))
    omega

private lemma lineGraph_reachable_walk {V : Type} {G : SimpleGraph V} {a b : V}
    (q : G.Walk a b) (e₁ e₂ : G.edgeSet) (ha : a ∈ e₁.1) (hb : b ∈ e₂.1) :
    (lineGraph G).Reachable e₁ e₂ := by
  induction q generalizing e₁ with
  | nil =>
    by_cases h : e₁ = e₂
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show (lineGraph G).Adj e₁ e₂ from ⟨h, _, ha, hb⟩)
  | @cons x y z hxy r ih =>
    let em : G.edgeSet := ⟨s(x, y), hxy⟩
    have hstep : (lineGraph G).Reachable e₁ em := by
      by_cases h : e₁ = em
      · exact h ▸ SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (show (lineGraph G).Adj e₁ em from ⟨h, x, ha, by simp [em]⟩)
    exact hstep.trans (ih em (by simp [em]) hb)

private lemma lineGraph_dist_le_add_one {V : Type} {G : SimpleGraph V} (hC : G.Connected)
    (e₁ e₂ : G.edgeSet) (u v : V) (hu : u ∈ e₁.1) (hv : v ∈ e₂.1) :
    (lineGraph G).dist e₁ e₂ ≤ G.dist u v + 1 := by
  obtain ⟨p, hp⟩ := exists_dist_walk hC u v
  rw [← hp]
  clear hp
  induction p generalizing e₁ with
  | nil =>
    by_cases h : e₁ = e₂
    · subst h; simp
    · have hadj : (lineGraph G).Adj e₁ e₂ := ⟨h, _, hu, hv⟩
      rw [SimpleGraph.Walk.length_nil, adj_dist_one hadj]
  | @cons a b c hab q ih =>
    let em : G.edgeSet := ⟨s(a, b), hab⟩
    have ha_m : a ∈ em.1 := by simp [em]
    have hb_m : b ∈ em.1 := by simp [em]
    have hstep : (lineGraph G).dist e₁ em ≤ 1 := by
      by_cases h : e₁ = em
      · subst h; simp
      · exact ((lineGraph G).dist_le (SimpleGraph.Walk.cons ⟨h, a, hu, ha_m⟩ .nil))
    have hrest := ih em hb_m hv
    have hreach : (lineGraph G).Reachable e₁ em := by
      by_cases h : e₁ = em
      · exact h ▸ SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (show (lineGraph G).Adj e₁ em from ⟨h, a, hu, ha_m⟩)
    have hreach2 : (lineGraph G).Reachable em e₂ :=
      lineGraph_reachable_walk q em e₂ hb_m hv
    have ht := dist_tri_reach hreach hreach2
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma mem_edge_dist_le_one {V : Type} {G : SimpleGraph V}
    (e : G.edgeSet) (x y : V) (hx : x ∈ e.1) (hy : y ∈ e.1) : G.dist x y ≤ 1 := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact (adj_dist_one he₀).le
    · exact (adj_dist_one he₀.symm).le
    · simp

private lemma mem_edge_reachable {V : Type} {G : SimpleGraph V}
    (e : G.edgeSet) (x y : V) (hx : x ∈ e.1) (hy : y ∈ e.1) : G.Reachable x y := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable he₀
    · exact SimpleGraph.Adj.reachable he₀.symm
    · exact SimpleGraph.Reachable.refl _

private lemma graph_reachable_of_lg_walk {V : Type} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (q : (lineGraph G).Walk e₁ e₂)
    {u v : V} (hu : u ∈ e₁.1) (hv : v ∈ e₂.1) : G.Reachable u v := by
  induction q generalizing u with
  | nil => exact mem_edge_reachable _ _ _ hu hv
  | @cons a b c hab r ih =>
    obtain ⟨_, w, hwa, hwb⟩ := hab
    exact (mem_edge_reachable a u w hu hwa).trans (ih hwb hv)

private lemma dist_le_lineGraph_add_one {V : Type} {G : SimpleGraph V}
    (e₁ e₂ : G.edgeSet) (u v : V) (hu : u ∈ e₁.1) (hv : v ∈ e₂.1)
    (hreach : (lineGraph G).Reachable e₁ e₂) :
    G.dist u v ≤ (lineGraph G).dist e₁ e₂ + 1 := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  clear hp hreach
  induction p generalizing u with
  | nil => exact mem_edge_dist_le_one _ _ _ hu hv
  | @cons a b c hab q ih =>
    rcases hab.2 with ⟨w, hwa, hwb⟩
    have h1 := mem_edge_dist_le_one a u w hu hwa
    have h2 := ih w hwb hv
    have hr1 := mem_edge_reachable a u w hu hwa
    have hr2 := graph_reachable_of_lg_walk q hwb hv
    have ht := dist_tri_reach hr1 hr2
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma lineGraph_connected {V : Type} {G : SimpleGraph V} (hC : G.Connected)
    (e₁ e₂ : G.edgeSet) : (lineGraph G).Reachable e₁ e₂ := by
  obtain ⟨u, hu⟩ : ∃ u, u ∈ e₁.1 := by
    rcases e₁ with ⟨e, _⟩; induction e using Sym2.ind with | _ a _ => exact ⟨a, by simp⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∈ e₂.1 := by
    rcases e₂ with ⟨e, _⟩; induction e using Sym2.ind with | _ a _ => exact ⟨a, by simp⟩
  obtain ⟨p⟩ := hC u v
  exact lineGraph_reachable_walk p e₁ e₂ hu hv

private lemma other_end {V : Type} {G : SimpleGraph V} (e : G.edgeSet) {u : V} (hu : u ∈ e.1) :
    ∃ v : V, e.1 = s(u, v) ∧ G.Adj u v := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨b, rfl, he₀⟩
    · exact ⟨a, Sym2.eq_swap, he₀.symm⟩

private lemma lineGraph_bip_geodesic {V : Type} {G : SimpleGraph V} (hC : G.Connected)
    {col : V → Bool} (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (e_u e_y : G.edgeSet) (p : (lineGraph G).Walk e_u e_y)
    (hp : p.length = (lineGraph G).dist e_u e_y) (hpos : 1 ≤ p.length) :
    ∃ (ws : ℕ → V),
      ws 0 ∈ e_u.1 ∧
      (∀ i < p.length, ws i ∈ (p.getVert i).1 ∧ ws i ∈ (p.getVert (i + 1)).1) ∧
      (∀ i < p.length, G.Adj (ws i) (ws (i + 1))) ∧
      ws p.length ∈ e_y.1 ∧
      (∀ i j, i ≤ j → j ≤ p.length → G.dist (ws i) (ws j) = j - i) := by
  have hpick : ∀ i : ℕ, i < p.length → ∃ w : V, w ∈ (p.getVert i).1 ∧ w ∈ (p.getVert (i + 1)).1 := by
    intro i hi
    obtain ⟨_, w, h1, h2⟩ := p.adj_getVert_succ hi
    exact ⟨w, h1, h2⟩
  choose w hw using hpick
  have hw_adj : ∀ i (hi : i + 1 < p.length), G.Adj (w i (by omega)) (w (i + 1) hi) := by
    intro i hi
    have hmem1 : w i (by omega) ∈ (p.getVert (i + 1)).1 := (hw i (by omega)).2
    have hmem2 : w (i + 1) hi ∈ (p.getVert (i + 1)).1 := (hw (i + 1) hi).1
    have hne : w i (by omega) ≠ w (i + 1) hi := by
      intro heq
      have hne_e : p.getVert i ≠ p.getVert (i + 2) := by
        intro heqe
        have hd1 : (lineGraph G).dist e_u (p.getVert i) ≤ i := by
          have hs : ∀ j ≤ p.length, (lineGraph G).dist e_u (p.getVert j) ≤ j := by
            intro j hj
            induction j with
            | zero => simp
            | succ j ih =>
              have ht := dist_tri_reach (lineGraph_connected hC e_u (p.getVert j))
                (lineGraph_connected hC (p.getVert j) (p.getVert (j + 1)))
              have h1 := adj_dist_one (p.adj_getVert_succ (by omega : j < p.length))
              have := ih (by omega); omega
          exact hs i (by omega)
        have hd2 : (lineGraph G).dist (p.getVert (i + 2)) e_y ≤ p.length - (i + 2) := by
          have hs : ∀ j ≤ p.length, (lineGraph G).dist (p.getVert j) e_y ≤ p.length - j := by
            intro j hj
            obtain ⟨m, hm⟩ : ∃ m, j + m = p.length := ⟨p.length - j, by omega⟩
            induction m generalizing j with
            | zero =>
              have : j = p.length := by omega
              subst this; simp [p.getVert_length]
            | succ m ih =>
              have ht := dist_tri_reach (lineGraph_connected hC (p.getVert j) (p.getVert (j + 1)))
                (lineGraph_connected hC (p.getVert (j + 1)) e_y)
              have h1 := adj_dist_one (p.adj_getVert_succ (by omega : j < p.length))
              have := ih (j + 1) (by omega) (by omega); omega
          exact hs (i + 2) (by omega)
        have ht := dist_tri_reach (lineGraph_connected hC e_u (p.getVert i))
          (lineGraph_connected hC (p.getVert i) e_y)
        have hdeq : (lineGraph G).dist (p.getVert i) e_y = (lineGraph G).dist (p.getVert (i + 2)) e_y := by
          rw [heqe]
        omega
      have hadj_sc : (lineGraph G).Adj (p.getVert i) (p.getVert (i + 2)) :=
        ⟨hne_e, w i (by omega), (hw i (by omega)).1, heq ▸ (hw (i + 1) hi).2⟩
      have hs1 : ∀ j ≤ p.length, (lineGraph G).dist e_u (p.getVert j) ≤ j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have ht := dist_tri_reach (lineGraph_connected hC e_u (p.getVert j))
            (lineGraph_connected hC (p.getVert j) (p.getVert (j + 1)))
          have h1 := adj_dist_one (p.adj_getVert_succ (by omega : j < p.length))
          have := ih (by omega); omega
      have hs2 : ∀ j ≤ p.length, (lineGraph G).dist (p.getVert j) e_y ≤ p.length - j := by
        intro j hj
        obtain ⟨m, hm⟩ : ∃ m, j + m = p.length := ⟨p.length - j, by omega⟩
        induction m generalizing j with
        | zero =>
          have : j = p.length := by omega
          subst this; simp [p.getVert_length]
        | succ m ih =>
          have ht := dist_tri_reach (lineGraph_connected hC (p.getVert j) (p.getVert (j + 1)))
            (lineGraph_connected hC (p.getVert (j + 1)) e_y)
          have h1 := adj_dist_one (p.adj_getVert_succ (by omega : j < p.length))
          have := ih (j + 1) (by omega) (by omega); omega
      have ht1 := dist_tri_reach (lineGraph_connected hC e_u (p.getVert i))
        (lineGraph_connected hC (p.getVert i) e_y)
      have ht2 := dist_tri_reach (lineGraph_connected hC (p.getVert i) (p.getVert (i + 2)))
        (lineGraph_connected hC (p.getVert (i + 2)) e_y)
      rw [adj_dist_one hadj_sc] at ht2
      have := hs1 i (by omega); have := hs2 (i + 2) (by omega); omega
    rcases he : p.getVert (i + 1) with ⟨e, hge⟩
    rw [he] at hmem1 hmem2
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hmem1 hmem2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1, h2]; exact hge
      · rw [h1, h2]; exact hge.symm
      · exact (hne (h1.trans h2.symm)).elim
  have hlast_mem : w (p.length - 1) (by omega) ∈ e_y.1 := by
    have := (hw (p.length - 1) (by omega)).2
    rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at this
  obtain ⟨y_end, hey_eq, hadj_end⟩ := other_end e_y hlast_mem
  have hy_mem : y_end ∈ e_y.1 := by simp [hey_eq]
  have h0_mem : w 0 (by omega) ∈ e_u.1 := by
    have := (hw 0 (by omega)).1; simpa using this
  let ws : ℕ → V := fun i =>
    if hi : i < p.length then w i hi else y_end
  have hws_adj : ∀ i (hi : i < p.length), G.Adj (ws i) (ws (i + 1)) := by
    intro i hi
    by_cases h1 : i + 1 < p.length
    · simp only [ws, dif_pos hi, dif_pos h1]
      exact hw_adj i h1
    · have heqi : i = p.length - 1 := by omega
      subst heqi
      simp only [ws, dif_pos hi, dif_neg (by omega : ¬ (p.length - 1 + 1 < p.length))]
      exact hadj_end
  have hws_step : ∀ i j, i ≤ j → j ≤ p.length → G.dist (ws i) (ws j) ≤ j - i := by
    intro i j hij hj
    obtain ⟨m, hm⟩ : ∃ m, i + m = j := ⟨j - i, by omega⟩
    induction m generalizing j with
    | zero =>
      have : j = i := by omega
      subst this; simp
    | succ m ih =>
      have ht := dist_triangle hC (ws i) (ws (j - 1)) (ws j)
      have ha : G.Adj (ws (j - 1)) (ws j) := by
        have := hws_adj (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this
      have := ih (j - 1) (by omega) (by omega) (by omega)
      rw [adj_dist_one ha] at ht; omega
  have hws_walk : ∀ i j, i ≤ j → j ≤ p.length → ∃ r : G.Walk (ws i) (ws j), r.length = j - i := by
    intro i j hij hj
    obtain ⟨m, hm⟩ : ∃ m, i + m = j := ⟨j - i, by omega⟩
    induction m generalizing j with
    | zero =>
      have : j = i := by omega
      subst this; exact ⟨.nil, by simp⟩
    | succ m ih =>
      obtain ⟨r, hr⟩ := ih (j - 1) (by omega) (by omega) (by omega)
      have ha : G.Adj (ws (j - 1)) (ws j) := by
        have := hws_adj (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this
      exact ⟨r.append (.cons ha .nil), by simp [hr]; omega⟩
  have hfull_eq : G.dist (ws 0) (ws p.length) = p.length := by
    have hle := hws_step 0 p.length (Nat.zero_le _) le_rfl
    have hge : p.length ≤ G.dist (ws 0) (ws p.length) + 1 := by
      have := lineGraph_dist_le_add_one hC e_u e_y (ws 0) (ws p.length)
        (by dsimp [ws]; rw [dif_pos (by omega : 0 < p.length)]; exact h0_mem)
        (by dsimp [ws]; rw [dif_neg (Nat.lt_irrefl _)]; exact hy_mem)
      omega
    obtain ⟨r, hr⟩ := hws_walk 0 p.length (Nat.zero_le _) le_rfl
    have hpar := bip_dist_parity hC hcol p.length ⟨r, hr⟩
    omega
  refine ⟨ws, by dsimp [ws]; rw [dif_pos (by omega : 0 < p.length)]; exact h0_mem,
    fun i hi => by dsimp [ws]; rw [dif_pos hi]; exact hw i hi,
    hws_adj, by dsimp [ws]; rw [dif_neg (Nat.lt_irrefl _)]; exact hy_mem, ?_⟩
  intro i j hij hj
  have h1 := hws_step 0 i (Nat.zero_le _) (by omega)
  have h2 := hws_step i j hij hj
  have h3 := hws_step j p.length hj le_rfl
  have ht1 := dist_triangle hC (ws 0) (ws i) (ws j)
  have ht2 := dist_triangle hC (ws 0) (ws j) (ws p.length)
  omega

private lemma lineGraph_bip_bow {V : Type} (G : SimpleGraph V) (l m : ℕ)
    (hC : G.Connected) (hBip : IsBipartite G) (hl : 0 < l) (hB : BowMetric G l m) :
    BowMetric (lineGraph G) (l - 1) (m + 2) := by
  obtain ⟨col, hcol⟩ := hBip
  intro e_u e_x e_y e_v h1 h2 hgt
  set a := (lineGraph G).dist e_u e_x
  set b := (lineGraph G).dist e_x e_y
  set c := (lineGraph G).dist e_y e_v
  have hb_pos : 1 ≤ b := by omega
  by_cases ha0 : a = 0
  · have : e_u = e_x := ((lineGraph G).dist_eq_zero_iff_eq_or_not_reachable.mp ha0).resolve_right
      (not_not.mpr (lineGraph_connected hC e_u e_x))
    subst this; omega
  by_cases hc0 : c = 0
  · have : e_y = e_v := ((lineGraph G).dist_eq_zero_iff_eq_or_not_reachable.mp hc0).resolve_right
      (not_not.mpr (lineGraph_connected hC e_y e_v))
    subst this; omega
  have ha_pos : 1 ≤ a := by omega
  have hc_pos : 1 ≤ c := by omega
  -- Construct shortest path e_u -> e_x -> e_y in lineGraph G
  obtain ⟨pu, hpu⟩ := (lineGraph_connected hC e_u e_x).exists_walk_length_eq_dist
  obtain ⟨pm, hpm⟩ := (lineGraph_connected hC e_x e_y).exists_walk_length_eq_dist
  obtain ⟨pv, hpv⟩ := (lineGraph_connected hC e_y e_v).exists_walk_length_eq_dist
  let P1 := pu.append pm
  have hP1 : P1.length = (lineGraph G).dist e_u e_y := by
    rw [SimpleGraph.Walk.length_append, hpu, hpm]; omega
  obtain ⟨w1, hw1_0, hw1_mem, hw1_adj, hw1_end, hw1_dist⟩ :=
    lineGraph_bip_geodesic hC hcol e_u e_y P1 hP1 (by simp [P1, hpu, hpm]; omega)
  have hP1_len : P1.length = a + b := by
    rw [SimpleGraph.Walk.length_append, hpu, hpm]
  have hP1_a : P1.getVert a = e_x := by
    change (pu.append pm).getVert a = e_x
    rw [SimpleGraph.Walk.getVert_append]
    split_ifs with hlt
    · omega
    · rw [show a - pu.length = 0 by omega]; exact pm.getVert_zero
  have hP1_am1 : w1 (a - 1) ∈ e_x.1 := by
    have := (hw1_mem (a - 1) (by omega)).2
    rwa [show a - 1 + 1 = a by omega, hP1_a] at this
  have hP1_a_mem : w1 a ∈ e_x.1 := by
    have := (hw1_mem a (by omega)).1; rwa [hP1_a] at this
  have hP1_end1 : w1 (a + b - 1) ∈ e_y.1 := by
    have := (hw1_mem (a + b - 1) (by omega)).2
    rwa [show a + b - 1 + 1 = P1.length by omega, P1.getVert_length] at this
  have hP1_end2 : w1 (a + b) ∈ e_y.1 := by rwa [← hP1_len]
  -- Construct shortest path e_v -> e_y -> e_x in lineGraph G
  let P2 := pv.reverse.append pm.reverse
  have hP2 : P2.length = (lineGraph G).dist e_v e_x := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_reverse, hpv, hpm]
    have := (lineGraph G).dist_comm (u := e_x) (v := e_v)
    omega
  obtain ⟨w2, hw2_0, hw2_mem, hw2_adj, hw2_end, hw2_dist⟩ :=
    lineGraph_bip_geodesic hC hcol e_v e_x P2 hP2 (by simp [P2, hpv, hpm]; omega)
  have hP2_len : P2.length = c + b := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_reverse, hpv, hpm]
  have hP2_c : P2.getVert c = e_y := by
    change (pv.reverse.append pm.reverse).getVert c = e_y
    rw [SimpleGraph.Walk.getVert_append]
    split_ifs with hlt
    · rw [SimpleGraph.Walk.length_reverse, hpv] at hlt; omega
    · rw [show c - pv.reverse.length = 0 by rw [SimpleGraph.Walk.length_reverse, hpv]; omega]; exact pm.reverse.getVert_zero
  have hP2_cm1 : w2 (c - 1) ∈ e_y.1 := by
    have := (hw2_mem (c - 1) (by omega)).2
    rwa [show c - 1 + 1 = c by omega, hP2_c] at this
  have hP2_c_mem : w2 c ∈ e_y.1 := by
    have := (hw2_mem c (by omega)).1; rwa [hP2_c] at this
  have hP2_end1 : w2 (c + b - 1) ∈ e_x.1 := by
    have := (hw2_mem (c + b - 1) (by omega)).2
    rwa [show c + b - 1 + 1 = P2.length by omega, P2.getVert_length] at this
  have hP2_end2 : w2 (c + b) ∈ e_x.1 := by rwa [← hP2_len]
  -- Uniqueness of minimum-distance endpoints (x₀ ∈ e_x, y₀ ∈ e_y with d(x₀, y₀) = b - 1)
  have hd_x_y : G.dist (w1 a) (w1 (a + b - 1)) = b - 1 := by
    have := hw1_dist a (a + b - 1) (by omega) (by omega); omega
  have hd_x'_y' : G.dist (w2 (c + b - 1)) (w2 c) = b - 1 := by
    have := hw2_dist c (c + b - 1) (by omega) (by omega)
    have := G.dist_comm (u := w2 c) (v := w2 (c + b - 1)); omega
  have hd_lo : ∀ p ∈ e_x.1, ∀ q ∈ e_y.1, b - 1 ≤ G.dist p q := by
    intro p hp q hq
    have := lineGraph_dist_le_add_one hC e_x e_y p q hp hq; omega
  have h_ex_eq : e_x.1 = s(w1 (a - 1), w1 a) := by
    have hadj : G.Adj (w1 (a - 1)) (w1 a) := by
      have := hw1_adj (a - 1) (by omega); rwa [show a - 1 + 1 = a by omega] at this
    exact (other_end e_x hP1_am1).elim fun z ⟨hz, _⟩ => by
      have hm : w1 a ∈ s(w1 (a - 1), z) := hz ▸ hP1_a_mem
      rw [Sym2.mem_iff] at hm
      rcases hm with heq | heq
      · exact (hadj.ne heq.symm).elim
      · rw [heq]; exact hz
  have h_ey_eq : e_y.1 = s(w1 (a + b - 1), w1 (a + b)) := by
    have hadj : G.Adj (w1 (a + b - 1)) (w1 (a + b)) := by
      have := hw1_adj (a + b - 1) (by omega); rwa [show a + b - 1 + 1 = a + b by omega] at this
    exact (other_end e_y hP1_end1).elim fun z ⟨hz, _⟩ => by
      have hm : w1 (a + b) ∈ s(w1 (a + b - 1), z) := hz ▸ hP1_end2
      rw [Sym2.mem_iff] at hm
      rcases hm with heq | heq
      · exact (hadj.ne heq.symm).elim
      · rw [heq]; exact hz
  have h_x_match : w2 (c + b) = w1 (a - 1) := by
    have hm_x : w2 (c + b - 1) ∈ s(w1 (a - 1), w1 a) := h_ex_eq ▸ hP2_end1
    have hm_y : w2 c ∈ s(w1 (a + b - 1), w1 (a + b)) := h_ey_eq ▸ hP2_c_mem
    have hm_x2 : w2 (c + b) ∈ s(w1 (a - 1), w1 a) := h_ex_eq ▸ hP2_end2
    have hne_w2 : w2 (c + b - 1) ≠ w2 (c + b) := by
      have := hw2_adj (c + b - 1) (by omega)
      rw [show c + b - 1 + 1 = c + b by omega] at this; exact this.ne
    have hd_far : G.dist (w1 (a - 1)) (w1 (a + b)) = b + 1 := by
      have := hw1_dist (a - 1) (a + b) (by omega) (by omega); omega
    have h_not_am1 : w2 (c + b - 1) ≠ w1 (a - 1) := by
      intro heq
      rw [Sym2.mem_iff] at hm_y
      rcases hm_y with hy1 | hy2
      · have h1 := hw1_dist (a - 1) (a + b - 1) (by omega) (by omega)
        rw [heq, hy1] at hd_x'_y'; omega
      · rw [heq, hy2] at hd_x'_y'; omega
    rw [Sym2.mem_iff] at hm_x hm_x2
    have h_is_a : w2 (c + b - 1) = w1 a := hm_x.resolve_left h_not_am1
    rw [h_is_a] at hne_w2
    exact hm_x2.resolve_right hne_w2.symm
  have h_y_match : w2 (c - 1) = w1 (a + b) := by
    have hm_y1 : w2 c ∈ s(w1 (a + b - 1), w1 (a + b)) := h_ey_eq ▸ hP2_c_mem
    have hm_y2 : w2 (c - 1) ∈ s(w1 (a + b - 1), w1 (a + b)) := h_ey_eq ▸ hP2_cm1
    have hne_w2 : w2 (c - 1) ≠ w2 c := by
      have := hw2_adj (c - 1) (by omega)
      rw [show c - 1 + 1 = c by omega] at this; exact this.ne
    have hd_far : G.dist (w1 (a - 1)) (w1 (a + b)) = b + 1 := by
      have := hw1_dist (a - 1) (a + b) (by omega) (by omega); omega
    have h_not_end2 : w2 c ≠ w1 (a + b) := by
      intro heq
      have h_x_eq : w2 (c + b - 1) = w1 a := by
        have hm_x : w2 (c + b - 1) ∈ s(w1 (a - 1), w1 a) := h_ex_eq ▸ hP2_end1
        have hm_x2 : w2 (c + b) ∈ s(w1 (a - 1), w1 a) := h_ex_eq ▸ hP2_end2
        have hne_x : w2 (c + b - 1) ≠ w2 (c + b) := by
          have := hw2_adj (c + b - 1) (by omega)
          rw [show c + b - 1 + 1 = c + b by omega] at this; exact this.ne
        rw [h_x_match] at hne_x
        rw [Sym2.mem_iff] at hm_x
        exact hm_x.resolve_left hne_x
      have h1 := hw1_dist a (a + b) (by omega) (by omega)
      rw [h_x_eq, heq] at hd_x'_y'; omega
    rw [Sym2.mem_iff] at hm_y1 hm_y2
    have h_is_end1 : w2 c = w1 (a + b - 1) := hm_y1.resolve_right h_not_end2
    rw [h_is_end1] at hne_w2
    exact hm_y2.resolve_left hne_w2
  -- Apply BowMetric G l m to (u, x, y, v) = (w1 0, w1 (a - 1), w1 (a + b), w2 0)!
  let u := w1 0
  let x := w1 (a - 1)
  let y := w1 (a + b)
  let v := w2 0
  have hux : G.dist u x = a - 1 := by have := hw1_dist 0 (a - 1) (Nat.zero_le _) (by omega); omega
  have hxy : G.dist x y = b + 1 := by
    have h := hw1_dist (a - 1) (a + b) (by omega) (by omega)
    change G.dist x y = a + b - (a - 1) at h
    omega
  have huy : G.dist u y = a + b := by have := hw1_dist 0 (a + b) (Nat.zero_le _) (by omega); omega
  have hyv : G.dist y v = c - 1 := by
    have := hw2_dist 0 (c - 1) (Nat.zero_le _) (by omega)
    rw [h_y_match, G.dist_comm] at this; omega
  have hxv : G.dist x v = b + c := by
    have h := hw2_dist 0 (c + b) (Nat.zero_le _) (by omega)
    rw [h_x_match, G.dist_comm] at h
    change G.dist x v = c + b - 0 at h
    omega
  have hbow := hB u x y v (by omega) (by omega) (by omega)
  have hfinal := dist_le_lineGraph_add_one e_u e_v u v hw1_0 hw2_0 (lineGraph_connected hC e_u e_v)
  omega

-- === Reduction theorem ===

private lemma isBipartite_subdiv1 {V : Type} (G : SimpleGraph V) : IsBipartite (subdiv1 G) :=
  ⟨fun a => match a with | Sum.inl _ => false | Sum.inr _ => true,
   fun a b h => by cases a <;> cases b <;> simp_all [subdiv1]⟩

private lemma hyp_of_lineGraph_subdiv1 {V : Type} (G : SimpleGraph V) (d₂ : ℕ)
    (hC : G.Connected) (hH : IsHyperbolic2 (lineGraph (subdiv1 G)) d₂) :
    IsHyperbolic2 G ((d₂ + 4) / 2) := by
  intro a b c d
  by_cases hsub : Subsingleton V
  · have : a = b := Subsingleton.elim a b
    have : c = d := Subsingleton.elim c d
    subst_vars; simp
  have hsC := subdiv1_connected hC
  have h_inc : ∀ v : V, ∃ e : (subdiv1 G).edgeSet, Sum.inl v ∈ e.1 := by
    intro v
    have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p, hp⟩ := exists_dist_walk hC v w
    cases p with
    | nil => exact (hw rfl).elim
    | @cons _ u _ huv _ =>
      obtain ⟨e, he1, _⟩ := subdiv1_adj_inl huv
      exact ⟨⟨s(Sum.inl v, Sum.inr e), he1⟩, by simp⟩
  choose ea hea using h_inc
  have h1 := hH (ea a) (ea b) (ea c) (ea d)
  have hlo : ∀ x y : V, (subdiv1 G).dist (Sum.inl x) (Sum.inl y) ≤
      (lineGraph (subdiv1 G)).dist (ea x) (ea y) + 1 := fun x y =>
    dist_le_lineGraph_add_one (ea x) (ea y) (Sum.inl x) (Sum.inl y) (hea x) (hea y)
      (lineGraph_connected hsC (ea x) (ea y))
  have hhi : ∀ x y : V, (lineGraph (subdiv1 G)).dist (ea x) (ea y) ≤
      (subdiv1 G).dist (Sum.inl x) (Sum.inl y) + 1 := fun x y =>
    lineGraph_dist_le_add_one hsC (ea x) (ea y) (Sum.inl x) (Sum.inl y) (hea x) (hea y)
  have hd_eq : ∀ x y : V, (subdiv1 G).dist (Sum.inl x) (Sum.inl y) = 2 * G.dist x y :=
    subdiv1_dist_inl hC
  have := hlo a b; have := hlo c d
  have := hhi a c; have := hhi b d; have := hhi a d; have := hhi b c
  have := hd_eq a b; have := hd_eq c d; have := hd_eq a c
  have := hd_eq b d; have := hd_eq a d; have := hd_eq b c
  omega

end OMA.P_2411

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16548_c2.main :=
  ⟨fun V => @OMA.P_2411.bow_of_slim V,
   fun V => @OMA.P_2411.bow_of_hyp V,
   fun V G s d₂ hC => ⟨fun hS a b c d => by
      have h := @OMA.P_2411.hyp_of_slim_aux V G s hC hS a c b d
      rw [G.dist_comm (u := c) (v := b)] at h
      exact h,
      @OMA.P_2411.slim_of_hyp V G d₂ hC⟩,
   fun V => @OMA.P_2411.thin_of_bow_mt V,
   fun V G l m p q hC hM =>
     ⟨fun hT => @OMA.P_2411.hyp_of_thin_mt V G p q hC hM hT,
      fun hB =>
        let hh := @OMA.P_2411.hyp_of_thin_mt V G (max m (q + 2 * l)) q hC hM
          (@OMA.P_2411.thin_of_bow_mt V G l m q hC hB hM)
        ⟨hh, @OMA.P_2411.slim_of_hyp V G _ hC hh⟩⟩,
   ⟨fun V => @OMA.P_2411.subdiv1_bow V, OMA.P_2411.twoC5_counterexample⟩,
   fun V => @OMA.P_2411.lineGraph_bip_bow V,
   fun V G l m d₂ hC _ =>
     ⟨OMA.P_2411.isBipartite_subdiv1 G, @OMA.P_2411.hyp_of_lineGraph_subdiv1 V G d₂ hC⟩,
   fun l m g hred V G hC hB =>
     let ⟨hsC, hsB⟩ := @OMA.P_2411.subdiv1_bow V G l m hC hB
     let hbB := @OMA.P_2411.lineGraph_bip_bow _ (OMA.S_arxiv_2411_16548_c2.subdiv1 G) (2 * l + 2) (2 * m + 4)
       hsC (OMA.P_2411.isBipartite_subdiv1 G) (by omega) hsB
     @OMA.P_2411.hyp_of_lineGraph_subdiv1 V G g hC
       (hred _ (OMA.S_arxiv_2411_16548_c2.subdiv1 G) hsC (OMA.P_2411.isBipartite_subdiv1 G)
         (by simpa [show 2 * l + 2 - 1 = 2 * l + 1 by omega, show 2 * m + 4 + 2 = 2 * m + 6 by omega] using hbB))⟩
