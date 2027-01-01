import OMAStatements.S_mo_81919_c2
import Mathlib

namespace QuadProof
open OMA.S_mo_81919_c2 Finset

section General
variable {V : Type} {G : SimpleGraph V}

lemma sphere_finite (hG : InClass G) (v : V) (n : ℕ) : {w | G.dist v w = n}.Finite := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · refine (Set.finite_singleton v).subset fun w hw => ?_
    exact ((hG.1.dist_eq_zero_iff).1 hw).symm
  · exact Set.finite_of_ncard_pos (by rw [hG.2 v n h]; omega)

/-- The sphere as a finset. -/
noncomputable def sph (hG : InClass G) (v : V) (n : ℕ) : Finset V := (sphere_finite hG v n).toFinset

lemma mem_sph (hG : InClass G) {v w : V} {n : ℕ} : w ∈ sph hG v n ↔ G.dist v w = n := by
  simp [sph]

lemma card_sph (hG : InClass G) (v : V) {n : ℕ} (hn : 1 ≤ n) : (sph hG v n).card = 4 * n := by
  rw [← hG.2 v n hn, Set.ncard_eq_toFinset_card _ (sphere_finite hG v n)]; rfl

open Classical in
/-- Ordered adjacent pairs from radius `m` to radius `n`. -/
noncomputable def cnt (hG : InClass G) (v : V) (m n : ℕ) : ℕ :=
  ∑ w ∈ sph hG v m, ((sph hG v n).filter (fun x => G.Adj w x)).card

lemma cnt_comm (hG : InClass G) (v : V) (m n : ℕ) : cnt hG v m n = cnt hG v n m := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := sph hG v m) (t := sph hG v n) G.Adj
  unfold cnt
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [show (∑ w ∈ sph hG v m, ((sph hG v n).filter (fun x => G.Adj w x)).card) =
    ∑ w ∈ sph hG v n, ((sph hG v m).filter (fun x => G.Adj x w)).card by convert h]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  ext x
  simp [G.adj_comm]

lemma outward_eq (hG : InClass G) (v : V) (n : ℕ) : outward G v n = cnt hG v n (n + 1) := by
  classical
  unfold cnt outward
  rw [← card_sigma]
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_sph]
    exact ⟨h2, h3, h1⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ _ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨a, b⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_sph] at h
    exact ⟨(a, b), ⟨h.2.2, h.1, h.2.1⟩, rfl⟩

lemma inside_eq (hG : InClass G) (v : V) (n : ℕ) : 2 * inside G v n = cnt hG v n n := by
  classical
  have : Fintype {w | G.dist v w = n} := (sphere_finite hG v n).fintype
  unfold inside
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold cnt
  rw [sum_subtype (sph hG v n) (p := fun w => w ∈ {w | G.dist v w = n}) (fun x => mem_sph hG)
    (fun w => ((sph hG v n).filter (fun x => G.Adj w x)).card)]
  refine sum_congr rfl fun w _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hx
    exact mem_filter.2 ⟨(mem_sph hG).2 x.2, hx⟩
  · intro x _ y _ h; exact Subtype.ext h
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact ⟨⟨x, (mem_sph hG).1 h1⟩, by simpa [SimpleGraph.mem_neighborFinset] using h2, rfl⟩

/-- Every vertex on a sphere of positive radius has a neighbour one step closer to the centre. -/
lemma exists_pred (hG : InClass G) {v w : V} {n : ℕ} (h : G.dist v w = n + 1) :
    ∃ x, G.Adj w x ∧ G.dist v x = n := by
  obtain ⟨p, hp⟩ := hG.1.exists_walk_length_eq_dist w v
  rw [SimpleGraph.dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | @cons _ x _ hadj q =>
    refine ⟨x, hadj, ?_⟩
    have h1 : G.dist v x ≤ n := by
      rw [SimpleGraph.dist_comm]
      refine (SimpleGraph.dist_le q).trans ?_
      simp at hp; omega
    have h2 := hadj.diff_dist_adj (u := v)
    omega

lemma cnt_lower (hG : InClass G) (v : V) (n : ℕ) : 4 * (n + 1) ≤ cnt hG v n (n + 1) := by
  classical
  rw [cnt_comm, ← card_sph hG v (Nat.succ_pos n), card_eq_sum_ones]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨x, h1, h2⟩ := exists_pred hG ((mem_sph hG).1 hw)
  exact card_pos.2 ⟨x, mem_filter.2 ⟨(mem_sph hG).2 h2, h1⟩⟩

lemma degree_sum (hG : InClass G) (v : V) (n : ℕ) :
    cnt hG v (n + 1) n + cnt hG v (n + 1) (n + 1) + cnt hG v (n + 1) (n + 2) = 16 * (n + 1) := by
  classical
  unfold cnt
  rw [← sum_add_distrib, ← sum_add_distrib]
  rw [show 16 * (n + 1) = (sph hG v (n + 1)).card * 4 by rw [card_sph hG v (show 1 ≤ n + 1 by omega)]; ring]
  refine sum_const_nat fun w hw => ?_
  have hw' := (mem_sph hG).1 hw
  have h4 : (sph hG w 1).card = 4 := by simpa using card_sph hG w le_rfl
  rw [← card_union_of_disjoint, ← card_union_of_disjoint, ← h4]
  · congr 1
    ext x
    simp only [mem_union, mem_filter, mem_sph, SimpleGraph.dist_eq_one_iff_adj]
    constructor
    · rintro ((h | h) | h) <;> exact h.2
    · intro h
      have := h.diff_dist_adj (u := v)
      rw [hw'] at this
      rcases this with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h1, h⟩)
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl (Or.inl ⟨h1, h⟩)
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_union, mem_filter, mem_sph] at hx hx'
    omega
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_sph] at hx hx'
    omega

lemma general (hG : InClass G) (v : V) (n : ℕ) (hn : 1 ≤ n) :
    outward G v (n - 1) + 2 * inside G v n + outward G v n = 16 * n ∧
      4 * (n + 1) ≤ outward G v n ∧ outward G v n ≤ 12 * n ∧ inside G v n ≤ 4 * n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := degree_sum hG v m
  have h2 := cnt_lower hG v m
  have h3 := cnt_lower hG v (m + 1)
  have h4 := inside_eq hG v (m + 1)
  rw [cnt_comm] at h1
  rw [← outward_eq] at h1 h2 h3
  rw [← outward_eq, ← h4] at h1
  simp only [Nat.add_sub_cancel]
  omega

end General

/-! The square grid. -/

/-- The taxicab norm of a difference. -/
def taxi (u v : ℤ × ℤ) : ℕ := (v.1 - u.1).natAbs + (v.2 - u.2).natAbs

lemma grid_adj {u v : ℤ × ℤ} : grid.Adj u v ↔ taxi u v = 1 := by
  change |u.1 - v.1| + |u.2 - v.2| = 1 ↔ _
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  unfold taxi
  omega

lemma walk_lower {u v : ℤ × ℤ} (p : grid.Walk u v) : taxi u v ≤ p.length := by
  induction p with
  | nil => simp [taxi]
  | cons h q ih =>
    rw [grid_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    unfold taxi at *
    omega

lemma walk_upper (n : ℕ) : ∀ u v : ℤ × ℤ, taxi u v = n → ∃ p : grid.Walk u v, p.length = n := by
  induction n with
  | zero =>
    intro u v h
    have : u = v := by unfold taxi at h; ext <;> omega
    subst this
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro u v h
    obtain ⟨x, h1, h2⟩ : ∃ x, taxi u x = 1 ∧ taxi x v = n := by
      unfold taxi at *
      rcases lt_trichotomy u.1 v.1 with h3 | h3 | h3
      · exact ⟨(u.1 + 1, u.2), by simp, by simp only; omega⟩
      · rcases lt_trichotomy u.2 v.2 with h4 | h4 | h4
        · exact ⟨(u.1, u.2 + 1), by simp, by simp only; omega⟩
        · omega
        · exact ⟨(u.1, u.2 - 1), by simp, by simp only; omega⟩
      · exact ⟨(u.1 - 1, u.2), by simp, by simp only; omega⟩
    obtain ⟨p, hp⟩ := ih x v h2
    exact ⟨.cons (grid_adj.2 h1) p, by rw [SimpleGraph.Walk.length_cons, hp]⟩

lemma grid_conn : grid.Connected :=
  { preconnected := fun u v => ⟨(walk_upper _ u v rfl).choose⟩ }

lemma grid_dist (u v : ℤ × ℤ) : grid.dist u v = taxi u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := walk_upper _ u v rfl
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := grid_conn.exists_walk_length_eq_dist u v
    exact hp ▸ walk_lower p

lemma grid_sphere (v : ℤ × ℤ) (n : ℕ) (hn : 1 ≤ n) : {w | grid.dist v w = n}.ncard = 4 * n := by
  have hset : {w | grid.dist v w = n} =
      (((Finset.Icc (-(n : ℤ)) n).image (fun a => (v.1 + a, v.2 + (n - (a.natAbs : ℤ))))) ∪
        ((Finset.Icc (-(n : ℤ) + 1) (n - 1)).image (fun a => (v.1 + a, v.2 - (n - (a.natAbs : ℤ))))) : Finset (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, grid_dist, taxi, coe_union, coe_image, coe_Icc, Set.mem_union, Set.mem_image,
      Set.mem_Icc, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hb : v.2 ≤ b
      · exact Or.inl ⟨a - v.1, by omega, by omega, by omega⟩
      · exact Or.inr ⟨a - v.1, by omega, by omega, by omega⟩
    · rintro (⟨c, h1, h2, h3⟩ | ⟨c, h1, h2, h3⟩) <;> omega
  rw [hset, Set.ncard_coe_finset, card_union_of_disjoint, card_image_of_injective, card_image_of_injective,
    Int.card_Icc, Int.card_Icc]
  · omega
  · intro a b h; simp only [Prod.mk.injEq] at h; omega
  · intro a b h; simp only [Prod.mk.injEq] at h; omega
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_image, mem_Icc] at hx hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    omega

end QuadProof

theorem OMA.solution : type_of% @OMA.S_mo_81919_c2.main :=
  ⟨⟨QuadProof.grid_conn, QuadProof.grid_sphere⟩, fun _ _ hG v n hn => QuadProof.general hG v n hn⟩
