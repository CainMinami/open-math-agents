import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
Proof of Erdos64.erdos_64.R3.H2.R1.H1.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1:
Any C4-free graph with minDegree ≥ 3 and a vertex r such that G - r is bipartite with
at least 2 neighbors of r in each color class has at least 13 vertices, contradicting
Fintype.card V ≤ 12.
-/

open SimpleGraph Finset

private lemma mul_self_sub_eq (n : ℕ) : n * n - n = n * (n - 1) := by
  cases n with
  | zero => rfl
  | succ k => simp [Nat.mul_succ]

private lemma quad_ge_four_sub_six (x : ℕ) (hx : 2 ≤ x) : 4 * x ≤ x * (x - 1) + 6 := by
  rcases x with _ | _ | _ | k
  · omega
  · omega
  · decide
  · simp only [Nat.add_sub_cancel]
    nlinarith

private lemma arith_cherry (a b a0 b0 : ℕ) (ha0 : 2 ≤ a0) (hb0 : 2 ≤ b0)
    (ha0a : a0 ≤ a) (hb0b : b0 ≤ b)
    (h1 : 6 * a + b0 * (b0 - 1) ≤ b * (b - 1) + 4 * a0)
    (h2 : 6 * b + a0 * (a0 - 1) ≤ a * (a - 1) + 4 * b0) : 12 ≤ a + b := by
  by_contra hlt
  have hab : a + b ≤ 11 := by omega
  have hqa0 := quad_ge_four_sub_six a0 ha0
  have hqb0 := quad_ge_four_sub_six b0 hb0
  have hsum : 6 * (a + b) ≤ a * (a - 1) + b * (b - 1) + 12 := by omega
  have ha0_sq : 2 ≤ a0 * (a0 - 1) := Nat.mul_le_mul ha0 (show 1 ≤ a0 - 1 by omega)
  have hb0_sq : 2 ≤ b0 * (b0 - 1) := Nat.mul_le_mul hb0 (show 1 ≤ b0 - 1 by omega)
  have h2a : 2 * a + 2 ≤ b * (b - 1) := by omega
  have h2b : 2 * b + 2 ≤ a * (a - 1) := by omega
  have ha_le : a ≤ 9 := by omega
  have hb_le : b ≤ 9 := by omega
  have ha_ge : 2 ≤ a := by omega
  have hb_ge : 2 ≤ b := by omega
  interval_cases a <;> interval_cases b <;> omega

private lemma cherry_bound_side {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hsq : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    (A B : Finset V) (hrA : r ∉ A) (_hrB : r ∉ B)
    (hAdjB : ∀ x ∈ A, ∀ y, y ≠ r → G.Adj x y → y ∈ B) :
    6 * A.card + (B.filter (G.Adj r)).card * ((B.filter (G.Adj r)).card - 1) ≤
      B.card * (B.card - 1) + 4 * (A.filter (G.Adj r)).card := by
  let A0 := A.filter (G.Adj r)
  let B0 := B.filter (G.Adj r)
  let NB : V → Finset V := fun x => B.filter (G.Adj x)
  have hNB_deg : ∀ x ∈ A, (if G.Adj r x then 2 else 3) ≤ (NB x).card := by
    intro x hxA
    have hsub : G.neighborFinset x \ {r} ⊆ NB x := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyN, hyr⟩
      rw [G.mem_neighborFinset] at hyN
      rw [Finset.mem_singleton] at hyr
      exact Finset.mem_filter.mpr ⟨hAdjB x hxA y hyr hyN, hyN⟩
    have hcard_le := Finset.card_le_card hsub
    have hx_deg := hmin x
    by_cases hrx : G.Adj r x
    · simp only [hrx, ↓reduceIte]
      have hrmem : ({r} : Finset V) ⊆ G.neighborFinset x := by
        simp [G.mem_neighborFinset, hrx.symm]
      rw [Finset.card_sdiff_of_subset hrmem, G.card_neighborFinset_eq_degree,
        Finset.card_singleton] at hcard_le
      omega
    · simp only [hrx, ↓reduceIte]
      have hrnot : r ∉ G.neighborFinset x := by simp [G.mem_neighborFinset, G.adj_comm, hrx]
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hrnot,
        G.card_neighborFinset_eq_degree] at hcard_le
      omega
  let P : V → Finset (V × V) := fun x => (NB x).offDiag
  let P0 : Finset (V × V) := B0.offDiag
  have hP_sub : ∀ x ∈ A, P x ⊆ B.offDiag := by
    intro x _ p hp
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
  have hP0_sub : P0 ⊆ B.offDiag := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
  have hP_disj : Set.PairwiseDisjoint (A : Set V) P := by
    intro x1 hx1 x2 hx2 hne
    change Disjoint (P x1) (P x2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_offDiag.mp hp1 with ⟨h1a, h1b, hpne⟩
    rcases Finset.mem_offDiag.mp hp2 with ⟨h2a, h2b, _⟩
    exact hsq x1 p.1 x2 p.2 hne hpne
      (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h2a).2
      (Finset.mem_filter.mp h1b).2 (Finset.mem_filter.mp h2b).2
  have hdisj0 : Disjoint (A.biUnion P) P0 := by
    rw [Finset.disjoint_left]
    intro p hpA hp0
    rcases Finset.mem_biUnion.mp hpA with ⟨x, hxA, hpx⟩
    rcases Finset.mem_offDiag.mp hpx with ⟨h1a, h1b, hpne⟩
    rcases Finset.mem_offDiag.mp hp0 with ⟨h0a, h0b, _⟩
    have hxr : x ≠ r := fun h => hrA (h ▸ hxA)
    exact hsq x p.1 r p.2 hxr hpne
      (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h0a).2
      (Finset.mem_filter.mp h1b).2 (Finset.mem_filter.mp h0b).2
  have hunion_sub : A.biUnion P ∪ P0 ⊆ B.offDiag :=
    Finset.union_subset (Finset.biUnion_subset.mpr hP_sub) hP0_sub
  have hcard_tot := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hP_disj,
    Finset.offDiag_card, Finset.offDiag_card, mul_self_sub_eq, mul_self_sub_eq] at hcard_tot
  have hterm : ∀ x ∈ A, (if G.Adj r x then 2 else 6) ≤ (P x).card := by
    intro x hxA
    have hd := hNB_deg x hxA
    have hpc : (P x).card = (NB x).card * ((NB x).card - 1) := by
      rw [Finset.offDiag_card, mul_self_sub_eq]
    rw [hpc]
    by_cases hrx : G.Adj r x
    · simp only [hrx, ↓reduceIte] at hd ⊢
      exact Nat.mul_le_mul hd (show 1 ≤ (NB x).card - 1 by omega)
    · simp only [hrx, ↓reduceIte] at hd ⊢
      exact Nat.mul_le_mul hd (show 2 ≤ (NB x).card - 1 by omega)
  have hsum_lb : ∑ x ∈ A, (if G.Adj r x then 2 else 6) ≤ ∑ x ∈ A, (P x).card :=
    Finset.sum_le_sum hterm
  have hsum_eq : ∑ x ∈ A, (if G.Adj r x then 2 else 6) + 4 * A0.card = 6 * A.card := by
    have hsplit : ∑ x ∈ A, ((if G.Adj r x then 2 else 6) + (if G.Adj r x then 4 else 0)) =
        ∑ _x ∈ A, 6 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsplit
    have h4 : ∑ x ∈ A, (if G.Adj r x then 4 else 0) = 4 * A0.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; ring
    rw [h4] at hsplit
    omega
  dsimp only [A0, B0] at hcard_tot hsum_eq
  omega

private lemma card_ge_thirteen_of_bipartite_minus_r_c4_free {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hsq : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d)
    (color : V → Bool)
    (hcol : ∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v)
    (hF0 : 2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card)
    (hT0 : 2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card) :
    13 ≤ Fintype.card V := by
  let F : Finset V := (Finset.univ.erase r).filter (fun u => color u = false)
  let T : Finset V := (Finset.univ.erase r).filter (fun u => color u = true)
  have hrF : r ∉ F := by simp [F]
  have hrT : r ∉ T := by simp [T]
  have hFT_disj : Disjoint F T := by
    rw [Finset.disjoint_left]
    intro x hxF hxT
    have h1 := (Finset.mem_filter.mp hxF).2
    have h2 := (Finset.mem_filter.mp hxT).2
    rw [h1] at h2; cases h2
  have hcard_sum : F.card + T.card + 1 = Fintype.card V := by
    have hunion : F ∪ T = Finset.univ.erase r := by
      ext x
      simp only [F, T, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      cases color x <;> simp
    have h1 := Finset.card_union_of_disjoint hFT_disj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at h1
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  have hF_to_T : ∀ x ∈ F, ∀ y, y ≠ r → G.Adj x y → y ∈ T := by
    intro x hxF y hyr hxy
    have hxr : x ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hxF).1).1
    have hcx : color x = false := (Finset.mem_filter.mp hxF).2
    have hne := hcol x y hxr hyr hxy
    rw [hcx] at hne
    have hcy : color y = true := by cases h : color y <;> simp_all
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyr, Finset.mem_univ y⟩, hcy⟩
  have hT_to_F : ∀ x ∈ T, ∀ y, y ≠ r → G.Adj x y → y ∈ F := by
    intro x hxT y hyr hxy
    have hxr : x ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hxT).1).1
    have hcx : color x = true := (Finset.mem_filter.mp hxT).2
    have hne := hcol x y hxr hyr hxy
    rw [hcx] at hne
    have hcy : color y = false := by cases h : color y <;> simp_all
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyr, Finset.mem_univ y⟩, hcy⟩
  have hF0_eq : F.filter (G.Adj r) = Finset.univ.filter (fun u => G.Adj r u ∧ color u = false) := by
    ext u
    simp only [F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨⟨_, hc⟩, hru⟩; exact ⟨hru, hc⟩
    · rintro ⟨hru, hc⟩; exact ⟨⟨G.ne_of_adj hru.symm, hc⟩, hru⟩
  have hT0_eq : T.filter (G.Adj r) = Finset.univ.filter (fun u => G.Adj r u ∧ color u = true) := by
    ext u
    simp only [T, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨⟨_, hc⟩, hru⟩; exact ⟨hru, hc⟩
    · rintro ⟨hru, hc⟩; exact ⟨⟨G.ne_of_adj hru.symm, hc⟩, hru⟩
  have hb1 := cherry_bound_side G r hmin hsq F T hrF hrT hF_to_T
  have hb2 := cherry_bound_side G r hmin hsq T F hrT hrF hT_to_F
  rw [hF0_eq, hT0_eq] at hb1 hb2
  have ha0_le : (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card ≤ F.card := by
    rw [← hF0_eq]; exact Finset.card_filter_le _ _
  have hb0_le : (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card ≤ T.card := by
    rw [← hT0_eq]; exact Finset.card_filter_le _ _
  have h12 := arith_cherry F.card T.card
    (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card
    (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card
    hF0 hT0 ha0_le hb0_le hb1 hb2
  omega


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ r _ hle hmin _ _ _ hsq hcol _
  classical
  rcases hcol with ⟨color, hcol, hF0, hT0⟩
  have h13 := card_ge_thirteen_of_bipartite_minus_r_c4_free G r hmin hsq color hcol hF0 hT0
  omega
