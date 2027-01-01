import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1_H1_R1

-- Credit: @Qwert-ly

namespace OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1 (edge_sum round_cut)

/-!
# Low density cuts via closed walks and rooted adjacency patterns

An edge scores twice its probability of being uncut. A vertex with label
none uses its own fair coin. Rounding on two copies of every vertex turns
a score bound into a deterministic cut bound.

For an ordered edge xy, fix the two independent neighborhoods on opposite
sides. The saving over fair coins counts walks of length three from x to y,
in both orientations. Summing over xy counts closed four-step walks, also
counted by squared codegrees. H2 is the elementary lower bound for this
count. Apply Cauchy first to the degrees, then to codegrees on ordered
nonedges including the diagonal, since edges have codegree zero.

The resulting cubic excludes 500m ≤ 43N². H1 is the remaining extremal
estimate for the local cuts of Balogh, Clemen and Lidický, arXiv:2103.14179,
section 2.1. Roots may repeat, so the six positions also cover smaller
patterns. A linear error allows for pairs meeting the roots. The required
certificate for this estimate remains open here.
-/

private def weight (a b : Option Bool) : ℕ :=
  if a = none ∨ b = none then 1 else if a = b then 2 else 0

private noncomputable def score {V : Type} [Fintype V] (G : SimpleGraph V)
    (p : V → Option Bool) : ℕ :=
  ∑ u, ∑ v, if G.Adj u v then weight (p u) (p v) else 0

private lemma coin_count (a b : Option Bool) :
    (∑ i : Bool, ∑ j : Bool, if a.getD i = b.getD j then 1 else 0) =
      2 * weight a b := by
  have opts (x : Option Bool) : x = none ∨ x = some true ∨ x = some false := by
    cases x with
    | none => exact Or.inl rfl
    | some i => cases i <;> simp
  rcases opts a with rfl | rfl | rfl <;> rcases opts b with rfl | rfl | rfl <;>
    simp [weight]

private lemma round_score {V : Type} [Fintype V] (G : SimpleGraph V)
    (p : V → Option Bool) :
    ∃ d : V → Bool, 2 * (∑ u, ∑ v, if G.Adj u v ∧ d u = d v then 1 else 0) ≤
      score G p := by
  let c (z : V × Bool) := (p z.1).getD z.2
  obtain ⟨d, hd⟩ := round_cut G c
  have expand :
      (∑ u : V × Bool, ∑ v : V × Bool, if G.Adj u.1 v.1 ∧ c u = c v then 1 else 0) =
        2 * score G p := by
    simp only [Fintype.sum_prod_type, score, mul_sum]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    by_cases h : G.Adj u v
    · simp only [h, true_and, if_true]
      exact coin_count (p u) (p v)
    · simp [h]
  rw [expand, Fintype.card_bool, show (2 : ℕ) ^ 2 = 4 by rfl] at hd
  exact ⟨d, by omega⟩

private noncomputable def walks {V : Type} [Fintype V] (G : SimpleGraph V)
    (x y : V) : ℕ :=
  ∑ v, ∑ u, if G.Adj x u ∧ G.Adj u v ∧ G.Adj y v then 1 else 0

private lemma edge_score {V : Type} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (x y : V) (hxy : G.Adj x y) :
    ∃ p : V → Option Bool, score G p + 2 * walks G x y = 2 * G.edgeFinset.card := by
  let p (u : V) := if G.Adj x u then some true else if G.Adj y u then some false else none
  let w (u v : V) := if G.Adj x u ∧ G.Adj u v ∧ G.Adj y v then 1 else 0
  have tri {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) : ¬ G.Adj b c :=
    fun bc => ht {a,b,c} (is3Clique_triple_iff.mpr ⟨ab, ac, bc⟩)
  have per (u v : V) :
      (if G.Adj u v then weight (p u) (p v) else 0) + w u v + w v u =
        (if G.Adj u v then 1 else 0) := by
    by_cases h : G.Adj u v
    · have xu_yu := fun (hu : G.Adj x u) => tri hxy hu
      have xv_yv := fun (hv : G.Adj x v) => tri hxy hv
      have xu_xv := fun (hu : G.Adj x u) => tri hu.symm h
      have yu_yv := fun (hu : G.Adj y u) => tri hu.symm h
      by_cases xu : G.Adj x u <;> by_cases yu : G.Adj y u <;>
        by_cases xv : G.Adj x v <;> by_cases yv : G.Adj y v <;>
          first
          | exact (xu_yu xu yu).elim
          | exact (xv_yv xv yv).elim
          | exact (xu_xv xu xv).elim
          | exact (yu_yv yu yv).elim
          | simp [p, w, weight, h, h.symm, xu, yu, xv, yv]
    · have hr : ¬ G.Adj v u := fun ha => h ha.symm
      simp [w, h, hr]
  have total := sum_congr (s₁ := univ) rfl fun v _ =>
    sum_congr (s₁ := univ) rfl fun u _ => per v u
  have rev : (∑ v, ∑ u, w v u) = ∑ v, ∑ u, w u v := sum_comm
  simp only [sum_add_distrib, edge_sum] at total
  rw [rev] at total
  refine ⟨p, ?_⟩
  rw [two_mul, ← add_assoc]
  exact total

private lemma closed_walks {V : Type} [Fintype V] (G : SimpleGraph V) :
    (∑ x, ∑ y, if G.Adj x y then walks G x y else 0) =
      ∑ x, ∑ v, (∑ u, if G.Adj x u ∧ G.Adj u v then 1 else 0) ^ 2 := by
  have row (x y : V) :
      (if G.Adj x y then walks G x y else 0) =
        ∑ v, (if G.Adj x y ∧ G.Adj y v then 1 else 0) *
          (∑ u, if G.Adj x u ∧ G.Adj u v then 1 else 0) := by
    by_cases h : G.Adj x y
    · rw [if_pos h]
      unfold walks
      apply sum_congr rfl
      intro v _
      by_cases hv : G.Adj y v <;> simp [h, hv]
    · simp [h]
  simp only [row]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [pow_two, sum_mul]

-- After cancelling the positive edge count, translate the cubic to
-- t = 43d - 250e. Its coefficients in e and t are all positive.
private lemma density_gap (d e z q : ℕ) (he : 0 < e) (hz : e + z = d)
    (lo : e ^ 4 ≤ d * z * q) (hi : 50 * q + 4 * d * e ≤ 25 * e ^ 2) :
    43 * d < 250 * e := by
  have cubic : 50 * e ^ 3 + 4 * d ^ 3 + 25 * e ^ 2 * d ≤ 29 * e * d ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ he
    subst d
    nlinarith only [lo, Nat.mul_le_mul_left ((e + z) * z) hi]
  by_contra! h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
  have scaled : 50 * 43 ^ 3 * e ^ 3 + 4 * (43 * d) ^ 3 + 25 * 43 ^ 2 * e ^ 2 * (43 * d)
      ≤ 29 * 43 * e * (43 * d) ^ 2 := by
    nlinarith only [cubic]
  rw [ht] at scaled
  nlinarith only [scaled, pow_pos he 3, Nat.zero_le (t ^ 3),
    Nat.zero_le (e * t ^ 2), Nat.zero_le (e ^ 2 * t)]

def H1 : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let N := Fintype.card V
    let m := G.edgeFinset.card
    G.CliqueFree 3 → 43 * N ^ 2 < 500 * m → 25 * m ≤ 3 * N ^ 2 →
    10 * (∑ x, G.degree x ^ 2) + N ^ 3 < 15 * N * m →
    (∀ x y, G.Adj x y →
      25 * (∑ v, ∑ u, if G.Adj x u ∧ G.Adj u v ∧ G.Adj y v then 1 else 0) +
        2 * N ^ 2 < 25 * m) →
    ∃ (r : Fin 6 → V) (f : (Fin 6 → Bool) → Option Bool),
      let p := fun u => f (fun i => decide (G.Adj (r i) u))
      25 * (∑ u, ∑ v, if G.Adj u v then
        (if p u = none ∨ p v = none then 1 else if p u = p v then 2 else 0)
        else 0) ≤ 4 * N ^ 2 + C * N

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    let N := Fintype.card V
    let e := 2 * G.edgeFinset.card
    ∃ z : ℕ, e + z = N ^ 2 ∧
      e ^ 4 ≤ N ^ 2 * z * (∑ x, ∑ v, (∑ u, if G.Adj x u ∧ G.Adj u v then 1 else 0) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨C, cert⟩ moment k _hk
  refine ⟨k * C, ?_⟩
  intro V inst G N m hN ht hm hs
  by_contra! bad
  have lower (p : V → Option Bool) : 4 * (k + 1) * N ^ 2 < 25 * k * score G p := by
    obtain ⟨d, hd⟩ := round_score G p
    nlinarith only [bad d, Nat.mul_le_mul_left (25 * k) hd]
  have small (x y : V) (hxy : G.Adj x y) :
      25 * walks G x y + 2 * N ^ 2 < 25 * m := by
    obtain ⟨p, hp⟩ := edge_score G ht x y hxy
    change score G p + 2 * walks G x y = 2 * m at hp
    have strict : 4 * N ^ 2 < 25 * score G p := by
      have hmul : k * (4 * N ^ 2) < k * (25 * score G p) := by
        nlinarith only [lower p, Nat.zero_le (N ^ 2)]
      exact Nat.lt_of_mul_lt_mul_left hmul
    omega
  obtain ⟨z, hz, lo⟩ := moment V G ht
  rw [← closed_walks G] at lo
  have per (x y : V) :
      50 * (if G.Adj x y then walks G x y else 0) +
        4 * N ^ 2 * (if G.Adj x y then 1 else 0) ≤
        25 * (2 * m) * (if G.Adj x y then 1 else 0) := by
    by_cases h : G.Adj x y
    · have hsmall := small x y h
      simp only [if_pos h, mul_one]
      omega
    · simp [h]
  have total := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => per x y
  simp only [sum_add_distrib, ← mul_sum, edge_sum] at total
  have he : 0 < 2 * m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hs
    omega
  have gap : 43 * N ^ 2 < 500 * m := by
    have hi := density_gap (N ^ 2) (2 * m) z _ he hz lo (by
      rw [pow_two (2 * m), ← mul_assoc 25]
      exact total)
    omega
  obtain ⟨r, f, hf⟩ := cert V G ht gap hm hs small
  let p (u : V) := f (fun i => decide (G.Adj (r i) u))
  change 25 * score G p ≤ 4 * N ^ 2 + C * N at hf
  nlinarith only [lower p, Nat.mul_le_mul_left k hf, Nat.mul_le_mul_right N hN,
    Nat.zero_le (N ^ 2)]

end OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1
