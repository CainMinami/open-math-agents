import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
-- Credit: @Qwert-ly
/-!
A local form of the four-step packing bound gives a demand at each
endpoint of a triple pentagon bundle. Compare it with the aggregate
supply, allowing internal vertices to be reused. Once these endpoints
are eliminated, K counts the two ends of each double bundle.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private lemma empty_of_demand {V : Type} (L : Finset V) (A D : V → ℕ) (n : ℕ)
    (hi : n ≤ 100) (lo : ∀ x ∈ L, 332 + D x ≤ 2 * n + A x)
    (up : (∑ x ∈ L, A x) ≤ 126 * L.card + ∑ x ∈ L, D x) : L = ∅ := by
  have per : ∀ x ∈ L, 132 + D x ≤ A x := by
    intro x hx
    have h := lo x hx
    omega
  have total := sum_le_sum per
  rw [sum_add_distrib, sum_const, smul_eq_mul] at total
  apply card_eq_zero.mp
  omega

private lemma finish_bound (n T K F S : ℕ) (lo : 98 ≤ n) (hi : n ≤ 100)
    (cap : T + K ≤ n ∧ 10 * K ≤ F ∧ F + 2 * T ≤ 4 * n + K)
    (pack : S + F ≤ 12 * n + 6 * T + 5 * K ∧
      322 * n + 18 * T + 18 * K ≤ 2 * (n * n) + 7 * S + 12 * F) : False := by
  obtain ⟨light, base, cost⟩ := cap
  obtain ⟨hex, dense⟩ := pack
  have sq : n * n ≤ 100 * n := Nat.mul_le_mul_right n hi
  have need : 18 * n ≤ 14 * T + 22 * K := by omega
  have slots : 2 * T + 9 * K ≤ 4 * n := by omega
  omega

-- Rooted even/odd packing at a triple endpoint.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let n := Fintype.card V
    let B := fun x => (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x
    let d := fun x w => (M.neighborFinset w ∩ B x).card
    let s := fun x => (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
    let L := univ.filter fun x => ∃ w ∈ B x, d x w = 3
    let h := fun x => (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card
    let O := fun x => (univ.filter fun w =>
      (M.Adj x w ∨ (¬ M.Adj x w ∧ 0 < d x w)) ∧
      (w = x ∨ ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card
    let A := fun x => 3 * s x + 2 * O x + ∑ v ∈ M.neighborFinset x, s v
    let D := fun x => 2 * ∑ v ∈ M.neighborFinset x, h v
    M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    ¬ cycleGraph 7 ⊑ M →
    (∀ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card ≤ 1) →
    (∀ x w, ¬ M.Adj x w → d x w ≤ 3) →
    ∀ x ∈ L, 332 + D x ≤ 2 * n + A x

-- Sum over endpoints, with a reused center charged at most twice.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let n := Fintype.card V
    let B := fun x => (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x
    let d := fun x w => (M.neighborFinset w ∩ B x).card
    let s := fun x => (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
    let L := univ.filter fun x => ∃ w ∈ B x, d x w = 3
    let h := fun x => (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card
    let O := fun x => (univ.filter fun w =>
      (M.Adj x w ∨ (¬ M.Adj x w ∧ 0 < d x w)) ∧
      (w = x ∨ ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card
    let A := fun x => 3 * s x + 2 * O x + ∑ v ∈ M.neighborFinset x, s v
    let D := fun x => 2 * ∑ v ∈ M.neighborFinset x, h v
    M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    ¬ cycleGraph 7 ⊑ M →
    (∀ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card ≤ 1) →
    (∀ x w, ¬ M.Adj x w → d x w ≤ 3) →
    (∑ x ∈ L, A x) ≤ 126 * L.card + ∑ x ∈ L, D x

-- Vertex capacity of isolated pentagons and double bundles.
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let n := Fintype.card V
    let B := fun x => (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x
    let d := fun x w => (M.neighborFinset w ∩ B x).card
    let s := fun x => (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
    let S6 := ∑ x, s x
    let e := fun x => ((univ ×ˢ univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧ M.Adj p.1 p.2).card
    let S5 := ∑ x, e x
    let T := ∑ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card
    let L := univ.filter fun x => ∃ w ∈ B x, d x w = 3
    let K := ∑ x, ((B x).filter fun w => d x w = 2).card
    M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    ¬ cycleGraph 7 ⊑ M →
    (∀ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card ≤ 1) →
    (∀ x w, ¬ M.Adj x w → d x w ≤ 3) →
    L = ∅ →
    T + K ≤ n ∧ 10 * K ≤ S5 ∧ S5 + 2 * T ≤ 4 * n + K

-- Turn count and even/odd overlap after removing triple bundles.
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let n := Fintype.card V
    let B := fun x => (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x
    let d := fun x w => (M.neighborFinset w ∩ B x).card
    let s := fun x => (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
    let S6 := ∑ x, s x
    let e := fun x => ((univ ×ˢ univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧ M.Adj p.1 p.2).card
    let S5 := ∑ x, e x
    let T := ∑ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card
    let L := univ.filter fun x => ∃ w ∈ B x, d x w = 3
    let K := ∑ x, ((B x).filter fun w => d x w = 2).card
    M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    ¬ cycleGraph 7 ⊑ M →
    (∀ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card ≤ 1) →
    (∀ x w, ¬ M.Adj x w → d x w ≤ 3) →
    L = ∅ →
    S6 + S5 ≤ 12 * n + 6 * T + 5 * K ∧
    322 * n + 18 * T + 18 * K ≤ 2 * (n * n) + 7 * S6 + 12 * S5

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 V _ M _ n B d s S6 e S5 T lo hi reg no4 no8 _nb tri _c6 _c5 no7
    _h5 _e12 _theta matching _large small _two _ht _pent _pack _low _dense
    _charge _mix _cost _price
  have demand := h1 V M reg no4 no8 tri no7 matching small
  have supply := h2 V M reg no4 no8 tri no7 matching small
  have empty := empty_of_demand _ _ _ n hi demand supply
  have capacity := h3 V M reg no4 no8 tri no7 matching small empty
  have packing := h4 V M reg no4 no8 tri no7 matching small empty
  exact (finish_bound n T _ S5 S6 lo hi capacity packing).elim

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
