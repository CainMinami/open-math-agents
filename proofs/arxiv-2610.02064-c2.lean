import OMAStatements.S_arxiv_2610_02064_c2
import Mathlib

/-
Route: 1 restricts the sum over open-edge sets to subsets of the agreeing edges and applies the
binomial theorem; 2 counts colorings constant on clusters through an equivalence with functions
on connected components; 3 propagates equality of spins along a walk from the fixed vertex.
-/

namespace L3KC02064

open Finset OMA.S_arxiv_2610_02064_c2

theorem agree_mk {V : Type} (σ : V → Bool) (x y : V) :
    agree σ s(x, y) = decide (σ x = σ y) := rfl

theorem spin_part {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) (β : ℝ) (σ : V → Bool) :
    ∑ ω ∈ E.powerset, esWeight (1 - Real.exp (-2 * β)) E σ ω =
      Real.exp (-β * E.card) * Real.exp (β * ∑ e ∈ E, spinProd σ e) := by
  set A := E.filter fun e => agree σ e = true with hA
  set D := E.filter fun e => ¬ agree σ e = true with hD
  have hcard : A.card + D.card = E.card := by
    rw [hA, hD]; exact Finset.card_filter_add_card_filter_not _
  set q := Real.exp (-2 * β) with hq
  have hAE : A ⊆ E := Finset.filter_subset _ _

  have h1 : ∑ ω ∈ E.powerset, esWeight (1 - q) E σ ω =
      ∑ ω ∈ A.powerset, (1 - q) ^ ω.card * q ^ (A.card - ω.card) * q ^ D.card := by
    have hfil : E.powerset.filter (fun ω => ∀ e ∈ ω, agree σ e = true) = A.powerset := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_powerset, hA]
      constructor
      · rintro ⟨hω, hag⟩ e he
        exact Finset.mem_filter.mpr ⟨hω he, hag e he⟩
      · intro h
        exact ⟨fun e he => (Finset.mem_filter.mp (h he)).1,
          fun e he => (Finset.mem_filter.mp (h he)).2⟩
    unfold esWeight
    rw [← Finset.sum_filter, hfil]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hωA : ω.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hω)
    have hsub : 1 - (1 - q) = q := by ring
    rw [hsub, mul_assoc, ← pow_add]
    congr 2
    omega
  rw [h1, ← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow]
  have hsum : ∑ e ∈ E, spinProd σ e = (A.card : ℝ) - D.card := by
    unfold spinProd
    rw [Finset.sum_ite]
    simp [hA, hD, sub_eq_add_neg]
  rw [hsum, show (1 - q + q) = 1 by ring, one_pow, one_mul, hq, ← Real.exp_nat_mul,
    ← Real.exp_add]
  congr 1
  have : (E.card : ℝ) = A.card + D.card := by exact_mod_cast hcard.symm
  rw [this]
  ring

theorem walk_const {V : Type} (ω : Finset (Sym2 V)) (σ : V → Bool)
    (hσ : ∀ e ∈ ω, agree σ e = true) :
    ∀ (v w : V) (p : (SimpleGraph.fromEdgeSet (ω : Set (Sym2 V))).Walk v w), σ v = σ w := by
  intro v w p
  induction p with
  | nil => rfl
  | cons h p ih =>
    rename_i u x y
    rw [SimpleGraph.fromEdgeSet_adj] at h
    have := hσ _ h.1
    rw [agree_mk, decide_eq_true_eq] at this
    exact this.trans ih

noncomputable def ccEquiv {V : Type} (ω : Finset (Sym2 V)) :
    {σ : V → Bool // ∀ e ∈ ω, agree σ e = true} ≃
      ((SimpleGraph.fromEdgeSet (ω : Set (Sym2 V))).ConnectedComponent → Bool) where
  toFun σ := SimpleGraph.ConnectedComponent.lift σ.1
    (fun v w p _ => walk_const ω σ.1 σ.2 v w p)
  invFun f := ⟨fun v => f ((SimpleGraph.fromEdgeSet (ω : Set (Sym2 V))).connectedComponentMk v),
    by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [agree_mk, decide_eq_true_eq]
        by_cases hxy : x = y
        · rw [hxy]
        · congr 1
          apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨he, hxy⟩⟩
  left_inv σ := by
    apply Subtype.ext
    funext v
    rfl
  right_inv f := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => rfl

theorem count_part {V : Type} [Fintype V] [DecidableEq V] (E ω : Finset (Sym2 V)) (p : ℝ) :
    ∑ σ : V → Bool, esWeight p E σ ω =
      2 ^ Nat.card (SimpleGraph.fromEdgeSet (ω : Set (Sym2 V))).ConnectedComponent *
        (p ^ ω.card * (1 - p) ^ (E.card - ω.card)) := by
  have hsum : ∑ σ : V → Bool, esWeight p E σ ω =
      ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => ∀ e ∈ ω, agree σ e = true),
        p ^ ω.card * (1 - p) ^ (E.card - ω.card) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold esWeight
    split_ifs <;> rfl
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h2 : Nat.card {σ : V → Bool // ∀ e ∈ ω, agree σ e = true} =
      2 ^ Nat.card (SimpleGraph.fromEdgeSet (ω : Set (Sym2 V))).ConnectedComponent := by
    rw [Nat.card_congr (ccEquiv ω), Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
  have h3 : (Finset.univ.filter (fun σ : V → Bool => ∀ e ∈ ω, agree σ e = true)).card =
      2 ^ Nat.card (SimpleGraph.fromEdgeSet (ω : Set (Sym2 V))).ConnectedComponent := by
    rw [← h2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h3]
  push_cast
  rfl

theorem recon_part {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (b : V) (σ τ : V → Bool) (hb : σ b = τ b)
    (hI : interfaces G.edgeFinset σ = interfaces G.edgeFinset τ) : σ = τ := by
  have hedge : ∀ u w, G.Adj u w → agree σ s(u, w) = agree τ s(u, w) := by
    intro u w huw
    have hmem : s(u, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huw
    have h := congrArg (fun F => s(u, w) ∈ F) hI
    simp only [interfaces, Finset.mem_filter, hmem, true_and, eq_iff_iff] at h
    cases h1 : agree σ s(u, w) <;> cases h2 : agree τ s(u, w) <;> simp_all
  have key : ∀ (u w : V) (p : G.Walk u w), σ u = τ u → σ w = τ w := by
    intro u w p
    induction p with
    | nil => exact id
    | cons h p ih =>
      rename_i x y z
      intro hx
      apply ih
      have := hedge _ _ h
      rw [agree_mk, agree_mk] at this
      cases hsx : σ x <;> cases hsy : σ y <;> cases htx : τ x <;> cases hty : τ y <;>
        simp_all
  funext v
  obtain ⟨p⟩ := hG.preconnected b v
  exact key b v p hb

end L3KC02064

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ G _ β σ
    exact L3KC02064.spin_part G.edgeFinset β σ
  · intro V _ _ G _ p ω _
    exact L3KC02064.count_part G.edgeFinset ω p
  · intro V _ _ G _ hG b σ τ hb hI
    exact L3KC02064.recon_part G hG b σ τ hb hI
