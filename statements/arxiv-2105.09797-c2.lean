-- corrects: arxiv-2105.09797
import Mathlib

/-!
# Well-dominated strong, direct, and Cartesian product graphs

Source: https://arxiv.org/abs/2105.09797

Douglas F. Rall, *On well-dominated direct, Cartesian and strong product
graphs* (arXiv:2105.09797v1).

The parent formalization `arxiv-2105.09797` (flagged 2026-12-13,
PR #56156) states only the two strong-product results announced in the
abstract, both of which are proved in the paper itself rather than being
open problems. This corrected edition preserves the parent definitions
(`IsDominating`, `IsMinimalDominating`, `WellDominated`, `strongProd`)
and parent statement verbatim as conjunct (0), and states the paper's
main self-contained structural theorems across Sections 2, 3, 4, and 5:

- (1) Observation 5 (`ob:hereditary`): deleting the closed neighborhood
  of an independent set preserves well-dominatedness.
- (2a) Proposition 6 (`prop:strongdomination`): product bounds for
  dominating and minimal dominating sets in `G ⊠ H`.
- (2b) Lemma 8 (`lem:strongprojection`): projecting any dominating set
  of `G ⊠ H` onto either factor yields a dominating set of no larger
  cardinality.
- (2c) Theorem 4 (`thm:strongcompletefactor`): full equivalence
  `WellDominated (K_n ⊠ H) ↔ WellDominated H` for `n ≥ 1`.
- (2d) Counterexample to the converse of Corollary 7: `C_5` is
  well-dominated, whereas `C_5 ⊠ C_5` is not (it has a dominating set
  of size 4 and a minimal dominating set of size 5).
- (3a) Lemma 9 (`lem:directwell-dominated`): for connected `G, H` of
  order `≥ 3`, if `G × H` is well-dominated then every minimum
  dominating set `D` of either factor yields a minimum dominating set
  `D × V` of `G × H` and attains the independence number `α`.
- (3b) Lemma 10 (`lem:allgammasetsindependent`): for connected `G, H`
  of order `≥ 3` and minimal dominating `D` in `G`, `D × V(H)` is
  minimal dominating in `G × H` iff `D` is independent in `G`.
- (3c) Corollary 11 (`cor:noedgesingammaset`): if `G × H` is
  well-dominated with connected factors of order `≥ 3`, every minimum
  dominating set of either factor is independent.
- (4a) Lemma 13 (`lem:minimalconstruction`): if `D` is open irredundant
  and dominating in `G`, then `D × V(H)` is open irredundant and
  minimal dominating in `G □ H`.
- (4b) Proposition 14 (`prop:openirredundant`, Bollobás–Cockayne):
  every finite graph without isolated vertices has an open irredundant
  minimum dominating set.
- (4c) Proposition 15 (`prop:foundational`): for nontrivial connected
  `G, H`, if `G □ H` is well-dominated then `D_G × V(H)` and
  `V(G) × D_H` are minimum dominating sets of `G □ H` and
  `γ(G) |V(H)| = γ(H) |V(G)|`.
- (4d) Lemma 16 (`lem:c(D)construction`): for minimal dominating `D` of
  `G` and `S` of `H` with `u ∈ c(D)`, `({u} × S) ∪ ((D \ {u}) × V(H))`
  dominates `G □ H`, and is minimal dominating when `c(D) = {u}`.
- (4e) Proposition 17 (`prop:NoWell-dominated`), Corollary 18
  (`cor:noisolatables`), and Corollary 19 (`cor:noleaves`).
- (5) Theorem 3 (`thm:Cartesiancharacterization`, combining Propositions
  20–23): for `m ≥ 2` and nontrivial connected `H`, `K_m □ H` is
  well-dominated iff either `m ≠ 3` and `H ≅ K_m`, or `m = 3` and
  `H ≅ K_3` or `H ≅ P_3`. Note on the proof of Proposition 23
  (`prop:gammalarger1`, line 558): for `m ≥ 5` the paper invokes
  Proposition 15 on the possibly disconnected subgraph `F = H - D` to
  claim `γ(F) = k` and rule out order-1 components of `F`; the theorem
  itself holds, and our proof handles any `K_{m-1}` component `C` of
  `F` directly without assuming `F` has no order-1 components.

Conventions: all graphs are finite simple graphs on `Type`, matching the
parent file. Theorem 3 uses `SimpleGraph.Iso` (`≃g`) with `⊤` for `K_m`
and `pathGraph 3` for `P_3`. Note that `theorem`/`lemma`/etc. share a
single sequential counter in the source (lines 16–25, no `[section]`).

Not covered: Theorem 1 (`thm:directnoisolatables`, cited from
Anderson–Kuenzel–Rall without proof in the source), Theorem 2
(`thm:directcharacterization`, which depends on Theorem 1), Theorem 12
(`thm:beginningthm`, cited without proof), the exact value
`Γ(C_5 ⊠ C_5) = 6`, the exact values `Γ(K_3 □ P_4) = Γ(K_3 □ C_4) = 6`,
Question 1 (characterizing well-dominated strong products), and
Conjecture 1 (`conj:onefactorcomplete`).

Credit: @marcusbuffett, @yhay81
-/

namespace OMA.S_arxiv_2105_09797_c2

/-- `D` dominates `G`: every vertex is in `D` or adjacent to a vertex of `D`. -/
def IsDominating {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ D, v = u ∨ G.Adj u v

/-- `D` is a minimal dominating set: it is dominating and no proper subset is dominating. -/
def IsMinimalDominating {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsDominating G D ∧ ∀ D' : Finset V, D' ⊂ D → ¬ IsDominating G D'

/-- `G` is well-dominated: each minimal dominating set is a minimum dominating set. -/
def WellDominated {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ D : Finset V, IsMinimalDominating G D → ∀ D' : Finset V, IsDominating G D' →
    D.card ≤ D'.card

/-- The strong product of two simple graphs. -/
def strongProd {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ =>
    ⟨hne.symm, h1.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
      h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The Cartesian product of two simple graphs. -/
def cartProd {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (x.2 = y.2 ∧ G.Adj x.1 y.1)
  symm := ⟨fun _ _ h => h.elim
    (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun ⟨_, h2⟩ => H.loopless.irrefl _ h2)
    (fun ⟨_, h2⟩ => G.loopless.irrefl _ h2)⟩

/-- The direct (tensor) product of two simple graphs. -/
def directProd {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ => G.loopless.irrefl _ h1⟩

/-- `D` is a minimum dominating set of `G`. -/
def IsMinDomSet {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsDominating G D ∧ ∀ D' : Finset V, IsDominating G D' → D.card ≤ D'.card

/-- `I` is an independent set of vertices of `G`. -/
def IsIndependent {V : Type} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- `I` is a maximal independent set of vertices of `G`. -/
def IsMaximalIndependent {V : Type} (G : SimpleGraph V) (I : Finset V) : Prop :=
  IsIndependent G I ∧ ∀ v : V, v ∉ I → ∃ u ∈ I, G.Adj u v

/-- `D` is open irredundant: every `u ∈ D` has an external private neighbor in `V \ D`. -/
def IsOpenIrredundant {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ u ∈ D, ∃ v : V, v ∉ D ∧ G.Adj u v ∧ ∀ w ∈ D, w ≠ u → ¬ G.Adj w v

/-- Membership `u ∈ c(D)`: `u ∈ D` has closed private neighborhood `{u}` with respect to `D`. -/
def InCD {V : Type} (G : SimpleGraph V) (D : Finset V) (u : V) : Prop :=
  u ∈ D ∧ (∀ w ∈ D, w ≠ u → ¬ G.Adj u w) ∧
    (∀ v : V, v ∉ D → G.Adj u v → ∃ w ∈ D, w ≠ u ∧ G.Adj w v)

/-- `x` is isolatable in `G`: isolated in `G - N[I]` for some independent set `I`. -/
def IsIsolatable {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ I : Finset V, IsIndependent G I ∧ x ∉ I ∧ (∀ u ∈ I, ¬ G.Adj u x) ∧
    (∀ y : V, G.Adj x y → ∃ u ∈ I, G.Adj u y)

/-- The induced subgraph `G - N[M]`. -/
def deleteClosedNbhd {V : Type} (G : SimpleGraph V) (M : Finset V) :
    SimpleGraph { v : V // v ∉ M ∧ ∀ u ∈ M, ¬ G.Adj u v } :=
  G.induce { v : V | v ∉ M ∧ ∀ u ∈ M, ¬ G.Adj u v }

/-- The 5-cycle `C_5`. -/
def cycle5 : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

/-- The path graph `P_n` on `Fin n`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

theorem main :
    -- (0) Parent statement (Corollary 7 and Theorem 4 sufficiency) verbatim
    ((∀ (V W : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        [Fintype W] [DecidableEq W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W),
        WellDominated (strongProd G H) → WellDominated G ∧ WellDominated H) ∧
     (∀ (n : ℕ), 0 < n → ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
        (H : SimpleGraph W),
        WellDominated H → WellDominated (strongProd (⊤ : SimpleGraph (Fin n)) H))) ∧
    -- (1) Observation 5 (ob-hereditary)
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (M : Finset V),
      WellDominated G → IsIndependent G M → WellDominated (deleteClosedNbhd G M)) ∧
    -- (2a) Proposition 6 (prop-strongdomination)
    (∀ (V W : Type) [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
      (D₁ : Finset V) (D₂ : Finset W),
      (IsDominating G D₁ → IsDominating H D₂ → IsDominating (strongProd G H) (D₁ ×ˢ D₂)) ∧
      (IsMinimalDominating G D₁ → IsMinimalDominating H D₂ →
        IsMinimalDominating (strongProd G H) (D₁ ×ˢ D₂))) ∧
    -- (2b) Lemma 8 (lem-strongprojection)
    (∀ (V W : Type) [Nonempty V] [Nonempty W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
      IsDominating (strongProd G H) D →
      (∃ A : Finset V, IsDominating G A ∧ A.card ≤ D.card) ∧
      (∃ B : Finset W, IsDominating H B ∧ B.card ≤ D.card)) ∧
    -- (2c) Theorem 4 (thm-strongcompletefactor) full equivalence
    (∀ (n : ℕ), 0 < n → ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W),
      WellDominated (strongProd (⊤ : SimpleGraph (Fin n)) H) ↔ WellDominated H) ∧
    -- (2d) Counterexample C_5 ⊠ C_5 to the converse of Corollary 7
    (WellDominated cycle5 ∧
      (∃ D : Finset (Fin 5 × Fin 5), IsDominating (strongProd cycle5 cycle5) D ∧ D.card = 4) ∧
      (∃ D : Finset (Fin 5 × Fin 5),
        IsMinimalDominating (strongProd cycle5 cycle5) D ∧ D.card = 5) ∧
      ¬ WellDominated (strongProd cycle5 cycle5)) ∧
    -- (3a) Lemma 9 (lem-directwell-dominated)
    (∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      3 ≤ Fintype.card V → 3 ≤ Fintype.card W → G.Connected → H.Connected →
      WellDominated (directProd G H) →
      (∀ D : Finset V, IsMinDomSet G D →
        IsMinDomSet (directProd G H) (D ×ˢ (Finset.univ : Finset W)) ∧
        (∃ M : Finset V, IsMaximalIndependent G M ∧ M.card = D.card)) ∧
      (∀ D : Finset W, IsMinDomSet H D →
        IsMinDomSet (directProd G H) ((Finset.univ : Finset V) ×ˢ D) ∧
        (∃ M : Finset W, IsMaximalIndependent H M ∧ M.card = D.card))) ∧
    -- (3b) Lemma 10 (lem-allgammasetsindependent)
    (∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset V),
      3 ≤ Fintype.card V → 3 ≤ Fintype.card W → G.Connected → H.Connected →
      IsMinimalDominating G D →
      (IsMinimalDominating (directProd G H) (D ×ˢ (Finset.univ : Finset W)) ↔
        IsIndependent G D)) ∧
    -- (3c) Corollary 11 (cor-noedgesingammaset)
    (∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      3 ≤ Fintype.card V → 3 ≤ Fintype.card W → G.Connected → H.Connected →
      WellDominated (directProd G H) →
      (∀ D : Finset V, IsMinDomSet G D → IsIndependent G D) ∧
      (∀ D : Finset W, IsMinDomSet H D → IsIndependent H D)) ∧
    -- (4a) Lemma 13 (lem-minimalconstruction)
    (∀ (V W : Type) [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset V),
      IsDominating G D → IsOpenIrredundant G D →
      IsOpenIrredundant (cartProd G H) (D ×ˢ (Finset.univ : Finset W)) ∧
      IsMinimalDominating (cartProd G H) (D ×ˢ (Finset.univ : Finset W))) ∧
    -- (4b) Proposition 14 (prop-openirredundant, Bollobas-Cockayne)
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ v : V, ∃ u : V, G.Adj u v) →
      ∃ D : Finset V, IsMinDomSet G D ∧ IsOpenIrredundant G D) ∧
    -- (4c) Proposition 15 (prop-foundational)
    (∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      2 ≤ Fintype.card V → 2 ≤ Fintype.card W → G.Connected → H.Connected →
      WellDominated (cartProd G H) →
      ∀ (D₁ : Finset V) (D₂ : Finset W), IsMinDomSet G D₁ → IsMinDomSet H D₂ →
        IsMinDomSet (cartProd G H) (D₁ ×ˢ (Finset.univ : Finset W)) ∧
        IsMinDomSet (cartProd G H) ((Finset.univ : Finset V) ×ˢ D₂) ∧
        D₁.card * Fintype.card W = D₂.card * Fintype.card V) ∧
    -- (4d) Lemma 16 (lem-c(D)construction)
    (∀ (V W : Type) [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset V) (S : Finset W) (u : V),
      IsMinimalDominating G D → IsMinimalDominating H S → InCD G D u →
      let A : Finset (V × W) := ({u} ×ˢ S) ∪ ((D.erase u) ×ˢ (Finset.univ : Finset W))
      IsDominating (cartProd G H) A ∧
      ((∀ w : V, InCD G D w → w = u) → IsMinimalDominating (cartProd G H) A)) ∧
    -- (4e) Proposition 17, Corollary 18, and Corollary 19
    ((∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        2 ≤ Fintype.card V → 2 ≤ Fintype.card W → G.Connected → H.Connected →
        (∃ (D : Finset V) (u : V), IsMinDomSet G D ∧ InCD G D u) →
        ¬ WellDominated (cartProd G H)) ∧
     (∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        2 ≤ Fintype.card V → 2 ≤ Fintype.card W → G.Connected → H.Connected →
        WellDominated G → (∃ x : V, IsIsolatable G x) →
        ¬ WellDominated (cartProd G H)) ∧
     (∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        3 ≤ Fintype.card V → 2 ≤ Fintype.card W → G.Connected → H.Connected →
        WellDominated G → WellDominated (cartProd G H) →
        ∀ v : V, ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂)) ∧
    -- (5) Theorem 3 (thm-Cartesiancharacterization, combining Propositions 20-23)
    (∀ (m : ℕ), 2 ≤ m → ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      2 ≤ Fintype.card W → H.Connected →
      (WellDominated (cartProd (⊤ : SimpleGraph (Fin m)) H) ↔
        (m ≠ 3 ∧ Nonempty (H ≃g (⊤ : SimpleGraph (Fin m)))) ∨
        (m = 3 ∧ (Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3))) ∨
          Nonempty (H ≃g pathGraph 3))))) := by
  sorry

end OMA.S_arxiv_2105_09797_c2
