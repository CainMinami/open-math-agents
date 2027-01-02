import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R5
import Mathlib

/-
# Behzad–Chartrand–Cooper (1967) / König (1916): Total Colouring of Bipartite Graphs

Proves `TotalColoringConjecture.total_coloring_conjecture.R5.H1`: every finite connected bipartite
graph `G` on `Fin n` with `3 ≤ G.maxDegree` satisfies `G.totalChromaticNumber ≤ G.maxDegree + 2`.

Proof:
1. **König's Edge-Colouring Theorem (1916)** (`konig_edge_coloring`): by induction on the number
   of edges using Kempe `(α, β)`-alternating-component swaps, every finite bipartite graph `H` on
   `Fin n` with `∀ v, H.degree v ≤ Δ` admits a proper edge `Δ`-colouring `c : Fin n → Fin n → Option (Fin Δ)`.
2. **Behzad–Chartrand–Cooper (1967)**: combine the `Δ` edge colours `{0, ..., Δ - 1}` with two
   fresh vertex colours `Δ` and `Δ + 1` assigned according to the bipartition `f : Fin n → Bool`.
-/

namespace KonigBipartite

open SimpleGraph Finset
open scoped Classical

private structure ProperEdgeColoring {n Δ : ℕ} (H : SimpleGraph (Fin n)) where
  col : Fin n → Fin n → Option (Fin Δ)
  symm : ∀ u v, col u v = col v u
  dom : ∀ u v, (col u v).isSome ↔ H.Adj u v
  proper : ∀ u v w a, col u v = some a → col u w = some a → v = w

private lemma exists_missing_color {n Δ : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (c : ProperEdgeColoring (Δ := Δ) H) (u : Fin n) (hdeg : H.degree u < Δ) :
    ∃ a : Fin Δ, ∀ w : Fin n, c.col u w ≠ some a := by
  let used : Finset (Fin Δ) := (H.neighborFinset u).biUnion fun w => (c.col u w).toFinset
  have hcard : used.card ≤ H.degree u := by
    calc used.card
        ≤ ∑ w ∈ H.neighborFinset u, (c.col u w).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ H.neighborFinset u, 1 := Finset.sum_le_sum fun w _ => by
          cases c.col u w <;> simp
      _ = H.degree u := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  have hlt : used.card < (Finset.univ : Finset (Fin Δ)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun w hcw => ha ?_⟩
  refine Finset.mem_biUnion.mpr ⟨w, ?_, by simp [hcw]⟩
  rw [SimpleGraph.mem_neighborFinset]
  exact (c.dom u w).mp (by simp [hcw])

/-- Parity of bipartition along any walk in a bipartite graph. -/
private lemma walk_bipartite_parity {n : ℕ} {H : SimpleGraph (Fin n)}
    (f : Fin n → Bool) (hf : ∀ u v, H.Adj u v → f u ≠ f v) :
    ∀ {x y : Fin n} (w : H.Walk x y),
      (Even w.length → f y = f x) ∧ (Odd w.length → f y ≠ f x) := by
  intro x y w
  induction w with
  | nil => exact ⟨fun _ => rfl, fun h => by simp at h⟩
  | @cons a b z hab q ih =>
    have hfb : f a ≠ f b := hf a b hab
    have hlen : (SimpleGraph.Walk.cons hab q).length = q.length + 1 := rfl
    constructor
    · intro hev
      rw [hlen] at hev
      have hodd : Odd q.length := by
        rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hzb : f z ≠ f b := ih.2 hodd
      cases ha' : f a <;> cases hb' : f b <;> cases hz' : f z <;> simp_all
    · intro hodd
      rw [hlen] at hodd
      have hev : Even q.length := by
        rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hzb : f z = f b := ih.1 hev
      rw [hzb]; exact hfb.symm

private def kempeGraph {n Δ : ℕ} {H : SimpleGraph (Fin n)}
    (c : ProperEdgeColoring (Δ := Δ) H) (α β : Fin Δ) : SimpleGraph (Fin n) where
  Adj x y := c.col x y = some α ∨ c.col x y = some β
  symm := ⟨fun x y h => by rwa [c.symm y x]⟩
  loopless := ⟨fun x h => by
    have hadj : H.Adj x x := (c.dom x x).mp (by rcases h with h | h <;> simp [h])
    exact H.loopless.irrefl x hadj⟩

/-- Along a trail in the `(α, β)`-subgraph whose first edge has colour `α`, edge colours strictly
alternate `α, β, α, β, ...`, so an odd-length trail ends with an `α`-coloured edge. -/
private lemma trail_alternating_last {n Δ : ℕ} {H : SimpleGraph (Fin n)}
    (c : ProperEdgeColoring (Δ := Δ) H) (α β : Fin Δ) (hαβ : α ≠ β) :
    ∀ {x y : Fin n} (p : (kempeGraph c α β).Walk x y), p.IsPath → 0 < p.length →
      (∀ z, c.col x z ≠ some β) →
      (Odd p.length → ∃ w, c.col y w = some α) ∧
      (Even p.length → ∃ w, c.col y w = some β) := by
  let K := kempeGraph c α β
  intro x y p hp hpos hβx
  -- Stronger helper tracking the colour of the first edge of a path
  have haux : ∀ {a b : Fin n} (q : K.Walk a b), q.IsPath →
      ∀ (col0 : Fin Δ), (col0 = α ∨ col0 = β) →
      (∀ a' (h : K.Adj a a') (q' : K.Walk a' b), q = SimpleGraph.Walk.cons h q' →
        c.col a a' = some col0) →
      0 < q.length →
      (Odd q.length → ∃ w, c.col b w = some col0) ∧
      (Even q.length → ∃ w, c.col b w = some (if col0 = α then β else α)) := by
    intro a b q
    induction q with
    | nil => intro _ _ _ _ hpos'; simp at hpos'
    | @cons u v z huv q' ih =>
      intro hpath col0 hcol0 hfirst _
      have hcuv : c.col u v = some col0 := hfirst v huv q' rfl
      cases q' with
      | nil =>
        refine ⟨fun _ => ⟨u, by rw [c.symm]; exact hcuv⟩, fun hev => by simp at hev⟩
      | @cons v' w' z' hvw q'' =>
        have hpath' : (SimpleGraph.Walk.cons hvw q'').IsPath := hpath.of_cons
        have hu_ne_w : u ≠ w' := by
          have hnd := hpath.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          exact fun h => hnd.1.2 (h ▸ SimpleGraph.Walk.start_mem_support q'')
        have hcvw_ne : c.col v w' ≠ some col0 := by
          intro heq
          have hcu : c.col v u = some col0 := by rw [c.symm]; exact hcuv
          exact hu_ne_w (c.proper v u w' col0 hcu heq)
        let col1 : Fin Δ := if col0 = α then β else α
        have hcol1 : col1 = α ∨ col1 = β := by dsimp [col1]; split_ifs <;> simp
        have hcvw : c.col v w' = some col1 := by
          rcases hvw with h | h <;> rcases hcol0 with rfl | rfl <;>
            simp_all [col1, hαβ.symm]
        have hih := ih hpath' col1 hcol1
          (fun a' h q2 heq => by
            cases heq
            exact hcvw)
          (by simp)
        have hflip : (if col1 = α then β else α) = col0 := by
          rcases hcol0 with rfl | rfl <;> simp [col1, hαβ.symm]
        rw [hflip] at hih
        constructor
        · intro hodd
          have hev' : Even (SimpleGraph.Walk.cons hvw q'').length := by
            rcases hodd with ⟨k, hk⟩
            simp only [SimpleGraph.Walk.length_cons] at hk ⊢
            exact ⟨k, by omega⟩
          exact hih.2 hev'
        · intro hev
          have hodd' : Odd (SimpleGraph.Walk.cons hvw q'').length := by
            rcases hev with ⟨k, hk⟩
            simp only [SimpleGraph.Walk.length_cons] at hk ⊢
            exact ⟨k - 1, by omega⟩
          exact hih.1 hodd'
  simpa using haux p hp α (Or.inl rfl) (fun a' h q' heq => by
    rcases h with hα | hβ
    · exact hα
    · exact (hβx a' hβ).elim) hpos

/-- König's Edge-Colouring Theorem (1916): every finite bipartite graph on `Fin n` with all
degrees at most `Δ` admits a proper edge `Δ`-colouring. -/
private lemma konig_edge_coloring {n Δ : ℕ} (f : Fin n → Bool) :
    ∀ (m : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.edgeFinset.card = m →
      (∀ u v, H.Adj u v → f u ≠ f v) →
      (∀ v, H.degree v ≤ Δ) →
      Nonempty (ProperEdgeColoring (Δ := Δ) H) := by
  intro m
  induction m with
  | zero =>
    intro H _ hcard _ _
    refine ⟨{
      col := fun _ _ => none
      symm := fun _ _ => rfl
      dom := fun u v => by
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro huv
        have hmem : s(u, v) ∈ H.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr huv
        have hpos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      proper := fun _ _ _ _ h => by simp at h }⟩
  | succ m ih =>
    intro H _ hcard hbip hdeg
    have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u₀ v₀ =>
      have huv₀ : H.Adj u₀ v₀ := (SimpleGraph.mem_edgeFinset).mp he
      have huv₀_ne : u₀ ≠ v₀ := H.ne_of_adj huv₀
      let H' : SimpleGraph (Fin n) := H.deleteEdges {s(u₀, v₀)}
      have hH'_edges : H'.edgeFinset = H.edgeFinset.erase s(u₀, v₀) := by
        ext s
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_sdiff, Set.mem_singleton_iff, H']
        tauto
      have hH'_card : H'.edgeFinset.card = m := by
        rw [hH'_edges, Finset.card_erase_of_mem he, hcard]; omega
      have hH'_bip : ∀ u v, H'.Adj u v → f u ≠ f v := fun u v h => hbip u v h.1
      have hH'_le : ∀ v, H'.degree v ≤ H.degree v := fun v => by
        simp only [SimpleGraph.degree]
        exact Finset.card_le_card fun w hw => by
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1
      have hH'_deg : ∀ v, H'.degree v ≤ Δ := fun v => (hH'_le v).trans (hdeg v)
      have hH'_u₀ : H'.degree u₀ < Δ := by
        have hlt : H'.degree u₀ < H.degree u₀ := by
          simp only [SimpleGraph.degree]
          refine Finset.card_lt_card ⟨fun w hw => ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1
          · intro hsub
            have hv₀ : v₀ ∈ H.neighborFinset u₀ := (SimpleGraph.mem_neighborFinset H u₀ v₀).mpr huv₀
            have := (SimpleGraph.mem_neighborFinset H' u₀ v₀).mp (hsub hv₀)
            exact this.2 ⟨rfl, huv₀_ne⟩
        exact lt_of_lt_of_le hlt (hdeg u₀)
      have hH'_v₀ : H'.degree v₀ < Δ := by
        have hlt : H'.degree v₀ < H.degree v₀ := by
          simp only [SimpleGraph.degree]
          refine Finset.card_lt_card ⟨fun w hw => ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1
          · intro hsub
            have hu₀ : u₀ ∈ H.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset H v₀ u₀).mpr huv₀.symm
            have := (SimpleGraph.mem_neighborFinset H' v₀ u₀).mp (hsub hu₀)
            exact this.2 ⟨Sym2.eq_swap, huv₀_ne.symm⟩
        exact lt_of_lt_of_le hlt (hdeg v₀)
      obtain ⟨c⟩ := ih H' hH'_card hH'_bip hH'_deg
      obtain ⟨α, hα⟩ := exists_missing_color c u₀ hH'_u₀
      obtain ⟨β, hβ⟩ := exists_missing_color c v₀ hH'_v₀
      -- Helper: extend any proper colouring of H' where α is missing at both u₀ and v₀
      have hextend : ∀ (c₁ : ProperEdgeColoring (Δ := Δ) H'),
          (∀ w, c₁.col u₀ w ≠ some α) → (∀ w, c₁.col v₀ w ≠ some α) →
          Nonempty (ProperEdgeColoring (Δ := Δ) H) := by
        intro c₁ hαu hαv
        refine ⟨{
          col := fun x y => if (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀) then some α else c₁.col x y
          symm := fun x y => by
            by_cases h : (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀)
            · have h' : (y = u₀ ∧ x = v₀) ∨ (y = v₀ ∧ x = u₀) := by tauto
              simp [h, h']
            · have h' : ¬ ((y = u₀ ∧ x = v₀) ∨ (y = v₀ ∧ x = u₀)) := by tauto
              simp [h, h', c₁.symm]
          dom := fun x y => by
            by_cases h : (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀)
            · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huv₀
              · exact huv₀.symm
            · simp only [h, ↓reduceIte, c₁.dom]
              constructor
              · exact fun h' => h'.1
              · intro hxy
                refine ⟨hxy, fun heq => h ?_⟩
                have hs : s(x, y) = s(u₀, v₀) := heq.1
                rw [Sym2.eq_iff] at hs
                exact hs
          proper := fun x y z a hxy hxz => by
            by_cases h1 : (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀)
            · by_cases h2 : (x = u₀ ∧ z = v₀) ∨ (x = v₀ ∧ z = u₀)
              · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
                · rfl
                · exact (huv₀_ne h3).elim
                · exact (huv₀_ne h3.symm).elim
                · rfl
              · simp only [h1, ↓reduceIte, Option.some.injEq] at hxy
                simp only [h2, ↓reduceIte] at hxz
                subst hxy
                rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hαu z hxz).elim
                · exact (hαv z hxz).elim
            · by_cases h2 : (x = u₀ ∧ z = v₀) ∨ (x = v₀ ∧ z = u₀)
              · simp only [h1, ↓reduceIte] at hxy
                simp only [h2, ↓reduceIte, Option.some.injEq] at hxz
                subst hxz
                rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hαu y hxy).elim
                · exact (hαv y hxy).elim
              · simp only [h1, h2, ↓reduceIte] at hxy hxz
                exact c₁.proper x y z a hxy hxz }⟩
      by_cases hαβ : α = β
      · subst hαβ; exact hextend c hα hβ
      · -- Kempe swap on the (α, β)-component of v₀
        let K : SimpleGraph (Fin n) := kempeGraph c α β
        have hK_bip : ∀ x y, K.Adj x y → f x ≠ f y := fun x y h =>
          hH'_bip x y ((c.dom x y).mp (by rcases h with h | h <;> simp [h]))
        have hnotReach : ¬ K.Reachable v₀ u₀ := by
          intro hreach
          obtain ⟨p, hp⟩ := hreach.exists_isPath
          have hpos : 0 < p.length := by
            cases p with
            | nil => exact (huv₀_ne rfl).elim
            | cons _ _ => simp
          have hodd : Odd p.length := by
            by_contra hev
            have hev' : Even p.length := Nat.not_odd_iff_even.mp hev
            have hfeq := (walk_bipartite_parity f hK_bip p).1 hev'
            exact hbip u₀ v₀ huv₀ hfeq
          obtain ⟨w, hw⟩ := (trail_alternating_last c α β hαβ p hp hpos hβ).1 hodd
          exact hα w hw
        let swapCol (o : Option (Fin Δ)) : Option (Fin Δ) :=
          if o = some α then some β else if o = some β then some α else o
        have hswap_symm : ∀ o, (swapCol o).isSome = o.isSome := fun o => by
          dsimp [swapCol]; split_ifs with h1 h2
          · simp [h1]
          · simp [h2]
          · rfl
        let c₁ : ProperEdgeColoring (Δ := Δ) H' :=
          { col := fun x y =>
              if K.Reachable v₀ x ∧ K.Reachable v₀ y then swapCol (c.col x y) else c.col x y
            symm := fun x y => by
              by_cases h : K.Reachable v₀ x ∧ K.Reachable v₀ y
              · have h' : K.Reachable v₀ y ∧ K.Reachable v₀ x := ⟨h.2, h.1⟩
                rw [if_pos h, if_pos h', c.symm]
              · have h' : ¬ (K.Reachable v₀ y ∧ K.Reachable v₀ x) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
                rw [if_neg h, if_neg h', c.symm]
            dom := fun x y => by
              by_cases h : K.Reachable v₀ x ∧ K.Reachable v₀ y
              · rw [if_pos h, hswap_symm, c.dom]
              · rw [if_neg h, c.dom]
            proper := fun x y z a hxy hxz => by
              by_cases ha : a = α ∨ a = β
              · -- Any edge coloured a ∈ {α, β} in c₁ is in K, so both endpoints have same reachability
                have hKxy : K.Adj x y := by
                  change c.col x y = some α ∨ c.col x y = some β
                  by_cases h : K.Reachable v₀ x ∧ K.Reachable v₀ y
                  · rw [if_pos h] at hxy
                    dsimp only [swapCol] at hxy
                    split_ifs at hxy with h1 h2
                    · exact Or.inl h1
                    · exact Or.inr h2
                    · rcases ha with rfl | rfl
                      · exact Or.inl hxy
                      · exact Or.inr hxy
                  · rw [if_neg h] at hxy
                    rcases ha with rfl | rfl
                    · exact Or.inl hxy
                    · exact Or.inr hxy
                have hKxz : K.Adj x z := by
                  change c.col x z = some α ∨ c.col x z = some β
                  by_cases h : K.Reachable v₀ x ∧ K.Reachable v₀ z
                  · rw [if_pos h] at hxz
                    dsimp only [swapCol] at hxz
                    split_ifs at hxz with h1 h2
                    · exact Or.inl h1
                    · exact Or.inr h2
                    · rcases ha with rfl | rfl
                      · exact Or.inl hxz
                      · exact Or.inr hxz
                  · rw [if_neg h] at hxz
                    rcases ha with rfl | rfl
                    · exact Or.inl hxz
                    · exact Or.inr hxz
                by_cases hrx : K.Reachable v₀ x
                · have hry : K.Reachable v₀ y := hrx.trans hKxy.reachable
                  have hrz : K.Reachable v₀ z := hrx.trans hKxz.reachable
                  rw [if_pos ⟨hrx, hry⟩] at hxy
                  rw [if_pos ⟨hrx, hrz⟩] at hxz
                  dsimp only [swapCol] at hxy hxz
                  rcases ha with rfl | rfl
                  · have hcy : c.col x y = some β := by
                      split_ifs at hxy with h1 h2
                      · exact (hαβ (Option.some.inj hxy).symm).elim
                      · exact h2
                      · exact (h1 hxy).elim
                    have hcz : c.col x z = some β := by
                      split_ifs at hxz with h1 h2
                      · exact (hαβ (Option.some.inj hxz).symm).elim
                      · exact h2
                      · exact (h1 hxz).elim
                    exact c.proper x y z β hcy hcz
                  · have hcy : c.col x y = some α := by
                      split_ifs at hxy with h1 h2
                      · exact h1
                      · exact (hαβ (Option.some.inj hxy)).elim
                      · exact (h2 hxy).elim
                    have hcz : c.col x z = some α := by
                      split_ifs at hxz with h1 h2
                      · exact h1
                      · exact (hαβ (Option.some.inj hxz)).elim
                      · exact (h2 hxz).elim
                    exact c.proper x y z α hcy hcz
                · have hny : ¬ (K.Reachable v₀ x ∧ K.Reachable v₀ y) := fun h => hrx h.1
                  have hnz : ¬ (K.Reachable v₀ x ∧ K.Reachable v₀ z) := fun h => hrx h.1
                  rw [if_neg hny] at hxy
                  rw [if_neg hnz] at hxz
                  exact c.proper x y z a hxy hxz
              · push Not at ha
                have hcy : c.col x y = some a := by
                  by_cases h : K.Reachable v₀ x ∧ K.Reachable v₀ y
                  · rw [if_pos h] at hxy
                    dsimp only [swapCol] at hxy
                    split_ifs at hxy with h1 h2
                    · exact (ha.2 (Option.some.inj hxy).symm).elim
                    · exact (ha.1 (Option.some.inj hxy).symm).elim
                    · exact hxy
                  · rw [if_neg h] at hxy; exact hxy
                have hcz : c.col x z = some a := by
                  by_cases h : K.Reachable v₀ x ∧ K.Reachable v₀ z
                  · rw [if_pos h] at hxz
                    dsimp only [swapCol] at hxz
                    split_ifs at hxz with h1 h2
                    · exact (ha.2 (Option.some.inj hxz).symm).elim
                    · exact (ha.1 (Option.some.inj hxz).symm).elim
                    · exact hxz
                  · rw [if_neg h] at hxz; exact hxz
                exact c.proper x y z a hcy hcz }
        have hαu₁ : ∀ w, c₁.col u₀ w ≠ some α := by
          intro w
          have hno : ¬ (K.Reachable v₀ u₀ ∧ K.Reachable v₀ w) := fun h => hnotReach h.1
          change (if K.Reachable v₀ u₀ ∧ K.Reachable v₀ w then swapCol (c.col u₀ w) else c.col u₀ w) ≠ some α
          rw [if_neg hno]
          exact hα w
        have hαv₁ : ∀ w, c₁.col v₀ w ≠ some α := by
          intro w hw
          change (if K.Reachable v₀ v₀ ∧ K.Reachable v₀ w then swapCol (c.col v₀ w) else c.col v₀ w) = some α at hw
          by_cases hrw : K.Reachable v₀ w
          · have hboth : K.Reachable v₀ v₀ ∧ K.Reachable v₀ w := ⟨SimpleGraph.Reachable.refl _, hrw⟩
            rw [if_pos hboth] at hw
            dsimp [swapCol] at hw
            split_ifs at hw with h1 h2
            · exact hαβ (Option.some.inj hw).symm
            · exact hβ w h2
            · exact h1 hw
          · have hnot : ¬ (K.Reachable v₀ v₀ ∧ K.Reachable v₀ w) := fun h => hrw h.2
            rw [if_neg hnot] at hw
            exact hrw (SimpleGraph.Adj.reachable (show K.Adj v₀ w from Or.inl hw))
        exact hextend c₁ hαu₁ hαv₁

end KonigBipartite

open SimpleGraph Finset KonigBipartite
open scoped Classical

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R5.H1 := by
  intro n G _ _ _ ⟨f, hf⟩
  let Δ := G.maxDegree
  obtain ⟨c⟩ := konig_edge_coloring (Δ := Δ) f G.edgeFinset.card G rfl hf G.degree_le_maxDegree
  have hcol_val : ∀ u v : Fin n, G.Adj u v → ∃ a : Fin Δ, c.col u v = some a := fun u v huv =>
    Option.isSome_iff_exists.mp ((c.dom u v).mpr huv)
  let edgeColPair : Fin n → Fin n → Fin (Δ + 2) := fun u v =>
    match c.col u v with
    | some a => Fin.castLE (by omega) a
    | none => ⟨0, by omega⟩
  have hedgeColPair_symm : ∀ u v, edgeColPair u v = edgeColPair v u := fun u v => by
    dsimp only [edgeColPair]; rw [c.symm u v]
  let cTotal : Fin n ⊕ G.edgeSet → Fin (Δ + 2)
    | Sum.inl v => if f v then ⟨Δ, by omega⟩ else ⟨Δ + 1, by omega⟩
    | Sum.inr e => Sym2.lift ⟨edgeColPair, hedgeColPair_symm⟩ e.val
  refine Nat.sInf_le ⟨cTotal, ?_, ?_, ?_⟩
  · -- Adjacent vertices lie in opposite bipartition classes -> colours Δ vs Δ + 1
    intro u v huv
    have hne : f u ≠ f v := hf u v huv
    dsimp only [cTotal]
    cases hu : f u <;> cases hv : f v <;> simp_all [Fin.ext_iff]
  · -- Incident distinct edges receive distinct colours in Fin Δ
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne ⟨w, hw₁, hw₂⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        change edgeColPair u₁ v₁ ≠ edgeColPair u₂ v₂
        obtain ⟨a₁, ha₁⟩ := hcol_val u₁ v₁ he₁
        obtain ⟨a₂, ha₂⟩ := hcol_val u₂ v₂ he₂
        have heq₁ : edgeColPair u₁ v₁ = Fin.castLE (by omega) a₁ := by simp [edgeColPair, ha₁]
        have heq₂ : edgeColPair u₂ v₂ = Fin.castLE (by omega) a₂ := by simp [edgeColPair, ha₂]
        rw [heq₁, heq₂]
        intro hcast
        have haeq : a₁ = a₂ := Fin.castLE_injective (by omega) hcast
        subst haeq
        have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := fun h => hne (Subtype.ext h)
        rw [Sym2.mem_iff] at hw₁ hw₂
        rcases hw₁ with hw₁' | hw₁' <;> rcases hw₂ with hw₂' | hw₂'
        · have hv : v₁ = v₂ := c.proper w v₁ v₂ a₁ (hw₁' ▸ ha₁) (hw₂' ▸ ha₂)
          exact hne_s (by rw [← hw₁', ← hw₂', hv])
        · have hv : v₁ = u₂ := c.proper w v₁ u₂ a₁ (hw₁' ▸ ha₁) (by rw [c.symm]; exact hw₂' ▸ ha₂)
          exact hne_s (by rw [← hw₁', ← hw₂', hv, Sym2.eq_swap])
        · have hu : u₁ = v₂ := c.proper w u₁ v₂ a₁ (by rw [c.symm]; exact hw₁' ▸ ha₁) (hw₂' ▸ ha₂)
          exact hne_s (by rw [← hw₁', ← hw₂', hu, Sym2.eq_swap])
        · have hu : u₁ = u₂ := c.proper w u₁ u₂ a₁ (by rw [c.symm]; exact hw₁' ▸ ha₁)
            (by rw [c.symm]; exact hw₂' ▸ ha₂)
          exact hne_s (by rw [← hw₁', ← hw₂', hu])
  · -- Incident vertex (colour ≥ Δ) and edge (colour < Δ) have distinct colours
    intro w ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ u v =>
      change (if f w then (⟨Δ, by omega⟩ : Fin (Δ + 2)) else ⟨Δ + 1, by omega⟩) ≠ edgeColPair u v
      obtain ⟨a, ha⟩ := hcol_val u v he
      have heq : edgeColPair u v = Fin.castLE (by omega) a := by simp [edgeColPair, ha]
      rw [heq]
      intro hEq
      have hval := congrArg Fin.val hEq
      have ha_lt : a.val < Δ := a.isLt
      split_ifs at hval <;> dsimp at hval <;> omega
