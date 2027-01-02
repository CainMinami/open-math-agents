import FormalConjectures.Wikipedia.MeynielConjecture
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-
Meyniel's conjecture: Nowakowski-Winkler (1983) corner/pitfall core reduction onto
`Fin n`, discharging all dismantlable graphs unconditionally and splitting the
corner-free core (`4 ≤ n`, `δ(G) ≥ 2`) into 2-regular graphs (cycles), dense/high-degree
graphs, and the open non-dense core of maximum degree at least `3`.

Unconditionally proved inside this reduction:
1. Graph isomorphism invariance of `CopsCatchWithin`, `CopsWin`, and `copNumber`,
   transporting `{V : Type} [Fintype V]` onto concrete `SimpleGraph (Fin n)`.
2. Nowakowski-Winkler (1983) / Quilliot (1978) corner-elimination theorem: if `u ≠ v`
   and `N_G[u] ⊆ N_G[v]` (`∀ w, Step G u w → Step G v w`), then `G - u` remains
   connected and `copNumber G ≤ copNumber (G - u)`.
3. Iterated corner elimination to a connected corner-free core `G₀` on `Fin m` with
   `1 ≤ m ≤ n` and `copNumber G ≤ copNumber G₀`. In particular, all dismantlable graphs
   (trees, chordal graphs, complete graphs, graphs with a universal vertex, and all
   graphs on `n ≤ 3` vertices) reduce to `m = 1` and are discharged unconditionally.
4. Every nontrivial connected corner-free graph satisfies `4 ≤ m` and `∀ v, 2 ≤ G₀.degree v`.
5. Public domination upper bound `copNumber_le_domination_card`: any dominating set `D`
   satisfies `copNumber G ≤ D.card`.

Hypotheses:
* `H1`: Connected 2-regular graphs (cycles) on `Fin n`, `4 ≤ n` (proved immediately
  in `R5.H1` with `c(G) ≤ 2`).
* `H2`: Connected dense/high-degree graphs on `Fin n`, `4 ≤ n`, with `n ≤ Δ(G) + 2 √n`
  (proved immediately in `R5.H2` via `copNumber_le_domination_card`).
* `H3`: The open core: connected corner-free graphs on `Fin n`, `4 ≤ n`, with
  `∀ v, 2 ≤ G.degree v`, `∃ v, 3 ≤ G.degree v`, and `∀ v, G.degree v + 2 √n < n`.
-/

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R5

open SimpleGraph Finset MeynielConjecture

lemma copNumber_le_of_copsWin {V : Type} (G : SimpleGraph V) {k : ℕ} (h : CopsWin G k) :
    copNumber G ≤ k :=
  Nat.sInf_le h

lemma copsWin_copNumber {V : Type} [Fintype V] (G : SimpleGraph V) :
    CopsWin G (copNumber G) :=
  Nat.sInf_mem (show {k | CopsWin G k}.Nonempty from ⟨Fintype.card V, copsWin_card G⟩)

lemma copsCatchWithin_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k m : ℕ} {c : Fin k → V} {r : V}
    (h : CopsCatchWithin G k m c r) :
    CopsCatchWithin H k m (e ∘ c) (e r) := by
  induction m generalizing c r with
  | zero =>
    obtain ⟨i, hi⟩ := h
    exact ⟨i, congrArg e hi⟩
  | succ m ih =>
    rcases h with ⟨i, hi⟩ | ⟨c', hstep, hwin⟩
    · exact Or.inl ⟨i, congrArg e hi⟩
    · refine Or.inr ⟨e ∘ c', ?_, ?_⟩
      · intro i
        rcases hstep i with heq | hadj
        · exact Or.inl (congrArg e heq)
        · exact Or.inr (e.map_adj_iff.mpr hadj)
      · rcases hwin with ⟨i, hi⟩ | hnext
        · exact Or.inl ⟨i, congrArg e hi⟩
        · right
          intro r' hr'
          have hstep_r : Step G r (e.symm r') := by
            rcases hr' with heq | hadj
            · exact Or.inl (by rw [← heq, e.symm_apply_apply])
            · exact Or.inr (by
                have := e.symm.map_adj_iff.mpr hadj
                simpa using this)
          have := ih (hnext (e.symm r') hstep_r)
          simpa using this

lemma copNumber_le_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    copNumber H ≤ copNumber G := by
  obtain ⟨c, hc⟩ := copsWin_copNumber G
  refine copNumber_le_of_copsWin H ⟨e ∘ c, fun r => ?_⟩
  obtain ⟨m, hm⟩ := hc (e.symm r)
  exact ⟨m, by simpa using copsCatchWithin_iso e hm⟩

/-- Public domination upper bound: if `D` dominates `G`, then `copNumber G ≤ D.card`. -/
lemma copNumber_le_domination_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V)
    (hD : ∀ v : V, v ∈ D ∨ ∃ w ∈ D, G.Adj v w) :
    copNumber G ≤ D.card := by
  let eD : Fin D.card ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  refine copNumber_le_of_copsWin G ⟨fun i => (eD i).1, fun r => ?_⟩
  rcases hD r with hrD | ⟨w, hwD, hrw⟩
  · exact ⟨0, ⟨eD.symm ⟨r, hrD⟩, by simp⟩⟩
  · let i₀ : Fin D.card := eD.symm ⟨w, hwD⟩
    refine ⟨1, Or.inr ⟨fun i => if i = i₀ then r else (eD i).1, ?_, Or.inl ⟨i₀, by simp⟩⟩⟩
    intro i
    by_cases hi : i = i₀
    · subst hi
      dsimp only
      rw [if_pos rfl]
      have hval : (eD i₀).1 = w := by simp [i₀]
      rw [hval]
      exact Or.inr hrw.symm
    · dsimp only
      rw [if_neg hi]
      exact Or.inl rfl

/-- Retraction lemma (Nowakowski-Winkler 1983): if `u ≠ v` and `N_G[u] ⊆ N_G[v]`,
then `G` restricted to `{x | x ≠ u}` is connected and `copNumber G ≤ copNumber (G - u)`. -/
lemma corner_retract {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (u v : Fin n) (huv : u ≠ v) (hdom : ∀ w : Fin n, Step G u w → Step G v w) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m)),
      m < n ∧ G'.Connected ∧ copNumber G ≤ copNumber G' := by
  classical
  let S : Set (Fin n) := {x | x ≠ u}
  let m : ℕ := Fintype.card S
  let eS : S ≃ Fin m := Fintype.equivFin S
  let G' : SimpleGraph (Fin m) := G.comap fun i => (eS.symm i).1
  have hm_lt : m < n := by
    have hlt : Fintype.card S < Fintype.card (Fin n) :=
      Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        (fun hsurj => by obtain ⟨⟨x, hx⟩, hxeq⟩ := hsurj u; exact hx hxeq)
    simpa [m] using hlt
  have hvS : v ∈ S := huv.symm
  let rMap : Fin n → Fin m := fun x =>
    if hx : x = u then eS ⟨v, hvS⟩ else eS ⟨x, hx⟩
  have hrMap_val : ∀ i : Fin m, rMap ((eS.symm i).1) = i := by
    intro i
    have hne : ((eS.symm i).1) ≠ u := (eS.symm i).2
    rw [show rMap ((eS.symm i).1) = eS ⟨((eS.symm i).1), hne⟩ from dif_neg hne]
    convert eS.apply_symm_apply i
  have hrMap_step : ∀ x y : Fin n, Step G x y → Step G' (rMap x) (rMap y) := by
    intro x y hxy
    have hstep_val : ∀ a b : Fin n, (ha : a ≠ u) → (hb : b ≠ u) → Step G a b →
        Step G' (eS ⟨a, ha⟩) (eS ⟨b, hb⟩) := by
      intro a b ha hb hab
      rcases hab with rfl | hadj
      · exact Or.inl rfl
      · right
        change G.Adj (((eS.symm (eS ⟨a, ha⟩)).1)) (((eS.symm (eS ⟨b, hb⟩)).1))
        simpa using hadj
    by_cases hx : x = u <;> by_cases hy : y = u
    · subst x; subst y
      exact Or.inl rfl
    · subst x
      rw [show rMap u = eS ⟨v, hvS⟩ from dif_pos rfl, show rMap y = eS ⟨y, hy⟩ from dif_neg hy]
      exact hstep_val v y hvS hy (hdom y hxy)
    · subst y
      rw [show rMap x = eS ⟨x, hx⟩ from dif_neg hx, show rMap u = eS ⟨v, hvS⟩ from dif_pos rfl]
      have hux : Step G u x := hxy.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      have hvx : Step G v x := hdom x hux
      exact hstep_val x v hx hvS (hvx.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    · rw [show rMap x = eS ⟨x, hx⟩ from dif_neg hx, show rMap y = eS ⟨y, hy⟩ from dif_neg hy]
      exact hstep_val x y hx hy hxy
  have hG'_conn : G'.Connected := by
    have : Nonempty (Fin m) := ⟨eS ⟨v, hvS⟩⟩
    refine ⟨fun i j => ?_⟩
    have hreach : G.Reachable ((eS.symm i).1) ((eS.symm j).1) :=
      hconn.preconnected ((eS.symm i).1) ((eS.symm j).1)
    obtain ⟨p⟩ := hreach
    have hwalk_retract : ∀ {a b : Fin n}, G.Walk a b → G'.Reachable (rMap a) (rMap b) := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hadj _ ih =>
        have hst := hrMap_step _ _ (Or.inr hadj)
        rcases hst with heq | hadj'
        · exact heq ▸ ih
        · exact hadj'.reachable.trans ih
    have := hwalk_retract p
    rwa [hrMap_val i, hrMap_val j] at this
  have hcop_le : copNumber G ≤ copNumber G' := by
    obtain ⟨c₀, hc₀⟩ := copsWin_copNumber G'
    let k := copNumber G'
    have hlift : ∀ (t : ℕ) (c : Fin k → Fin m) (r : Fin n),
        CopsCatchWithin G' k t c (rMap r) →
        CopsCatchWithin G k (t + 1) (fun i => ((eS.symm (c i)).1)) r := by
      intro t
      induction t with
      | zero =>
        intro c r hcatch
        obtain ⟨i, hi⟩ := hcatch
        by_cases hru : r = u
        · subst r
          have hci : c i = eS ⟨v, hvS⟩ := by
            rw [hi]
            exact dif_pos rfl
          have hci_val : ((eS.symm (c i)).1) = v := by
            rw [hci]
            simp
          have huv_adj : G.Adj v u := by
            rcases hdom u (Or.inl rfl) with heq | hadj
            · exact (huv heq.symm).elim
            · exact hadj
          refine Or.inr ⟨fun j => if j = i then u else ((eS.symm (c j)).1), ?_, Or.inl ⟨i, by simp⟩⟩
          intro j
          by_cases hji : j = i
          · subst hji; dsimp only; rw [if_pos rfl, hci_val]; exact Or.inr huv_adj
          · simp [hji, Step]
        · have hci : c i = eS ⟨r, hru⟩ := by
            rw [hi]
            exact dif_neg hru
          have hci_val : ((eS.symm (c i)).1) = r := by
            rw [hci]
            simp
          exact Or.inl ⟨i, hci_val⟩
      | succ t ih =>
        intro c r hcatch
        rcases hcatch with ⟨i, hi⟩ | ⟨c', hstep', hwin'⟩
        · by_cases hru : r = u
          · subst r
            have hci : c i = eS ⟨v, hvS⟩ := by
              rw [hi]
              exact dif_pos rfl
            have hci_val : ((eS.symm (c i)).1) = v := by
              rw [hci]
              simp
            have huv_adj : G.Adj v u := by
              rcases hdom u (Or.inl rfl) with heq | hadj
              · exact (huv heq.symm).elim
              · exact hadj
            refine Or.inr ⟨fun j => if j = i then u else ((eS.symm (c j)).1), ?_, Or.inl ⟨i, by simp⟩⟩
            intro j
            by_cases hji : j = i
            · subst hji; dsimp only; rw [if_pos rfl, hci_val]; exact Or.inr huv_adj
            · simp [hji, Step]
          · have hci : c i = eS ⟨r, hru⟩ := by
              rw [hi]
              exact dif_neg hru
            have hci_val : ((eS.symm (c i)).1) = r := by
              rw [hci]
              simp
            exact Or.inl ⟨i, hci_val⟩
        · have hstep_G : ∀ i : Fin k, Step G ((eS.symm (c i)).1) ((eS.symm (c' i)).1) := by
            intro i
            rcases hstep' i with heq | hadj
            · exact Or.inl (congrArg (fun j => ((eS.symm j).1)) heq)
            · exact Or.inr hadj
          rcases hwin' with ⟨i, hi⟩ | hnext
          · refine Or.inr ⟨fun j => ((eS.symm (c' j)).1), hstep_G, ?_⟩
            by_cases hru : r = u
            · subst r
              have hci : c' i = eS ⟨v, hvS⟩ := by
                rw [hi]
                exact dif_pos rfl
              have hci_val : ((eS.symm (c' i)).1) = v := by
                rw [hci]
                simp
              right
              intro r' hr'
              have hvr' : Step G v r' := hdom r' hr'
              have hzero : CopsCatchWithin G k 1 (fun j => ((eS.symm (c' j)).1)) r' := by
                refine Or.inr ⟨fun j => if j = i then r' else ((eS.symm (c' j)).1), ?_,
                  Or.inl ⟨i, by simp⟩⟩
                intro j
                by_cases hji : j = i
                · subst hji; dsimp only; rw [if_pos rfl, hci_val]; exact hvr'
                · simp [hji, Step]
              -- Lift `CopsCatchWithin G k 1` to `t + 1` via monotonicity in rounds
              have hmono : ∀ a b : ℕ, a ≤ b → ∀ (cc : Fin k → Fin n) (rr : Fin n),
                  CopsCatchWithin G k a cc rr → CopsCatchWithin G k b cc rr := by
                intro a
                induction a with
                | zero =>
                  intro b _ cc rr h0
                  cases b with
                  | zero => exact h0
                  | succ b' => exact Or.inl h0
                | succ a' iha =>
                  intro b hab cc rr ha'
                  cases b with
                  | zero => omega
                  | succ b' =>
                    rcases ha' with hhit | ⟨cc', hst, hhit' | hcont⟩
                    · exact Or.inl hhit
                    · exact Or.inr ⟨cc', hst, Or.inl hhit'⟩
                    · exact Or.inr ⟨cc', hst, Or.inr fun rr' hrr' =>
                        iha b' (by omega) cc' rr' (hcont rr' hrr')⟩
              exact hmono 1 (t + 1) (by omega) _ r' hzero
            · have hci : c' i = eS ⟨r, hru⟩ := by
                rw [hi]
                exact dif_neg hru
              have hci_val : ((eS.symm (c' i)).1) = r := by
                rw [hci]
                simp
              exact Or.inl ⟨i, hci_val⟩
          · refine Or.inr ⟨fun j => ((eS.symm (c' j)).1), hstep_G, Or.inr fun r' hr' => ?_⟩
            exact ih c' r' (hnext (rMap r') (hrMap_step r r' hr'))
    refine copNumber_le_of_copsWin G ⟨fun i => ((eS.symm (c₀ i)).1), fun r => ?_⟩
    obtain ⟨t, ht⟩ := hc₀ (rMap r)
    exact ⟨t + 1, hlift t c₀ r ht⟩
  exact ⟨m, G', hm_lt, hG'_conn, hcop_le⟩

/-- Iterated corner elimination: every connected graph on `Fin n` reduces to a connected
corner-free core `G₀` on `Fin m` with `1 ≤ m ≤ n` and `copNumber G ≤ copNumber G₀`. -/
lemma exists_corner_free_core :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
      ∃ (m : ℕ) (G₀ : SimpleGraph (Fin m)),
        1 ≤ m ∧ m ≤ n ∧ G₀.Connected ∧ copNumber G ≤ copNumber G₀ ∧
        ∀ u v : Fin m, u ≠ v → ∃ w : Fin m, Step G₀ u w ∧ ¬ Step G₀ v w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hconn
    by_cases hcor : ∃ u v : Fin n, u ≠ v ∧ ∀ w : Fin n, Step G u w → Step G v w
    · obtain ⟨u, v, huv, hdom⟩ := hcor
      obtain ⟨m, G', hmlt, hG'conn, hcop⟩ := corner_retract G hconn u v huv hdom
      obtain ⟨m₀, G₀, h1m₀, hm₀m, hG₀conn, hcop₀, hcf⟩ := ih m hmlt G' hG'conn
      exact ⟨m₀, G₀, h1m₀, hm₀m.trans hmlt.le, hG₀conn, hcop.trans hcop₀, hcf⟩
    · push Not at hcor
      have h1n : 1 ≤ n := by
        obtain ⟨x⟩ := hconn.nonempty
        have := x.2
        omega
      exact ⟨n, G, h1n, le_rfl, hconn, le_rfl, hcor⟩

/-- Any nontrivial connected corner-free graph has minimum degree at least `2` and at least
`4` vertices. -/
lemma corner_free_minDegree_ge_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ n)
    (hcf : ∀ u v : Fin n, u ≠ v → ∃ w : Fin n, Step G u w ∧ ¬ Step G v w) :
    (∀ u : Fin n, 2 ≤ G.degree u) ∧ 4 ≤ n := by
  have hdeg2 : ∀ u : Fin n, 2 ≤ G.degree u := by
    intro u
    by_contra hlt
    have hle1 : G.degree u ≤ 1 := by omega
    have hpos : 0 < G.degree u := by
      have hnt : Nontrivial (Fin n) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      obtain ⟨y, hyu⟩ := exists_ne u
      obtain ⟨p⟩ := hconn.preconnected u y
      cases p with
      | nil => exact (hyu rfl).elim
      | cons hadj _ =>
        exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset u _).mpr hadj⟩
    have hdeg1 : G.degree u = 1 := by omega
    obtain ⟨v, huv, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg1
    obtain ⟨w, huw, hnotvw⟩ := hcf u v huv.ne
    apply hnotvw
    rcases huw with rfl | hadj
    · exact Or.inr huv.symm
    · have hwv : w = v := huniq w hadj
      exact Or.inl hwv.symm
  refine ⟨hdeg2, ?_⟩
  by_contra hlt4
  have hn_cases : n = 2 ∨ n = 3 := by omega
  rcases hn_cases with rfl | rfl
  · have hlt := G.degree_lt_card_verts (0 : Fin 2)
    have h2 := hdeg2 0
    rw [Fintype.card_fin] at hlt
    omega
  · -- For n = 3, degree ≥ 2 forces every vertex to be adjacent to all other vertices (`K_3`),
    -- contradicting corner-freeness on `0 ≠ 1`.
    obtain ⟨w, h0w, hnot1w⟩ := hcf (0 : Fin 3) (1 : Fin 3) (by decide)
    apply hnot1w
    by_cases hw1 : w = 1
    · exact Or.inl hw1.symm
    · right
      have hsub : G.neighborFinset (1 : Fin 3) ⊆ Finset.univ.erase (1 : Fin 3) := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset 1 x).mp hx).ne.symm, Finset.mem_univ x⟩
      have heq : G.neighborFinset (1 : Fin 3) = Finset.univ.erase (1 : Fin 3) := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        have h2 := hdeg2 1
        have hcard : (Finset.univ.erase (1 : Fin 3)).card = 2 := by decide
        rw [hcard]
        exact h2
      have hw_in : w ∈ G.neighborFinset (1 : Fin 3) := by
        rw [heq]
        exact Finset.mem_erase.mpr ⟨hw1, Finset.mem_univ w⟩
      exact (G.mem_neighborFinset 1 w).mp hw_in

/-- Hypothesis 1 (Aigner-Fromme 1984): Meyniel's bound for connected 2-regular graphs
(cycles) on `Fin n` with `4 ≤ n`. Proved immediately in `R5.H1` (`c(G) ≤ 2`). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n → G.Connected → (∀ v : Fin n, G.degree v = 2) →
    (copNumber G : ℝ) ≤ C * Real.sqrt n

/-- Hypothesis 2: Meyniel's bound for connected dense/high-degree graphs on `Fin n` with
`4 ≤ n` and `∃ v, n ≤ G.degree v + 2 √n`. Proved immediately in `R5.H2`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n → G.Connected → (∃ v : Fin n, (n : ℝ) ≤ (G.degree v : ℝ) + 2 * Real.sqrt n) →
    (copNumber G : ℝ) ≤ C * Real.sqrt n

/-- Hypothesis 3 (open core): Meyniel's bound for connected corner-free graphs on `Fin n`
with `4 ≤ n`, minimum degree at least `2`, maximum degree at least `3`, and every vertex
having degree strictly below `n - 2 √n`. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n → G.Connected →
    (∀ u v : Fin n, u ≠ v → ∃ w : Fin n, Step G u w ∧ ¬ Step G v w) →
    (∀ v : Fin n, 2 ≤ G.degree v) →
    (∃ v : Fin n, 3 ≤ G.degree v) →
    (∀ v : Fin n, (G.degree v : ℝ) + 2 * Real.sqrt n < (n : ℝ)) →
    (copNumber G : ℝ) ≤ C * Real.sqrt n

theorem main : H1 → H2 → H3 → type_of% @MeynielConjecture.meyniel_conjecture := by
  rintro ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩ ⟨C₃, hC₃, h3⟩
  let C : ℝ := max 1 (max C₁ (max C₂ C₃))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1C : 1 ≤ C := le_max_left _ _
  have hC₁C : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂C : C₂ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₃C : C₃ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro V _ G hconn
  classical
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let Gfin : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g Gfin :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  have hGfin_conn : Gfin.Connected := iso.connected_iff.mp hconn
  have hcop_fin : copNumber G ≤ copNumber Gfin := copNumber_le_of_iso iso.symm
  obtain ⟨m, G₀, h1m, hmn, hG₀conn, hcop_core, hcf⟩ := exists_corner_free_core n Gfin hGfin_conn
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hcop_le : (copNumber G : ℝ) ≤ (copNumber G₀ : ℝ) :=
    Nat.cast_le.mpr (hcop_fin.trans hcop_core)
  by_cases hm1 : m = 1
  · have hcop1 : copNumber G₀ ≤ 1 := by
      have hcard := copNumber_le_of_copsWin G₀ (copsWin_card G₀)
      rw [Fintype.card_fin] at hcard
      omega
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1n
    calc (copNumber G : ℝ) ≤ (copNumber G₀ : ℝ) := hcop_le
      _ ≤ 1 := by exact_mod_cast hcop1
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ C * Real.sqrt (n : ℝ) := mul_le_mul h1C hsqrt1 zero_le_one hC_pos.le
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨hdeg2, hm4⟩ := corner_free_minDegree_ge_two G₀ hG₀conn hm2 hcf
    by_cases hreg2 : ∀ v : Fin m, G₀.degree v = 2
    · have hb := h1 m G₀ hm4 hG₀conn hreg2
      calc (copNumber G : ℝ) ≤ (copNumber G₀ : ℝ) := hcop_le
        _ ≤ C₁ * Real.sqrt (m : ℝ) := hb
        _ ≤ C * Real.sqrt (n : ℝ) := mul_le_mul hC₁C hsqrt_le hsqrt_nonneg hC_pos.le
    · have hex3 : ∃ v : Fin m, 3 ≤ G₀.degree v := by
        push Not at hreg2
        obtain ⟨v, hv⟩ := hreg2
        have := hdeg2 v
        exact ⟨v, by omega⟩
      by_cases hdense : ∃ v : Fin m, (m : ℝ) ≤ (G₀.degree v : ℝ) + 2 * Real.sqrt (m : ℝ)
      · have hb := h2 m G₀ hm4 hG₀conn hdense
        calc (copNumber G : ℝ) ≤ (copNumber G₀ : ℝ) := hcop_le
          _ ≤ C₂ * Real.sqrt (m : ℝ) := hb
          _ ≤ C * Real.sqrt (n : ℝ) := mul_le_mul hC₂C hsqrt_le hsqrt_nonneg hC_pos.le
      · push Not at hdense
        have hb := h3 m G₀ hm4 hG₀conn hcf hdeg2 hex3 hdense
        calc (copNumber G : ℝ) ≤ (copNumber G₀ : ℝ) := hcop_le
          _ ≤ C₃ * Real.sqrt (m : ℝ) := hb
          _ ≤ C * Real.sqrt (n : ℝ) := mul_le_mul hC₃C hsqrt_le hsqrt_nonneg hC_pos.le

end OMA.R_MeynielConjecture_meyniel_conjecture_R5
