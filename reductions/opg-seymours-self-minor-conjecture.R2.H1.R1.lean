import OMAReductions.R_opg_seymours_self_minor_conjecture_R2
import Mathlib

/-!
# Rayless graphs: twin families and cut vertices

Let G be connected, countably infinite and rayless.

If infinitely many vertices x 0, x 1, ... share one neighbourhood, shift them:
send x i to x (i+1) and fix every other vertex. Such twins are pairwise
non-adjacent, and x i and x (i+1) have the same neighbours, so the shift
preserves adjacency. It is injective and misses x 0, a proper self-minor with
singleton branch sets. This covers every vertex with infinitely many leaves.

Otherwise the two tasks are split by the cut structure. H1 has a vertex whose
removal leaves infinitely many components. In H2 every removal leaves finitely
many, and the reduction also supplies a vertex of infinite degree. That is the
Koenig-type lemma below: with finite neighbourhoods one extends a geodesic
from a base point forever, building a ray. The lemma is taken from the fleet
rescue of the parent leaf, proved by worker v.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H1_R1

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

private lemma twin_shift {V : Type} (G : SimpleGraph V) (x : ℕ ↪ V)
    (hx : ∀ i j, G.neighborSet (x i) = G.neighborSet (x j)) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let σ : V → V := fun v => if h : ∃ i, x i = v then x (h.choose + 1) else v
  have σx (i : ℕ) : σ (x i) = x (i+1) := by
    have h : ∃ j, x j = x i := ⟨i, rfl⟩
    change (if h : ∃ j, x j = x i then x (h.choose + 1) else x i) = x (i+1)
    rw [dif_pos h, x.injective h.choose_spec]
  have σo {v : V} (hv : ¬ ∃ i, x i = v) : σ v = v := dif_neg hv
  have nadj (i j : ℕ) : ¬ G.Adj (x i) (x j) := fun h => by
    have hm : x j ∈ G.neighborSet (x i) := h
    rw [hx i j] at hm
    exact G.loopless.irrefl _ hm
  have shift (i : ℕ) (v : V) (h : G.Adj (x i) v) : G.Adj (x (i+1)) v := by
    have hm : v ∈ G.neighborSet (x i) := h
    rw [hx i (i+1)] at hm
    exact hm
  have inj : Function.Injective σ := by
    intro u v e
    by_cases hu : ∃ i, x i = u <;> by_cases hv : ∃ j, x j = v
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rw [σx, σx] at e
      have := x.injective e
      rw [show i = j by omega]
    · obtain ⟨i, rfl⟩ := hu
      rw [σx, σo hv] at e
      exact (hv ⟨i+1, e⟩).elim
    · obtain ⟨j, rfl⟩ := hv
      rw [σx, σo hu] at e
      exact (hu ⟨j+1, e.symm⟩).elim
    · rwa [σo hu, σo hv] at e
  refine ⟨fun v => {σ v}, ⟨fun v => Connected.of_subsingleton, ?_, ?_⟩, ?_⟩
  · intro u v huv
    rw [Set.disjoint_singleton]
    exact fun e => huv (inj e)
  · intro u v huv
    refine ⟨σ u, rfl, σ v, rfl, ?_⟩
    by_cases hu : ∃ i, x i = u <;> by_cases hv : ∃ j, x j = v
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      exact (nadj i j huv).elim
    · obtain ⟨i, rfl⟩ := hu
      rw [σx, σo hv]
      exact shift i v huv
    · obtain ⟨j, rfl⟩ := hv
      rw [σx, σo hu]
      exact (shift j u huv.symm).symm
    · rwa [σo hu, σo hv]
  · left
    refine ⟨x 0, fun v hv => ?_⟩
    rw [Set.mem_singleton_iff] at hv
    by_cases h : ∃ i, x i = v
    · obtain ⟨i, rfl⟩ := h
      rw [σx] at hv
      have := x.injective hv
      omega
    · rw [σo h] at hv
      exact h ⟨0, hv⟩

private lemma below_step {V : Type} (G : SimpleGraph V) (hc : G.Connected) (o v : V)
    (hfin : (G.neighborSet v).Finite)
    (hinf : {w | G.dist o w = G.dist o v + G.dist v w}.Infinite) :
    ∃ u, G.Adj v u ∧ G.dist o u = G.dist o v + 1 ∧
      {w | G.dist o w = G.dist o u + G.dist u w}.Infinite := by
  classical
  let S : Set V := {u | G.Adj v u ∧ G.dist o u = G.dist o v + 1}
  have key : ∀ w ∈ {w | G.dist o w = G.dist o v + G.dist v w}, w ≠ v →
      w ∈ ⋃ u ∈ S, {w | G.dist o w = G.dist o u + G.dist u w} := by
    intro w hw hne
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v w
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ u _ h q =>
      simp only [Walk.length_cons] at hp
      have hq : G.dist u w ≤ q.length := dist_le q
      have t1 : G.dist o w ≤ G.dist o u + G.dist u w := hc.dist_triangle
      have t2 : G.dist o u ≤ G.dist o v + G.dist v u := hc.dist_triangle
      have hvu : G.dist v u = 1 := dist_eq_one_iff_adj.mpr h
      have hw' : G.dist o w = G.dist o v + G.dist v w := hw
      refine Set.mem_biUnion (x := u) (show u ∈ S from ⟨h, by omega⟩) ?_
      show G.dist o w = G.dist o u + G.dist u w
      omega
  by_contra hno
  push Not at hno
  have hfinU : (⋃ u ∈ S, {w | G.dist o w = G.dist o u + G.dist u w}).Finite := by
    apply Set.Finite.biUnion (hfin.subset (fun u hu => hu.1))
    intro u hu
    exact hno u hu.1 hu.2
  have hsub : {w | G.dist o w = G.dist o v + G.dist v w} ⊆
      insert v (⋃ u ∈ S, {w | G.dist o w = G.dist o u + G.dist u w}) := by
    intro w hw
    by_cases h : w = v
    · exact Or.inl h
    · exact Or.inr (key w hw h)
  exact hinf ((hfinU.insert v).subset hsub)

private lemma infinite_degree {V : Type} [Infinite V] (G : SimpleGraph V) (hc : G.Connected)
    (hr : ¬ ∃ f : ℕ ↪ V, ∀ n, G.Adj (f n) (f (n+1))) :
    ∃ v, (G.neighborSet v).Infinite := by
  classical
  by_contra hno
  push Not at hno
  have hfin : ∀ v, (G.neighborSet v).Finite := hno
  obtain ⟨o⟩ := hc.nonempty
  let P : V → Prop := fun v => {w | G.dist o w = G.dist o v + G.dist v w}.Infinite
  have h0 : P o := by
    have e : {w | G.dist o w = G.dist o o + G.dist o w} = Set.univ := by
      ext w
      simp
    show {w | G.dist o w = G.dist o o + G.dist o w}.Infinite
    rw [e]
    exact Set.infinite_univ
  have step : ∀ v : {v // P v}, ∃ u : {u // P u},
      G.Adj v.1 u.1 ∧ G.dist o u.1 = G.dist o v.1 + 1 := by
    intro v
    obtain ⟨u, hadj, hd, hu⟩ := below_step G hc o v.1 (hfin v.1) v.2
    exact ⟨⟨u, hu⟩, hadj, hd⟩
  choose nxt hnxt using step
  let x : ℕ → {v // P v} := fun n => nxt^[n] ⟨o, h0⟩
  have hx : ∀ n, x (n+1) = nxt (x n) := fun n => Function.iterate_succ_apply' nxt n _
  have hd : ∀ n, G.dist o (x n).1 = n := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih => rw [hx, (hnxt (x n)).2, ih]
  have hinj : Function.Injective (fun n => (x n).1) := by
    intro m n h
    have e := congrArg (G.dist o) h
    simp only [hd] at e
    exact e
  exact hr ⟨⟨fun n => (x n).1, hinj⟩, fun n => by
    show G.Adj (x n).1 (x (n+1)).1
    rw [hx]
    exact (hnxt (x n)).1⟩

/-- Twin-free rayless graphs with a vertex whose removal leaves infinitely many components. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (¬ ∃ f : ℕ ↪ V, ∀ n, G.Adj (f n) (f (n+1))) →
    (¬ ∃ x : ℕ ↪ V, ∀ i j, G.neighborSet (x i) = G.neighborSet (x j)) →
    (∃ v : V, Infinite (G.induce {w | w ≠ v}).ConnectedComponent) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Twin-free rayless graphs where every vertex removal leaves finitely many components. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (¬ ∃ f : ℕ ↪ V, ∀ n, G.Adj (f n) (f (n+1))) →
    (¬ ∃ x : ℕ ↪ V, ∀ i j, G.neighborSet (x i) = G.neighborSet (x j)) →
    (∀ v : V, Finite (G.induce {w | w ≠ v}).ConnectedComponent) →
    (∃ v : V, (G.neighborSet v).Infinite) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2.H1 := by
  intro h1 h2 V _ _ G hc hr
  by_cases tw : ∃ x : ℕ ↪ V, ∀ i j, G.neighborSet (x i) = G.neighborSet (x j)
  · obtain ⟨x, hx⟩ := tw
    exact twin_shift G x hx
  by_cases cut : ∃ v : V, Infinite (G.induce {w | w ≠ v}).ConnectedComponent
  · exact h1 V G hc hr tw cut
  · refine h2 V G hc hr tw (fun v => ?_) (infinite_degree G hc hr)
    exact not_infinite_iff_finite.mp (fun h => cut ⟨v, h⟩)

end OMA.R_opg_seymours_self_minor_conjecture_R2_H1_R1
