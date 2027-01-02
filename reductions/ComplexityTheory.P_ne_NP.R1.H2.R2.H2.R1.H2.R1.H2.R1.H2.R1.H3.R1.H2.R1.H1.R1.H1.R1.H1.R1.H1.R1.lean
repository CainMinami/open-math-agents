import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Garey-Johnson `[GT11]` / Kirkpatrick-Hell (STOC 1978) Reduction: `3-Partite Triangle-Factor ≤_p 4-Partite K_4-Factor` (`...H1.R1`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1`
(worst-case decision hardness of `4-Partite K_4-Factor`) to two obligations:
- `H1`: worst-case decision hardness of `3-Partite Triangle-Factor` (`K_3-Factor`, Garey-Johnson `[GT11]`)
  on structured undirected graphs `(verts, E) : List Bool × List (ℕ × ℕ)` with `k = verts.length`
  vertices in each of the three parts `[0..k), [k..2k), [2k..3k)`.
- `H2`: polynomial-time closure of composing any polynomial-time `4-Partite K_4-Factor` decider `D'`
  with the quadratic padding compiler `(v, E) ↦ (v, E ++ padEdges v.length)` adding all edges between
  part `D = [3k..4k)` and `A ∪ B ∪ C`.

Inline inside `theorem main`, we prove unconditional equivalence `hasK3Factor k E ↔ hasK4Factor k (E ++ padEdges k)`:
every padding edge has second endpoint `≥ 3k`, so edges inside `[0..3k)` are unchanged while every
triple `(a, k+b, 2k+c)` connects completely to `3k + d` for every `d < k`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

private def isK3 (k : ℕ) (E : List (ℕ × ℕ)) (a b c : ℕ) : Bool :=
  hasEdge E a (k + b) && hasEdge E a (2 * k + c) && hasEdge E (k + b) (2 * k + c)

private def isK4 (k : ℕ) (E : List (ℕ × ℕ)) (a b c d : ℕ) : Bool :=
  hasEdge E a (k + b) && hasEdge E a (2 * k + c) && hasEdge E a (3 * k + d) &&
  hasEdge E (k + b) (2 * k + c) && hasEdge E (k + b) (3 * k + d) &&
  hasEdge E (2 * k + c) (3 * k + d)

private def padEdges (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun x =>
    (List.range k).flatMap fun d =>
      [(x, 3 * k + d), (k + x, 3 * k + d), (2 * k + x, 3 * k + d)]

private lemma hasEdge_append_pad_lt (k : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ)
    (hu : u < 3 * k) (hv : v < 3 * k) :
    hasEdge (E ++ padEdges k) u v = hasEdge E u v := by
  unfold hasEdge
  rw [List.any_append]
  suffices hpad : (padEdges k).any
      (fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))) = false by
    rw [hpad, Bool.or_false]
  rw [List.any_eq_false]
  intro e he
  unfold padEdges at he
  rcases List.mem_flatMap.mp he with ⟨x, _, hxd⟩
  rcases List.mem_flatMap.mp hxd with ⟨d, _, hed⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
  rcases hed with rfl | rfl | rfl <;>
    (simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)

private lemma hasEdge_append_pad_mem (k : ℕ) (E : List (ℕ × ℕ)) (u d : ℕ)
    (hmem : (u, 3 * k + d) ∈ padEdges k) :
    hasEdge (E ++ padEdges k) u (3 * k + d) = true := by
  unfold hasEdge
  rw [List.any_eq_true]
  exact ⟨(u, 3 * k + d), List.mem_append_right E hmem, by simp⟩

private lemma mem_padEdges_parts (k x d : ℕ) (hx : x < k) (hd : d < k) :
    (x, 3 * k + d) ∈ padEdges k ∧
    (k + x, 3 * k + d) ∈ padEdges k ∧
    (2 * k + x, 3 * k + d) ∈ padEdges k := by
  unfold padEdges
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx,
      List.mem_flatMap.mpr ⟨d, List.mem_range.mpr hd, by simp⟩⟩

private lemma k4_pad_iff_k3 (k : ℕ) (E : List (ℕ × ℕ)) :
    (∃ f1 f2 f3 : Fin k → Fin k,
        Function.Bijective f1 ∧ Function.Bijective f2 ∧ Function.Bijective f3 ∧
        ∀ a : Fin k, isK4 k (E ++ padEdges k) a.1 (f1 a).1 (f2 a).1 (f3 a).1 = true) ↔
    (∃ f1 f2 : Fin k → Fin k,
        Function.Bijective f1 ∧ Function.Bijective f2 ∧
        ∀ a : Fin k, isK3 k E a.1 (f1 a).1 (f2 a).1 = true) := by
  constructor
  · rintro ⟨f1, f2, f3, hf1, hf2, _, hk4⟩
    refine ⟨f1, f2, hf1, hf2, fun a => ?_⟩
    have h := hk4 a
    unfold isK4 at h
    unfold isK3
    have ha : a.1 < 3 * k := by omega
    have hb : k + (f1 a).1 < 3 * k := by have := (f1 a).2; omega
    have hc : 2 * k + (f2 a).1 < 3 * k := by have := (f2 a).2; omega
    rw [hasEdge_append_pad_lt k E a.1 (k + (f1 a).1) ha hb,
        hasEdge_append_pad_lt k E a.1 (2 * k + (f2 a).1) ha hc,
        hasEdge_append_pad_lt k E (k + (f1 a).1) (2 * k + (f2 a).1) hb hc] at h
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.2⟩
  · rintro ⟨f1, f2, hf1, hf2, hk3⟩
    refine ⟨f1, f2, id, hf1, hf2, Function.bijective_id, fun a => ?_⟩
    have h := hk3 a
    unfold isK3 at h
    unfold isK4
    dsimp only [id]
    have ha : a.1 < 3 * k := by omega
    have hb : k + (f1 a).1 < 3 * k := by have := (f1 a).2; omega
    have hc : 2 * k + (f2 a).1 < 3 * k := by have := (f2 a).2; omega
    rw [hasEdge_append_pad_lt k E a.1 (k + (f1 a).1) ha hb,
        hasEdge_append_pad_lt k E a.1 (2 * k + (f2 a).1) ha hc,
        hasEdge_append_pad_lt k E (k + (f1 a).1) (2 * k + (f2 a).1) hb hc,
        hasEdge_append_pad_mem k E a.1 a.1 (mem_padEdges_parts k a.1 a.1 a.2 a.2).1,
        hasEdge_append_pad_mem k E (k + (f1 a).1) a.1 (mem_padEdges_parts k (f1 a).1 a.1 (f1 a).2 a.2).2.1,
        hasEdge_append_pad_mem k E (2 * k + (f2 a).1) a.1 (mem_padEdges_parts k (f2 a).1 a.1 (f2 a).2 a.2).2.2]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨h.1.1, h.1.2⟩, trivial⟩, h.2⟩, trivial⟩, trivial⟩

/-- Worst-case decision hardness of `3-Partite Triangle-Factor` (Garey-Johnson `[GT11]`). -/
def H1 : Prop :=
  let hasEdge := fun (E : List (ℕ × ℕ)) (u v : ℕ) =>
    E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))
  let isK3 := fun (k : ℕ) (E : List (ℕ × ℕ)) (a b c : ℕ) =>
    hasEdge E a (k + b) && hasEdge E a (2 * k + c) && hasEdge E (k + b) (2 * k + c)
  let hasK3Factor := fun (k : ℕ) (E : List (ℕ × ℕ)) =>
    ∃ f1 f2 : Fin k → Fin k,
      Function.Bijective f1 ∧ Function.Bijective f2 ∧
      ∀ a : Fin k, isK3 k E a.1 (f1 a).1 (f2 a).1 = true
  ¬ ∃ D : List Bool × List (ℕ × ℕ) → Bool, IsPolyTime D ∧
    ∀ p : List Bool × List (ℕ × ℕ), D p = true ↔ hasK3Factor p.1.length p.2

/-- Polynomial-time closure of composing any polynomial-time `4-Partite K_4-Factor` decider `D'`
with the complete-4th-part padding compiler `(v, E) ↦ (v, E ++ padEdges v.length)`. -/
def H2 : Prop :=
  let padEdges := fun k : ℕ =>
    (List.range k).flatMap fun x =>
      (List.range k).flatMap fun d =>
        [(x, 3 * k + d), (k + x, 3 * k + d), (2 * k + x, 3 * k + d)]
  ∀ D' : List Bool × List (ℕ × ℕ) → Bool, IsPolyTime D' →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ) => D' (p.1, p.2 ++ padEdges p.1.length))

theorem main :
    H1 → H2 →
      OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  rintro ⟨D', hD', hD'spec⟩
  apply h1
  refine ⟨fun p => D' (p.1, p.2 ++ padEdges p.1.length), h2 D' hD', fun p => ?_⟩
  have hds := hD'spec (p.1, p.2 ++ padEdges p.1.length)
  dsimp only at hds
  exact hds.trans (k4_pad_iff_k3 p.1.length p.2)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
