import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Karp (1972) / Garey-Johnson `[SP2] → [GT11]` Reduction: `X3C ≤_p 3-Partite Triangle-Factor` (`...H1.R1`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1`
(worst-case decision hardness of `3-Partite Triangle-Factor`) to two obligations:
- `H1`: worst-case decision hardness of Karp (1972) Exact Cover by 3-Sets (`X3C`) on structured
  instances `(verts, F) : List Bool × List (ℕ × ℕ × ℕ)` with universe `{0 .. 3 * verts.length - 1}`.
- `H2`: polynomial-time closure of composing any polynomial-time `3-Partite Triangle-Factor` decider
  `D'` with the quadratic 3-tooth gear compiler `compileGear`.

Inline inside `theorem main`, we prove exact equivalence `hasX3C n F ↔ hasK3Factor (3*(n+m)) (gearEdges n F)`:
each gear vertex `b_{j,r}` participates in exactly two triangles (inner `(a_{j,r}, b_{j,r}, c_{j,r})`
and outer `(el_{j,r}, b_{j,r}, c_{j,(r+1)%3})`), forcing all three teeth of set `j` to lock
identically; in the completeness direction, routing leftover `a_{j,r}` (`j ∈ S`) to garbage pair
`(gb_{el_{j,r}}, gc_{el_{j,r}})` yields explicit bijections `f1, f2` on `Fin (3*(n+m))`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

private def isK3 (k : ℕ) (E : List (ℕ × ℕ)) (a b c : ℕ) : Bool :=
  hasEdge E a (k + b) && hasEdge E a (2 * k + c) && hasEdge E (k + b) (2 * k + c)

private def validX3C (n : ℕ) (F : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ F, t.1 < 3 * n ∧ t.2.1 < 3 * n ∧ t.2.2 < 3 * n ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private def hasX3C (n : ℕ) (F : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range F.length ∧
    ∀ x < 3 * n, (S.filter fun j =>
      let t := F[j]?.getD (0, 0, 0)
      x = t.1 ∨ x = t.2.1 ∨ x = t.2.2).card = 1

private def toothEl (F : List (ℕ × ℕ × ℕ)) (j r : ℕ) : ℕ :=
  let t := F[j]?.getD (0, 0, 0)
  if r = 0 then t.1 else if r = 1 then t.2.1 else t.2.2

private def gearEdges (n : ℕ) (F : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  let m := F.length
  let k := 3 * (n + m)
  let sets := (List.range m).flatMap fun j =>
    let t := F[j]?.getD (0, 0, 0)
    let a0 := 3 * n + 3 * j
    let a1 := a0 + 1
    let a2 := a0 + 2
    [(a0, k + a0), (a0, 2 * k + a0), (k + a0, 2 * k + a0),
     (t.1, k + a0), (t.1, 2 * k + a1), (k + a0, 2 * k + a1),
     (a1, k + a1), (a1, 2 * k + a1), (k + a1, 2 * k + a1),
     (t.2.1, k + a1), (t.2.1, 2 * k + a2), (k + a1, 2 * k + a2),
     (a2, k + a2), (a2, 2 * k + a2), (k + a2, 2 * k + a2),
     (t.2.2, k + a2), (t.2.2, 2 * k + a0), (k + a2, 2 * k + a0)]
  let garb := (List.range (3 * n)).flatMap fun t =>
    (k + t, 2 * k + t) :: (List.range (3 * m)).flatMap fun i =>
      [(3 * n + i, k + t), (3 * n + i, 2 * k + t)]
  sets ++ garb

private lemma validX3C_get (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (j : ℕ) (hj : j < F.length) :
    (F[j]?.getD (0, 0, 0)).1 < 3 * n ∧ (F[j]?.getD (0, 0, 0)).2.1 < 3 * n ∧
      (F[j]?.getD (0, 0, 0)).2.2 < 3 * n ∧
      (F[j]?.getD (0, 0, 0)).1 ≠ (F[j]?.getD (0, 0, 0)).2.1 ∧
      (F[j]?.getD (0, 0, 0)).1 ≠ (F[j]?.getD (0, 0, 0)).2.2 ∧
      (F[j]?.getD (0, 0, 0)).2.1 ≠ (F[j]?.getD (0, 0, 0)).2.2 := by
  have hmem : F[j]?.getD (0, 0, 0) ∈ F := by
    rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem hj
  exact hv _ hmem

private lemma toothEl_lt (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (j r : ℕ) (hj : j < F.length) : toothEl F j r < 3 * n := by
  have h := validX3C_get n F hv j hj
  unfold toothEl; dsimp only; split_ifs <;> omega

private lemma toothEl_inj (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (j r₁ r₂ : ℕ) (hj : j < F.length) (hr1 : r₁ < 3) (hr2 : r₂ < 3)
    (heq : toothEl F j r₁ = toothEl F j r₂) : r₁ = r₂ := by
  have h := validX3C_get n F hv j hj
  unfold toothEl at heq; dsimp only at heq
  interval_cases r₁ <;> interval_cases r₂ <;> simp_all

private lemma mem_gearEdges_ordered (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (e : ℕ × ℕ) (he : e ∈ gearEdges n F) :
    let k := 3 * (n + F.length)
    (e.1 < k ∧ k ≤ e.2 ∧ e.2 < 3 * k) ∨ (k ≤ e.1 ∧ e.1 < 2 * k ∧ 2 * k ≤ e.2 ∧ e.2 < 3 * k) := by
  dsimp only
  unfold gearEdges at he
  rw [List.mem_append] at he
  rcases he with hs | hg
  · rcases List.mem_flatMap.mp hs with ⟨j, hj, hej⟩
    have hjm : j < F.length := List.mem_range.mp hj
    have hvj := validX3C_get n F hv j hjm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
    rcases hej with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)
  · rcases List.mem_flatMap.mp hg with ⟨t, ht, het⟩
    have htn : t < 3 * n := List.mem_range.mp ht
    rw [List.mem_cons] at het
    rcases het with rfl | het
    · exact Or.inr (by dsimp only; omega)
    · rcases List.mem_flatMap.mp het with ⟨i, hi, hei⟩
      have him : i < 3 * F.length := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hei
      rcases hei with rfl | rfl <;> exact Or.inl (by dsimp only; omega)

private lemma hasEdge_gear_iff (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (u v : ℕ) (huv : u < v) :
    hasEdge (gearEdges n F) u v = true ↔ (u, v) ∈ gearEdges n F := by
  unfold hasEdge
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hcond⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases e with ⟨a, b⟩; dsimp only at h1 h2; subst h1; subst h2; exact he
    · have hord := mem_gearEdges_ordered n F hv e he
      rcases hord with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  · intro hmem
    exact ⟨(u, v), hmem, by simp⟩

private lemma gear_edge_AB_inv (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (a j r : ℕ) (hj : j < F.length) (hr : r < 3)
    (hmem : (a, 3 * (n + F.length) + (3 * n + 3 * j + r)) ∈ gearEdges n F) :
    a = 3 * n + 3 * j + r ∨ a = toothEl F j r := by
  unfold gearEdges at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hs | hg
  · rcases List.mem_flatMap.mp hs with ⟨j', hj', hej⟩
    have hj'm : j' < F.length := List.mem_range.mp hj'
    have hvj' := validX3C_get n F hv j' hj'm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hej
    unfold toothEl; dsimp only
    rcases hej with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals
      first
      | omega
      | (have hjeq : j' = j := by omega
         subst hjeq
         interval_cases r <;> first | omega | (exact Or.inr (by simp [h1])))
  · rcases List.mem_flatMap.mp hg with ⟨t, ht, het⟩
    have htn : t < 3 * n := List.mem_range.mp ht
    rw [List.mem_cons] at het
    rcases het with h0 | het
    · simp only [Prod.mk.injEq] at h0; omega
    · rcases List.mem_flatMap.mp het with ⟨i, hi, hei⟩
      have him : i < 3 * F.length := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hei
      rcases hei with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma gear_edge_BC_inv (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (j r c : ℕ) (hj : j < F.length) (hr : r < 3)
    (hmem : (3 * (n + F.length) + (3 * n + 3 * j + r), 2 * (3 * (n + F.length)) + c) ∈ gearEdges n F) :
    c = 3 * n + 3 * j + r ∨ c = 3 * n + 3 * j + (r + 1) % 3 := by
  unfold gearEdges at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hs | hg
  · rcases List.mem_flatMap.mp hs with ⟨j', hj', hej⟩
    have hj'm : j' < F.length := List.mem_range.mp hj'
    have hvj' := validX3C_get n F hv j' hj'm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hej
    rcases hej with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals omega
  · rcases List.mem_flatMap.mp hg with ⟨t, ht, het⟩
    have htn : t < 3 * n := List.mem_range.mp ht
    rw [List.mem_cons] at het
    rcases het with h0 | het
    · simp only [Prod.mk.injEq] at h0; omega
    · rcases List.mem_flatMap.mp het with ⟨i, hi, hei⟩
      have him : i < 3 * F.length := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hei
      rcases hei with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma gear_no_cross_AC1 (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (j r : ℕ) (hr : r < 3) :
    (3 * n + 3 * j + r, 2 * (3 * (n + F.length)) + (3 * n + 3 * j + (r + 1) % 3)) ∉ gearEdges n F := by
  intro hmem
  unfold gearEdges at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hs | hg
  · rcases List.mem_flatMap.mp hs with ⟨j', hj', hej⟩
    have hj'm : j' < F.length := List.mem_range.mp hj'
    have hvj' := validX3C_get n F hv j' hj'm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hej
    rcases hej with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals interval_cases r <;> omega
  · rcases List.mem_flatMap.mp hg with ⟨t, ht, het⟩
    have htn : t < 3 * n := List.mem_range.mp ht
    rw [List.mem_cons] at het
    rcases het with h0 | het
    · simp only [Prod.mk.injEq] at h0; omega
    · rcases List.mem_flatMap.mp het with ⟨i, _, hei⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hei
      rcases hei with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma gear_no_cross_AC2 (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (j r : ℕ) (hj : j < F.length) (hr : r < 3) :
    (toothEl F j r, 2 * (3 * (n + F.length)) + (3 * n + 3 * j + r)) ∉ gearEdges n F := by
  intro hmem
  have hvj := validX3C_get n F hv j hj
  have htl := toothEl_lt n F hv j r hj
  unfold gearEdges at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hs | hg
  · rcases List.mem_flatMap.mp hs with ⟨j', hj', hej⟩
    have hj'm : j' < F.length := List.mem_range.mp hj'
    have hvj' := validX3C_get n F hv j' hj'm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hej
    rcases hej with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals
      first
      | omega
      | (have hjeq : j' = j := by omega
         subst hjeq
         unfold toothEl at h1
         interval_cases r <;> simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff] at h1 <;> omega)
  · rcases List.mem_flatMap.mp hg with ⟨t, ht, het⟩
    have htn : t < 3 * n := List.mem_range.mp ht
    rw [List.mem_cons] at het
    rcases het with h0 | het
    · simp only [Prod.mk.injEq] at h0; omega
    · rcases List.mem_flatMap.mp het with ⟨i, _, hei⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hei
      rcases hei with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma gear_edge_U_B_inv (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (x b : ℕ) (hx : x < 3 * n) (hb : b < 3 * (n + F.length))
    (hmem : (x, 3 * (n + F.length) + b) ∈ gearEdges n F) :
    ∃ j < F.length, ∃ r < 3, b = 3 * n + 3 * j + r ∧ toothEl F j r = x := by
  unfold gearEdges at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hs | hg
  · rcases List.mem_flatMap.mp hs with ⟨j, hj, hej⟩
    have hjm : j < F.length := List.mem_range.mp hj
    have hvj := validX3C_get n F hv j hjm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hej
    rcases hej with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · omega
    · exact ⟨j, hjm, 0, by omega, by omega, by unfold toothEl; simp [h1]⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨j, hjm, 1, by omega, by omega, by unfold toothEl; simp [h1]⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨j, hjm, 2, by omega, by omega, by unfold toothEl; simp [h1]⟩
    · omega
    · omega
  · rcases List.mem_flatMap.mp hg with ⟨t, ht, het⟩
    have htn : t < 3 * n := List.mem_range.mp ht
    rw [List.mem_cons] at het
    rcases het with h0 | het
    · simp only [Prod.mk.injEq] at h0; omega
    · rcases List.mem_flatMap.mp het with ⟨i, _, hei⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hei
      rcases hei with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma gear_inner_isK3 (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (j r : ℕ) (hj : j < F.length) (hr : r < 3) :
    let k := 3 * (n + F.length)
    let v := 3 * n + 3 * j + r
    isK3 k (gearEdges n F) v v v = true := by
  dsimp only
  unfold isK3
  simp only [Bool.and_eq_true]
  rw [hasEdge_gear_iff n F hv _ _ (by omega),
      hasEdge_gear_iff n F hv _ _ (by omega),
      hasEdge_gear_iff n F hv _ _ (by omega)]
  have hmemSet : ∀ p, p ∈ (
      let t := F[j]?.getD (0, 0, 0)
      let k := 3 * (n + F.length)
      let a0 := 3 * n + 3 * j
      let a1 := a0 + 1
      let a2 := a0 + 2
      [(a0, k + a0), (a0, 2 * k + a0), (k + a0, 2 * k + a0),
       (t.1, k + a0), (t.1, 2 * k + a1), (k + a0, 2 * k + a1),
       (a1, k + a1), (a1, 2 * k + a1), (k + a1, 2 * k + a1),
       (t.2.1, k + a1), (t.2.1, 2 * k + a2), (k + a1, 2 * k + a2),
       (a2, k + a2), (a2, 2 * k + a2), (k + a2, 2 * k + a2),
       (t.2.2, k + a2), (t.2.2, 2 * k + a0), (k + a2, 2 * k + a0)]) →
      p ∈ gearEdges n F := by
    intro p hp
    unfold gearEdges
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hp⟩)
  interval_cases r <;> refine ⟨⟨hmemSet _ (by simp), hmemSet _ (by simp)⟩, hmemSet _ (by simp)⟩

private lemma gear_outer_isK3 (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (j r : ℕ) (hj : j < F.length) (hr : r < 3) :
    let k := 3 * (n + F.length)
    isK3 k (gearEdges n F) (toothEl F j r) (3 * n + 3 * j + r) (3 * n + 3 * j + (r + 1) % 3) = true := by
  dsimp only
  have htl := toothEl_lt n F hv j r hj
  unfold isK3
  simp only [Bool.and_eq_true]
  rw [hasEdge_gear_iff n F hv _ _ (by omega),
      hasEdge_gear_iff n F hv _ _ (by omega),
      hasEdge_gear_iff n F hv _ _ (by omega)]
  have hmemSet : ∀ p, p ∈ (
      let t := F[j]?.getD (0, 0, 0)
      let k := 3 * (n + F.length)
      let a0 := 3 * n + 3 * j
      let a1 := a0 + 1
      let a2 := a0 + 2
      [(a0, k + a0), (a0, 2 * k + a0), (k + a0, 2 * k + a0),
       (t.1, k + a0), (t.1, 2 * k + a1), (k + a0, 2 * k + a1),
       (a1, k + a1), (a1, 2 * k + a1), (k + a1, 2 * k + a1),
       (t.2.1, k + a1), (t.2.1, 2 * k + a2), (k + a1, 2 * k + a2),
       (a2, k + a2), (a2, 2 * k + a2), (k + a2, 2 * k + a2),
       (t.2.2, k + a2), (t.2.2, 2 * k + a0), (k + a2, 2 * k + a0)]) →
      p ∈ gearEdges n F := by
    intro p hp
    unfold gearEdges
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hp⟩)
  unfold toothEl; dsimp only
  interval_cases r <;> refine ⟨⟨hmemSet _ (by simp), hmemSet _ (by simp)⟩, hmemSet _ (by simp)⟩

private lemma gear_garb_isK3 (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F)
    (j r t : ℕ) (hj : j < F.length) (hr : r < 3) (ht : t < 3 * n) :
    let k := 3 * (n + F.length)
    isK3 k (gearEdges n F) (3 * n + 3 * j + r) t t = true := by
  dsimp only
  unfold isK3
  simp only [Bool.and_eq_true]
  rw [hasEdge_gear_iff n F hv _ _ (by omega),
      hasEdge_gear_iff n F hv _ _ (by omega),
      hasEdge_gear_iff n F hv _ _ (by omega)]
  have h1 : (3 * n + 3 * j + r, 3 * (n + F.length) + t) ∈ gearEdges n F := by
    unfold gearEdges
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, ?_⟩)
    rw [List.mem_cons]
    refine Or.inr (List.mem_flatMap.mpr ⟨3 * j + r, List.mem_range.mpr (by omega), ?_⟩)
    simp [Nat.add_assoc]
  have h2 : (3 * n + 3 * j + r, 2 * (3 * (n + F.length)) + t) ∈ gearEdges n F := by
    unfold gearEdges
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, ?_⟩)
    rw [List.mem_cons]
    refine Or.inr (List.mem_flatMap.mpr ⟨3 * j + r, List.mem_range.mpr (by omega), ?_⟩)
    simp [Nat.add_assoc]
  have h3 : (3 * (n + F.length) + t, 2 * (3 * (n + F.length)) + t) ∈ gearEdges n F := by
    unfold gearEdges
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, by simp⟩)
  exact ⟨⟨h1, h2⟩, h3⟩

private lemma gear_k3_iff_x3c (n : ℕ) (F : List (ℕ × ℕ × ℕ)) (hv : validX3C n F) :
    let k := 3 * (n + F.length)
    (∃ f1 f2 : Fin k → Fin k,
        Function.Bijective f1 ∧ Function.Bijective f2 ∧
        ∀ a : Fin k, isK3 k (gearEdges n F) a.1 (f1 a).1 (f2 a).1 = true) ↔
      hasX3C n F := by
  classical
  set k := 3 * (n + F.length)
  constructor
  · rintro ⟨f1, f2, hf1, hf2, hk3⟩
    have htooth : ∀ (j r : ℕ) (hj : j < F.length) (hr : r < 3) (a : Fin k),
        (f1 a).1 = 3 * n + 3 * j + r →
        (a.1 = 3 * n + 3 * j + r ∧ (f2 a).1 = 3 * n + 3 * j + r) ∨
        (a.1 = toothEl F j r ∧ (f2 a).1 = 3 * n + 3 * j + (r + 1) % 3) := by
      intro j r hj hr a hf1a
      have h := hk3 a
      unfold isK3 at h
      simp only [Bool.and_eq_true] at h
      rw [hf1a] at h
      have hAB := (hasEdge_gear_iff n F hv a.1 (k + (3 * n + 3 * j + r)) (by have := a.2; omega)).mp h.1.1
      have hAC := (hasEdge_gear_iff n F hv a.1 (2 * k + (f2 a).1) (by have := a.2; omega)).mp h.1.2
      have hBC := (hasEdge_gear_iff n F hv (k + (3 * n + 3 * j + r)) (2 * k + (f2 a).1) (by omega)).mp h.2
      have hA := gear_edge_AB_inv n F hv a.1 j r hj hr hAB
      have hC := gear_edge_BC_inv n F hv j r (f2 a).1 hj hr hBC
      rcases hA with ha_in | ha_out <;> rcases hC with hc_in | hc_out
      · exact Or.inl ⟨ha_in, hc_in⟩
      · rw [ha_in, hc_out] at hAC
        exact False.elim (gear_no_cross_AC1 n F hv j r hr hAC)
      · rw [ha_out, hc_in] at hAC
        exact False.elim (gear_no_cross_AC2 n F hv j r hj hr hAC)
      · exact Or.inr ⟨ha_out, hc_out⟩
    have hpre : ∀ (j r : ℕ) (hj : j < F.length) (hr : r < 3),
        ∃ a : Fin k, (f1 a).1 = 3 * n + 3 * j + r := by
      intro j r hj hr
      obtain ⟨a, ha⟩ := hf1.2 ⟨3 * n + 3 * j + r, by omega⟩
      exact ⟨a, congrArg Fin.val ha⟩
    have hlock : ∀ (j : ℕ) (hj : j < F.length) (a0 a1 a2 : Fin k),
        (f1 a0).1 = 3 * n + 3 * j + 0 →
        (f1 a1).1 = 3 * n + 3 * j + 1 →
        (f1 a2).1 = 3 * n + 3 * j + 2 →
        (a0.1 = toothEl F j 0 ∧ a1.1 = toothEl F j 1 ∧ a2.1 = toothEl F j 2) ∨
        (a0.1 = 3 * n + 3 * j + 0 ∧ a1.1 = 3 * n + 3 * j + 1 ∧ a2.1 = 3 * n + 3 * j + 2) := by
      intro j hj a0 a1 a2 h0 h1 h2
      have hc0 := htooth j 0 hj (by omega) a0 h0
      have hc1 := htooth j 1 hj (by omega) a1 h1
      have hc2 := htooth j 2 hj (by omega) a2 h2
      have hne01 : (f2 a0).1 ≠ (f2 a1).1 := fun heq => by
        have : a0 = a1 := hf2.1 (Fin.ext heq); rw [this] at h0; omega
      have hne12 : (f2 a1).1 ≠ (f2 a2).1 := fun heq => by
        have : a1 = a2 := hf2.1 (Fin.ext heq); rw [this] at h1; omega
      have hne20 : (f2 a2).1 ≠ (f2 a0).1 := fun heq => by
        have : a2 = a0 := hf2.1 (Fin.ext heq); rw [this] at h2; omega
      rcases hc0 with ⟨h0a, h0c⟩ | ⟨h0a, h0c⟩ <;>
        rcases hc1 with ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩ <;>
        rcases hc2 with ⟨h2a, h2c⟩ | ⟨h2a, h2c⟩
      · exact Or.inr ⟨h0a, h1a, h2a⟩
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exact Or.inl ⟨h0a, h1a, h2a⟩
    let S : Finset ℕ := (Finset.range F.length).filter fun j =>
      ∃ a : Fin k, (f1 a).1 = 3 * n + 3 * j ∧ a.1 < 3 * n
    refine ⟨S, Finset.filter_subset _ _, fun x hx => ?_⟩
    have hkx : x < k := by omega
    let ax : Fin k := ⟨x, hkx⟩
    have hxAB : (x, k + (f1 ax).1) ∈ gearEdges n F := by
      have h := hk3 ax; unfold isK3 at h; simp only [Bool.and_eq_true] at h
      exact (hasEdge_gear_iff n F hv x (k + (f1 ax).1) (by omega)).mp h.1.1
    obtain ⟨jx, hjx, rx, hrx, hf1x, helx⟩ := gear_edge_U_B_inv n F hv x (f1 ax).1 hx (f1 ax).2 hxAB
    have hjx_in : jx ∈ S.filter fun j =>
        let t := F[j]?.getD (0, 0, 0)
        x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjx, ?_⟩, ?_⟩
      · obtain ⟨a0, h0⟩ := hpre jx 0 hjx (by omega)
        obtain ⟨a1, h1⟩ := hpre jx 1 hjx (by omega)
        obtain ⟨a2, h2⟩ := hpre jx 2 hjx (by omega)
        rcases hlock jx hjx a0 a1 a2 h0 h1 h2 with ⟨ha0, _, _⟩ | ⟨ha0, ha1, ha2⟩
        · exact ⟨a0, by omega, by rw [ha0]; exact toothEl_lt n F hv jx 0 hjx⟩
        · exfalso
          interval_cases rx
          · have : ax = a0 := hf1.1 (Fin.ext (by omega))
            have : x = a0.1 := congrArg Fin.val this; omega
          · have : ax = a1 := hf1.1 (Fin.ext (by omega))
            have : x = a1.1 := congrArg Fin.val this; omega
          · have : ax = a2 := hf1.1 (Fin.ext (by omega))
            have : x = a2.1 := congrArg Fin.val this; omega
      · unfold toothEl at helx; dsimp only at helx
        interval_cases rx <;> simp_all
    have huniq : ∀ j ∈ S.filter (fun j =>
        let t := F[j]?.getD (0, 0, 0)
        x = t.1 ∨ x = t.2.1 ∨ x = t.2.2), j = jx := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rcases hj with ⟨hjS, hxj⟩
      rw [Finset.mem_filter, Finset.mem_range] at hjS
      rcases hjS with ⟨hjm, a0, h0, ha0lt⟩
      obtain ⟨a1, h1⟩ := hpre j 1 hjm (by omega)
      obtain ⟨a2, h2⟩ := hpre j 2 hjm (by omega)
      rcases hlock j hjm a0 a1 a2 (by omega) h1 h2 with ⟨ho0, ho1, ho2⟩ | ⟨hi0, _, _⟩
      · have hsame : (f1 ax).1 = 3 * n + 3 * j + 0 ∨ (f1 ax).1 = 3 * n + 3 * j + 1 ∨ (f1 ax).1 = 3 * n + 3 * j + 2 := by
          simp only [toothEl, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff] at ho0 ho1 ho2
          rcases hxj with hx0 | hx1 | hx2
          · have : ax = a0 := Fin.ext (by dsimp only [ax]; omega); rw [this]; exact Or.inl (by omega)
          · have : ax = a1 := Fin.ext (by dsimp only [ax]; omega); rw [this]; exact Or.inr (Or.inl h1)
          · have : ax = a2 := Fin.ext (by dsimp only [ax]; omega); rw [this]; exact Or.inr (Or.inr h2)
        omega
      · omega
    have hsing : (S.filter fun j =>
        let t := F[j]?.getD (0, 0, 0)
        x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) = {jx} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨huniq j, fun h => h ▸ hjx_in⟩
    rw [hsing, Finset.card_singleton]
  · rintro ⟨S, hSsub, hScov⟩
    have hex_cov : ∀ x : ℕ, x < 3 * n →
        ∃ j : ℕ, ∃ r : ℕ, j ∈ S ∧ j < F.length ∧ r < 3 ∧ toothEl F j r = x := by
      intro x hx
      have hc := hScov x hx
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (hc ▸ Nat.zero_lt_one)
      rw [Finset.mem_filter] at hj
      rcases hj with ⟨hjS, hxj⟩
      have hjm : j < F.length := Finset.mem_range.mp (hSsub hjS)
      rcases hxj with h0 | h1 | h2
      · exact ⟨j, 0, hjS, hjm, by omega, by unfold toothEl; simp [h0]⟩
      · exact ⟨j, 1, hjS, hjm, by omega, by unfold toothEl; simp [h1]⟩
      · exact ⟨j, 2, hjS, hjm, by omega, by unfold toothEl; simp [h2]⟩
    have hcov_uniq : ∀ (j₁ r₁ j₂ r₂ : ℕ), j₁ ∈ S → j₂ ∈ S → r₁ < 3 → r₂ < 3 →
        toothEl F j₁ r₁ = toothEl F j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂ := by
      intro j₁ r₁ j₂ r₂ h1 h2 hr1 hr2 heq
      have hj1m : j₁ < F.length := Finset.mem_range.mp (hSsub h1)
      have hj2m : j₂ < F.length := Finset.mem_range.mp (hSsub h2)
      set x := toothEl F j₁ r₁
      have hx : x < 3 * n := toothEl_lt n F hv j₁ r₁ hj1m
      have hmem1 : j₁ ∈ S.filter (fun j => let t := F[j]?.getD (0, 0, 0); x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) := by
        rw [Finset.mem_filter]; refine ⟨h1, ?_⟩
        dsimp only [x]; unfold toothEl; dsimp only; interval_cases r₁ <;> simp
      have hmem2 : j₂ ∈ S.filter (fun j => let t := F[j]?.getD (0, 0, 0); x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) := by
        rw [Finset.mem_filter]; refine ⟨h2, ?_⟩
        rw [heq]; unfold toothEl; dsimp only; interval_cases r₂ <;> simp
      have hjeq : j₁ = j₂ := Finset.card_le_one.mp (by rw [hScov x hx]) j₁ hmem1 j₂ hmem2
      subst hjeq
      exact ⟨rfl, toothEl_inj n F hv j₁ r₁ r₂ hj1m hr1 hr2 heq⟩
    let jOf : (x : ℕ) → x < 3 * n → ℕ := fun x hx => Classical.choose (hex_cov x hx)
    let rOf : (x : ℕ) → x < 3 * n → ℕ := fun x hx => Classical.choose (Classical.choose_spec (hex_cov x hx))
    have hjr_spec : ∀ x (hx : x < 3 * n),
        jOf x hx ∈ S ∧ jOf x hx < F.length ∧ rOf x hx < 3 ∧ toothEl F (jOf x hx) (rOf x hx) = x :=
      fun x hx => Classical.choose_spec (Classical.choose_spec (hex_cov x hx))
    let f1 : Fin k → Fin k := fun a =>
      if ha : a.1 < 3 * n then
        ⟨3 * n + 3 * jOf a.1 ha + rOf a.1 ha, by have := hjr_spec a.1 ha; omega⟩
      else
        if (a.1 - 3 * n) / 3 ∈ S then
          ⟨toothEl F ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3),
            by have := toothEl_lt n F hv ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3) (by omega); omega⟩
        else
          a
    let f2 : Fin k → Fin k := fun a =>
      if ha : a.1 < 3 * n then
        ⟨3 * n + 3 * jOf a.1 ha + (rOf a.1 ha + 1) % 3, by have := hjr_spec a.1 ha; omega⟩
      else
        if (a.1 - 3 * n) / 3 ∈ S then
          ⟨toothEl F ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3),
            by have := toothEl_lt n F hv ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3) (by omega); omega⟩
        else
          a
    have hf1_bij : Function.Bijective f1 := Finite.injective_iff_bijective.mp fun a b hab => by
      have hval := congrArg Fin.val hab
      dsimp only [f1] at hval
      by_cases ha : a.1 < 3 * n <;> by_cases hb : b.1 < 3 * n
      · simp only [dif_pos ha, dif_pos hb] at hval
        have hsa := hjr_spec a.1 ha; have hsb := hjr_spec b.1 hb
        have hjeq : jOf a.1 ha = jOf b.1 hb := by omega
        have hreq : rOf a.1 ha = rOf b.1 hb := by omega
        exact Fin.ext (by rw [← hsa.2.2.2, ← hsb.2.2.2, hjeq, hreq])
      · simp only [dif_pos ha, dif_neg hb] at hval
        have hsa := hjr_spec a.1 ha
        split_ifs at hval with hjb
        · dsimp only at hval
          have := toothEl_lt n F hv ((b.1 - 3 * n) / 3) ((b.1 - 3 * n) % 3) (by omega); omega
        · have : jOf a.1 ha = (b.1 - 3 * n) / 3 := by omega
          exact False.elim (hjb (this ▸ hsa.1))
      · simp only [dif_neg ha, dif_pos hb] at hval
        have hsb := hjr_spec b.1 hb
        split_ifs at hval with hja
        · dsimp only at hval
          have := toothEl_lt n F hv ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3) (by omega); omega
        · have : jOf b.1 hb = (a.1 - 3 * n) / 3 := by omega
          exact False.elim (hja (this ▸ hsb.1))
      · simp only [dif_neg ha, dif_neg hb] at hval
        split_ifs at hval with hja hjb hjb
        · dsimp only at hval
          obtain ⟨hjeq, hreq⟩ := hcov_uniq ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3)
            ((b.1 - 3 * n) / 3) ((b.1 - 3 * n) % 3) hja hjb (by omega) (by omega) hval
          exact Fin.ext (by omega)
        · dsimp only at hval
          have := toothEl_lt n F hv ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3) (by omega); omega
        · dsimp only at hval
          have := toothEl_lt n F hv ((b.1 - 3 * n) / 3) ((b.1 - 3 * n) % 3) (by omega); omega
        · exact Fin.ext hval
    have hf2_bij : Function.Bijective f2 := Finite.injective_iff_bijective.mp fun a b hab => by
      have hval := congrArg Fin.val hab
      dsimp only [f2] at hval
      by_cases ha : a.1 < 3 * n <;> by_cases hb : b.1 < 3 * n
      · simp only [dif_pos ha, dif_pos hb] at hval
        have hsa := hjr_spec a.1 ha; have hsb := hjr_spec b.1 hb
        have hjeq : jOf a.1 ha = jOf b.1 hb := by omega
        have hreq : rOf a.1 ha = rOf b.1 hb := by omega
        exact Fin.ext (by rw [← hsa.2.2.2, ← hsb.2.2.2, hjeq, hreq])
      · simp only [dif_pos ha, dif_neg hb] at hval
        have hsa := hjr_spec a.1 ha
        split_ifs at hval with hjb
        · dsimp only at hval
          have := toothEl_lt n F hv ((b.1 - 3 * n) / 3) ((b.1 - 3 * n) % 3) (by omega); omega
        · have : jOf a.1 ha = (b.1 - 3 * n) / 3 := by omega
          exact False.elim (hjb (this ▸ hsa.1))
      · simp only [dif_neg ha, dif_pos hb] at hval
        have hsb := hjr_spec b.1 hb
        split_ifs at hval with hja
        · dsimp only at hval
          have := toothEl_lt n F hv ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3) (by omega); omega
        · have : jOf b.1 hb = (a.1 - 3 * n) / 3 := by omega
          exact False.elim (hja (this ▸ hsb.1))
      · simp only [dif_neg ha, dif_neg hb] at hval
        split_ifs at hval with hja hjb hjb
        · dsimp only at hval
          obtain ⟨hjeq, hreq⟩ := hcov_uniq ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3)
            ((b.1 - 3 * n) / 3) ((b.1 - 3 * n) % 3) hja hjb (by omega) (by omega) hval
          exact Fin.ext (by omega)
        · dsimp only at hval
          have := toothEl_lt n F hv ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3) (by omega); omega
        · dsimp only at hval
          have := toothEl_lt n F hv ((b.1 - 3 * n) / 3) ((b.1 - 3 * n) % 3) (by omega); omega
        · exact Fin.ext hval
    refine ⟨f1, f2, hf1_bij, hf2_bij, fun a => ?_⟩
    dsimp only [f1, f2]
    by_cases ha : a.1 < 3 * n
    · simp only [dif_pos ha]
      have hsa := hjr_spec a.1 ha
      have houter := gear_outer_isK3 n F hv (jOf a.1 ha) (rOf a.1 ha) hsa.2.1 hsa.2.2.1
      rw [hsa.2.2.2] at houter
      exact houter
    · simp only [dif_neg ha]
      have haeq : a.1 = 3 * n + 3 * ((a.1 - 3 * n) / 3) + (a.1 - 3 * n) % 3 := by omega
      have hjm : (a.1 - 3 * n) / 3 < F.length := by omega
      have hr3 : (a.1 - 3 * n) % 3 < 3 := by omega
      split_ifs with hjS
      · dsimp only
        have hg := gear_garb_isK3 n F hv ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3)
          (toothEl F ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3)) hjm hr3
          (toothEl_lt n F hv ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3) hjm)
        rw [← haeq] at hg
        exact hg
      · have hi := gear_inner_isK3 n F hv ((a.1 - 3 * n) / 3) ((a.1 - 3 * n) % 3) hjm hr3
        rw [← haeq] at hi
        exact hi

/-- Worst-case decision hardness of Karp (1972) Exact Cover by 3-Sets (`X3C ∉ P`). -/
def H1 : Prop :=
  let validX3CInst := fun (n : ℕ) (F : List (ℕ × ℕ × ℕ)) =>
    ∀ t ∈ F, t.1 < 3 * n ∧ t.2.1 < 3 * n ∧ t.2.2 < 3 * n ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let hasX3C := fun (n : ℕ) (F : List (ℕ × ℕ × ℕ)) =>
    ∃ S : Finset ℕ, S ⊆ Finset.range F.length ∧
      ∀ x < 3 * n, (S.filter fun j =>
        let t := F[j]?.getD (0, 0, 0)
        x = t.1 ∨ x = t.2.1 ∨ x = t.2.2).card = 1
  ¬ ∃ D : List Bool × List (ℕ × ℕ × ℕ) → Bool, IsPolyTime D ∧
    ∀ p : List Bool × List (ℕ × ℕ × ℕ),
      validX3CInst p.1.length p.2 → (D p = true ↔ hasX3C p.1.length p.2)

/-- Polynomial-time closure of composing any polynomial-time `3-Partite Triangle-Factor` decider
`D'` with the Karp/Garey-Johnson 3-tooth gear compiler `compileGear`. -/
def H2 : Prop :=
  let compile := fun (p : List Bool × List (ℕ × ℕ × ℕ)) =>
    let n := p.1.length
    let m := p.2.length
    let k := 3 * (n + m)
    let sets := (List.range m).flatMap fun j =>
      let t := p.2[j]?.getD (0, 0, 0)
      let a0 := 3 * n + 3 * j
      let a1 := a0 + 1
      let a2 := a0 + 2
      [(a0, k + a0), (a0, 2 * k + a0), (k + a0, 2 * k + a0),
       (t.1, k + a0), (t.1, 2 * k + a1), (k + a0, 2 * k + a1),
       (a1, k + a1), (a1, 2 * k + a1), (k + a1, 2 * k + a1),
       (t.2.1, k + a1), (t.2.1, 2 * k + a2), (k + a1, 2 * k + a2),
       (a2, k + a2), (a2, 2 * k + a2), (k + a2, 2 * k + a2),
       (t.2.2, k + a2), (t.2.2, 2 * k + a0), (k + a2, 2 * k + a0)]
    let garb := (List.range (3 * n)).flatMap fun t =>
      (k + t, 2 * k + t) :: (List.range (3 * m)).flatMap fun i =>
        [(3 * n + i, k + t), (3 * n + i, 2 * k + t)]
    (List.replicate k false, sets ++ garb)
  ∀ D' : List Bool × List (ℕ × ℕ) → Bool, IsPolyTime D' →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) => D' (compile p))

theorem main :
    H1 → H2 →
      OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  rintro ⟨D', hD', hD'spec⟩
  apply h1
  refine ⟨fun p => D' (List.replicate (3 * (p.1.length + p.2.length)) false, gearEdges p.1.length p.2),
    h2 D' hD', fun p hv => ?_⟩
  have hds := hD'spec (List.replicate (3 * (p.1.length + p.2.length)) false, gearEdges p.1.length p.2)
  dsimp only at hds
  rw [List.length_replicate] at hds
  exact hds.trans (gear_k3_iff_x3c p.1.length p.2 hv)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
