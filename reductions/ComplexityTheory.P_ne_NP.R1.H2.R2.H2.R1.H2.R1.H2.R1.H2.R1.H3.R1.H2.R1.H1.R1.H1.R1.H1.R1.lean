import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Kirkpatrick-Hell (STOC 1978) / Garey-Johnson `[GT11]` Reduction: `4-Partite K_4-Factor ≤_p 4DM` (`...H1.R1`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1`
(worst-case decision hardness of unary-encoded 4-Dimensional Matching `4DM`) to two obligations:
- `H1`: worst-case decision hardness of `4-Partite K_4-Factor` on structured undirected graphs
  `(verts, E) : List Bool × List (ℕ × ℕ)` with `k = verts.length` vertices in each of the four
  parts `[0..k), [k..2k), [2k..3k), [3k..4k)`.
- `H2`: polynomial-time closure of composing any polynomial-time `4DM` decider `D` with the
  `O(k^4 |E|)` `K_4`-enumeration unary compiler `compileK4`.

Inline inside `theorem main`, we prove unconditional validity (`valid4DM k Q`) and exact equivalence
`hasK4Factor k E ↔ has4DMK k Q` via bijections on `Fin k`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

private def isK4 (k : ℕ) (E : List (ℕ × ℕ)) (a b c d : ℕ) : Bool :=
  hasEdge E a (k + b) && hasEdge E a (2 * k + c) && hasEdge E a (3 * k + d) &&
  hasEdge E (k + b) (2 * k + c) && hasEdge E (k + b) (3 * k + d) &&
  hasEdge E (2 * k + c) (3 * k + d)

private def k4Quads (k : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range k).flatMap fun a =>
    (List.range k).flatMap fun b =>
      (List.range k).flatMap fun c =>
        (List.range k).flatMap fun d =>
          if isK4 k E a b c d then [(a, b, c, d)] else []

private def hasK4Factor (k : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∃ f1 f2 f3 : Fin k → Fin k,
    Function.Bijective f1 ∧ Function.Bijective f2 ∧ Function.Bijective f3 ∧
    ∀ a : Fin k, isK4 k E a.1 (f1 a).1 (f2 a).1 (f3 a).1 = true

private def has4DMK (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range Q.length ∧ S.card = k ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (Q[i]?.getD (0, 0, 0, 0)).1 ≠ (Q[j]?.getD (0, 0, 0, 0)).1 ∧
      (Q[i]?.getD (0, 0, 0, 0)).2.1 ≠ (Q[j]?.getD (0, 0, 0, 0)).2.1 ∧
      (Q[i]?.getD (0, 0, 0, 0)).2.2.1 ≠ (Q[j]?.getD (0, 0, 0, 0)).2.2.1 ∧
      (Q[i]?.getD (0, 0, 0, 0)).2.2.2 ≠ (Q[j]?.getD (0, 0, 0, 0)).2.2.2

private lemma mem_k4Quads_iff (k : ℕ) (E : List (ℕ × ℕ)) (q : ℕ × ℕ × ℕ × ℕ) :
    q ∈ k4Quads k E ↔
      q.1 < k ∧ q.2.1 < k ∧ q.2.2.1 < k ∧ q.2.2.2 < k ∧
      isK4 k E q.1 q.2.1 q.2.2.1 q.2.2.2 = true := by
  unfold k4Quads
  rcases q with ⟨a, b, c, d⟩
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', d', hd', hmem⟩
    by_cases hk4 : isK4 k E a' b' c' d' = true
    · simp only [hk4, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨ha', hb', hc', hd', hk4⟩
    · simp [hk4] at hmem
  · rintro ⟨ha, hb, hc, hd, hk4⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, by simp [hk4]⟩

private lemma k4Quads_valid (k : ℕ) (E : List (ℕ × ℕ)) :
    ∀ q ∈ k4Quads k E, q.1 < k ∧ q.2.1 < k ∧ q.2.2.1 < k ∧ q.2.2.2 < k := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, _⟩ := (mem_k4Quads_iff k E q).mp hq
  exact ⟨h1, h2, h3, h4⟩

private lemma has4DMK_iff_hasK4Factor (k : ℕ) (E : List (ℕ × ℕ)) :
    has4DMK k (k4Quads k E) ↔ hasK4Factor k E := by
  set Q := k4Quads k E
  constructor
  · rintro ⟨S, hSsub, hScard, hSdisj⟩
    have hval := k4Quads_valid k E
    have hsub1 : S.image (fun i => (Q[i]?.getD (0, 0, 0, 0)).1) ⊆ Finset.range k := by
      intro x hx
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hx
      have hiQ : i < Q.length := Finset.mem_range.mp (hSsub hiS)
      have hmem : Q[i]?.getD (0, 0, 0, 0) ∈ Q := by
        rw [List.getElem?_eq_getElem hiQ, Option.getD_some]; exact List.getElem_mem hiQ
      exact Finset.mem_range.mpr (hval _ hmem).1
    have hinj1 : Set.InjOn (fun i => (Q[i]?.getD (0, 0, 0, 0)).1) (S : Set ℕ) := by
      intro i hi j hj heq; by_contra hne; exact (hSdisj i hi j hj hne).1 heq
    have hsurj1 : S.image (fun i => (Q[i]?.getD (0, 0, 0, 0)).1) = Finset.range k :=
      Finset.eq_of_subset_of_card_le hsub1
        (by rw [Finset.card_image_of_injOn hinj1, Finset.card_range, hScard])
    have hex : ∀ a : Fin k, ∃ i ∈ S, (Q[i]?.getD (0, 0, 0, 0)).1 = a.1 := by
      intro a
      have ha : a.1 ∈ S.image (fun i => (Q[i]?.getD (0, 0, 0, 0)).1) := by
        rw [hsurj1]; exact Finset.mem_range.mpr a.2
      exact Finset.mem_image.mp ha
    let idx : Fin k → ℕ := fun a => Classical.choose (hex a)
    have hidxS : ∀ a : Fin k, idx a ∈ S := fun a => (Classical.choose_spec (hex a)).1
    have hidx1 : ∀ a : Fin k, (Q[idx a]?.getD (0, 0, 0, 0)).1 = a.1 :=
      fun a => (Classical.choose_spec (hex a)).2
    have hidx_inj : Function.Injective idx := by
      intro a b heq
      have h1 := hidx1 a
      rw [heq, hidx1 b] at h1
      exact Fin.ext h1.symm
    have hq_mem : ∀ a : Fin k, Q[idx a]?.getD (0, 0, 0, 0) ∈ Q := by
      intro a
      have hlt : idx a < Q.length := Finset.mem_range.mp (hSsub (hidxS a))
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
    let f1 : Fin k → Fin k := fun a => ⟨(Q[idx a]?.getD (0, 0, 0, 0)).2.1, (hval _ (hq_mem a)).2.1⟩
    let f2 : Fin k → Fin k := fun a => ⟨(Q[idx a]?.getD (0, 0, 0, 0)).2.2.1, (hval _ (hq_mem a)).2.2.1⟩
    let f3 : Fin k → Fin k := fun a => ⟨(Q[idx a]?.getD (0, 0, 0, 0)).2.2.2, (hval _ (hq_mem a)).2.2.2⟩
    have hf1_bij : Function.Bijective f1 := Finite.injective_iff_bijective.mp fun a b hab => by
      by_contra hne
      have hne_i : idx a ≠ idx b := fun h => hne (hidx_inj h)
      exact (hSdisj (idx a) (hidxS a) (idx b) (hidxS b) hne_i).2.1 (congrArg Fin.val hab)
    have hf2_bij : Function.Bijective f2 := Finite.injective_iff_bijective.mp fun a b hab => by
      by_contra hne
      have hne_i : idx a ≠ idx b := fun h => hne (hidx_inj h)
      exact (hSdisj (idx a) (hidxS a) (idx b) (hidxS b) hne_i).2.2.1 (congrArg Fin.val hab)
    have hf3_bij : Function.Bijective f3 := Finite.injective_iff_bijective.mp fun a b hab => by
      by_contra hne
      have hne_i : idx a ≠ idx b := fun h => hne (hidx_inj h)
      exact (hSdisj (idx a) (hidxS a) (idx b) (hidxS b) hne_i).2.2.2 (congrArg Fin.val hab)
    refine ⟨f1, f2, f3, hf1_bij, hf2_bij, hf3_bij, fun a => ?_⟩
    have hk4 := ((mem_k4Quads_iff k E _).mp (hq_mem a)).2.2.2.2
    rw [hidx1 a] at hk4
    exact hk4
  · rintro ⟨f1, f2, f3, hf1, hf2, hf3, hk4⟩
    have hex : ∀ a : Fin k, ∃ i < Q.length, Q[i]?.getD (0, 0, 0, 0) = (a.1, (f1 a).1, (f2 a).1, (f3 a).1) := by
      intro a
      have hmem : (a.1, (f1 a).1, (f2 a).1, (f3 a).1) ∈ Q :=
        (mem_k4Quads_iff k E _).mpr ⟨a.2, (f1 a).2, (f2 a).2, (f3 a).2, hk4 a⟩
      obtain ⟨i, hiQ, hiEq⟩ := List.getElem_of_mem hmem
      refine ⟨i, hiQ, ?_⟩
      rw [List.getElem?_eq_getElem hiQ, Option.getD_some, hiEq]
    let idx : Fin k → ℕ := fun a => Classical.choose (hex a)
    have hidx_lt : ∀ a : Fin k, idx a < Q.length := fun a => (Classical.choose_spec (hex a)).1
    have hidx_eq : ∀ a : Fin k, Q[idx a]?.getD (0, 0, 0, 0) = (a.1, (f1 a).1, (f2 a).1, (f3 a).1) :=
      fun a => (Classical.choose_spec (hex a)).2
    have hidx_inj : Function.Injective idx := by
      intro a b heq
      have h1 := congrArg Prod.fst (hidx_eq a)
      rw [heq, hidx_eq b] at h1
      exact Fin.ext h1.symm
    let S : Finset ℕ := Finset.univ.image idx
    have hSsub : S ⊆ Finset.range Q.length := by
      intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hidx_lt a)
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
    refine ⟨S, hSsub, hScard, fun i hi j hj hne => ?_⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    have hab : a ≠ b := fun h => hne (congrArg idx h)
    rw [hidx_eq a, hidx_eq b]
    dsimp only
    exact ⟨fun h => hab (Fin.ext h),
           fun h => hab (hf1.1 (Fin.ext h)),
           fun h => hab (hf2.1 (Fin.ext h)),
           fun h => hab (hf3.1 (Fin.ext h))⟩

/-- Worst-case decision hardness of `4-Partite K_4-Factor` (Kirkpatrick-Hell 1978 / Garey-Johnson `[GT11]`). -/
def H1 : Prop :=
  let hasEdge := fun (E : List (ℕ × ℕ)) (u v : ℕ) =>
    E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))
  let isK4 := fun (k : ℕ) (E : List (ℕ × ℕ)) (a b c d : ℕ) =>
    hasEdge E a (k + b) && hasEdge E a (2 * k + c) && hasEdge E a (3 * k + d) &&
    hasEdge E (k + b) (2 * k + c) && hasEdge E (k + b) (3 * k + d) &&
    hasEdge E (2 * k + c) (3 * k + d)
  let hasK4Factor := fun (k : ℕ) (E : List (ℕ × ℕ)) =>
    ∃ f1 f2 f3 : Fin k → Fin k,
      Function.Bijective f1 ∧ Function.Bijective f2 ∧ Function.Bijective f3 ∧
      ∀ a : Fin k, isK4 k E a.1 (f1 a).1 (f2 a).1 (f3 a).1 = true
  ¬ ∃ D' : List Bool × List (ℕ × ℕ) → Bool, IsPolyTime D' ∧
    ∀ p : List Bool × List (ℕ × ℕ), D' p = true ↔ hasK4Factor p.1.length p.2

/-- Polynomial-time closure of composing any polynomial-time `4DM` decider `D` with the
`O(k^4 |E|)` `4-Partite K_4`-enumeration unary compiler. -/
def H2 : Prop :=
  let hasEdge := fun (E : List (ℕ × ℕ)) (u v : ℕ) =>
    E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))
  let isK4 := fun (k : ℕ) (E : List (ℕ × ℕ)) (a b c d : ℕ) =>
    hasEdge E a (k + b) && hasEdge E a (2 * k + c) && hasEdge E a (3 * k + d) &&
    hasEdge E (k + b) (2 * k + c) && hasEdge E (k + b) (3 * k + d) &&
    hasEdge E (2 * k + c) (3 * k + d)
  let u := fun n => List.replicate n true ++ [false]
  let compile := fun (p : List Bool × List (ℕ × ℕ)) =>
    let k := p.1.length
    let Q := (List.range k).flatMap fun a =>
      (List.range k).flatMap fun b =>
        (List.range k).flatMap fun c =>
          (List.range k).flatMap fun d =>
            if isK4 k p.2 a b c d then [(a, b, c, d)] else []
    u k ++ Q.flatMap fun q => u q.1 ++ u q.2.1 ++ u q.2.2.1 ++ u q.2.2.2
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ) => D (compile p))

theorem main :
    H1 → H2 →
      OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  rintro ⟨D, hD, hDspec⟩
  apply h1
  refine ⟨fun p => D (
    let u := fun n => List.replicate n true ++ [false]
    u p.1.length ++ (k4Quads p.1.length p.2).flatMap fun q => u q.1 ++ u q.2.1 ++ u q.2.2.1 ++ u q.2.2.2),
    h2 D hD, fun p => ?_⟩
  have hds := hDspec p.1.length (k4Quads p.1.length p.2) (k4Quads_valid p.1.length p.2)
  dsimp only at hds
  exact hds.trans (has4DMK_iff_hasK4Factor p.1.length p.2)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
