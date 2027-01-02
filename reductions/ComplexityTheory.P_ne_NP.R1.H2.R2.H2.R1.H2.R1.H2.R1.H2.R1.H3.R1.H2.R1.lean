import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Karp / Garey-Johnson hypergraph-duality reduction from 3-Regular 3-Dimensional Matching

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2`
(worst-case decision hardness of 3-regular 3-uniform Exact Hitting Set) to two obligations:
- `H1`: worst-case decision hardness of 3-Regular 3-Dimensional Matching (`Cubic-3DM`),
  where `M : List (ℕ × ℕ × ℕ)` has length `3 * k`, all coordinates lie in `Finset.range k`,
  every element of each of the three parts `X, Y, Z` occurs in exactly 3 triples of `M`,
  and the question is whether `M` contains `k` pairwise-disjoint triples.
- `H2`: polynomial-time computability of composing any poly-time Exact Hitting Set decider `D`
  with the unary-encoded hypergraph dual compiler `enc M ↦ enc (dual M)`.

Inline inside `theorem main`, we construct the exact 3-regular 3-uniform hypergraph dual `dual M`
(with zero auxiliary vertices: the `3 * k` rows correspond to the elements of `X`, `Y`, `Z` and
list the 3 triple-indices incident to each element) and prove both `cubic (dual M)` and the
exact equivalence `has3DM M ↔ cover (dual M)` via pigeonhole injectivity on `Finset.range k`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open ComplexityTheory

private lemma length_filter_range_eq {α : Type} (l : List α) (p : α → Bool) (d : α) :
    ((List.range l.length).filter fun i => p (l[i]?.getD d)).length = (l.filter p).length := by
  have hmap : l = (List.range l.length).map (fun i => l[i]?.getD d) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getElem?_eq_getElem h1]
  conv_rhs => rw [hmap]
  rw [List.filter_map, List.length_map]
  rfl

private lemma triple_of_len_three {m : ℕ} {l : List ℕ} (hlen : l.length = 3) (hnodup : l.Nodup)
    (hbound : ∀ i ∈ l, i < m) :
    let t := match l with | a :: b :: c :: _ => (a, b, c) | _ => (0, 0, 0)
    let r : Finset ℕ := {t.1, t.2.1, t.2.2}
    r.card = 3 ∧ r ⊆ Finset.range m ∧ ∀ j, j ∈ r ↔ j ∈ l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  obtain ⟨⟨hab, hac⟩, hbc, _⟩ := hnodup
  refine ⟨?_, ?_, ?_⟩
  · simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    apply Finset.mem_range.mpr
    rcases hj with rfl | rfl | rfl
    · exact hbound j (by simp)
    · exact hbound j (by simp)
    · exact hbound j (by simp)
  · intro j
    simp

private lemma filter_map_range_singleton {α : Type} (k : ℕ) (f : ℕ → α) (p : α → Bool)
    (u₀ : ℕ) (hu₀ : u₀ < k) (hiff : ∀ u < k, p (f u) = true ↔ u = u₀) :
    (((List.range k).map f).filter p).length = 1 := by
  rw [List.filter_map, List.length_map]
  have hfeq : (List.range k).filter (p ∘ f) = [u₀] := by
    have hnd : ((List.range k).filter (p ∘ f)).Nodup := List.nodup_range.filter _
    have hmem : ∀ u, u ∈ (List.range k).filter (p ∘ f) ↔ u = u₀ := by
      intro u
      simp only [List.mem_filter, List.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨hu, hp⟩
        exact (hiff u hu).mp hp
      · intro hu_eq
        rw [hu_eq]
        exact ⟨hu₀, (hiff u₀ hu₀).mpr rfl⟩
    have hlen1 : ((List.range k).filter (p ∘ f)).length = 1 := by
      have hset : ((List.range k).filter (p ∘ f)).toFinset = {u₀} := by
        ext u
        simp only [List.mem_toFinset, Finset.mem_singleton]
        exact hmem u
      have hcard := congrArg Finset.card hset
      rw [List.toFinset_card_of_nodup hnd, Finset.card_singleton] at hcard
      exact hcard
    rcases hlist : (List.range k).filter (p ∘ f) with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [hlist] at hlen1
    · have hx : x = u₀ := (hmem x).mp (by simp [hlist])
      subst hx
      rfl
    · simp [hlist] at hlen1
  rw [hfeq]
  rfl

private lemma dual_cubic_and_iff (M : List (ℕ × ℕ × ℕ))
    (hdiv : 3 ∣ M.length)
    (hbound : ∀ t ∈ M, t.1 < M.length / 3 ∧ t.2.1 < M.length / 3 ∧ t.2.2 < M.length / 3)
    (hdeg : ∀ u < M.length / 3,
      (M.filter fun t => decide (t.1 = u)).length = 3 ∧
      (M.filter fun t => decide (t.2.1 = u)).length = 3 ∧
      (M.filter fun t => decide (t.2.2 = u)).length = 3) :
    let k := M.length / 3
    let tri := fun (l : List ℕ) => match l with | a :: b :: c :: _ => (a, b, c) | _ => (0, 0, 0)
    let xR := fun u => tri ((List.range M.length).filter fun i => decide ((M[i]?.getD (0, 0, 0)).1 = u))
    let yR := fun u => tri ((List.range M.length).filter fun i => decide ((M[i]?.getD (0, 0, 0)).2.1 = u))
    let zR := fun u => tri ((List.range M.length).filter fun i => decide ((M[i]?.getD (0, 0, 0)).2.2 = u))
    let cs := (List.range k).map xR ++ (List.range k).map yR ++ (List.range k).map zR
    let row := fun (t : ℕ × ℕ × ℕ) => ({t.1, t.2.1, t.2.2} : Finset ℕ)
    ((∀ t ∈ cs, (row t).card = 3 ∧ row t ⊆ Finset.range cs.length) ∧
      ∀ j < cs.length, (cs.filter fun t => decide (j ∈ row t)).length = 3) ∧
    ((∃ T : Finset ℕ, T ⊆ Finset.range M.length ∧ 3 * T.card = M.length ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
          (M[i]?.getD (0, 0, 0)).1 ≠ (M[j]?.getD (0, 0, 0)).1 ∧
          (M[i]?.getD (0, 0, 0)).2.1 ≠ (M[j]?.getD (0, 0, 0)).2.1 ∧
          (M[i]?.getD (0, 0, 0)).2.2 ≠ (M[j]?.getD (0, 0, 0)).2.2) ↔
      ∃ S : Finset ℕ, S ⊆ Finset.range cs.length ∧ 3 * S.card ≤ cs.length ∧
        ∀ t ∈ cs, 1 ≤ (row t ∩ S).card) := by
  intro k tri xR yR zR cs row
  have h3k : 3 * k = M.length := Nat.mul_div_cancel' hdiv
  have hcs_len : cs.length = M.length := by
    simp only [cs, List.length_append, List.length_map, List.length_range]
    omega
  have hx_prop : ∀ u < k, (row (xR u)).card = 3 ∧ row (xR u) ⊆ Finset.range M.length ∧
      ∀ j, j ∈ row (xR u) ↔ j < M.length ∧ (M[j]?.getD (0, 0, 0)).1 = u := by
    intro u hu
    have hlen : ((List.range M.length).filter fun i => decide ((M[i]?.getD (0, 0, 0)).1 = u)).length = 3 := by
      rw [length_filter_range_eq M (fun t => decide (t.1 = u)) (0, 0, 0)]
      exact (hdeg u hu).1
    obtain ⟨hc, hs, hm⟩ := triple_of_len_three hlen (List.nodup_range.filter _)
      (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)
    refine ⟨hc, hs, fun j => ?_⟩
    rw [hm j]
    simp
  have hy_prop : ∀ u < k, (row (yR u)).card = 3 ∧ row (yR u) ⊆ Finset.range M.length ∧
      ∀ j, j ∈ row (yR u) ↔ j < M.length ∧ (M[j]?.getD (0, 0, 0)).2.1 = u := by
    intro u hu
    have hlen : ((List.range M.length).filter fun i => decide ((M[i]?.getD (0, 0, 0)).2.1 = u)).length = 3 := by
      rw [length_filter_range_eq M (fun t => decide (t.2.1 = u)) (0, 0, 0)]
      exact (hdeg u hu).2.1
    obtain ⟨hc, hs, hm⟩ := triple_of_len_three hlen (List.nodup_range.filter _)
      (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)
    refine ⟨hc, hs, fun j => ?_⟩
    rw [hm j]
    simp
  have hz_prop : ∀ u < k, (row (zR u)).card = 3 ∧ row (zR u) ⊆ Finset.range M.length ∧
      ∀ j, j ∈ row (zR u) ↔ j < M.length ∧ (M[j]?.getD (0, 0, 0)).2.2 = u := by
    intro u hu
    have hlen : ((List.range M.length).filter fun i => decide ((M[i]?.getD (0, 0, 0)).2.2 = u)).length = 3 := by
      rw [length_filter_range_eq M (fun t => decide (t.2.2 = u)) (0, 0, 0)]
      exact (hdeg u hu).2.2
    obtain ⟨hc, hs, hm⟩ := triple_of_len_three hlen (List.nodup_range.filter _)
      (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)
    refine ⟨hc, hs, fun j => ?_⟩
    rw [hm j]
    simp
  have hget_bound : ∀ j < M.length,
      (M[j]?.getD (0, 0, 0)).1 < k ∧ (M[j]?.getD (0, 0, 0)).2.1 < k ∧ (M[j]?.getD (0, 0, 0)).2.2 < k := by
    intro j hj
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact hbound M[j] (List.getElem_mem hj)
  constructor
  · refine ⟨?_, ?_⟩
    · intro t ht
      rw [hcs_len]
      simp only [cs, List.mem_append, List.mem_map, List.mem_range] at ht
      rcases ht with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
      · exact ⟨(hx_prop u hu).1, (hx_prop u hu).2.1⟩
      · exact ⟨(hy_prop u hu).1, (hy_prop u hu).2.1⟩
      · exact ⟨(hz_prop u hu).1, (hz_prop u hu).2.1⟩
    · intro j hj
      rw [hcs_len] at hj
      obtain ⟨hb1, hb2, hb3⟩ := hget_bound j hj
      simp only [cs, List.filter_append, List.length_append]
      have h1 := filter_map_range_singleton k xR (fun t => decide (j ∈ row t))
        (M[j]?.getD (0, 0, 0)).1 hb1 (fun u hu => by simp [(hx_prop u hu).2.2 j, hj, eq_comm])
      have h2 := filter_map_range_singleton k yR (fun t => decide (j ∈ row t))
        (M[j]?.getD (0, 0, 0)).2.1 hb2 (fun u hu => by simp [(hy_prop u hu).2.2 j, hj, eq_comm])
      have h3 := filter_map_range_singleton k zR (fun t => decide (j ∈ row t))
        (M[j]?.getD (0, 0, 0)).2.2 hb3 (fun u hu => by simp [(hz_prop u hu).2.2 j, hj, eq_comm])
      omega
  · constructor
    · rintro ⟨T, hTsub, hTcard, hTdisj⟩
      have hk_eq : T.card = k := by omega
      refine ⟨T, by rwa [hcs_len], by omega, ?_⟩
      intro t ht
      simp only [cs, List.mem_append, List.mem_map, List.mem_range] at ht
      rcases ht with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
      · let f1 : ℕ → ℕ := fun i => (M[i]?.getD (0, 0, 0)).1
        have hsub : T.image f1 ⊆ Finset.range k := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_range.mpr (hget_bound i (Finset.mem_range.mp (hTsub hi))).1
        have hinj : Set.InjOn f1 (T : Set ℕ) := by
          intro i hi j hj heq
          by_contra hne
          exact (hTdisj i hi j hj hne).1 heq
        have heq_img : T.image f1 = Finset.range k :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, hk_eq])
        obtain ⟨i, hiT, hfi⟩ := Finset.mem_image.mp (heq_img ▸ Finset.mem_range.mpr hu)
        exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
          ⟨((hx_prop u hu).2.2 i).mpr ⟨Finset.mem_range.mp (hTsub hiT), hfi⟩, hiT⟩⟩
      · let f2 : ℕ → ℕ := fun i => (M[i]?.getD (0, 0, 0)).2.1
        have hsub : T.image f2 ⊆ Finset.range k := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_range.mpr (hget_bound i (Finset.mem_range.mp (hTsub hi))).2.1
        have hinj : Set.InjOn f2 (T : Set ℕ) := by
          intro i hi j hj heq
          by_contra hne
          exact (hTdisj i hi j hj hne).2.1 heq
        have heq_img : T.image f2 = Finset.range k :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, hk_eq])
        obtain ⟨i, hiT, hfi⟩ := Finset.mem_image.mp (heq_img ▸ Finset.mem_range.mpr hu)
        exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
          ⟨((hy_prop u hu).2.2 i).mpr ⟨Finset.mem_range.mp (hTsub hiT), hfi⟩, hiT⟩⟩
      · let f3 : ℕ → ℕ := fun i => (M[i]?.getD (0, 0, 0)).2.2
        have hsub : T.image f3 ⊆ Finset.range k := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_range.mpr (hget_bound i (Finset.mem_range.mp (hTsub hi))).2.2
        have hinj : Set.InjOn f3 (T : Set ℕ) := by
          intro i hi j hj heq
          by_contra hne
          exact (hTdisj i hi j hj hne).2.2 heq
        have heq_img : T.image f3 = Finset.range k :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, hk_eq])
        obtain ⟨i, hiT, hfi⟩ := Finset.mem_image.mp (heq_img ▸ Finset.mem_range.mpr hu)
        exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
          ⟨((hz_prop u hu).2.2 i).mpr ⟨Finset.mem_range.mp (hTsub hiT), hfi⟩, hiT⟩⟩
    · rintro ⟨S, hSsub, hScard, hShit⟩
      rw [hcs_len] at hSsub hScard
      let f1 : ℕ → ℕ := fun i => (M[i]?.getD (0, 0, 0)).1
      let f2 : ℕ → ℕ := fun i => (M[i]?.getD (0, 0, 0)).2.1
      let f3 : ℕ → ℕ := fun i => (M[i]?.getD (0, 0, 0)).2.2
      have hsurj1 : Finset.range k ⊆ S.image f1 := by
        intro u hu
        have hu' := Finset.mem_range.mp hu
        have hmem : xR u ∈ cs := by simp [cs]; left; exact ⟨u, hu', rfl⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hShit (xR u) hmem))
        obtain ⟨hir, hiS⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_image.mpr ⟨i, hiS, (((hx_prop u hu').2.2 i).mp hir).2⟩
      have hsurj2 : Finset.range k ⊆ S.image f2 := by
        intro u hu
        have hu' := Finset.mem_range.mp hu
        have hmem : yR u ∈ cs := by simp [cs]; right; left; exact ⟨u, hu', rfl⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hShit (yR u) hmem))
        obtain ⟨hir, hiS⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_image.mpr ⟨i, hiS, (((hy_prop u hu').2.2 i).mp hir).2⟩
      have hsurj3 : Finset.range k ⊆ S.image f3 := by
        intro u hu
        have hu' := Finset.mem_range.mp hu
        have hmem : zR u ∈ cs := by simp [cs]; right; right; exact ⟨u, hu', rfl⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hShit (zR u) hmem))
        obtain ⟨hir, hiS⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_image.mpr ⟨i, hiS, (((hz_prop u hu').2.2 i).mp hir).2⟩
      have hk_le : k ≤ S.card := by
        have h1 := Finset.card_le_card hsurj1
        rw [Finset.card_range] at h1
        exact h1.trans Finset.card_image_le
      have hS_eq : S.card = k := by omega
      have hinj1 : Set.InjOn f1 (S : Set ℕ) := by
        apply Finset.card_image_iff.mp
        have h1 := Finset.card_le_card hsurj1
        rw [Finset.card_range] at h1
        exact le_antisymm Finset.card_image_le (by omega)
      have hinj2 : Set.InjOn f2 (S : Set ℕ) := by
        apply Finset.card_image_iff.mp
        have h2 := Finset.card_le_card hsurj2
        rw [Finset.card_range] at h2
        exact le_antisymm Finset.card_image_le (by omega)
      have hinj3 : Set.InjOn f3 (S : Set ℕ) := by
        apply Finset.card_image_iff.mp
        have h3 := Finset.card_le_card hsurj3
        rw [Finset.card_range] at h3
        exact le_antisymm Finset.card_image_le (by omega)
      refine ⟨S, hSsub, by omega, fun i hi j hj hne => ?_⟩
      exact ⟨fun h => hne (hinj1 hi hj h), fun h => hne (hinj2 hi hj h), fun h => hne (hinj3 hi hj h)⟩

/-- Worst-case decision hardness of 3-Regular 3-Dimensional Matching (`Cubic-3DM`):
no polynomial-time decider recognizes which unary-encoded 3-regular tripartite triple lists
`M` (length `3 * k`, each part `0..k-1` appearing in exactly 3 triples) contain `k` pairwise-disjoint triples. -/
def H1 : Prop :=
  let enc := fun (M : List (ℕ × ℕ × ℕ)) =>
    let u := fun n => List.replicate n true ++ [false]
    M.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2
  let cubic3DM := fun (M : List (ℕ × ℕ × ℕ)) =>
    3 ∣ M.length ∧
    (∀ t ∈ M, t.1 < M.length / 3 ∧ t.2.1 < M.length / 3 ∧ t.2.2 < M.length / 3) ∧
    ∀ u < M.length / 3,
      (M.filter fun t => decide (t.1 = u)).length = 3 ∧
      (M.filter fun t => decide (t.2.1 = u)).length = 3 ∧
      (M.filter fun t => decide (t.2.2 = u)).length = 3
  let has3DM := fun (M : List (ℕ × ℕ × ℕ)) =>
    ∃ T : Finset ℕ, T ⊆ Finset.range M.length ∧ 3 * T.card = M.length ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        (M[i]?.getD (0, 0, 0)).1 ≠ (M[j]?.getD (0, 0, 0)).1 ∧
        (M[i]?.getD (0, 0, 0)).2.1 ≠ (M[j]?.getD (0, 0, 0)).2.1 ∧
        (M[i]?.getD (0, 0, 0)).2.2 ≠ (M[j]?.getD (0, 0, 0)).2.2
  ¬ ∃ D : List Bool → Bool, IsPolyTime D ∧
    ∀ M, cubic3DM M → (D (enc M) = true ↔ has3DM M)

/-- Polynomial-time closure of composing any poly-time decider `D` with the unary-encoded
hypergraph dual compiler `enc M ↦ enc (dual M)` on 3-regular tripartite triple lists. -/
def H2 : Prop :=
  let enc := fun (cs : List (ℕ × ℕ × ℕ)) =>
    let u := fun n => List.replicate n true ++ [false]
    cs.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2
  let cubic3DM := fun (M : List (ℕ × ℕ × ℕ)) =>
    3 ∣ M.length ∧
    (∀ t ∈ M, t.1 < M.length / 3 ∧ t.2.1 < M.length / 3 ∧ t.2.2 < M.length / 3) ∧
    ∀ u < M.length / 3,
      (M.filter fun t => decide (t.1 = u)).length = 3 ∧
      (M.filter fun t => decide (t.2.1 = u)).length = 3 ∧
      (M.filter fun t => decide (t.2.2 = u)).length = 3
  let tri := fun (l : List ℕ) => match l with | a :: b :: c :: _ => (a, b, c) | _ => (0, 0, 0)
  let dual := fun (M : List (ℕ × ℕ × ℕ)) =>
    let k := M.length / 3
    let r := List.range M.length
    (List.range k).map (fun u => tri (r.filter fun i => decide ((M[i]?.getD (0, 0, 0)).1 = u))) ++
    (List.range k).map (fun u => tri (r.filter fun i => decide ((M[i]?.getD (0, 0, 0)).2.1 = u))) ++
    (List.range k).map (fun u => tri (r.filter fun i => decide ((M[i]?.getD (0, 0, 0)).2.2 = u)))
  ∀ D : List Bool → Bool, IsPolyTime D →
    ∃ D' : List Bool → Bool, IsPolyTime D' ∧
      ∀ M, cubic3DM M → D' (enc M) = D (enc (dual M))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  rintro ⟨D, hD, hDspec⟩
  obtain ⟨D', hD', hD'eq⟩ := h2 D hD
  apply h1
  refine ⟨D', hD', fun M hM => ?_⟩
  obtain ⟨hcubic, hiff⟩ := dual_cubic_and_iff M hM.1 hM.2.1 hM.2.2
  rw [hD'eq M hM, hDspec _ hcubic]
  exact hiff.symm

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
