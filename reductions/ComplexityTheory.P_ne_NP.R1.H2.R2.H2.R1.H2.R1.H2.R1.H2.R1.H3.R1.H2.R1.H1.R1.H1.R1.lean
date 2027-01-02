import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
# Karp / Garey-Johnson 4-Dimensional Matching Reduction: `4DM ≤_p 3DM` (`...H1.R1.H1.R1`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1`
(worst-case decision hardness of unary-encoded General 3-Dimensional Matching `3DM`) to two
obligations:
- `H1`: worst-case decision hardness of unary-encoded 4-Dimensional Matching (`4DM`) on instances
  `(k, Q)` (`Q : List (ℕ × ℕ × ℕ × ℕ)`, all coordinates `< k`).
- `H2`: polynomial-time closure of composing any polynomial-time `3DM` decider `D` with the
  unary-encoded quadratic gadget compiler `(k, Q) ↦ (2 * k + Q.length, red4DM k Q)`.

Inline inside `theorem main`, we prove exact validity, soundness, and completeness of the gadget:
for each `i < m` (`Q[i] = (w, x, y, z)`), we emit `A_i = (w, x, 2k+i)`, `B_i = (k+y, 2k+i, z)`,
`C_i = (2k+i, 2k+i, 2k+i)`, plus garbage triples `G_{i,j} = (2k+i, k+j, k+j)` (`i < m, j < k`).
Vertex `2k+i` appears in slot 2 only in `{B_i, C_i}` and in slot 3 only in `{A_i, C_i}`, forcing
each `i` to select either `C_i` or both `A_i, B_i`; in the completeness direction, indexing
garbage via `j = w_i` matches all remaining coordinates without auxiliary choice.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

open ComplexityTheory

private def encU (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

private def enc3 (cs : List (ℕ × ℕ × ℕ)) : List Bool :=
  cs.flatMap fun t => encU t.1 ++ encU t.2.1 ++ encU t.2.2

private def enc4 (qs : List (ℕ × ℕ × ℕ × ℕ)) : List Bool :=
  qs.flatMap fun q => encU q.1 ++ encU q.2.1 ++ encU q.2.2.1 ++ encU q.2.2.2

private def valid4 (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ q ∈ Q, q.1 < k ∧ q.2.1 < k ∧ q.2.2.1 < k ∧ q.2.2.2 < k

private def has4DM (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range Q.length ∧ S.card = k ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (Q[i]?.getD (0, 0, 0, 0)).1 ≠ (Q[j]?.getD (0, 0, 0, 0)).1 ∧
      (Q[i]?.getD (0, 0, 0, 0)).2.1 ≠ (Q[j]?.getD (0, 0, 0, 0)).2.1 ∧
      (Q[i]?.getD (0, 0, 0, 0)).2.2.1 ≠ (Q[j]?.getD (0, 0, 0, 0)).2.2.1 ∧
      (Q[i]?.getD (0, 0, 0, 0)).2.2.2 ≠ (Q[j]?.getD (0, 0, 0, 0)).2.2.2

private def has3DM (k : ℕ) (M : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ T : Finset ℕ, T ⊆ Finset.range M.length ∧ T.card = k ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      (M[i]?.getD (0, 0, 0)).1 ≠ (M[j]?.getD (0, 0, 0)).1 ∧
      (M[i]?.getD (0, 0, 0)).2.1 ≠ (M[j]?.getD (0, 0, 0)).2.1 ∧
      (M[i]?.getD (0, 0, 0)).2.2 ≠ (M[j]?.getD (0, 0, 0)).2.2

private def coreTriples (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (List.range Q.length).flatMap fun i =>
    let q := Q[i]?.getD (0, 0, 0, 0)
    let v := 2 * k + i
    [(q.1, q.2.1, v), (k + q.2.2.1, v, q.2.2.2), (v, v, v)]

private def garbTriples (k m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range m).flatMap fun i =>
    (List.range k).map fun j => (2 * k + i, k + j, k + j)

private def red4DM (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  coreTriples k Q ++ garbTriples k Q.length

private lemma flatMap_const_len {α β : Type} (L : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x ∈ L, (f x).length = c) :
    (L.flatMap f).length = c * L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.flatMap_cons, List.length_append, hf a (by simp),
        ih (fun x hx => hf x (by simp [hx])), List.length_cons]
    ring

private lemma flatMap_range_getElem {α : Type} (n c : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).length = c) (i s : ℕ) (hi : i < n) (hs : s < c) :
    ((List.range n).flatMap f)[c * i + s]? = (f i)[s]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpre : ((List.range n).flatMap f).length = c * n := by
      rw [flatMap_const_len (List.range n) f c (fun x hx => hf x (by have := List.mem_range.mp hx; omega)),
          List.length_range]
    by_cases hin : i < n
    · have hlt : c * i + s < ((List.range n).flatMap f).length := by
        rw [hpre]; nlinarith
      rw [List.getElem?_append_left hlt]
      exact ih (fun j hj => hf j (by omega)) hin
    · have hieq : i = n := by omega
      subst hieq
      rw [List.getElem?_append_right (by omega), hpre]
      have hsub : c * i + s - c * i = s := by omega
      rw [hsub]

private lemma coreTriples_length (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) :
    (coreTriples k Q).length = 3 * Q.length := by
  unfold coreTriples
  rw [flatMap_const_len _ _ 3 (fun _ _ => rfl), List.length_range]

private lemma garbTriples_length (k m : ℕ) :
    (garbTriples k m).length = k * m := by
  unfold garbTriples
  rw [flatMap_const_len _ _ k (fun _ _ => by simp), List.length_range]

private lemma red4DM_length (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) :
    (red4DM k Q).length = 3 * Q.length + k * Q.length := by
  unfold red4DM
  rw [List.length_append, coreTriples_length, garbTriples_length]

private lemma red4DM_get_A (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) (hi : i < Q.length) :
    (red4DM k Q)[3 * i]?.getD (0, 0, 0) =
      ((Q[i]?.getD (0, 0, 0, 0)).1, (Q[i]?.getD (0, 0, 0, 0)).2.1, 2 * k + i) := by
  unfold red4DM
  have hlt : 3 * i < (coreTriples k Q).length := by rw [coreTriples_length]; omega
  rw [List.getElem?_append_left hlt]
  unfold coreTriples
  have hg := flatMap_range_getElem Q.length 3
    (fun i => let q := Q[i]?.getD (0, 0, 0, 0); let v := 2 * k + i;
      [(q.1, q.2.1, v), (k + q.2.2.1, v, q.2.2.2), (v, v, v)])
    (fun _ _ => rfl) i 0 hi (by omega)
  simp only [Nat.add_zero] at hg
  rw [hg]; rfl

private lemma red4DM_get_B (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) (hi : i < Q.length) :
    (red4DM k Q)[3 * i + 1]?.getD (0, 0, 0) =
      (k + (Q[i]?.getD (0, 0, 0, 0)).2.2.1, 2 * k + i, (Q[i]?.getD (0, 0, 0, 0)).2.2.2) := by
  unfold red4DM
  have hlt : 3 * i + 1 < (coreTriples k Q).length := by rw [coreTriples_length]; omega
  rw [List.getElem?_append_left hlt]
  unfold coreTriples
  have hg := flatMap_range_getElem Q.length 3
    (fun i => let q := Q[i]?.getD (0, 0, 0, 0); let v := 2 * k + i;
      [(q.1, q.2.1, v), (k + q.2.2.1, v, q.2.2.2), (v, v, v)])
    (fun _ _ => rfl) i 1 hi (by omega)
  rw [hg]; rfl

private lemma red4DM_get_C (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) (hi : i < Q.length) :
    (red4DM k Q)[3 * i + 2]?.getD (0, 0, 0) = (2 * k + i, 2 * k + i, 2 * k + i) := by
  unfold red4DM
  have hlt : 3 * i + 2 < (coreTriples k Q).length := by rw [coreTriples_length]; omega
  rw [List.getElem?_append_left hlt]
  unfold coreTriples
  have hg := flatMap_range_getElem Q.length 3
    (fun i => let q := Q[i]?.getD (0, 0, 0, 0); let v := 2 * k + i;
      [(q.1, q.2.1, v), (k + q.2.2.1, v, q.2.2.2), (v, v, v)])
    (fun _ _ => rfl) i 2 hi (by omega)
  rw [hg]; rfl

private lemma red4DM_get_G (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) (i j : ℕ)
    (hi : i < Q.length) (hj : j < k) :
    (red4DM k Q)[3 * Q.length + (k * i + j)]?.getD (0, 0, 0) = (2 * k + i, k + j, k + j) := by
  unfold red4DM
  rw [List.getElem?_append_right (by rw [coreTriples_length]; omega), coreTriples_length]
  have hsub : 3 * Q.length + (k * i + j) - 3 * Q.length = k * i + j := by omega
  rw [hsub]
  unfold garbTriples
  have hg := flatMap_range_getElem Q.length k
    (fun i => (List.range k).map fun j => (2 * k + i, k + j, k + j))
    (fun _ _ => by simp) i j hi hj
  rw [hg, List.getElem?_map, List.getElem?_range hj]; rfl

private lemma red4DM_valid (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) (hval : valid4 k Q) :
    ∀ t ∈ red4DM k Q, t.1 < 2 * k + Q.length ∧ t.2.1 < 2 * k + Q.length ∧ t.2.2 < 2 * k + Q.length := by
  intro t ht
  unfold red4DM at ht
  rw [List.mem_append] at ht
  rcases ht with hc | hg
  · unfold coreTriples at hc
    rcases List.mem_flatMap.mp hc with ⟨i, hi, hti⟩
    have him : i < Q.length := List.mem_range.mp hi
    have hq : Q[i]?.getD (0, 0, 0, 0) ∈ Q := by
      rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
    obtain ⟨hw, hx, hy, hz⟩ := hval _ hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hti
    rcases hti with rfl | rfl | rfl <;> (dsimp only; exact ⟨by omega, by omega, by omega⟩)
  · unfold garbTriples at hg
    rcases List.mem_flatMap.mp hg with ⟨i, hi, hgi⟩
    have him : i < Q.length := List.mem_range.mp hi
    rcases List.mem_map.mp hgi with ⟨j, hj, rfl⟩
    have hjk : j < k := List.mem_range.mp hj
    dsimp only; exact ⟨by omega, by omega, by omega⟩

private lemma red4DM_sound (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) (hval : valid4 k Q) :
    has3DM (2 * k + Q.length) (red4DM k Q) → has4DM k Q := by
  rintro ⟨T, hTsub, hTcard, hTdisj⟩
  set M := red4DM k Q
  have hMlen : M.length = 3 * Q.length + k * Q.length := red4DM_length k Q
  have hcoord_surj : ∀ (proj : ℕ × ℕ × ℕ → ℕ),
      (∀ t ∈ M, proj t < 2 * k + Q.length) →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → proj (M[a]?.getD (0, 0, 0)) ≠ proj (M[b]?.getD (0, 0, 0))) →
      ∀ u < 2 * k + Q.length, ∃ idx ∈ T, proj (M[idx]?.getD (0, 0, 0)) = u := by
    intro proj hbd hinj u hu
    have hsub : T.image (fun a => proj (M[a]?.getD (0, 0, 0))) ⊆ Finset.range (2 * k + Q.length) := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have hal : a < M.length := Finset.mem_range.mp (hTsub ha)
      have hmem : M[a]?.getD (0, 0, 0) ∈ M := by
        rw [List.getElem?_eq_getElem hal, Option.getD_some]; exact List.getElem_mem hal
      exact Finset.mem_range.mpr (hbd _ hmem)
    have hinj' : Set.InjOn (fun a => proj (M[a]?.getD (0, 0, 0))) (T : Set ℕ) := by
      intro a ha b hb heq; by_contra hne; exact hinj a ha b hb hne heq
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injOn hinj', Finset.card_range, hTcard])
    have hu' : u ∈ T.image (fun a => proj (M[a]?.getD (0, 0, 0))) := by
      rw [heq]; exact Finset.mem_range.mpr hu
    exact Finset.mem_image.mp hu'
  have hsurj1 := hcoord_surj (fun t => t.1)
    (fun t ht => (red4DM_valid k Q hval t ht).1) (fun a ha b hb hne => (hTdisj a ha b hb hne).1)
  have hsurj2 := hcoord_surj (fun t => t.2.1)
    (fun t ht => (red4DM_valid k Q hval t ht).2.1) (fun a ha b hb hne => (hTdisj a ha b hb hne).2.1)
  -- Helper: classify any index idx < M.length
  have hclass : ∀ idx < M.length,
      (∃ i < Q.length, idx = 3 * i ∨ idx = 3 * i + 1 ∨ idx = 3 * i + 2) ∨
      (∃ i < Q.length, ∃ j < k, idx = 3 * Q.length + (k * i + j)) := by
    intro idx hidx
    by_cases hlt : idx < 3 * Q.length
    · refine Or.inl ⟨idx / 3, by omega, ?_⟩
      have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    · have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; rw [hMlen] at hidx; omega
      set off := idx - 3 * Q.length
      have hoff : off < k * Q.length := by rw [hMlen] at hidx; omega
      refine Or.inr ⟨off / k, ?_, off % k, Nat.mod_lt _ hkpos, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hkpos).mpr (by rw [mul_comm]; exact hoff)
      · have := Nat.div_add_mod off k; omega
  -- Define S := {i < m | 3 * i ∈ T}
  let S : Finset ℕ := (Finset.range Q.length).filter (fun i => 3 * i ∈ T)
  have hS_B : ∀ i ∈ S, 3 * i + 1 ∈ T := by
    intro i hiS
    have him : i < Q.length := List.mem_range.mp (by simpa using (Finset.mem_filter.mp hiS).1)
    have h3iT : 3 * i ∈ T := (Finset.mem_filter.mp hiS).2
    have hnotC : 3 * i + 2 ∉ T := by
      intro hCT
      have hne : 3 * i ≠ 3 * i + 2 := by omega
      have hc := (hTdisj (3 * i) h3iT (3 * i + 2) hCT hne).2.2
      rw [red4DM_get_A k Q i him, red4DM_get_C k Q i him] at hc
      exact hc rfl
    obtain ⟨idx, hidxT, hidx2⟩ := hsurj2 (2 * k + i) (by omega)
    have hidxL : idx < M.length := Finset.mem_range.mp (hTsub hidxT)
    rcases hclass idx hidxL with ⟨i', hi', rfl | rfl | rfl⟩ | ⟨i', hi', j', hj', rfl⟩
    · rw [red4DM_get_A k Q i' hi'] at hidx2
      have hq : Q[i']?.getD (0, 0, 0, 0) ∈ Q := by
        rw [List.getElem?_eq_getElem hi', Option.getD_some]; exact List.getElem_mem hi'
      have hx := (hval _ hq).2.1
      dsimp only at hidx2; omega
    · rw [red4DM_get_B k Q i' hi'] at hidx2
      dsimp only at hidx2
      have : i' = i := by omega
      subst this; exact hidxT
    · rw [red4DM_get_C k Q i' hi'] at hidx2
      dsimp only at hidx2
      have : i' = i := by omega
      subst this; exact False.elim (hnotC hidxT)
    · rw [red4DM_get_G k Q i' j' hi' hj'] at hidx2
      dsimp only at hidx2; omega
  have hS_inj1 : Set.InjOn (fun i => (Q[i]?.getD (0, 0, 0, 0)).1) (S : Set ℕ) := by
    intro i hi j hj heq
    by_contra hne
    have him : i < Q.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjm : j < Q.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hd := (hTdisj (3 * i) (Finset.mem_filter.mp hi).2 (3 * j) (Finset.mem_filter.mp hj).2 (by omega)).1
    rw [red4DM_get_A k Q i him, red4DM_get_A k Q j hjm] at hd
    exact hd heq
  have hS_im : S.image (fun i => (Q[i]?.getD (0, 0, 0, 0)).1) = Finset.range k := by
    ext w
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hiS, rfl⟩
      have him : i < Q.length := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
      have hq : Q[i]?.getD (0, 0, 0, 0) ∈ Q := by
        rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
      exact (hval _ hq).1
    · intro hwk
      obtain ⟨idx, hidxT, hidx1⟩ := hsurj1 w (by omega)
      have hidxL : idx < M.length := Finset.mem_range.mp (hTsub hidxT)
      rcases hclass idx hidxL with ⟨i, him, rfl | rfl | rfl⟩ | ⟨i, him, j, hjk, rfl⟩
      · rw [red4DM_get_A k Q i him] at hidx1
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hidxT⟩, hidx1⟩
      · rw [red4DM_get_B k Q i him] at hidx1; dsimp only at hidx1; omega
      · rw [red4DM_get_C k Q i him] at hidx1; dsimp only at hidx1; omega
      · rw [red4DM_get_G k Q i j him hjk] at hidx1; dsimp only at hidx1; omega
  have hScard : S.card = k := by
    have := congrArg Finset.card hS_im
    rw [Finset.card_image_of_injOn hS_inj1, Finset.card_range] at this
    exact this
  refine ⟨S, Finset.filter_subset _ _, hScard, fun i hi j hj hne => ?_⟩
  have him : i < Q.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hjm : j < Q.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hA := hTdisj (3 * i) (Finset.mem_filter.mp hi).2 (3 * j) (Finset.mem_filter.mp hj).2 (by omega)
  rw [red4DM_get_A k Q i him, red4DM_get_A k Q j hjm] at hA
  have hB := hTdisj (3 * i + 1) (hS_B i hi) (3 * j + 1) (hS_B j hj) (by omega)
  rw [red4DM_get_B k Q i him, red4DM_get_B k Q j hjm] at hB
  dsimp only at hA hB
  exact ⟨hA.1, hA.2.1, by omega, hB.2.2⟩

private lemma red4DM_complete (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) (hval : valid4 k Q) :
    has4DM k Q → has3DM (2 * k + Q.length) (red4DM k Q) := by
  rintro ⟨S, hSsub, hScard, hSdisj⟩
  set M := red4DM k Q
  have hMlen : M.length = 3 * Q.length + k * Q.length := red4DM_length k Q
  let wOf : ℕ → ℕ := fun i => (Q[i]?.getD (0, 0, 0, 0)).1
  have hw_lt : ∀ i ∈ S, wOf i < k := by
    intro i hi
    have him : i < Q.length := Finset.mem_range.mp (hSsub hi)
    have hq : Q[i]?.getD (0, 0, 0, 0) ∈ Q := by
      rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
    exact (hval _ hq).1
  let TA : Finset ℕ := S.image (fun i => 3 * i)
  let TB : Finset ℕ := S.image (fun i => 3 * i + 1)
  let TG : Finset ℕ := S.image (fun i => 3 * Q.length + (k * i + wOf i))
  let TC : Finset ℕ := (Finset.range Q.length \ S).image (fun i => 3 * i + 2)
  let T : Finset ℕ := ((TA ∪ TB) ∪ TC) ∪ TG
  have hTA_sub : TA ⊆ Finset.range M.length := by
    intro idx hidx
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hidx
    have him : i < Q.length := Finset.mem_range.mp (hSsub hiS)
    exact Finset.mem_range.mpr (by rw [hMlen]; omega)
  have hTB_sub : TB ⊆ Finset.range M.length := by
    intro idx hidx
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hidx
    have him : i < Q.length := Finset.mem_range.mp (hSsub hiS)
    exact Finset.mem_range.mpr (by rw [hMlen]; omega)
  have hTC_sub : TC ⊆ Finset.range M.length := by
    intro idx hidx
    obtain ⟨i, hiD, rfl⟩ := Finset.mem_image.mp hidx
    have him : i < Q.length := Finset.mem_range.mp (Finset.mem_sdiff.mp hiD).1
    exact Finset.mem_range.mpr (by rw [hMlen]; omega)
  have hTG_sub : TG ⊆ Finset.range M.length := by
    intro idx hidx
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hidx
    have him : i < Q.length := Finset.mem_range.mp (hSsub hiS)
    have hwi : wOf i < k := hw_lt i hiS
    have hmul : k * i + wOf i < k * Q.length := by
      have : k * (i + 1) ≤ k * Q.length := Nat.mul_le_mul_left k (by omega)
      nlinarith
    exact Finset.mem_range.mpr (by rw [hMlen]; omega)
  have hTsub : T ⊆ Finset.range M.length :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hTA_sub hTB_sub) hTC_sub) hTG_sub
  have hTA_card : TA.card = k := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => by omega), hScard]
  have hTB_card : TB.card = k := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => by omega), hScard]
  have hTC_card : TC.card = Q.length - k := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => by omega), Finset.card_sdiff,
        Finset.inter_eq_left.mpr hSsub, Finset.card_range, hScard]
  have hTG_card : TG.card = k := by
    rw [Finset.card_image_of_injOn, hScard]
    intro a ha b hb heq
    have hwa := hw_lt a ha
    have hwb := hw_lt b hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k (by omega)
      nlinarith
    · have : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k (by omega)
      nlinarith
  have hdAB : Disjoint TA TB := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2
    omega
  have hdABC : Disjoint (TA ∪ TB) TC := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with hA | hB
    · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp hA; omega
    · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hB; omega
  have hdABCG : Disjoint ((TA ∪ TB) ∪ TC) TG := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with hAB | hC
    · rcases Finset.mem_union.mp hAB with hA | hB
      · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hA
        have := Finset.mem_range.mp (hSsub ha); omega
      · obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hB
        have := Finset.mem_range.mp (hSsub hb); omega
    · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hC
      have := Finset.mem_range.mp (Finset.mem_sdiff.mp hc).1; omega
  have hk_le_m : k ≤ Q.length := by
    have := Finset.card_le_card hSsub; rw [Finset.card_range, hScard] at this; exact this
  have hTcard : T.card = 2 * k + Q.length := by
    dsimp only [T]
    rw [Finset.card_union_of_disjoint hdABCG, Finset.card_union_of_disjoint hdABC,
        Finset.card_union_of_disjoint hdAB, hTA_card, hTB_card, hTC_card, hTG_card]
    omega
  -- Helper: coordinates of each block
  have hmem_T : ∀ idx ∈ T, idx ∈ TA ∨ idx ∈ TB ∨ idx ∈ TC ∨ idx ∈ TG := by
    intro idx hidx
    rcases Finset.mem_union.mp hidx with h1 | hG
    · rcases Finset.mem_union.mp h1 with hAB | hC
      · rcases Finset.mem_union.mp hAB with hA | hB
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inl hC))
    · exact Or.inr (Or.inr (Or.inr hG))
  have hq_val : ∀ i ∈ S,
      (Q[i]?.getD (0, 0, 0, 0)).1 < k ∧ (Q[i]?.getD (0, 0, 0, 0)).2.1 < k ∧
      (Q[i]?.getD (0, 0, 0, 0)).2.2.1 < k ∧ (Q[i]?.getD (0, 0, 0, 0)).2.2.2 < k := by
    intro i hi
    have him : i < Q.length := Finset.mem_range.mp (hSsub hi)
    have hq : Q[i]?.getD (0, 0, 0, 0) ∈ Q := by
      rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
    exact hval _ hq
  refine ⟨T, hTsub, hTcard, fun a ha b hb hne => ?_⟩
  rcases hmem_T a ha with hA1 | hB1 | hC1 | hG1 <;>
    rcases hmem_T b hb with hA2 | hB2 | hC2 | hG2
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hA2
    have hij : i ≠ j := by omega
    rw [red4DM_get_A k Q i (Finset.mem_range.mp (hSsub hi)),
        red4DM_get_A k Q j (Finset.mem_range.mp (hSsub hj))]
    have hd := hSdisj i hi j hj hij
    dsimp only; exact ⟨hd.1, hd.2.1, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB2
    rw [red4DM_get_A k Q i (Finset.mem_range.mp (hSsub hi)),
        red4DM_get_B k Q j (Finset.mem_range.mp (hSsub hj))]
    have hqi := hq_val i hi; have hqj := hq_val j hj
    dsimp only; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC2
    have hjD := Finset.mem_sdiff.mp hj
    have hij : i ≠ j := fun h => hjD.2 (h ▸ hi)
    rw [red4DM_get_A k Q i (Finset.mem_range.mp (hSsub hi)),
        red4DM_get_C k Q j (Finset.mem_range.mp hjD.1)]
    have hqi := hq_val i hi
    dsimp only; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hG2
    rw [red4DM_get_A k Q i (Finset.mem_range.mp (hSsub hi)),
        red4DM_get_G k Q j (wOf j) (Finset.mem_range.mp (hSsub hj)) (hw_lt j hj)]
    have hqi := hq_val i hi; have hqj := hq_val j hj
    dsimp only [wOf]; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hA2
    rw [red4DM_get_B k Q i (Finset.mem_range.mp (hSsub hi)),
        red4DM_get_A k Q j (Finset.mem_range.mp (hSsub hj))]
    have hqi := hq_val i hi; have hqj := hq_val j hj
    dsimp only; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB2
    have hij : i ≠ j := by omega
    rw [red4DM_get_B k Q i (Finset.mem_range.mp (hSsub hi)),
        red4DM_get_B k Q j (Finset.mem_range.mp (hSsub hj))]
    have hd := hSdisj i hi j hj hij
    dsimp only; exact ⟨by omega, by omega, hd.2.2.2⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC2
    have hjD := Finset.mem_sdiff.mp hj
    have hij : i ≠ j := fun h => hjD.2 (h ▸ hi)
    rw [red4DM_get_B k Q i (Finset.mem_range.mp (hSsub hi)),
        red4DM_get_C k Q j (Finset.mem_range.mp hjD.1)]
    have hqi := hq_val i hi
    dsimp only; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hG2
    rw [red4DM_get_B k Q i (Finset.mem_range.mp (hSsub hi)),
        red4DM_get_G k Q j (wOf j) (Finset.mem_range.mp (hSsub hj)) (hw_lt j hj)]
    have hqi := hq_val i hi; have hqj := hq_val j hj
    dsimp only [wOf]; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hA2
    have hiD := Finset.mem_sdiff.mp hi
    have hij : i ≠ j := fun h => hiD.2 (h ▸ hj)
    rw [red4DM_get_C k Q i (Finset.mem_range.mp hiD.1),
        red4DM_get_A k Q j (Finset.mem_range.mp (hSsub hj))]
    have hqj := hq_val j hj
    dsimp only; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB2
    have hiD := Finset.mem_sdiff.mp hi
    have hij : i ≠ j := fun h => hiD.2 (h ▸ hj)
    rw [red4DM_get_C k Q i (Finset.mem_range.mp hiD.1),
        red4DM_get_B k Q j (Finset.mem_range.mp (hSsub hj))]
    have hqj := hq_val j hj
    dsimp only; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC2
    have hiD := Finset.mem_sdiff.mp hi
    have hjD := Finset.mem_sdiff.mp hj
    have hij : i ≠ j := by omega
    rw [red4DM_get_C k Q i (Finset.mem_range.mp hiD.1),
        red4DM_get_C k Q j (Finset.mem_range.mp hjD.1)]
    dsimp only; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hG2
    have hiD := Finset.mem_sdiff.mp hi
    have hij : i ≠ j := fun h => hiD.2 (h ▸ hj)
    rw [red4DM_get_C k Q i (Finset.mem_range.mp hiD.1),
        red4DM_get_G k Q j (wOf j) (Finset.mem_range.mp (hSsub hj)) (hw_lt j hj)]
    have hqj := hq_val j hj
    dsimp only [wOf]; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hG1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hA2
    rw [red4DM_get_G k Q i (wOf i) (Finset.mem_range.mp (hSsub hi)) (hw_lt i hi),
        red4DM_get_A k Q j (Finset.mem_range.mp (hSsub hj))]
    have hqi := hq_val i hi; have hqj := hq_val j hj
    dsimp only [wOf]; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hG1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB2
    rw [red4DM_get_G k Q i (wOf i) (Finset.mem_range.mp (hSsub hi)) (hw_lt i hi),
        red4DM_get_B k Q j (Finset.mem_range.mp (hSsub hj))]
    have hqi := hq_val i hi; have hqj := hq_val j hj
    dsimp only [wOf]; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hG1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC2
    have hjD := Finset.mem_sdiff.mp hj
    have hij : i ≠ j := fun h => hjD.2 (h ▸ hi)
    rw [red4DM_get_G k Q i (wOf i) (Finset.mem_range.mp (hSsub hi)) (hw_lt i hi),
        red4DM_get_C k Q j (Finset.mem_range.mp hjD.1)]
    have hqi := hq_val i hi
    dsimp only [wOf]; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hG1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hG2
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    rw [red4DM_get_G k Q i (wOf i) (Finset.mem_range.mp (hSsub hi)) (hw_lt i hi),
        red4DM_get_G k Q j (wOf j) (Finset.mem_range.mp (hSsub hj)) (hw_lt j hj)]
    have hd := hSdisj i hi j hj hij
    dsimp only [wOf]; exact ⟨by omega, by omega, by omega⟩

/-- Worst-case decision hardness of unary-encoded 4-Dimensional Matching (`4DM ∉ P`). -/
def H1 : Prop :=
  let u := fun n => List.replicate n true ++ [false]
  let enc4DM := fun (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) =>
    u k ++ Q.flatMap fun q => u q.1 ++ u q.2.1 ++ u q.2.2.1 ++ u q.2.2.2
  let valid4DM := fun (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) =>
    ∀ q ∈ Q, q.1 < k ∧ q.2.1 < k ∧ q.2.2.1 < k ∧ q.2.2.2 < k
  let has4DMK := fun (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) =>
    ∃ S : Finset ℕ, S ⊆ Finset.range Q.length ∧ S.card = k ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        (Q[i]?.getD (0, 0, 0, 0)).1 ≠ (Q[j]?.getD (0, 0, 0, 0)).1 ∧
        (Q[i]?.getD (0, 0, 0, 0)).2.1 ≠ (Q[j]?.getD (0, 0, 0, 0)).2.1 ∧
        (Q[i]?.getD (0, 0, 0, 0)).2.2.1 ≠ (Q[j]?.getD (0, 0, 0, 0)).2.2.1 ∧
        (Q[i]?.getD (0, 0, 0, 0)).2.2.2 ≠ (Q[j]?.getD (0, 0, 0, 0)).2.2.2
  ¬ ∃ D : List Bool → Bool, IsPolyTime D ∧
    ∀ k Q, valid4DM k Q → (D (enc4DM k Q) = true ↔ has4DMK k Q)

/-- Polynomial-time closure of composing any polynomial-time `3DM` decider `D` with the
unary-encoded Karp/Garey-Johnson `4DM → 3DM` quadratic gadget compiler. -/
def H2 : Prop :=
  let u := fun n => List.replicate n true ++ [false]
  let enc3 := fun (M : List (ℕ × ℕ × ℕ)) => M.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2
  let enc4 := fun (Q : List (ℕ × ℕ × ℕ × ℕ)) =>
    Q.flatMap fun q => u q.1 ++ u q.2.1 ++ u q.2.2.1 ++ u q.2.2.2
  let red := fun (k : ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)) =>
    ((List.range Q.length).flatMap fun i =>
      let q := Q[i]?.getD (0, 0, 0, 0); let v := 2 * k + i
      [(q.1, q.2.1, v), (k + q.2.2.1, v, q.2.2.2), (v, v, v)]) ++
    (List.range Q.length).flatMap fun i =>
      (List.range k).map fun j => (2 * k + i, k + j, k + j)
  ∀ D : List Bool → Bool, IsPolyTime D → ∃ D' : List Bool → Bool, IsPolyTime D' ∧
    ∀ k Q, (∀ q ∈ Q, q.1 < k ∧ q.2.1 < k ∧ q.2.2.1 < k ∧ q.2.2.2 < k) →
      D' (u k ++ enc4 Q) = D (u (2 * k + Q.length) ++ enc3 (red k Q))

theorem main :
    H1 → H2 →
      OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  rintro ⟨D, hD, hDspec⟩
  obtain ⟨D', hD', hD'eq⟩ := h2 D hD
  apply h1
  refine ⟨D', hD', fun k Q hval => ?_⟩
  rw [hD'eq k Q hval]
  have hval3 := red4DM_valid k Q hval
  have hds := hDspec (2 * k + Q.length) (red4DM k Q) hval3
  dsimp only at hds
  exact hds.trans ⟨red4DM_sound k Q hval, red4DM_complete k Q hval⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
