import OMAStatements.S_arxiv_1801_10607_c2

/-!
# Proof of core covering and packing theorems of arXiv:1801.10607

Self-contained Lean 4 proof of `OMA.S_arxiv_1801_10607_c2.main` covering
Theorems 2, 3, 5, 6, 7, 8 (with Corollary 10), the corrected prime bound
`a_{k, l} ≤ ⌈(p + 1) / l⌉ / p` with `lim_{k → ∞} a_{k, l} = 1 / l`,
`b_{k * t, t} = k`, `b_{k, l} ≥ ⌊k / l⌋`, `b_{k, 2} = k / 2`,
`c_{k, k} = 1`, and `c_{k, 2} = C(k, 2)` from Sawhney and Stoner
(https://arxiv.org/abs/1801.10607).
-/

open Filter
open scoped Topology BigOperators

namespace OMA.P_arxiv_1801_10607_c2

open OMA.S_arxiv_1801_10607_c2

/-! ## Section 0: Basic combinatorics and extremal characterizations -/

private lemma exists_finset_card_containing {k l : ℕ} (hlk : l ≤ k) (i : Fin k) (hl : 0 < l) :
    ∃ D : Finset (Fin k), D.card = l ∧ i ∈ D := by
  have hcard : l - 1 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨insert i E, ?_, Finset.mem_insert_self i E⟩
  have hni : i ∉ E := fun h => (Finset.mem_erase.mp (hEsub h)).1 rfl
  rw [Finset.card_insert_of_notMem hni, hEcard]
  omega

private lemma exists_finset_card_superset {k l : ℕ} (hlk : l ≤ k)
    (A : Finset (Fin k)) (hA : A.card ≤ l) :
    ∃ D : Finset (Fin k), D.card = l ∧ A ⊆ D := by
  have hcard : l - A.card ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨A ∪ E, ?_, Finset.subset_union_left⟩
  have hdisj : Disjoint A E := Finset.disjoint_left.mpr fun x hxA hxE =>
    (Finset.mem_sdiff.mp (hEsub hxE)).2 hxA
  rw [Finset.card_union_of_disjoint hdisj, hEcard]
  omega

private lemma card_coord_eq {n k : ℕ} (i : Fin k) (a : Fin n) :
    (Finset.univ.filter (fun x : Fin k → Fin n => x i = a)).card = n ^ (k - 1) := by
  let e : {x : Fin k → Fin n // x i = a} ≃ ({j : Fin k // j ≠ i} → Fin n) :=
    { toFun := fun x j => x.1 j.1
      invFun := fun f => ⟨fun j => if h : j = i then a else f ⟨j, h⟩, by simp⟩
      left_inv := by
        rintro ⟨x, hx⟩
        ext j
        by_cases h : j = i
        · simp [h, hx]
        · simp [h]
      right_inv := by
        intro f
        ext ⟨j, hj⟩
        simp [hj] }
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hc : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hc]

private lemma card_coords_eq_zero {n k : ℕ} (P : Finset (Fin k)) (a : Fin n) :
    (Finset.univ.filter (fun x : Fin k → Fin n => ∀ i ∈ P, x i = a)).card =
      n ^ (k - P.card) := by
  let e : {x : Fin k → Fin n // ∀ i ∈ P, x i = a} ≃ ({j : Fin k // j ∉ P} → Fin n) :=
    { toFun := fun x j => x.1 j.1
      invFun := fun f => ⟨fun j => if h : j ∈ P then a else f ⟨j, h⟩, by
        intro i hi; simp [hi]⟩
      left_inv := by
        rintro ⟨x, hx⟩
        ext j
        by_cases h : j ∈ P
        · simp [h, hx j h]
        · simp [h]
      right_inv := by
        intro f
        ext ⟨j, hj⟩
        simp [hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hc : Fintype.card {j : Fin k // j ∉ P} = k - P.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hc]

private lemma card_sum_zmod_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (s : ZMod n) :
    (Finset.univ.filter (fun v : Fin k → Fin n =>
      (∑ i : Fin k, ((v i).val : ZMod n)) = s)).card = n ^ (k - 1) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let i0 : Fin k := ⟨0, hk⟩
  let e : {v : Fin k → Fin n // (∑ i : Fin k, ((v i).val : ZMod n)) = s} ≃
      ({j : Fin k // j ≠ i0} → Fin n) :=
    { toFun := fun v j => v.1 j.1
      invFun := fun f =>
        let rest : ZMod n := ∑ j : {j : Fin k // j ≠ i0}, ((f j).val : ZMod n)
        let v0 : Fin n := ⟨(s - rest).val, ZMod.val_lt _⟩
        ⟨fun j => if h : j = i0 then v0 else f ⟨j, h⟩, by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          simp only [↓reduceDIte]
          have hsum : ∑ x ∈ Finset.univ.erase i0,
              ((if h : x = i0 then v0 else f ⟨x, h⟩).val : ZMod n) = rest := by
            refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
            · intro x hx; exact Finset.mem_univ _
            · intro x1 hx1 x2 hx2 h; simpa using congrArg Subtype.val h
            · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, rfl⟩
            · intro x hx
              have hne : x ≠ i0 := (Finset.mem_erase.mp hx).1
              simp [hne]
          rw [hsum]
          change (((s - rest).val : ZMod n) + rest) = s
          rw [ZMod.natCast_zmod_val, sub_add_cancel]⟩
      left_inv := by
        rintro ⟨v, hv⟩
        ext j
        by_cases h : j = i0
        · subst h
          simp only [↓reduceDIte]
          have hsum : ∑ x ∈ Finset.univ.erase i0, ((v x).val : ZMod n) =
              ∑ x : {x : Fin k // x ≠ i0}, ((v x.1).val : ZMod n) := by
            refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ heq; exact congrArg Subtype.val heq
            · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, rfl⟩
            · intro _ _; rfl
          have hveq : ((v i0).val : ZMod n) =
              s - ∑ x : {x : Fin k // x ≠ i0}, ((v x.1).val : ZMod n) := by
            rw [← hv, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hsum]
            ring
          change (s - ∑ x : {x : Fin k // x ≠ i0}, ((v x.1).val : ZMod n)).val = (v i0).val
          rw [← hveq, ZMod.val_natCast_of_lt (v i0).isLt]
        · simp [h]
      right_inv := by
        intro f
        ext ⟨j, hj⟩
        simp [hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hc : Fintype.card {j : Fin k // j ≠ i0} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hc]

private lemma exists_basic_cover {n k l : ℕ} (hn : 0 < n) (hl : 0 < l) (hlk : l ≤ k) :
    ∃ (S : Finset (Fin k → Fin n)) (dir : (Fin k → Fin n) → Finset (Fin k)),
      Covers (n := n) (k := k) l S dir ∧ S.card = n ^ (k - 1) := by
  have hk : 0 < k := lt_of_lt_of_le hl hlk
  let i0 : Fin k := ⟨0, hk⟩
  obtain ⟨D, hDcard, hDmem⟩ := exists_finset_card_containing hlk i0 hl
  let S : Finset (Fin k → Fin n) := Finset.univ.filter fun x => x i0 = ⟨0, hn⟩
  refine ⟨S, fun _ => D, ⟨fun _ _ => hDcard, ?_⟩, card_coord_eq i0 ⟨0, hn⟩⟩
  intro y
  refine ⟨Function.update y i0 ⟨0, hn⟩, ?_, Or.inr ⟨i0, hDmem, y i0, ?_⟩⟩
  · simp [S]
  · ext j
    by_cases h : j = i0
    · subst h; simp
    · simp [h]

private lemma aNum_isLeast {n k l : ℕ} (hn : 0 < n) (hl : 0 < l) (hlk : l ≤ k) :
    IsLeast {m | ∃ S directions, Covers (n := n) (k := k) l S directions ∧ S.card = m}
      (aNum n k l) := by
  obtain ⟨S, dir, hcov, hcard⟩ := exists_basic_cover hn hl hlk
  exact ⟨Nat.sInf_mem ⟨S.card, S, dir, hcov, rfl⟩, fun _ hm => Nat.sInf_le hm⟩

private lemma aNum_le_of_covers {n k l : ℕ} {S : Finset (Fin k → Fin n)}
    {dir : (Fin k → Fin n) → Finset (Fin k)}
    (hcov : Covers (n := n) (k := k) l S dir) :
    aNum n k l ≤ S.card :=
  Nat.sInf_le ⟨S, dir, hcov, rfl⟩

private lemma exists_covers_eq_aNum {n k l : ℕ} (hn : 0 < n) (hl : 0 < l) (hlk : l ≤ k) :
    ∃ (S : Finset (Fin k → Fin n)) (dir : (Fin k → Fin n) → Finset (Fin k)),
      Covers (n := n) (k := k) l S dir ∧ S.card = aNum n k l :=
  (aNum_isLeast hn hl hlk).1

private lemma bddAbove_packing1 (n k l : ℕ) :
    BddAbove {m | ∃ S directions, Packing1 (n := n) (k := k) l S directions ∧ S.card = m} := by
  refine ⟨n ^ k, ?_⟩
  rintro m ⟨S, _, _, rfl⟩
  calc S.card ≤ (Finset.univ : Finset (Fin k → Fin n)).card := Finset.card_le_univ S
    _ = n ^ k := by simp

private lemma bNum_isGreatest (n k l : ℕ) :
    IsGreatest {m | ∃ S directions, Packing1 (n := n) (k := k) l S directions ∧ S.card = m}
      (bNum n k l) := by
  have hne : {m | ∃ S directions, Packing1 (n := n) (k := k) l S directions ∧ S.card = m}.Nonempty :=
    ⟨0, ∅, fun _ => ∅, ⟨by simp, by simp⟩, rfl⟩
  exact ⟨Nat.sSup_mem hne (bddAbove_packing1 n k l),
    fun _ hm => le_csSup (bddAbove_packing1 n k l) hm⟩

private lemma le_bNum_of_packing1 {n k l : ℕ} {S : Finset (Fin k → Fin n)}
    {dir : (Fin k → Fin n) → Finset (Fin k)}
    (hp : Packing1 (n := n) (k := k) l S dir) :
    S.card ≤ bNum n k l :=
  (bNum_isGreatest n k l).2 ⟨S, dir, hp, rfl⟩

private lemma bddAbove_packing2 (n k l : ℕ) :
    BddAbove {m | ∃ S directions, Packing2 (n := n) (k := k) l S directions ∧ S.card = m} := by
  refine ⟨n ^ k, ?_⟩
  rintro m ⟨S, _, _, rfl⟩
  calc S.card ≤ (Finset.univ : Finset (Fin k → Fin n)).card := Finset.card_le_univ S
    _ = n ^ k := by simp

private lemma cNum_isGreatest (n k l : ℕ) :
    IsGreatest {m | ∃ S directions, Packing2 (n := n) (k := k) l S directions ∧ S.card = m}
      (cNum n k l) := by
  have hne : {m | ∃ S directions, Packing2 (n := n) (k := k) l S directions ∧ S.card = m}.Nonempty :=
    ⟨0, ∅, fun _ => ∅, ⟨by simp, by simp⟩, rfl⟩
  exact ⟨Nat.sSup_mem hne (bddAbove_packing2 n k l),
    fun _ hm => le_csSup (bddAbove_packing2 n k l) hm⟩

private lemma le_cNum_of_packing2 {n k l : ℕ} {S : Finset (Fin k → Fin n)}
    {dir : (Fin k → Fin n) → Finset (Fin k)}
    (hp : Packing2 (n := n) (k := k) l S dir) :
    S.card ≤ cNum n k l :=
  (cNum_isGreatest n k l).2 ⟨S, dir, hp, rfl⟩

private lemma coversPoint_diff_card_le_one {n k : ℕ}
    {dir : (Fin k → Fin n) → Finset (Fin k)} {x y : Fin k → Fin n}
    (h : CoversPoint dir x y) :
    (Finset.univ.filter fun j => x j ≠ y j).card ≤ 1 := by
  rcases h with rfl | ⟨i, _, a, rfl⟩
  · simp
  · calc (Finset.univ.filter fun j => x j ≠ Function.update x i a j).card
        ≤ ({i} : Finset (Fin k)).card := by
          refine Finset.card_le_card fun j hj => ?_
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_singleton]
          by_contra hne
          exact hj.2 (by simp [hne])
      _ = 1 := Finset.card_singleton i

private lemma diff_card_le_two_of_common_cover {n k : ℕ}
    {dir : (Fin k → Fin n) → Finset (Fin k)} {x y z : Fin k → Fin n}
    (hx : CoversPoint dir x z) (hy : CoversPoint dir y z) :
    (Finset.univ.filter fun j => x j ≠ y j).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun j => x j ≠ y j) ⊆
      (Finset.univ.filter fun j => x j ≠ z j) ∪
      (Finset.univ.filter fun j => y j ≠ z j) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra h
    push Not at h
    exact hj.2 ((h.1 (Finset.mem_univ j)).trans (h.2 (Finset.mem_univ j)).symm)
  calc (Finset.univ.filter fun j => x j ≠ y j).card
      ≤ ((Finset.univ.filter fun j => x j ≠ z j) ∪
         (Finset.univ.filter fun j => y j ≠ z j)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun j => x j ≠ z j).card +
        (Finset.univ.filter fun j => y j ≠ z j).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (coversPoint_diff_card_le_one hx) (coversPoint_diff_card_le_one hy)
    _ = 2 := rfl

private lemma update_eq_of_unique_diff {n k : ℕ} {x y : Fin k → Fin n} {i : Fin k}
    (h : ∀ j, j ≠ i → y j = x j) :
    y = Function.update x i (y i) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, h j hj]

/-! ## Section 1: Theorem 2 (Sphere Packing) and Theorem 3 (Singleton) -/

private lemma card_ball_le {n k : ℕ} (hn : 0 < n)
    (D : Finset (Fin k)) (x : Fin k → Fin n) :
    (Finset.univ.filter (fun y : Fin k → Fin n =>
      y = x ∨ ∃ i ∈ D, ∃ a, y = Function.update x i a)).card ≤ D.card * (n - 1) + 1 := by
  classical
  let arm : Fin k → Finset (Fin k → Fin n) := fun i =>
    (Finset.univ.erase (x i)).image (Function.update x i)
  have hsub : (Finset.univ.filter fun y =>
      y = x ∨ ∃ i ∈ D, ∃ a, y = Function.update x i a) ⊆
      insert x (D.biUnion arm) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_insert, Finset.mem_biUnion]
    rcases hy.2 with rfl | ⟨i, hiD, a, rfl⟩
    · exact Or.inl rfl
    · by_cases ha : a = x i
      · subst ha
        left
        exact Function.update_eq_self i x
      · right
        refine ⟨i, hiD, ?_⟩
        exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, rfl⟩
  calc (Finset.univ.filter fun y =>
        y = x ∨ ∃ i ∈ D, ∃ a, y = Function.update x i a).card
      ≤ (insert x (D.biUnion arm)).card := Finset.card_le_card hsub
    _ ≤ (D.biUnion arm).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ i ∈ D, (arm i).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ _i ∈ D, (n - 1)) + 1 := by
        refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) 1
        calc (arm i).card ≤ (Finset.univ.erase (x i)).card := Finset.card_image_le
          _ = n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ (x i)), Finset.card_fin]
    _ = D.card * (n - 1) + 1 := by simp

private lemma theorem2_spherePacking (n k l : ℕ) (hn : 0 < n) (hl : 0 < l) (hlk : l ≤ k + 1) :
    ∃ m : ℕ, IsLeast {m | ∃ S directions, Covers (n := n) (k := k + 1) l S directions ∧
      S.card = m} m ∧
      n ^ (k + 1) ≤ m * (l * (n - 1) + 1) ∧ m ≤ n ^ k := by
  classical
  have hleast := aNum_isLeast hn hl hlk
  refine ⟨aNum n (k + 1) l, hleast, ?_, ?_⟩
  · obtain ⟨S, dir, ⟨hcard, hcov⟩, hScard⟩ := hleast.1
    let ball : (Fin (k + 1) → Fin n) → Finset (Fin (k + 1) → Fin n) := fun x =>
      Finset.univ.filter fun y => y = x ∨ ∃ i ∈ dir x, ∃ a, y = Function.update x i a
    have hsub : (Finset.univ : Finset (Fin (k + 1) → Fin n)) ⊆ S.biUnion ball := by
      intro y _
      obtain ⟨x, hxS, hxy⟩ := hcov y
      exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩⟩
    calc n ^ (k + 1) = (Finset.univ : Finset (Fin (k + 1) → Fin n)).card := by simp
      _ ≤ (S.biUnion ball).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ S, (ball x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, (l * (n - 1) + 1) := by
          refine Finset.sum_le_sum fun x hxS => ?_
          rw [← hcard x hxS]
          exact card_ball_le hn (dir x) x
      _ = aNum n (k + 1) l * (l * (n - 1) + 1) := by simp [hScard]
  · obtain ⟨S, dir, hcov, hScard⟩ := exists_basic_cover hn hl hlk
    calc aNum n (k + 1) l ≤ S.card := aNum_le_of_covers hcov
      _ = n ^ k := by simpa using hScard

private lemma singleton_b_bound {n k l : ℕ} (hn : 0 < n) {S : Finset (Fin k → Fin n)}
    {dir : (Fin k → Fin n) → Finset (Fin k)} (hp : Packing1 (n := n) (k := k) l S dir) :
    S.card * l ≤ k * n ^ (k - 1) := by
  classical
  let dom : Finset ((Fin k → Fin n) × Fin k) := S.biUnion fun x => (dir x).image (x, ·)
  let cod : Finset (Fin k × (Fin k → Fin n)) :=
    Finset.univ.biUnion fun i : Fin k =>
      (Finset.univ.filter fun y : Fin k → Fin n => y i = ⟨0, hn⟩).image (i, ·)
  let f : (Fin k → Fin n) × Fin k → Fin k × (Fin k → Fin n) :=
    fun p => (p.2, Function.update p.1 p.2 ⟨0, hn⟩)
  have hmaps : ∀ p ∈ dom, f p ∈ cod := by
    rintro ⟨x, i⟩ _
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨Function.update x i ⟨0, hn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩⟩
  have hinj : Set.InjOn f (dom : Set ((Fin k → Fin n) × Fin k)) := by
    rintro ⟨x, i⟩ hx ⟨y, j⟩ hy hxy
    simp only [Finset.mem_coe, dom, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at hx hy
    obtain ⟨x', hx'S, i', hi'D, rfl, rfl⟩ := hx
    obtain ⟨y', hy'S, j', hj'D, rfl, rfl⟩ := hy
    have hij : i' = j' := congrArg Prod.fst hxy
    subst hij
    have hupd : Function.update x' i' ⟨0, hn⟩ = Function.update y' i' ⟨0, hn⟩ :=
      congrArg Prod.snd hxy
    have hxy_eq : x' = y' := by
      by_contra hne
      apply hp.2 x' hx'S y' hy'S hne
      refine Or.inr ⟨i', hi'D, y' i', ?_⟩
      ext r
      by_cases hr : r = i'
      · subst hr; simp
      · have h := congrFun hupd r
        simp [hr] at h
        simp [hr, h]
    subst hxy_eq
    rfl
  have hdom_card : dom.card = S.card * l := by
    rw [Finset.card_biUnion]
    · calc ∑ x ∈ S, ((dir x).image (x, ·)).card
          = ∑ x ∈ S, (dir x).card := by
            refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ ?_
            intro a b h; exact congrArg Prod.snd h
        _ = ∑ _x ∈ S, l := Finset.sum_congr rfl fun x hx => hp.1 x hx
        _ = S.card * l := by simp
    · intro x _ y _ hne
      refine Finset.disjoint_left.mpr fun p hpx hpy => hne ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpx
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hpy
      exact (congrArg Prod.fst heq).symm
  have hcod_card : cod.card = k * n ^ (k - 1) := by
    rw [Finset.card_biUnion]
    · calc ∑ i : Fin k, ((Finset.univ.filter fun y : Fin k → Fin n => y i = ⟨0, hn⟩).image
              (i, ·)).card
          = ∑ i : Fin k, (Finset.univ.filter fun y : Fin k → Fin n => y i = ⟨0, hn⟩).card := by
            refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ ?_
            intro a b h; exact congrArg Prod.snd h
        _ = ∑ _i : Fin k, n ^ (k - 1) := Finset.sum_congr rfl fun i _ => card_coord_eq i ⟨0, hn⟩
        _ = k * n ^ (k - 1) := by simp
    · intro i _ j _ hne
      refine Finset.disjoint_left.mpr fun p hpi hpj => hne ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpi
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hpj
      exact (congrArg Prod.fst heq).symm
  calc S.card * l = dom.card := hdom_card.symm
    _ ≤ cod.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = k * n ^ (k - 1) := hcod_card

private lemma singleton_c_bound {n k l : ℕ} (hn : 0 < n) {S : Finset (Fin k → Fin n)}
    {dir : (Fin k → Fin n) → Finset (Fin k)} (hp : Packing2 (n := n) (k := k) l S dir) :
    S.card * l.choose 2 ≤ k.choose 2 * n ^ (k - 2) := by
  classical
  let dom : Finset ((Fin k → Fin n) × Finset (Fin k)) :=
    S.biUnion fun x => ((dir x).powersetCard 2).image (x, ·)
  let cod : Finset (Finset (Fin k) × (Fin k → Fin n)) :=
    ((Finset.univ : Finset (Fin k)).powersetCard 2).biUnion fun P =>
      (Finset.univ.filter fun y : Fin k → Fin n => ∀ i ∈ P, y i = ⟨0, hn⟩).image (P, ·)
  let f : (Fin k → Fin n) × Finset (Fin k) → Finset (Fin k) × (Fin k → Fin n) :=
    fun p => (p.2, fun r => if r ∈ p.2 then ⟨0, hn⟩ else p.1 r)
  have hmaps : ∀ p ∈ dom, f p ∈ cod := by
    rintro ⟨x, P⟩ hp_mem
    simp only [dom, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at hp_mem
    obtain ⟨x', _, P', hP', rfl, rfl⟩ := hp_mem
    have hP2 : P' ∈ (Finset.univ : Finset (Fin k)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hP').2⟩
    refine Finset.mem_biUnion.mpr ⟨P', hP2, Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩
  have hinj : Set.InjOn f (dom : Set ((Fin k → Fin n) × Finset (Fin k))) := by
    rintro ⟨x, P⟩ hx ⟨y, Q⟩ hy hxy
    simp only [Finset.mem_coe, dom, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at hx hy
    obtain ⟨x', hx'S, P', hP', rfl, rfl⟩ := hx
    obtain ⟨y', hy'S, Q', hQ', rfl, rfl⟩ := hy
    have hPQ : P' = Q' := congrArg Prod.fst hxy
    subst hPQ
    have hproj : (fun r => if r ∈ P' then ⟨0, hn⟩ else x' r) =
        (fun r => if r ∈ P' then ⟨0, hn⟩ else y' r) := congrArg Prod.snd hxy
    obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP'
    obtain ⟨hQsub, _⟩ := Finset.mem_powersetCard.mp hQ'
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hPcard
    have hiP : i ∈ dir x' := hPsub (by simp)
    have hjQ : j ∈ dir y' := hQsub (by simp)
    let z : Fin k → Fin n := Function.update x' i (y' i)
    have hxz : CoversPoint dir x' z := Or.inr ⟨i, hiP, y' i, rfl⟩
    have hyz : CoversPoint dir y' z := by
      refine Or.inr ⟨j, hjQ, x' j, ?_⟩
      ext r
      by_cases hrj : r = j
      · subst hrj
        simp [z, hij.symm]
      · by_cases hri : r = i
        · subst hri
          simp [z, hrj]
        · have h := congrFun hproj r
          simp [hri, hrj] at h
          simp [z, hri, hrj, h]
    have heq : x' = y' := hp.2 x' hx'S y' hy'S z hxz hyz
    subst heq
    rfl
  have hdom_card : dom.card = S.card * l.choose 2 := by
    rw [Finset.card_biUnion]
    · calc ∑ x ∈ S, (((dir x).powersetCard 2).image (x, ·)).card
          = ∑ x ∈ S, ((dir x).powersetCard 2).card := by
            refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ ?_
            intro a b h; exact congrArg Prod.snd h
        _ = ∑ x ∈ S, (dir x).card.choose 2 := by
            refine Finset.sum_congr rfl fun x _ => Finset.card_powersetCard 2 (dir x)
        _ = ∑ _x ∈ S, l.choose 2 := Finset.sum_congr rfl fun x hx => by rw [hp.1 x hx]
        _ = S.card * l.choose 2 := by simp
    · intro x _ y _ hne
      refine Finset.disjoint_left.mpr fun p hpx hpy => hne ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpx
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hpy
      exact (congrArg Prod.fst heq).symm
  have hcod_card : cod.card = k.choose 2 * n ^ (k - 2) := by
    rw [Finset.card_biUnion]
    · calc ∑ P ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
              ((Finset.univ.filter fun y : Fin k → Fin n => ∀ i ∈ P, y i = ⟨0, hn⟩).image
                (P, ·)).card
          = ∑ P ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
              (Finset.univ.filter fun y : Fin k → Fin n => ∀ i ∈ P, y i = ⟨0, hn⟩).card := by
            refine Finset.sum_congr rfl fun P _ => Finset.card_image_of_injective _ ?_
            intro a b h; exact congrArg Prod.snd h
        _ = ∑ P ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, n ^ (k - P.card) := by
            refine Finset.sum_congr rfl fun P _ => card_coords_eq_zero P ⟨0, hn⟩
        _ = ∑ _P ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, n ^ (k - 2) := by
            refine Finset.sum_congr rfl fun P hP => by
              rw [(Finset.mem_powersetCard.mp hP).2]
        _ = k.choose 2 * n ^ (k - 2) := by simp [Finset.card_powersetCard]
    · intro P _ Q _ hne
      refine Finset.disjoint_left.mpr fun p hpP hpQ => hne ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpP
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hpQ
      exact (congrArg Prod.fst heq).symm
  calc S.card * l.choose 2 = dom.card := hdom_card.symm
    _ ≤ cod.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = k.choose 2 * n ^ (k - 2) := hcod_card

private lemma theorem3_singleton (n k l : ℕ) (hn : 0 < n) (hl : 0 < l) (hlk : l ≤ k) :
    (∃ m : ℕ, IsGreatest {m | ∃ S directions, Packing1 (n := n) (k := k) l S directions ∧
      S.card = m} m ∧ m * l ≤ k * n ^ (k - 1)) ∧
    (2 ≤ l → ∃ m : ℕ, IsGreatest {m | ∃ S directions, Packing2 (n := n) (k := k) l S directions ∧
      S.card = m} m ∧ m * l.choose 2 ≤ k.choose 2 * n ^ (k - 2)) := by
  refine ⟨⟨bNum n k l, bNum_isGreatest n k l, ?_⟩, fun _ => ⟨cNum n k l, cNum_isGreatest n k l, ?_⟩⟩
  · obtain ⟨S, dir, hp, hcard⟩ := (bNum_isGreatest n k l).1
    rw [← hcard]; exact singleton_b_bound hn hp
  · obtain ⟨S, dir, hp, hcard⟩ := (cNum_isGreatest n k l).1
    rw [← hcard]; exact singleton_c_bound hn hp

/-! ## Section 2: Theorems 4 and 5 (Existence of asymptotic limits) -/

private def splitCoord {n m k : ℕ} (hn : 0 < n) (z : Fin k → Fin (n * m)) :
    (Fin k → Fin m) × (Fin k → Fin n) :=
  (fun i => ⟨(z i).val / n, (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [mul_comm] using (z i).isLt)⟩,
   fun i => ⟨(z i).val % n, Nat.mod_lt _ hn⟩)

private def joinCoord {n m k : ℕ} (u : Fin k → Fin m) (v : Fin k → Fin n) :
    Fin k → Fin (n * m) :=
  fun i => ⟨(u i).val * n + (v i).val, by
    have hu : (u i).val + 1 ≤ m := (u i).isLt
    have hv : (v i).val < n := (v i).isLt
    calc (u i).val * n + (v i).val < (u i).val * n + n := Nat.add_lt_add_left hv _
      _ = ((u i).val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n hu
      _ = n * m := mul_comm m n⟩

private lemma splitCoord_joinCoord {n m k : ℕ} (hn : 0 < n)
    (u : Fin k → Fin m) (v : Fin k → Fin n) :
    splitCoord hn (joinCoord u v) = (u, v) := by
  ext i
  · change ((u i).val * n + (v i).val) / n = (u i).val
    rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (v i).isLt, add_zero]
  · change ((u i).val * n + (v i).val) % n = (v i).val
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (v i).isLt]

private lemma joinCoord_splitCoord {n m k : ℕ} (hn : 0 < n) (z : Fin k → Fin (n * m)) :
    joinCoord (splitCoord hn z).1 (splitCoord hn z).2 = z := by
  ext i
  change (z i).val / n * n + (z i).val % n = (z i).val
  rw [mul_comm]
  exact Nat.div_add_mod (z i).val n

private lemma joinCoord_update {n m k : ℕ} (u : Fin k → Fin m) (v : Fin k → Fin n)
    (i : Fin k) (a : Fin m) (b : Fin n) :
    joinCoord (Function.update u i a) (Function.update v i b) =
      Function.update (joinCoord u v) i ⟨a.val * n + b.val, by
        calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
          _ = (a.val + 1) * n := by ring
          _ ≤ m * n := Nat.mul_le_mul_right n a.isLt
          _ = n * m := mul_comm m n⟩ := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [joinCoord]
  · simp [joinCoord, hj]

private lemma adjust_sum_zmod {n k : ℕ} (hn : 0 < n) (v : Fin k → Fin n) (i : Fin k) (s : ZMod n) :
    ∃ b : Fin n, (∑ j : Fin k, ((Function.update v i b j).val : ZMod n)) = s := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let rest : ZMod n := ∑ j ∈ Finset.univ.erase i, ((v j).val : ZMod n)
  let b : Fin n := ⟨(s - rest).val, ZMod.val_lt _⟩
  refine ⟨b, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, ((Function.update v i b j).val : ZMod n) = rest :=
    Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hsum]
  simp only [Function.update_self]
  change ((s - rest).val : ZMod n) + rest = s
  rw [ZMod.natCast_zmod_val, sub_add_cancel]

private lemma aNum_mul_le {n m k l : ℕ} (hn : 0 < n) (hm : 0 < m) (hl : 0 < l) (hlk : l ≤ k) :
    aNum (n * m) k l ≤ n ^ (k - 1) * aNum m k l := by
  classical
  have hk : 0 < k := lt_of_lt_of_le hl hlk
  obtain ⟨S, dir, ⟨hScard, hScov⟩, hSeq⟩ := exists_covers_eq_aNum hm hl hlk
  let V0 : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun v => (∑ i : Fin k, ((v i).val : ZMod n)) = 0
  let S' : Finset (Fin k → Fin (n * m)) :=
    (S ×ˢ V0).image fun p => joinCoord p.1 p.2
  let dir' : (Fin k → Fin (n * m)) → Finset (Fin k) := fun z => dir (splitCoord hn z).1
  have hcov' : Covers (n := n * m) (k := k) l S' dir' := by
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
      have huS : u ∈ S := (Finset.mem_product.mp huv).1
      simp only [dir', splitCoord_joinCoord hn]
      exact hScard u huS
    · intro z
      let u' := (splitCoord hn z).1
      let v' := (splitCoord hn z).2
      obtain ⟨u, huS, huv⟩ := hScov u'
      have hdir_ne : (dir u).Nonempty := Finset.card_pos.mp (by rw [hScard u huS]; exact hl)
      rcases huv with heq | ⟨i, hiD, a, ha⟩
      · obtain ⟨i, hiD⟩ := hdir_ne
        obtain ⟨b, hb⟩ := adjust_sum_zmod hn v' i 0
        let v := Function.update v' i b
        refine ⟨joinCoord u v, Finset.mem_image.mpr ⟨(u, v),
          Finset.mem_product.mpr ⟨huS, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hb⟩⟩, rfl⟩,
          Or.inr ⟨i, ?_, v' i |> fun c => ⟨(u' i).val * n + c.val, by
            calc (u' i).val * n + c.val < (u' i).val * n + n := Nat.add_lt_add_left c.isLt _
              _ = ((u' i).val + 1) * n := by ring
              _ ≤ m * n := Nat.mul_le_mul_right n (u' i).isLt
              _ = n * m := mul_comm m n⟩, ?_⟩⟩
        · simpa [dir', splitCoord_joinCoord hn] using hiD
        · rw [← joinCoord_splitCoord hn z]
          change joinCoord u' v' = _
          funext j
          by_cases hj : j = i
          · subst hj; apply Fin.ext; simp [joinCoord, heq]
          · apply Fin.ext; simp [joinCoord, v, hj, heq]
      · obtain ⟨b, hb⟩ := adjust_sum_zmod hn v' i 0
        let v := Function.update v' i b
        refine ⟨joinCoord u v, Finset.mem_image.mpr ⟨(u, v),
          Finset.mem_product.mpr ⟨huS, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hb⟩⟩, rfl⟩,
          Or.inr ⟨i, ?_, ⟨a.val * n + (v' i).val, by
            calc a.val * n + (v' i).val < a.val * n + n := Nat.add_lt_add_left (v' i).isLt _
              _ = (a.val + 1) * n := by ring
              _ ≤ m * n := Nat.mul_le_mul_right n a.isLt
              _ = n * m := mul_comm m n⟩, ?_⟩⟩
        · simpa [dir', splitCoord_joinCoord hn] using hiD
        · rw [← joinCoord_splitCoord hn z]
          change joinCoord u' v' = _
          have h2 : v' = Function.update v i (v' i) := by
            ext j; by_cases hj : j = i
            · subst hj; simp
            · simp [v, hj]
          conv_lhs => rw [ha, h2]
          exact joinCoord_update u v i a (v' i)
  calc aNum (n * m) k l ≤ S'.card := aNum_le_of_covers hcov'
    _ ≤ (S ×ˢ V0).card := Finset.card_image_le
    _ = S.card * V0.card := Finset.card_product S V0
    _ = aNum m k l * n ^ (k - 1) := by rw [hSeq, card_sum_zmod_eq hn hk 0]
    _ = n ^ (k - 1) * aNum m k l := mul_comm _ _

private lemma aNum_succ_le {n k l : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hl : 0 < l) (hlk : l ≤ k) :
    aNum (n + 1) k l ≤ aNum n k l + 2 ^ k * n ^ (k - 2) := by
  classical
  obtain ⟨S, dir, ⟨hScard, hScov⟩, hSeq⟩ := exists_covers_eq_aNum hn hl hlk
  let emb : (Fin k → Fin n) → (Fin k → Fin (n + 1)) := fun x i => (x i).succ
  let S0 : Finset (Fin k → Fin (n + 1)) := S.image emb
  let zeros : (Fin k → Fin (n + 1)) → Finset (Fin k) := fun y => Finset.univ.filter fun i => y i = 0
  let S2 : Finset (Fin k → Fin (n + 1)) := Finset.univ.filter fun y => 2 ≤ (zeros y).card
  let nextIdx : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hnext_ne : ∀ i : Fin k, nextIdx i ≠ i := by
    intro i h
    have hv : (i.val + 1) % k = i.val := congrArg Fin.val h
    by_cases hlt : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv; omega
  let pickDir : Fin k → Finset (Fin k) := fun i =>
    Classical.choose (exists_finset_card_containing hlk (nextIdx i) hl)
  have hpickDir_card : ∀ i, (pickDir i).card = l := fun i =>
    (Classical.choose_spec (exists_finset_card_containing hlk (nextIdx i) hl)).1
  have hpickDir_mem : ∀ i, nextIdx i ∈ pickDir i := fun i =>
    (Classical.choose_spec (exists_finset_card_containing hlk (nextIdx i) hl)).2
  let S1 : Finset (Fin k → Fin (n + 1)) :=
    Finset.univ.biUnion fun i : Fin k =>
      Finset.univ.filter fun y : Fin k → Fin (n + 1) =>
        zeros y = {i} ∧ y (nextIdx i) = ⟨1, by omega⟩
  let S' : Finset (Fin k → Fin (n + 1)) := S0 ∪ S2 ∪ S1
  obtain ⟨D0, hD0card, _⟩ := exists_finset_card_containing hlk ⟨0, by omega⟩ hl
  let dir' : (Fin k → Fin (n + 1)) → Finset (Fin k) := fun y =>
    if h : ∃ x ∈ S, emb x = y then dir (Classical.choose h)
    else if hz : (zeros y).card = 1 then
      pickDir (Classical.choose (Finset.card_eq_one.mp hz))
    else D0
  have hdir'_card : ∀ y ∈ S', (dir' y).card = l := by
    intro y _
    dsimp only [dir']
    split_ifs with h hz
    · exact hScard _ (Classical.choose_spec h).1
    · exact hpickDir_card _
    · exact hD0card
  have hcov' : Covers (n := n + 1) (k := k) l S' dir' := by
    refine ⟨hdir'_card, fun y => ?_⟩
    by_cases h0 : (zeros y).card = 0
    · have hne0 : ∀ i, y i ≠ 0 := by
        intro i hi
        have : i ∈ zeros y := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [Finset.card_eq_zero.mp h0] at this
        exact absurd this (Finset.notMem_empty i)
      let y0 : Fin k → Fin n := fun i => (y i).pred (hne0 i)
      have hemb_y0 : emb y0 = y := by
        ext i; simp [emb, y0, Fin.succ_pred]
      obtain ⟨x, hxS, hxy⟩ := hScov y0
      have hx_mem : emb x ∈ S' :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem emb hxS))
      have hemb_inj : Function.Injective emb := by
        intro a b h; funext i; exact Fin.succ_injective n (congrFun h i)
      have hdir_x : dir' (emb x) = dir x := by
        have hex : ∃ x' ∈ S, emb x' = emb x := ⟨x, hxS, rfl⟩
        simp only [dir', dif_pos hex]
        rw [hemb_inj (Classical.choose_spec hex).2]
      refine ⟨emb x, hx_mem, ?_⟩
      rcases hxy with rfl | ⟨i, hiD, a, ha⟩
      · exact Or.inl hemb_y0.symm
      · refine Or.inr ⟨i, by rw [hdir_x]; exact hiD, a.succ, ?_⟩
        rw [← hemb_y0, ha]
        ext j
        by_cases hj : j = i
        · subst hj; simp [emb]
        · simp [emb, hj]
    · by_cases h1 : (zeros y).card = 1
      · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1
        let y' : Fin k → Fin (n + 1) := Function.update y (nextIdx i) ⟨1, by omega⟩
        have hzero_y' : zeros y' = {i} := by
          ext j
          simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hj : j = nextIdx i
          · subst hj
            have hne_i : nextIdx i ≠ i := hnext_ne i
            constructor
            · intro hzero
              simp [y'] at hzero
            · intro heq; exact absurd heq hne_i
          · have hmem : j ∈ zeros y ↔ j = i := by
              rw [hi_eq]; simp
            simpa [y', hj, zeros] using hmem
        have hy'_S1 : y' ∈ S1 :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ y', hzero_y', by simp [y']⟩⟩
        have hy'_notS0 : ¬ ∃ x ∈ S, emb x = y' := by
          rintro ⟨x, _, hx⟩
          have hi0 : y' i = 0 := by
            have : i ∈ zeros y' := by rw [hzero_y']; simp
            exact (Finset.mem_filter.mp this).2
          rw [← hx] at hi0
          exact Fin.succ_ne_zero (x i) hi0
        have hdir_y' : dir' y' = pickDir i := by
          have hz1 : (zeros y').card = 1 := by rw [hzero_y']; simp
          simp only [dir', dif_neg hy'_notS0, dif_pos hz1]
          have hch : zeros y' = {Classical.choose (Finset.card_eq_one.mp hz1)} :=
            Classical.choose_spec (Finset.card_eq_one.mp hz1)
          have heq_i : Classical.choose (Finset.card_eq_one.mp hz1) = i :=
            Finset.singleton_injective (hch.symm.trans hzero_y')
          rw [heq_i]
        refine ⟨y', Finset.mem_union_right _ hy'_S1,
          Or.inr ⟨nextIdx i, by rw [hdir_y']; exact hpickDir_mem i, y (nextIdx i), ?_⟩⟩
        ext j
        by_cases hj : j = nextIdx i
        · subst hj; simp
        · simp [y', hj]
      · have hge2 : 2 ≤ (zeros y).card := by omega
        exact ⟨y, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge2⟩)), Or.inl rfl⟩
  have hS2_card : S2.card ≤ (2 ^ k - k) * n ^ (k - 2) := by
    let P2 := (Finset.univ : Finset (Fin k)).powerset.filter fun Z => 2 ≤ Z.card
    have hsub : S2 ⊆ P2.biUnion fun Z =>
        Finset.univ.filter fun y : Fin k → Fin (n + 1) => zeros y = Z := by
      intro y hy
      exact Finset.mem_biUnion.mpr ⟨zeros y,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          (Finset.mem_filter.mp hy).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩⟩
    have hfiber : ∀ Z : Finset (Fin k),
        (Finset.univ.filter fun y : Fin k → Fin (n + 1) => zeros y = Z).card =
          n ^ (k - Z.card) := by
      intro Z
      let e : {y : Fin k → Fin (n + 1) // zeros y = Z} ≃ ({j : Fin k // j ∉ Z} → Fin n) :=
        { toFun := fun y j => (y.1 j.1).pred (by
            intro h0
            apply j.2
            have hmem : j.1 ∈ zeros y.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, h0⟩
            rwa [y.2] at hmem)
          invFun := fun f =>
            ⟨fun j => if h : j ∈ Z then 0 else (f ⟨j, h⟩).succ, by
              ext j
              simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hj : j ∈ Z
              · simp [hj]
              · simp [hj, Fin.succ_ne_zero]⟩
          left_inv := by
            rintro ⟨y, hy⟩
            ext j
            by_cases hj : j ∈ Z
            · simp only [hj, ↓reduceDIte]
              have : j ∈ zeros y := by rw [hy]; exact hj
              exact congrArg Fin.val (Finset.mem_filter.mp this).2.symm
            · simp [hj, Fin.succ_pred]
          right_inv := by
            intro f
            ext ⟨j, hj⟩
            simp [hj, Fin.pred_succ] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      have hc : Fintype.card {j : Fin k // j ∉ Z} = k - Z.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      rw [hc]
    have hP2_card : P2.card ≤ 2 ^ k - k := by
      let P1 := (Finset.univ : Finset (Fin k)).powersetCard 1
      have hdisj : Disjoint P2 P1 := Finset.disjoint_left.mpr fun Z hZ2 hZ1 => by
        have h2 := (Finset.mem_filter.mp hZ2).2
        have h1 := (Finset.mem_powersetCard.mp hZ1).2
        omega
      have hsub_all : P2 ∪ P1 ⊆ (Finset.univ : Finset (Fin k)).powerset :=
        Finset.union_subset (Finset.filter_subset _ _)
          (fun Z hZ => Finset.mem_powerset.mpr (Finset.subset_univ Z))
      have hsum : P2.card + P1.card ≤ 2 ^ k := by
        calc P2.card + P1.card = (P2 ∪ P1).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (Finset.univ : Finset (Fin k)).powerset.card := Finset.card_le_card hsub_all
          _ = 2 ^ k := by simp
      have hP1 : P1.card = k := by simp [P1, Finset.card_powersetCard]
      omega
    calc S2.card ≤ (P2.biUnion fun Z =>
            Finset.univ.filter fun y : Fin k → Fin (n + 1) => zeros y = Z).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ Z ∈ P2, (Finset.univ.filter fun y : Fin k → Fin (n + 1) => zeros y = Z).card :=
          Finset.card_biUnion_le
      _ = ∑ Z ∈ P2, n ^ (k - Z.card) := Finset.sum_congr rfl fun Z _ => hfiber Z
      _ ≤ ∑ _Z ∈ P2, n ^ (k - 2) := by
          refine Finset.sum_le_sum fun Z hZ => ?_
          exact Nat.pow_le_pow_right hn (by have := (Finset.mem_filter.mp hZ).2; omega)
      _ = P2.card * n ^ (k - 2) := by simp
      _ ≤ (2 ^ k - k) * n ^ (k - 2) := Nat.mul_le_mul_right _ hP2_card
  have hS1_card : S1.card ≤ k * n ^ (k - 2) := by
    calc S1.card
        ≤ ∑ i : Fin k, (Finset.univ.filter fun y : Fin k → Fin (n + 1) =>
            zeros y = {i} ∧ y (nextIdx i) = ⟨1, by omega⟩).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, n ^ (k - 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          let e : {y : Fin k → Fin (n + 1) // zeros y = {i} ∧ y (nextIdx i) = ⟨1, by omega⟩} →
              ({j : Fin k // j ≠ i ∧ j ≠ nextIdx i} → Fin n) :=
            fun y j => (y.1 j.1).pred (by
              intro h0
              have hjmem : j.1 ∈ zeros y.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
              rw [y.2.1, Finset.mem_singleton] at hjmem
              exact j.2.1 hjmem)
          have he_inj : Function.Injective e := by
            rintro ⟨y1, hy1z, hy1n⟩ ⟨y2, hy2z, hy2n⟩ h
            ext j
            by_cases hji : j = i
            · subst hji
              have h1 : y1 j = 0 := (Finset.mem_filter.mp (show j ∈ zeros y1 by rw [hy1z]; simp)).2
              have h2 : y2 j = 0 := (Finset.mem_filter.mp (show j ∈ zeros y2 by rw [hy2z]; simp)).2
              exact congrArg Fin.val (h1.trans h2.symm)
            · by_cases hjn : j = nextIdx i
              · subst hjn; exact congrArg Fin.val (hy1n.trans hy2n.symm)
              · have := congrFun h ⟨j, hji, hjn⟩
                have h1 := congrArg Fin.succ this
                simp only [e, Fin.succ_pred] at h1
                exact congrArg Fin.val h1
          have hcard_dom := Fintype.card_le_of_injective e he_inj
          rw [Fintype.card_subtype] at hcard_dom
          calc _ ≤ Fintype.card ({j : Fin k // j ≠ i ∧ j ≠ nextIdx i} → Fin n) := hcard_dom
            _ = n ^ Fintype.card {j : Fin k // j ≠ i ∧ j ≠ nextIdx i} := by
                rw [Fintype.card_fun, Fintype.card_fin]
            _ = n ^ (k - 2) := by
                congr 1
                have hpair : ({i, nextIdx i} : Finset (Fin k)).card = 2 :=
                  Finset.card_pair (hnext_ne i).symm
                have hc : Fintype.card {j : Fin k // j ≠ i ∧ j ≠ nextIdx i} =
                    Fintype.card {j : Fin k // j ∉ ({i, nextIdx i} : Finset (Fin k))} := by
                  refine Fintype.card_congr (Equiv.subtypeEquivRight fun j => ?_)
                  simp
                rw [hc, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hpair]
      _ = k * n ^ (k - 2) := by simp
  have hk_le : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  calc aNum (n + 1) k l ≤ S'.card := aNum_le_of_covers hcov'
    _ ≤ (S0 ∪ S2).card + S1.card := Finset.card_union_le _ _
    _ ≤ S0.card + S2.card + S1.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ aNum n k l + (2 ^ k - k) * n ^ (k - 2) + k * n ^ (k - 2) := by
        have hS0 : S0.card ≤ aNum n k l := by
          calc S0.card ≤ S.card := Finset.card_image_le
            _ = aNum n k l := hSeq
        omega
    _ = aNum n k l + 2 ^ k * n ^ (k - 2) := by
        rw [add_assoc, ← add_mul, Nat.sub_add_cancel hk_le]

private lemma aNum_ratio_step {n k l : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hl : 0 < l) (hlk : l ≤ k) :
    (aNum (n + 1) k l : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (k - 1) ≤
      (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1) + (2 ^ k : ℝ) / (n : ℝ) := by
  have hstep : (aNum (n + 1) k l : ℝ) ≤ (aNum n k l : ℝ) + (2 ^ k : ℝ) * (n : ℝ) ^ (k - 2) := by
    exact_mod_cast aNum_succ_le hn hk hl hlk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_le : (n : ℝ) ^ (k - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (k - 1) := by
    gcongr; norm_cast; omega
  have hpow_split : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 2) * (n : ℝ) := by
    rw [← pow_succ]; congr 1; omega
  calc (aNum (n + 1) k l : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (k - 1)
      ≤ ((aNum n k l : ℝ) + (2 ^ k : ℝ) * (n : ℝ) ^ (k - 2)) / (n : ℝ) ^ (k - 1) := by
        refine (div_le_div_of_nonneg_right hstep (by positivity)).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ = (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1) +
        (2 ^ k : ℝ) * (n : ℝ) ^ (k - 2) / ((n : ℝ) ^ (k - 2) * (n : ℝ)) := by
        rw [add_div, hpow_split]
    _ = (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1) + (2 ^ k : ℝ) / (n : ℝ) := by
        congr 1
        have hne : (n : ℝ) ^ (k - 2) ≠ 0 := by positivity
        field_simp [hne]

private lemma aNum_ratio_add_le {n r k l : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hl : 0 < l) (hlk : l ≤ k) :
    (aNum (n + r) k l : ℝ) / ((n + r : ℕ) : ℝ) ^ (k - 1) ≤
      (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1) + (r : ℝ) * (2 ^ k : ℝ) / (n : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := aNum_ratio_step (n := n + r) (by omega) hk hl hlk
    have hmono : (2 ^ k : ℝ) / ((n + r : ℕ) : ℝ) ≤ (2 ^ k : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn) (by exact_mod_cast Nat.le_add_right n r)
    calc (aNum (n + (r + 1)) k l : ℝ) / ((n + (r + 1) : ℕ) : ℝ) ^ (k - 1)
        = (aNum ((n + r) + 1) k l : ℝ) / (((n + r) + 1 : ℕ) : ℝ) ^ (k - 1) := by ring_nf
      _ ≤ (aNum (n + r) k l : ℝ) / ((n + r : ℕ) : ℝ) ^ (k - 1) + (2 ^ k : ℝ) / ((n + r : ℕ) : ℝ) :=
          hstep
      _ ≤ ((aNum n k l : ℝ) / (n : ℝ) ^ (k - 1) + (r : ℝ) * (2 ^ k : ℝ) / (n : ℝ)) +
          (2 ^ k : ℝ) / (n : ℝ) := add_le_add ih hmono
      _ = (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1) + ((r + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) / (n : ℝ) := by
          push_cast; ring

private lemma aNum_ratio_bounds {n k l : ℕ} (hn : 0 < n) (hl : 0 < l) (hlk : l ≤ k) :
    1 / (l : ℝ) ≤ (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1) ∧
      (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  cases k with
  | zero => omega
  | succ k' =>
    obtain ⟨m, hleast, hlo, hhi⟩ := theorem2_spherePacking n k' l hn hl hlk
    have hmeq : m = aNum n (k' + 1) l := hleast.unique (aNum_isLeast hn hl hlk)
    subst hmeq
    constructor
    · have hlo_r : (n : ℝ) ^ (k' + 1) ≤ (aNum n (k' + 1) l : ℝ) * ((l : ℝ) * (n : ℝ)) := by
        have h1 : l * (n - 1) + 1 ≤ l * n := by
          have hmul : l * (n - 1) + l = l * n := by
            calc l * (n - 1) + l = l * (n - 1 + 1) := by ring
              _ = l * n := by rw [Nat.sub_add_cancel hn]
          omega
        exact_mod_cast hlo.trans (Nat.mul_le_mul_left _ h1)
      rw [div_le_div_iff₀ hl_pos (by positivity)]
      simp only [Nat.add_sub_cancel, one_mul]
      rw [pow_succ] at hlo_r
      nlinarith
    · rw [Nat.add_sub_cancel, div_le_one (by positivity)]
      exact_mod_cast hhi

private lemma exists_tendsto_aNum (k l : ℕ) (hl : 0 < l) (hlk : l ≤ k) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 a) := by
  by_cases hk1 : k = 1
  · subst hk1
    have hl1 : l = 1 := by omega
    subst hl1
    refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hb := aNum_ratio_bounds hn (by omega : 0 < 1) (le_refl 1)
    simp only [Nat.cast_one, div_one, tsub_self, pow_zero] at hb ⊢
    linarith
  · have hk2 : 2 ≤ k := by omega
    let f : ℕ → ℝ := fun n => (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1)
    let S_vals : Set ℝ := {x | ∃ m : ℕ, 0 < m ∧ f m = x}
    have hS_ne : S_vals.Nonempty := ⟨f 1, 1, by omega, rfl⟩
    have hS_bdd : BddBelow S_vals := ⟨0, by rintro _ ⟨m, hm, rfl⟩; positivity⟩
    let L : ℝ := sInf S_vals
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨_, ⟨m, hm, rfl⟩, hm_lt⟩ := Real.lt_sInf_add_pos hS_ne (half_pos hε)
    have hq0_exists : ∃ q0 : ℕ, 0 < q0 ∧ (2 ^ k : ℝ) / (q0 : ℝ) < ε / 2 := by
      obtain ⟨q0, hq0⟩ := exists_nat_gt ((2 ^ k : ℝ) / (ε / 2))
      have hq0_pos : 0 < q0 := by
        have : (0 : ℝ) < (q0 : ℝ) := lt_trans (by positivity) hq0
        exact Nat.cast_pos.mp this
      refine ⟨q0, hq0_pos, ?_⟩
      have hpos : (0 : ℝ) < (q0 : ℝ) := Nat.cast_pos.mpr hq0_pos
      have := (div_lt_iff₀ (half_pos hε)).mp hq0
      exact (div_lt_iff₀ hpos).mpr (by linarith)
    obtain ⟨q0, hq0, hq0_lt⟩ := hq0_exists
    refine ⟨q0 * m, fun N hN => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hq0 hm) hN
    have hlo : L ≤ f N := csInf_le hS_bdd ⟨N, hN_pos, rfl⟩
    let q : ℕ := N / m
    let r : ℕ := N % m
    have hq_ge : q0 ≤ q := (Nat.le_div_iff_mul_le hm).mpr hN
    have hq_pos : 0 < q := lt_of_lt_of_le hq0 hq_ge
    have hr_lt : r < m := Nat.mod_lt N hm
    have hNeq : N = q * m + r := by rw [mul_comm]; exact (Nat.div_add_mod N m).symm
    have hmul : f (q * m) ≤ f m := by
      have h1 : (aNum (q * m) k l : ℝ) ≤ (q : ℝ) ^ (k - 1) * (aNum m k l : ℝ) := by
        exact_mod_cast aNum_mul_le hq_pos hm hl hlk
      dsimp only [f]
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [Nat.cast_mul, mul_pow]
      calc (aNum (q * m) k l : ℝ) / ((q : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1))
          ≤ ((q : ℝ) ^ (k - 1) * (aNum m k l : ℝ)) / ((q : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = (aNum m k l : ℝ) / (m : ℝ) ^ (k - 1) := by
            have hne : (q : ℝ) ^ (k - 1) ≠ 0 := by positivity
            field_simp [hne]
    have hadd : f N ≤ f (q * m) + (r : ℝ) * (2 ^ k : ℝ) / ((q * m : ℕ) : ℝ) := by
      rw [hNeq]
      exact aNum_ratio_add_le (Nat.mul_pos hq_pos hm) hk2 hl hlk
    have hrem : (r : ℝ) * (2 ^ k : ℝ) / ((q * m : ℕ) : ℝ) < ε / 2 := by
      have h1 : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hr_lt
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      calc (r : ℝ) * (2 ^ k : ℝ) / ((q * m : ℕ) : ℝ)
          ≤ (m : ℝ) * (2 ^ k : ℝ) / ((q : ℝ) * (m : ℝ)) := by
            rw [Nat.cast_mul]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
              (by positivity)
        _ = (2 ^ k : ℝ) / (q : ℝ) := by field_simp [ne_of_gt hm_r]
        _ ≤ (2 ^ k : ℝ) / (q0 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hq0) (by exact_mod_cast hq_ge)
        _ < ε / 2 := hq0_lt
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

private lemma bNum_mul_ge {n m k l : ℕ} (hn : 0 < n) (hm : 0 < m) (hl : 0 < l) (hlk : l ≤ k) :
    n ^ (k - 1) * bNum m k l ≤ bNum (n * m) k l := by
  classical
  have hk : 0 < k := lt_of_lt_of_le hl hlk
  obtain ⟨S, dir, ⟨hScard, hSpk⟩, hSeq⟩ := (bNum_isGreatest m k l).1
  let V0 : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun v => (∑ i : Fin k, ((v i).val : ZMod n)) = 0
  let S' : Finset (Fin k → Fin (n * m)) :=
    (S ×ˢ V0).image fun p => joinCoord p.1 p.2
  let dir' : (Fin k → Fin (n * m)) → Finset (Fin k) := fun z => dir (splitCoord hn z).1
  have hpk' : Packing1 (n := n * m) (k := k) l S' dir' := by
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
      simp only [dir', splitCoord_joinCoord hn]
      exact hScard u (Finset.mem_product.mp huv).1
    · intro z1 hz1 z2 hz2 hne hcov
      obtain ⟨⟨u1, v1⟩, huv1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨⟨u2, v2⟩, huv2, rfl⟩ := Finset.mem_image.mp hz2
      obtain ⟨hu1S, hv1⟩ := Finset.mem_product.mp huv1
      obtain ⟨hu2S, hv2⟩ := Finset.mem_product.mp huv2
      have hsum1 : (∑ i : Fin k, ((v1 i).val : ZMod n)) = 0 := (Finset.mem_filter.mp hv1).2
      have hsum2 : (∑ i : Fin k, ((v2 i).val : ZMod n)) = 0 := (Finset.mem_filter.mp hv2).2
      simp only [CoversPoint, dir', splitCoord_joinCoord hn] at hcov
      rcases hcov with heq | ⟨i, hiD, a, ha⟩
      · exact hne heq.symm
      · have hsplit := congrArg (splitCoord hn) ha
        rw [splitCoord_joinCoord hn] at hsplit
        have hu_upd : u2 = Function.update u1 i ⟨a.val / n,
            (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [mul_comm] using a.isLt)⟩ := by
          funext j
          by_cases hj : j = i
          · subst hj
            apply Fin.ext
            simp only [Function.update_self]
            have hfj := congrArg Fin.val (congrFun ha j)
            simp only [joinCoord, Function.update_self] at hfj
            have hdiv := congrArg (· / n) hfj
            simp only [mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt (v2 j).isLt, add_zero] at hdiv
            exact hdiv
          · apply Fin.ext
            simp only [Function.update_of_ne hj]
            have hfj := congrArg Fin.val (congrFun ha j)
            simp only [joinCoord, Function.update_of_ne hj] at hfj
            have hdiv := congrArg (· / n) hfj
            simp only [mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt (v1 j).isLt,
              Nat.div_eq_of_lt (v2 j).isLt, add_zero] at hdiv
            exact hdiv
        have hv_upd : ∀ j, j ≠ i → v2 j = v1 j := by
          intro j hj
          have hfj := congrArg Fin.val (congrFun ha j)
          simp only [joinCoord, Function.update_of_ne hj] at hfj
          have hmod := congrArg (· % n) hfj
          simp only [mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt (v1 j).isLt,
            Nat.mod_eq_of_lt (v2 j).isLt] at hmod
          exact Fin.ext hmod
        by_cases hu_eq : u1 = u2
        · have hv_eq_i : v2 i = v1 i := by
            have : NeZero n := ⟨Nat.ne_of_gt hn⟩
            have hd : ∑ j : Fin k, ((v2 j).val : ZMod n) = ∑ j : Fin k, ((v1 j).val : ZMod n) :=
              by rw [hsum1, hsum2]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hd
            have hrest : ∑ j ∈ Finset.univ.erase i, ((v2 j).val : ZMod n) =
                ∑ j ∈ Finset.univ.erase i, ((v1 j).val : ZMod n) :=
              Finset.sum_congr rfl fun j hj => by rw [hv_upd j (Finset.mem_erase.mp hj).1]
            rw [hrest] at hd
            have hzi : ((v2 i).val : ZMod n) = ((v1 i).val : ZMod n) := add_right_cancel hd
            have hval := congrArg ZMod.val hzi
            rw [ZMod.val_natCast_of_lt (v2 i).isLt, ZMod.val_natCast_of_lt (v1 i).isLt] at hval
            exact Fin.ext hval
          have hv_eq : v2 = v1 := by
            ext j; by_cases hj : j = i
            · subst hj; exact congrArg Fin.val hv_eq_i
            · exact congrArg Fin.val (hv_upd j hj)
          exact hne (by rw [hu_eq, hv_eq])
        · exact hSpk u1 hu1S u2 hu2S hu_eq (Or.inr ⟨i, hiD, _, hu_upd⟩)
  have hjoin_inj : Function.Injective (fun p : (Fin k → Fin m) × (Fin k → Fin n) =>
      joinCoord p.1 p.2) := by
    rintro ⟨u1, v1⟩ ⟨u2, v2⟩ h
    have := congrArg (splitCoord hn) h
    rwa [splitCoord_joinCoord hn, splitCoord_joinCoord hn] at this
  calc n ^ (k - 1) * bNum m k l = S.card * V0.card := by
        rw [hSeq, card_sum_zmod_eq hn hk 0, mul_comm]
    _ = (S ×ˢ V0).card := (Finset.card_product S V0).symm
    _ = S'.card := (Finset.card_image_of_injective _ hjoin_inj).symm
    _ ≤ bNum (n * m) k l := le_bNum_of_packing1 hpk'

private lemma bNum_mono {n n' k l : ℕ} (hnn' : n ≤ n') :
    bNum n k l ≤ bNum n' k l := by
  classical
  obtain ⟨S, dir, ⟨hScard, hSpk⟩, hSeq⟩ := (bNum_isGreatest n k l).1
  let emb : (Fin k → Fin n) → (Fin k → Fin n') := fun x i => Fin.castLE hnn' (x i)
  have hemb_inj : Function.Injective emb := by
    intro a b h; funext i; exact Fin.ext (by simpa [emb] using congrArg Fin.val (congrFun h i))
  let dir' : (Fin k → Fin n') → Finset (Fin k) := fun y =>
    if h : ∃ x ∈ S, emb x = y then dir (Classical.choose h) else ∅
  have hdir_eq : ∀ x ∈ S, dir' (emb x) = dir x := by
    intro x hx
    have hex : ∃ x' ∈ S, emb x' = emb x := ⟨x, hx, rfl⟩
    simp only [dir', dif_pos hex]
    rw [hemb_inj (Classical.choose_spec hex).2]
  have hpk' : Packing1 (n := n') (k := k) l (S.image emb) dir' := by
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
      rw [hdir_eq x hxS]; exact hSpk |> fun _ => hScard x hxS
    · intro y1 hy1 y2 hy2 hne hcov
      obtain ⟨x1, hx1S, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨x2, hx2S, rfl⟩ := Finset.mem_image.mp hy2
      have hne' : x1 ≠ x2 := fun h => hne (congrArg emb h)
      rw [CoversPoint, hdir_eq x1 hx1S] at hcov
      rcases hcov with heq | ⟨i, hiD, a, ha⟩
      · exact hne heq.symm
      · apply hSpk x1 hx1S x2 hx2S hne'
        refine Or.inr ⟨i, hiD, x2 i, ?_⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · have h := congrFun ha j
          simp [hj, emb] at h
          simp [hj, Fin.val_eq_of_eq (congrArg Fin.val h |> Fin.ext)]
  calc bNum n k l = S.card := hSeq.symm
    _ = (S.image emb).card := (Finset.card_image_of_injective S hemb_inj).symm
    _ ≤ bNum n' k l := le_bNum_of_packing1 hpk'

private lemma cNum_mono {n n' k l : ℕ} (hnn' : n ≤ n') :
    cNum n k l ≤ cNum n' k l := by
  classical
  obtain ⟨S, dir, ⟨hScard, hSpk⟩, hSeq⟩ := (cNum_isGreatest n k l).1
  let emb : (Fin k → Fin n) → (Fin k → Fin n') := fun x i => Fin.castLE hnn' (x i)
  have hemb_inj : Function.Injective emb := by
    intro a b h; funext i; exact Fin.ext (by simpa [emb] using congrArg Fin.val (congrFun h i))
  let dir' : (Fin k → Fin n') → Finset (Fin k) := fun y =>
    if h : ∃ x ∈ S, emb x = y then dir (Classical.choose h) else ∅
  have hdir_eq : ∀ x ∈ S, dir' (emb x) = dir x := by
    intro x hx
    have hex : ∃ x' ∈ S, emb x' = emb x := ⟨x, hx, rfl⟩
    simp only [dir', dif_pos hex]
    rw [hemb_inj (Classical.choose_spec hex).2]
  have hpk' : Packing2 (n := n') (k := k) l (S.image emb) dir' := by
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
      rw [hdir_eq x hxS]; exact hScard x hxS
    · intro y1 hy1 y2 hy2 z hz1 hz2
      obtain ⟨x1, hx1S, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨x2, hx2S, rfl⟩ := Finset.mem_image.mp hy2
      rw [CoversPoint, hdir_eq x1 hx1S] at hz1
      rw [CoversPoint, hdir_eq x2 hx2S] at hz2
      by_cases h1 : x1 = x2
      · rw [h1]
      · exfalso
        rcases hz1 with heq1 | ⟨i1, hi1D, a1, ha1⟩
        · rcases hz2 with heq2 | ⟨i2, hi2D, a2, ha2⟩
          · exact h1 (hemb_inj (heq1.symm.trans heq2))
          · exact h1 (hSpk x1 hx1S x2 hx2S x1 (Or.inl rfl)
              (Or.inr ⟨i2, hi2D, x1 i2, by
                ext j; by_cases hj : j = i2
                · subst hj; simp
                · have h := congrFun (heq1.symm.trans ha2) j
                  simp [hj, emb] at h; simp [hj, h]⟩))
        · rcases hz2 with heq2 | ⟨i2, hi2D, a2, ha2⟩
          · exact h1 (hSpk x1 hx1S x2 hx2S x2
              (Or.inr ⟨i1, hi1D, x2 i1, by
                ext j; by_cases hj : j = i1
                · subst hj; simp
                · have h := congrFun (heq2.symm.trans ha1) j
                  simp [hj, emb] at h; simp [hj, h]⟩) (Or.inl rfl))
          · by_cases h12 : i1 = i2
            · subst h12
              exact h1 (hSpk x1 hx1S x2 hx2S x2
                (Or.inr ⟨i1, hi1D, x2 i1, by
                  ext j; by_cases hj : j = i1
                  · subst hj; simp
                  · have h := congrFun (ha1.symm.trans ha2) j
                    simp [hj, emb] at h; simp [hj, h]⟩)
                (Or.inl rfl))
            · let z0 : Fin k → Fin n := Function.update x1 i1 (x2 i1)
              have hz01 : CoversPoint dir x1 z0 := Or.inr ⟨i1, hi1D, x2 i1, rfl⟩
              have hz02 : CoversPoint dir x2 z0 := by
                refine Or.inr ⟨i2, hi2D, x1 i2, ?_⟩
                ext j
                by_cases hj2 : j = i2
                · subst hj2; simp [z0, Ne.symm h12]
                · by_cases hj1 : j = i1
                  · subst hj1; simp [z0, hj2]
                  · have h := congrFun (ha1.symm.trans ha2) j
                    simp [hj1, hj2, emb] at h; simp [z0, hj1, hj2, h]
              exact h1 (hSpk x1 hx1S x2 hx2S z0 hz01 hz02)
  calc cNum n k l = S.card := hSeq.symm
    _ = (S.image emb).card := (Finset.card_image_of_injective S hemb_inj).symm
    _ ≤ cNum n' k l := le_cNum_of_packing2 hpk'

private lemma bNum_ratio_le {n k l : ℕ} (hn : 0 < n) (hl : 0 < l) :
    (bNum n k l : ℝ) / (n : ℝ) ^ (k - 1) ≤ (k : ℝ) / (l : ℝ) := by
  obtain ⟨S, dir, hp, hcard⟩ := (bNum_isGreatest n k l).1
  have hbd : (bNum n k l : ℝ) * (l : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ (k - 1) := by
    rw [← hcard]; exact_mod_cast singleton_b_bound hn hp
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ (by positivity) hl_pos]
  exact hbd

private lemma cNum_ratio_le {n k l : ℕ} (hn : 0 < n) (hl : 2 ≤ l) :
    (cNum n k l : ℝ) / (n : ℝ) ^ (k - 2) ≤ (k.choose 2 : ℝ) / (l.choose 2 : ℝ) := by
  obtain ⟨S, dir, hp, hcard⟩ := (cNum_isGreatest n k l).1
  have hbd : (cNum n k l : ℝ) * (l.choose 2 : ℝ) ≤ (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 2) := by
    rw [← hcard]; exact_mod_cast singleton_c_bound hn hp
  have hch_pos : (0 : ℝ) < (l.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hl)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ (by positivity) hch_pos]
  exact hbd

private lemma exists_pow_ratio_gt (d : ℕ) (M : ℕ) (hM : 0 < M) {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hLε : ε / 2 < L) :
    ∃ q0 : ℕ, 0 < q0 ∧ ∀ q : ℕ, q0 ≤ q →
      L - ε < (((M * q + 1 : ℕ) : ℝ) / ((M * (q + 1) + 1 : ℕ) : ℝ)) ^ d * (L - ε / 2) := by
  have htend : Tendsto (fun q : ℕ =>
      (((M * q + 1 : ℕ) : ℝ) / ((M * (q + 1) + 1 : ℕ) : ℝ)) ^ d * (L - ε / 2))
      atTop (𝓝 (L - ε / 2)) := by
    have hfrac : Tendsto (fun q : ℕ =>
        ((M * q + 1 : ℕ) : ℝ) / ((M * (q + 1) + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun q : ℕ =>
          (1 : ℝ) - (M : ℝ) / ((M : ℝ) * ((q : ℝ) + 1) + 1)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        refine tendsto_const_nhds.div_atTop ?_
        refine Filter.tendsto_atTop_add_const_right _ 1 ?_
        exact Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hM)
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr fun q => ?_
      have hne : (M : ℝ) * ((q : ℝ) + 1) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    simpa using (hfrac.pow d).mul_const (L - ε / 2)
  have hev := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε)
  obtain ⟨q0, hq0⟩ := hev
  refine ⟨q0 + 1, by omega, fun q hq => ?_⟩
  have h := hq0 q (by omega)
  rw [Real.dist_eq, abs_lt] at h
  linarith

private lemma exists_tendsto_bNum (k l : ℕ) (hl : 0 < l) (hlk : l ≤ k) :
    ∃ b : ℝ, Tendsto (fun n : ℕ => (bNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 b) := by
  let f : ℕ → ℝ := fun n => (bNum n k l : ℝ) / (n : ℝ) ^ (k - 1)
  let S_vals : Set ℝ := {x | ∃ m : ℕ, 0 < m ∧ f m = x}
  have hS_ne : S_vals.Nonempty := ⟨f 1, 1, by omega, rfl⟩
  have hS_bdd : BddAbove S_vals := ⟨(k : ℝ) / (l : ℝ), by
    rintro _ ⟨m, hm, rfl⟩; exact bNum_ratio_le hm hl⟩
  let L : ℝ := sSup S_vals
  have hL_ge : 1 ≤ L := by
    have hk : 0 < k := lt_of_lt_of_le hl hlk
    obtain ⟨D, hDcard, _⟩ := exists_finset_card_containing hlk ⟨0, hk⟩ hl
    let S1 : Finset (Fin k → Fin 1) := Finset.univ
    have hp : Packing1 (n := 1) (k := k) l S1 (fun _ => D) :=
      ⟨fun _ _ => hDcard, fun x _ y _ hne =>
        absurd (Subsingleton.elim x y) hne⟩
    have hf1 : (1 : ℝ) ≤ f 1 := by
      have : 1 ≤ bNum 1 k l := by
        simpa [S1] using le_bNum_of_packing1 hp
      dsimp only [f]
      simp only [Nat.cast_one, one_pow, div_one]
      exact_mod_cast this
    exact hf1.trans (le_csSup hS_bdd ⟨1, by omega, rfl⟩)
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  let ε' := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hLε : ε' / 2 < L := by linarith [min_le_right ε 1]
  obtain ⟨_, ⟨m, hm, rfl⟩, hm_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : L - ε' / 2 < sSup S_vals)
  obtain ⟨q0, hq0, hpow⟩ := exists_pow_ratio_gt (k - 1) 1 one_pos (by linarith) hε'_pos hLε
  refine ⟨(q0 + 1) * m, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.mul_pos (by omega) hm) hN
  have hhi : f N ≤ L := le_csSup hS_bdd ⟨N, hN_pos, rfl⟩
  let q : ℕ := N / m
  have hq_ge : q0 + 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr hN
  have hq_pos : 0 < q := by omega
  have hlo_n : q * m ≤ N := Nat.div_mul_le_self N m
  have hhi_n : N ≤ (q + 1) * m := by
    have := Nat.lt_mul_div_succ N hm
    rw [mul_comm] at this
    exact le_of_lt this
  have hmul : f m ≤ f (q * m) := by
    have h1 : (q : ℝ) ^ (k - 1) * (bNum m k l : ℝ) ≤ (bNum (q * m) k l : ℝ) := by
      exact_mod_cast bNum_mul_ge hq_pos hm hl hlk
    dsimp only [f]
    have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [Nat.cast_mul, mul_pow]
    calc (bNum m k l : ℝ) / (m : ℝ) ^ (k - 1)
        = ((q : ℝ) ^ (k - 1) * (bNum m k l : ℝ)) / ((q : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1)) := by
          have hne : (q : ℝ) ^ (k - 1) ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ (bNum (q * m) k l : ℝ) / ((q : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
  have hstep : (((q : ℝ) / ((q + 1 : ℕ) : ℝ)) ^ (k - 1)) * f (q * m) ≤ f N := by
    dsimp only [f]
    have hbm : (bNum (q * m) k l : ℝ) ≤ (bNum N k l : ℝ) := by
      exact_mod_cast bNum_mono hlo_n
    have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hN_le : (N : ℝ) ^ (k - 1) ≤ (((q + 1) * m : ℕ) : ℝ) ^ (k - 1) := by
      gcongr
    calc ((q : ℝ) / ((q + 1 : ℕ) : ℝ)) ^ (k - 1) *
          ((bNum (q * m) k l : ℝ) / ((q * m : ℕ) : ℝ) ^ (k - 1))
        = (bNum (q * m) k l : ℝ) / (((q + 1) * m : ℕ) : ℝ) ^ (k - 1) := by
          push_cast; rw [div_pow, mul_pow, mul_pow]
          have hne1 : (q : ℝ) ^ (k - 1) ≠ 0 := by positivity
          have hne2 : (m : ℝ) ^ (k - 1) ≠ 0 := by positivity
          have hne3 : ((q : ℝ) + 1) ^ (k - 1) ≠ 0 := by positivity
          field_simp [hne1, hne2, hne3]
      _ ≤ (bNum N k l : ℝ) / (N : ℝ) ^ (k - 1) := by
          refine (div_le_div_of_nonneg_right hbm (by positivity)).trans ?_
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hN_le
  have hlow : L - ε' < f N := by
    have hq_alt := hpow (q - 1) (by omega)
    have hrat_eq : ((1 * (q - 1) + 1 : ℕ) : ℝ) / ((1 * ((q - 1) + 1) + 1 : ℕ) : ℝ) =
        (q : ℝ) / ((q + 1 : ℕ) : ℝ) := by
      rw [show 1 * (q - 1) + 1 = q by omega, show 1 * ((q - 1) + 1) + 1 = q + 1 by omega]
    rw [hrat_eq] at hq_alt
    calc L - ε' < ((q : ℝ) / ((q + 1 : ℕ) : ℝ)) ^ (k - 1) * (L - ε' / 2) := hq_alt
      _ ≤ ((q : ℝ) / ((q + 1 : ℕ) : ℝ)) ^ (k - 1) * f (q * m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ f N := hstep
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  constructor <;> linarith

private lemma mds_code {m k : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hcop : Nat.Coprime m (k - 2).factorial) :
    ∃ C : Finset (Fin k → Fin m), C.card = m ^ (k - 2) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ (Finset.univ.filter fun i => x i ≠ y i).card := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let free : Finset (Fin k) := Finset.univ.filter fun i => i.val < k - 2
  let i1 : Fin k := ⟨k - 2, by omega⟩
  let i2 : Fin k := ⟨k - 1, by omega⟩
  let mkPoint : (Fin (k - 2) → Fin m) → (Fin k → Fin m) := fun f j =>
    if h : j.val < k - 2 then f ⟨j.val, h⟩
    else if j.val = k - 2 then
      ⟨(∑ t : Fin (k - 2), ((f t).val : ZMod m)).val, ZMod.val_lt _⟩
    else
      ⟨(∑ t : Fin (k - 2), ((t.val + 1 : ℕ) : ZMod m) * ((f t).val : ZMod m)).val, ZMod.val_lt _⟩
  have hunit : ∀ d : ℕ, 0 < d → d ≤ k - 2 → IsUnit ((d : ℕ) : ZMod m) := by
    intro d hd hdk
    have hdvd : d ∣ (k - 2).factorial := Nat.dvd_factorial hd hdk
    have hcd : Nat.Coprime d m := (hcop.coprime_dvd_right hdvd).symm
    exact (ZMod.isUnit_iff_coprime d m).mpr hcd
  have hinj : Function.Injective mkPoint := by
    intro f g h
    ext t
    have ht := congrFun h ⟨t.val, by omega⟩
    simp only [mkPoint, t.isLt, ↓reduceDIte] at ht
    exact congrArg Fin.val ht
  refine ⟨Finset.univ.image mkPoint, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  · intro x hx y hy hne
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
    have hfg : f ≠ g := fun h => hne (congrArg mkPoint h)
    let diffF : Finset (Fin (k - 2)) := Finset.univ.filter fun t => f t ≠ g t
    have hpos : 0 < diffF.card := by
      by_contra h0
      push Not at h0
      have hemp : diffF = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      apply hfg; ext t; by_contra ht
      have : t ∈ diffF := Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun heq => ht (congrArg Fin.val heq)⟩
      rw [hemp] at this; exact absurd this (Finset.notMem_empty t)
    have hval1 : ∀ h : Fin (k - 2) → Fin m,
        ((mkPoint h i1).val : ZMod m) = ∑ t : Fin (k - 2), ((h t).val : ZMod m) := by
      intro h; simp [mkPoint, i1, ZMod.natCast_zmod_val]
    have hval2 : ∀ h : Fin (k - 2) → Fin m,
        ((mkPoint h i2).val : ZMod m) =
          ∑ t : Fin (k - 2), ((t.val + 1 : ℕ) : ZMod m) * ((h t).val : ZMod m) := by
      intro h
      have hne_lt : ¬ (k - 1 < k - 2) := by omega
      have hne_eq : k - 1 ≠ k - 2 := by omega
      simp [mkPoint, i2, hne_lt, hne_eq, ZMod.natCast_zmod_val]
    have hsub_inj : diffF.card ≤ (Finset.univ.filter fun j : Fin k => mkPoint f j ≠ mkPoint g j).card := by
      let emb : Fin (k - 2) → Fin k := fun t => ⟨t.val, by omega⟩
      have he : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
      calc diffF.card = (diffF.image emb).card := (Finset.card_image_of_injective _ he).symm
        _ ≤ _ := Finset.card_le_card fun j hj => by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
            rw [Finset.mem_filter] at ht ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa [mkPoint, emb, t.isLt] using ht.2
    by_cases h3 : 3 ≤ diffF.card
    · exact h3.trans hsub_inj
    · by_cases h2 : diffF.card = 2
      · obtain ⟨a, b, hab, hdiff_eq⟩ := Finset.card_eq_two.mp h2
        wlog hlt : a.val < b.val generalizing a b
        · exact this b a hab.symm (by rw [Finset.pair_comm]; exact hdiff_eq)
            (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hab (Fin.ext h.symm)))
        have hagree : ∀ t : Fin (k - 2), t ≠ a → t ≠ b → f t = g t := by
          intro t hta htb; by_contra hne_t
          have : t ∈ diffF := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne_t⟩
          rw [hdiff_eq] at this; simp [hta, htb] at this
        have hd1 : ((mkPoint f i1).val : ZMod m) - ((mkPoint g i1).val : ZMod m) =
            (((f a).val : ZMod m) - ((g a).val : ZMod m)) +
            (((f b).val : ZMod m) - ((g b).val : ZMod m)) := by
          rw [hval1, hval1, ← Finset.sum_sub_distrib]
          have hsub0 : ∑ t : Fin (k - 2), (((f t).val : ZMod m) - ((g t).val : ZMod m)) =
              ∑ t ∈ diffF, (((f t).val : ZMod m) - ((g t).val : ZMod m)) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ diffF) fun t _ ht => ?_
            have : f t = g t := by
              by_contra h; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
            rw [this, sub_self]
          rw [hsub0, hdiff_eq, Finset.sum_pair hab]
        have hd2 : ((mkPoint f i2).val : ZMod m) - ((mkPoint g i2).val : ZMod m) =
            ((a.val + 1 : ℕ) : ZMod m) * (((f a).val : ZMod m) - ((g a).val : ZMod m)) +
            ((b.val + 1 : ℕ) : ZMod m) * (((f b).val : ZMod m) - ((g b).val : ZMod m)) := by
          rw [hval2, hval2, ← Finset.sum_sub_distrib]
          have hsub0 : ∑ t : Fin (k - 2),
                (((t.val + 1 : ℕ) : ZMod m) * ((f t).val : ZMod m) -
                 ((t.val + 1 : ℕ) : ZMod m) * ((g t).val : ZMod m)) =
              ∑ t ∈ diffF,
                (((t.val + 1 : ℕ) : ZMod m) * ((f t).val : ZMod m) -
                 ((t.val + 1 : ℕ) : ZMod m) * ((g t).val : ZMod m)) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ diffF) fun t _ ht => ?_
            have : f t = g t := by
              by_contra h; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
            rw [this, sub_self]
          rw [hsub0, hdiff_eq, Finset.sum_pair hab]
          ring
        have hone : mkPoint f i1 ≠ mkPoint g i1 ∨ mkPoint f i2 ≠ mkPoint g i2 := by
          by_contra hall
          push Not at hall
          have hz1 : (((f a).val : ZMod m) - ((g a).val : ZMod m)) +
              (((f b).val : ZMod m) - ((g b).val : ZMod m)) = 0 := by
            rw [← hd1, hall.1, sub_self]
          have hz2 : ((a.val + 1 : ℕ) : ZMod m) * (((f a).val : ZMod m) - ((g a).val : ZMod m)) +
              ((b.val + 1 : ℕ) : ZMod m) * (((f b).val : ZMod m) - ((g b).val : ZMod m)) = 0 := by
            rw [← hd2, hall.2, sub_self]
          have hcomb : ((b.val - a.val : ℕ) : ZMod m) *
              (((f b).val : ZMod m) - ((g b).val : ZMod m)) = 0 := by
            have hba : ((b.val - a.val : ℕ) : ZMod m) =
                ((b.val + 1 : ℕ) : ZMod m) - ((a.val + 1 : ℕ) : ZMod m) := by
              have h := Nat.cast_sub (R := ZMod m) (by omega : a.val ≤ b.val)
              push_cast at h ⊢
              rw [h]; ring
            rw [hba]
            linear_combination hz2 - ((a.val + 1 : ℕ) : ZMod m) * hz1
          have hu := hunit (b.val - a.val) (by omega) (by omega)
          have hfb0 : ((f b).val : ZMod m) - ((g b).val : ZMod m) = 0 := by
            obtain ⟨u, hu_eq⟩ := hu
            rw [← hu_eq] at hcomb
            exact u.mul_right_eq_zero.mp hcomb
          have hfb_eq : f b = g b := by
            have h1 := congrArg ZMod.val (sub_eq_zero.mp hfb0)
            rw [ZMod.val_natCast_of_lt (f b).isLt, ZMod.val_natCast_of_lt (g b).isLt] at h1
            exact Fin.ext h1
          have hb_mem : b ∈ diffF := by rw [hdiff_eq]; simp
          exact (Finset.mem_filter.mp hb_mem).2 hfb_eq
        let extra : Fin k := if mkPoint f i1 ≠ mkPoint g i1 then i1 else i2
        have hextra_diff : mkPoint f extra ≠ mkPoint g extra := by
          dsimp only [extra]; split_ifs with h1
          · exact h1
          · exact hone.resolve_left h1
        have hextra_ge : k - 2 ≤ extra.val := by
          dsimp only [extra]; split_ifs <;> simp [i1, i2] <;> omega
        let emb : Fin (k - 2) → Fin k := fun t => ⟨t.val, by omega⟩
        have hnotmem : extra ∉ diffF.image emb := by
          intro hmem
          obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hmem
          have := congrArg Fin.val heq
          simp only [emb] at this
          omega
        calc 3 = (insert extra (diffF.image emb)).card := by
              rw [Finset.card_insert_of_notMem hnotmem,
                Finset.card_image_of_injective _ (show Function.Injective emb from fun x y h => Fin.ext (by simpa [emb] using congrArg Fin.val h)), h2]
          _ ≤ (Finset.univ.filter fun j : Fin k => mkPoint f j ≠ mkPoint g j).card := by
              refine Finset.card_le_card fun j hj => ?_
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hextra_diff⟩
              · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj'
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa [mkPoint, emb, t.isLt] using (Finset.mem_filter.mp ht).2⟩
      · have h1 : diffF.card = 1 := by omega
        obtain ⟨a, hdiff_eq⟩ := Finset.card_eq_one.mp h1
        have hfa_ne : f a ≠ g a := (Finset.mem_filter.mp (show a ∈ diffF by rw [hdiff_eq]; simp)).2
        have hfa_zmod : ((f a).val : ZMod m) - ((g a).val : ZMod m) ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val (sub_eq_zero.mp h0)
          rw [ZMod.val_natCast_of_lt (f a).isLt, ZMod.val_natCast_of_lt (g a).isLt] at hv
          exact hfa_ne (Fin.ext hv)
        have hne_i1 : mkPoint f i1 ≠ mkPoint g i1 := by
          intro heq
          have hd1 : ((mkPoint f i1).val : ZMod m) - ((mkPoint g i1).val : ZMod m) =
              ((f a).val : ZMod m) - ((g a).val : ZMod m) := by
            rw [hval1, hval1, ← Finset.sum_sub_distrib]
            have hsub0 : ∑ t : Fin (k - 2), (((f t).val : ZMod m) - ((g t).val : ZMod m)) =
                ∑ t ∈ diffF, (((f t).val : ZMod m) - ((g t).val : ZMod m)) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
              have : f t = g t := by by_contra h; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
              rw [this, sub_self]
            rw [hsub0, hdiff_eq, Finset.sum_singleton]
          exact hfa_zmod (by rw [← hd1, heq, sub_self])
        have hne_i2 : mkPoint f i2 ≠ mkPoint g i2 := by
          intro heq
          have hd2 : ((mkPoint f i2).val : ZMod m) - ((mkPoint g i2).val : ZMod m) =
              ((a.val + 1 : ℕ) : ZMod m) * (((f a).val : ZMod m) - ((g a).val : ZMod m)) := by
            rw [hval2, hval2, ← Finset.sum_sub_distrib]
            have hsub0 : ∑ t : Fin (k - 2),
                  (((t.val + 1 : ℕ) : ZMod m) * ((f t).val : ZMod m) -
                   ((t.val + 1 : ℕ) : ZMod m) * ((g t).val : ZMod m)) =
                ∑ t ∈ diffF,
                  (((t.val + 1 : ℕ) : ZMod m) * ((f t).val : ZMod m) -
                   ((t.val + 1 : ℕ) : ZMod m) * ((g t).val : ZMod m)) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
              have : f t = g t := by by_contra h; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
              rw [this, sub_self]
            rw [hsub0, hdiff_eq, Finset.sum_singleton]; ring
          have hz : ((a.val + 1 : ℕ) : ZMod m) * (((f a).val : ZMod m) - ((g a).val : ZMod m)) = 0 := by
            rw [← hd2, heq, sub_self]
          obtain ⟨u, hu⟩ := hunit (a.val + 1) (by omega) (by omega)
          rw [← hu] at hz
          exact hfa_zmod (u.mul_right_eq_zero.mp hz)
        let ea : Fin k := ⟨a.val, by omega⟩
        have hsub3 : ({ea, i1, i2} : Finset (Fin k)) ⊆
            Finset.univ.filter fun j : Fin k => mkPoint f j ≠ mkPoint g j := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          rcases hj with rfl | rfl | rfl
          · simpa [mkPoint, ea, a.isLt] using hfa_ne
          · exact hne_i1
          · exact hne_i2
        have hcard3 : ({ea, i1, i2} : Finset (Fin k)).card = 3 := by
          have h12 : ea ≠ i1 := fun h => by have := congrArg Fin.val h; simp [ea, i1] at this; omega
          have h13 : ea ≠ i2 := fun h => by have := congrArg Fin.val h; simp [ea, i2] at this; omega
          have h23 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this; omega
          simp [Finset.card_insert_of_notMem, h12, h13, h23]
        calc 3 = ({ea, i1, i2} : Finset (Fin k)).card := hcard3.symm
          _ ≤ _ := Finset.card_le_card hsub3

private lemma cNum_mul_ge {m n k l : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hcop : Nat.Coprime m (k - 2).factorial) :
    m ^ (k - 2) * cNum n k l ≤ cNum (m * n) k l := by
  classical
  obtain ⟨C, hCcard, hCdist⟩ := mds_code hk hm hcop
  obtain ⟨S, dir, ⟨hScard, hSpk⟩, hSeq⟩ := (cNum_isGreatest n k l).1
  let S' : Finset (Fin k → Fin (m * n)) :=
    (S ×ˢ C).image fun p => joinCoord p.1 p.2
  let dir' : (Fin k → Fin (m * n)) → Finset (Fin k) := fun z => dir (splitCoord hm z).1
  have hpk' : Packing2 (n := m * n) (k := k) l S' dir' := by
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
      simp only [dir', splitCoord_joinCoord hm]
      exact hScard u (Finset.mem_product.mp huv).1
    · intro z1 hz1 z2 hz2 z hz1c hz2c
      obtain ⟨⟨u1, v1⟩, huv1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨⟨u2, v2⟩, huv2, rfl⟩ := Finset.mem_image.mp hz2
      obtain ⟨hu1S, hv1C⟩ := Finset.mem_product.mp huv1
      obtain ⟨hu2S, hv2C⟩ := Finset.mem_product.mp huv2
      let u0 := (splitCoord hm z).1
      let v0 := (splitCoord hm z).2
      have hproj : ∀ (u : Fin k → Fin n) (v : Fin k → Fin m),
          CoversPoint dir' (joinCoord u v) z →
          CoversPoint dir u u0 := by
        intro u v hc
        simp only [CoversPoint, dir', splitCoord_joinCoord hm] at hc
        rcases hc with heq | ⟨i, hiD, a, ha⟩
        · left; dsimp only [u0]; rw [heq]; exact congrArg Prod.fst (splitCoord_joinCoord hm u v)
        · right
          refine ⟨i, hiD, ⟨a.val / m, (Nat.div_lt_iff_lt_mul hm).mpr
            (by simpa [mul_comm] using a.isLt)⟩, ?_⟩
          funext j
          by_cases hj : j = i
          · subst hj
            apply Fin.ext
            simp only [Function.update_self, u0, splitCoord]
            have := congrArg (fun w => w.val / m) (congrFun ha j)
            simpa using this
          · apply Fin.ext
            simp only [Function.update_of_ne hj, u0, splitCoord]
            have hfj := congrArg Fin.val (congrFun ha j)
            simp only [joinCoord, Function.update_of_ne hj] at hfj
            have hdiv := congrArg (· / m) hfj
            simp only [mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt (v j).isLt, add_zero] at hdiv
            exact hdiv
      have hu_eq : u1 = u2 := hSpk u1 hu1S u2 hu2S u0 (hproj u1 v1 hz1c) (hproj u2 v2 hz2c)
      have hv_diff : ∀ (u : Fin k → Fin n) (v : Fin k → Fin m),
          CoversPoint dir' (joinCoord u v) z →
          (Finset.univ.filter fun j => v j ≠ v0 j).card ≤ 1 := by
        intro u v hc
        have h1 := coversPoint_diff_card_le_one hc
        refine (Finset.card_le_card fun j hj => ?_).trans h1
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, fun heq => hj.2 ?_⟩
        have hmod := congrArg (fun x => x.val % m) heq
        simp only [joinCoord, mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt (v j).isLt] at hmod
        exact Fin.ext hmod
      have hdist_le : (Finset.univ.filter fun j => v1 j ≠ v2 j).card ≤ 2 := by
        have hsub : (Finset.univ.filter fun j => v1 j ≠ v2 j) ⊆
            (Finset.univ.filter fun j => v1 j ≠ v0 j) ∪
            (Finset.univ.filter fun j => v2 j ≠ v0 j) := by
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_contra h; push Not at h
          exact hj.2 ((h.1 (Finset.mem_univ j)).trans (h.2 (Finset.mem_univ j)).symm)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (hv_diff u1 v1 hz1c) (hv_diff u2 v2 hz2c)))
      have hv_eq : v1 = v2 := by
        by_contra hne
        have := hCdist v1 hv1C v2 hv2C hne
        omega
      rw [hu_eq, hv_eq]
  have hjoin_inj : Function.Injective (fun p : (Fin k → Fin n) × (Fin k → Fin m) =>
      joinCoord p.1 p.2) := by
    rintro ⟨u1, v1⟩ ⟨u2, v2⟩ h
    have := congrArg (splitCoord hm) h
    rwa [splitCoord_joinCoord hm, splitCoord_joinCoord hm] at this
  calc m ^ (k - 2) * cNum n k l = S.card * C.card := by rw [hSeq, hCcard, mul_comm]
    _ = (S ×ˢ C).card := (Finset.card_product S C).symm
    _ = S'.card := (Finset.card_image_of_injective _ hjoin_inj).symm
    _ ≤ cNum (m * n) k l := le_cNum_of_packing2 hpk'

private lemma exists_tendsto_cNum (k l : ℕ) (hl : 2 ≤ l) (hlk : l ≤ k) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (cNum n k l : ℝ) / (n : ℝ) ^ (k - 2)) atTop (𝓝 c) := by
  by_cases hk2 : k = 2
  · subst hk2
    have hl2 : l = 2 := by omega
    subst hl2
    refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hhi : cNum n 2 2 ≤ 1 := by
      have h := cNum_ratio_le hn (by omega : 2 ≤ 2) (k := 2)
      simpa using h
    have hlo : 1 ≤ cNum n 2 2 := by
      let S1 : Finset (Fin 2 → Fin n) := {fun _ => ⟨0, hn⟩}
      have hp : Packing2 (n := n) (k := 2) 2 S1 (fun _ => Finset.univ) :=
        ⟨fun _ _ => by simp, fun x hx y hy _ _ _ => by
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]⟩
      simpa [S1] using le_cNum_of_packing2 hp
    have heq : cNum n 2 2 = 1 := le_antisymm hhi hlo
    simp [heq]
  · have hk3 : 3 ≤ k := by omega
    let M : ℕ := (k - 2).factorial
    have hM_pos : 0 < M := Nat.factorial_pos _
    let f : ℕ → ℝ := fun n => (cNum n k l : ℝ) / (n : ℝ) ^ (k - 2)
    let S_vals : Set ℝ := {x | ∃ m : ℕ, 0 < m ∧ f m = x}
    have hS_ne : S_vals.Nonempty := ⟨f 1, 1, by omega, rfl⟩
    have hS_bdd : BddAbove S_vals := ⟨(k.choose 2 : ℝ) / (l.choose 2 : ℝ), by
      rintro _ ⟨m, hm, rfl⟩; exact cNum_ratio_le hm hl⟩
    let L : ℝ := sSup S_vals
    have hL_ge : 1 ≤ L := by
      obtain ⟨D, hDcard, _⟩ := exists_finset_card_containing hlk ⟨0, by omega⟩ (by omega)
      let S1 : Finset (Fin k → Fin 1) := Finset.univ
      have hp : Packing2 (n := 1) (k := k) l S1 (fun _ => D) :=
        ⟨fun _ _ => hDcard, fun x _ y _ _ _ _ => Subsingleton.elim x y⟩
      have hf1 : (1 : ℝ) ≤ f 1 := by
        have : 1 ≤ cNum 1 k l := by simpa [S1] using le_cNum_of_packing2 hp
        dsimp only [f]; simp only [Nat.cast_one, one_pow, div_one]; exact_mod_cast this
      exact hf1.trans (le_csSup hS_bdd ⟨1, by omega, rfl⟩)
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    let ε' := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε one_pos
    have hLε : ε' / 2 < L := by linarith [min_le_right ε 1]
    obtain ⟨_, ⟨n0, hn0, rfl⟩, hn0_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : L - ε' / 2 < sSup S_vals)
    obtain ⟨q0, hq0, hpow⟩ := exists_pow_ratio_gt (k - 2) M hM_pos (by linarith) hε'_pos hLε
    refine ⟨(M * q0 + 1) * n0, fun N hN => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.mul_pos (by omega) hn0) hN
    have hhi : f N ≤ L := le_csSup hS_bdd ⟨N, hN_pos, rfl⟩
    let t : ℕ := N / n0
    have ht_ge : M * q0 + 1 ≤ t := (Nat.le_div_iff_mul_le hn0).mpr hN
    let q : ℕ := (t - 1) / M
    have hq_ge : q0 ≤ q := (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; omega)
    let m : ℕ := M * q + 1
    have hm_pos : 0 < m := by omega
    have hm_cop : Nat.Coprime m M := by
      have : Nat.Coprime (1 + M * q) M := by simp [Nat.coprime_add_mul_right_left]
      simpa [m, add_comm] using this
    have hm_le_t : m ≤ t := by
      have : M * q ≤ t - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self (t - 1) M
      omega
    have ht_lt_m' : t < M * (q + 1) + 1 := by
      have h1 : t - 1 < M * (q + 1) := Nat.lt_mul_div_succ (t - 1) hM_pos
      omega
    have hlo_n : m * n0 ≤ N := (Nat.le_div_iff_mul_le hn0).mp hm_le_t
    have hhi_n : N ≤ (M * (q + 1) + 1) * n0 := by
      have : N < (t + 1) * n0 := by
        have := Nat.lt_mul_div_succ N hn0; rw [mul_comm] at this; exact this
      exact le_of_lt (lt_of_lt_of_le this (Nat.mul_le_mul_right n0 (by omega)))
    have hmul : f n0 ≤ f (m * n0) := by
      have h1 : (m : ℝ) ^ (k - 2) * (cNum n0 k l : ℝ) ≤ (cNum (m * n0) k l : ℝ) := by
        exact_mod_cast cNum_mul_ge hk3 hm_pos hm_cop
      dsimp only [f]
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hn0_r : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hn0
      rw [Nat.cast_mul, mul_pow]
      calc (cNum n0 k l : ℝ) / (n0 : ℝ) ^ (k - 2)
          = ((m : ℝ) ^ (k - 2) * (cNum n0 k l : ℝ)) / ((m : ℝ) ^ (k - 2) * (n0 : ℝ) ^ (k - 2)) := by
            have hne : (m : ℝ) ^ (k - 2) ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ (cNum (m * n0) k l : ℝ) / ((m : ℝ) ^ (k - 2) * (n0 : ℝ) ^ (k - 2)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
    have hlow : L - ε' < f N := by
      have hcm : (cNum (m * n0) k l : ℝ) ≤ (cNum N k l : ℝ) := by
        exact_mod_cast cNum_mono hlo_n
      have hN_le_r : (N : ℝ) ^ (k - 2) ≤ ((M * (q + 1) + 1 : ℕ) : ℝ) ^ (k - 2) * (n0 : ℝ) ^ (k - 2) := by
        rw [← mul_pow]; gcongr; exact_mod_cast hhi_n
      have hstep : (((m : ℝ) / ((M * (q + 1) + 1 : ℕ) : ℝ)) ^ (k - 2)) * f (m * n0) ≤ f N := by
        dsimp only [f]
        have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        have hn0_r : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hn0
        calc ((m : ℝ) / ((M * (q + 1) + 1 : ℕ) : ℝ)) ^ (k - 2) *
              ((cNum (m * n0) k l : ℝ) / ((m * n0 : ℕ) : ℝ) ^ (k - 2))
            = (cNum (m * n0) k l : ℝ) /
              (((M * (q + 1) + 1 : ℕ) : ℝ) ^ (k - 2) * (n0 : ℝ) ^ (k - 2)) := by
              rw [Nat.cast_mul, div_pow, mul_pow]
              have hne1 : (m : ℝ) ^ (k - 2) ≠ 0 := by positivity
              have hne2 : (n0 : ℝ) ^ (k - 2) ≠ 0 := by positivity
              have hne3 : ((M * (q + 1) + 1 : ℕ) : ℝ) ^ (k - 2) ≠ 0 := by positivity
              field_simp [hne1, hne2, hne3]
          _ ≤ (cNum N k l : ℝ) / (N : ℝ) ^ (k - 2) := by
              refine (div_le_div_of_nonneg_right hcm (by positivity)).trans ?_
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hN_le_r
      calc L - ε' < (((M * q + 1 : ℕ) : ℝ) / ((M * (q + 1) + 1 : ℕ) : ℝ)) ^ (k - 2) * (L - ε' / 2) :=
            hpow q hq_ge
        _ ≤ (((m : ℝ) / ((M * (q + 1) + 1 : ℕ) : ℝ)) ^ (k - 2)) * f (m * n0) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ f N := hstep
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε := min_le_left ε 1
    constructor <;> linarith

/-! ## Section 3: Theorem 6 (Amortized Rodemich bound) -/

private lemma theorem6_rodemich (n k : ℕ) (S : Finset (Fin k → Fin n))
    (hn : 0 < n) (hk : 0 < k) (hN_le : S.card ≤ n ^ (k - 1)) :
    ((coveredByFull S).card : ℝ) ≤
      (k : ℝ) * (S.card : ℝ) * (n : ℝ) -
        ((k - 1 : ℕ) : ℝ) * (S.card : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) := by
  classical
  set N := S.card
  set T := coveredByFull S
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hk1 : k = 1
  · subst hk1
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one,
      one_mul, zero_div, show 1 - 2 = 0 by omega]
    have hle : T.card ≤ N * n := by
      have hsub : T ⊆ Finset.univ := Finset.subset_univ _
      by_cases hN0 : N = 0
      · have hSemp : S = ∅ := Finset.card_eq_zero.mp hN0
        have hTemp : T = ∅ := by
          ext y; simp [T, coveredByFull, hSemp]
        simp [hTemp, hN0]
      · have hN1 : 1 ≤ N := by omega
        calc T.card ≤ (Finset.univ : Finset (Fin 1 → Fin n)).card := Finset.card_le_univ T
          _ = n := by simp
          _ ≤ N * n := Nat.le_mul_of_pos_left n hN1
    exact_mod_cast hle
  by_cases hk2 : k = 2
  · subst hk2
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 by omega, show 2 - 2 = 0 by omega, Nat.cast_one,
      one_mul, pow_zero, div_one]
    let rows : Finset (Fin n) := S.image (fun x => x 0)
    let cols : Finset (Fin n) := S.image (fun x => x 1)
    let uncov : Finset (Fin 2 → Fin n) :=
      ((Finset.univ \ rows) ×ˢ (Finset.univ \ cols)).image
        (fun p i => if i = 0 then p.1 else p.2)
    have hdisj : Disjoint T uncov := by
      refine Finset.disjoint_left.mpr fun y hyT hyU => ?_
      obtain ⟨_, ⟨x, hxS, hxy⟩⟩ := Finset.mem_filter.mp hyT
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hyU
      have ha : a ∉ rows := (Finset.mem_sdiff.mp (Finset.mem_product.mp hab).1).2
      have hb : b ∉ cols := (Finset.mem_sdiff.mp (Finset.mem_product.mp hab).2).2
      rcases hxy with heq | ⟨i, _, c, hc⟩
      · apply ha; exact Finset.mem_image.mpr ⟨x, hxS, by simpa using (congrFun heq 0).symm⟩
      · fin_cases i
        · apply hb; exact Finset.mem_image.mpr ⟨x, hxS, by
            have := congrFun hc 1; simp at this; exact this.symm⟩
        · apply ha; exact Finset.mem_image.mpr ⟨x, hxS, by
            have := congrFun hc 0; simp at this; exact this.symm⟩
    have hpair_inj : Function.Injective (fun p : Fin n × Fin n =>
        fun i : Fin 2 => if i = 0 then p.1 else p.2) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact Prod.ext h0 h1
    have hrows_le : rows.card ≤ N := Finset.card_image_le
    have hcols_le : cols.card ≤ N := Finset.card_image_le
    have hN_le' : N ≤ n := by simpa using hN_le
    have huncov_card : (n - N) * (n - N) ≤ uncov.card := by
      rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_product,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hsum_le : T.card + uncov.card ≤ n * n := by
      calc T.card + uncov.card = (T ∪ uncov).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin 2 → Fin n)).card := Finset.card_le_univ _
        _ = n * n := by simp [sq]
    have hnat : T.card + (n - N) * (n - N) ≤ n * n := by omega
    have hreal : (T.card : ℝ) + ((n : ℝ) - (N : ℝ)) * ((n : ℝ) - (N : ℝ)) ≤ (n : ℝ) * (n : ℝ) := by
      have : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub hN_le'
      rw [← this]; exact_mod_cast hnat
    linarith
  have hk3 : 3 ≤ k := by omega
  by_cases hbig : n ^ (k - 1) ≤ (k - 1) * N
  · have hT_le : (T.card : ℝ) ≤ (n : ℝ) ^ k := by
      have : T.card ≤ n ^ k := by
        calc T.card ≤ (Finset.univ : Finset (Fin k → Fin n)).card := Finset.card_le_univ T
          _ = n ^ k := by simp
      exact_mod_cast this
    have hpow_split : (n : ℝ) ^ k = (n : ℝ) ^ (k - 2) * (n : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hpow_split1 : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 2) * (n : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have hdiff_nn : 0 ≤ ((n : ℝ) ^ (k - 1) - (N : ℝ)) *
        (((k - 1 : ℕ) : ℝ) * (N : ℝ) - (n : ℝ) ^ (k - 1)) := by
      have h1 : (N : ℝ) ≤ (n : ℝ) ^ (k - 1) := by exact_mod_cast hN_le
      have h2 : (n : ℝ) ^ (k - 1) ≤ ((k - 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hbig
      nlinarith
    have hgoal_rhs : (n : ℝ) ^ k ≤ (k : ℝ) * (N : ℝ) * (n : ℝ) -
        ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) := by
      have hpos : (0 : ℝ) < (n : ℝ) ^ (k - 2) := by positivity
      have hk_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hmul : (n : ℝ) ^ k * (n : ℝ) ^ (k - 2) ≤
          (k : ℝ) * (N : ℝ) * (n : ℝ) * (n : ℝ) ^ (k - 2) -
            ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 := by
        have hident : (k : ℝ) * (N : ℝ) * (n : ℝ) * (n : ℝ) ^ (k - 2) -
            ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 - (n : ℝ) ^ k * (n : ℝ) ^ (k - 2) =
            ((n : ℝ) ^ (k - 1) - (N : ℝ)) *
              (((k - 1 : ℕ) : ℝ) * (N : ℝ) - (n : ℝ) ^ (k - 1)) := by
          rw [hpow_split, hpow_split1, hk_eq]; ring
        linarith
      have h1 : (n : ℝ) ^ k + ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) ≤
          (k : ℝ) * (N : ℝ) * (n : ℝ) := by
        rw [add_div_eq_mul_add_div _ _ (ne_of_gt hpos), div_le_iff₀ hpos]
        linarith
      linarith
    exact hT_le.trans hgoal_rhs
  have hsmall : (k - 1) * N ≤ n ^ (k - 1) := le_of_not_ge hbig
  -- Core Rodemich double-counting argument
  let cDir : Fin k → (Fin k → Fin n) → ℕ := fun j P =>
    (S.filter fun x => ∀ r, r ≠ j → x r = P r).card
  let nDir : Fin k → (Fin k → Fin n) → ℕ := fun j P => cDir j P - 1
  let qDir : (Fin k → Fin n) → ℕ := fun P =>
    (Finset.univ.filter fun j : Fin k => 0 < cDir j P).card
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  let ePair : Fin k × Fin k → (Fin k → Fin n) → ℕ := fun p P =>
    if 0 < cDir p.1 P ∧ 0 < cDir p.2 P then 1 else 0
  have hmem_T_iff : ∀ P : Fin k → Fin n, P ∈ T ↔ 0 < qDir P := by
    intro P
    constructor
    · intro hPT
      obtain ⟨_, x, hxS, hxy⟩ := Finset.mem_filter.mp hPT
      refine Finset.card_pos.mpr ?_
      rcases hxy with rfl | ⟨j, _, a, hP⟩
      · exact ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨hxS, fun _ _ => rfl⟩⟩⟩⟩
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, fun r hr => by rw [hP]; simp [hr]⟩⟩⟩⟩
    · intro hqpos
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hqpos
      have hcpos : 0 < cDir j P := (Finset.mem_filter.mp hj).2
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hcpos
      obtain ⟨hxS, hagree⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ P, x, hxS,
        Or.inr ⟨j, Finset.mem_univ j, P j, update_eq_of_unique_diff fun r hr => (hagree r hr).symm⟩⟩
  have hsum_c_eq : ∀ j : Fin k, ∑ P : Fin k → Fin n, cDir j P = N * n := by
    intro j
    calc ∑ P : Fin k → Fin n, (S.filter fun x => ∀ r, r ≠ j → x r = P r).card
        = ∑ P : Fin k → Fin n, ∑ x ∈ S, (if ∀ r, r ≠ j → x r = P r then 1 else 0) := by
          refine Finset.sum_congr rfl fun P _ => Finset.card_filter _ _
      _ = ∑ x ∈ S, ∑ P : Fin k → Fin n, (if ∀ r, r ≠ j → x r = P r then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ S, (Finset.univ.filter fun P : Fin k → Fin n => ∀ r, r ≠ j → x r = P r).card := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ = ∑ _x ∈ S, n := by
          refine Finset.sum_congr rfl fun x _ => ?_
          let e : {P : Fin k → Fin n // ∀ r, r ≠ j → x r = P r} ≃ Fin n :=
            { toFun := fun P => P.1 j
              invFun := fun a => ⟨Function.update x j a, fun r hr => by simp [hr]⟩
              left_inv := by
                rintro ⟨P, hP⟩; ext r
                by_cases hr : r = j
                · subst hr; simp
                · simp [hr, hP r hr]
              right_inv := by intro a; simp }
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
      _ = N * n := by simp [N]
  have hpoint_eq : ∀ (j : Fin k) (P : Fin k → Fin n),
      cDir j P = (if 0 < cDir j P then 1 else 0) + nDir j P := by
    intro j P; dsimp only [nDir]; split_ifs with h <;> omega
  have hsum_m : (k : ℝ) * (N : ℝ) * (n : ℝ) =
      ∑ P ∈ T, (qDir P : ℝ) + ∑ j : Fin k, ∑ P ∈ T, (nDir j P : ℝ) := by
    have hnat : k * (N * n) = ∑ P ∈ T, qDir P + ∑ j : Fin k, ∑ P ∈ T, nDir j P := by
      calc k * (N * n) = ∑ j : Fin k, ∑ P : Fin k → Fin n, cDir j P := by
            rw [Finset.sum_congr rfl fun j _ => hsum_c_eq j]; simp
        _ = ∑ j : Fin k, ∑ P ∈ T, cDir j P := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_subset (Finset.subset_univ T) ?_).symm
            intro P _ hPT
            by_contra hne
            have hcpos : 0 < cDir j P := Nat.pos_of_ne_zero hne
            exact hPT ((hmem_T_iff P).mpr (Finset.card_pos.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcpos⟩⟩))
        _ = ∑ j : Fin k, ∑ P ∈ T, ((if 0 < cDir j P then 1 else 0) + nDir j P) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P _ => hpoint_eq j P
        _ = (∑ j : Fin k, ∑ P ∈ T, (if 0 < cDir j P then 1 else 0)) +
            ∑ j : Fin k, ∑ P ∈ T, nDir j P := by
            simp only [Finset.sum_add_distrib]
        _ = ∑ P ∈ T, qDir P + ∑ j : Fin k, ∑ P ∈ T, nDir j P := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun P _ => (Finset.card_filter _ _).symm
    have hcast : ((k * (N * n) : ℕ) : ℝ) =
        ((∑ P ∈ T, qDir P + ∑ j : Fin k, ∑ P ∈ T, nDir j P : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hsum_e_pt : ∀ P : Fin k → Fin n,
      2 * (∑ p ∈ pairs, ePair p P) = qDir P * (qDir P - 1) := by
    intro P
    let Q := Finset.univ.filter fun j : Fin k => 0 < cDir j P
    have hcardQ : Q.card = qDir P := rfl
    have heq : ∑ p ∈ pairs, ePair p P = (Q.powersetCard 2).card := by
      have h1 : ∑ p ∈ pairs, ePair p P =
          (pairs.filter fun p => 0 < cDir p.1 P ∧ 0 < cDir p.2 P).card :=
        (Finset.card_filter _ _).symm
      rw [h1]
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hlt, h1p, h2p⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hlt).2)⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1p⟩
        · rw [Finset.mem_singleton.mp hr']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2p⟩
      · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have hlt1 : a1 < b1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hlt2 : a2 < b2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        have ha1 : a1 ∈ ({a2, b2} : Finset (Fin k)) := by rw [← heq]; simp
        have hb1 : b1 ∈ ({a2, b2} : Finset (Fin k)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
        rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
        · exact absurd hlt1 (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
        · exact absurd hlt1 (lt_irrefl _)
      · intro R hR
        obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hRcard
        have haQ : 0 < cDir a P := (Finset.mem_filter.mp (hRsub (by simp))).2
        have hbQ : 0 < cDir b P := (Finset.mem_filter.mp (hRsub (by simp))).2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            haQ, hbQ⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
            hbQ, haQ⟩, Finset.pair_comm b a⟩
    rw [heq, Finset.card_powersetCard, hcardQ, Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (qDir P)).two_dvd
  let nTot : Fin k → ℝ := fun j => ∑ P ∈ T, (nDir j P : ℝ)
  let eTot : Fin k × Fin k → ℝ := fun p => ∑ P ∈ T, (ePair p P : ℝ)
  have hq_lb : (T.card : ℝ) + (2 / (k : ℝ)) * ∑ p ∈ pairs, eTot p ≤ ∑ P ∈ T, (qDir P : ℝ) := by
    have hpt : ∀ P ∈ T, (1 : ℝ) + (2 / (k : ℝ)) * ∑ p ∈ pairs, (ePair p P : ℝ) ≤ (qDir P : ℝ) := by
      intro P hPT
      have hq1 : 1 ≤ qDir P := (hmem_T_iff P).mp hPT
      have hqk : qDir P ≤ k := by
        calc qDir P ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      have hsum_r : 2 * ∑ p ∈ pairs, (ePair p P : ℝ) = (qDir P : ℝ) * ((qDir P : ℝ) - 1) := by
        have := congrArg (Nat.cast (R := ℝ)) (hsum_e_pt P)
        push_cast [Nat.cast_sub hq1] at this
        linarith
      have hq_sub_nn : 0 ≤ (qDir P : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (qDir P : ℝ) := by exact_mod_cast hq1
        linarith
      have hle_k : 2 * ∑ p ∈ pairs, (ePair p P : ℝ) ≤ (k : ℝ) * ((qDir P : ℝ) - 1) := by
        rw [hsum_r]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqk) hq_sub_nn
      have : (2 / (k : ℝ)) * ∑ p ∈ pairs, (ePair p P : ℝ) ≤ (qDir P : ℝ) - 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
        linarith
      linarith
    calc (T.card : ℝ) + (2 / (k : ℝ)) * ∑ p ∈ pairs, eTot p
        = ∑ _P ∈ T, (1 : ℝ) + (2 / (k : ℝ)) * ∑ P ∈ T, ∑ p ∈ pairs, (ePair p P : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, eTot]
          congr 2; exact Finset.sum_comm
      _ = ∑ P ∈ T, ((1 : ℝ) + (2 / (k : ℝ)) * ∑ p ∈ pairs, (ePair p P : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ P ∈ T, (qDir P : ℝ) := Finset.sum_le_sum hpt
  have hnTot_all : ∀ j : Fin k, nTot j = ∑ P : Fin k → Fin n, (nDir j P : ℝ) := by
    intro j
    refine Finset.sum_subset (Finset.subset_univ T) fun P _ hPT => ?_
    have hc0 : cDir j P = 0 := by
      by_contra hne
      exact hPT ((hmem_T_iff P).mpr (Finset.card_pos.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne⟩⟩))
    simp [nDir, hc0]
  have heTot_all : ∀ p ∈ pairs, eTot p = ∑ P : Fin k → Fin n, (ePair p P : ℝ) := by
    intro p _
    refine Finset.sum_subset (Finset.subset_univ T) fun P _ hPT => ?_
    have hc0 : cDir p.1 P = 0 := by
      by_contra hne
      exact hPT ((hmem_T_iff P).mpr (Finset.card_pos.mpr
        ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, Nat.pos_of_ne_zero hne⟩⟩))
    simp [ePair, hc0]
  have he_lb : ∀ p ∈ pairs,
      ((N : ℝ) - (nTot p.1 + nTot p.2) / (2 * (n : ℝ))) ^ 2 / (n : ℝ) ^ (k - 2) -
        (nTot p.1 + nTot p.2) / 4 ≤ eTot p := by
    rintro ⟨i, j⟩ hp_mem
    have hij : i < j := (Finset.mem_filter.mp hp_mem).2
    have hne_ij : i ≠ j := ne_of_lt hij
    let Plane := {r : Fin k // r ≠ i ∧ r ≠ j} → Fin n
    have hcard_Plane : Fintype.card Plane = n ^ (k - 2) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      congr 1
      have hc : Fintype.card {r : Fin k // r ≠ i ∧ r ≠ j} =
          Fintype.card {r : Fin k // r ∉ ({i, j} : Finset (Fin k))} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun r => by simp)
      rw [hc, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hne_ij]
    let planeOf : (Fin k → Fin n) → Plane := fun x r => x r.1
    let mkPt : Plane → Fin n → Fin n → (Fin k → Fin n) := fun pl u v r =>
      if h1 : r = i then u else if h2 : r = j then v else pl ⟨r, h1, h2⟩
    let dP : Plane → ℕ := fun pl => (S.filter fun x => planeOf x = pl).card
    let aP : Plane → ℕ := fun pl => ((S.filter fun x => planeOf x = pl).image (fun x => x j)).card
    let bP : Plane → ℕ := fun pl => ((S.filter fun x => planeOf x = pl).image (fun x => x i)).card
    have hsum_d : ∑ pl : Plane, dP pl = N := by
      have := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset Plane))
        (f := planeOf) (fun _ _ => Finset.mem_univ _)
      exact this.symm
    have he_split : eTot (i, j) = ∑ pl : Plane, ((aP pl : ℝ) * (bP pl : ℝ)) := by
      rw [heTot_all (i, j) hp_mem]
      have hnat : ∑ P : Fin k → Fin n, ePair (i, j) P = ∑ pl : Plane, aP pl * bP pl := by
        let equivPt : (Plane × Fin n × Fin n) ≃ (Fin k → Fin n) :=
          { toFun := fun t => mkPt t.1 t.2.1 t.2.2
            invFun := fun P => (planeOf P, P i, P j)
            left_inv := by
              rintro ⟨pl, u, v⟩
              ext
              · next r => simp [planeOf, mkPt, r.2.1, r.2.2]
              · simp [mkPt]
              · simp [mkPt, hne_ij.symm]
            right_inv := by
              intro P; ext r
              by_cases h1 : r = i
              · subst h1; simp [mkPt]
              · by_cases h2 : r = j
                · subst h2; simp [mkPt, h1]
                · simp [mkPt, planeOf, h1, h2] }
        rw [← Equiv.sum_comp equivPt, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pl _ => ?_
        rw [Fintype.sum_prod_type]
        have h1 : ∀ u v : Fin n,
            (0 < cDir i (mkPt pl u v) ↔ v ∈ (S.filter fun x => planeOf x = pl).image (· j)) := by
          intro u v
          simp only [cDir, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨x, hxS, hagree⟩
            refine ⟨x, ⟨hxS, ?_⟩, ?_⟩
            · funext ⟨r, hri, hrj⟩
              simpa [planeOf, mkPt, hri, hrj] using hagree r hri
            · simpa [mkPt, hne_ij.symm] using hagree j hne_ij.symm
          · rintro ⟨x, ⟨hxS, hpl⟩, hxj⟩
            refine ⟨x, hxS, fun r hri => ?_⟩
            by_cases hrj : r = j
            · subst hrj; simp [mkPt, hne_ij.symm, hxj]
            · simp [mkPt, hri, hrj]
              exact congrFun hpl ⟨r, hri, hrj⟩
        have h2 : ∀ u v : Fin n,
            (0 < cDir j (mkPt pl u v) ↔ u ∈ (S.filter fun x => planeOf x = pl).image (· i)) := by
          intro u v
          simp only [cDir, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨x, hxS, hagree⟩
            refine ⟨x, ⟨hxS, ?_⟩, ?_⟩
            · funext ⟨r, hri, hrj⟩
              simpa [planeOf, mkPt, hri, hrj] using hagree r hrj
            · simpa [mkPt] using hagree i hne_ij
          · rintro ⟨x, ⟨hxS, hpl⟩, hxi⟩
            refine ⟨x, hxS, fun r hrj => ?_⟩
            by_cases hri : r = i
            · subst hri; simp [mkPt, hxi]
            · simp [mkPt, hri, hrj]
              exact congrFun hpl ⟨r, hri, hrj⟩
        calc ∑ u : Fin n, ∑ v : Fin n, ePair (i, j) (mkPt pl u v)
            = ∑ u : Fin n, ∑ v : Fin n,
                if u ∈ (S.filter fun x => planeOf x = pl).image (· i) ∧
                   v ∈ (S.filter fun x => planeOf x = pl).image (· j) then 1 else 0 := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              simp only [ePair, h1 u v, h2 u v, and_comm]
          _ = ∑ u : Fin n,
                if u ∈ (S.filter fun x => planeOf x = pl).image (· i) then aP pl else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : u ∈ (S.filter fun x => planeOf x = pl).image (· i)
              · simp only [hu, true_and, ← Finset.card_filter, aP]
                congr 1; ext v; simp
              · simp [hu]
          _ = bP pl * aP pl := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              congr 1; dsimp only [bP]; congr 1; ext u; simp
          _ = aP pl * bP pl := mul_comm _ _
      exact_mod_cast hnat
    have hni_split : nTot i = (n : ℝ) * ∑ pl : Plane, ((dP pl : ℝ) - (aP pl : ℝ)) := by
      rw [hnTot_all i]
      have hnat : ∑ P : Fin k → Fin n, nDir i P = n * ∑ pl : Plane, (dP pl - aP pl) := by
        let equivPt : (Plane × Fin n × Fin n) ≃ (Fin k → Fin n) :=
          { toFun := fun t => mkPt t.1 t.2.1 t.2.2
            invFun := fun P => (planeOf P, P i, P j)
            left_inv := by
              rintro ⟨pl, u, v⟩; ext
              · next r => simp [planeOf, mkPt, r.2.1, r.2.2]
              · simp [mkPt]
              · simp [mkPt, hne_ij.symm]
            right_inv := by
              intro P; ext r
              by_cases h1 : r = i
              · subst h1; simp [mkPt]
              · by_cases h2 : r = j
                · subst h2; simp [mkPt, h1]
                · simp [mkPt, planeOf, h1, h2] }
        rw [← Equiv.sum_comp equivPt, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun pl _ => ?_
        rw [Fintype.sum_prod_type]
        let S_pl := S.filter fun x => planeOf x = pl
        let rowJ := S_pl.image (fun x => x j)
        have hc_eq : ∀ u v : Fin n, cDir i (mkPt pl u v) = (S_pl.filter fun x => x j = v).card := by
          intro u v
          dsimp only [cDir, S_pl]
          congr 1; ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxS, hagree⟩
            refine ⟨⟨hxS, ?_⟩, ?_⟩
            · funext ⟨r, hri, hrj⟩; simpa [planeOf, mkPt, hri, hrj] using hagree r hri
            · simpa [mkPt, hne_ij.symm] using hagree j hne_ij.symm
          · rintro ⟨⟨hxS, hpl⟩, hxj⟩
            refine ⟨hxS, fun r hri => ?_⟩
            by_cases hrj : r = j
            · subst hrj; simp [mkPt, hne_ij.symm, hxj]
            · simp [mkPt, hri, hrj]; exact congrFun hpl ⟨r, hri, hrj⟩
        have hsum_v : ∑ v : Fin n, ((S_pl.filter fun x => x j = v).card - 1) =
            S_pl.card - rowJ.card := by
          have h1 : ∑ v : Fin n, ((S_pl.filter fun x => x j = v).card - 1) =
              ∑ v ∈ rowJ, ((S_pl.filter fun x => x j = v).card - 1) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            have hemp : S_pl.filter (fun x => x j = v) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              obtain ⟨hxS, hxj⟩ := Finset.mem_filter.mp hx
              exact hv (Finset.mem_image.mpr ⟨x, hxS, hxj⟩)
            simp [hemp]
          have h2 : ∑ v ∈ rowJ, (S_pl.filter fun x => x j = v).card = S_pl.card :=
            (Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_image_of_mem _ hx).symm
          have h3 : ∀ v ∈ rowJ, 1 ≤ (S_pl.filter fun x => x j = v).card := fun v hv => by
            obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hv
            exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxj⟩⟩
          rw [h1]
          have hadd : ∑ v ∈ rowJ, ((S_pl.filter fun x => x j = v).card - 1) + rowJ.card =
              S_pl.card := by
            rw [← h2]
            rw [show rowJ.card = ∑ _v ∈ rowJ, 1 by simp]
            calc ∑ v ∈ rowJ, ((S_pl.filter fun x => x j = v).card - 1) + ∑ _v ∈ rowJ, 1
                = ∑ v ∈ rowJ, ((S_pl.filter fun x => x j = v).card - 1 + 1) := by
                  rw [← Finset.sum_add_distrib]
              _ = ∑ v ∈ rowJ, (S_pl.filter fun x => x j = v).card :=
                  Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (h3 v hv)
          omega
        calc ∑ u : Fin n, ∑ v : Fin n, nDir i (mkPt pl u v)
            = ∑ _u : Fin n, ∑ v : Fin n, ((S_pl.filter fun x => x j = v).card - 1) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                dsimp only [nDir]; rw [hc_eq u v]
          _ = n * (dP pl - aP pl) := by rw [hsum_v]; simp [dP, aP, S_pl, rowJ]
      have hsub_le : ∀ pl : Plane, aP pl ≤ dP pl := fun _ => Finset.card_image_le
      have hc := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast [Finset.sum_congr rfl fun pl _ => Nat.cast_sub (hsub_le pl)] at hc
      linarith
    have hnj_split : nTot j = (n : ℝ) * ∑ pl : Plane, ((dP pl : ℝ) - (bP pl : ℝ)) := by
      rw [hnTot_all j]
      have hnat : ∑ P : Fin k → Fin n, nDir j P = n * ∑ pl : Plane, (dP pl - bP pl) := by
        let equivPt : (Plane × Fin n × Fin n) ≃ (Fin k → Fin n) :=
          { toFun := fun t => mkPt t.1 t.2.1 t.2.2
            invFun := fun P => (planeOf P, P i, P j)
            left_inv := by
              rintro ⟨pl, u, v⟩; ext
              · next r => simp [planeOf, mkPt, r.2.1, r.2.2]
              · simp [mkPt]
              · simp [mkPt, hne_ij.symm]
            right_inv := by
              intro P; ext r
              by_cases h1 : r = i
              · subst h1; simp [mkPt]
              · by_cases h2 : r = j
                · subst h2; simp [mkPt, h1]
                · simp [mkPt, planeOf, h1, h2] }
        rw [← Equiv.sum_comp equivPt, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun pl _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        let S_pl := S.filter fun x => planeOf x = pl
        let rowI := S_pl.image (fun x => x i)
        have hc_eq : ∀ u v : Fin n, cDir j (mkPt pl u v) = (S_pl.filter fun x => x i = u).card := by
          intro u v
          dsimp only [cDir, S_pl]
          congr 1; ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxS, hagree⟩
            refine ⟨⟨hxS, ?_⟩, ?_⟩
            · funext ⟨r, hri, hrj⟩; simpa [planeOf, mkPt, hri, hrj] using hagree r hrj
            · simpa [mkPt] using hagree i hne_ij
          · rintro ⟨⟨hxS, hpl⟩, hxi⟩
            refine ⟨hxS, fun r hrj => ?_⟩
            by_cases hri : r = i
            · subst hri; simp [mkPt, hxi]
            · simp [mkPt, hri, hrj]; exact congrFun hpl ⟨r, hri, hrj⟩
        have hsum_u : ∑ u : Fin n, ((S_pl.filter fun x => x i = u).card - 1) =
            S_pl.card - rowI.card := by
          have h1 : ∑ u : Fin n, ((S_pl.filter fun x => x i = u).card - 1) =
              ∑ u ∈ rowI, ((S_pl.filter fun x => x i = u).card - 1) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
            have hemp : S_pl.filter (fun x => x i = u) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              obtain ⟨hxS, hxi⟩ := Finset.mem_filter.mp hx
              exact hu (Finset.mem_image.mpr ⟨x, hxS, hxi⟩)
            simp [hemp]
          have h2 : ∑ u ∈ rowI, (S_pl.filter fun x => x i = u).card = S_pl.card :=
            (Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_image_of_mem _ hx).symm
          have h3 : ∀ u ∈ rowI, 1 ≤ (S_pl.filter fun x => x i = u).card := fun u hu => by
            obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hu
            exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
          rw [h1]
          have hadd : ∑ u ∈ rowI, ((S_pl.filter fun x => x i = u).card - 1) + rowI.card =
              S_pl.card := by
            rw [← h2]
            rw [show rowI.card = ∑ _u ∈ rowI, 1 by simp]
            calc ∑ u ∈ rowI, ((S_pl.filter fun x => x i = u).card - 1) + ∑ _u ∈ rowI, 1
                = ∑ u ∈ rowI, ((S_pl.filter fun x => x i = u).card - 1 + 1) := by
                  rw [← Finset.sum_add_distrib]
              _ = ∑ u ∈ rowI, (S_pl.filter fun x => x i = u).card :=
                  Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (h3 u hu)
          omega
        calc ∑ v : Fin n, ∑ u : Fin n, nDir j (mkPt pl u v)
            = ∑ _v : Fin n, ∑ u : Fin n, ((S_pl.filter fun x => x i = u).card - 1) := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
                dsimp only [nDir]; rw [hc_eq u v]
          _ = n * (dP pl - bP pl) := by rw [hsum_u]; simp [dP, bP, S_pl, rowI]
      have hsub_le : ∀ pl : Plane, bP pl ≤ dP pl := fun _ => Finset.card_image_le
      have hc := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast [Finset.sum_congr rfl fun pl _ => Nat.cast_sub (hsub_le pl)] at hc
      linarith
    let α : Plane → ℝ := fun pl => (dP pl : ℝ) - (aP pl : ℝ)
    let β : Plane → ℝ := fun pl => (dP pl : ℝ) - (bP pl : ℝ)
    have hpt_ineq : ∀ pl : Plane,
        ((dP pl : ℝ) - (α pl + β pl) / 2) ^ 2 - (n : ℝ) / 2 * ((α pl + β pl) / 2) ≤
          (aP pl : ℝ) * (bP pl : ℝ) := by
      intro pl
      have hα_nn : 0 ≤ α pl := sub_nonneg.mpr (by exact_mod_cast (Finset.card_image_le : aP pl ≤ dP pl))
      have hβ_nn : 0 ≤ β pl := sub_nonneg.mpr (by exact_mod_cast (Finset.card_image_le : bP pl ≤ dP pl))
      have ha_le : (aP pl : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hb_le : (bP pl : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have habs1 : |α pl - β pl| ≤ (n : ℝ) := by
        rw [abs_le]
        dsimp only [α, β]
        constructor <;> linarith [Nat.cast_nonneg (aP pl : ℕ) (α := ℝ), Nat.cast_nonneg (bP pl : ℕ) (α := ℝ)]
      have habs2 : |α pl - β pl| ≤ α pl + β pl := by
        rw [abs_le]; constructor <;> linarith
      have hsq : (α pl - β pl) ^ 2 ≤ (n : ℝ) * (α pl + β pl) := by
        calc (α pl - β pl) ^ 2 = |α pl - β pl| * |α pl - β pl| := by rw [← sq, sq_abs]
          _ ≤ (n : ℝ) * (α pl + β pl) := mul_le_mul habs1 habs2 (abs_nonneg _) (le_of_lt hn_pos)
      dsimp only [α, β] at hsq ⊢
      nlinarith
    have hcs : (∑ pl : Plane, ((dP pl : ℝ) - (α pl + β pl) / 2)) ^ 2 ≤
        (n : ℝ) ^ (k - 2) * ∑ pl : Plane, ((dP pl : ℝ) - (α pl + β pl) / 2) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Plane))
        (f := fun pl => (dP pl : ℝ) - (α pl + β pl) / 2)
      rw [Finset.card_univ, hcard_Plane] at h
      exact_mod_cast h
    have hsum_αβ : ∑ pl : Plane, (α pl + β pl) = (nTot i + nTot j) / (n : ℝ) := by
      rw [Finset.sum_add_distrib, hni_split, hnj_split]
      field_simp [ne_of_gt hn_pos]
      ring
    have hsum_d_r : ∑ pl : Plane, (dP pl : ℝ) = (N : ℝ) := by exact_mod_cast hsum_d
    have hsum_diff : ∑ pl : Plane, ((dP pl : ℝ) - (α pl + β pl) / 2) =
        (N : ℝ) - (nTot i + nTot j) / (2 * (n : ℝ)) := by
      rw [Finset.sum_sub_distrib, hsum_d_r, ← Finset.sum_div, hsum_αβ]
      ring
    rw [he_split]
    calc ((N : ℝ) - (nTot i + nTot j) / (2 * (n : ℝ))) ^ 2 / (n : ℝ) ^ (k - 2) -
          (nTot i + nTot j) / 4
        ≤ (∑ pl : Plane, ((dP pl : ℝ) - (α pl + β pl) / 2) ^ 2) -
          (n : ℝ) / 2 * (∑ pl : Plane, ((α pl + β pl) / 2)) := by
          have h1 : ((N : ℝ) - (nTot i + nTot j) / (2 * (n : ℝ))) ^ 2 / (n : ℝ) ^ (k - 2) ≤
              ∑ pl : Plane, ((dP pl : ℝ) - (α pl + β pl) / 2) ^ 2 := by
            rw [← hsum_diff, div_le_iff₀ (by positivity)]
            linarith
          have h2 : (n : ℝ) / 2 * (∑ pl : Plane, ((α pl + β pl) / 2)) = (nTot i + nTot j) / 4 := by
            rw [← Finset.sum_div, hsum_αβ]; field_simp [ne_of_gt hn_pos]; ring
          linarith
      _ = ∑ pl : Plane, (((dP pl : ℝ) - (α pl + β pl) / 2) ^ 2 -
            (n : ℝ) / 2 * ((α pl + β pl) / 2)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ pl : Plane, ((aP pl : ℝ) * (bP pl : ℝ)) := Finset.sum_le_sum fun pl _ => hpt_ineq pl
  have hcard_pairs : pairs.card = k.choose 2 := by
    have : pairs.card = ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩
      · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have hlt1 := (Finset.mem_filter.mp h1).2
        have hlt2 := (Finset.mem_filter.mp h2).2
        have ha1 : a1 ∈ ({a2, b2} : Finset (Fin k)) := by rw [← heq]; simp
        have hb1 : b1 ∈ ({a2, b2} : Finset (Fin k)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
        rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
        · exact absurd hlt1 (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
        · exact absurd hlt1 (lt_irrefl _)
      · intro R hR
        obtain ⟨_, hRcard⟩ := Finset.mem_powersetCard.mp hR
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hRcard
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [this, Finset.card_powersetCard, Finset.card_fin]
  have hsum_pair_n : ∑ p ∈ pairs, (nTot p.1 + nTot p.2) = ((k - 1 : ℕ) : ℝ) * ∑ j : Fin k, nTot j := by
    let pairsGt : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.2 < p.1
    let pairsNe : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hdisj_p : Disjoint pairs pairsGt := Finset.disjoint_left.mpr fun p h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion_p : pairs ∪ pairsGt = pairsNe := by
      ext p; simp only [Finset.mem_union, pairs, pairsGt, pairsNe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact (ne_iff_lt_or_gt).symm
    have hsym_p : ∑ p ∈ pairsGt, (nTot p.1 + nTot p.2) = ∑ p ∈ pairs, (nTot p.1 + nTot p.2) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · rintro ⟨a, b⟩ hp
        exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
      · intro p _; ring
    have h2 : 2 * ∑ p ∈ pairs, (nTot p.1 + nTot p.2) = ∑ p ∈ pairsNe, (nTot p.1 + nTot p.2) := by
      rw [← hunion_p, Finset.sum_union hdisj_p, hsym_p]; ring
    have hne_sum : ∑ p ∈ pairsNe, (nTot p.1 + nTot p.2) =
        2 * (((k - 1 : ℕ) : ℝ) * ∑ j : Fin k, nTot j) := by
      have h1 : ∑ p ∈ pairsNe, (nTot p.1 + nTot p.2) =
          ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then (nTot i + nTot j) else 0) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [h1]
      have hsplit : ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then (nTot i + nTot j) else 0) =
          (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then nTot i else 0) +
          (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then nTot j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hpart : ∀ i : Fin k, ∑ j : Fin k, (if i ≠ j then nTot i else 0) =
          ((k - 1 : ℕ) : ℝ) * nTot i := by
        intro i
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter fun j : Fin k => i ≠ j) = Finset.univ.erase i := by
          ext j; simp [ne_comm]
        rw [hc, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      have hpart2 : ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then nTot j else 0) =
          ((k - 1 : ℕ) : ℝ) * ∑ j : Fin k, nTot j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter fun i : Fin k => i ≠ j) = Finset.univ.erase j := by
          ext i; simp
        rw [hc, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      rw [hsplit, Finset.sum_congr rfl fun i _ => hpart i, ← Finset.mul_sum, hpart2]; ring
    linarith
  have hsum_e_lb :
      ((k.choose 2 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) -
        (((k - 1 : ℕ) : ℝ) * (N : ℝ) / (n : ℝ) ^ (k - 1) + ((k - 1 : ℕ) : ℝ) / 4) *
          (∑ j : Fin k, nTot j) ≤ ∑ p ∈ pairs, eTot p := by
    have h1 : ∑ p ∈ pairs,
        (((N : ℝ) - (nTot p.1 + nTot p.2) / (2 * (n : ℝ))) ^ 2 / (n : ℝ) ^ (k - 2) -
          (nTot p.1 + nTot p.2) / 4) ≤ ∑ p ∈ pairs, eTot p :=
      Finset.sum_le_sum he_lb
    have h2 : ∑ p ∈ pairs,
        ((N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) -
          ((N : ℝ) / (n : ℝ) ^ (k - 1) + 1 / 4) * (nTot p.1 + nTot p.2)) ≤
        ∑ p ∈ pairs,
          (((N : ℝ) - (nTot p.1 + nTot p.2) / (2 * (n : ℝ))) ^ 2 / (n : ℝ) ^ (k - 2) -
            (nTot p.1 + nTot p.2) / 4) := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hpow_split1 : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 2) * (n : ℝ) := by
        rw [← pow_succ]; congr 1; omega
      have hnn : 0 ≤ ((nTot p.1 + nTot p.2) / (2 * (n : ℝ))) ^ 2 / (n : ℝ) ^ (k - 2) := by
        positivity
      rw [hpow_split1]
      have hpos : (n : ℝ) ^ (k - 2) ≠ 0 := by positivity
      have hposn : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hid : ((N : ℝ) - (nTot p.1 + nTot p.2) / (2 * (n : ℝ))) ^ 2 / (n : ℝ) ^ (k - 2) -
          (nTot p.1 + nTot p.2) / 4 -
          ((N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) -
            ((N : ℝ) / ((n : ℝ) ^ (k - 2) * (n : ℝ)) + 1 / 4) * (nTot p.1 + nTot p.2)) =
          ((nTot p.1 + nTot p.2) / (2 * (n : ℝ))) ^ 2 / (n : ℝ) ^ (k - 2) := by
        field_simp [hpos, hposn]; ring
      linarith
    have h3 : ∑ p ∈ pairs,
        ((N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) -
          ((N : ℝ) / (n : ℝ) ^ (k - 1) + 1 / 4) * (nTot p.1 + nTot p.2)) =
        ((k.choose 2 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) -
          (((k - 1 : ℕ) : ℝ) * (N : ℝ) / (n : ℝ) ^ (k - 1) + ((k - 1 : ℕ) : ℝ) / 4) *
            (∑ j : Fin k, nTot j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_pairs,
        ← Finset.mul_sum, hsum_pair_n]
      ring
    linarith
  have hch_val : 2 * ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have := Nat.choose_two_right k
    have h := Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    rw [← this] at h
    exact_mod_cast h
  have hn_nn : 0 ≤ ∑ j : Fin k, nTot j :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun P _ => Nat.cast_nonneg _
  have hcoeff_nn : 0 ≤ 1 - (2 / (k : ℝ)) *
      (((k - 1 : ℕ) : ℝ) * (N : ℝ) / (n : ℝ) ^ (k - 1) + ((k - 1 : ℕ) : ℝ) / 4) := by
    have hfrac_le : ((k - 1 : ℕ) : ℝ) * (N : ℝ) / (n : ℝ) ^ (k - 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hsmall
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [hk1_eq] at hfrac_le ⊢
    have h1 : (2 / (k : ℝ)) * (((k : ℝ) - 1) * (N : ℝ) / (n : ℝ) ^ (k - 1) + ((k : ℝ) - 1) / 4) ≤
        (2 / (k : ℝ)) * (1 + ((k : ℝ) - 1) / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 / (k : ℝ)) * (1 + ((k : ℝ) - 1) / 4) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hk_pos]; linarith
    linarith
  have hmain_term : (2 / (k : ℝ)) * (((k.choose 2 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2)) =
      ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) := by
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    calc (2 / (k : ℝ)) * (((k.choose 2 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2))
        = (2 * ((k.choose 2 : ℕ) : ℝ)) / (k : ℝ) * ((N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2)) := by ring
      _ = ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / (k : ℝ) * ((N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2)) := by
          rw [hch_val]
      _ = ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) := by
          field_simp [hkne]
  have hmul_e := mul_le_mul_of_nonneg_left hsum_e_lb (by positivity : (0 : ℝ) ≤ 2 / (k : ℝ))
  have hfinal_drop : 0 ≤ (1 - (2 / (k : ℝ)) *
      (((k - 1 : ℕ) : ℝ) * (N : ℝ) / (n : ℝ) ^ (k - 1) + ((k - 1 : ℕ) : ℝ) / 4)) *
      (∑ j : Fin k, nTot j) := mul_nonneg hcoeff_nn hn_nn
  linarith

/-! ## Section 4: Theorem 7 and Corollary (Separation from sphere-packing bound) -/

private lemma piecewise_rodemich_sum {n k l m : ℕ} (hn : 0 < n) (hl : 2 ≤ l) (hlk : l ≤ k)
    (a : Fin m → ℝ) (ha_nn : ∀ j, 0 ≤ a j) (hm : m = n ^ (k - l))
    (hA_le : (∑ j : Fin m, a j) ≤ (n : ℝ) ^ (k - 1) / ((l - 1 : ℕ) : ℝ)) :
    ∑ j : Fin m, (if a j ≤ (n : ℝ) ^ (l - 1) / ((l - 1 : ℕ) : ℝ)
        then (l : ℝ) * (n : ℝ) * a j - ((l - 1 : ℕ) : ℝ) * (a j) ^ 2 / (n : ℝ) ^ (l - 2)
        else (n : ℝ) ^ l) ≤
      (l : ℝ) * (n : ℝ) * (∑ j : Fin m, a j) -
        ((l - 1 : ℕ) : ℝ) * (∑ j : Fin m, a j) ^ 2 / (n : ℝ) ^ (k - 2) := by
  set A := ∑ j : Fin m, a j
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := by rw [hm]; exact pow_pos hn _
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hl1_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let x0 : ℝ := (n : ℝ) ^ (l - 1) / ((l - 1 : ℕ) : ℝ)
  let μ : ℝ := A / (m : ℝ)
  have hpow_m : (m : ℝ) * (n : ℝ) ^ (l - 1) = (n : ℝ) ^ (k - 1) := by
    rw [hm, Nat.cast_pow, ← pow_add]; congr 1; omega
  have hpow_m2 : (m : ℝ) * (n : ℝ) ^ (l - 2) = (n : ℝ) ^ (k - 2) := by
    rw [hm, Nat.cast_pow, ← pow_add]; congr 1; omega
  have hpow_l1 : (n : ℝ) ^ (l - 1) = (n : ℝ) ^ (l - 2) * (n : ℝ) := by
    rw [← pow_succ]; congr 1; omega
  have hpow_l : (n : ℝ) ^ l = (n : ℝ) ^ (l - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hμ_le : μ ≤ x0 := by
    dsimp only [μ, x0]
    rw [div_le_div_iff₀ hm_r_pos hl1_pos]
    have h := (le_div_iff₀ hl1_pos).mp hA_le
    rw [← hpow_m] at h
    nlinarith
  let g : ℝ → ℝ := fun x =>
    (l : ℝ) * (n : ℝ) * x - ((l - 1 : ℕ) : ℝ) * x ^ 2 / (n : ℝ) ^ (l - 2)
  let s : ℝ := (l : ℝ) * (n : ℝ) - 2 * ((l - 1 : ℕ) : ℝ) * μ / (n : ℝ) ^ (l - 2)
  have hs_nn : 0 ≤ s := by
    dsimp only [s]
    have h1 : 2 * ((l - 1 : ℕ) : ℝ) * μ / (n : ℝ) ^ (l - 2) ≤ 2 * (n : ℝ) := by
      have hμx : ((l - 1 : ℕ) : ℝ) * μ ≤ (n : ℝ) ^ (l - 1) := by linarith [(le_div_iff₀ hl1_pos).mp hμ_le]
      rw [div_le_iff₀ (by positivity)]
      rw [hpow_l1] at hμx
      nlinarith
    have h2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    nlinarith
  have hg_tang : ∀ x : ℝ, g x ≤ g μ + s * (x - μ) := by
    intro x
    have hne : (n : ℝ) ^ (l - 2) ≠ 0 := by positivity
    have hnn : 0 ≤ ((l - 1 : ℕ) : ℝ) * (x - μ) ^ 2 / (n : ℝ) ^ (l - 2) := by positivity
    have hid : g μ + s * (x - μ) - g x = ((l - 1 : ℕ) : ℝ) * (x - μ) ^ 2 / (n : ℝ) ^ (l - 2) := by
      dsimp only [g, s]; field_simp [hne]; ring
    linarith
  have hg_x0 : g x0 = (n : ℝ) ^ l := by
    dsimp only [g, x0]
    have hne : (n : ℝ) ^ (l - 2) ≠ 0 := by positivity
    have hnel : ((l - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hl1_pos
    have hle : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ l)]; simp
    have hne_l1 : (l : ℝ) - 1 ≠ 0 := by linarith
    rw [hpow_l, hpow_l1, hle] at *
    field_simp [hne, hne_l1]
  have hpt : ∀ j : Fin m, (if a j ≤ x0 then g (a j) else (n : ℝ) ^ l) ≤ g μ + s * (a j - μ) := by
    intro j
    split_ifs with hle
    · exact hg_tang (a j)
    · rw [← hg_x0]
      exact (hg_tang x0).trans (by nlinarith [le_of_not_ge hle])
  calc ∑ j : Fin m, (if a j ≤ x0 then g (a j) else (n : ℝ) ^ l)
      ≤ ∑ j : Fin m, (g μ + s * (a j - μ)) := Finset.sum_le_sum fun j _ => hpt j
    _ = (m : ℝ) * g μ + s * (∑ j : Fin m, a j - (m : ℝ) * μ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = (m : ℝ) * g μ := by
        have : (m : ℝ) * μ = A := by dsimp only [μ]; field_simp [ne_of_gt hm_r_pos]
        rw [this, sub_self, mul_zero, add_zero]
    _ = (l : ℝ) * (n : ℝ) * A - ((l - 1 : ℕ) : ℝ) * A ^ 2 / (n : ℝ) ^ (k - 2) := by
        dsimp only [g, μ]
        have hne_m : (m : ℝ) ≠ 0 := ne_of_gt hm_r_pos
        have hne_p : (n : ℝ) ^ (l - 2) ≠ 0 := by positivity
        rw [← hpow_m2]
        field_simp [hne_m, hne_p]

private lemma aNum_rodemich_lower {n k l : ℕ} (hn : 0 < n) (hl : 2 ≤ l) (hlk : l ≤ k) :
    2 / ((l : ℝ) * (1 + Real.sqrt (1 - 4 * ((l : ℝ) - 1) /
      ((l : ℝ) ^ 2 * (k.choose l : ℝ))))) ≤ (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1) := by
  classical
  obtain ⟨S, dir, ⟨hScard, hScov⟩, hSeq⟩ := exists_covers_eq_aNum hn (by omega : 0 < l) hlk
  set N := aNum n k l
  set x : ℝ := (N : ℝ) / (n : ℝ) ^ (k - 1)
  set C : ℝ := (k.choose l : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hlk)
  have hl_r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  have hl1_eq : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l)]; simp
  have hl1_pos : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  have hdisc_nn : 0 ≤ 1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C) := by
    have h1 : 1 ≤ C := Nat.one_le_cast.mpr (Nat.choose_pos hlk)
    have h2 : 4 * ((l : ℝ) - 1) ≤ (l : ℝ) ^ 2 := by nlinarith
    have h3 : 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  set root : ℝ := 2 / ((l : ℝ) * (1 + Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C))))
  have hroot_le_inv : root ≤ 1 / ((l : ℝ) - 1) := by
    dsimp only [root]
    have hden_pos : 0 < (l : ℝ) * (1 + Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C))) := by
      positivity
    rw [div_le_div_iff₀ hden_pos hl1_pos]
    have hsq : ((l : ℝ) - 2) ^ 2 ≤
        ((l : ℝ) * Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hdisc_nn]
      have h1 : 1 ≤ C := Nat.one_le_cast.mpr (Nat.choose_pos hlk)
      have : 4 * ((l : ℝ) - 1) / C ≤ 4 * ((l : ℝ) - 1) := by
        rw [div_le_iff₀ hC_pos]; nlinarith
      have hne : (l : ℝ) ^ 2 ≠ 0 := by positivity
      have hid : (l : ℝ) ^ 2 * (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C)) =
          (l : ℝ) ^ 2 - 4 * ((l : ℝ) - 1) / C := by field_simp [hne, ne_of_gt hC_pos]
      linarith
    have hle : (l : ℝ) - 2 ≤ (l : ℝ) * Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C)) := by
      have hrnn : 0 ≤ (l : ℝ) * Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C)) := by positivity
      nlinarith [sq_nonneg ((l : ℝ) - 2 - (l : ℝ) * Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C)))]
    linarith
  by_cases hbig : (n : ℝ) ^ (k - 1) / ((l : ℝ) - 1) < (N : ℝ)
  · have hx_gt : 1 / ((l : ℝ) - 1) < x := by
      dsimp only [x]
      rw [div_lt_div_iff₀ hl1_pos (by positivity)]
      have := (div_lt_iff₀ hl1_pos).mp hbig
      linarith
    linarith
  have hN_small : (N : ℝ) ≤ (n : ℝ) ^ (k - 1) / ((l - 1 : ℕ) : ℝ) := by
    rw [hl1_eq]; exact le_of_not_gt hbig
  let Dirs := (Finset.univ : Finset (Fin k)).powersetCard l
  have hDirs_card : Dirs.card = k.choose l := by simp [Dirs, Finset.card_powersetCard]
  let SD : Finset (Fin k) → Finset (Fin k → Fin n) := fun D => S.filter fun x => dir x = D
  have hsum_A : ∑ D ∈ Dirs, ((SD D).card : ℝ) = (N : ℝ) := by
    have hnat : ∑ D ∈ Dirs, (SD D).card = N := by
      rw [← hSeq]
      exact (Finset.card_eq_sum_card_fiberwise fun x hx =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard x hx⟩).symm
    exact_mod_cast hnat
  have hcov_bound : ∀ D ∈ Dirs,
      ((Finset.univ.filter fun y : Fin k → Fin n =>
        ∃ x ∈ SD D, CoversPoint (fun _ => D) x y).card : ℝ) ≤
      (l : ℝ) * (n : ℝ) * ((SD D).card : ℝ) -
        ((l - 1 : ℕ) : ℝ) * ((SD D).card : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) := by
    intro D hD
    have hDcard : D.card = l := (Finset.mem_powersetCard.mp hD).2
    let Out := {r : Fin k // r ∉ D} → Fin n
    let In := {r : Fin k // r ∈ D} → Fin n
    let outOf : (Fin k → Fin n) → Out := fun y r => y r.1
    let inOf : (Fin k → Fin n) → In := fun y r => y r.1
    have hcard_Out : Fintype.card Out = n ^ (k - l) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_coe, hDcard]
    have hcard_In : Fintype.card {r : Fin k // r ∈ D} = l := by
      rw [Fintype.card_coe, hDcard]
    let eD : {r : Fin k // r ∈ D} ≃ Fin l := Fintype.equivFinOfCardEq hcard_In
    let slice : Out → Finset (Fin l → Fin n) := fun o =>
      ((SD D).filter fun x => outOf x = o).image (fun x j => x (eD.symm j).1)
    have hslice_card : ∀ o : Out, (slice o).card = ((SD D).filter fun x => outOf x = o).card := by
      intro o
      refine Finset.card_image_of_injOn ?_
      intro x1 hx1 x2 hx2 heq
      have ho1 : outOf x1 = o := (Finset.mem_filter.mp hx1).2
      have ho2 : outOf x2 = o := (Finset.mem_filter.mp hx2).2
      ext r
      by_cases hr : r ∈ D
      · have := congrFun heq (eD ⟨r, hr⟩)
        exact congrArg Fin.val (by simpa [eD.symm_apply_apply] using this)
      · have := congrFun (ho1.trans ho2.symm) ⟨r, hr⟩
        exact congrArg Fin.val this
    have hAD_le : ∑ o : Out, ((slice o).card : ℝ) ≤ (n : ℝ) ^ (k - 1) / ((l - 1 : ℕ) : ℝ) := by
      have hnat : ∑ o : Out, (slice o).card = (SD D).card := by
        rw [Finset.sum_congr rfl fun o _ => hslice_card o]
        exact (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
      rw [show (∑ o : Out, ((slice o).card : ℝ)) = ((SD D).card : ℝ) by exact_mod_cast hnat]
      have hleN : ((SD D).card : ℝ) ≤ (N : ℝ) := by
        rw [← hSeq]; exact_mod_cast Finset.card_filter_le S _
      exact hleN.trans hN_small
    have hcov_card_le : (Finset.univ.filter fun y : Fin k → Fin n =>
          ∃ x ∈ SD D, CoversPoint (fun _ => D) x y).card ≤
        ∑ o : Out, (coveredByFull (slice o)).card := by
      let covD := Finset.univ.filter fun y : Fin k → Fin n =>
        ∃ x ∈ SD D, CoversPoint (fun _ => D) x y
      have h1 : covD.card = ∑ o : Out, (covD.filter fun y => outOf y = o).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      rw [h1]
      refine Finset.sum_le_sum fun o _ => ?_
      let f : (Fin k → Fin n) → (Fin l → Fin n) := fun y j => y (eD.symm j).1
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro y hy
        obtain ⟨hyC, hyo⟩ := Finset.mem_filter.mp hy
        obtain ⟨_, x, hxSD, hxy⟩ := Finset.mem_filter.mp hyC
        have hxo : outOf x = o := by
          rw [← hyo]; ext ⟨r, hr⟩
          rcases hxy with rfl | ⟨i, hiD, a, rfl⟩
          · rfl
          · have hri : r ≠ i := fun h => hr (h ▸ hiD)
            simp [outOf, hri]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f x,
          Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hxSD, hxo⟩), ?_⟩
        rcases hxy with rfl | ⟨i, hiD, a, rfl⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨eD ⟨i, hiD⟩, Finset.mem_univ _, a, ?_⟩
          ext j
          by_cases hj : j = eD ⟨i, hiD⟩
          · subst hj; simp [f, eD.symm_apply_apply]
          · have hne : (eD.symm j).1 ≠ i := fun heq => hj (by
              have : eD.symm j = ⟨i, hiD⟩ := Subtype.ext heq
              simpa [eD.apply_symm_apply] using congrArg eD this)
            simp [f, hj, hne]
      · intro y1 hy1 y2 hy2 heq
        have ho1 : outOf y1 = o := (Finset.mem_filter.mp hy1).2
        have ho2 : outOf y2 = o := (Finset.mem_filter.mp hy2).2
        ext r
        by_cases hr : r ∈ D
        · have := congrFun heq (eD ⟨r, hr⟩)
          exact congrArg Fin.val (by simpa [f, eD.symm_apply_apply] using this)
        · have := congrFun (ho1.trans ho2.symm) ⟨r, hr⟩
          exact congrArg Fin.val this
    let eOut : Fin (Fintype.card Out) ≃ Out := (Fintype.equivFin Out).symm
    let a : Fin (Fintype.card Out) → ℝ := fun j => ((slice (eOut j)).card : ℝ)
    have hsum_a : ∑ j : Fin (Fintype.card Out), a j = ((SD D).card : ℝ) := by
      have h1 : ∑ j : Fin (Fintype.card Out), a j = ∑ o : Out, ((slice o).card : ℝ) :=
        Equiv.sum_comp eOut (fun o => ((slice o).card : ℝ))
      rw [h1]
      have hnat : ∑ o : Out, (slice o).card = (SD D).card := by
        rw [Finset.sum_congr rfl fun o _ => hslice_card o]
        exact (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
      exact_mod_cast hnat
    have hslice_bd : ∀ o : Out, ((coveredByFull (slice o)).card : ℝ) ≤
        if ((slice o).card : ℝ) ≤ (n : ℝ) ^ (l - 1) / ((l - 1 : ℕ) : ℝ)
        then (l : ℝ) * (n : ℝ) * ((slice o).card : ℝ) -
          ((l - 1 : ℕ) : ℝ) * ((slice o).card : ℝ) ^ 2 / (n : ℝ) ^ (l - 2)
        else (n : ℝ) ^ l := by
      intro o
      split_ifs with hle
      · have hcard_le : (slice o).card ≤ n ^ (l - 1) := by
          have : (1 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l - 1)
          have h := (le_div_iff₀ (by linarith : (0 : ℝ) < ((l - 1 : ℕ) : ℝ))).mp hle
          have : ((slice o).card : ℝ) ≤ (n : ℝ) ^ (l - 1) := by nlinarith
          exact_mod_cast this
        exact (theorem6_rodemich n l (slice o) hn (by omega : 0 < l) hcard_le).trans_eq (by ring)
      · have : (coveredByFull (slice o)).card ≤ n ^ l := by
          calc (coveredByFull (slice o)).card ≤ (Finset.univ : Finset (Fin l → Fin n)).card :=
                Finset.card_le_univ _
            _ = n ^ l := by simp
        exact_mod_cast this
    calc ((Finset.univ.filter fun y : Fin k → Fin n =>
            ∃ x ∈ SD D, CoversPoint (fun _ => D) x y).card : ℝ)
        ≤ ∑ o : Out, ((coveredByFull (slice o)).card : ℝ) := by exact_mod_cast hcov_card_le
      _ = ∑ j : Fin (Fintype.card Out), ((coveredByFull (slice (eOut j))).card : ℝ) :=
          (Equiv.sum_comp eOut _).symm
      _ ≤ ∑ j : Fin (Fintype.card Out),
            (if a j ≤ (n : ℝ) ^ (l - 1) / ((l - 1 : ℕ) : ℝ)
              then (l : ℝ) * (n : ℝ) * a j - ((l - 1 : ℕ) : ℝ) * (a j) ^ 2 / (n : ℝ) ^ (l - 2)
              else (n : ℝ) ^ l) := Finset.sum_le_sum fun j _ => hslice_bd (eOut j)
      _ ≤ (l : ℝ) * (n : ℝ) * (∑ j : Fin (Fintype.card Out), a j) -
            ((l - 1 : ℕ) : ℝ) * (∑ j : Fin (Fintype.card Out), a j) ^ 2 / (n : ℝ) ^ (k - 2) :=
          piecewise_rodemich_sum hn hl hlk a (fun _ => Nat.cast_nonneg _) hcard_Out
            (by
              rw [hsum_a]
              have hleN : ((SD D).card : ℝ) ≤ (N : ℝ) := by
                rw [← hSeq]; exact_mod_cast Finset.card_filter_le S _
              exact hleN.trans hN_small)
      _ = (l : ℝ) * (n : ℝ) * ((SD D).card : ℝ) -
            ((l - 1 : ℕ) : ℝ) * ((SD D).card : ℝ) ^ 2 / (n : ℝ) ^ (k - 2) := by rw [hsum_a]
  have htot : (n : ℝ) ^ k ≤ (l : ℝ) * (n : ℝ) * (N : ℝ) -
      ((l - 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (C * (n : ℝ) ^ (k - 2)) := by
    have hunion : (Finset.univ : Finset (Fin k → Fin n)) ⊆
        Dirs.biUnion fun D => Finset.univ.filter fun y =>
          ∃ x ∈ SD D, CoversPoint (fun _ => D) x y := by
      intro y _
      obtain ⟨x, hxS, hxy⟩ := hScov y
      refine Finset.mem_biUnion.mpr ⟨dir x,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard x hxS⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, x,
          Finset.mem_filter.mpr ⟨hxS, rfl⟩, hxy⟩⟩
    have hn_le_sum : (n : ℝ) ^ k ≤ ∑ D ∈ Dirs,
        ((Finset.univ.filter fun y : Fin k → Fin n =>
          ∃ x ∈ SD D, CoversPoint (fun _ => D) x y).card : ℝ) := by
      have hnat : n ^ k ≤ ∑ D ∈ Dirs,
          (Finset.univ.filter fun y : Fin k → Fin n =>
            ∃ x ∈ SD D, CoversPoint (fun _ => D) x y).card := by
        calc n ^ k = (Finset.univ : Finset (Fin k → Fin n)).card := by simp
          _ ≤ (Dirs.biUnion _).card := Finset.card_le_card hunion
          _ ≤ _ := Finset.card_biUnion_le
      exact_mod_cast hnat
    have hcs : (N : ℝ) ^ 2 ≤ C * ∑ D ∈ Dirs, ((SD D).card : ℝ) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Dirs) (f := fun D => ((SD D).card : ℝ))
      rwa [hsum_A, hDirs_card] at this
    calc (n : ℝ) ^ k
        ≤ ∑ D ∈ Dirs, ((l : ℝ) * (n : ℝ) * ((SD D).card : ℝ) -
            ((l - 1 : ℕ) : ℝ) * ((SD D).card : ℝ) ^ 2 / (n : ℝ) ^ (k - 2)) :=
          hn_le_sum.trans (Finset.sum_le_sum hcov_bound)
      _ = (l : ℝ) * (n : ℝ) * (N : ℝ) -
            ((l - 1 : ℕ) : ℝ) * (∑ D ∈ Dirs, ((SD D).card : ℝ) ^ 2) / (n : ℝ) ^ (k - 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_A, ← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ (l : ℝ) * (n : ℝ) * (N : ℝ) -
            ((l - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 / C) / (n : ℝ) ^ (k - 2) := by
          have h1 : (N : ℝ) ^ 2 / C ≤ ∑ D ∈ Dirs, ((SD D).card : ℝ) ^ 2 :=
            (div_le_iff₀ hC_pos).mpr (by linarith)
          gcongr
      _ = (l : ℝ) * (n : ℝ) * (N : ℝ) -
            ((l - 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (C * (n : ℝ) ^ (k - 2)) := by
          ring
  have hquad : ((l : ℝ) - 1) * x ^ 2 - C * (l : ℝ) * x + C ≤ 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_ne : (n : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have hpow_k : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by rw [← pow_succ]; congr 1; omega
    have hpow_k2 : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 2) * (n : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have hNeq : (N : ℝ) = x * (n : ℝ) ^ (k - 1) := by dsimp only [x]; field_simp [hpow_ne]
    rw [hNeq, hl1_eq, hpow_k] at htot
    have hscaled : (n : ℝ) ^ k * 1 ≤ (n : ℝ) ^ k * ((l : ℝ) * x - ((l : ℝ) - 1) * x ^ 2 / C) := by
      rw [hpow_k]
      have h1 : (l : ℝ) * (n : ℝ) * (x * (n : ℝ) ^ (k - 1)) =
          (n : ℝ) ^ (k - 1) * (n : ℝ) * ((l : ℝ) * x) := by ring
      have h2 : ((l : ℝ) - 1) * (x * (n : ℝ) ^ (k - 1)) ^ 2 / (C * (n : ℝ) ^ (k - 2)) =
          (n : ℝ) ^ (k - 1) * (n : ℝ) * (((l : ℝ) - 1) * x ^ 2 / C) := by
        rw [hpow_k2]
        have hne2 : (n : ℝ) ^ (k - 2) ≠ 0 := by positivity
        have hneC : C ≠ 0 := ne_of_gt hC_pos
        field_simp [hne2, hneC]
      linarith
    have hcancel : 1 ≤ (l : ℝ) * x - ((l : ℝ) - 1) * x ^ 2 / C :=
      le_of_mul_le_mul_left hscaled (by positivity)
    have := mul_le_mul_of_nonneg_left hcancel (le_of_lt hC_pos)
    have hneC : C ≠ 0 := ne_of_gt hC_pos
    field_simp [hneC] at this
    linarith
  have hsq_pos : 0 < 1 + Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C)) := by positivity
  have hquad_root : ((l : ℝ) - 1) * root ^ 2 - C * (l : ℝ) * root + C = 0 := by
    dsimp only [root]
    set s := Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C))
    have hs_sq : s ^ 2 = 1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C) := Real.sq_sqrt hdisc_nn
    have hne_l : (l : ℝ) ≠ 0 := ne_of_gt hl_pos
    have hne_C : C ≠ 0 := ne_of_gt hC_pos
    have hne_s : 1 + s ≠ 0 := ne_of_gt hsq_pos
    field_simp [hne_l, hne_C, hne_s]
    have hsub : (l : ℝ) ^ 2 * C * s ^ 2 = (l : ℝ) ^ 2 * C - 4 * ((l : ℝ) - 1) := by
      rw [hs_sq]; field_simp [hne_l, hne_C]
    nlinarith
  have hroot_sum : C * (l : ℝ) / ((l : ℝ) - 1) - root ≥ 1 / ((l : ℝ) - 1) := by
    have h1 : 1 ≤ C := Nat.one_le_cast.mpr (Nat.choose_pos hlk)
    have h2 : root ≤ 1 / ((l : ℝ) - 1) := hroot_le_inv
    have h3 : (2 : ℝ) / ((l : ℝ) - 1) ≤ C * (l : ℝ) / ((l : ℝ) - 1) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hl1_pos); nlinarith
    have hsub : (2 : ℝ) / ((l : ℝ) - 1) - 1 / ((l : ℝ) - 1) = 1 / ((l : ℝ) - 1) := by ring
    linarith
  have hx_le_inv : x ≤ 1 / ((l : ℝ) - 1) := by
    dsimp only [x]
    rw [div_le_div_iff₀ (by positivity) hl1_pos]
    rw [hl1_eq] at hN_small
    linarith [(le_div_iff₀ hl1_pos).mp hN_small]
  have hfact : ((l : ℝ) - 1) * (x - root) * (x - (C * (l : ℝ) / ((l : ℝ) - 1) - root)) ≤ 0 := by
    have hid : ((l : ℝ) - 1) * (x - root) * (x - (C * (l : ℝ) / ((l : ℝ) - 1) - root)) =
        (((l : ℝ) - 1) * x ^ 2 - C * (l : ℝ) * x + C) -
        (((l : ℝ) - 1) * root ^ 2 - C * (l : ℝ) * root + C) := by
      have hne : (l : ℝ) - 1 ≠ 0 := ne_of_gt hl1_pos
      field_simp [hne]; ring
    rw [hid, hquad_root, sub_zero]
    exact hquad
  by_contra hlt
  push Not at hlt
  have hneg1 : x - root < 0 := by linarith
  have hneg2 : x - (C * (l : ℝ) / ((l : ℝ) - 1) - root) < 0 := by
    by_cases heq : x = 1 / ((l : ℝ) - 1)
    · have : root < 1 / ((l : ℝ) - 1) := by linarith
      have h1 : 1 < C := by
        have h1' : 1 ≤ C := Nat.one_le_cast.mpr (Nat.choose_pos hlk)
        rcases eq_or_lt_of_le h1' with hC1 | hCgt
        · exfalso
          have hdisc_eq : 1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C) = (((l : ℝ) - 2) / (l : ℝ)) ^ 2 := by
            rw [← hC1]; field_simp [ne_of_gt hl_pos]; ring
          have hsqrt_eq : Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * C)) =
              ((l : ℝ) - 2) / (l : ℝ) := by
            rw [hdisc_eq, Real.sqrt_sq (div_nonneg (by linarith) (le_of_lt hl_pos))]
          have hroot_eq : root = 1 / ((l : ℝ) - 1) := by
            dsimp only [root]; rw [hsqrt_eq]
            have hne_l : (l : ℝ) ≠ 0 := ne_of_gt hl_pos
            have hne_l1 : (l : ℝ) - 1 ≠ 0 := ne_of_gt hl1_pos
            have hden : (l : ℝ) * (1 + ((l : ℝ) - 2) / (l : ℝ)) = 2 * ((l : ℝ) - 1) := by
              field_simp [hne_l]; ring
            rw [hden]; field_simp [hne_l1]
          linarith
        · exact hCgt
      have h3 : (2 : ℝ) / ((l : ℝ) - 1) < C * (l : ℝ) / ((l : ℝ) - 1) := by
        apply div_lt_div_of_pos_right _ hl1_pos; nlinarith
      linarith
    · have hx_lt : x < 1 / ((l : ℝ) - 1) := lt_of_le_of_ne hx_le_inv heq
      linarith
  have hpos : 0 < ((l : ℝ) - 1) * (x - root) * (x - (C * (l : ℝ) / ((l : ℝ) - 1) - root)) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hl1_pos hneg1) hneg2
  linarith

private lemma theorem7_bound (k l : ℕ) (hl : 0 < l) (hlk : l ≤ k) (a : ℝ)
    (ha : Tendsto (fun n : ℕ => (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 a)) :
    2 / ((l : ℝ) * (1 + Real.sqrt (1 - 4 * ((l : ℝ) - 1) /
      ((l : ℝ) ^ 2 * (k.choose l : ℝ))))) ≤ a ∧
    (2 ≤ l → a ≠ 1 / (l : ℝ)) := by
  by_cases hl1 : l = 1
  · subst hl1
    refine ⟨?_, fun h => absurd h (by omega)⟩
    have h1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ (aNum n k 1 : ℝ) / (n : ℝ) ^ (k - 1) := fun n hn => by
      simpa using (aNum_ratio_bounds hn (by omega : 0 < 1) hlk).1
    have hle : (1 : ℝ) ≤ a := ge_of_tendsto ha (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact h1 n hn)
    norm_num; exact hle
  · have hl2 : 2 ≤ l := by omega
    have hlb : 2 / ((l : ℝ) * (1 + Real.sqrt (1 - 4 * ((l : ℝ) - 1) /
        ((l : ℝ) ^ 2 * (k.choose l : ℝ))))) ≤ a :=
      ge_of_tendsto ha (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact aNum_rodemich_lower hn hl2 hlk)
    refine ⟨hlb, fun _ => ?_⟩
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    have hl_ge2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    have hC_pos : (0 : ℝ) < (k.choose l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hlk)
    have hfrac_pos : 0 < 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * (k.choose l : ℝ)) := div_pos (by linarith) (by positivity)
    have hsqrt_lt : Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * (k.choose l : ℝ))) < 1 := by
      have : 1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * (k.choose l : ℝ)) < 1 := by linarith
      calc Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * (k.choose l : ℝ)))
          < Real.sqrt 1 := Real.sqrt_lt_sqrt (by
            have h1 : 1 ≤ (k.choose l : ℝ) := by exact_mod_cast (show 1 ≤ k.choose l from Nat.choose_pos hlk)
            have h2 : 4 * ((l : ℝ) - 1) ≤ (l : ℝ) ^ 2 := by nlinarith
            have h3 : 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * (k.choose l : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; nlinarith
            linarith) this
        _ = 1 := Real.sqrt_one
    have hstrict : 1 / (l : ℝ) < 2 / ((l : ℝ) *
        (1 + Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * (k.choose l : ℝ))))) := by
      have hden_pos : 0 < (l : ℝ) *
          (1 + Real.sqrt (1 - 4 * ((l : ℝ) - 1) / ((l : ℝ) ^ 2 * (k.choose l : ℝ)))) := by positivity
      rw [div_lt_div_iff₀ hl_pos hden_pos]
      nlinarith
    linarith

/-! ## Section 5: Corrected Theorem 11 (Hamming 1-covering bound) and Corollary -/

private lemma hamming_code_cover (p : ℕ) (hp : p.Prime) :
    ∃ C : Finset (Fin (p + 1) → Fin p), C.card = p ^ (p - 1) ∧
      ∀ y : Fin (p + 1) → Fin p, ∃ x ∈ C,
        y = x ∨ ∃ i : Fin (p + 1), ∃ a : Fin p, y = Function.update x i a := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let i0 : Fin (p + 1) := ⟨0, by omega⟩
  let i1 : Fin (p + 1) := ⟨1, by omega⟩
  let mkC : (Fin (p - 1) → Fin p) → (Fin (p + 1) → Fin p) := fun f j =>
    if j.val = 0 then
      ⟨(-(∑ t : Fin (p - 1), ((f t).val : ZMod p))).val, ZMod.val_lt _⟩
    else if j.val = 1 then
      ⟨(-(∑ t : Fin (p - 1), ((t.val + 1 : ℕ) : ZMod p) * ((f t).val : ZMod p))).val, ZMod.val_lt _⟩
    else
      f ⟨j.val - 2, by omega⟩
  have hmem_iff : ∀ x : Fin (p + 1) → Fin p,
      x ∈ Finset.univ.image mkC ↔
        (x i0).val + (∑ t : Fin (p - 1), ((x ⟨t.val + 2, by omega⟩).val : ZMod p)) = 0 ∧
        (x i1).val + (∑ t : Fin (p - 1), ((t.val + 1 : ℕ) : ZMod p) *
          ((x ⟨t.val + 2, by omega⟩).val : ZMod p)) = 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
      have hrest : ∀ t : Fin (p - 1), mkC f ⟨t.val + 2, by omega⟩ = f t := fun t => by
        simp [mkC]
      simp only [hrest, mkC, i0, i1, ↓reduceIte, one_ne_zero, ZMod.natCast_zmod_val, neg_add_cancel,
        and_self]
    · rintro ⟨hs0, hs1⟩
      refine Finset.mem_image.mpr ⟨fun t => x ⟨t.val + 2, by omega⟩, Finset.mem_univ _, ?_⟩
      ext j
      by_cases hj0 : j.val = 0
      · have hj : j = i0 := Fin.ext hj0
        subst hj
        simp only [mkC, i0, ↓reduceIte]
        have h : ((x i0).val : ZMod p) =
            -(∑ t : Fin (p - 1), ((x ⟨t.val + 2, by omega⟩).val : ZMod p)) :=
          eq_neg_of_add_eq_zero_left hs0
        rw [← h, ZMod.val_natCast_of_lt (x i0).isLt]
      · by_cases hj1 : j.val = 1
        · have hj : j = i1 := Fin.ext hj1
          subst hj
          simp only [mkC, i1, one_ne_zero, ↓reduceIte]
          have h : ((x i1).val : ZMod p) =
              -(∑ t : Fin (p - 1), ((t.val + 1 : ℕ) : ZMod p) *
                ((x ⟨t.val + 2, by omega⟩).val : ZMod p)) :=
            eq_neg_of_add_eq_zero_left hs1
          rw [← h, ZMod.val_natCast_of_lt (x i1).isLt]
        · simp only [mkC, hj0, hj1, ↓reduceIte]
          exact congrArg Fin.val (congrArg x (Fin.ext (by change j.val - 2 + 2 = j.val; omega)))
  have hinj : Function.Injective mkC := by
    intro f g h; funext t
    have := congrFun h ⟨t.val + 2, by omega⟩
    simpa [mkC] using this
  refine ⟨Finset.univ.image mkC, ?_, fun y => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · let s0 : ZMod p := ((y i0).val : ZMod p) + ∑ t : Fin (p - 1), ((y ⟨t.val + 2, by omega⟩).val : ZMod p)
    let s1 : ZMod p := ((y i1).val : ZMod p) + ∑ t : Fin (p - 1),
      ((t.val + 1 : ℕ) : ZMod p) * ((y ⟨t.val + 2, by omega⟩).val : ZMod p)
    by_cases hs0 : s0 = 0
    · by_cases hs1 : s1 = 0
      · exact ⟨y, (hmem_iff y).mpr ⟨hs0, hs1⟩, Or.inl rfl⟩
      · let b : Fin p := ⟨(((y i1).val : ZMod p) - s1).val, ZMod.val_lt _⟩
        let x := Function.update y i1 b
        refine ⟨x, (hmem_iff x).mpr ⟨?_, ?_⟩, Or.inr ⟨i1, y i1, by simp [x]⟩⟩
        · have hx0 : x i0 = y i0 := by simp [x, i0, i1, Fin.ext_iff]
          have hxr : ∀ t : Fin (p - 1), x ⟨t.val + 2, by omega⟩ = y ⟨t.val + 2, by omega⟩ := fun t => by
            simp [x, i1, Fin.ext_iff]
          simpa [hx0, hxr] using hs0
        · have hxr : ∀ t : Fin (p - 1), x ⟨t.val + 2, by omega⟩ = y ⟨t.val + 2, by omega⟩ := fun t => by
            simp [x, i1, Fin.ext_iff]
          have hx1 : ((x i1).val : ZMod p) = ((y i1).val : ZMod p) - s1 := by
            simp [x, b, ZMod.natCast_zmod_val]
          simp only [hx1, hxr]; dsimp only [s1]; ring
    · let c : ZMod p := s1 / s0
      by_cases hc0 : c = 0
      · have hs1_0 : s1 = 0 := by
          have := (div_eq_zero_iff.mp hc0)
          exact this.resolve_right hs0
        let b : Fin p := ⟨(((y i0).val : ZMod p) - s0).val, ZMod.val_lt _⟩
        let x := Function.update y i0 b
        refine ⟨x, (hmem_iff x).mpr ⟨?_, ?_⟩, Or.inr ⟨i0, y i0, by simp [x]⟩⟩
        · have hxr : ∀ t : Fin (p - 1), x ⟨t.val + 2, by omega⟩ = y ⟨t.val + 2, by omega⟩ := fun t => by
            simp [x, i0, Fin.ext_iff]
          have hx0 : ((x i0).val : ZMod p) = ((y i0).val : ZMod p) - s0 := by
            simp [x, b, ZMod.natCast_zmod_val]
          simp only [hx0, hxr]; dsimp only [s0]; ring
        · have hx1 : x i1 = y i1 := by simp [x, i0, i1, Fin.ext_iff]
          have hxr : ∀ t : Fin (p - 1), x ⟨t.val + 2, by omega⟩ = y ⟨t.val + 2, by omega⟩ := fun t => by
            simp [x, i0, Fin.ext_iff]
          simpa [hx1, hxr, s1] using hs1_0
      · have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h => hc0 (by
          rw [← ZMod.natCast_zmod_val c, h, Nat.cast_zero])
        have hc_lt : c.val < p := ZMod.val_lt c
        let t0 : Fin (p - 1) := ⟨c.val - 1, by omega⟩
        let j0 : Fin (p + 1) := ⟨t0.val + 2, by omega⟩
        let b : Fin p := ⟨(((y j0).val : ZMod p) - s0).val, ZMod.val_lt _⟩
        let x := Function.update y j0 b
        refine ⟨x, (hmem_iff x).mpr ⟨?_, ?_⟩, Or.inr ⟨j0, y j0, by simp [x]⟩⟩
        · have hx0 : x i0 = y i0 := by simp [x, i0, j0, Fin.ext_iff]
          rw [hx0]
          have hsum : ∑ t : Fin (p - 1), ((x ⟨t.val + 2, by omega⟩).val : ZMod p) =
              (∑ t : Fin (p - 1), ((y ⟨t.val + 2, by omega⟩).val : ZMod p)) - s0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
              ← Finset.add_sum_erase _ (fun t : Fin (p - 1) =>
                ((y ⟨t.val + 2, by omega⟩).val : ZMod p)) (Finset.mem_univ t0)]
            have hrest : ∑ t ∈ Finset.univ.erase t0, ((x ⟨t.val + 2, by omega⟩).val : ZMod p) =
                ∑ t ∈ Finset.univ.erase t0, ((y ⟨t.val + 2, by omega⟩).val : ZMod p) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have hne : (⟨t.val + 2, by omega⟩ : Fin (p + 1)) ≠ j0 := fun heq =>
                (Finset.mem_erase.mp ht).1 (Fin.ext (by have := congrArg Fin.val heq; simp [j0] at this; omega))
              simp [x, hne]
            have hxj : ((x ⟨t0.val + 2, by omega⟩).val : ZMod p) = ((y j0).val : ZMod p) - s0 := by
              simp [x, j0, b, ZMod.natCast_zmod_val]
            rw [hrest, hxj]; simp only [j0]; ring
          rw [hsum]; dsimp only [s0]; ring
        · have hx1 : x i1 = y i1 := by simp [x, i1, j0, Fin.ext_iff]
          rw [hx1]
          have ht0_cast : ((t0.val + 1 : ℕ) : ZMod p) = c := by
            have : t0.val + 1 = c.val := by dsimp only [t0]; omega
            rw [this, ZMod.natCast_zmod_val]
          have hsum : ∑ t : Fin (p - 1), ((t.val + 1 : ℕ) : ZMod p) *
                ((x ⟨t.val + 2, by omega⟩).val : ZMod p) =
              (∑ t : Fin (p - 1), ((t.val + 1 : ℕ) : ZMod p) *
                ((y ⟨t.val + 2, by omega⟩).val : ZMod p)) - c * s0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
              ← Finset.add_sum_erase _ (fun t : Fin (p - 1) =>
                ((t.val + 1 : ℕ) : ZMod p) * ((y ⟨t.val + 2, by omega⟩).val : ZMod p))
                (Finset.mem_univ t0)]
            have hrest : ∑ t ∈ Finset.univ.erase t0, ((t.val + 1 : ℕ) : ZMod p) *
                  ((x ⟨t.val + 2, by omega⟩).val : ZMod p) =
                ∑ t ∈ Finset.univ.erase t0, ((t.val + 1 : ℕ) : ZMod p) *
                  ((y ⟨t.val + 2, by omega⟩).val : ZMod p) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have hne : (⟨t.val + 2, by omega⟩ : Fin (p + 1)) ≠ j0 := fun heq =>
                (Finset.mem_erase.mp ht).1 (Fin.ext (by have := congrArg Fin.val heq; simp [j0] at this; omega))
              simp [x, hne]
            have hxj : ((x ⟨t0.val + 2, by omega⟩).val : ZMod p) = ((y j0).val : ZMod p) - s0 := by
              simp [x, j0, b, ZMod.natCast_zmod_val]
            rw [hrest, hxj, ht0_cast]; simp only [j0]; ring
          rw [hsum]
          have hcs0 : c * s0 = s1 := div_mul_cancel₀ s1 hs0
          rw [hcs0]; dsimp only [s1]; ring

private lemma aNum_prime_hamming_bound (k l p : ℕ) (hl : 0 < l) (hlk : l ≤ k)
    (hp : p.Prime) (hpk : p + 1 ≤ k) (a : ℝ)
    (ha : Tendsto (fun n : ℕ => (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 a)) :
    a ≤ (((p + 1 + l - 1) / l : ℕ) : ℝ) / (p : ℝ) := by
  classical
  have hp_pos : 0 < p := hp.pos
  have hk_pos : 0 < k := by omega
  let t : ℕ := (p + 1 + l - 1) / l
  have ht_pos : 0 < t := Nat.div_pos (by omega) hl
  have htl : p + 1 ≤ t * l := by
    have h1 := Nat.div_add_mod (p + 1 + l - 1) l
    have h2 := Nat.mod_lt (p + 1 + l - 1) hl
    have h3 : l * t + (p + 1 + l - 1) % l = p + 1 + l - 1 := h1
    rw [mul_comm] at h3
    omega
  -- Construct t direction sets of size l covering Fin (p + 1) inside Fin k
  have hdirs_exist : ∃ D : Fin t → Finset (Fin k),
      (∀ s : Fin t, (D s).card = l) ∧
      (∀ i : Fin k, i.val < p + 1 → ∃ s : Fin t, i ∈ D s) := by
    by_cases hlp : l ≤ p + 1
    · let D : Fin t → Finset (Fin k) := fun s =>
        (Finset.univ : Finset (Fin l)).image fun j => ⟨(s.val * l + j.val) % (p + 1), by
          have := Nat.mod_lt (s.val * l + j.val) (by omega : 0 < p + 1); omega⟩
      refine ⟨D, fun s => ?_, fun i hi => ?_⟩
      · have hinj : Function.Injective (fun j : Fin l =>
            (⟨(s.val * l + j.val) % (p + 1), by
              have := Nat.mod_lt (s.val * l + j.val) (by omega : 0 < p + 1); omega⟩ : Fin k)) := by
          intro j1 j2 h
          have hv : (s.val * l + j1.val) % (p + 1) = (s.val * l + j2.val) % (p + 1) :=
            congrArg Fin.val h
          have h1 := j1.isLt
          have h2 := j2.isLt
          by_contra hne
          have hne_v : j1.val ≠ j2.val := fun hv => hne (Fin.ext hv)
          rcases lt_or_gt_of_ne hne_v with hlt | hgt
          · have hd : (p + 1) ∣ (s.val * l + j2.val) - (s.val * l + j1.val) :=
              (Nat.modEq_iff_dvd' (by omega)).mp hv
            rw [show (s.val * l + j2.val) - (s.val * l + j1.val) = j2.val - j1.val by omega] at hd
            have := Nat.le_of_dvd (by omega) hd; omega
          · have hd : (p + 1) ∣ (s.val * l + j1.val) - (s.val * l + j2.val) :=
              (Nat.modEq_iff_dvd' (by omega)).mp hv.symm
            rw [show (s.val * l + j1.val) - (s.val * l + j2.val) = j1.val - j2.val by omega] at hd
            have := Nat.le_of_dvd (by omega) hd; omega
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      · have hs_lt : i.val / l < t := (Nat.div_lt_iff_lt_mul hl).mpr (lt_of_lt_of_le hi htl)
        let s : Fin t := ⟨i.val / l, hs_lt⟩
        let j : Fin l := ⟨i.val % l, Nat.mod_lt _ hl⟩
        refine ⟨s, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩⟩
        ext
        change (i.val / l * l + i.val % l) % (p + 1) = i.val
        rw [mul_comm, Nat.div_add_mod, Nat.mod_eq_of_lt hi]
    · have ht1 : t = 1 := by
        dsimp only [t]
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      let A : Finset (Fin k) := Finset.univ.filter fun i => i.val < p + 1
      have hA_card : A.card = p + 1 := by
        have : A = (Finset.univ : Finset (Fin (p + 1))).image fun j => ⟨j.val, by omega⟩ := by
          ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [this, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.card_fin]
      obtain ⟨D0, hD0card, hD0sup⟩ := exists_finset_card_superset hlk A (by omega)
      refine ⟨fun _ => D0, fun _ => hD0card, fun i hi => ⟨⟨0, ht_pos⟩, hD0sup ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  obtain ⟨D, hDcard, hDcov⟩ := hdirs_exist
  obtain ⟨C, hCcard, hCcov⟩ := hamming_code_cover p hp
  -- Lift C to C' in Fin k -> Fin p
  let C' : Finset (Fin k → Fin p) :=
    Finset.univ.filter fun u => (fun j : Fin (p + 1) => u ⟨j.val, by omega⟩) ∈ C
  have hC'_card : C'.card = p ^ (k - 2) := by
    let e : {u : Fin k → Fin p // (fun j : Fin (p + 1) => u ⟨j.val, by omega⟩) ∈ C} ≃
        ({x // x ∈ C} × (Fin (k - (p + 1)) → Fin p)) :=
      { toFun := fun u =>
          (⟨fun j => u.1 ⟨j.val, by omega⟩, u.2⟩,
           fun r => u.1 ⟨p + 1 + r.val, by omega⟩)
        invFun := fun pair =>
          ⟨fun i => if h : i.val < p + 1 then pair.1.1 ⟨i.val, h⟩
            else pair.2 ⟨i.val - (p + 1), by omega⟩, by
            have : (fun j : Fin (p + 1) =>
                if h : j.val < p + 1 then pair.1.1 ⟨j.val, h⟩
                else pair.2 ⟨j.val - (p + 1), by omega⟩) = pair.1.1 := by
              ext j; simp [j.isLt]
            rw [this]; exact pair.1.2⟩
        left_inv := by
          rintro ⟨u, hu⟩; ext i
          by_cases h : i.val < p + 1
          · simp [h]
          · simp only [h, ↓reduceDIte]; exact congrArg Fin.val (congrArg u (Fin.ext (by change p + 1 + (i.val - (p + 1)) = i.val; omega)))
        right_inv := by
          rintro ⟨⟨c, hc⟩, g⟩
          ext j
          · simp [j.isLt]
          · have : ¬ (p + 1 + j.val < p + 1) := by omega
            simp [this] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
      hCcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add]
    congr 1; have := hp.two_le; omega
  have hstep : ∀ m : ℕ, t ≤ m →
      (aNum (m * p) k l : ℝ) / ((m * p : ℕ) : ℝ) ^ (k - 1) ≤ (t : ℝ) / (p : ℝ) := by
    intro m hm_ge
    have hm_pos : 0 < m := lt_of_lt_of_le ht_pos hm_ge
    have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
    let Vs : Fin t → Finset (Fin k → Fin m) := fun s =>
      Finset.univ.filter fun v => (∑ i : Fin k, ((v i).val : ZMod m)) = (s.val : ZMod m)
    let S' : Finset (Fin k → Fin (m * p)) :=
      (Finset.univ : Finset (Fin t)).biUnion fun s =>
        (C' ×ˢ Vs s).image fun pair => joinCoord pair.1 pair.2
    let dir' : (Fin k → Fin (m * p)) → Finset (Fin k) := fun z =>
      let v := (splitCoord hm_pos z).2
      let sv := (∑ i : Fin k, ((v i).val : ZMod m)).val
      if h : sv < t then D ⟨sv, h⟩ else D ⟨0, ht_pos⟩
    have hcov' : Covers (n := m * p) (k := k) l S' dir' := by
      refine ⟨?_, ?_⟩
      · intro z _
        dsimp only [dir']; split_ifs <;> exact hDcard _
      · intro z
        let u' := (splitCoord hm_pos z).1
        let v' := (splitCoord hm_pos z).2
        let u0 : Fin (p + 1) → Fin p := fun j => u' ⟨j.val, by omega⟩
        obtain ⟨c, hcC, hcu⟩ := hCcov u0
        let u : Fin k → Fin p := fun i =>
          if h : i.val < p + 1 then c ⟨i.val, h⟩ else u' i
        have huC' : u ∈ C' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
          have : (fun j : Fin (p + 1) => u ⟨j.val, by omega⟩) = c := by
            funext j; simp only [u, j.isLt, ↓reduceDIte]
          rw [this]; exact hcC
        obtain ⟨s, i, hiD, hu_upd⟩ :
            ∃ (s : Fin t) (i : Fin k), i ∈ D s ∧ u' = Function.update u i (u' i) := by
          rcases hcu with heq | ⟨j, a, ha⟩
          · have hu_eq : u' = u := by
              funext i
              by_cases h : i.val < p + 1
              · have := congrFun heq ⟨i.val, h⟩
                simp only [u, h, ↓reduceDIte]; simpa [u0] using this
              · simp only [u, h, ↓reduceDIte]
            obtain ⟨s0, hs0⟩ := hDcov ⟨0, hk_pos⟩ (Nat.zero_lt_succ p)
            exact ⟨s0, ⟨0, hk_pos⟩, hs0, by rw [hu_eq]; simp⟩
          · let i0 : Fin k := ⟨j.val, by omega⟩
            obtain ⟨s0, hs0⟩ := hDcov i0 j.isLt
            refine ⟨s0, i0, hs0, ?_⟩
            ext i
            by_cases hi : i = i0
            · subst hi; simp
            · simp only [Function.update_of_ne hi, u]
              by_cases hlt : i.val < p + 1
              · simp only [hlt, ↓reduceDIte]
                have hne_j : (⟨i.val, hlt⟩ : Fin (p + 1)) ≠ j := fun h =>
                  hi (Fin.ext (by simpa [i0] using congrArg Fin.val h))
                have := congrFun ha ⟨i.val, hlt⟩
                simp [u0, hne_j] at this
                exact congrArg Fin.val this
              · simp [hlt]
        obtain ⟨b, hb⟩ := adjust_sum_zmod hm_pos v' i (s.val : ZMod m)
        let v := Function.update v' i b
        have hv_mem : v ∈ Vs s := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hb⟩
        let x := joinCoord u v
        have hx_mem : x ∈ S' :=
          Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
            Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huC', hv_mem⟩, rfl⟩⟩
        have hdir_x : dir' x = D s := by
          simp only [dir', x, splitCoord_joinCoord hm_pos, hb]
          have hsum_v : (∑ i : Fin k, ((v i).val : ZMod m)).val = s.val := by
            rw [hb, ZMod.val_natCast_of_lt (lt_of_lt_of_le s.isLt hm_ge)]
          simp only [hsum_v, dif_pos s.isLt]
        refine ⟨x, hx_mem, Or.inr ⟨i, by rw [hdir_x]; exact hiD, z i, ?_⟩⟩
        ext r
        by_cases hr : r = i
        · subst hr; simp
        · simp only [Function.update_of_ne hr]
          rw [← joinCoord_splitCoord hm_pos z]
          change (u' r).val * m + (v' r).val = (u r).val * m + (v r).val
          have hur := congrFun hu_upd r
          simp only [Function.update_of_ne hr] at hur
          rw [hur]; simp [v, hr]
    have hS'_card : S'.card ≤ t * m ^ (k - 1) * p ^ (k - 2) := by
      calc S'.card
          ≤ ∑ s : Fin t, ((C' ×ˢ Vs s).image fun pair => joinCoord pair.1 pair.2).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ s : Fin t, (C' ×ˢ Vs s).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ s : Fin t, C'.card * (Vs s).card :=
            Finset.sum_congr rfl fun _ _ => Finset.card_product _ _
        _ = ∑ _s : Fin t, p ^ (k - 2) * m ^ (k - 1) :=
            Finset.sum_congr rfl fun s _ => by rw [hC'_card, card_sum_zmod_eq hm_pos hk_pos]
        _ = t * m ^ (k - 1) * p ^ (k - 2) := by simp; ring
    have ha_le : (aNum (m * p) k l : ℝ) ≤ (t : ℝ) * (m : ℝ) ^ (k - 1) * (p : ℝ) ^ (k - 2) := by
      exact_mod_cast (aNum_le_of_covers hcov').trans hS'_card
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hpow_p : (p : ℝ) ^ (k - 1) = (p : ℝ) ^ (k - 2) * (p : ℝ) := by
      rw [← pow_succ]; congr 1; have := hp.two_le; omega
    calc (aNum (m * p) k l : ℝ) / ((m * p : ℕ) : ℝ) ^ (k - 1)
        ≤ ((t : ℝ) * (m : ℝ) ^ (k - 1) * (p : ℝ) ^ (k - 2)) /
            ((m : ℝ) ^ (k - 1) * (p : ℝ) ^ (k - 1)) := by
          rw [Nat.cast_mul, mul_pow]
          exact div_le_div_of_nonneg_right ha_le (by positivity)
      _ = (t : ℝ) / (p : ℝ) := by
          rw [hpow_p]
          have h1 : (m : ℝ) ^ (k - 1) ≠ 0 := by positivity
          have h2 : (p : ℝ) ^ (k - 2) ≠ 0 := by positivity
          have h3 : (p : ℝ) ≠ 0 := ne_of_gt hp_r
          field_simp [h1, h2, h3]
  have hsub : Tendsto (fun m : ℕ => (aNum (m * p) k l : ℝ) / ((m * p : ℕ) : ℝ) ^ (k - 1))
      atTop (𝓝 a) :=
    ha.comp (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.mul_le_mul_right p h)
      fun b => ⟨b, by have := Nat.le_mul_of_pos_right b hp_pos; omega⟩)
  exact le_of_tendsto hsub (by
    filter_upwards [Filter.eventually_ge_atTop t] with m hm
    exact hstep m hm)

private lemma theorem11_limit (l : ℕ) (hl : 0 < l) (f : ℕ → ℝ)
    (hf : ∀ k : ℕ, l ≤ k →
      Tendsto (fun n : ℕ => (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 (f k))) :
    Tendsto f atTop (𝓝 (1 / (l : ℝ))) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N l)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hinv_lt : 1 / (p : ℝ) < ε := by
    have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_trans (le_max_left N l) hp_ge)
    have h1 : 1 / ε < (p : ℝ) := lt_of_lt_of_le hN hNp
    exact (div_lt_iff₀ hp_pos).mpr (by have := (div_lt_iff₀ hε).mp h1; linarith)
  refine ⟨p + 1, fun k hk => ?_⟩
  have hlk : l ≤ k := by have := le_trans (le_max_right N l) hp_ge; omega
  have hlo : 1 / (l : ℝ) ≤ f k := ge_of_tendsto (hf k hlk) (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (aNum_ratio_bounds hn hl hlk).1)
  have hhi : f k ≤ (((p + 1 + l - 1) / l : ℕ) : ℝ) / (p : ℝ) :=
    aNum_prime_hamming_bound k l p hl hlk hp_prime hk (f k) (hf k hlk)
  have hceil_le : (((p + 1 + l - 1) / l : ℕ) : ℝ) ≤ ((p : ℝ) + (l : ℝ)) / (l : ℝ) := by
    have hnat : ((p + 1 + l - 1) / l) * l ≤ p + l := by
      have := Nat.div_mul_le_self (p + 1 + l - 1) l
      omega
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    rw [le_div_iff₀ hl_pos]
    exact_mod_cast hnat
  have hhi' : f k ≤ 1 / (l : ℝ) + 1 / (p : ℝ) := by
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    calc f k ≤ (((p + 1 + l - 1) / l : ℕ) : ℝ) / (p : ℝ) := hhi
      _ ≤ (((p : ℝ) + (l : ℝ)) / (l : ℝ)) / (p : ℝ) :=
          div_le_div_of_nonneg_right hceil_le (le_of_lt hp_pos)
      _ = 1 / (l : ℝ) + 1 / (p : ℝ) := by
          field_simp [ne_of_gt hl_pos, ne_of_gt hp_pos]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Section 6: Packing theorems (`b_{kt,t} = k`, `b_{k,l} ≥ ⌊k/l⌋`, `b_{k,2} = k/2`, `c_{k,k} = 1`, `c_{k,2} = C(k,2)`) -/

private lemma bNum_kt_t_lower {n k t : ℕ} (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) :
    k * n ^ (k * (t - 1)) * (n - 1) ^ (k - 1) ≤ bNum n (k * t) t := by
  classical
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let block : Fin k → Finset (Fin (k * t)) := fun i =>
    Finset.univ.filter fun j => j.val / t = i.val
  have hblock_card : ∀ i : Fin k, (block i).card = t := by
    intro i
    have : block i = (Finset.univ : Finset (Fin t)).image fun r =>
        ⟨i.val * t + r.val, by
          calc i.val * t + r.val < i.val * t + t := Nat.add_lt_add_left r.isLt _
            _ = (i.val + 1) * t := by ring
            _ ≤ k * t := Nat.mul_le_mul_right t i.isLt⟩ := by
      ext j
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        refine ⟨⟨j.val % t, Nat.mod_lt _ ht⟩, ?_⟩
        ext; change i.val * t + j.val % t = j.val
        rw [← h, mul_comm]; exact Nat.div_add_mod j.val t
      · rintro ⟨r, rfl⟩
        change (i.val * t + r.val) / t = i.val
        rw [mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt r.isLt, add_zero]
    rw [this, Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by nlinarith)), Finset.card_fin]
  let bsum : (Fin (k * t) → Fin n) → Fin k → ZMod n := fun x i =>
    ∑ j ∈ block i, ((x j).val : ZMod n)
  let L : Fin k → Finset (Fin (k * t) → Fin n) := fun i =>
    Finset.univ.filter fun x => bsum x i = 0 ∧ ∀ i' : Fin k, i' ≠ i → bsum x i' ≠ 0
  let S : Finset (Fin (k * t) → Fin n) := Finset.univ.biUnion L
  let dir : (Fin (k * t) → Fin n) → Finset (Fin (k * t)) := fun x =>
    if h : ∃ i : Fin k, x ∈ L i then block (Classical.choose h) else ∅
  have hL_disj : ∀ i1 i2 : Fin k, i1 ≠ i2 → Disjoint (L i1) (L i2) := by
    intro i1 i2 hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    have hz := (Finset.mem_filter.mp h1).2.1
    have hnz := (Finset.mem_filter.mp h2).2.2 i1 hne
    exact hnz hz
  have hdir_L : ∀ (i : Fin k) (x : Fin (k * t) → Fin n), x ∈ L i → dir x = block i := by
    intro i x hx
    have hex : ∃ i' : Fin k, x ∈ L i' := ⟨i, hx⟩
    simp only [dir, dif_pos hex]
    have hch := Classical.choose_spec hex
    by_contra hne
    have hci : Classical.choose hex ≠ i := fun h => hne (by rw [h])
    exact (Finset.disjoint_left.mp (hL_disj _ _ hci) hch) hx
  have hpk : Packing1 (n := n) (k := k * t) t S dir := by
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      rw [hdir_L i x hi, hblock_card i]
    · intro x hx y hy hne hcov
      obtain ⟨ix, _, hix⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨iy, _, hiy⟩ := Finset.mem_biUnion.mp hy
      rw [CoversPoint, hdir_L ix x hix] at hcov
      rcases hcov with heq | ⟨j, hjB, a, ha⟩
      · exact hne heq.symm
      · by_cases hsame : ix = iy
        · subst hsame
          have hx0 : bsum x ix = 0 := (Finset.mem_filter.mp hix).2.1
          have hy0 : bsum y ix = 0 := (Finset.mem_filter.mp hiy).2.1
          have hsum_eq : bsum y ix = bsum x ix - ((x j).val : ZMod n) + (a.val : ZMod n) := by
            dsimp only [bsum]
            rw [← Finset.add_sum_erase _ _ hjB, ← Finset.add_sum_erase _ _ hjB]
            have hrest : ∑ r ∈ (block ix).erase j, ((y r).val : ZMod n) =
                ∑ r ∈ (block ix).erase j, ((x r).val : ZMod n) :=
              Finset.sum_congr rfl fun r hr => by rw [ha]; simp [(Finset.mem_erase.mp hr).1]
            rw [hrest, ha]; simp; ring
          have ha_eq : a = x j := by
            have : (a.val : ZMod n) = ((x j).val : ZMod n) := by
              rw [hx0, hy0] at hsum_eq; linear_combination -hsum_eq
            have hv := congrArg ZMod.val this
            rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt (x j).isLt] at hv
            exact Fin.ext hv
          apply hne; rw [ha, ha_eq, Function.update_eq_self]
        · have hsum_iy : bsum y iy = bsum x iy := by
            dsimp only [bsum]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrne : r ≠ j := by
              intro h; subst h
              have h1 := (Finset.mem_filter.mp hjB).2
              have h2 := (Finset.mem_filter.mp hr).2
              exact hsame (Fin.ext (h1.symm.trans h2))
            rw [ha]; simp [hrne]
          have hy0 : bsum y iy = 0 := (Finset.mem_filter.mp hiy).2.1
          have hxnz : bsum x iy ≠ 0 := (Finset.mem_filter.mp hix).2.2 iy (Ne.symm hsame)
          exact hxnz (hsum_iy.symm.trans hy0)
  have hL_card : ∀ i : Fin k, (L i).card = n ^ (k * (t - 1)) * (n - 1) ^ (k - 1) := by
    intro i
    let e : (Fin (k * t) → Fin n) ≃ (Fin k → (Fin t → Fin n)) :=
      { toFun := fun x a b => x ⟨a.val * t + b.val, by
          calc a.val * t + b.val < a.val * t + t := Nat.add_lt_add_left b.isLt _
            _ = (a.val + 1) * t := by ring
            _ ≤ k * t := Nat.mul_le_mul_right t a.isLt⟩
        invFun := fun f j => f ⟨j.val / t, (Nat.div_lt_iff_lt_mul ht).mpr j.isLt⟩
          ⟨j.val % t, Nat.mod_lt _ ht⟩
        left_inv := by
          intro x; funext j; dsimp only; congr 1; apply Fin.ext
          change j.val / t * t + j.val % t = j.val
          rw [mul_comm]; exact Nat.div_add_mod j.val t
        right_inv := by
          intro f; ext a b
          have hd : (a.val * t + b.val) / t = a.val := by
            rw [mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt b.isLt, add_zero]
          have hm : (a.val * t + b.val) % t = b.val := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
          simp [hd, hm] }
    have hbsum_e : ∀ (x : Fin (k * t) → Fin n) (a : Fin k),
        bsum x a = ∑ b : Fin t, ((e x a b).val : ZMod n) := by
      intro x a
      dsimp only [bsum]
      refine Finset.sum_bij (fun j hj => ⟨j.val % t, Nat.mod_lt _ ht⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j1 hj1 j2 hj2 heq
        have hd1 := (Finset.mem_filter.mp hj1).2
        have hd2 := (Finset.mem_filter.mp hj2).2
        have hm := congrArg Fin.val heq
        ext
        dsimp at hm
        calc j1.val = t * (j1.val / t) + j1.val % t := (Nat.div_add_mod j1.val t).symm
          _ = t * (j2.val / t) + j2.val % t := by rw [hd1, hd2, hm]
          _ = j2.val := Nat.div_add_mod j2.val t
      · intro b _
        refine ⟨⟨a.val * t + b.val, by
          calc a.val * t + b.val < a.val * t + t := Nat.add_lt_add_left b.isLt _
            _ = (a.val + 1) * t := by ring
            _ ≤ k * t := Nat.mul_le_mul_right t a.isLt⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change (a.val * t + b.val) / t = a.val
            rw [mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt b.isLt, add_zero]⟩
        · ext; change (a.val * t + b.val) % t = b.val
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      · intro j hj
        have hd := (Finset.mem_filter.mp hj).2
        have hidx : j = ⟨a.val * t + j.val % t, by
          calc a.val * t + j.val % t < a.val * t + t := Nat.add_lt_add_left (Nat.mod_lt _ ht) _
            _ = (a.val + 1) * t := by ring
            _ ≤ k * t := Nat.mul_le_mul_right t a.isLt⟩ := by
          apply Fin.ext; change j.val = a.val * t + j.val % t
          calc j.val = t * (j.val / t) + j.val % t := (Nat.div_add_mod j.val t).symm
            _ = a.val * t + j.val % t := by rw [hd, mul_comm]
        change ((x j).val : ZMod n) = ((x ⟨a.val * t + j.val % t, _⟩).val : ZMod n)
        rw [← hidx]
    let fiber : Fin k → Finset (Fin t → Fin n) := fun a =>
      if a = i then Finset.univ.filter fun v => (∑ b : Fin t, ((v b).val : ZMod n)) = 0
      else Finset.univ.filter fun v => (∑ b : Fin t, ((v b).val : ZMod n)) ≠ 0
    have hcard_fiber : ∀ a : Fin k, (fiber a).card =
        if a = i then n ^ (t - 1) else n ^ (t - 1) * (n - 1) := by
      intro a
      by_cases ha : a = i
      · simp [fiber, ha, card_sum_zmod_eq hn ht 0]
      · simp only [fiber, ha, ↓reduceIte]
        have hcomp : (Finset.univ.filter fun v : Fin t → Fin n =>
              (∑ b : Fin t, ((v b).val : ZMod n)) ≠ 0).card +
            (Finset.univ.filter fun v : Fin t → Fin n =>
              (∑ b : Fin t, ((v b).val : ZMod n)) = 0).card = n ^ t := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t → Fin n)))
            (p := fun v => (∑ b : Fin t, ((v b).val : ZMod n)) ≠ 0)
          simpa [not_not] using this
        rw [card_sum_zmod_eq hn ht 0] at hcomp
        have hpow_t : n ^ t = n ^ (t - 1) * n := by rw [← pow_succ]; congr 1; omega
        rw [hpow_t] at hcomp
        have hmul_sub : n ^ (t - 1) * (n - 1) + n ^ (t - 1) = n ^ (t - 1) * n := by
          calc n ^ (t - 1) * (n - 1) + n ^ (t - 1)
              = n ^ (t - 1) * (n - 1 + 1) := by ring
            _ = n ^ (t - 1) * n := by rw [Nat.sub_add_cancel hn]
        omega
    have hcard_eq : (L i).card = ∏ a : Fin k, (fiber a).card := by
      have h1 : (L i).card = ((Fintype.piFinset fiber)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hz, hnz⟩ := (Finset.mem_filter.mp hx).2
          rw [Fintype.mem_piFinset]
          intro a
          by_cases ha : a = i
          · subst ha; simp only [fiber, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [← hbsum_e]
          · simp only [fiber, ha, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hbsum_e]; exact hnz a ha
        · intro x1 _ x2 _ h; exact e.injective h
        · intro f hf
          rw [Fintype.mem_piFinset] at hf
          refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply f⟩
          · rw [hbsum_e, e.apply_symm_apply]
            have := hf i; simpa [fiber] using this
          · intro a ha
            rw [hbsum_e, e.apply_symm_apply]
            have := hf a; simpa [fiber, ha] using this
      rw [h1, Fintype.card_piFinset]
    rw [hcard_eq]
    calc ∏ a : Fin k, (fiber a).card
        = ∏ a : Fin k, (if a = i then n ^ (t - 1) else n ^ (t - 1) * (n - 1)) :=
          Finset.prod_congr rfl fun a _ => hcard_fiber a
      _ = n ^ (t - 1) * ∏ _a ∈ Finset.univ.erase i, (n ^ (t - 1) * (n - 1)) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          congr 1
          exact Finset.prod_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
      _ = n ^ (t - 1) * (n ^ (t - 1) * (n - 1)) ^ (k - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      _ = n ^ (t - 1) * ((n ^ (t - 1)) ^ (k - 1) * (n - 1) ^ (k - 1)) := by rw [mul_pow]
      _ = n ^ (k * (t - 1)) * (n - 1) ^ (k - 1) := by
          rw [← mul_assoc, ← pow_mul, ← pow_add]
          congr 2; have : 1 + (k - 1) = k := by omega
          calc (t - 1) + (t - 1) * (k - 1) = (1 + (k - 1)) * (t - 1) := by ring
            _ = k * (t - 1) := by rw [this]
  calc k * n ^ (k * (t - 1)) * (n - 1) ^ (k - 1)
      = ∑ _i : Fin k, (n ^ (k * (t - 1)) * (n - 1) ^ (k - 1)) := by simp [mul_assoc]
    _ = ∑ i : Fin k, (L i).card := Finset.sum_congr rfl fun i _ => (hL_card i).symm
    _ = S.card := (Finset.card_biUnion fun i1 _ i2 _ hne => hL_disj i1 i2 hne).symm
    _ ≤ bNum n (k * t) t := le_bNum_of_packing1 hpk

private lemma tendsto_bNum_kt_t (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (bNum n (k * t) t : ℝ) / (n : ℝ) ^ (k * t - 1)) atTop (𝓝 (k : ℝ)) := by
  have hlo : Tendsto (fun n : ℕ => (k : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) ^ (k - 1))
      atTop (𝓝 (k : ℝ)) := by
    have hfrac : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    simpa using tendsto_const_nhds.mul (hfrac.pow (k - 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hbd : (k : ℝ) * (n : ℝ) ^ (k * (t - 1)) * ((n : ℝ) - 1) ^ (k - 1) ≤
        (bNum n (k * t) t : ℝ) := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
      rw [← h1]; exact_mod_cast bNum_kt_t_lower hn hk ht
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hexp : k * (t - 1) + (k - 1) = k * t - 1 := by
      have h1 : k * (t - 1) + k = k * t := by
        calc k * (t - 1) + k = k * ((t - 1) + 1) := by ring
          _ = k * t := by rw [Nat.sub_add_cancel ht]
      omega
    have hpow : (n : ℝ) ^ (k * t - 1) = (n : ℝ) ^ (k * (t - 1)) * (n : ℝ) ^ (k - 1) := by
      rw [← pow_add, hexp]
    rw [hpow]
    calc (k : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) ^ (k - 1)
        = ((k : ℝ) * (n : ℝ) ^ (k * (t - 1)) * ((n : ℝ) - 1) ^ (k - 1)) /
          ((n : ℝ) ^ (k * (t - 1)) * (n : ℝ) ^ (k - 1)) := by
          rw [div_pow]
          have h1 : (n : ℝ) ^ (k * (t - 1)) ≠ 0 := by positivity
          have h2 : (n : ℝ) ^ (k - 1) ≠ 0 := by positivity
          field_simp [h1, h2]
      _ ≤ (bNum n (k * t) t : ℝ) / ((n : ℝ) ^ (k * (t - 1)) * (n : ℝ) ^ (k - 1)) :=
          div_le_div_of_nonneg_right hbd (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h := bNum_ratio_le (n := n) (k := k * t) (l := t) hn ht
    have hkt : ((k * t : ℕ) : ℝ) / (t : ℝ) = (k : ℝ) := by
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)]
    linarith

private lemma bNum_mul_dim_le {n k l : ℕ} (hlk : l ≤ k) :
    n * bNum n k l ≤ bNum n (k + 1) l := by
  classical
  obtain ⟨S, dir, ⟨hScard, hSpk⟩, hSeq⟩ := (bNum_isGreatest n k l).1
  let emb : (Fin k → Fin n) × Fin n → (Fin (k + 1) → Fin n) :=
    fun p => Fin.snoc p.1 p.2
  have hemb_inj : Function.Injective emb := by
    rintro ⟨x1, a1⟩ ⟨x2, a2⟩ h
    have ha : a1 = a2 := by
      have := congrFun h (Fin.last k); simpa [emb, Fin.snoc_last] using this
    have hx : x1 = x2 := by
      funext i; have := congrFun h i.castSucc; simpa [emb, Fin.snoc_castSucc] using this
    exact Prod.ext hx ha
  let S' : Finset (Fin (k + 1) → Fin n) := (S ×ˢ (Finset.univ : Finset (Fin n))).image emb
  let dir' : (Fin (k + 1) → Fin n) → Finset (Fin (k + 1)) := fun z =>
    (dir (Fin.init z)).image Fin.castSucc
  have hpk' : Packing1 (n := n) (k := k + 1) l S' dir' := by
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨⟨x, a⟩, hxa, rfl⟩ := Finset.mem_image.mp hz
      simp only [dir', emb, Fin.init_snoc]
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
      exact hScard x (Finset.mem_product.mp hxa).1
    · intro z1 hz1 z2 hz2 hne hcov
      obtain ⟨⟨x1, a1⟩, hx1a, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨⟨x2, a2⟩, hx2a, rfl⟩ := Finset.mem_image.mp hz2
      have hx1S : x1 ∈ S := (Finset.mem_product.mp hx1a).1
      have hx2S : x2 ∈ S := (Finset.mem_product.mp hx2a).1
      simp only [CoversPoint, dir', emb, Fin.init_snoc] at hcov
      rcases hcov with heq | ⟨j, hj, c, hc⟩
      · exact hne heq.symm
      · obtain ⟨i, hiD, rfl⟩ := Finset.mem_image.mp hj
        have ha_eq : a2 = a1 := by
          have := congrFun hc (Fin.last k)
          have hne_last : Fin.last k ≠ i.castSucc := ne_of_gt (Fin.castSucc_lt_last i)
          simp [hne_last, Fin.snoc_last] at this
          exact this
        have hx_ne : x1 ≠ x2 := fun h => hne (by rw [h, ha_eq])
        apply hSpk x1 hx1S x2 hx2S hx_ne
        refine Or.inr ⟨i, hiD, c, ?_⟩
        funext r
        have hcr := congrFun hc r.castSucc
        by_cases hr : r = i
        · subst hr; simpa [Fin.snoc_castSucc] using hcr
        · have hne_r : r.castSucc ≠ i.castSucc := fun h => hr (Fin.castSucc_injective k h)
          simpa [hr, hne_r, Fin.snoc_castSucc] using hcr
  calc n * bNum n k l = S.card * (Finset.univ : Finset (Fin n)).card := by
        rw [hSeq, Finset.card_fin, mul_comm]
    _ = (S ×ˢ (Finset.univ : Finset (Fin n))).card := (Finset.card_product _ _).symm
    _ = S'.card := (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ bNum n (k + 1) l := le_bNum_of_packing1 hpk'

private lemma bNum_dim_le {n k k' l : ℕ} (hlk : l ≤ k) (hkk' : k ≤ k') :
    n ^ (k' - k) * bNum n k l ≤ bNum n k' l := by
  induction k' with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ k' ih =>
    by_cases h : k = k' + 1
    · subst h; simp
    · have hle : k ≤ k' := by omega
      have h1 := ih hle
      have h2 := bNum_mul_dim_le (n := n) (k := k') (l := l) (hlk.trans hle)
      have hexp : k' + 1 - k = (k' - k) + 1 := by omega
      rw [hexp, pow_succ, mul_comm (n ^ (k' - k)) n, mul_assoc]
      exact (Nat.mul_le_mul_left n h1).trans h2

private lemma bNum_ge_div (k l : ℕ) (hl : 0 < l) (hlk : l ≤ k) (b : ℝ)
    (hb : Tendsto (fun n : ℕ => (bNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 b)) :
    ((k / l : ℕ) : ℝ) ≤ b := by
  let q : ℕ := k / l
  have hq_pos : 0 < q := Nat.div_pos hlk hl
  have hql_le : q * l ≤ k := by rw [mul_comm]; exact Nat.mul_div_le k l
  have hlim_q := tendsto_bNum_kt_t q l hq_pos hl
  refine le_of_tendsto_of_tendsto hlim_q hb ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn_pos
  have hmul : (n : ℝ) ^ (k - q * l) * (bNum n (q * l) l : ℝ) ≤ (bNum n k l : ℝ) := by
    exact_mod_cast bNum_dim_le (n := n) (k := q * l) (k' := k) (l := l)
      (Nat.le_mul_of_pos_left l hq_pos) hql_le
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hexp : (k - q * l) + (q * l - 1) = k - 1 := by
    have : 1 ≤ q * l := Nat.mul_pos hq_pos hl; omega
  have hpow : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - q * l) * (n : ℝ) ^ (q * l - 1) := by
    rw [← pow_add, hexp]
  rw [hpow]
  calc (bNum n (q * l) l : ℝ) / (n : ℝ) ^ (q * l - 1)
      = ((n : ℝ) ^ (k - q * l) * (bNum n (q * l) l : ℝ)) /
        ((n : ℝ) ^ (k - q * l) * (n : ℝ) ^ (q * l - 1)) := by
        have hne : (n : ℝ) ^ (k - q * l) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ (bNum n k l : ℝ) / ((n : ℝ) ^ (k - q * l) * (n : ℝ) ^ (q * l - 1)) :=
        div_le_div_of_nonneg_right hmul (by positivity)

private lemma descFactorial_lower (m r : ℕ) :
    m ^ r ≤ m.descFactorial r + r ^ 2 * m ^ (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    by_cases hm : m < r
    · have : m ^ r ≤ r ^ 2 * m ^ (r - 1) := by
        cases r with
        | zero => omega
        | succ r' =>
          have h1 : m ≤ (r' + 1) ^ 2 := by nlinarith
          have : m ^ (r' + 1) = m ^ r' * m := pow_succ m r'
          rw [this, Nat.add_sub_cancel]
          calc m ^ r' * m ≤ m ^ r' * (r' + 1) ^ 2 := Nat.mul_le_mul_left _ h1
            _ = (r' + 1) ^ 2 * m ^ r' := mul_comm _ _
      calc m ^ r * m ≤ (r ^ 2 * m ^ (r - 1)) * m := Nat.mul_le_mul_right m this
        _ ≤ (r + 1) ^ 2 * m ^ r := by
            cases r with
            | zero => omega
            | succ r' =>
              have : m ^ r' * m = m ^ (r' + 1) := (pow_succ m r').symm
              rw [Nat.add_sub_cancel, mul_assoc, this]
              exact Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ (m - r) * m.descFactorial r + (r + 1) ^ 2 * m ^ r := Nat.le_add_left _ _
    · have hge : r ≤ m := le_of_not_gt hm
      have h1 : m ^ r * (m - r) ≤ (m.descFactorial r + r ^ 2 * m ^ (r - 1)) * (m - r) :=
        Nat.mul_le_mul_right _ ih
      have h2 : m ^ r * m = m ^ r * (m - r) + r * m ^ r := by
        have hm_eq : (m - r) + r = m := Nat.sub_add_cancel hge
        calc m ^ r * m = m ^ r * ((m - r) + r) := by rw [hm_eq]
          _ = m ^ r * (m - r) + r * m ^ r := by ring
      have h3 : r ^ 2 * m ^ (r - 1) * (m - r) + r * m ^ r ≤ (r + 1) ^ 2 * m ^ r := by
        cases r with
        | zero => simp
        | succ r' =>
          have hsub : m - (r' + 1) ≤ m := Nat.sub_le _ _
          have hmul : m ^ r' * (m - (r' + 1)) ≤ m ^ (r' + 1) := by
            rw [pow_succ]; exact Nat.mul_le_mul_left _ hsub
          rw [Nat.add_sub_cancel]
          calc (r' + 1) ^ 2 * m ^ r' * (m - (r' + 1)) + (r' + 1) * m ^ (r' + 1)
              = (r' + 1) ^ 2 * (m ^ r' * (m - (r' + 1))) + (r' + 1) * m ^ (r' + 1) := by ring
            _ ≤ (r' + 1) ^ 2 * m ^ (r' + 1) + (r' + 1) * m ^ (r' + 1) :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hmul) _
            _ = ((r' + 1) ^ 2 + (r' + 1)) * m ^ (r' + 1) := by ring
            _ ≤ (r' + 1 + 1) ^ 2 * m ^ (r' + 1) := Nat.mul_le_mul_right _ (by nlinarith)
      rw [h2, mul_comm ((m - r))]
      calc m ^ r * (m - r) + r * m ^ r
          ≤ (m.descFactorial r + r ^ 2 * m ^ (r - 1)) * (m - r) + r * m ^ r :=
            Nat.add_le_add_right h1 _
        _ = m.descFactorial r * (m - r) + (r ^ 2 * m ^ (r - 1) * (m - r) + r * m ^ r) := by ring
        _ ≤ m.descFactorial r * (m - r) + (r + 1) ^ 2 * m ^ r := Nat.add_le_add_left h3 _

private def bucketConst : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | k + 1 => k ^ 3 + (k + 1) + bucketConst k

private lemma bNum_k_2_step (k : ℕ) (hk : 2 ≤ k) :
    ∀ n : ℕ, 0 < n → (k - 1).factorial ∣ n →
      (k : ℝ) / 2 * (n : ℝ) ^ (k - 1) - (bucketConst k : ℝ) * (n : ℝ) ^ (k - 2) ≤
        (bNum n k 2 : ℝ) := by
  classical
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases hk2 : k' + 1 = 2
    · rw [hk2]
      intro n hn _
      have hdiag : n ≤ bNum n 2 2 := by
        let S : Finset (Fin 2 → Fin n) := (Finset.univ : Finset (Fin n)).image fun a _ => a
        have hp : Packing1 (n := n) (k := 2) 2 S (fun _ => Finset.univ) := by
          refine ⟨fun _ _ => by simp, fun x hx y hy hne hcov => ?_⟩
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
          have hab : a ≠ b := fun h => hne (by rw [h])
          rcases hcov with heq | ⟨i, _, c, hc⟩
          · exact hne heq.symm
          · fin_cases i
            · have := congrFun hc 1; simp at this; exact hab this.symm
            · have := congrFun hc 0; simp at this; exact hab this.symm
        calc n = (Finset.univ : Finset (Fin n)).card := by simp
          _ = S.card := (Finset.card_image_of_injective _ (fun a b h => congrFun h 0)).symm
          _ ≤ bNum n 2 2 := le_bNum_of_packing1 hp
      simp only [Nat.cast_ofNat, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul,
        show 2 - 1 = 1 by omega, pow_one, bucketConst, Nat.cast_zero, zero_mul, sub_zero]
      exact_mod_cast hdiag
    · have hk'_ge2 : 2 ≤ k' := by omega
      intro n hn hdvd
      have hk'_pos : 0 < k' := by omega
      have hfac_dvd : k' ∣ n := dvd_trans (Nat.dvd_factorial hk'_pos (le_refl k')) hdvd
      have hfac_prev : (k' - 1).factorial ∣ n :=
        dvd_trans (Nat.factorial_dvd_factorial (by omega)) hdvd
      let m : ℕ := n / k'
      have hnm : k' * m = n := by rw [mul_comm]; exact Nat.div_mul_cancel hfac_dvd
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, mul_zero] at hnm; omega
      have hm_le_n : m ≤ n := by nlinarith
      -- Bucket partition P of labeled 1-rooks in H_{n, k'}, embedded in H_{n, k' + 1} with last coord < m
      let qOf : (Fin k' → Fin n) → (Fin k' → Fin m) := fun x i =>
        ⟨(x i).val / k', (Nat.div_lt_iff_lt_mul hk'_pos).mpr (by rw [mul_comm, hnm]; exact (x i).isLt)⟩
      have : NeZero k' := ⟨Nat.ne_of_gt hk'_pos⟩
      let rOf : (Fin k' → Fin n) → ZMod k' := fun x =>
        ∑ i : Fin k', (((x i).val % k' : ℕ) : ZMod k')
      let jOf : (Fin k' → Fin n) → Fin k' := fun x =>
        ⟨(rOf x).val, ZMod.val_lt _⟩
      let goodX : Finset (Fin k' → Fin n) :=
        Finset.univ.filter fun x => Function.Injective (qOf x)
      let mkP : (Fin k' → Fin n) → (Fin (k' + 1) → Fin n) := fun x =>
        Fin.snoc x (Fin.castLE hm_le_n (qOf x (jOf x)))
      have hmkP_inj : Function.Injective mkP := by
        intro x1 x2 h; funext i
        have := congrFun h i.castSucc
        simpa [mkP, Fin.snoc_castSucc] using this
      let P : Finset (Fin (k' + 1) → Fin n) := goodX.image mkP
      -- Layers S_layer using optimal packing of H_{n, k'} in last coords m..n-1
      obtain ⟨S0, dir0, ⟨hS0card, hS0pk⟩, hS0eq⟩ := (bNum_isGreatest n k' 2).1
      let upperZ : Finset (Fin n) := Finset.univ.filter fun z => m ≤ z.val
      let mkS : (Fin k' → Fin n) × Fin n → (Fin (k' + 1) → Fin n) :=
        fun p => Fin.snoc p.1 p.2
      have hmkS_inj : Function.Injective mkS := by
        rintro ⟨x1, z1⟩ ⟨x2, z2⟩ h
        have hz : z1 = z2 := by
          have := congrFun h (Fin.last k'); simpa [mkS, Fin.snoc_last] using this
        have hx : x1 = x2 := by
          funext i; have := congrFun h i.castSucc; simpa [mkS, Fin.snoc_castSucc] using this
        exact Prod.ext hx hz
      let S_layer : Finset (Fin (k' + 1) → Fin n) := (S0 ×ˢ upperZ).image mkS
      -- Remove from P any rook whose init lies in S0
      let P_clean : Finset (Fin (k' + 1) → Fin n) :=
        (goodX \ S0).image mkP
      have hdisj_PS : Disjoint P_clean S_layer := by
        refine Finset.disjoint_left.mpr fun w hwP hwS => ?_
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hwP
        obtain ⟨⟨y, z⟩, hyz, heq⟩ := Finset.mem_image.mp hwS
        have hz_last := congrFun heq (Fin.last k')
        simp only [mkS, mkP, Fin.snoc_last] at hz_last
        have hlt : (Fin.castLE hm_le_n (qOf x (jOf x))).val < m := (qOf x (jOf x)).isLt
        have hge : m ≤ z.val := (Finset.mem_filter.mp (Finset.mem_product.mp hyz).2).2
        have := congrArg Fin.val hz_last
        omega
      let dir' : (Fin (k' + 1) → Fin n) → Finset (Fin (k' + 1)) := fun w =>
        if (w (Fin.last k')).val < m then {(jOf (Fin.init w)).castSucc, Fin.last k'}
        else (dir0 (Fin.init w)).image Fin.castSucc
      have hpk_all : Packing1 (n := n) (k := k' + 1) 2 (P_clean ∪ S_layer) dir' := by
        refine ⟨?_, ?_⟩
        · intro w hw
          rcases Finset.mem_union.mp hw with hwP | hwS
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hwP
            have hlt : (mkP x (Fin.last k')).val < m := by
              simp only [mkP, Fin.snoc_last]; exact (qOf x (jOf x)).isLt
            simp only [dir', if_pos hlt]
            exact Finset.card_pair (ne_of_lt (Fin.castSucc_lt_last _))
          · obtain ⟨⟨y, z⟩, hyz, rfl⟩ := Finset.mem_image.mp hwS
            have hge : ¬ (mkS (y, z) (Fin.last k')).val < m := by
              simp only [mkS, Fin.snoc_last]
              exact not_lt_of_ge (Finset.mem_filter.mp (Finset.mem_product.mp hyz).2).2
            simp only [dir', if_neg hge, mkS, Fin.init_snoc]
            rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
            exact hS0card y (Finset.mem_product.mp hyz).1
        · intro w1 hw1 w2 hw2 hne hcov
          rcases Finset.mem_union.mp hw1 with hw1P | hw1S
          · obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hw1P
            have hlt1 : (mkP x1 (Fin.last k')).val < m := by
              simp only [mkP, Fin.snoc_last]; exact (qOf x1 (jOf x1)).isLt
            simp only [CoversPoint, dir', if_pos hlt1, mkP, Fin.init_snoc] at hcov
            rcases hcov with heq | ⟨idx, hidx, c, hc⟩
            · exact hne heq.symm
            · rcases Finset.mem_union.mp hw2 with hw2P | hw2S
              · obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hw2P
                have hx1_inj : Function.Injective (qOf x1) :=
                  (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).2
                have hx2_inj : Function.Injective (qOf x2) :=
                  (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx2).1).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
                rcases hidx with rfl | rfl
                · -- Attacked along (jOf x1).castSucc
                  have hlast : qOf x2 (jOf x2) = qOf x1 (jOf x1) := by
                    have h := congrFun hc (Fin.last k')
                    have hne_l : Fin.last k' ≠ (jOf x1).castSucc :=
                      ne_of_gt (Fin.castSucc_lt_last _)
                    simp [hne_l, mkP, Fin.snoc_last] at h
                    exact Fin.ext (congrArg Fin.val h)
                  have hagree : ∀ i : Fin k', i ≠ jOf x1 → x2 i = x1 i := by
                    intro i hi
                    have h := congrFun hc i.castSucc
                    have hne_i : i.castSucc ≠ (jOf x1).castSucc :=
                      fun heq => hi (Fin.castSucc_injective k' heq)
                    simp [hne_i, mkP, Fin.snoc_castSucc] at h
                    exact h
                  by_cases hj_eq : jOf x2 = jOf x1
                  · have hq_eq : qOf x2 (jOf x1) = qOf x1 (jOf x1) := by
                      have : qOf x2 (jOf x2) = qOf x2 (jOf x1) := congrArg (qOf x2) hj_eq
                      exact this.symm.trans hlast
                    have hdiv_eq : (x2 (jOf x1)).val / k' = (x1 (jOf x1)).val / k' :=
                      congrArg Fin.val hq_eq
                    have hr_eq : rOf x2 = rOf x1 := by
                      have hv := congrArg Fin.val hj_eq
                      exact (ZMod.val_injective k' hv)
                    have hmod_eq : (x2 (jOf x1)).val % k' = (x1 (jOf x1)).val % k' := by
                      dsimp only [rOf] at hr_eq
                      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (jOf x1)),
                        ← Finset.add_sum_erase _ _ (Finset.mem_univ (jOf x1))] at hr_eq
                      have hrest : ∑ i ∈ Finset.univ.erase (jOf x1),
                            (((x2 i).val % k' : ℕ) : ZMod k') =
                          ∑ i ∈ Finset.univ.erase (jOf x1),
                            (((x1 i).val % k' : ℕ) : ZMod k') :=
                        Finset.sum_congr rfl fun i hi => by
                          rw [hagree i (Finset.mem_erase.mp hi).1]
                      rw [hrest] at hr_eq
                      have hzeq := add_right_cancel hr_eq
                      have hv := congrArg ZMod.val hzeq
                      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hk'_pos),
                        ZMod.val_natCast_of_lt (Nat.mod_lt _ hk'_pos)] at hv
                      exact hv
                    have hxj : x2 (jOf x1) = x1 (jOf x1) := by
                      ext
                      calc (x2 (jOf x1)).val
                          = k' * ((x2 (jOf x1)).val / k') + (x2 (jOf x1)).val % k' :=
                            (Nat.div_add_mod _ _).symm
                        _ = k' * ((x1 (jOf x1)).val / k') + (x1 (jOf x1)).val % k' := by
                            rw [hdiv_eq, hmod_eq]
                        _ = (x1 (jOf x1)).val := Nat.div_add_mod _ _
                    have hx_eq : x2 = x1 := by
                      ext i; by_cases hi : i = jOf x1
                      · subst hi; exact congrArg Fin.val hxj
                      · exact congrArg Fin.val (hagree i hi)
                    exact hne (by rw [hx_eq])
                  · have hqj2 : qOf x2 (jOf x2) = qOf x1 (jOf x2) := by
                      simp [qOf, hagree (jOf x2) hj_eq]
                    have heq_j : jOf x2 = jOf x1 := hx1_inj (hqj2.symm.trans hlast)
                    exact hj_eq heq_j
                · -- Attacked along Fin.last k'
                  have hx_eq : x2 = x1 := by
                    ext i
                    have h := congrFun hc i.castSucc
                    have hne_i : i.castSucc ≠ Fin.last k' := ne_of_lt (Fin.castSucc_lt_last i)
                    simp [hne_i, mkP, Fin.snoc_castSucc] at h
                    exact congrArg Fin.val h
                  exact hne (by rw [hx_eq])
              · obtain ⟨⟨y, z⟩, hyz, rfl⟩ := Finset.mem_image.mp hw2S
                simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
                rcases hidx with rfl | rfl
                · have h := congrFun hc (Fin.last k')
                  have hne_l : Fin.last k' ≠ (jOf x1).castSucc :=
                    ne_of_gt (Fin.castSucc_lt_last _)
                  simp [hne_l, mkS, mkP, Fin.snoc_last] at h
                  have hlt : (Fin.castLE hm_le_n (qOf x1 (jOf x1))).val < m := (qOf x1 (jOf x1)).isLt
                  have hge : m ≤ z.val := (Finset.mem_filter.mp (Finset.mem_product.mp hyz).2).2
                  have := congrArg Fin.val h
                  omega
                · have hxy : y = x1 := by
                    ext i
                    have h := congrFun hc i.castSucc
                    have hne_i : i.castSucc ≠ Fin.last k' := ne_of_lt (Fin.castSucc_lt_last i)
                    simp [hne_i, mkS, mkP, Fin.snoc_castSucc] at h
                    exact congrArg Fin.val h
                  have hx1_notS0 : x1 ∉ S0 := (Finset.mem_sdiff.mp hx1).2
                  exact hx1_notS0 (hxy ▸ (Finset.mem_product.mp hyz).1)
          · obtain ⟨⟨y1, z1⟩, hy1z, rfl⟩ := Finset.mem_image.mp hw1S
            have hge1 : ¬ (mkS (y1, z1) (Fin.last k')).val < m := by
              simp only [mkS, Fin.snoc_last]
              exact not_lt_of_ge (Finset.mem_filter.mp (Finset.mem_product.mp hy1z).2).2
            simp only [CoversPoint, dir', if_neg hge1, mkS, Fin.init_snoc] at hcov
            rcases hcov with heq | ⟨idx, hidx, c, hc⟩
            · exact hne heq.symm
            · obtain ⟨i, hiD, rfl⟩ := Finset.mem_image.mp hidx
              rcases Finset.mem_union.mp hw2 with hw2P | hw2S
              · obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hw2P
                have h := congrFun hc (Fin.last k')
                have hne_l : Fin.last k' ≠ i.castSucc := ne_of_gt (Fin.castSucc_lt_last i)
                simp [hne_l, mkS, mkP, Fin.snoc_last] at h
                have hlt : (Fin.castLE hm_le_n (qOf x2 (jOf x2))).val < m := (qOf x2 (jOf x2)).isLt
                have hge : m ≤ z1.val := (Finset.mem_filter.mp (Finset.mem_product.mp hy1z).2).2
                have := congrArg Fin.val h
                omega
              · obtain ⟨⟨y2, z2⟩, hy2z, rfl⟩ := Finset.mem_image.mp hw2S
                have hz_eq : z2 = z1 := by
                  have h := congrFun hc (Fin.last k')
                  have hne_l : Fin.last k' ≠ i.castSucc := ne_of_gt (Fin.castSucc_lt_last i)
                  simp [hne_l, mkS, Fin.snoc_last] at h
                  exact h
                have hy_ne : y1 ≠ y2 := fun h => hne (by rw [h, hz_eq])
                apply hS0pk y1 (Finset.mem_product.mp hy1z).1 y2 (Finset.mem_product.mp hy2z).1 hy_ne
                refine Or.inr ⟨i, hiD, c, ?_⟩
                funext r
                have h := congrFun hc r.castSucc
                by_cases hr : r = i
                · subst hr; simpa [mkS, Fin.snoc_castSucc] using h
                · have hne_r : r.castSucc ≠ i.castSucc := fun heq => hr (Fin.castSucc_injective k' heq)
                  simpa [hr, hne_r, mkS, Fin.snoc_castSucc] using h
      -- Cardinality lower bounds
      have hgood_card : goodX.card = k' ^ k' * m.descFactorial k' := by
        let e : (Fin k' → Fin n) ≃ (Fin k' → Fin m) × (Fin k' → Fin k') :=
          { toFun := fun x => (qOf x, fun i => ⟨(x i).val % k', Nat.mod_lt _ hk'_pos⟩)
            invFun := fun p i => ⟨(p.1 i).val * k' + (p.2 i).val, by
              calc (p.1 i).val * k' + (p.2 i).val < (p.1 i).val * k' + k' :=
                    Nat.add_lt_add_left (p.2 i).isLt _
                _ = ((p.1 i).val + 1) * k' := by ring
                _ ≤ m * k' := Nat.mul_le_mul_right k' (p.1 i).isLt
                _ = n := by rw [mul_comm, hnm]⟩
            left_inv := by
              intro x; ext i; change (x i).val / k' * k' + (x i).val % k' = (x i).val
              rw [mul_comm]; exact Nat.div_add_mod _ _
            right_inv := by
              rintro ⟨q, r⟩; ext i
              · change ((q i).val * k' + (r i).val) / k' = (q i).val
                rw [mul_comm, Nat.mul_add_div hk'_pos, Nat.div_eq_of_lt (r i).isLt, add_zero]
              · change ((q i).val * k' + (r i).val) % k' = (r i).val
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (r i).isLt] }
        let injQ : Finset (Fin k' → Fin m) := Finset.univ.filter fun q => Function.Injective q
        have hinjQ_card : injQ.card = m.descFactorial k' := by
          have : Fintype.card {q : Fin k' → Fin m // Function.Injective q} =
              Fintype.card (Fin k' ↪ Fin m) :=
            Fintype.card_congr
              { toFun := fun q => ⟨q.1, q.2⟩
                invFun := fun f => ⟨f, f.injective⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [← Fintype.card_subtype, this, Fintype.card_embedding_eq,
            Fintype.card_fin, Fintype.card_fin]
        have hbij : goodX.card = (injQ ×ˢ (Finset.univ : Finset (Fin k' → Fin k'))).card := by
          refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩
          · intro x1 _ x2 _ h; exact e.injective h
          · rintro ⟨q, r⟩ hqr
            have hq := (Finset.mem_filter.mp (Finset.mem_product.mp hqr).1).2
            refine ⟨e.symm (q, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply _⟩
            have hfst : qOf (e.symm (q, r)) = q := by
              have := congrArg Prod.fst (e.apply_symm_apply (q, r)); exact this
            rwa [hfst]
        rw [hbij, Finset.card_product, hinjQ_card, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, mul_comm]
      have hS0_le : (S0.card : ℝ) ≤ (k' : ℝ) / 2 * (n : ℝ) ^ (k' - 1) := by
        rw [hS0eq]; have := bNum_ratio_le (n := n) (k := k') (l := 2) hn (by omega : 0 < 2)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ (k' - 1))).mp this
        push_cast at this ⊢; linarith
      have hupper_card : upperZ.card = n - m := by
        have hcomp : upperZ.card + (Finset.univ.filter fun z : Fin n => z.val < m).card = n := by
          have : (Finset.univ.filter fun z : Fin n => ¬ m ≤ z.val) =
              Finset.univ.filter fun z : Fin n => z.val < m := by ext z; simp
          rw [← this, Finset.card_filter_add_card_filter_not]; simp
        have hlt_card : (Finset.univ.filter fun z : Fin n => z.val < m).card = m := by
          have : (Finset.univ.filter fun z : Fin n => z.val < m) =
              (Finset.univ : Finset (Fin m)).image (Fin.castLE hm_le_n) := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hz; exact ⟨⟨z.val, hz⟩, rfl⟩
            · rintro ⟨w, rfl⟩; exact w.isLt
          rw [this, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
            Finset.card_fin]
        omega
      have hgood_lb : (n : ℝ) ^ k' - (k' : ℝ) ^ 3 * (n : ℝ) ^ (k' - 1) ≤ (goodX.card : ℝ) := by
        have hdf : (m : ℝ) ^ k' - (k' : ℝ) ^ 2 * (m : ℝ) ^ (k' - 1) ≤ (m.descFactorial k' : ℝ) := by
          have h := descFactorial_lower m k'
          have hc : (m : ℝ) ^ k' ≤ (m.descFactorial k' : ℝ) + (k' : ℝ) ^ 2 * (m : ℝ) ^ (k' - 1) := by
            exact_mod_cast h
          linarith
        have hmul_k := mul_le_mul_of_nonneg_left hdf (by positivity : (0 : ℝ) ≤ (k' : ℝ) ^ k')
        have hkm : (k' : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hnm
        have hkpow : (k' : ℝ) ^ k' * (m : ℝ) ^ k' = (n : ℝ) ^ k' := by rw [← mul_pow, hkm]
        have hkpow1 : (k' : ℝ) ^ k' * ((k' : ℝ) ^ 2 * (m : ℝ) ^ (k' - 1)) =
            (k' : ℝ) ^ 3 * (n : ℝ) ^ (k' - 1) := by
          have hks : (k' : ℝ) ^ k' = (k' : ℝ) * (k' : ℝ) ^ (k' - 1) := by
            calc (k' : ℝ) ^ k' = (k' : ℝ) ^ ((k' - 1) + 1) := by rw [Nat.sub_add_cancel hk'_pos]
              _ = (k' : ℝ) * (k' : ℝ) ^ (k' - 1) := by rw [pow_succ, mul_comm]
          rw [hks]
          have : (k' : ℝ) ^ (k' - 1) * (m : ℝ) ^ (k' - 1) = (n : ℝ) ^ (k' - 1) := by
            rw [← mul_pow, hkm]
          calc (k' : ℝ) * (k' : ℝ) ^ (k' - 1) * ((k' : ℝ) ^ 2 * (m : ℝ) ^ (k' - 1))
              = (k' : ℝ) ^ 3 * ((k' : ℝ) ^ (k' - 1) * (m : ℝ) ^ (k' - 1)) := by ring
            _ = (k' : ℝ) ^ 3 * (n : ℝ) ^ (k' - 1) := by rw [this]
        rw [hgood_card]; push_cast; linarith
      have hPclean_lb : (goodX.card : ℝ) - (S0.card : ℝ) ≤ (P_clean.card : ℝ) := by
        rw [Finset.card_image_of_injective _ hmkP_inj]
        have hnat : goodX.card ≤ (goodX \ S0).card + S0.card := by
          calc goodX.card ≤ ((goodX \ S0) ∪ S0).card :=
                Finset.card_le_card fun x hx => by
                  by_cases h : x ∈ S0
                  · exact Finset.mem_union_right _ h
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
            _ ≤ (goodX \ S0).card + S0.card := Finset.card_union_le _ _
        have hc : (goodX.card : ℝ) ≤ ((goodX \ S0).card : ℝ) + (S0.card : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hS_lb : ((n : ℝ) - (m : ℝ)) *
          ((k' : ℝ) / 2 * (n : ℝ) ^ (k' - 1) - (bucketConst k' : ℝ) * (n : ℝ) ^ (k' - 2)) ≤
          (S_layer.card : ℝ) := by
        rw [Finset.card_image_of_injective _ hmkS_inj, Finset.card_product, hupper_card, hS0eq]
        rw [mul_comm (bNum n k' 2) (n - m)]
        push_cast [Nat.cast_sub hm_le_n]
        have hih := ih hk'_ge2 n hn hfac_prev
        have hnn : 0 ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hm_le_n)
        exact mul_le_mul_of_nonneg_left hih hnn
      have htotal_card : P_clean.card + S_layer.card ≤ bNum n (k' + 1) 2 := by
        rw [← Finset.card_union_of_disjoint hdisj_PS]
        exact le_bNum_of_packing1 hpk_all
      have hbc_eq : (bucketConst (k' + 1) : ℝ) =
          (k' : ℝ) ^ 3 + ((k' : ℝ) + 1) + (bucketConst k' : ℝ) := by
        have : bucketConst (k' + 1) = k' ^ 3 + (k' + 1) + bucketConst k' := by
          cases k' with
          | zero => omega
          | succ k'' =>
            cases k'' with
            | zero => omega
            | succ k''' => rfl
        rw [this]; push_cast; ring
      have hnm_r : (m : ℝ) = (n : ℝ) / (k' : ℝ) := by
        have hk'_r : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk'_pos)
        have hkm : (k' : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hnm
        field_simp [hk'_r]; linarith
      have hpow_n1 : (n : ℝ) ^ k' = (n : ℝ) * (n : ℝ) ^ (k' - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk'_pos, pow_succ, mul_comm]
      have hpow_n2 : (n : ℝ) ^ (k' - 1) = (n : ℝ) * (n : ℝ) ^ (k' - 2) := by
        conv_lhs => rw [show k' - 1 = (k' - 2) + 1 by omega, pow_succ, mul_comm]
      have hmain_id : (n : ℝ) ^ k' + ((n : ℝ) - (m : ℝ)) * ((k' : ℝ) / 2 * (n : ℝ) ^ (k' - 1)) =
          ((k' + 1 : ℕ) : ℝ) / 2 * (n : ℝ) ^ k' := by
        rw [hnm_r, hpow_n1]
        have hk'_r : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk'_pos)
        push_cast; field_simp [hk'_r]; ring
      have hloss_c : ((n : ℝ) - (m : ℝ)) * ((bucketConst k' : ℝ) * (n : ℝ) ^ (k' - 2)) ≤
          (bucketConst k' : ℝ) * (n : ℝ) ^ (k' - 1) := by
        rw [hpow_n2]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hbc_nn : (0 : ℝ) ≤ (bucketConst k' : ℝ) := Nat.cast_nonneg _
        have hnp_nn : (0 : ℝ) ≤ (n : ℝ) ^ (k' - 2) := by positivity
        have hdiff : (bucketConst k' : ℝ) * ((n : ℝ) * (n : ℝ) ^ (k' - 2)) -
            ((n : ℝ) - (m : ℝ)) * ((bucketConst k' : ℝ) * (n : ℝ) ^ (k' - 2)) =
            (m : ℝ) * ((bucketConst k' : ℝ) * (n : ℝ) ^ (k' - 2)) := by ring
        have hnn : 0 ≤ (m : ℝ) * ((bucketConst k' : ℝ) * (n : ℝ) ^ (k' - 2)) := by positivity
        linarith
      have hS0_loss : (k' : ℝ) / 2 * (n : ℝ) ^ (k' - 1) ≤ ((k' : ℝ) + 1) * (n : ℝ) ^ (k' - 1) := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ (k' - 1) := by positivity
        have : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
        nlinarith
      have htot_r : (P_clean.card : ℝ) + (S_layer.card : ℝ) ≤ (bNum n (k' + 1) 2 : ℝ) := by
        exact_mod_cast htotal_card
      simp only [Nat.add_sub_cancel] at *
      rw [show k' + 1 - 2 = k' - 1 by omega, hbc_eq]
      nlinarith

private lemma tendsto_bNum_k_2 (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (bNum n k 2 : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 ((k : ℝ) / 2)) := by
  obtain ⟨b, hb⟩ := exists_tendsto_bNum k 2 (by omega) hk
  suffices hbeq : b = (k : ℝ) / 2 by rwa [hbeq] at hb
  have hhi : b ≤ (k : ℝ) / 2 := le_of_tendsto hb (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simpa using bNum_ratio_le (n := n) (k := k) (l := 2) hn (by omega))
  let M : ℕ := (k - 1).factorial
  have hM_pos : 0 < M := Nat.factorial_pos _
  have hsub : Tendsto (fun t : ℕ =>
      (bNum ((t + 1) * M) k 2 : ℝ) / (((t + 1) * M : ℕ) : ℝ) ^ (k - 1)) atTop (𝓝 b) :=
    hb.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b h => Nat.mul_le_mul_right M (by omega))
      fun b => ⟨b, by have := Nat.le_mul_of_pos_right (b + 1) hM_pos; omega⟩)
  have hlo_seq : Tendsto (fun t : ℕ =>
      (k : ℝ) / 2 - (bucketConst k : ℝ) / (((t + 1) * M : ℕ) : ℝ)) atTop (𝓝 ((k : ℝ) / 2)) := by
    have h1 : Tendsto (fun t : ℕ =>
        (bucketConst k : ℝ) / (((t + 1) * M : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_atTop_of_monotone (fun a b h => Nat.mul_le_mul_right M (by omega))
            fun b => ⟨b, by have := Nat.le_mul_of_pos_right (b + 1) hM_pos; omega⟩))
    simpa using tendsto_const_nhds.sub h1
  have hlo : (k : ℝ) / 2 ≤ b := le_of_tendsto_of_tendsto' hlo_seq hsub fun t => by
    let n := (t + 1) * M
    have hn_pos : 0 < n := Nat.mul_pos (by omega) hM_pos
    have hdvd : (k - 1).factorial ∣ n := dvd_mul_left M (t + 1)
    have hstep := bNum_k_2_step k hk n hn_pos hdvd
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hpow : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 2) * (n : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    calc (k : ℝ) / 2 - (bucketConst k : ℝ) / (n : ℝ)
        = ((k : ℝ) / 2 * (n : ℝ) ^ (k - 1) - (bucketConst k : ℝ) * (n : ℝ) ^ (k - 2)) /
          (n : ℝ) ^ (k - 1) := by
          rw [hpow]
          have h1 : (n : ℝ) ^ (k - 2) ≠ 0 := by positivity
          have h2 : (n : ℝ) ≠ 0 := ne_of_gt hn_r
          field_simp [h1, h2]
      _ ≤ (bNum n k 2 : ℝ) / (n : ℝ) ^ (k - 1) :=
          div_le_div_of_nonneg_right hstep (by positivity)
  linarith

private lemma tendsto_cNum_k_k (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (cNum n k k : ℝ) / (n : ℝ) ^ (k - 2)) atTop (𝓝 1) := by
  by_cases hk2 : k = 2
  · subst hk2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hhi : cNum n 2 2 ≤ 1 := by simpa using cNum_ratio_le hn (by omega : 2 ≤ 2) (k := 2)
    have hlo : 1 ≤ cNum n 2 2 := by
      let S1 : Finset (Fin 2 → Fin n) := {fun _ => ⟨0, hn⟩}
      have hp : Packing2 (n := n) (k := 2) 2 S1 (fun _ => Finset.univ) :=
        ⟨fun _ _ => by simp, fun x hx y hy _ _ _ => by
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]⟩
      simpa [S1] using le_cNum_of_packing2 hp
    have heq : cNum n 2 2 = 1 := le_antisymm hhi hlo
    simp [heq]
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨c, hc⟩ := exists_tendsto_cNum k k hk (le_refl k)
    suffices hceq : c = 1 by rwa [hceq] at hc
    have hhi : c ≤ 1 := le_of_tendsto hc (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have h := cNum_ratio_le (n := n) (k := k) (l := k) hn hk
      have hch : ((k.choose 2 : ℕ) : ℝ) / ((k.choose 2 : ℕ) : ℝ) = 1 :=
        div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk)))
      linarith)
    let M : ℕ := (k - 2).factorial
    have hM_pos : 0 < M := Nat.factorial_pos _
    have hsub : Tendsto (fun t : ℕ =>
        (cNum (M * t + 1) k k : ℝ) / ((M * t + 1 : ℕ) : ℝ) ^ (k - 2)) atTop (𝓝 c) :=
      hc.comp (Filter.tendsto_atTop_atTop_of_monotone
        (fun a b h => Nat.add_le_add_right (Nat.mul_le_mul_left M h) 1)
        fun b => ⟨b, by have := Nat.le_mul_of_pos_left b hM_pos; omega⟩)
    have hlo : 1 ≤ c := ge_of_tendsto hsub (Filter.Eventually.of_forall fun t => by
      let m := M * t + 1
      have hm_pos : 0 < m := by omega
      have hcop : Nat.Coprime m M := by
        have : Nat.Coprime (1 + M * t) M := by simp [Nat.coprime_add_mul_right_left]
        simpa [m, add_comm] using this
      obtain ⟨C, hCcard, hCdist⟩ := mds_code hk3 hm_pos hcop
      have hp : Packing2 (n := m) (k := k) k C (fun _ => Finset.univ) := by
        refine ⟨fun _ _ => by simp, fun x hx y hy z hxz hyz => ?_⟩
        by_contra hne
        have h1 := hCdist x hx y hy hne
        have h2 := diff_card_le_two_of_common_cover hxz hyz
        omega
      have hle : m ^ (k - 2) ≤ cNum m k k := by rw [← hCcard]; exact le_cNum_of_packing2 hp
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hle)
    linarith

private lemma cNum_k_2_lower {n k : ℕ} (hk : 2 ≤ k) (hn : k * (k - 1) < n) :
    k.choose 2 * (n - k * (k - 1)) ^ (k - 2) ≤ cNum n k 2 := by
  classical
  let B := k * (k - 1)
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  have hval_lt : ∀ p ∈ pairs, 2 * p.1.val + 1 + p.2.val * (p.2.val - 1) < B := by
    rintro ⟨i, j⟩ hp
    have hij : i.val < j.val := (Finset.mem_filter.mp hp).2
    have hj_lt : j.val < k := j.isLt
    have hj1 : j.val ≤ k - 1 := by omega
    have hi1 : i.val + 1 ≤ j.val := by omega
    have hstep1 : 2 * i.val + 1 + j.val * (j.val - 1) < (j.val + 1) * j.val := by
      cases hjv : j.val with
      | zero => omega
      | succ j' =>
        simp only [Nat.add_sub_cancel]
        have hi' : i.val ≤ j' := by omega
        nlinarith
    exact lt_of_lt_of_le hstep1 (Nat.mul_le_mul (by omega) hj1)
  let codeA : Fin k × Fin k → ℕ := fun p => 2 * p.1.val + p.2.val * (p.2.val - 1)
  let codeB : Fin k × Fin k → ℕ := fun p => 2 * p.1.val + 1 + p.2.val * (p.2.val - 1)
  have hcode_disj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1 ≠ p2 →
      codeA p1 ≠ codeA p2 ∧ codeA p1 ≠ codeB p2 ∧ codeB p1 ≠ codeA p2 ∧ codeB p1 ≠ codeB p2 := by
    rintro ⟨i1, j1⟩ hp1 ⟨i2, j2⟩ hp2 hne
    have h1 : i1.val < j1.val := (Finset.mem_filter.mp hp1).2
    have h2 : i2.val < j2.val := (Finset.mem_filter.mp hp2).2
    have hdiv_inj : ∀ a b : Fin k × Fin k, a ∈ pairs → b ∈ pairs →
        (codeA a = codeA b ∨ codeA a = codeB b ∨ codeB a = codeA b ∨ codeB a = codeB b) →
        a = b := by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb hor
      have ha' : a1.val < a2.val := (Finset.mem_filter.mp ha).2
      have hb' : b1.val < b2.val := (Finset.mem_filter.mp hb).2
      have hj_eq : a2.val = b2.val := by
        by_contra hjne
        wlog hlt : a2.val < b2.val generalizing a1 a2 b1 b2
        · exact this b1 b2 a1 a2 hb ha (by tauto) hb' ha' (Ne.symm hjne)
            (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hjne))
        have hup : codeB (a1, a2) < b2.val * (b2.val - 1) := by
          have ha2_le : a2.val + 1 ≤ b2.val := by omega
          calc 2 * a1.val + 1 + a2.val * (a2.val - 1)
              ≤ 2 * (a2.val - 1) + 1 + a2.val * (a2.val - 1) := by omega
            _ < (a2.val + 1) * a2.val := by
                have hpos : 1 ≤ a2.val := by omega
                zify [hpos]; nlinarith
            _ ≤ b2.val * (b2.val - 1) := Nat.mul_le_mul ha2_le (by omega)
        dsimp only [codeA, codeB] at hor hup
        omega
      have hi_eq : a1.val = b1.val := by
        dsimp only [codeA, codeB] at hor; rw [hj_eq] at hor; omega
      exact Prod.ext (Fin.ext hi_eq) (Fin.ext hj_eq)
    refine ⟨fun h => hne (hdiv_inj _ _ hp1 hp2 (Or.inl h)),
            fun h => hne (hdiv_inj _ _ hp1 hp2 (Or.inr (Or.inl h))),
            fun h => hne (hdiv_inj _ _ hp1 hp2 (Or.inr (Or.inr (Or.inl h)))),
            fun h => hne (hdiv_inj _ _ hp1 hp2 (Or.inr (Or.inr (Or.inr h))))⟩
  let A : Fin k × Fin k → Finset (Fin k → Fin n) := fun p =>
    Finset.univ.filter fun x =>
      (x p.1).val = codeA p ∧ (x p.2).val = codeB p ∧
      ∀ r : Fin k, r ≠ p.1 → r ≠ p.2 → B ≤ (x r).val
  have hA_disj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1 ≠ p2 → Disjoint (A p1) (A p2) := by
    intro p1 hp1 p2 hp2 hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨h1a, h1b, h1out⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨h2a, h2b, h2out⟩ := (Finset.mem_filter.mp h2).2
    have hlt1 : codeB p1 < B := hval_lt p1 hp1
    have hlt1a : codeA p1 < B := by dsimp only [codeA, codeB] at hlt1 ⊢; omega
    have hdisj := hcode_disj p1 hp1 p2 hp2 hne
    by_cases h11 : p1.1 = p2.1
    · rw [h11] at h1a; exact hdisj.1 (h1a.symm.trans h2a)
    · by_cases h12 : p1.1 = p2.2
      · rw [h12] at h1a; exact hdisj.2.1 (h1a.symm.trans h2b)
      · have := h2out p1.1 h11 h12; omega
  let S : Finset (Fin k → Fin n) := pairs.biUnion A
  let dir : (Fin k → Fin n) → Finset (Fin k) := fun x =>
    if h : ∃ p ∈ pairs, x ∈ A p then {(Classical.choose h).1, (Classical.choose h).2} else ∅
  have hdir_A : ∀ p ∈ pairs, ∀ x ∈ A p, dir x = {p.1, p.2} := by
    intro p hp x hx
    have hex : ∃ p' ∈ pairs, x ∈ A p' := ⟨p, hp, hx⟩
    simp only [dir, dif_pos hex]
    obtain ⟨hp', hx'⟩ := Classical.choose_spec hex
    by_cases heq : Classical.choose hex = p
    · rw [heq]
    · exact absurd hx (Finset.disjoint_left.mp (hA_disj _ hp' p hp heq) hx')
  have hpk : Packing2 (n := n) (k := k) 2 S dir := by
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp, hxA⟩ := Finset.mem_biUnion.mp hx
      rw [hdir_A p hp x hxA]
      exact Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)
    · intro x hx y hy z hxz hyz
      obtain ⟨p1, hp1, hxA⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨p2, hp2, hyA⟩ := Finset.mem_biUnion.mp hy
      have hdist_le := diff_card_le_two_of_common_cover hxz hyz
      rw [CoversPoint, hdir_A p1 hp1 x hxA] at hxz
      rw [CoversPoint, hdir_A p2 hp2 y hyA] at hyz
      obtain ⟨h1a, h1b, h1out⟩ := (Finset.mem_filter.mp hxA).2
      obtain ⟨h2a, h2b, h2out⟩ := (Finset.mem_filter.mp hyA).2
      by_cases hpeq : p1 = p2
      · subst hpeq
        ext r
        by_cases hr1 : r = p1.1
        · subst hr1; exact h1a.trans h2a.symm
        · by_cases hr2 : r = p1.2
          · subst hr2; exact h1b.trans h2b.symm
          · have hxz_r : x r = z r := by
              rcases hxz with rfl | ⟨i, hi, a, ha⟩
              · rfl
              · have : r ≠ i := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                  rcases hi with rfl | rfl <;> assumption
                rw [ha]; simp [this]
            have hyz_r : y r = z r := by
              rcases hyz with rfl | ⟨i, hi, a, ha⟩
              · rfl
              · have : r ≠ i := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                  rcases hi with rfl | rfl <;> assumption
                rw [ha]; simp [this]
            exact congrArg Fin.val (hxz_r.trans hyz_r.symm)
      · exfalso
        have hlt1b : codeB p1 < B := hval_lt p1 hp1
        have hlt1a : codeA p1 < B := by dsimp only [codeA, codeB] at hlt1b ⊢; omega
        have hlt2b : codeB p2 < B := hval_lt p2 hp2
        have hlt2a : codeA p2 < B := by dsimp only [codeA, codeB] at hlt2b ⊢; omega
        have hdisj := hcode_disj p1 hp1 p2 hp2 hpeq
        have hdiff_mem : ∀ r : Fin k, r ∈ ({p1.1, p1.2, p2.1, p2.2} : Finset (Fin k)) → x r ≠ y r := by
          intro r hr heq
          have hv := congrArg Fin.val heq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · by_cases ha : p1.1 = p2.1
            · rw [ha] at h1a hv; exact hdisj.1 (h1a.symm.trans (hv.trans h2a))
            · by_cases hb : p1.1 = p2.2
              · rw [hb] at h1a hv; exact hdisj.2.1 (h1a.symm.trans (hv.trans h2b))
              · have := h2out p1.1 ha hb; omega
          · by_cases ha : p1.2 = p2.1
            · rw [ha] at h1b hv; exact hdisj.2.2.1 (h1b.symm.trans (hv.trans h2a))
            · by_cases hb : p1.2 = p2.2
              · rw [hb] at h1b hv; exact hdisj.2.2.2 (h1b.symm.trans (hv.trans h2b))
              · have := h2out p1.2 ha hb; omega
          · by_cases ha : p2.1 = p1.1
            · rw [ha] at h2a hv; exact hdisj.1 (h1a.symm.trans (hv.trans h2a))
            · by_cases hb : p2.1 = p1.2
              · rw [hb] at h2a hv; exact hdisj.2.2.1 (h1b.symm.trans (hv.trans h2a))
              · have := h1out p2.1 ha hb; omega
          · by_cases ha : p2.2 = p1.1
            · rw [ha] at h2b hv; exact hdisj.2.1 (h1a.symm.trans (hv.trans h2b))
            · by_cases hb : p2.2 = p1.2
              · rw [hb] at h2b hv; exact hdisj.2.2.2 (h1b.symm.trans (hv.trans h2b))
              · have := h1out p2.2 ha hb; omega
        have h3_card : 3 ≤ ({p1.1, p1.2, p2.1, p2.2} : Finset (Fin k)).card := by
          have hp1_ne : p1.1 ≠ p1.2 := ne_of_lt (Finset.mem_filter.mp hp1).2
          have hp2_ne : p2.1 ≠ p2.2 := ne_of_lt (Finset.mem_filter.mp hp2).2
          have hl1 := (Finset.mem_filter.mp hp1).2
          have hl2 := (Finset.mem_filter.mp hp2).2
          by_cases h21a : p2.1 = p1.1
          · have h22a : p2.2 ≠ p1.1 := by intro h; exact hp2_ne (h21a.trans h.symm)
            have h22b : p2.2 ≠ p1.2 := by intro h; exact hpeq (Prod.ext h21a.symm h.symm)
            have hsub : ({p2.2, p1.1, p1.2} : Finset (Fin k)) ⊆ {p1.1, p1.2, p2.1, p2.2} := by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · rcases Finset.mem_insert.mp hr with rfl | hr
                · exact Finset.mem_insert_self _ _
                · rw [Finset.mem_singleton.mp hr]
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have hcard : ({p2.2, p1.1, p1.2} : Finset (Fin k)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by
                intro hm; rcases Finset.mem_insert.mp hm with h | h
                · exact h22a h
                · exact h22b (Finset.mem_singleton.mp h)), Finset.card_pair hp1_ne]
            exact hcard ▸ Finset.card_le_card hsub
          · by_cases h21b : p2.1 = p1.2
            · have h22a : p2.2 ≠ p1.1 := by intro h; rw [h21b, h] at hl2; exact lt_asymm hl1 hl2
              have h22b : p2.2 ≠ p1.2 := by intro h; exact hp2_ne (h21b.trans h.symm)
              have hsub : ({p2.2, p1.1, p1.2} : Finset (Fin k)) ⊆ {p1.1, p1.2, p2.1, p2.2} := by
                intro r hr
                rcases Finset.mem_insert.mp hr with rfl | hr
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                · rcases Finset.mem_insert.mp hr with rfl | hr
                  · exact Finset.mem_insert_self _ _
                  · rw [Finset.mem_singleton.mp hr]
                    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              have hcard : ({p2.2, p1.1, p1.2} : Finset (Fin k)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by
                  intro hm; rcases Finset.mem_insert.mp hm with h | h
                  · exact h22a h
                  · exact h22b (Finset.mem_singleton.mp h)), Finset.card_pair hp1_ne]
              exact hcard ▸ Finset.card_le_card hsub
            · have hsub : ({p2.1, p1.1, p1.2} : Finset (Fin k)) ⊆ {p1.1, p1.2, p2.1, p2.2} := by
                intro r hr
                rcases Finset.mem_insert.mp hr with rfl | hr
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                · rcases Finset.mem_insert.mp hr with rfl | hr
                  · exact Finset.mem_insert_self _ _
                  · rw [Finset.mem_singleton.mp hr]
                    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              have hcard : ({p2.1, p1.1, p1.2} : Finset (Fin k)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by
                  intro hm; rcases Finset.mem_insert.mp hm with h | h
                  · exact h21a h
                  · exact h21b (Finset.mem_singleton.mp h)), Finset.card_pair hp1_ne]
              exact hcard ▸ Finset.card_le_card hsub
        have hle := Finset.card_le_card (s := ({p1.1, p1.2, p2.1, p2.2} : Finset (Fin k)))
          (t := Finset.univ.filter fun r => x r ≠ y r)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, hdiff_mem r hr⟩)
        exact absurd (h3_card.trans (hle.trans hdist_le)) (by omega)
  have hA_card : ∀ p ∈ pairs, (A p).card = (n - B) ^ (k - 2) := by
    intro p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    have hltB : codeB p < B := hval_lt p hp
    have hltA : codeA p < B := by dsimp only [codeA, codeB] at hltB ⊢; omega
    let e : {x : Fin k → Fin n // x ∈ A p} ≃
        ({r : Fin k // r ≠ p.1 ∧ r ≠ p.2} → Fin (n - B)) :=
      { toFun := fun x r => ⟨(x.1 r.1).val - B, by
          have := (Finset.mem_filter.mp x.2).2.2.2 r.1 r.2.1 r.2.2
          have := (x.1 r.1).isLt; omega⟩
        invFun := fun f =>
          ⟨fun r =>
            if h1 : r = p.1 then ⟨codeA p, lt_trans hltA hn⟩
            else if h2 : r = p.2 then ⟨codeB p, lt_trans hltB hn⟩
            else ⟨B + (f ⟨r, h1, h2⟩).val, by have := (f ⟨r, h1, h2⟩).isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp [hne.symm], fun r h1 h2 => by
              simp [h1, h2]⟩⟩
        left_inv := by
          rintro ⟨x, hx⟩; ext r
          obtain ⟨hxa, hxb, hout⟩ := (Finset.mem_filter.mp hx).2
          by_cases h1 : r = p.1
          · subst h1; simp [hxa]
          · by_cases h2 : r = p.2
            · subst h2; simp [h1, hxb]
            · simp [h1, h2]; have := hout r h1 h2; omega
        right_inv := by
          intro f; ext ⟨r, h1, h2⟩
          simp [h1, h2] }
    have hsub_eq : (A p).card = Fintype.card {x : Fin k → Fin n // x ∈ A p} :=
      (Fintype.card_coe (A p)).symm
    rw [hsub_eq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    congr 1
    have hc : Fintype.card {r : Fin k // r ≠ p.1 ∧ r ≠ p.2} =
        Fintype.card {r : Fin k // r ∉ ({p.1, p.2} : Finset (Fin k))} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun r => by simp)
    rw [hc, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hne]
  have hcard_pairs : pairs.card = k.choose 2 := by
    have : pairs.card = ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩
      · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have hlt1 := (Finset.mem_filter.mp h1).2
        have hlt2 := (Finset.mem_filter.mp h2).2
        have ha1 : a1 ∈ ({a2, b2} : Finset (Fin k)) := by rw [← heq]; simp
        have hb1 : b1 ∈ ({a2, b2} : Finset (Fin k)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
        rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
        · exact absurd hlt1 (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
        · exact absurd hlt1 (lt_irrefl _)
      · intro R hR
        obtain ⟨_, hRcard⟩ := Finset.mem_powersetCard.mp hR
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hRcard
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [this, Finset.card_powersetCard, Finset.card_fin]
  calc k.choose 2 * (n - B) ^ (k - 2)
      = ∑ _p ∈ pairs, (n - B) ^ (k - 2) := by rw [Finset.sum_const, smul_eq_mul, hcard_pairs]
    _ = ∑ p ∈ pairs, (A p).card := Finset.sum_congr rfl fun p hp => (hA_card p hp).symm
    _ = S.card := (Finset.card_biUnion hA_disj).symm
    _ ≤ cNum n k 2 := le_cNum_of_packing2 hpk

private lemma tendsto_cNum_k_2 (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (cNum n k 2 : ℝ) / (n : ℝ) ^ (k - 2)) atTop (𝓝 ((k.choose 2 : ℕ) : ℝ)) := by
  let B := k * (k - 1)
  have hlo : Tendsto (fun n : ℕ =>
      ((k.choose 2 : ℕ) : ℝ) * (((n : ℝ) - (B : ℝ)) / (n : ℝ)) ^ (k - 2))
      atTop (𝓝 ((k.choose 2 : ℕ) : ℝ)) := by
    have hfrac : Tendsto (fun n : ℕ => ((n : ℝ) - (B : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (B : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    simpa using tendsto_const_nhds.mul (hfrac.pow (k - 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (B + 1)] with n hn
    have hlt : B < n := by omega
    have hbd : ((k.choose 2 : ℕ) : ℝ) * ((n : ℝ) - (B : ℝ)) ^ (k - 2) ≤ (cNum n k 2 : ℝ) := by
      have hsub : ((n - B : ℕ) : ℝ) = (n : ℝ) - (B : ℝ) := Nat.cast_sub (le_of_lt hlt)
      rw [← hsub]; exact_mod_cast cNum_k_2_lower hk hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ((k.choose 2 : ℕ) : ℝ) * (((n : ℝ) - (B : ℝ)) / (n : ℝ)) ^ (k - 2)
        = (((k.choose 2 : ℕ) : ℝ) * ((n : ℝ) - (B : ℝ)) ^ (k - 2)) / (n : ℝ) ^ (k - 2) := by
          rw [div_pow]; ring
      _ ≤ (cNum n k 2 : ℝ) / (n : ℝ) ^ (k - 2) :=
          div_le_div_of_nonneg_right hbd (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h := cNum_ratio_le (n := n) (k := k) (l := 2) hn (by omega)
    simpa using h

end OMA.P_arxiv_1801_10607_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_10607_c2.main :=
  ⟨OMA.P_arxiv_1801_10607_c2.theorem2_spherePacking,
   OMA.P_arxiv_1801_10607_c2.theorem3_singleton,
   fun k l hl hlk => ⟨OMA.P_arxiv_1801_10607_c2.exists_tendsto_aNum k l hl hlk, OMA.P_arxiv_1801_10607_c2.exists_tendsto_bNum k l hl hlk⟩,
   OMA.P_arxiv_1801_10607_c2.exists_tendsto_cNum,
   OMA.P_arxiv_1801_10607_c2.theorem6_rodemich,
   OMA.P_arxiv_1801_10607_c2.theorem7_bound,
   ⟨OMA.P_arxiv_1801_10607_c2.aNum_prime_hamming_bound,
    OMA.P_arxiv_1801_10607_c2.theorem11_limit⟩,
   ⟨OMA.P_arxiv_1801_10607_c2.tendsto_bNum_kt_t,
    OMA.P_arxiv_1801_10607_c2.bNum_ge_div,
    OMA.P_arxiv_1801_10607_c2.tendsto_bNum_k_2⟩,
   fun k hk => ⟨OMA.P_arxiv_1801_10607_c2.tendsto_cNum_k_k k hk,
                OMA.P_arxiv_1801_10607_c2.tendsto_cNum_k_2 k hk⟩⟩
