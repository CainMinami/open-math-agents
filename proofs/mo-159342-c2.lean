import OMAStatements.S_mo_159342_c2

namespace OMA.S_mo_159342_c2

private lemma sum_pos_fin (n : ℕ) (hn : 1 ≤ n) :
    ∑ a : Fin n, (if 0 < a.val then (1 : ℕ) else 0) = n - 1 := by
  rw [← Finset.card_filter]
  have h : Finset.univ.filter (fun a : Fin n => 0 < a.val) = Finset.univ.erase ⟨0, hn⟩ := by
    ext a
    have ha := a.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
      and_true]
    omega
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma sum_lt_pred_fin (n : ℕ) (hn : 1 ≤ n) :
    ∑ a : Fin n, (if a.val + 1 < n then (1 : ℕ) else 0) = n - 1 := by
  rw [← Finset.card_filter]
  have h : Finset.univ.filter (fun a : Fin n => a.val + 1 < n) =
      Finset.univ.erase ⟨n - 1, by omega⟩ := by
    ext a
    have ha := a.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
      and_true]
    omega
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma grid_degree {A B C : ℕ} (v : Fin A × Fin B × Fin C) :
    (gridGraph A B C).degree v =
      (if 0 < v.1.val then 1 else 0) + (if v.1.val + 1 < A then 1 else 0) +
      (if 0 < v.2.1.val then 1 else 0) + (if v.2.1.val + 1 < B then 1 else 0) +
      (if 0 < v.2.2.val then 1 else 0) + (if v.2.2.val + 1 < C then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases v with ⟨a, b, c⟩
  let S1 := Finset.univ.filter (fun u : Fin A × Fin B × Fin C =>
    u.1.val + 1 = a.val ∧ u.2.1 = b ∧ u.2.2 = c)
  let S2 := Finset.univ.filter (fun u : Fin A × Fin B × Fin C =>
    a.val + 1 = u.1.val ∧ u.2.1 = b ∧ u.2.2 = c)
  let S3 := Finset.univ.filter (fun u : Fin A × Fin B × Fin C =>
    u.1 = a ∧ u.2.1.val + 1 = b.val ∧ u.2.2 = c)
  let S4 := Finset.univ.filter (fun u : Fin A × Fin B × Fin C =>
    u.1 = a ∧ b.val + 1 = u.2.1.val ∧ u.2.2 = c)
  let S5 := Finset.univ.filter (fun u : Fin A × Fin B × Fin C =>
    u.1 = a ∧ u.2.1 = b ∧ u.2.2.val + 1 = c.val)
  let S6 := Finset.univ.filter (fun u : Fin A × Fin B × Fin C =>
    u.1 = a ∧ u.2.1 = b ∧ c.val + 1 = u.2.2.val)
  have hunion : (gridGraph A B C).neighborFinset (a, b, c) =
      S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 := by
    ext ⟨a', b', c'⟩
    simp only [SimpleGraph.mem_neighborFinset, S1, S2, S3, S4, S5, S6,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    change (((a.val + 1 = a'.val ∨ a'.val + 1 = a.val) ∧ b = b' ∧ c = c') ∨
      (a = a' ∧ (b.val + 1 = b'.val ∨ b'.val + 1 = b.val) ∧ c = c') ∨
      (a = a' ∧ b = b' ∧ (c.val + 1 = c'.val ∨ c'.val + 1 = c.val))) ↔ _
    constructor
    · rintro (⟨h1 | h1, h2, h3⟩ | ⟨h1, h2 | h2, h3⟩ | ⟨h1, h2, h3 | h3⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2.symm, h3.symm⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2.symm, h3.symm⟩))))
      · exact Or.inl (Or.inl (Or.inr ⟨h1.symm, h2, h3.symm⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1.symm, h2, h3.symm⟩)))
      · exact Or.inr ⟨h1.symm, h2.symm, h3⟩
      · exact Or.inl (Or.inr ⟨h1.symm, h2.symm, h3⟩)
    · rintro (((((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨Or.inr h1, h2.symm, h3.symm⟩
      · exact Or.inl ⟨Or.inl h1, h2.symm, h3.symm⟩
      · exact Or.inr (Or.inl ⟨h1.symm, Or.inr h2, h3.symm⟩)
      · exact Or.inr (Or.inl ⟨h1.symm, Or.inl h2, h3.symm⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, Or.inr h3⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, Or.inl h3⟩)
  have hcard1 : S1.card = if 0 < a.val then 1 else 0 := by
    split_ifs with h
    · have heq : S1 = {(⟨a.val - 1, by omega⟩, b, c)} := by
        ext ⟨a', b', c'⟩
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, Fin.ext_iff]
        omega
      rw [heq]; simp
    · have heq : S1 = ∅ := by
        ext ⟨a', b', c'⟩
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        omega
      rw [heq]; simp
  have hcard2 : S2.card = if a.val + 1 < A then 1 else 0 := by
    split_ifs with h
    · have heq : S2 = {(⟨a.val + 1, h⟩, b, c)} := by
        ext ⟨a', b', c'⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, Fin.ext_iff]
        omega
      rw [heq]; simp
    · have heq : S2 = ∅ := by
        ext ⟨a', b', c'⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        omega
      rw [heq]; simp
  have hcard3 : S3.card = if 0 < b.val then 1 else 0 := by
    split_ifs with h
    · have heq : S3 = {(a, ⟨b.val - 1, by omega⟩, c)} := by
        ext ⟨a', b', c'⟩
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, Fin.ext_iff]
        omega
      rw [heq]; simp
    · have heq : S3 = ∅ := by
        ext ⟨a', b', c'⟩
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        omega
      rw [heq]; simp
  have hcard4 : S4.card = if b.val + 1 < B then 1 else 0 := by
    split_ifs with h
    · have heq : S4 = {(a, ⟨b.val + 1, h⟩, c)} := by
        ext ⟨a', b', c'⟩
        simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, Fin.ext_iff]
        omega
      rw [heq]; simp
    · have heq : S4 = ∅ := by
        ext ⟨a', b', c'⟩
        simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        omega
      rw [heq]; simp
  have hcard5 : S5.card = if 0 < c.val then 1 else 0 := by
    split_ifs with h
    · have heq : S5 = {(a, b, ⟨c.val - 1, by omega⟩)} := by
        ext ⟨a', b', c'⟩
        simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, Fin.ext_iff]
        omega
      rw [heq]; simp
    · have heq : S5 = ∅ := by
        ext ⟨a', b', c'⟩
        simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        omega
      rw [heq]; simp
  have hcard6 : S6.card = if c.val + 1 < C then 1 else 0 := by
    split_ifs with h
    · have heq : S6 = {(a, b, ⟨c.val + 1, h⟩)} := by
        ext ⟨a', b', c'⟩
        simp only [S6, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, Fin.ext_iff]
        omega
      rw [heq]; simp
    · have heq : S6 = ∅ := by
        ext ⟨a', b', c'⟩
        simp only [S6, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        omega
      rw [heq]; simp
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> [rw [h2.1] at h1; rw [h2.1] at h1] <;> omega
  have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ((⟨h1, _, _⟩ | ⟨h1, _, _⟩) | ⟨_, h1, _⟩)
    · rw [h2.1] at h1; omega
    · rw [h2.1] at h1; omega
    · omega
  have hd12345 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4) S5 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [S1, S2, S3, S4, S5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (((⟨h1, _, _⟩ | ⟨h1, _, _⟩) | ⟨_, h1, _⟩) | ⟨_, h1, _⟩)
    · rw [h2.1] at h1; omega
    · rw [h2.1] at h1; omega
    · rw [h2.2.1] at h1; omega
    · rw [h2.2.1] at h1; omega
  have hd123456 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [S1, S2, S3, S4, S5, S6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ((((⟨h1, _, _⟩ | ⟨h1, _, _⟩) | ⟨_, h1, _⟩) | ⟨_, h1, _⟩) | ⟨_, _, h1⟩)
    · rw [h2.1] at h1; omega
    · rw [h2.1] at h1; omega
    · rw [h2.2.1] at h1; omega
    · rw [h2.2.1] at h1; omega
    · omega
  rw [hunion, Finset.card_union_of_disjoint hd123456, Finset.card_union_of_disjoint hd12345,
    Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, hcard1, hcard2, hcard3, hcard4, hcard5, hcard6]

private lemma grid_degree_le_six {A B C : ℕ} (v : Fin A × Fin B × Fin C) :
    (gridGraph A B C).degree v ≤ 6 := by
  rw [grid_degree]
  split_ifs <;> omega

private lemma part1 (A B C : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (c : Fin A × Fin B × Fin C → Bool) :
    sameColorEdges c + diffColorEdges c =
      (A - 1) * B * C + A * (B - 1) * C + A * B * (C - 1) := by
  have hsum_edges : sameColorEdges c + diffColorEdges c = (gridGraph A B C).edgeFinset.card := by
    unfold sameColorEdges diffColorEdges
    have hcomp : ∀ e : Sym2 (Fin A × Fin B × Fin C),
        (Sym2.lift ⟨fun u v => c u != c v, fun u v => by simp [bne_comm]⟩ e = true) ↔
        ¬ (Sym2.lift ⟨fun u v => c u == c v, fun u v => by simp [eq_comm]⟩ e = true) := by
      intro e
      induction e using Sym2.ind with
      | _ u v => simp
    have heq : (gridGraph A B C).edgeFinset.filter
        (fun e => Sym2.lift ⟨fun u v => c u != c v, fun u v => by simp [bne_comm]⟩ e) =
        (gridGraph A B C).edgeFinset.filter
        (fun e => ¬ (Sym2.lift ⟨fun u v => c u == c v, fun u v => by simp [eq_comm]⟩ e = true)) := by
      ext e
      simp only [Finset.mem_filter, hcomp]
    rw [heq]
    exact Finset.card_filter_add_card_filter_not _
  rw [hsum_edges]
  have hhand := (gridGraph A B C).sum_degrees_eq_twice_card_edges
  have hdeg_sum : ∑ v : Fin A × Fin B × Fin C, (gridGraph A B C).degree v =
      2 * ((A - 1) * B * C + A * (B - 1) * C + A * B * (C - 1)) := by
    simp_rw [grid_degree]
    simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
    have hA1 : ∑ a : Fin A, ∑ _b : Fin B, ∑ _c : Fin C, (if 0 < a.val then (1 : ℕ) else 0) =
        (A - 1) * B * C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, sum_pos_fin A hA]; ring
    have hA2 : ∑ a : Fin A, ∑ _b : Fin B, ∑ _c : Fin C, (if a.val + 1 < A then (1 : ℕ) else 0) =
        (A - 1) * B * C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, sum_lt_pred_fin A hA]; ring
    have hB1 : ∑ _a : Fin A, ∑ b : Fin B, ∑ _c : Fin C, (if 0 < b.val then (1 : ℕ) else 0) =
        A * (B - 1) * C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, sum_pos_fin B hB]; ring
    have hB2 : ∑ _a : Fin A, ∑ b : Fin B, ∑ _c : Fin C, (if b.val + 1 < B then (1 : ℕ) else 0) =
        A * (B - 1) * C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, sum_lt_pred_fin B hB]; ring
    have hC1 : ∑ _a : Fin A, ∑ _b : Fin B, ∑ c : Fin C, (if 0 < c.val then (1 : ℕ) else 0) =
        A * B * (C - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        sum_pos_fin C hC]; ring
    have hC2 : ∑ _a : Fin A, ∑ _b : Fin B, ∑ c : Fin C, (if c.val + 1 < C then (1 : ℕ) else 0) =
        A * B * (C - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        sum_lt_pred_fin C hC]; ring
    rw [hA1, hA2, hB1, hB2, hC1, hC2]
    ring
  omega

private lemma diffColorEdges_le_six_mul {A B C : ℕ} (c : Fin A × Fin B × Fin C → Bool) (b : Bool) :
    diffColorEdges c ≤ 6 * (Finset.univ.filter (fun v => c v = b)).card := by
  let Vb := Finset.univ.filter (fun v : Fin A × Fin B × Fin C => c v = b)
  let E2 := (gridGraph A B C).edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => c u != c v, fun u v => by simp [bne_comm]⟩ e)
  have hsub : E2 ⊆ Vb.biUnion (fun v => (gridGraph A B C).incidenceFinset v) := by
    intro e he
    simp only [E2, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, bne_iff_ne, ne_eq] at he
      rcases he with ⟨hadj, hne⟩
      by_cases hu : c u = b
      · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
          (SimpleGraph.mem_incidenceFinset _ u _).mpr ⟨hadj, Sym2.mem_mk_left u v⟩⟩
      · have hv : c v = b := by cases h1 : c u <;> cases h2 : c v <;> cases b <;> simp_all
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩,
          (SimpleGraph.mem_incidenceFinset _ v _).mpr ⟨hadj, Sym2.mem_mk_right u v⟩⟩
  calc diffColorEdges c = E2.card := rfl
    _ ≤ (Vb.biUnion (fun v => (gridGraph A B C).incidenceFinset v)).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ Vb, ((gridGraph A B C).incidenceFinset v).card := Finset.card_biUnion_le
    _ = ∑ v ∈ Vb, (gridGraph A B C).degree v := by
        refine Finset.sum_congr rfl fun v _ => SimpleGraph.card_incidenceFinset_eq_degree _ v
    _ ≤ ∑ _v ∈ Vb, 6 := Finset.sum_le_sum fun v _ => grid_degree_le_six v
    _ = 6 * Vb.card := by simp [mul_comm]

private lemma part2 (A B C : ℕ) (_hA : 1 ≤ A) (_hB : 1 ≤ B) (_hC : 1 ≤ C)
    (c : Fin A × Fin B × Fin C → Bool) :
    let k1 := (Finset.univ.filter (fun v => c v = true)).card
    let k2 := (Finset.univ.filter (fun v => c v = false)).card
    diffColorEdges c ≤ 6 * min k1 k2 := by
  dsimp only
  have h1 := diffColorEdges_le_six_mul c true
  have h2 := diffColorEdges_le_six_mul c false
  rcases le_total (Finset.univ.filter (fun v => c v = true)).card
      (Finset.univ.filter (fun v => c v = false)).card with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

private lemma part3 (A k : ℕ) (hA : 1 ≤ A) (hk : k ≤ A) :
    (Finset.univ.filter (fun S : Finset (Fin A) => S.card = k ∧ S.image Fin.rev = S)).card =
      if Even A then (if Even k then (A / 2).choose (k / 2) else 0)
      else (A / 2).choose (k / 2) := by
  let m := A / 2
  let incl : Fin m → Fin A := fun i => ⟨i.val, by omega⟩
  let revIncl : Fin m → Fin A := fun i => (incl i).rev
  have hincl_inj : Function.Injective incl := fun i j h => Fin.ext (congrArg (fun x : Fin A => x.val) h)
  have hrevIncl_inj : Function.Injective revIncl := Fin.rev_injective.comp hincl_inj
  have hmem_rev : ∀ (S : Finset (Fin A)), S.image Fin.rev = S →
      ∀ x : Fin A, x ∈ S ↔ x.rev ∈ S := by
    intro S hS x
    constructor
    · intro hx; rw [← hS]; exact Finset.mem_image_of_mem Fin.rev hx
    · intro hx
      have : x.rev.rev ∈ S := by rw [← hS]; exact Finset.mem_image_of_mem Fin.rev hx
      simpa using this
  let proj : Finset (Fin A) → Finset (Fin m) := fun S => Finset.univ.filter (fun i => incl i ∈ S)
  split_ifs with hAeven hkeven
  · -- A even, k even
    have hA2 : A = 2 * m := by obtain ⟨r, rfl⟩ := hAeven; omega
    let lift : Finset (Fin m) → Finset (Fin A) := fun T => T.image incl ∪ T.image revIncl
    have hbij : Finset.univ.filter (fun S : Finset (Fin A) => S.card = k ∧ S.image Fin.rev = S) =
        ((Finset.univ : Finset (Fin m)).powersetCard (k / 2)).image lift := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hcard, hrev⟩
        refine ⟨proj S, ?_, ?_⟩
        · have hdisj : Disjoint ((proj S).image incl) ((proj S).image revIncl) := by
            rw [Finset.disjoint_left]
            rintro x hx1 hx2
            simp only [Finset.mem_image] at hx1 hx2
            obtain ⟨i, _, rfl⟩ := hx1
            obtain ⟨j, _, hj⟩ := hx2
            have := congrArg (fun x : Fin A => x.val) hj
            simp [incl, revIncl, Fin.rev] at this
            omega
          have hS_eq : S = lift (proj S) := by
            ext x
            simp only [lift, proj, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            by_cases hx : x.val < m
            · constructor
              · intro h; left; exact ⟨⟨x.val, hx⟩, h, rfl⟩
              · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, hi'⟩)
                · exact hi
                · have := congrArg (fun x : Fin A => x.val) hi'
                  simp [incl, revIncl, Fin.rev] at this; omega
            · have hx' : x.rev.val < m := by simp [Fin.rev]; omega
              constructor
              · intro h; right
                exact ⟨⟨x.rev.val, hx'⟩, (hmem_rev S hrev x).mp h,
                  by ext; simp [incl, revIncl, Fin.rev]; omega⟩
              · rintro (⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩)
                · have := congrArg (fun x : Fin A => x.val) hi'; simp [incl] at this; omega
                · rw [← hi']; exact (hmem_rev S hrev (incl i)).mp hi
          have hc : S.card = 2 * (proj S).card := by
            conv_lhs => rw [hS_eq]
            dsimp only [lift]
            rw [Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ hincl_inj,
              Finset.card_image_of_injective _ hrevIncl_inj]
            omega
          omega
        · ext x
          simp only [lift, proj, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases hx : x.val < m
          · constructor
            · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, hi'⟩)
              · exact hi
              · have := congrArg (fun x : Fin A => x.val) hi'
                simp [incl, revIncl, Fin.rev] at this; omega
            · intro h; left; exact ⟨⟨x.val, hx⟩, h, rfl⟩
          · have hx' : x.rev.val < m := by simp [Fin.rev]; omega
            constructor
            · rintro (⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩)
              · have := congrArg (fun x : Fin A => x.val) hi'; simp [incl] at this; omega
              · rw [← hi']; exact (hmem_rev S hrev (incl i)).mp hi
            · intro h; right
              exact ⟨⟨x.rev.val, hx'⟩, (hmem_rev S hrev x).mp h,
                by ext; simp [incl, revIncl, Fin.rev]; omega⟩
      · rintro ⟨T, hT, rfl⟩
        have hdisj : Disjoint (T.image incl) (T.image revIncl) := by
          rw [Finset.disjoint_left]
          rintro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          obtain ⟨i, _, rfl⟩ := hx1
          obtain ⟨j, _, hj⟩ := hx2
          have := congrArg (fun x : Fin A => x.val) hj
          simp [incl, revIncl, Fin.rev] at this
          omega
        refine ⟨?_, ?_⟩
        · dsimp only [lift]
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ hincl_inj,
            Finset.card_image_of_injective _ hrevIncl_inj, hT]
          obtain ⟨r, rfl⟩ := hkeven
          omega
        · ext x
          simp only [lift, Finset.mem_image, Finset.mem_union]
          constructor
          · rintro ⟨y, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩), rfl⟩
            · right; exact ⟨i, hi, rfl⟩
            · left; exact ⟨i, hi, by simp [revIncl]⟩
          · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
            · exact ⟨revIncl i, Or.inr ⟨i, hi, rfl⟩, by simp [revIncl]⟩
            · exact ⟨incl i, Or.inl ⟨i, hi, rfl⟩, rfl⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp [Finset.card_powersetCard, m]
    · intro T1 T2 hT
      ext i
      have h1 : incl i ∈ lift T1 ↔ incl i ∈ lift T2 := by rw [hT]
      simp only [lift, Finset.mem_union, Finset.mem_image] at h1
      have hno : ∀ T : Finset (Fin m), ¬ ∃ j ∈ T, revIncl j = incl i := by
        rintro T ⟨j, _, hj⟩
        have := congrArg (fun x : Fin A => x.val) hj
        simp [incl, revIncl, Fin.rev] at this
        omega
      simpa [hno T1, hno T2, hincl_inj.eq_iff] using h1
  · -- A even, k odd
    have hA2 : A = 2 * m := by obtain ⟨r, rfl⟩ := hAeven; omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro S _ ⟨hcard, hrev⟩
    have hdisj : Disjoint ((proj S).image incl) ((proj S).image revIncl) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      obtain ⟨i, _, rfl⟩ := hx1
      obtain ⟨j, _, hj⟩ := hx2
      have := congrArg (fun x : Fin A => x.val) hj
      simp [incl, revIncl, Fin.rev] at this
      omega
    have hS_eq : S = (proj S).image incl ∪ (proj S).image revIncl := by
      ext x
      simp only [proj, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hx : x.val < m
      · constructor
        · intro h; left; exact ⟨⟨x.val, hx⟩, h, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, hi'⟩)
          · exact hi
          · have := congrArg (fun x : Fin A => x.val) hi'
            simp [incl, revIncl, Fin.rev] at this; omega
      · have hx' : x.rev.val < m := by simp [Fin.rev]; omega
        constructor
        · intro h; right
          exact ⟨⟨x.rev.val, hx'⟩, (hmem_rev S hrev x).mp h,
            by ext; simp [incl, revIncl, Fin.rev]; omega⟩
        · rintro (⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩)
          · have := congrArg (fun x : Fin A => x.val) hi'; simp [incl] at this; omega
          · rw [← hi']; exact (hmem_rev S hrev (incl i)).mp hi
    have hc : S.card = 2 * (proj S).card := by
      conv_lhs => rw [hS_eq]
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hincl_inj,
        Finset.card_image_of_injective _ hrevIncl_inj]
      omega
    exact hkeven ⟨(proj S).card, by omega⟩
  · -- A odd
    have hA2 : A = 2 * m + 1 := by
      rw [Nat.not_even_iff_odd] at hAeven
      obtain ⟨r, rfl⟩ := hAeven
      omega
    let mid : Fin A := ⟨m, by omega⟩
    have hmid_rev : mid.rev = mid := by ext; simp [mid, Fin.rev]; omega
    let lift : Finset (Fin m) → Finset (Fin A) := fun T =>
      T.image incl ∪ T.image revIncl ∪ (if Odd k then {mid} else ∅)
    have hbij : Finset.univ.filter (fun S : Finset (Fin A) => S.card = k ∧ S.image Fin.rev = S) =
        ((Finset.univ : Finset (Fin m)).powersetCard (k / 2)).image lift := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hdisj_T : ∀ T : Finset (Fin m),
          Disjoint (T.image incl) (T.image revIncl) ∧
          Disjoint (T.image incl ∪ T.image revIncl) {mid} := by
        intro T
        constructor
        · rw [Finset.disjoint_left]
          rintro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          obtain ⟨i, _, rfl⟩ := hx1
          obtain ⟨j, _, hj⟩ := hx2
          have := congrArg (fun x : Fin A => x.val) hj
          simp [incl, revIncl, Fin.rev] at this
          omega
        · rw [Finset.disjoint_right]
          rintro x hx
          simp only [Finset.mem_singleton] at hx
          subst hx
          simp only [Finset.mem_union, Finset.mem_image]
          rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩)
          · have := congrArg (fun x : Fin A => x.val) hi; simp [incl, mid] at this; omega
          · have := congrArg (fun x : Fin A => x.val) hi; simp [incl, revIncl, mid, Fin.rev] at this; omega
      constructor
      · rintro ⟨hcard, hrev⟩
        have hS_decomp : S = (proj S).image incl ∪ (proj S).image revIncl ∪
            (if mid ∈ S then {mid} else ∅) := by
          ext x
          simp only [proj, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases hx : x.val < m
          · have hxm : x ≠ mid := by
              intro h; have := congrArg (fun y : Fin A => y.val) h; simp [mid] at this; omega
            constructor
            · intro h; left; left; exact ⟨⟨x.val, hx⟩, h, rfl⟩
            · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, hi'⟩) | hm)
              · exact hi
              · have := congrArg (fun y : Fin A => y.val) hi'
                simp [incl, revIncl, Fin.rev] at this; omega
              · split_ifs at hm
                · exact absurd (Finset.mem_singleton.mp hm) hxm
                · exact absurd hm (Finset.notMem_empty x)
          · by_cases hxm : x = mid
            · subst hxm
              split_ifs with hmid
              · simp [hmid]
              · simp only [hmid, Finset.notMem_empty, or_false, false_iff]
                rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩)
                · have := congrArg (fun y : Fin A => y.val) hi; simp [incl, mid] at this; omega
                · have := congrArg (fun y : Fin A => y.val) hi; simp [incl, revIncl, mid, Fin.rev] at this; omega
            · have hx' : x.rev.val < m := by
                have hne : x.val ≠ m := fun h => hxm (Fin.ext h)
                simp [Fin.rev]; omega
              constructor
              · intro h; left; right
                exact ⟨⟨x.rev.val, hx'⟩, (hmem_rev S hrev x).mp h,
                  by ext; simp [incl, revIncl, Fin.rev]; omega⟩
              · rintro ((⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩) | hm)
                · have := congrArg (fun y : Fin A => y.val) hi'; simp [incl] at this; omega
                · rw [← hi']; exact (hmem_rev S hrev (incl i)).mp hi
                · split_ifs at hm
                  · exact absurd (Finset.mem_singleton.mp hm) hxm
                  · exact absurd hm (Finset.notMem_empty x)
        have hcard_S : S.card = 2 * (proj S).card + (if mid ∈ S then 1 else 0) := by
          have ⟨hd1, hd2⟩ := hdisj_T (proj S)
          conv_lhs => rw [hS_decomp]
          split_ifs with hmid
          · rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
              Finset.card_image_of_injective _ hincl_inj,
              Finset.card_image_of_injective _ hrevIncl_inj]
            simp; omega
          · rw [Finset.union_empty, Finset.card_union_of_disjoint hd1,
              Finset.card_image_of_injective _ hincl_inj,
              Finset.card_image_of_injective _ hrevIncl_inj]
            omega
        have hmid_iff : mid ∈ S ↔ Odd k := by
          split_ifs at hcard_S with hmid
          · simp only [hmid, true_iff]
            exact ⟨(proj S).card, by omega⟩
          · simp only [hmid, false_iff, Nat.not_odd_iff_even]
            exact ⟨(proj S).card, by omega⟩
        refine ⟨proj S, ?_, ?_⟩
        · split_ifs at hcard_S <;> omega
        · dsimp only [lift]
          have hite : (if Odd k then ({mid} : Finset (Fin A)) else ∅) =
              if mid ∈ S then {mid} else ∅ := by
            by_cases h1 : mid ∈ S
            · have h2 : Odd k := hmid_iff.mp h1
              simp [h1, h2]
            · have h2 : ¬ Odd k := fun h => h1 (hmid_iff.mpr h)
              simp [h1, h2]
          rw [hite]
          exact hS_decomp.symm
      · rintro ⟨T, hT, rfl⟩
        have ⟨hd1, hd2⟩ := hdisj_T T
        refine ⟨?_, ?_⟩
        · dsimp only [lift]
          split_ifs with hkodd
          · rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
              Finset.card_image_of_injective _ hincl_inj,
              Finset.card_image_of_injective _ hrevIncl_inj, hT]
            obtain ⟨r, rfl⟩ := hkodd
            simp; omega
          · rw [Finset.union_empty, Finset.card_union_of_disjoint hd1,
              Finset.card_image_of_injective _ hincl_inj,
              Finset.card_image_of_injective _ hrevIncl_inj, hT]
            rw [Nat.not_odd_iff_even] at hkodd
            obtain ⟨r, rfl⟩ := hkodd
            omega
        · ext x
          simp only [lift, Finset.mem_image, Finset.mem_union]
          constructor
          · rintro ⟨y, ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | hm), rfl⟩
            · left; right; exact ⟨i, hi, rfl⟩
            · left; left; exact ⟨i, hi, by simp [revIncl]⟩
            · right
              split_ifs at hm ⊢
              · simp only [Finset.mem_singleton] at hm ⊢
                rw [hm, hmid_rev]
              · simp at hm
          · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | hm)
            · exact ⟨revIncl i, Or.inl (Or.inr ⟨i, hi, rfl⟩), by simp [revIncl]⟩
            · exact ⟨incl i, Or.inl (Or.inl ⟨i, hi, rfl⟩), rfl⟩
            · refine ⟨mid, Or.inr ?_, ?_⟩
              · split_ifs at hm ⊢
                · exact Finset.mem_singleton_self mid
                · simp at hm
              · split_ifs at hm
                · simp only [Finset.mem_singleton] at hm
                  rw [hm, hmid_rev]
                · simp at hm
    rw [hbij, Finset.card_image_of_injective]
    · simp [Finset.card_powersetCard, m]
    · intro T1 T2 hT
      ext i
      have h1 : incl i ∈ lift T1 ↔ incl i ∈ lift T2 := by rw [hT]
      simp only [lift, Finset.mem_union, Finset.mem_image] at h1
      have hno1 : ∀ T : Finset (Fin m), ¬ ∃ j ∈ T, revIncl j = incl i := by
        rintro T ⟨j, _, hj⟩
        have := congrArg (fun x : Fin A => x.val) hj
        simp [incl, revIncl, Fin.rev] at this
        omega
      have hno2 : incl i ≠ mid := by
        intro h; have := congrArg (fun x : Fin A => x.val) h; simp [incl, mid] at this; omega
      have hno3 : incl i ∉ (if Odd k then ({mid} : Finset (Fin A)) else ∅) := by
        split_ifs <;> simp [hno2]
      simpa [hno1 T1, hno1 T2, hno3, hincl_inj.eq_iff] using h1

end OMA.S_mo_159342_c2

theorem OMA.solution : type_of% @OMA.S_mo_159342_c2.main :=
  ⟨OMA.S_mo_159342_c2.part1, OMA.S_mo_159342_c2.part2, OMA.S_mo_159342_c2.part3⟩
