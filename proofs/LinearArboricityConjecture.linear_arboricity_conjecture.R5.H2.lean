import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5

/-
# Linear Arboricity of Complete Bipartite Graphs (Akiyama-Exoo-Harary 1980)

Proves the complete-bipartite case (`H2`):
every connected complete bipartite graph `K_{a, b}` on `Fin n` with `3 ≤ max a b` satisfies
`linearArboricity G ≤ (G.maxDegree + 2) / 2`.

Proof: Embed `K_{a, b}` as an induced subgraph of `K_{m, m}` (`m = max a b ≥ 3`) on
`Fin m ⊕ Fin m`, and decompose `K_{m, m}` into `(m + 2) / 2` linear forests:
- Even `m = 2t`: `t` broken Hamiltonian cycles `brokenCycle m (2j) (m - 1 - j)` plus a
  matching of the `t` removed edges (`t + 1 = (m + 2) / 2` linear forests).
- Odd `m = 2t - 1`: `t - 1` broken Hamiltonian cycles `brokenCycle m (2j + 1) (t - 2 - j)` plus
  the union of the `0`-difference matching and the `t - 1` removed edges (a disjoint union of
  `P_4` paths and one `P_2` edge), giving `t = (m + 2) / 2` linear forests.
Every linear forest is verified directly via an explicit injective rank function whose values
change by `± 1` along every edge.
-/

open SimpleGraph LinearArboricityConjecture
open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5

private lemma mod_eq_of_lt_two_mul_h2 {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma isLinearForest_of_rank_h2 {V : Type} [Fintype V] (F : SimpleGraph V)
    (r : V → ℕ) (hr_inj : Function.Injective r)
    (hr_adj : ∀ u v : V, F.Adj u v → r u + 1 = r v ∨ r v + 1 = r u) :
    IsLinearForest F := by
  classical
  constructor
  · intro v₀ c hc
    have hsup_ne : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image c.support.toFinset r hsup_ne
    have hx_sup : x ∈ c.support := List.mem_toFinset.mp hx_mem
    obtain ⟨y₁, y₂, hne, hy₁s, hy₂s, hadj₁, hadj₂⟩ := exists_two_neighbors_on_cycle_r5 c hc hx_sup
    have hle₁ : r y₁ ≤ r x := hx_max y₁ (List.mem_toFinset.mpr hy₁s)
    have hle₂ : r y₂ ≤ r x := hx_max y₂ (List.mem_toFinset.mpr hy₂s)
    have h1 := hr_adj x y₁ hadj₁
    have h2 := hr_adj x y₂ hadj₂
    have heq : r y₁ = r y₂ := by omega
    exact hne (hr_inj heq)
  · intro v
    have hsub : r '' F.neighborSet v ⊆ {r v + 1, r v - 1} := by
      rintro _ ⟨w, hw, rfl⟩
      have h := hr_adj v w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    calc (F.neighborSet v).ncard
        = (r '' F.neighborSet v).ncard := (Set.ncard_image_of_injective _ hr_inj).symm
      _ ≤ ({r v + 1, r v - 1} : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
          calc ({r v + 1, r v - 1} : Set ℕ).ncard
              ≤ ({r v - 1} : Set ℕ).ncard + 1 := Set.ncard_insert_le _ _
            _ = 2 := by rw [Set.ncard_singleton]

private def completeBip (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := match u, v with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

private def bipGraph (m : ℕ) (R : Fin m → Fin m → Prop) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inr y => R x y
    | Sum.inr y, Sum.inl x => R x y
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

private lemma bipGraph_le_completeBip (m : ℕ) (R : Fin m → Fin m → Prop) :
    bipGraph m R ≤ completeBip m := by
  intro u v h
  cases u <;> cases v <;> simp_all [bipGraph, completeBip]

private def brokenCycleRel (m d x₀ : ℕ) (x y : Fin m) : Prop :=
  ((y.1 + m - x.1) % m = d % m ∧ x.1 ≠ x₀ % m) ∨
  (y.1 + m - x.1) % m = (d + 1) % m

private lemma brokenCycle_isLinearForest (m d x₀ : ℕ) (hm : 2 ≤ m) :
    IsLinearForest (bipGraph m (brokenCycleRel m d x₀)) := by
  let a := x₀ % m
  let d₀ := d % m
  let d₁ := (d + 1) % m
  let b := (a + d₁) % m
  have ha : a < m := Nat.mod_lt _ (by omega)
  have hd₀ : d₀ < m := Nat.mod_lt _ (by omega)
  have hd₁ : d₁ < m := Nat.mod_lt _ (by omega)
  have hb : b < m := Nat.mod_lt _ (by omega)
  have hd₁_eq : d₁ = if d₀ + 1 < m then d₀ + 1 else 0 := by
    dsimp only [d₁, d₀]
    have h1 : (d + 1) % m = (d % m + 1) % m := by
      rw [Nat.add_mod, Nat.add_mod (d % m) 1, Nat.mod_mod]
    rw [h1, mod_eq_of_lt_two_mul_h2 (by omega)]
    split_ifs <;> omega
  have hb_eq : b = if a + d₁ < m then a + d₁ else a + d₁ - m :=
    mod_eq_of_lt_two_mul_h2 (by omega)
  let r : Fin m ⊕ Fin m → ℕ
    | Sum.inl x => 2 * ((x.1 + m - a) % m)
    | Sum.inr y => 2 * ((y.1 + m - b) % m) + 1
  have hr_inj : Function.Injective r := by
    intro u v huv
    cases u with
    | inl x =>
      cases v with
      | inl x' =>
        dsimp only [r] at huv
        have hx := x.2; have hx' := x'.2
        rw [mod_eq_of_lt_two_mul_h2 (by omega), mod_eq_of_lt_two_mul_h2 (by omega)] at huv
        apply congrArg Sum.inl; apply Fin.ext
        split_ifs at huv <;> omega
      | inr y =>
        dsimp only [r] at huv; omega
    | inr y =>
      cases v with
      | inl x =>
        dsimp only [r] at huv; omega
      | inr y' =>
        dsimp only [r] at huv
        have hy := y.2; have hy' := y'.2
        rw [mod_eq_of_lt_two_mul_h2 (by omega), mod_eq_of_lt_two_mul_h2 (by omega)] at huv
        apply congrArg Sum.inr; apply Fin.ext
        split_ifs at huv <;> omega
  refine isLinearForest_of_rank_h2 _ r hr_inj ?_
  have hstep : ∀ x y : Fin m, brokenCycleRel m d x₀ x y →
      r (Sum.inl x) + 1 = r (Sum.inr y) ∨ r (Sum.inr y) + 1 = r (Sum.inl x) := by
    intro x y hrel
    have hx := x.2; have hy := y.2
    let sx := (x.1 + m - a) % m
    let sy := (y.1 + m - b) % m
    have hsx_eq : sx = if x.1 + m - a < m then x.1 + m - a else x.1 + m - a - m :=
      mod_eq_of_lt_two_mul_h2 (by omega)
    have hsy_eq : sy = if y.1 + m - b < m then y.1 + m - b else y.1 + m - b - m :=
      mod_eq_of_lt_two_mul_h2 (by omega)
    have hdiff_eq : (y.1 + m - x.1) % m = if y.1 + m - x.1 < m then y.1 + m - x.1 else y.1 + m - x.1 - m :=
      mod_eq_of_lt_two_mul_h2 (by omega)
    rcases hrel with ⟨h0, hne⟩ | h1
    · change (y.1 + m - x.1) % m = d₀ at h0
      change x.1 ≠ a at hne
      rw [hdiff_eq] at h0
      right
      change 2 * sy + 1 + 1 = 2 * sx
      rw [hsx_eq, hsy_eq]
      split_ifs at h0 hb_eq hd₁_eq ⊢ <;> omega
    · change (y.1 + m - x.1) % m = d₁ at h1
      rw [hdiff_eq] at h1
      left
      change 2 * sx + 1 = 2 * sy + 1
      rw [hsx_eq, hsy_eq]
      split_ifs at h1 hb_eq hd₁_eq ⊢ <;> omega
  intro u v huv
  cases u with
  | inl x =>
    cases v with
    | inl _ => exact False.elim huv
    | inr y => exact hstep x y huv
  | inr y =>
    cases v with
    | inl x => exact (hstep x y huv).symm
    | inr _ => exact False.elim huv

private lemma completeBip_even_decomp (t : ℕ) (ht : 2 ≤ t) :
    HasLinearForestDecomposition (completeBip (2 * t)) (t + 1) := by
  let m := 2 * t
  have hm : 2 ≤ m := by omega
  let extraRel : Fin m → Fin m → Prop := fun x y =>
    ∃ j : Fin t, x.1 = m - 1 - j.1 ∧ (y.1 + m - x.1) % m = 2 * j.1
  let D : Fin (t + 1) → SimpleGraph (Fin m ⊕ Fin m) := fun i =>
    if hi : i.1 < t then
      bipGraph m (brokenCycleRel m (2 * i.1) (m - 1 - i.1))
    else
      bipGraph m extraRel
  refine ⟨D, ?_, ?_⟩
  · intro i
    dsimp only [D]
    split_ifs with hi
    · exact ⟨brokenCycle_isLinearForest m (2 * i.1) (m - 1 - i.1) hm, bipGraph_le_completeBip _ _⟩
    · refine ⟨?_, bipGraph_le_completeBip _ _⟩
      -- extraRel is a matching (max degree ≤ 1), hence a linear forest
      have hdeg1 : ∀ u : Fin m ⊕ Fin m, ((bipGraph m extraRel).neighborSet u).ncard ≤ 1 := by
        intro u
        by_cases hne : (bipGraph m extraRel).neighborSet u = ∅
        · rw [hne]; simp
        · obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
          have hsing : (bipGraph m extraRel).neighborSet u ⊆ {w₀} := by
            intro w hw
            rw [Set.mem_singleton_iff]
            cases u with
            | inl x =>
              cases w with
              | inl _ => exact False.elim hw
              | inr y =>
                cases w₀ with
                | inl _ => exact False.elim hw₀
                | inr y₀ =>
                  rcases hw with ⟨j, hxj, hyj⟩
                  rcases hw₀ with ⟨j₀, hxj₀, hyj₀⟩
                  have hj_eq : j.1 = j₀.1 := by have := j.2; have := j₀.2; omega
                  have hy := y.2; have hy₀ := y₀.2; have hx := x.2
                  rw [mod_eq_of_lt_two_mul_h2 (by omega)] at hyj
                  rw [mod_eq_of_lt_two_mul_h2 (by omega)] at hyj₀
                  apply congrArg Sum.inr; apply Fin.ext
                  split_ifs at hyj hyj₀ <;> omega
            | inr y =>
              cases w with
              | inr _ => exact False.elim hw
              | inl x =>
                cases w₀ with
                | inr _ => exact False.elim hw₀
                | inl x₀ =>
                  rcases hw with ⟨j, hxj, hyj⟩
                  rcases hw₀ with ⟨j₀, hxj₀, hyj₀⟩
                  have hj := j.2; have hj₀ := j₀.2; have hy := y.2
                  have hx := x.2; have hx₀ := x₀.2
                  rw [mod_eq_of_lt_two_mul_h2 (by omega)] at hyj
                  rw [mod_eq_of_lt_two_mul_h2 (by omega)] at hyj₀
                  have hj_eq : j.1 = j₀.1 := by split_ifs at hyj hyj₀ <;> omega
                  apply congrArg Sum.inl; apply Fin.ext; omega
          calc ((bipGraph m extraRel).neighborSet u).ncard
              ≤ ({w₀} : Set (Fin m ⊕ Fin m)).ncard := Set.ncard_le_ncard hsing (Set.finite_singleton w₀)
            _ = 1 := Set.ncard_singleton w₀
      refine ⟨?_, fun u => le_trans (hdeg1 u) (by omega)⟩
      classical
      have hmax1 : (bipGraph m extraRel).maxDegree ≤ 1 :=
        (bipGraph m extraRel).maxDegree_le_of_forall_degree_le 1 (fun u => by
          rw [← ncard_neighborSet_eq_degree_r5]; exact hdeg1 u)
      exact isAcyclic_of_maxDegree_le_one_r5 _ hmax1
  · -- Edge partition of completeBip (2 * t)
    have hpair : ∀ x y : Fin m, ∃! i : Fin (t + 1), (D i).Adj (Sum.inl x) (Sum.inr y) := by
      intro x y
      let d := (y.1 + m - x.1) % m
      have hd_lt : d < m := Nat.mod_lt _ (by omega)
      let j : Fin t := ⟨d / 2, by omega⟩
      have h2j_lt : 2 * j.1 < m := by omega
      have h2j1_lt : 2 * j.1 + 1 < m := by omega
      by_cases hdel : d = 2 * j.1 ∧ x.1 = m - 1 - j.1
      · refine ⟨⟨t, by omega⟩, ?_, ?_⟩
        · simp only [D, lt_irrefl, ↓reduceDIte, bipGraph]
          exact ⟨j, hdel.2, hdel.1⟩
        · intro i hi
          apply Fin.ext
          dsimp only [D] at hi ⊢
          split_ifs at hi with hlt
          · rcases hi with ⟨h0, hne⟩ | h1
            · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 < m)] at h0
              have : i.1 = j.1 := by dsimp only [j] at *; omega
              rw [Nat.mod_eq_of_lt (by omega : m - 1 - i.1 < m)] at hne
              omega
            · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 < m)] at h1
              dsimp only [j] at *; omega
          · omega
      · refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
        · simp only [D, j.2, ↓reduceDIte, bipGraph, brokenCycleRel]
          by_cases hev : d = 2 * j.1
          · left
            refine ⟨?_, ?_⟩
            · rw [Nat.mod_eq_of_lt h2j_lt]; exact hev
            · rw [Nat.mod_eq_of_lt (by omega : m - 1 - j.1 < m)]
              intro hx; exact hdel ⟨hev, hx⟩
          · right
            rw [Nat.mod_eq_of_lt h2j1_lt]
            dsimp only [j] at hev ⊢
            omega
        · intro i hi
          apply Fin.ext
          dsimp only [D] at hi ⊢
          split_ifs at hi with hlt
          · rcases hi with ⟨h0, _⟩ | h1
            · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 < m)] at h0
              dsimp only [j] at *; omega
            · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 < m)] at h1
              dsimp only [j] at *; omega
          · rcases hi with ⟨j', hxj', hyj'⟩
            have hj'_eq : j'.1 = j.1 := by have := j'.2; dsimp only [j]; omega
            exact absurd ⟨by omega, by omega⟩ hdel
    intro u v
    cases u with
    | inl x =>
      cases v with
      | inl x' =>
        refine iff_of_false (fun h => h) ?_
        rintro ⟨i, hi, -⟩
        dsimp only [D] at hi; split_ifs at hi <;> exact hi
      | inr y =>
        exact iff_of_true trivial (hpair x y)
    | inr y =>
      cases v with
      | inl x =>
        refine iff_of_true trivial ?_
        obtain ⟨i, hi, huniq⟩ := hpair x y
        exact ⟨i, ((D i).adj_comm _ _).mp hi, fun j hj => huniq j (((D j).adj_comm _ _).mp hj)⟩
      | inr y' =>
        refine iff_of_false (fun h => h) ?_
        rintro ⟨i, hi, -⟩
        dsimp only [D] at hi; split_ifs at hi <;> exact hi

private lemma completeBip_odd_decomp (t : ℕ) (ht : 2 ≤ t) :
    HasLinearForestDecomposition (completeBip (2 * t - 1)) t := by
  let m := 2 * t - 1
  have hm : 3 ≤ m := by omega
  let lastRel : Fin m → Fin m → Prop := fun x y =>
    x = y ∨ ∃ j : Fin (t - 1), x.1 = t - 2 - j.1 ∧ y.1 = t - 1 + j.1
  let D : Fin t → SimpleGraph (Fin m ⊕ Fin m) := fun i =>
    if hi : i.1 < t - 1 then
      bipGraph m (brokenCycleRel m (2 * i.1 + 1) (t - 2 - i.1))
    else
      bipGraph m lastRel
  refine ⟨D, ?_, ?_⟩
  · intro i
    dsimp only [D]
    split_ifs with hi
    · exact ⟨brokenCycle_isLinearForest m (2 * i.1 + 1) (t - 2 - i.1) (by omega),
        bipGraph_le_completeBip _ _⟩
    · refine ⟨?_, bipGraph_le_completeBip _ _⟩
      -- Explicit injective rank proving bipGraph m lastRel is a linear forest (disjoint P4s + P2)
      let r : Fin m ⊕ Fin m → ℕ
        | Sum.inr a =>
            if a.1 < t - 1 then 4 * (t - 2 - a.1)
            else if a.1 < 2 * t - 2 then 4 * (a.1 - (t - 1)) + 2
            else 4 * (t - 1)
        | Sum.inl a =>
            if a.1 < t - 1 then 4 * (t - 2 - a.1) + 1
            else if a.1 < 2 * t - 2 then 4 * (a.1 - (t - 1)) + 3
            else 4 * (t - 1) + 1
      have hr_inj : Function.Injective r := by
        intro u v huv
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            dsimp only [r] at huv
            have ha := a.2; have hb := b.2
            apply congrArg Sum.inl; apply Fin.ext
            split_ifs at huv <;> omega
          | inr b =>
            dsimp only [r] at huv
            have ha := a.2; have hb := b.2
            split_ifs at huv <;> omega
        | inr a =>
          cases v with
          | inl b =>
            dsimp only [r] at huv
            have ha := a.2; have hb := b.2
            split_ifs at huv <;> omega
          | inr b =>
            dsimp only [r] at huv
            have ha := a.2; have hb := b.2
            apply congrArg Sum.inr; apply Fin.ext
            split_ifs at huv <;> omega
      refine isLinearForest_of_rank_h2 _ r hr_inj ?_
      have hstep : ∀ x y : Fin m, lastRel x y →
          r (Sum.inl x) + 1 = r (Sum.inr y) ∨ r (Sum.inr y) + 1 = r (Sum.inl x) := by
        intro x y hrel
        have hx := x.2; have hy := y.2
        rcases hrel with rfl | ⟨j, hxj, hyj⟩
        · right
          dsimp only [r]
          split_ifs <;> omega
        · left
          have hj := j.2
          dsimp only [r]
          split_ifs <;> omega
      intro u v huv
      cases u with
      | inl x =>
        cases v with
        | inl _ => exact False.elim huv
        | inr y => exact hstep x y huv
      | inr y =>
        cases v with
        | inl x => exact (hstep x y huv).symm
        | inr _ => exact False.elim huv
  · -- Edge partition of completeBip (2 * t - 1)
    have hpair : ∀ x y : Fin m, ∃! i : Fin t, (D i).Adj (Sum.inl x) (Sum.inr y) := by
      intro x y
      let d := (y.1 + m - x.1) % m
      have hd_lt : d < m := Nat.mod_lt _ (by omega)
      have hx := x.2; have hy := y.2
      have hd_eq : d = if y.1 + m - x.1 < m then y.1 + m - x.1 else y.1 + m - x.1 - m :=
        mod_eq_of_lt_two_mul_h2 (by omega)
      by_cases hd0 : d = 0
      · have hxy : x = y := Fin.ext (by split_ifs at hd_eq <;> omega)
        refine ⟨⟨t - 1, by omega⟩, ?_, ?_⟩
        · simp only [D, lt_irrefl, ↓reduceDIte, bipGraph, lastRel]
          exact Or.inl hxy
        · intro i hi
          apply Fin.ext
          dsimp only [D] at hi ⊢
          split_ifs at hi with hlt
          · rcases hi with ⟨h0, _⟩ | h1
            · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 < m)] at h0
              omega
            · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 + 1 < m)] at h1
              omega
          · omega
      · let j : Fin (t - 1) := ⟨(d - 1) / 2, by omega⟩
        have hj := j.2
        by_cases hdel : d = 2 * j.1 + 1 ∧ x.1 = t - 2 - j.1
        · have hy_eq : y.1 = t - 1 + j.1 := by split_ifs at hd_eq <;> omega
          refine ⟨⟨t - 1, by omega⟩, ?_, ?_⟩
          · simp only [D, lt_irrefl, ↓reduceDIte, bipGraph, lastRel]
            exact Or.inr ⟨j, hdel.2, hy_eq⟩
          · intro i hi
            apply Fin.ext
            dsimp only [D] at hi ⊢
            split_ifs at hi with hlt
            · rcases hi with ⟨h0, hne⟩ | h1
              · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 < m)] at h0
                rw [Nat.mod_eq_of_lt (by omega : t - 2 - i.1 < m)] at hne
                dsimp only [j] at *; omega
              · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 + 1 < m)] at h1
                dsimp only [j] at *; omega
            · omega
        · refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
          · simp only [D, hj, ↓reduceDIte, bipGraph, brokenCycleRel]
            by_cases hodd : d = 2 * j.1 + 1
            · left
              refine ⟨?_, ?_⟩
              · rw [Nat.mod_eq_of_lt (by omega : 2 * j.1 + 1 < m)]; exact hodd
              · rw [Nat.mod_eq_of_lt (by omega : t - 2 - j.1 < m)]
                intro hxj; exact hdel ⟨hodd, hxj⟩
            · right
              rw [Nat.mod_eq_of_lt (by omega : 2 * j.1 + 1 + 1 < m)]
              dsimp only [j] at hodd ⊢
              omega
          · intro i hi
            apply Fin.ext
            dsimp only [D] at hi ⊢
            split_ifs at hi with hlt
            · rcases hi with ⟨h0, _⟩ | h1
              · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 < m)] at h0
                dsimp only [j] at *; omega
              · rw [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 + 1 < m)] at h1
                dsimp only [j] at *; omega
            · rcases hi with rfl | ⟨j', hxj', hyj'⟩
              · have hd_zero : d = 0 := by split_ifs at hd_eq <;> omega
                exact absurd hd_zero hd0
              · have hj' := j'.2
                have hd' : d = 2 * j'.1 + 1 := by split_ifs at hd_eq <;> omega
                have hj'_eq : j'.1 = j.1 := by dsimp only [j]; omega
                exact absurd ⟨by omega, by omega⟩ hdel
    intro u v
    cases u with
    | inl x =>
      cases v with
      | inl _ =>
        refine iff_of_false (fun h => h) ?_
        rintro ⟨i, hi, -⟩
        dsimp only [D] at hi; split_ifs at hi <;> exact hi
      | inr y =>
        exact iff_of_true trivial (hpair x y)
    | inr y =>
      cases v with
      | inl x =>
        refine iff_of_true trivial ?_
        obtain ⟨i, hi, huniq⟩ := hpair x y
        exact ⟨i, ((D i).adj_comm _ _).mp hi, fun j hj => huniq j (((D j).adj_comm _ _).mp hj)⟩
      | inr _ =>
        refine iff_of_false (fun h => h) ?_
        rintro ⟨i, hi, -⟩
        dsimp only [D] at hi; split_ifs at hi <;> exact hi

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R5.H2 := by
  intro n G _ _ hΔ3 ⟨S, hS⟩
  -- Compute degrees of vertices in S and Sᶜ
  have hdeg_in : ∀ u ∈ S, G.degree u = Sᶜ.card := by
    intro u hu
    have hnf : G.neighborFinset u = Sᶜ := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_compl]
      rw [hS u v]
      exact ⟨fun h => h.mp hu, fun hv => ⟨fun _ => hv, fun _ => hu⟩⟩
    rw [← G.card_neighborFinset_eq_degree, hnf]
  have hdeg_out : ∀ u ∉ S, G.degree u = S.card := by
    intro u hu
    have hnf : G.neighborFinset u = S := by
      ext v
      simp only [mem_neighborFinset]
      rw [hS u v]
      exact ⟨fun h => by by_contra hv; exact hu (h.mpr hv), fun hv => ⟨fun h => absurd h hu, fun h => absurd hv h⟩⟩
    rw [← G.card_neighborFinset_eq_degree, hnf]
  have hS_le : S.card ≤ G.maxDegree := by
    by_cases hne : Sᶜ.Nonempty
    · obtain ⟨u, hu⟩ := hne
      have hu' : u ∉ S := Finset.mem_compl.mp hu
      rw [← hdeg_out u hu']
      exact G.degree_le_maxDegree u
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hall : ∀ v : Fin n, v ∈ S := fun v => by
        by_contra hv
        have : v ∈ Sᶜ := Finset.mem_compl.mpr hv
        rw [hne] at this
        exact Finset.notMem_empty v this
      have hmax0 : G.maxDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply G.maxDegree_le_of_forall_degree_le 0
        intro v
        rw [hdeg_in v (hall v), hne, Finset.card_empty]
      omega
  have hSc_le : Sᶜ.card ≤ G.maxDegree := by
    by_cases hne : S.Nonempty
    · obtain ⟨u, hu⟩ := hne
      rw [← hdeg_in u hu]
      exact G.degree_le_maxDegree u
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hmax0 : G.maxDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply G.maxDegree_le_of_forall_degree_le 0
        intro v
        have hv : v ∉ S := by rw [hne]; exact Finset.notMem_empty v
        rw [hdeg_out v hv, hne, Finset.card_empty]
      omega
  -- Embed G as an induced subgraph of completeBip m where m = G.maxDegree ≥ 3
  let m := G.maxDegree
  have hm3 : 3 ≤ m := hΔ3
  let eS : {u : Fin n // u ∈ S} ≃ Fin S.card := S.equivFin
  let eSc : {u : Fin n // u ∈ Sᶜ} ≃ Fin Sᶜ.card := (Sᶜ).equivFin
  let f : Fin n → Fin m ⊕ Fin m := fun u =>
    if hu : u ∈ S then
      Sum.inl ⟨(eS ⟨u, hu⟩).1, lt_of_lt_of_le (eS ⟨u, hu⟩).2 hS_le⟩
    else
      Sum.inr ⟨(eSc ⟨u, Finset.mem_compl.mpr hu⟩).1,
        lt_of_lt_of_le (eSc ⟨u, Finset.mem_compl.mpr hu⟩).2 hSc_le⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    dsimp only [f] at huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ↓reduceDIte] at huv
    · have h1 := Sum.inl.inj huv
      have h2 : eS ⟨u, hu⟩ = eS ⟨v, hv⟩ := Fin.ext (by simpa using congrArg Fin.val h1)
      exact congrArg Subtype.val (eS.injective h2)
    · cases huv
    · cases huv
    · have h1 := Sum.inr.inj huv
      have h2 : eSc ⟨u, Finset.mem_compl.mpr hu⟩ = eSc ⟨v, Finset.mem_compl.mpr hv⟩ :=
        Fin.ext (by simpa using congrArg Fin.val h1)
      exact congrArg Subtype.val (eSc.injective h2)
  let emb : Fin n ↪ Fin m ⊕ Fin m := ⟨f, hf_inj⟩
  have hadj_iff : ∀ u v : Fin n, G.Adj u v ↔ (completeBip m).Adj (emb u) (emb v) := by
    intro u v
    rw [hS u v]
    change (u ∈ S ↔ v ∉ S) ↔ (completeBip m).Adj (f u) (f v)
    dsimp only [f]
    split_ifs with hu hv hv <;> simp [completeBip, hu, hv]
  -- Decompose completeBip m into (m + 2) / 2 linear forests
  have hbip_decomp : HasLinearForestDecomposition (completeBip m) ((m + 2) / 2) := by
    by_cases heven : m % 2 = 0
    · let t := m / 2
      have hm_eq : m = 2 * t := by omega
      have hk_eq : (m + 2) / 2 = t + 1 := by omega
      rw [hk_eq, hm_eq]
      exact completeBip_even_decomp t (by omega)
    · let t := (m + 1) / 2
      have hm_eq : m = 2 * t - 1 := by omega
      have hk_eq : (m + 2) / 2 = t := by omega
      rw [hk_eq, hm_eq]
      exact completeBip_odd_decomp t (by omega)
  -- Pull back along emb
  apply Nat.sInf_le
  rcases hbip_decomp with ⟨D, hD, hpart⟩
  refine ⟨fun i => (D i).comap emb, ?_, ?_⟩
  · intro i
    refine ⟨⟨(hD i).1.1.of_comap emb, ?_⟩, ?_⟩
    · intro v
      have hsub : emb '' ((D i).comap emb).neighborSet v ⊆ (D i).neighborSet (emb v) := by
        rintro _ ⟨w, hw, rfl⟩
        exact hw
      calc (((D i).comap emb).neighborSet v).ncard
          = (emb '' ((D i).comap emb).neighborSet v).ncard :=
            (Set.ncard_image_of_injective _ emb.injective).symm
        _ ≤ ((D i).neighborSet (emb v)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 := (hD i).1.2 (emb v)
    · intro u v huv
      exact (hadj_iff u v).mpr ((hD i).2 huv)
  · intro u v
    rw [hadj_iff u v, hpart (emb u) (emb v)]
    rfl
