import OMAReductions.R_TuzaConjecture_tuza_conjecture_R5

/-
Proof of `TuzaConjecture.tuza_conjecture.R5.H2`:
Tuza's conjecture for all complete graphs `K_n` with `7 ≤ n`.

Proof outline:
1. Turán bipartition upper bound on `τ(K_n)`: splitting `Fin n` at `k = n / 2` gives a
   triangle cover `C` of size `k*(k-1)/2 + (n-k)*(n-k-1)/2`, so `4 * τ(K_n) ≤ (n - 1)^2`.
2. Recursive Latin-square triangle packing lower bound on `ν(K_n)` by strong induction
   on `n ≥ 3`:
   - Base cases `n = 3, 4, 5, 6` give packings of sizes `1, 1, 2, 4`.
   - For `n ≥ 7`, partition `Fin n` into three disjoint blocks `A, B, C` of sizes
     `a = n / 3`, `b = (n + 1) / 3`, `c = (n + 2) / 3`. Take the `a^2` cross-triangles
     `{A i, B j, C ((i + j) % a)}` (plus `{A 0, B a, C a}` when `n % 3 = 2`) together
     with recursively constructed packings inside `A`, `B`, `C`.
   - This yields `(n - 1)^2 ≤ 8 * ν(K_n) + (if n = 4 then 1 else 0)` for all `n ≥ 3`.
3. For `7 ≤ n`, `4 * τ(K_n) ≤ (n - 1)^2 ≤ 8 * ν(K_n)`, hence `τ(K_n) ≤ 2 * ν(K_n)`.
-/

open SimpleGraph Finset TuzaConjecture
open OMA.R_TuzaConjecture_tuza_conjecture_R5

private lemma complete_cover_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    4 * triangleCoverNumber G ≤ (n - 1) * (n - 1) := by
  classical
  let k : ℕ := n / 2
  let A : Finset (Fin n) := Finset.univ.filter fun x => x.1 < k
  let B : Finset (Fin n) := Finset.univ.filter fun x => k ≤ x.1
  have hAcard : A.card = k := by
    have hbij : A.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _ y _ h; exact Fin.ext (congrArg (fun t : Fin k => t.1) h)
      · intro i _
        exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = n - k := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h1 := (Finset.mem_filter.mp hxA).2
      have h2 := (Finset.mem_filter.mp hxB).2
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      omega
    have hsum : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let CA : Finset (Sym2 (Fin n)) := A.offDiag.image fun p => s(p.1, p.2)
  let CB : Finset (Sym2 (Fin n)) := B.offDiag.image fun p => s(p.1, p.2)
  have htwo_offDiag : ∀ S : Finset (Fin n),
      2 * (S.offDiag.image fun p => s(p.1, p.2)).card ≤ S.card * (S.card - 1) := by
    intro S
    let f : Fin n × Fin n → Sym2 (Fin n) := fun p => s(p.1, p.2)
    have hfib : ∀ e ∈ S.offDiag.image f, 2 ≤ (S.offDiag.filter fun p => f p = e).card := by
      intro e he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      have hxy' := Finset.mem_offDiag.mp hxy
      have hsub : ({(x, y), (y, x)} : Finset (Fin n × Fin n)) ⊆
          S.offDiag.filter fun p => f p = s(x, y) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hxy, rfl⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_offDiag.mpr ⟨hxy'.2.1, hxy'.1, hxy'.2.2.symm⟩, Sym2.eq_swap⟩
      have hne : (x, y) ≠ (y, x) := fun h => hxy'.2.2 (congrArg Prod.fst h)
      calc 2 = ({(x, y), (y, x)} : Finset (Fin n × Fin n)).card := (Finset.card_pair hne).symm
        _ ≤ (S.offDiag.filter fun p => f p = s(x, y)).card := Finset.card_le_card hsub
    have hsum : ∑ e ∈ S.offDiag.image f, (S.offDiag.filter fun p => f p = e).card =
        S.offDiag.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp; exact ⟨f p, ⟨p, hp, rfl⟩, hp, rfl⟩
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have h2le : 2 * (S.offDiag.image f).card ≤ S.offDiag.card := by
      calc 2 * (S.offDiag.image f).card
          = ∑ _e ∈ S.offDiag.image f, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ S.offDiag.image f, (S.offDiag.filter fun p => f p = e).card :=
            Finset.sum_le_sum hfib
        _ = S.offDiag.card := hsum
    have hoff : S.offDiag.card = S.card * (S.card - 1) := by
      rw [Finset.offDiag_card]
      cases hS : S.card with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring_nf
        omega
    exact h2le.trans hoff.le
  let C : Set (Sym2 (Fin n)) := ((CA ∪ CB : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ∩ G.edgeSet
  have hC_cov : IsTriangleCover G C := by
    refine ⟨Set.inter_subset_right, fun t ht => ?_⟩
    obtain ⟨a, b, c, hab, hac, hbc, hab', hac', hbc', rfl⟩ := isNClique_three_iff.mp ht
    have hmkA : ∀ x y : Fin n, x.1 < k → y.1 < k → x ≠ y → s(x, y) ∈ CA := fun x y hx hy hxy =>
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hxy⟩, rfl⟩
    have hmkB : ∀ x y : Fin n, k ≤ x.1 → k ≤ y.1 → x ≠ y → s(x, y) ∈ CB := fun x y hx hy hxy =>
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hxy⟩, rfl⟩
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k <;> by_cases hc : c.1 < k
    · exact ⟨s(a, b), ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (hmkA a b ha hb hab)), hab'⟩,
        fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
    · exact ⟨s(a, b), ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (hmkA a b ha hb hab)), hab'⟩,
        fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
    · exact ⟨s(a, c), ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (hmkA a c ha hc hac)), hac'⟩,
        fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
    · exact ⟨s(b, c), ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
          (hmkB b c (by omega) (by omega) hbc)), hbc'⟩,
        fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
    · exact ⟨s(b, c), ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (hmkA b c hb hc hbc)), hbc'⟩,
        fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
    · exact ⟨s(a, c), ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
          (hmkB a c (by omega) (by omega) hac)), hac'⟩,
        fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
    · exact ⟨s(a, b), ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
          (hmkB a b (by omega) (by omega) hab)), hab'⟩,
        fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
    · exact ⟨s(a, b), ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
          (hmkB a b (by omega) (by omega) hab)), hab'⟩,
        fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
  have hC_card : C.ncard ≤ CA.card + CB.card := by
    calc C.ncard ≤ ((CA ∪ CB : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))).ncard :=
          Set.ncard_le_ncard Set.inter_subset_left
      _ = (CA ∪ CB).card := Set.ncard_coe_finset _
      _ ≤ CA.card + CB.card := Finset.card_union_le CA CB
  have hτ := triangleCoverNumber_le_of_cover G hC_cov
  have hA2 : 2 * CA.card ≤ A.card * (A.card - 1) := htwo_offDiag A
  have hB2 : 2 * CB.card ≤ B.card * (B.card - 1) := htwo_offDiag B
  rw [hAcard] at hA2
  rw [hBcard] at hB2
  have hk_cases : n = 2 * k ∨ n = 2 * k + 1 := by omega
  rcases hk_cases with h2k | h2k1
  · have hnk : n - k = k := by omega
    rw [hnk] at hB2
    have hmul : 2 * (k * (k - 1) + k * (k - 1)) ≤ (2 * k - 1) * (2 * k - 1) := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this]
        nlinarith
    have hsub1 : n - 1 = 2 * k - 1 := by omega
    rw [hsub1]
    omega
  · have hnk : n - k = k + 1 := by omega
    rw [hnk] at hB2
    have hmul : 2 * (k * (k - 1) + (k + 1) * (k + 1 - 1)) ≤ (2 * k) * (2 * k) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        nlinarith
    have hsub1 : n - 1 = 2 * k := by omega
    rw [hsub1]
    omega

private lemma kn_arith (n a b c pA pB pC : ℕ)
    (hn7 : 7 ≤ n)
    (ha : a = n / 3) (hb : b = (n + 1) / 3) (hc : c = (n + 2) / 3)
    (hPA : (a - 1) * (a - 1) ≤ 8 * pA + (if a = 4 then 1 else if a = 2 then 1 else 0))
    (hPB : (b - 1) * (b - 1) ≤ 8 * pB + (if b = 4 then 1 else if b = 2 then 1 else 0))
    (hPC : (c - 1) * (c - 1) ≤ 8 * pC + (if c = 4 then 1 else if c = 2 then 1 else 0)) :
    (n - 1) * (n - 1) ≤ 8 * (a * a + (if n % 3 = 2 then 1 else 0) + pA + pB + pC) := by
  have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with hr0 | hr1 | hr2
  · have hb_eq : b = a := by omega
    have hc_eq : c = a := by omega
    have hn_eq : n = 3 * a := by omega
    have ha3 : 3 ≤ a := by omega
    rw [if_neg (by omega : n % 3 ≠ 2), add_zero]
    have hA' : (a - 1) * (a - 1) ≤ 8 * pA + 1 := by split_ifs at hPA <;> omega
    have hB' : (a - 1) * (a - 1) ≤ 8 * pB + 1 := by rw [hb_eq] at hPB; split_ifs at hPB <;> omega
    have hC' : (a - 1) * (a - 1) ≤ 8 * pC + 1 := by rw [hc_eq] at hPC; split_ifs at hPC <;> omega
    have h1 : (n - 1) = 3 * a - 1 := by omega
    rw [h1]
    zify [show 1 ≤ a by omega, show 1 ≤ 3 * a by omega] at hA' hB' hC' ⊢
    nlinarith
  · have hb_eq : b = a := by omega
    have hc_eq : c = a + 1 := by omega
    have hn_eq : n = 3 * a + 1 := by omega
    rw [if_neg (by omega : n % 3 ≠ 2), add_zero]
    by_cases ha2 : a = 2
    · subst ha2
      have hb2 : b = 2 := by omega
      have hc3 : c = 3 := by omega
      have hn7' : n = 7 := by omega
      subst hb2; subst hc3; subst hn7'
      simp at hPC
      omega
    · have ha3 : 3 ≤ a := by omega
      have hA' : (a - 1) * (a - 1) ≤ 8 * pA + 1 := by split_ifs at hPA <;> omega
      have hB' : (a - 1) * (a - 1) ≤ 8 * pB + 1 := by rw [hb_eq] at hPB; split_ifs at hPB <;> omega
      have hC' : a * a ≤ 8 * pC + 1 := by
        rw [hc_eq, Nat.add_sub_cancel] at hPC; split_ifs at hPC <;> omega
      have h1 : n - 1 = 3 * a := by omega
      rw [h1]
      zify [show 1 ≤ a by omega] at hA' hB' hC' ⊢
      nlinarith
  · have hb_eq : b = a + 1 := by omega
    have hc_eq : c = a + 1 := by omega
    have hn_eq : n = 3 * a + 2 := by omega
    rw [if_pos hr2]
    by_cases ha2 : a = 2
    · subst ha2
      have hb3 : b = 3 := by omega
      have hc3 : c = 3 := by omega
      have hn8 : n = 8 := by omega
      subst hb3; subst hc3; subst hn8
      simp at hPB hPC
      omega
    · by_cases ha3 : a = 3
      · subst ha3
        have hb4 : b = 4 := by omega
        have hc4 : c = 4 := by omega
        have hn11 : n = 11 := by omega
        subst hb4; subst hc4; subst hn11
        simp at hPA hPB hPC
        omega
      · have ha4 : 4 ≤ a := by omega
        have hA' : (a - 1) * (a - 1) ≤ 8 * pA + 1 := by split_ifs at hPA <;> omega
        have hB' : a * a ≤ 8 * pB + 1 := by
          rw [hb_eq, Nat.add_sub_cancel] at hPB; split_ifs at hPB <;> omega
        have hC' : a * a ≤ 8 * pC + 1 := by
          rw [hc_eq, Nat.add_sub_cancel] at hPC; split_ifs at hPC <;> omega
        have h1 : n - 1 = 3 * a + 1 := by omega
        rw [h1]
        zify [show 1 ≤ a by omega] at hA' hB' hC' ⊢
        nlinarith

private lemma complete_packing_bound :
    ∀ n : ℕ, 3 ≤ n →
      ∃ P : Finset (Finset (Fin n)),
        IsTrianglePacking (⊤ : SimpleGraph (Fin n)) (P : Set (Finset (Fin n))) ∧
        (n - 1) * (n - 1) ≤ 8 * P.card + (if n = 4 then 1 else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn3
    classical
    by_cases hn3eq : n = 3
    · subst hn3eq
      refine ⟨{{0, 1, 2}}, ⟨?_, ?_⟩, by decide⟩
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_singleton] at ht
        subst ht
        exact isNClique_three_iff.mpr
          ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
      · intro t₁ ht₁ t₂ ht₂ hne
        rw [Finset.mem_coe, Finset.mem_singleton] at ht₁ ht₂
        exact (hne (ht₁.trans ht₂.symm)).elim
    by_cases hn4eq : n = 4
    · subst hn4eq
      refine ⟨{{0, 1, 2}}, ⟨?_, ?_⟩, by decide⟩
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_singleton] at ht
        subst ht
        exact isNClique_three_iff.mpr
          ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
      · intro t₁ ht₁ t₂ ht₂ hne
        rw [Finset.mem_coe, Finset.mem_singleton] at ht₁ ht₂
        exact (hne (ht₁.trans ht₂.symm)).elim
    by_cases hn5eq : n = 5
    · subst hn5eq
      let t₁ : Finset (Fin 5) := {0, 1, 2}
      let t₂ : Finset (Fin 5) := {0, 3, 4}
      refine ⟨{t₁, t₂}, ⟨?_, ?_⟩, by decide⟩
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact isNClique_three_iff.mpr
            ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
        · exact isNClique_three_iff.mpr
            ⟨0, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
      · intro s₁ hs₁ s₂ hs₂ hne
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
        have h12 : ((t₁ : Set (Fin 5)) ∩ (t₂ : Set (Fin 5))).ncard ≤ 1 := by
          have : ((t₁ : Set (Fin 5)) ∩ (t₂ : Set (Fin 5))) = ((t₁ ∩ t₂ : Finset (Fin 5)) : Set (Fin 5)) := by simp
          rw [this, Set.ncard_coe_finset]
          decide
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact h12
        · rw [Set.inter_comm]; exact h12
        · exact (hne rfl).elim
    by_cases hn6eq : n = 6
    · subst hn6eq
      let t₁ : Finset (Fin 6) := {0, 1, 2}
      let t₂ : Finset (Fin 6) := {0, 3, 4}
      let t₃ : Finset (Fin 6) := {1, 3, 5}
      let t₄ : Finset (Fin 6) := {2, 4, 5}
      let P6 : Finset (Finset (Fin 6)) := {t₁, t₂, t₃, t₄}
      refine ⟨P6, ⟨?_, ?_⟩, by decide⟩
      · intro t ht
        simp only [P6, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact isNClique_three_iff.mpr
            ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
        · exact isNClique_three_iff.mpr
            ⟨0, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
        · exact isNClique_three_iff.mpr
            ⟨1, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
        · exact isNClique_three_iff.mpr
            ⟨2, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
      · intro s₁ hs₁ s₂ hs₂ hne
        have hEq : ((s₁ : Set (Fin 6)) ∩ (s₂ : Set (Fin 6))) =
            ((s₁ ∩ s₂ : Finset (Fin 6)) : Set (Fin 6)) := by simp
        rw [hEq, Set.ncard_coe_finset]
        simp only [P6, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
        rcases hs₁ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl <;>
          first | exact (hne rfl).elim | decide
    -- Inductive step: n ≥ 7
    have hn7 : 7 ≤ n := by omega
    let a : ℕ := n / 3
    let b : ℕ := (n + 1) / 3
    let c : ℕ := (n + 2) / 3
    have habc : a + b + c = n := by omega
    have ha2 : 2 ≤ a := by omega
    have hab : a ≤ b := by omega
    have hbc : b ≤ c := by omega
    have hcn : c < n := by omega
    -- Embeddings of the three disjoint blocks A (Fin a), B (Fin b), C (Fin c) into Fin n
    let embA : Fin a ↪ Fin n := ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (congrArg (fun t : Fin n => t.1) h)⟩
    let embB : Fin b ↪ Fin n := ⟨fun j => ⟨a + j.1, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let embC : Fin c ↪ Fin n := ⟨fun l => ⟨a + b + l.1, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hembA : ∀ i : Fin a, (embA i).1 = i.1 := fun _ => rfl
    have hembB : ∀ j : Fin b, (embB j).1 = a + j.1 := fun _ => rfl
    have hembC : ∀ l : Fin c, (embC l).1 = a + b + l.1 := fun _ => rfl
    have hblock : ∀ (x : Fin n),
        (x.1 < a) ∨ (a ≤ x.1 ∧ x.1 < a + b) ∨ (a + b ≤ x.1) := fun x => by omega
    -- Cross-triangles from K_{a,a,a}: {embA i, embB ⟨j, _⟩, embC ⟨(i+j)%a, _⟩}
    let crossTri : Fin a × Fin a → Finset (Fin n) := fun p =>
      {embA p.1, embB ⟨p.2.1, by omega⟩, embC ⟨(p.1.1 + p.2.1) % a, by
        have := Nat.mod_lt (p.1.1 + p.2.1) (by omega : 0 < a); omega⟩}
    let Pcross : Finset (Finset (Fin n)) := Finset.univ.image crossTri
    have hcross_inj : Function.Injective crossTri := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      have hi1 : embA i₁ ∈ crossTri (i₂, j₂) := heq ▸ by simp [crossTri]
      have hj1 : embB ⟨j₁.1, by omega⟩ ∈ crossTri (i₂, j₂) := heq ▸ by simp [crossTri]
      simp only [crossTri, Finset.mem_insert, Finset.mem_singleton] at hi1 hj1
      have hi_eq : i₁ = i₂ := by
        rcases hi1 with h | h | h
        · exact embA.injective h
        · have hval := congrArg Fin.val h; rw [hembA, hembB] at hval; dsimp only at hval; omega
        · have hval := congrArg Fin.val h; rw [hembA, hembC] at hval; dsimp only at hval; omega
      have hj_eq : j₁ = j₂ := by
        rcases hj1 with h | h | h
        · have hval := congrArg Fin.val h; rw [hembB, hembA] at hval; dsimp only at hval; omega
        · exact Fin.ext (by have hval := congrArg Fin.val h; rw [hembB, hembB] at hval; dsimp only at hval; omega)
        · have hval := congrArg Fin.val h; rw [hembB, hembC] at hval; dsimp only at hval
          have hj1_lt := j₁.2; omega
      exact Prod.ext hi_eq hj_eq
    have hPcross_card : Pcross.card = a * a := by
      rw [Finset.card_image_of_injective _ hcross_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
    -- Extra cross-triangle when n % 3 = 2 (then b = a + 1 and c = a + 1)
    let Pextra : Finset (Finset (Fin n)) :=
      if h : a < b ∧ a < c then
        {{embA ⟨0, by omega⟩, embB ⟨a, h.1⟩, embC ⟨a, h.2⟩}}
      else ∅
    have hPextra_card : Pextra.card = if n % 3 = 2 then 1 else 0 := by
      dsimp only [Pextra]
      split_ifs with h1 h2 h2
      · simp
      · omega
      · omega
      · simp
    -- Recursive packings inside A, B, C (empty when size < 3)
    have hex_sub : ∀ k : ℕ, k < n →
        ∃ P : Finset (Finset (Fin k)),
          IsTrianglePacking (⊤ : SimpleGraph (Fin k)) (P : Set (Finset (Fin k))) ∧
          (k - 1) * (k - 1) ≤ 8 * P.card + (if k = 4 then 1 else if k = 2 then 1 else 0) := by
      intro k hk
      by_cases hk3 : 3 ≤ k
      · obtain ⟨P, hP, hcard⟩ := ih k hk hk3
        refine ⟨P, hP, ?_⟩
        split_ifs at hcard ⊢ <;> omega
      · refine ⟨∅, ⟨fun _ h => (Finset.notMem_empty _ (Finset.mem_coe.mp h)).elim,
            fun _ h => (Finset.notMem_empty _ (Finset.mem_coe.mp h)).elim⟩, ?_⟩
        have hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk2 with rfl | rfl | rfl <;> simp
    obtain ⟨PA₀, hPA₀, hPA_card⟩ := hex_sub a (by omega)
    obtain ⟨PB₀, hPB₀, hPB_card⟩ := hex_sub b (by omega)
    obtain ⟨PC₀, hPC₀, hPC_card⟩ := hex_sub c hcn
    let liftPack : ∀ {k : ℕ} (emb : Fin k ↪ Fin n), Finset (Finset (Fin k)) → Finset (Finset (Fin n)) :=
      fun emb P => P.image fun t => t.image emb
    have hlift_card : ∀ {k : ℕ} (emb : Fin k ↪ Fin n) (P : Finset (Finset (Fin k))),
        (liftPack emb P).card = P.card := by
      intro k emb P
      refine Finset.card_image_of_injective P ?_
      intro t₁ t₂ h
      dsimp only at h
      ext x
      constructor <;> intro hx
      · have : emb x ∈ t₂.image emb := h ▸ Finset.mem_image_of_mem emb hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
        exact emb.injective hyx ▸ hy
      · have : emb x ∈ t₁.image emb := h.symm ▸ Finset.mem_image_of_mem emb hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
        exact emb.injective hyx ▸ hy
    let PA := liftPack embA PA₀
    let PB := liftPack embB PB₀
    let PC := liftPack embC PC₀
    let P : Finset (Finset (Fin n)) := Pcross ∪ Pextra ∪ PA ∪ PB ∪ PC
    -- Helper: block classification of elements in each family
    have hPA_blk : ∀ t ∈ PA, ∀ x ∈ t, x.1 < a := by
      intro t ht x hx
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact i.2
    have hPB_blk : ∀ t ∈ PB, ∀ x ∈ t, a ≤ x.1 ∧ x.1 < a + b := by
      intro t ht x hx
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨by rw [hembB]; omega, by rw [hembB]; omega⟩
    have hPC_blk : ∀ t ∈ PC, ∀ x ∈ t, a + b ≤ x.1 := by
      intro t ht x hx
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hembC]; omega
    have hcross_card_in_blk : ∀ t ∈ Pcross ∪ Pextra,
        (t.filter fun x => x.1 < a).card = 1 ∧
        (t.filter fun x => a ≤ x.1 ∧ x.1 < a + b).card = 1 ∧
        (t.filter fun x => a + b ≤ x.1).card = 1 := by
      intro t ht
      rcases Finset.mem_union.mp ht with hcr | hex
      · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hcr
        have h1 : (crossTri (i, j)).filter (fun x => x.1 < a) = {embA i} := by
          ext x; simp only [crossTri, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx⟩
            · rfl
            · rw [hembB] at hx; dsimp only at hx; omega
            · rw [hembC] at hx; dsimp only at hx; omega
          · rintro rfl; exact ⟨Or.inl rfl, i.2⟩
        have h2 : (crossTri (i, j)).filter (fun x => a ≤ x.1 ∧ x.1 < a + b) = {embB ⟨j.1, by omega⟩} := by
          ext x; simp only [crossTri, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx⟩
            · rw [hembA] at hx; omega
            · rfl
            · rw [hembC] at hx; dsimp only at hx; omega
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by rw [hembB]; dsimp only; omega, by rw [hembB]; dsimp only; omega⟩
        have h3 : (crossTri (i, j)).filter (fun x => a + b ≤ x.1) =
            {embC ⟨(i.1 + j.1) % a, by have := Nat.mod_lt (i.1 + j.1) (by omega : 0 < a); omega⟩} := by
          ext x; simp only [crossTri, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx⟩
            · rw [hembA] at hx; omega
            · rw [hembB] at hx; dsimp only at hx; have hj_lt := j.2; omega
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by rw [hembC]; dsimp only; omega⟩
        rw [h1, h2, h3]; simp
      · dsimp only [Pextra] at hex
        split_ifs at hex with h
        · rw [Finset.mem_singleton] at hex
          subst hex
          have h1 : ({embA ⟨0, by omega⟩, embB ⟨a, h.1⟩, embC ⟨a, h.2⟩} : Finset (Fin n)).filter
              (fun x => x.1 < a) = {embA ⟨0, by omega⟩} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hx⟩
              · rfl
              · rw [hembB] at hx; dsimp only at hx; omega
              · rw [hembC] at hx; dsimp only at hx; omega
            · rintro rfl; exact ⟨Or.inl rfl, by rw [hembA]; dsimp only; omega⟩
          have h2 : ({embA ⟨0, by omega⟩, embB ⟨a, h.1⟩, embC ⟨a, h.2⟩} : Finset (Fin n)).filter
              (fun x => a ≤ x.1 ∧ x.1 < a + b) = {embB ⟨a, h.1⟩} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hx⟩
              · rw [hembA] at hx; dsimp only at hx; omega
              · rfl
              · rw [hembC] at hx; dsimp only at hx; omega
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by rw [hembB]; dsimp only; omega, by rw [hembB]; dsimp only; omega⟩
          have h3 : ({embA ⟨0, by omega⟩, embB ⟨a, h.1⟩, embC ⟨a, h.2⟩} : Finset (Fin n)).filter
              (fun x => a + b ≤ x.1) = {embC ⟨a, h.2⟩} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hx⟩
              · rw [hembA] at hx; dsimp only at hx; omega
              · rw [hembB] at hx; dsimp only at hx; omega
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by rw [hembC]; dsimp only; omega⟩
          rw [h1, h2, h3]; simp
        · exact (Finset.notMem_empty _ hex).elim
    -- Pairwise edge-disjointness of triangles in `P`
    have hP_pack : IsTrianglePacking (⊤ : SimpleGraph (Fin n)) (P : Set (Finset (Fin n))) := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rw [Finset.mem_coe] at ht
        simp only [P, Finset.mem_union] at ht
        have htop_clique : ∀ s : Finset (Fin n), s.card = 3 → (⊤ : SimpleGraph (Fin n)).IsNClique 3 s :=
          fun s hs => ⟨fun _ _ _ _ hxy => hxy, hs⟩
        rcases ht with (((hcr | hex) | hA) | hB) | hC
        · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hcr
          refine htop_clique _ ?_
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]; intro h
            have hval := congrArg Fin.val h; rw [hembB, hembC] at hval; dsimp only at hval
            have hj_lt := j.2; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => by have hval := congrArg Fin.val h; rw [hembA, hembB] at hval; dsimp only at hval; omega,
                   fun h => by have hval := congrArg Fin.val h; rw [hembA, hembC] at hval; dsimp only at hval; omega⟩
        · dsimp only [Pextra] at hex
          split_ifs at hex with h
          · rw [Finset.mem_singleton] at hex; subst hex
            refine htop_clique _ ?_
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]; intro h'
              have hval := congrArg Fin.val h'; rw [hembB, hembC] at hval; dsimp only at hval; omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h' => by have hval := congrArg Fin.val h'; rw [hembA, hembB] at hval; dsimp only at hval; omega,
                     fun h' => by have hval := congrArg Fin.val h'; rw [hembA, hembC] at hval; dsimp only at hval; omega⟩
          · exact (Finset.notMem_empty _ hex).elim
        · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hA
          exact htop_clique _ (by rw [Finset.card_image_of_injective _ embA.injective, (hPA₀.1 t₀ ht₀).card_eq])
        · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hB
          exact htop_clique _ (by rw [Finset.card_image_of_injective _ embB.injective, (hPB₀.1 t₀ ht₀).card_eq])
        · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hC
          exact htop_clique _ (by rw [Finset.card_image_of_injective _ embC.injective, (hPC₀.1 t₀ ht₀).card_eq])
      · intro t₁ ht₁ t₂ ht₂ hne
        have hEq : ((t₁ : Set (Fin n)) ∩ (t₂ : Set (Fin n))) =
            ((t₁ ∩ t₂ : Finset (Fin n)) : Set (Fin n)) := by simp
        rw [hEq, Set.ncard_coe_finset]
        rw [Finset.mem_coe] at ht₁ ht₂
        have hlift_disj : ∀ {k : ℕ} (emb : Fin k ↪ Fin n) (P₀ : Finset (Finset (Fin k))),
            IsTrianglePacking (⊤ : SimpleGraph (Fin k)) (P₀ : Set (Finset (Fin k))) →
            ∀ s₁ ∈ liftPack emb P₀, ∀ s₂ ∈ liftPack emb P₀, s₁ ≠ s₂ → (s₁ ∩ s₂).card ≤ 1 := by
          intro k emb P₀ hP₀ s₁ hs₁ s₂ hs₂ hsne
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hs₁
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hs₂
          have hune : u₁ ≠ u₂ := fun h => hsne (by rw [h])
          have hinter : u₁.image emb ∩ u₂.image emb = (u₁ ∩ u₂).image emb := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_image]
            constructor
            · rintro ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, h21⟩⟩
              exact ⟨y₁, ⟨hy₁, emb.injective h21 ▸ hy₂⟩, rfl⟩
            · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
              exact ⟨⟨y, hy₁, rfl⟩, ⟨y, hy₂, rfl⟩⟩
          rw [hinter, Finset.card_image_of_injective _ emb.injective]
          have hle := hP₀.2 u₁ hu₁ u₂ hu₂ hune
          have hEq' : ((u₁ : Set (Fin k)) ∩ (u₂ : Set (Fin k))) =
              ((u₁ ∩ u₂ : Finset (Fin k)) : Set (Fin k)) := by simp
          rw [hEq', Set.ncard_coe_finset] at hle
          exact hle
        have hcross_disj : ∀ s₁ ∈ Pcross, ∀ s₂ ∈ Pcross, s₁ ≠ s₂ → (s₁ ∩ s₂).card ≤ 1 := by
          intro s₁ hs₁ s₂ hs₂ hsne
          obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := Finset.mem_image.mp hs₁
          obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := Finset.mem_image.mp hs₂
          by_contra hgt
          have h2 : 1 < (crossTri (i₁, j₁) ∩ crossTri (i₂, j₂)).card := by omega
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
          have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          have ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
          simp only [crossTri, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 hy1 hy2
          have heq_of_2 : (i₁ = i₂ ∧ j₁ = j₂) ∨
              (i₁ = i₂ ∧ (i₁.1 + j₁.1) % a = (i₂.1 + j₂.1) % a) ∨
              (j₁ = j₂ ∧ (i₁.1 + j₁.1) % a = (i₂.1 + j₂.1) % a) := by
            have hA_eq : ∀ z, z = embA i₁ → (z = embA i₂ ∨ z = embB ⟨j₂.1, by omega⟩ ∨
                z = embC ⟨(i₂.1 + j₂.1) % a, by have := Nat.mod_lt (i₂.1 + j₂.1) (by omega : 0 < a); omega⟩) →
                i₁ = i₂ := by
              intro z hz h2'; subst hz
              rcases h2' with h | h | h
              · exact embA.injective h
              · have hval := congrArg Fin.val h; rw [hembA, hembB] at hval; dsimp only at hval; omega
              · have hval := congrArg Fin.val h; rw [hembA, hembC] at hval; dsimp only at hval; omega
            have hB_eq : ∀ z, z = embB ⟨j₁.1, by omega⟩ → (z = embA i₂ ∨ z = embB ⟨j₂.1, by omega⟩ ∨
                z = embC ⟨(i₂.1 + j₂.1) % a, by have := Nat.mod_lt (i₂.1 + j₂.1) (by omega : 0 < a); omega⟩) →
                j₁ = j₂ := by
              intro z hz h2'; subst hz
              rcases h2' with h | h | h
              · have hval := congrArg Fin.val h; rw [hembB, hembA] at hval; dsimp only at hval; omega
              · exact Fin.ext (by have hval := congrArg Fin.val h; rw [hembB, hembB] at hval; dsimp only at hval; omega)
              · have hval := congrArg Fin.val h; rw [hembB, hembC] at hval; dsimp only at hval
                have hj1_lt := j₁.2; omega
            have hC_eq : ∀ z, z = embC ⟨(i₁.1 + j₁.1) % a, by have := Nat.mod_lt (i₁.1 + j₁.1) (by omega : 0 < a); omega⟩ →
                (z = embA i₂ ∨ z = embB ⟨j₂.1, by omega⟩ ∨
                z = embC ⟨(i₂.1 + j₂.1) % a, by have := Nat.mod_lt (i₂.1 + j₂.1) (by omega : 0 < a); omega⟩) →
                (i₁.1 + j₁.1) % a = (i₂.1 + j₂.1) % a := by
              intro z hz h2'; subst hz
              rcases h2' with h | h | h
              · have hval := congrArg Fin.val h; rw [hembC, hembA] at hval; dsimp only at hval; omega
              · have hval := congrArg Fin.val h; rw [hembC, hembB] at hval; dsimp only at hval
                have hj2_lt := j₂.2; omega
              · have hval := congrArg Fin.val h; rw [hembC, hembC] at hval; dsimp only at hval; omega
            rcases hx1 with hxA | hxB | hxC <;> rcases hy1 with hyA | hyB | hyC
            · exact (hxy (hxA.trans hyA.symm)).elim
            · exact Or.inl ⟨hA_eq x hxA hx2, hB_eq y hyB hy2⟩
            · exact Or.inr (Or.inl ⟨hA_eq x hxA hx2, hC_eq y hyC hy2⟩)
            · exact Or.inl ⟨hA_eq y hyA hy2, hB_eq x hxB hx2⟩
            · exact (hxy (hxB.trans hyB.symm)).elim
            · exact Or.inr (Or.inr ⟨hB_eq x hxB hx2, hC_eq y hyC hy2⟩)
            · exact Or.inr (Or.inl ⟨hA_eq y hyA hy2, hC_eq x hxC hx2⟩)
            · exact Or.inr (Or.inr ⟨hB_eq y hyB hy2, hC_eq x hxC hx2⟩)
            · exact (hxy (hxC.trans hyC.symm)).elim
          have hmod_cancel : ∀ u v w : ℕ, u < a → v < a → w < a → (u + v) % a = (u + w) % a → v = w := by
            intro u v w hu hv hw hmod
            by_cases h1 : u + v < a <;> by_cases h2 : u + w < a
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hmod; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
          have hij_eq : i₁ = i₂ ∧ j₁ = j₂ := by
            rcases heq_of_2 with ⟨hi, hj⟩ | ⟨hi, hmod⟩ | ⟨hj, hmod⟩
            · exact ⟨hi, hj⟩
            · refine ⟨hi, Fin.ext ?_⟩
              subst hi
              exact hmod_cancel i₁.1 j₁.1 j₂.1 i₁.2 j₁.2 j₂.2 hmod
            · refine ⟨Fin.ext ?_, hj⟩
              subst hj
              rw [Nat.add_comm i₁.1 j₁.1, Nat.add_comm i₂.1 j₁.1] at hmod
              exact hmod_cancel j₁.1 i₁.1 i₂.1 j₁.2 i₁.2 i₂.2 hmod
          exact hsne (by rw [hij_eq.1, hij_eq.2])
        have hcr_ex : ∀ s₁ ∈ Pcross, ∀ s₂ ∈ Pextra, (s₁ ∩ s₂).card ≤ 1 := by
          intro s₁ hs₁ s₂ hs₂
          obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hs₁
          dsimp only [Pextra] at hs₂
          split_ifs at hs₂ with h
          · rw [Finset.mem_singleton] at hs₂; subst hs₂
            have hsub : crossTri (i, j) ∩ {embA ⟨0, by omega⟩, embB ⟨a, h.1⟩, embC ⟨a, h.2⟩} ⊆
                {embA ⟨0, by omega⟩} := by
              intro x hx
              have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
              simp only [crossTri, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 ⊢
              rcases hx2 with rfl | rfl | rfl
              · rfl
              · rcases hx1 with h' | h' | h'
                · have hval := congrArg Fin.val h'; rw [hembB, hembA] at hval; dsimp only at hval; omega
                · have hval := congrArg Fin.val h'; rw [hembB, hembB] at hval; dsimp only at hval
                  have hj_lt := j.2; omega
                · have hval := congrArg Fin.val h'; rw [hembB, hembC] at hval; dsimp only at hval; omega
              · rcases hx1 with h' | h' | h'
                · have hval := congrArg Fin.val h'; rw [hembC, hembA] at hval; dsimp only at hval; omega
                · have hval := congrArg Fin.val h'; rw [hembC, hembB] at hval; dsimp only at hval
                  have hj_lt := j.2; omega
                · have hval := congrArg Fin.val h'; rw [hembC, hembC] at hval; dsimp only at hval
                  have hmod := Nat.mod_lt (i.1 + j.1) (by omega : 0 < a); omega
            exact (Finset.card_le_card hsub).trans (by simp)
          · exact (Finset.notMem_empty _ hs₂).elim
        have hcr_blk : ∀ s₁ ∈ Pcross ∪ Pextra, ∀ s₂ ∈ PA ∪ PB ∪ PC, (s₁ ∩ s₂).card ≤ 1 := by
          intro s₁ hs₁ s₂ hs₂
          have h1 := hcross_card_in_blk s₁ hs₁
          rcases Finset.mem_union.mp hs₂ with hsAB | hsC
          · rcases Finset.mem_union.mp hsAB with hsA | hsB
            · have hsub : s₁ ∩ s₂ ⊆ s₁.filter fun x => x.1 < a := fun x hx =>
                Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).1,
                  hPA_blk s₂ hsA x (Finset.mem_inter.mp hx).2⟩
              exact (Finset.card_le_card hsub).trans h1.1.le
            · have hsub : s₁ ∩ s₂ ⊆ s₁.filter fun x => a ≤ x.1 ∧ x.1 < a + b := fun x hx =>
                Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).1,
                  hPB_blk s₂ hsB x (Finset.mem_inter.mp hx).2⟩
              exact (Finset.card_le_card hsub).trans h1.2.1.le
          · have hsub : s₁ ∩ s₂ ⊆ s₁.filter fun x => a + b ≤ x.1 := fun x hx =>
              Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).1,
                hPC_blk s₂ hsC x (Finset.mem_inter.mp hx).2⟩
            exact (Finset.card_le_card hsub).trans h1.2.2.le
        simp only [P, Finset.mem_union] at ht₁ ht₂
        rcases ht₁ with (((h1 | h1) | h1) | h1) | h1 <;>
        rcases ht₂ with (((h2 | h2) | h2) | h2) | h2
        · exact hcross_disj t₁ h1 t₂ h2 hne
        · exact hcr_ex t₁ h1 t₂ h2
        · exact hcr_blk t₁ (Finset.mem_union_left _ h1) t₂ (Finset.mem_union_left _ (Finset.mem_union_left _ h2))
        · exact hcr_blk t₁ (Finset.mem_union_left _ h1) t₂ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
        · exact hcr_blk t₁ (Finset.mem_union_left _ h1) t₂ (Finset.mem_union_right _ h2)
        · rw [Finset.inter_comm]; exact hcr_ex t₂ h2 t₁ h1
        · dsimp only [Pextra] at h1 h2
          split_ifs at h1 h2 with h
          · rw [Finset.mem_singleton] at h1 h2; exact (hne (h1.trans h2.symm)).elim
          · exact (Finset.notMem_empty _ h1).elim
        · exact hcr_blk t₁ (Finset.mem_union_right _ h1) t₂ (Finset.mem_union_left _ (Finset.mem_union_left _ h2))
        · exact hcr_blk t₁ (Finset.mem_union_right _ h1) t₂ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
        · exact hcr_blk t₁ (Finset.mem_union_right _ h1) t₂ (Finset.mem_union_right _ h2)
        · rw [Finset.inter_comm]; exact hcr_blk t₂ (Finset.mem_union_left _ h2) t₁ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        · rw [Finset.inter_comm]; exact hcr_blk t₂ (Finset.mem_union_right _ h2) t₁ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        · exact hlift_disj embA PA₀ hPA₀ t₁ h1 t₂ h2 hne
        · have hemp : t₁ ∩ t₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have hA := hPA_blk t₁ h1 x (Finset.mem_inter.mp hx).1
            have hB := hPB_blk t₂ h2 x (Finset.mem_inter.mp hx).2
            omega
          rw [hemp]; simp
        · have hemp : t₁ ∩ t₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have hA := hPA_blk t₁ h1 x (Finset.mem_inter.mp hx).1
            have hC := hPC_blk t₂ h2 x (Finset.mem_inter.mp hx).2
            omega
          rw [hemp]; simp
        · rw [Finset.inter_comm]; exact hcr_blk t₂ (Finset.mem_union_left _ h2) t₁ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
        · rw [Finset.inter_comm]; exact hcr_blk t₂ (Finset.mem_union_right _ h2) t₁ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
        · have hemp : t₁ ∩ t₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have hB := hPB_blk t₁ h1 x (Finset.mem_inter.mp hx).1
            have hA := hPA_blk t₂ h2 x (Finset.mem_inter.mp hx).2
            omega
          rw [hemp]; simp
        · exact hlift_disj embB PB₀ hPB₀ t₁ h1 t₂ h2 hne
        · have hemp : t₁ ∩ t₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have hB := hPB_blk t₁ h1 x (Finset.mem_inter.mp hx).1
            have hC := hPC_blk t₂ h2 x (Finset.mem_inter.mp hx).2
            omega
          rw [hemp]; simp
        · rw [Finset.inter_comm]; exact hcr_blk t₂ (Finset.mem_union_left _ h2) t₁ (Finset.mem_union_right _ h1)
        · rw [Finset.inter_comm]; exact hcr_blk t₂ (Finset.mem_union_right _ h2) t₁ (Finset.mem_union_right _ h1)
        · have hemp : t₁ ∩ t₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have hC := hPC_blk t₁ h1 x (Finset.mem_inter.mp hx).1
            have hA := hPA_blk t₂ h2 x (Finset.mem_inter.mp hx).2
            omega
          rw [hemp]; simp
        · have hemp : t₁ ∩ t₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have hC := hPC_blk t₁ h1 x (Finset.mem_inter.mp hx).1
            have hB := hPB_blk t₂ h2 x (Finset.mem_inter.mp hx).2
            omega
          rw [hemp]; simp
        · exact hlift_disj embC PC₀ hPC₀ t₁ h1 t₂ h2 hne
    -- Cardinality of P: all 5 families are pairwise disjoint!
    have hdisj_all : P.card = Pcross.card + Pextra.card + PA.card + PB.card + PC.card := by
      have hd1 : Disjoint Pcross Pextra := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have hle := hP_pack.2 t (by simp [P, ht1]) t (by simp [P, ht2])
        -- Direct witness: `embB ⟨a, _⟩ ∈ t` impossible for `t ∈ Pcross`
        obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp ht1
        dsimp only [Pextra] at ht2
        split_ifs at ht2 with h
        · rw [Finset.mem_singleton] at ht2
          have hm : embB ⟨a, h.1⟩ ∈ crossTri (i, j) := ht2 ▸ by simp
          simp only [crossTri, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h' | h'
          · have hval := congrArg Fin.val h'; rw [hembB, hembA] at hval; dsimp only at hval; omega
          · have hval := congrArg Fin.val h'; rw [hembB, hembB] at hval; dsimp only at hval
            have hj_lt := j.2; omega
          · have hval := congrArg Fin.val h'; rw [hembB, hembC] at hval; dsimp only at hval; omega
        · exact Finset.notMem_empty _ ht2
      have hne_cross_blk : ∀ t ∈ Pcross ∪ Pextra, t ∉ PA ∧ t ∉ PB ∧ t ∉ PC := by
        intro t ht
        have hc := hcross_card_in_blk t ht
        refine ⟨fun hA => ?_, fun hB => ?_, fun hC => ?_⟩
        · have h0 : (t.filter fun x => a + b ≤ x.1) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun x hx => by have := hPA_blk t hA x hx; omega
          rw [h0] at hc; simp at hc
        · have h0 : (t.filter fun x => x.1 < a) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun x hx => by have := hPB_blk t hB x hx; omega
          rw [h0] at hc; simp at hc
        · have h0 : (t.filter fun x => x.1 < a) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun x hx => by have := hPC_blk t hC x hx; omega
          rw [h0] at hc; simp at hc
      have hblk_disj_AB : Disjoint PA PB := by
        rw [Finset.disjoint_left]
        intro t hA hB
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(hP_pack.1 t (by simp [P, hA])).card_eq]; omega)
        have h1 := hPA_blk t hA x hx; have h2 := hPB_blk t hB x hx; omega
      have hblk_disj_AC : Disjoint PA PC := by
        rw [Finset.disjoint_left]
        intro t hA hC
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(hP_pack.1 t (by simp [P, hA])).card_eq]; omega)
        have h1 := hPA_blk t hA x hx; have h2 := hPC_blk t hC x hx; omega
      have hblk_disj_BC : Disjoint PB PC := by
        rw [Finset.disjoint_left]
        intro t hB hC
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(hP_pack.1 t (by simp [P, hB])).card_eq]; omega)
        have h1 := hPB_blk t hB x hx; have h2 := hPC_blk t hC x hx; omega
      have hd2 : Disjoint (Pcross ∪ Pextra) PA :=
        Finset.disjoint_left.mpr fun t ht => (hne_cross_blk t ht).1
      have hd3 : Disjoint (Pcross ∪ Pextra ∪ PA) PB :=
        Finset.disjoint_left.mpr fun t ht => by
          rcases Finset.mem_union.mp ht with h1 | h2
          · exact (hne_cross_blk t h1).2.1
          · exact Finset.disjoint_left.mp hblk_disj_AB h2
      have hd4 : Disjoint (Pcross ∪ Pextra ∪ PA ∪ PB) PC :=
        Finset.disjoint_left.mpr fun t ht => by
          rcases Finset.mem_union.mp ht with h1 | h2
          · rcases Finset.mem_union.mp h1 with h11 | h12
            · exact (hne_cross_blk t h11).2.2
            · exact Finset.disjoint_left.mp hblk_disj_AC h12
          · exact Finset.disjoint_left.mp hblk_disj_BC h2
      dsimp only [P]
      rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    refine ⟨P, hP_pack, ?_⟩
    rw [if_neg (by omega : n ≠ 4), add_zero]
    rw [hdisj_all, hPcross_card, hPextra_card, hlift_card, hlift_card, hlift_card]
    exact kn_arith n a b c PA₀.card PB₀.card PC₀.card hn7 rfl rfl rfl hPA_card hPB_card hPC_card

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R5.H2 := by
  intro n G hn7 hcomp
  have hGtop : G = ⊤ := by
    ext u v
    constructor
    · intro h; exact h.ne
    · intro h; exact hcomp u v h
  subst hGtop
  have hcov := complete_cover_bound (⊤ : SimpleGraph (Fin n)) (by omega)
  obtain ⟨P, hP, hPcard⟩ := complete_packing_bound n (by omega)
  rw [if_neg (by omega : n ≠ 4), add_zero] at hPcard
  have hν : P.card ≤ trianglePackingNumber (⊤ : SimpleGraph (Fin n)) := by
    rw [← Set.ncard_coe_finset]
    exact le_trianglePackingNumber_of_packing _ hP
  omega
