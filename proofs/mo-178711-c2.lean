import OMAStatements.S_mo_178711_c2

namespace OMA.S_mo_178711_c2

private lemma obj_update_diff {N : ℕ} (x : Fin N → ℝ) (k : Fin N) (t : ℝ) :
    obj (Function.update x k t) - obj x =
      2 * ∑ j ∈ Finset.univ.erase k, ((t - x j) ^ 2 - (x k - x j) ^ 2) := by
  unfold obj
  have h1 : ∀ y : Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, (y i - y j) ^ 2 =
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, (y i - y j) ^ 2 +
        2 * ∑ j ∈ Finset.univ.erase k, (y k - y j) ^ 2 := by
    intro y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrow : ∑ j : Fin N, (y k - y j) ^ 2 = ∑ j ∈ Finset.univ.erase k, (y k - y j) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp
    rw [hrow]
    have hcol : ∑ i ∈ Finset.univ.erase k, ∑ j : Fin N, (y i - y j) ^ 2 =
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, (y i - y j) ^ 2 +
        ∑ i ∈ Finset.univ.erase k, (y k - y i) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      ring
    rw [hcol]
    ring
  rw [h1 (Function.update x k t), h1 x]
  have hsame : ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
      (Function.update x k t i - Function.update x k t j) ^ 2 =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, (x i - x j) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hupd : ∑ j ∈ Finset.univ.erase k, (Function.update x k t k - Function.update x k t j) ^ 2 =
      ∑ j ∈ Finset.univ.erase k, (t - x j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsame, hupd, Finset.sum_sub_distrib]
  ring

private lemma strict_convex_step {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℝ) (k : Fin N)
    (h0 : 0 < x k) (h1 : x k < 1) :
    obj x < max (obj (Function.update x k 0)) (obj (Function.update x k 1)) := by
  have hd0 := obj_update_diff x k 0
  have hd1 := obj_update_diff x k 1
  have hcomb :
      (1 - x k) * (obj (Function.update x k 0) - obj x) +
      x k * (obj (Function.update x k 1) - obj x) =
      2 * ((N - 1 : ℕ) : ℝ) * (x k * (1 - x k)) := by
    rw [hd0, hd1]
    have hsum :
        (1 - x k) * ∑ j ∈ Finset.univ.erase k, ((0 - x j) ^ 2 - (x k - x j) ^ 2) +
        x k * ∑ j ∈ Finset.univ.erase k, ((1 - x j) ^ 2 - (x k - x j) ^ 2) =
        ∑ _j ∈ Finset.univ.erase k, (x k * (1 - x k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hcard : (Finset.univ.erase k).card = N - 1 := by
      simp [Finset.card_erase_of_mem]
    calc (1 - x k) * (2 * ∑ j ∈ Finset.univ.erase k, ((0 - x j) ^ 2 - (x k - x j) ^ 2)) +
          x k * (2 * ∑ j ∈ Finset.univ.erase k, ((1 - x j) ^ 2 - (x k - x j) ^ 2))
        = 2 * ((1 - x k) * ∑ j ∈ Finset.univ.erase k, ((0 - x j) ^ 2 - (x k - x j) ^ 2) +
            x k * ∑ j ∈ Finset.univ.erase k, ((1 - x j) ^ 2 - (x k - x j) ^ 2)) := by ring
      _ = 2 * ∑ _j ∈ Finset.univ.erase k, (x k * (1 - x k)) := by rw [hsum]
      _ = 2 * ((N - 1 : ℕ) : ℝ) * (x k * (1 - x k)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  have hpos : 0 < 2 * ((N - 1 : ℕ) : ℝ) * (x k * (1 - x k)) := by
    have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
    have hxprod : 0 < x k * (1 - x k) := mul_pos h0 (by linarith)
    positivity
  have hle0 : obj (Function.update x k 0) ≤ max (obj (Function.update x k 0)) (obj (Function.update x k 1)) :=
    le_max_left _ _
  have hle1 : obj (Function.update x k 1) ≤ max (obj (Function.update x k 0)) (obj (Function.update x k 1)) :=
    le_max_right _ _
  nlinarith

private lemma obj_binary {N : ℕ} (x : Fin N → ℝ) (hbin : ∀ i, x i = 0 ∨ x i = 1) :
    let c := (Finset.univ.filter (fun i : Fin N => x i = 1)).card
    obj x = 2 * (c : ℝ) * ((N - c : ℕ) : ℝ) := by
  classical
  dsimp only
  set S := Finset.univ.filter (fun i : Fin N => x i = 1)
  have hsum : ∑ i : Fin N, x i = (S.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => x i = 1)]
    have h1 : ∑ i ∈ S, x i = (S.card : ℝ) := by
      have : ∀ i ∈ S, x i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ x i = 1), x i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne := (Finset.mem_filter.mp hi).2
      exact (hbin i).resolve_right hne
    change (∑ i ∈ S, x i) + _ = _
    rw [h1, h0, add_zero]
  have hsq : ∑ i : Fin N, (x i) ^ 2 = (S.card : ℝ) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hbin i with h | h <;> simp [h]
  have hobj : obj x = 2 * ((N : ℝ) * (∑ i : Fin N, (x i) ^ 2) - (∑ i : Fin N, x i) ^ 2) := by
    unfold obj
    have hexp : ∀ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 =
        (N : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin N, x j) + ∑ j : Fin N, (x j) ^ 2 := by
      intro i
      have : ∑ j : Fin N, (x i - x j) ^ 2 =
          ∑ j : Fin N, ((x i) ^ 2 - 2 * x i * x j + (x j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : ∑ i : Fin N, 2 * x i * (∑ j : Fin N, x j) = 2 * (∑ i : Fin N, x i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmul]
    ring
  rw [hobj, hsq, hsum]
  have hle : S.card ≤ N := by simpa using Finset.card_le_univ S
  rw [Nat.cast_sub hle]
  ring

private lemma nat_prod_le_half (N c : ℕ) (hc : c ≤ N) :
    c * (N - c) ≤ (N / 2) * (N - N / 2) := by
  have h1 : (2 * c - N : ℤ) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : (4 * (c : ℤ) * ((N - c : ℕ) : ℤ)) ≤ (N : ℤ) ^ 2 := by
    zify [hc]
    nlinarith
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    have hsub : m + m - m = m := by omega
    rw [hsub]
    zify [hc] at h2 ⊢
    nlinarith
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub]
    have hodd : (2 * (c : ℤ) - (2 * m + 1)) ^ 2 ≥ 1 := by
      have hne : 2 * (c : ℤ) - (2 * m + 1) ≠ 0 := by omega
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    zify [hc]
    nlinarith

private lemma part1 {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    obj x ≤ optVal N := by
  classical
  have hind : ∀ m : ℕ, ∀ y : Fin N → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) →
      (Finset.univ.filter (fun i : Fin N => 0 < y i ∧ y i < 1)).card ≤ m →
      obj y ≤ optVal N := by
    intro m
    induction m with
    | zero =>
      intro y hy hcard
      have hbin : ∀ i : Fin N, y i = 0 ∨ y i = 1 := by
        intro i
        have hnot : ¬ (0 < y i ∧ y i < 1) := by
          intro hmem
          have hi : i ∈ Finset.univ.filter (fun i : Fin N => 0 < y i ∧ y i < 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩
          have hpos := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        have := hy i
        rcases eq_or_lt_of_le this.1 with h0 | h0
        · left; exact h0.symm
        · right
          rcases eq_or_lt_of_le this.2 with h1 | h1
          · exact h1
          · exact absurd ⟨h0, h1⟩ hnot
      rw [obj_binary y hbin]
      unfold optVal
      set c := (Finset.univ.filter (fun i : Fin N => y i = 1)).card
      have hc : c ≤ N := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin N => y i = 1))
      have hle : (c : ℝ) * ((N - c : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) * ((N - N / 2 : ℕ) : ℝ) := by
        exact_mod_cast nat_prod_le_half N c hc
      linarith
    | succ m ih =>
      intro y hy hcard
      set I := Finset.univ.filter (fun i : Fin N => 0 < y i ∧ y i < 1)
      rcases I.eq_empty_or_nonempty with hemp | ⟨k, hk⟩
      · exact ih y hy (by change I.card ≤ m; rw [hemp]; simp)
      · have hk' : 0 < y k ∧ y k < 1 := (Finset.mem_filter.mp hk).2
        have hstep := strict_convex_step hN y k hk'.1 hk'.2
        have hbound : ∀ t : ℝ, (t = 0 ∨ t = 1) → obj (Function.update y k t) ≤ optVal N := by
          intro t ht
          apply ih (Function.update y k t)
          · intro i
            by_cases hik : i = k
            · subst hik; rw [Function.update_self]; rcases ht with rfl | rfl <;> norm_num
            · rw [Function.update_of_ne hik]; exact hy i
          · have hsub : Finset.univ.filter (fun i : Fin N =>
                0 < Function.update y k t i ∧ Function.update y k t i < 1) ⊆ I.erase k := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hik : i ≠ k := by
                intro heq; subst heq; rw [Function.update_self] at hi
                rcases ht with rfl | rfl <;> linarith
              rw [Function.update_of_ne hik] at hi
              exact Finset.mem_erase.mpr ⟨hik, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
            have hle1 := Finset.card_le_card hsub
            have hle2 : (I.erase k).card = I.card - 1 := Finset.card_erase_of_mem hk
            omega
        have hmax : max (obj (Function.update y k 0)) (obj (Function.update y k 1)) ≤ optVal N :=
          max_le (hbound 0 (Or.inl rfl)) (hbound 1 (Or.inr rfl))
        linarith
  exact hind N x hx
    (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin N => 0 < x i ∧ x i < 1)))

private lemma part2 {N : ℕ} (hN : 2 ≤ N) :
    ∃ x : Fin N → ℝ, Monotone x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ obj x = optVal N := by
  let x : Fin N → ℝ := fun i => if i.val < N - N / 2 then 0 else 1
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [x]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · norm_num
    · exfalso; exact h1 (lt_of_le_of_lt hij h2)
    · exact le_rfl
  · intro i
    dsimp [x]
    split_ifs <;> norm_num
  · have hbin : ∀ i : Fin N, x i = 0 ∨ x i = 1 := fun i => by dsimp [x]; split_ifs <;> simp
    rw [obj_binary x hbin]
    unfold optVal
    have hcard : (Finset.univ.filter (fun i : Fin N => x i = 1)).card = N / 2 := by
      have heq : Finset.univ.filter (fun i : Fin N => x i = 1) =
          Finset.univ.filter (fun i : Fin N => N - N / 2 ≤ i.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
        split_ifs with h
        · constructor <;> intro h' <;> [norm_num at h'; omega]
        · constructor <;> intro _ <;> [omega; rfl]
      rw [heq]
      have hcard_lt : (Finset.univ.filter (fun i : Fin N => i.val < N - N / 2)).card =
          N - N / 2 := by
        have hbij : Finset.univ.filter (fun i : Fin N => i.val < N - N / 2) =
            (Finset.range (N - N / 2)).attach.image
              (fun a => ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) (by omega)⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · intro h; exact ⟨i.val, h, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ha
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N))) (p := fun i : Fin N => i.val < N - N / 2)
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hadd
      omega
    rw [hcard]

private lemma part3 {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hopt : obj x = optVal N) :
    (∀ i, x i = 0 ∨ x i = 1) ∧ (∃ i, x i = 0) ∧ (∃ j, x j = 1) := by
  have hbin : ∀ i : Fin N, x i = 0 ∨ x i = 1 := by
    intro k
    have hk := hx k
    rcases eq_or_lt_of_le hk.1 with h0 | h0
    · left; exact h0.symm
    · rcases eq_or_lt_of_le hk.2 with h1 | h1
      · right; exact h1
      · exfalso
        have hstep := strict_convex_step hN x k h0 h1
        have hle0 : obj (Function.update x k 0) ≤ optVal N := by
          apply part1 hN
          intro i
          by_cases hik : i = k
          · subst hik; rw [Function.update_self]; norm_num
          · rw [Function.update_of_ne hik]; exact hx i
        have hle1 : obj (Function.update x k 1) ≤ optVal N := by
          apply part1 hN
          intro i
          by_cases hik : i = k
          · subst hik; rw [Function.update_self]; norm_num
          · rw [Function.update_of_ne hik]; exact hx i
        have hmax : max (obj (Function.update x k 0)) (obj (Function.update x k 1)) ≤ optVal N :=
          max_le hle0 hle1
        linarith
  have hpos : 0 < optVal N := by
    unfold optVal
    have h1 : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 2)
    have h2 : (0 : ℝ) < ((N - N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - N / 2)
    positivity
  refine ⟨hbin, ?_, ?_⟩
  · by_contra hno0
    push Not at hno0
    have hall1 : ∀ i : Fin N, x i = 1 := fun i => (hbin i).resolve_left (hno0 i)
    have hzero : obj x = 0 := by
      unfold obj
      simp [hall1]
    linarith
  · by_contra hno1
    push Not at hno1
    have hall0 : ∀ i : Fin N, x i = 0 := fun i => (hbin i).resolve_right (hno1 i)
    have hzero : obj x = 0 := by
      unfold obj
      simp [hall0]
    linarith

end OMA.S_mo_178711_c2

theorem OMA.solution : type_of% @OMA.S_mo_178711_c2.main :=
  fun _ hN => ⟨OMA.S_mo_178711_c2.part1 hN, OMA.S_mo_178711_c2.part2 hN,
    OMA.S_mo_178711_c2.part3 hN⟩
