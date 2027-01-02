import OMAStatements.S_mo_19905_c2

open OMA.S_mo_19905_c2

private lemma mass (P : Population) : ∑ i, response P i = 1 := by
  simp only [response, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith [P.total]

private lemma lower (n : ℕ) (T : (Fin n → Fin 4) → ℝ) (P Q : Population)
    (h : response P = response Q) :
    1 / 8 ≤ risk n T P 0 ∨ 1 / 8 ≤ risk n T Q (1/4) := by
  have hm : (∑ x : Fin n → Fin 4, ∏ j, response P (x j)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin 4) => response P i)]
    simp [mass]
  have hs : 1 / 4 ≤ risk n T P 0 + risk n T Q (1/4) := by
    unfold risk
    rw [← h, ← Finset.sum_add_distrib]
    calc
      _ = (∑ x : Fin n → Fin 4, ∏ j, response P (x j)) * (1/4) := by rw [hm, one_mul]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro x _
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left
        · linarith [le_abs_self (T x - 0), neg_le_abs (T x - 1/4)]
        · exact Finset.prod_nonneg fun j _ => add_nonneg (P.hb _) (div_nonneg P.hg (by norm_num))
  by_cases ha : 1 / 8 ≤ risk n T P 0
  · exact Or.inl ha
  · right
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_19905_c2.main := by
  intro c
  refine ⟨?_, ?_, ?_⟩
  · intro P q ε h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q
    have he := abs_le.mp (h i)
    have hc := abs_le.mp (h c)
    unfold response at he hc
    unfold knowledge chance
    rw [hi]
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith [P.hg, P.hb i]
  · intro P a b
    let p := response P
    let m := Finset.univ.inf' Finset.univ_nonempty p
    have hm : 0 ≤ m := Finset.le_inf' _ _ fun i _ =>
      add_nonneg (P.hb i) (div_nonneg P.hg (by norm_num))
    have hp : ∑ i, p i = 1 := mass P
    let A : Population := ⟨0, p, le_rfl, fun i => hm.trans
      (Finset.inf'_le p (Finset.mem_univ i)), by rw [zero_add, hp]⟩
    let B : Population := ⟨4*m, fun i => p i - m, by positivity,
      fun i => sub_nonneg.mpr (Finset.inf'_le p (Finset.mem_univ i)), by
        rw [Finset.sum_sub_distrib, hp]
        simp
        <;> ring⟩
    by_cases ha : m/2 ≤ |a - p c|
    · refine ⟨A, ?_, le_max_of_le_left ha⟩
      funext i
      change p i + 0 / 4 = p i
      ring
    · refine ⟨B, ?_, le_max_of_le_left ?_⟩
      · funext i
        change p i - m + 4*m/4 = p i
        ring
      · change m/2 ≤ |a - (p c - m)|
        linarith [neg_le_abs (a - p c), le_abs_self (a - (p c - m))]
  · intro n T
    let A : Population := ⟨0, fun _ => 1/4, le_rfl, fun _ => by norm_num, by norm_num⟩
    let B : Population := ⟨1, fun _ => 0, zero_le_one, fun _ => le_rfl, by simp⟩
    have h : response A = response B := by funext i; norm_num [response, A, B]
    constructor
    · rcases lower n T B A h.symm with hb | ha
      · exact ⟨B, hb⟩
      · exact ⟨A, ha⟩
    · rcases lower n T A B h with ha | hb
      · exact ⟨A, by simpa only [show A.guess = 0 from rfl, zero_div] using ha⟩
      · exact ⟨B, hb⟩
