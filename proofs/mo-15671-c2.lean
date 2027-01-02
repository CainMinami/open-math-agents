import OMAStatements.S_mo_15671_c2

open OMA.S_mo_15671_c2 PowerSeries

private lemma poch_zero (A : List ℂ) : poch A 0 = 1 := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [poch] at ih ⊢

private lemma poch_step (A : List ℂ) (n : ℕ) :
    poch A (n+1) = poch A n * factors A n := by
  induction A with
  | nil => simp [poch, factors]
  | cons a A ih =>
    simp only [poch, factors, List.map_cons, List.prod_cons,
      Finset.prod_range_succ] at ih ⊢
    rw [ih]
    ring

private lemma factors_ne {B : List ℂ} (h : admissible B) (n : ℕ) :
    factors B n ≠ 0 := by
  induction B with
  | nil => exact one_ne_zero
  | cons b B ih =>
    change (b + n) * factors B n ≠ 0
    exact mul_ne_zero (h b (by simp) n)
      (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

private lemma poch_one (n : ℕ) : poch [1] n = (n.factorial : ℂ) := by
  induction n with
  | zero => simp [poch_zero]
  | succ n ih =>
    rw [poch_step, ih, Nat.factorial_succ]
    simp [factors]
    ring

private lemma hyper_solves (A B : List ℂ) (z : ℂ) (h : admissible B) :
    solves A B z (hyper A B z) := by
  constructor
  · simp [hyper, poch_zero]
  intro n
  have hb : poch B n ≠ 0 := by
    induction n with
    | zero => simp [poch_zero]
    | succ k ih => rw [poch_step]; exact mul_ne_zero ih (factors_ne h k)
  have hf := factors_ne h n
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hs : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [hyper, coeff_mk, poch_step, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private lemma unique_hyper (A B : List ℂ) (z : ℂ) (h : admissible B)
    (f : PowerSeries ℂ) : solves A B z f ↔ f = hyper A B z := by
  have g := hyper_solves A B z h
  refine ⟨fun hf => ?_, fun e => e.symm ▸ g⟩
  apply PowerSeries.ext
  intro n
  induction n with
  | zero => exact hf.1.trans g.1.symm
  | succ n ih =>
    have hs : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_left_cancel₀ (mul_ne_zero hs (factors_ne h n))
    rw [hf.2, g.2, ih]

private lemma poch_append (A C : List ℂ) (n : ℕ) :
    poch (A ++ C) n = poch A n * poch C n := by
  simp only [poch, List.map_append, List.prod_append]

private lemma product_formula (A B C D : List ℂ) (z w : ℂ) :
    hadamard (hyper A B z) (hyper C D w) =
      hyper (A ++ C) (1 :: (B ++ D)) (z*w) := by
  apply PowerSeries.ext
  intro n
  have hl : (1 : ℂ) :: (B ++ D) = [1] ++ (B ++ D) := rfl
  rw [hl]
  simp only [hadamard, hyper, coeff_mk, poch_append, poch_one, mul_pow, div_mul_div_comm]
  ring

private lemma binomial_hyper (a : ℂ) :
    binomialSeries a = hyper [-a] [] 1 := by
  apply PowerSeries.ext
  intro n
  have he : (∏ k ∈ Finset.range n, (a - (k : ℂ))) * (-1 : ℂ)^n =
      ∏ k ∈ Finset.range n, (-a + (k : ℂ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, ← ih]
      ring
  simp [OMA.S_mo_15671_c2.binomialSeries, hyper, poch, he]

theorem OMA.solution : type_of% @OMA.S_mo_15671_c2.main := by
  constructor
  · intro A B C D z w hB hD
    have hd : admissible (1 :: (B ++ D)) := by
      intro b hb n
      simp only [List.mem_cons, List.mem_append] at hb
      rcases hb with rfl | hb | hb
      · exact_mod_cast (show 1 + n ≠ 0 by omega)
      · exact hB b hb n
      · exact hD b hb n
    refine ⟨product_formula A B C D z w, fun f => ?_⟩
    rw [product_formula]
    exact unique_hyper _ _ _ hd f
  · intro a b
    rw [binomial_hyper, binomial_hyper, product_formula, one_mul]
    rfl
