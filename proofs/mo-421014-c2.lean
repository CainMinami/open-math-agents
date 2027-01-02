import OMAStatements.S_mo_421014_c2

open Complex UpperHalfPlane EisensteinSeries ModularForm
open scoped Real ArithmeticFunction.sigma

private lemma bernNonzero (k : ℕ) (hk : Odd k) :
    (bernoulli (k + 1) : ℂ) ≠ 0 := by
  obtain ⟨m, rfl⟩ := hk
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
  have hz : riemannZeta (2 * ((m + 1 : ℕ) : ℂ)) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith [Nat.cast_nonneg (α := ℝ) m])
  intro he
  rw [riemannZeta_two_mul_nat (Nat.succ_ne_zero m), he, mul_zero, zero_div] at hz
  exact hz rfl

theorem OMA.solution : type_of% @OMA.S_mo_421014_c2.main := by
  intro k hk z
  rw [riemannZeta_neg_nat_eq_bernoulli, hk.neg_one_pow]
  split
  next h =>
    have hev : Even (k + 1) := hk.add_one
    rw [q_expansion_bernoulli h hev z]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, zpow_natCast]
    have hb := bernNonzero k hk
    have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
    ring
  next h =>
    have h1 : k = 1 := by obtain ⟨m, hm⟩ := hk; omega
    subst k
    rw [E2_eq_tsum_cexp]
    norm_num [bernoulli_two]
    ring
