import OMAReductions.R_oeis_a075786_R1

private lemma asymmetric {b n : ℕ} (hb : 1 < b) (hn : n ≠ 0) (hd : b ∣ n) :
    (Nat.digits b n).reverse ≠ Nat.digits b n := by
  intro h
  have e := congrArg List.head? h
  rw [List.head?_reverse, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn)] at e
  have zero : (Nat.digits b n).head? = some 0 := by
    rw [Nat.digits_eq_cons_digits_div hb hn, Nat.mod_eq_zero_of_dvd hd]
    rfl
  exact Nat.getLast_digit_ne_zero b hn (Option.some.inj (e.trans zero))

theorem OMA.solution : OMA.R_oeis_a075786_R1.H1 := by
  intro m p hm hp _ hd
  exact asymmetric (by decide : 1 < 10) (pow_ne_zero p (by omega)) (dvd_pow hd hp.ne_zero)

