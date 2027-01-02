import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1

/-
# A uniform lift from the square in Ordowski's conjecture

-- Credit: @djinyus
-- Source: https://oeis.org/A108866 (Thomas Ordowski)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/114133
-- Credit: @alecdibble (valuation helpers, binomial identity, reflection and indexing)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/431349
-- Credit: @djinyus (scaled numerator criterion)

Write F(n) = n R(n). Pairing complementary indices supplies TWO copies of
the scaling factor. In F(p m) with m = p^a, a ≥ 2, the terms with index
prime to p vanish modulo p⁶. At index p k the denominators cancel down
to those for F(m). Removing the unit factors from the binomial product
costs p³, the smaller binomial supplies another p and the two fractions
m/k and m/(m-k) supply one p each. Thus the residue stabilizes already
at the square. No hypothesis on harmonic numbers enters the lift.
-/

namespace OMA.R_OeisA108866_conjecture_R1_H1_R1_H2_R2

open OeisA108866 Finset

private theorem val_add {p : ℕ} [Fact p.Prime] {v : ℤ} {x y : ℚ}
    (hx : (x ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) (hy : (y ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) : ((x + y) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases h : x + y = 0
  · exact Or.inl h
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

private theorem val_sum {p : ℕ} [Fact p.Prime] {v : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (h : ∀ i ∈ s, ((f i) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) :
    ((∑ i ∈ s, f i) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact val_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem val_mul {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (hx : (x ∈ {q : ℚ | q = 0 ∨ a ≤ padicValRat p q})) (hy : (y ∈ {q : ℚ | q = 0 ∨ b ≤ padicValRat p q})) :
    ((x*y) ∈ {q : ℚ | q = 0 ∨ (a+b) ≤ padicValRat p q}) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hz : x*y = 0
  · exact Or.inl hz
  exact Or.inr (by rw [padicValRat.mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)]; omega)

private theorem nat_val_at_least_zero (p k : ℕ) : ((k : ℚ) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) :=
  Or.inr (zero_le_padicValRat_of_nat k)

private theorem inverse_nat_val {p k : ℕ} [Fact p.Prime] (hk : ¬ p ∣ k) :
    (((k : ℚ)⁻¹) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) := by
  right
  rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk, Nat.cast_zero, neg_zero]

private theorem inverse_nat_pow_val {p k j : ℕ} [Fact p.Prime] (hk : ¬ p ∣ k) :
    ((((k : ℚ)^j)⁻¹) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) := by
  right
  rw [padicValRat.inv, padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk,
    Nat.cast_zero, mul_zero, neg_zero]

private theorem val_neg {p : ℕ} {j : ℤ} {x : ℚ} (h : (x ∈ {q : ℚ | q = 0 ∨ j ≤ padicValRat p q})) :
    ((-x) ∈ {q : ℚ | q = 0 ∨ j ≤ padicValRat p q}) := by
  rcases h with rfl | h
  · exact Or.inl (neg_zero)
  right
  simpa only [padicValRat.neg] using h

private theorem vSub {p : ℕ} [Fact p.Prime] {v : ℤ} {x y : ℚ}
    (hx : (x ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) (hy : (y ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) : ((x-y) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  simpa only [sub_eq_add_neg] using val_add hx (val_neg hy)

private theorem vP {p n : ℕ} [Fact p.Prime] : (((p : ℚ)^n) ∈ {q : ℚ | q = 0 ∨ (n : ℤ) ≤ padicValRat p q}) := by
  right
  rw [padicValRat.pow, padicValRat.of_nat, padicValNat_self, Nat.cast_one, mul_one]

private theorem sum_two_pow_div (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / ((i + 1 : ℕ) : ℚ)) =
      ∑ i ∈ Finset.range n, (((n.choose (i + 1) + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hchoose (i : ℕ) : ((n.choose i : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ) =
        (((n + 1).choose (i + 1) : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      have h := Nat.add_one_mul_choose_eq n i
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      exact_mod_cast (Nat.mul_comm (n.choose i) (n + 1)).trans h
    simp only [Nat.choose_self, Nat.cast_add, Nat.cast_one, Nat.choose_succ_succ']
    have hbin :
        (∑ i ∈ Finset.range (n+1), ((((n+1).choose (i+1) : ℕ) : ℚ))) =
          (2 : ℚ) ^ (n+1) - 1 := by
      have hh : (∑ i ∈ Finset.range (n+2), (((n+1).choose i : ℕ) : ℚ)) =
          (2 : ℚ) ^ (n+1) := by exact_mod_cast Nat.sum_range_choose (n+1)
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at hh
      linarith
    have hsum :
        (∑ i ∈ Finset.range n, ((n.choose i : ℕ) : ℚ) / ((i : ℚ) + 1)) =
          ((2 : ℚ) ^ (n+1) - 2) / ((n : ℚ) + 1) := by
      have hbin' : (∑ i ∈ Finset.range n, (((n+1).choose (i+1) : ℕ) : ℚ)) =
          (2 : ℚ) ^ (n+1) - 2 := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hbin
        linarith
      simp only [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
      simp_rw [hchoose]
      rw [← Finset.sum_div, hbin']
    simp only [add_div, Finset.sum_add_distrib]
    rw [hsum]
    have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private theorem square_sum_reflect (f : ℕ → ℚ) (n : ℕ) :
    2 * (∑ i ∈ Finset.range (n-1), f (i+1)) =
      ∑ i ∈ Finset.range (n-1), (f (i+1) + f (n-(i+1))) := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  rw [← Finset.sum_range_reflect (fun j => f (j+1)) (n-1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  congr 1
  omega

private theorem exact_identity {n : ℕ} (hn : 0 < n) :
    ratExpression n =
      ∑ i ∈ Finset.range (n-1), (((n.choose (i+1) + 1 : ℕ) : ℚ) / ((i+1 : ℕ) : ℚ)) := by
  have hcalc := Finset.sum_range_succ
    (fun i => (((n.choose (i + 1) + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ))) (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.choose_self] at hcalc
  rw [ratExpression, if_pos hn]
  simp only [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
  rw [sum_two_pow_div, hcalc]
  norm_num
  ring

private theorem pair_value {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (((n.choose k + 1 : ℕ) : ℚ) / (k : ℚ)) +
        (((n.choose (n-k) + 1 : ℕ) : ℚ) / ((n-k : ℕ) : ℚ)) =
      (n : ℚ) * ((n.choose k+1 : ℕ) : ℚ) / ((k : ℚ) * ((n-k : ℕ) : ℚ)) := by
  rw [Nat.choose_symm hkn.le]
  have hk' : (k : ℚ) ≠ 0 := by positivity
  have hn' : ((n-k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n-k ≠ 0 by omega)
  have hadd : ((n-k : ℕ) : ℚ) + (k : ℚ) = (n : ℚ) := by exact_mod_cast Nat.sub_add_cancel hkn.le
  apply (eq_div_iff (mul_ne_zero hk' hn')).2
  calc
    _ = (((n.choose k + 1 : ℕ) : ℚ) / (k : ℚ) * (k : ℚ)) * ((n-k : ℕ) : ℚ) +
        (((n.choose k + 1 : ℕ) : ℚ) / ((n-k : ℕ) : ℚ) * ((n-k : ℕ) : ℚ)) * (k : ℚ) := by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ hk', div_mul_cancel₀ _ hn']
      linear_combination ((n.choose k + 1 : ℕ) : ℚ) * hadd

private theorem multiply_sub_one_digits {p j : ℕ} (hp : 0 < p) (hj : 0 < j) :
    (p*j-1)%p = p-1 ∧ (p*j-1)/p = j-1 := by
  have h : p*j-1 = (p-1)+p*(j-1) := by
    have hm : j-1+1 = j := by omega
    nth_rewrite 1 [← hm]
    rw [Nat.mul_succ]
    omega
  rw [h, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp,
    Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  simp

private theorem sum_filter_dvd_range (f : ℕ → ℚ) {P n : ℕ} (hP : 0 < P) :
    (∑ i ∈ (Finset.range n).filter (fun i => P ∣ i+1), f (i+1)) =
      ∑ j ∈ Finset.range (n/P), f (P*(j+1)) := by
  classical
  symm
  refine Finset.sum_bij (fun j _ => P*(j+1)-1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hm : P * (j+1) ≤ n := by
      calc
        _ ≤ P * (n/P) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n := Nat.mul_div_le _ _
    have hp : 0 < P*(j+1) := by positivity
    simp only [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel (by omega : 1 ≤ P*(j+1))]
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro a ha d hd had
    have hpa : 0 < P*(a+1) := by positivity
    have hpd : 0 < P*(d+1) := by positivity
    have he : P*(a+1) = P*(d+1) := by omega
    exact Nat.succ.inj ((Nat.mul_left_cancel_iff hP).mp he)
  · intro i hi
    have ⟨hin, k, hk⟩ := Finset.mem_filter.mp hi
    have hinn := Finset.mem_range.mp hin
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    refine ⟨k-1, Finset.mem_range.mpr ?_, ?_⟩
    · have hm : k ≤ n/P :=
        (Nat.le_div_iff_mul_le hP).2 (by rw [mul_comm, ← hk]; omega)
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ k), ← hk]
      omega
  · intro j _
    have hp : 0 < P*(j+1) := by positivity
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P*(j+1))]

private theorem divide_two_val {p : ℕ} [hp : Fact p.Prime] {q : ℚ} {v : ℤ}
    (hp2 : 2 < p) (h : ((2*q) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) : (q ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  have hd : ¬p ∣ (2 : ℕ) := fun h => (Nat.le_of_dvd (by decide) h).not_gt hp2
  have hv := val_mul h (inverse_nat_val hd)
  change (((2*q)*((2 : ℚ)⁻¹)) ∈ {q : ℚ | q = 0 ∨ (v+0) ≤ padicValRat p q}) at hv
  have he : (2*q)*((2 : ℚ)⁻¹) = q := by ring
  simpa [he] using hv

private theorem prod_filter_dvd_range (f : ℕ → ℚ) {P n : ℕ} (hP : 0 < P) :
    (∏ i ∈ (Finset.range n).filter (fun i => P ∣ i+1), f (i+1)) =
      ∏ j ∈ Finset.range (n/P), f (P*(j+1)) := by
  classical
  symm
  refine Finset.prod_bij (fun j _ => P*(j+1)-1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hm : P * (j+1) ≤ n := by
      calc
        _ ≤ P * (n/P) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n := Nat.mul_div_le _ _
    have hp : 0 < P*(j+1) := by positivity
    simp only [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel (by omega : 1 ≤ P*(j+1))]
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro a ha d hd had
    have hpa : 0 < P*(a+1) := by positivity
    have hpd : 0 < P*(d+1) := by positivity
    have he : P*(a+1) = P*(d+1) := by omega
    exact Nat.succ.inj ((Nat.mul_left_cancel_iff hP).mp he)
  · intro i hi
    have ⟨hin, k, hk⟩ := Finset.mem_filter.mp hi
    have hinn := Finset.mem_range.mp hin
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    refine ⟨k-1, Finset.mem_range.mpr ?_, ?_⟩
    · have hm : k ≤ n/P :=
        (Nat.le_div_iff_mul_le hP).2 (by rw [mul_comm, ← hk]; omega)
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ k), ← hk]
      omega
  · intro j _
    have hp : 0 < P*(j+1) := by positivity
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P*(j+1))]

private theorem falling (n k : ℕ) (hk : k < n) :
    (∏ i ∈ range k, (1 - (n : ℚ) / ((i+1 : ℕ) : ℚ))) =
      (-1 : ℚ)^k * ((n-1).choose k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,ih (by omega),pow_succ]
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq (n-1) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : k ≤ n-1),
      Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h
    have non : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [(eq_div_iff non).mpr h]
    push_cast
    field_simp
    ring

private theorem choose_product {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (-1 : ℚ)^k * (n.choose k : ℚ) = -((n : ℚ) / (k : ℚ)) *
      ∏ i ∈ range (k-1), (1 - (n : ℚ) / ((i+1 : ℕ) : ℚ)) := by
  rw [falling n _ (by omega)]
  have he := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel hk] at he
  have he' : (n.choose k : ℚ) * (k : ℚ) = (n : ℚ) * ((n-1).choose (k-1) : ℚ) :=
    by exact_mod_cast he.symm
  have sign : (-1 : ℚ)^k = (-1 : ℚ)^(k-1) * (-1) := by
    rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [sign,(eq_div_iff (by positivity : (k : ℚ) ≠ 0)).mpr he']
  ring

private theorem split_product {p m k : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hk : 0 < k) (hkm : k < m) :
    ((p*m).choose (p*k) : ℚ) = (m.choose k : ℚ) *
      ∏ i ∈ (range (p*k-1)).filter (fun i => ¬ p ∣ i+1),
        (1 - ((p*m : ℕ) : ℚ) / ((i+1 : ℕ) : ℚ)) := by
  let f := fun t : ℕ => 1 - ((p*m : ℕ) : ℚ) / (t : ℚ)
  have he := prod_filter_dvd_range f (n := p*k-1) hp.pos
  rw [(multiply_sub_one_digits hp.pos hk).2] at he
  have hp0 := hp.pos
  have red (j : ℕ) : f (p*(j+1)) = 1 - (m : ℚ) / ((j+1 : ℕ) : ℚ) := by
    unfold f
    push_cast
    field_simp
  simp_rw [red] at he
  have sg : (-1 : ℚ)^(p*k) = (-1 : ℚ)^k := by
    rw [pow_mul,(hp.odd_of_ne_two hodd.ne').neg_one_pow]
  apply mul_left_cancel₀ (show (-1 : ℚ)^(p*k) ≠ 0 by norm_num)
  rw [choose_product (Nat.mul_pos hp.pos hk) (Nat.mul_le_mul_left p hkm.le),
    ← mul_assoc,sg,choose_product hk hkm.le]
  have sp := prod_filter_mul_prod_filter_not (range (p*k-1)) (fun i => p ∣ i+1)
    (fun i => f (i+1))
  rw [he] at sp
  have div : ((p*m : ℕ) : ℚ) / ((p*k : ℕ) : ℚ) = (m : ℚ) / (k : ℚ) := by
    push_cast
    field_simp
  rw [div,mul_assoc]
  exact congrArg (fun x => -((m : ℚ) / (k : ℚ)) * x) sp.symm

private theorem prime_val_one {p : ℕ} [hp : Fact p.Prime] : ((p : ℚ) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) :=
  Or.inr (by rw [padicValRat.self hp.out.one_lt])

private theorem deep {p : ℕ} [Fact p.Prime] {a b : ℤ} {x : ℚ} (le : a ≤ b)
    (h : x ∈ {q : ℚ | q = 0 ∨ b ≤ padicValRat p q}) :
    x ∈ {q : ℚ | q = 0 ∨ a ≤ padicValRat p q} := by
  rcases h with z|v
  · exact .inl z
  · exact .inr (le.trans v)

private theorem unit_prod {p : ℕ} [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ i ∈ s, f i ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q}) :
    (∏ i ∈ s, (1 - f i)) - 1 ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have hn := h a (mem_insert_self _ _)
    have ho := ih (fun i hi => h i (mem_insert_of_mem hi))
    have ht := val_mul hn (deep (by decide : (0 : ℤ) ≤ 3) ho)
    have hh := vSub (vSub ho hn) ht
    convert hh using 1
    ring

private theorem delta {p a k : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (ha : 2 ≤ a) (hk : 0 < k) (hkm : k < p^a) :
    ((p*p^a).choose (p*k) : ℚ) - ((p^a).choose k : ℚ) ∈
      {q : ℚ | q = 0 ∨ 4 ≤ padicValRat p q} := by
  rw [split_product hp.out hp2 hk hkm,← mul_sub_one]
  have div := hp.out.dvd_choose_pow hk.ne' hkm.ne
  have hc : ((p^a).choose k : ℚ) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q} := by
    obtain ⟨d,hd⟩ := div
    rw [hd,Nat.cast_mul]
    exact val_mul (prime_val_one (p := p)) (nat_val_at_least_zero p d)
  have hbase : ((p*p^a : ℕ) : ℚ) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q} := by
    rw [← pow_succ',Nat.cast_pow]
    exact deep (by omega : (3 : ℤ) ≤ ↑(a+1 : ℕ)) (vP (p := p))
  refine val_mul hc (unit_prod _ _ ?_)
  intro i hi
  rw [div_eq_mul_inv]
  exact val_mul hbase (inverse_nat_val (mem_filter.mp hi).2)

private theorem fraction {p a k : ℕ} [hp : Fact p.Prime]
    (hk : 0 < k) (hkm : k < p^a) :
    ((p^a : ℕ) : ℚ) / (k : ℚ) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q} := by
  have hv : padicValNat p k < a := by
    by_contra! h
    exact hkm.not_ge (Nat.le_of_dvd hk ((pow_dvd_pow p h).trans pow_padicValNat_dvd))
  right
  have p0 := hp.out.pos
  rw [Nat.cast_pow,padicValRat.div (by positivity) (by positivity),padicValRat.pow,
    padicValRat.self hp.out.one_lt,padicValRat.of_nat]
  omega

private theorem weighted (n : ℕ) (hn : 0 < n) :
    2 * ((n : ℚ) * ratExpression n) =
      ∑ i ∈ range (n-1), ((n : ℚ) / ((i+1 : ℕ) : ℚ)) *
        ((n : ℚ) / ((n-(i+1) : ℕ) : ℚ)) * ((n.choose (i+1) : ℚ) + 1) := by
  rw [mul_left_comm,exact_identity hn,
    square_sum_reflect (fun k => (((n.choose k+1 : ℕ) : ℚ) / (k : ℚ))) n,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [pair_value (by omega) (by omega),Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- Stability at a fixed precision independent of the height of the tower. -/
theorem lift_one {p a : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) (ha : 2 ≤ a) :
    ((p*p^a : ℕ) : ℚ)*ratExpression (p*p^a) - ((p^a : ℕ) : ℚ)*ratExpression (p^a)
      ∈ {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} := by
  have p0 := hp.out.pos
  let m := p^a
  have m0 : 0 < m := pow_pos p0 _
  let f (n k : ℕ) := ((n : ℚ)/(k : ℚ))*((n : ℚ)/((n-k : ℕ) : ℚ))*((n.choose k : ℚ)+1)
  apply divide_two_val hp2
  rw [mul_sub,weighted _ (by positivity),weighted _ (by positivity)]
  let S := range (p*m-1)
  change (∑ i ∈ S, f (p*m) (i+1)) - (∑ j ∈ range (m-1), f m (j+1)) ∈ _
  have split := sum_filter_add_sum_filter_not S (fun i => p ∣ i+1) (fun i => f (p*m) (i+1))
  have rest : (∑ i ∈ S.filter (fun i => ¬ p ∣ i+1), f (p*m) (i+1)) ∈
      {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} := by
    refine val_sum _ _ (fun i hi => ?_)
    obtain ⟨hr,nd⟩ := mem_filter.mp hi
    have hr' : i < p*m-1 := mem_range.mp hr
    have nd' : ¬ p ∣ p*m-(i+1) := by
      intro hd
      have e := Nat.dvd_sub (dvd_mul_right p m) hd
      rw [Nat.sub_sub_self (by omega : i+1 ≤ p*m)] at e
      exact nd e
    have hv : ((p*m : ℕ) : ℚ) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q} := by
      unfold m
      rw [← pow_succ',Nat.cast_pow]
      exact deep (by omega : (3 : ℤ) ≤ ↑(a+1 : ℕ)) (vP (p := p))
    have hc := nat_val_at_least_zero p ((p*m).choose (i+1)+1)
    rw [Nat.cast_add,Nat.cast_one] at hc
    unfold f
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact val_mul (val_mul (val_mul hv (inverse_nat_val nd))
      (val_mul hv (inverse_nat_val nd'))) hc
  unfold S at split
  rw [sum_filter_dvd_range (f (p*m)) p0,(multiply_sub_one_digits p0 m0).2] at split
  unfold S
  rw [← split,add_sub_right_comm,← sum_sub_distrib]
  refine val_add (val_sum _ _ ?_) rest
  intro j hj
  have hj' := mem_range.mp hj
  let k := j+1
  have hk : 0 < k := Nat.succ_pos _
  have lt : k < m := by unfold k; omega
  have hmk : 0 < m-k := by omega
  have coeff := val_mul (fraction (p := p) (a := a) hk lt)
    (fraction (p := p) (a := a) hmk (by change m-k < m; omega))
  have e := val_mul coeff (delta hp2 ha hk lt)
  have reduce (b : ℕ) : ((p*m : ℕ) : ℚ) / ((p*b : ℕ) : ℚ) = (m : ℚ) / (b : ℚ) := by
    push_cast
    rw [mul_div_mul_left _ _ (by positivity : (p : ℚ) ≠ 0)]
  change f (p*m) (p*k) - f m k ∈ _
  unfold f
  rw [← Nat.mul_sub_left_distrib, reduce, reduce, ← mul_sub,add_sub_add_right_eq_sub]
  exact e

private theorem scaled_iff {p : ℕ} [hp : Fact p.Prime] (z : ℚ) :
    z.num ≡ 0 [ZMOD (((p^2 : ℕ) : ℤ)^2)] ↔
      (p : ℚ)^2 * z ∈ {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} := by
  by_cases hz : z = 0
  · simp [hz]
  have hn := mt Rat.num_eq_zero.mp hz
  have pn : (p : ℚ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [Int.modEq_zero_iff_dvd,Nat.cast_pow,← pow_mul]
  change (p : ℤ)^4 ∣ z.num ↔ (p : ℚ)^2 * z = 0 ∨ 6 ≤ padicValRat p ((p : ℚ)^2*z)
  rw [or_iff_right (mul_ne_zero pn hz),padicValRat.mul pn hz,padicValRat.pow,
    padicValRat.self hp.out.one_lt,padicValRat_def]
  constructor
  · intro h
    have h1 := (dvd_pow_self (p : ℤ) (by decide : 4 ≠ 0)).trans h
    have hd : p ∣ z.num.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h1)
    have cop := z.reduced
    have den := padicValNat.eq_zero_of_not_dvd (p := p)
      (fun he => hp.out.not_dvd_one (cop ▸ Nat.dvd_gcd hd he))
    have h4 := ((padicValInt_dvd_iff (p := p) 4 z.num).mp h).resolve_left hn
    omega
  · intro h
    exact (padicValInt_dvd_iff (p := p) 4 z.num).mpr (.inr (by omega))

/-- Failure of the square test excludes every higher power, uniformly.
Equivalently, any odd prime-power counterexample forces a square one. -/
theorem descend_to_square {p e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : 2 ≤ e)
    (passes : (ratExpression (p^e)).num ≡ 0 [ZMOD (((p^e : ℕ) : ℤ)^2)]) :
    (ratExpression (p^2)).num ≡ 0 [ZMOD (((p^2 : ℕ) : ℤ)^2)] := by
  let inst : Fact p.Prime := ⟨hp⟩
  let F := fun a : ℕ => ((p^a : ℕ) : ℚ) * ratExpression (p^a)
  have down : ∀ a : ℕ, 2 ≤ a → F a ∈ {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} →
      F 2 ∈ {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} := by
    intro a ha
    induction ha with
    | refl => exact id
    | @step a ha ih =>
      intro h
      apply ih
      have l : F (a+1) - F a ∈ {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} := by
        unfold F
        rw [pow_succ']
        exact lift_one hp2 ha
      simpa only [sub_sub_cancel] using vSub h l
  have weak : (ratExpression (p^e)).num ≡ 0 [ZMOD (((p^2 : ℕ) : ℤ)^2)] := by
    rw [Int.modEq_zero_iff_dvd,Nat.cast_pow,← pow_mul] at passes ⊢
    exact (pow_dvd_pow _ (by omega : 2*2 ≤ e*2)).trans passes
  have h := val_mul (vP (p := p) (n := e-2)) ((scaled_iff _).mp weak)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel he] at h
  have hi : F e ∈ {q : ℚ | q = 0 ∨ 6 ≤ padicValRat p q} := by
    unfold F
    rw [Nat.cast_pow]
    exact deep (by omega : (6 : ℤ) ≤ ↑(e-2 : ℕ)+6) h
  have lo := down e he hi
  unfold F at lo
  rw [Nat.cast_pow] at lo
  exact (scaled_iff _).mpr lo

/-- Both remaining prime-power obligations of the parent follow from
its square obligation alone, with no bound on the exponent. -/
theorem square_suffices (h : OMA.R_OeisA108866_conjecture_R1_H1_R1.H1) :
    OMA.R_OeisA108866_conjecture_R1_H1_R1.H2 ∧
    OMA.R_OeisA108866_conjecture_R1_H1_R1.H3 := by
  constructor
  · intro p hp h17 hw he
    exact h p hp h17 hw (descend_to_square hp (by omega) (by decide : 2 ≤ 3) he)
  · intro p e hp h17 he hw _ pass
    exact h p hp h17 hw (descend_to_square hp (by omega) (by omega : 2 ≤ e) pass)

/-- Ordinary Wolstenholme case, at the square only. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p →
    padicValRat p (∑ i ∈ range (p-1), 1 / ((i+1 : ℕ) : ℚ)) = 3 →
    ¬ (p : ℤ)^4 ∣ (ratExpression (p^2)).num

/-- Higher harmonic order, again at the square only. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p →
    4 ≤ padicValRat p (∑ i ∈ range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    ¬ (p : ℤ)^4 ∣ (ratExpression (p^2)).num

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R1_H1_R1.H2 := by
  intro first higher
  suffices h : OMA.R_OeisA108866_conjecture_R1_H1_R1.H1 from (square_suffices h).1
  intro p hp large hw
  rw [Int.modEq_zero_iff_dvd,Nat.cast_pow,← pow_mul]
  rcases hw.eq_or_lt with h|h
  · exact first p hp large h.symm
  · exact higher p hp large (by omega)

end OMA.R_OeisA108866_conjecture_R1_H1_R1_H2_R2
