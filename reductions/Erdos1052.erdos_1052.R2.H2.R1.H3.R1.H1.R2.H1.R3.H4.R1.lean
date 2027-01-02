import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R2.H1.R3.H4.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R2.H1.R3.H4
-- Credit: @kumagi
-- uses note #3445477

/-!
A compactness obstruction for the prime-power balance. We count prime factors
at adjacent dyadic cutoffs and pass to one limiting support. Related root
accounting appears in #46273, #69270 and the pure power-of-three case under
#70021. Here the tail and the forced intervals are uniform in the exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R3_H4_R1

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Omega Topology

lemma omega_prod (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ S, f p ≠ 0) :
    Ω (∏ p ∈ S, f p) = ∑ p ∈ S, Ω (f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    have hs : ∀ p ∈ s, f p ≠ 0 := fun p hp => hf p (mem_insert_of_mem hp)
    rw [prod_insert h, sum_insert h, cardFactors_mul (hf a (mem_insert_self ..))
      (prod_ne_zero_iff.mpr hs), ih hs]

lemma strip_low {T : Finset ℕ} {u d h : ℕ}
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : u*(∏ p ∈ T, (1+p)) = 2^h*d*(∏ p ∈ T, p)) (n : ℕ) :
    (∏ p ∈ T with p < 2^(n+1), ordCompl[2] (p+1)) ∣ d*(∏ p ∈ T with p < 2^n, p) := by
  let S := T.filter (· < 2^(n+1))
  let L := ∏ p ∈ S, ordCompl[2] (p+1)
  have ha : L ∣ ∏ p ∈ T, (1+p) := by
    refine dvd_trans ?_ (prod_dvd_prod_of_subset S T (1+·) (filter_subset ..))
    apply Finset.prod_dvd_prod_of_dvd
    intro p _
    rw [Nat.add_comm 1]
    exact Nat.ordCompl_dvd _ _
  have hc : L.Coprime 2 := Nat.coprime_prod_left_iff.mpr fun p _ =>
    (Nat.coprime_ordCompl Nat.prime_two (by omega : p+1 ≠ 0)).symm
  have hd : L ∣ d * ∏ p ∈ T, p := by
    apply (hc.pow_right h).dvd_of_dvd_mul_left
    rw [← Nat.mul_assoc, ← bal]
    exact dvd_mul_of_dvd_right ha u
  have hbig : L.Coprime (∏ q ∈ T with ¬q < 2^n, q) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp =>
      Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    obtain ⟨pt, pl⟩ := mem_filter.mp hp
    obtain ⟨qt, ql⟩ := mem_filter.mp hq
    obtain ⟨qp, q2⟩ := ht q qt
    refine (qp.coprime_iff_not_dvd.mpr ?_).symm
    intro dv
    have qne : q ≠ 2^n := by
      intro he
      exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
        (qp.dvd_of_dvd_pow (dvd_of_eq he)))
    have even : 2 ∣ p+1 := by
      have := (ht p pt).1.eq_two_or_odd.resolve_left (ht p pt).2
      omega
    have hh : 2*q ∣ p+1 := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by have := qp.eq_two_or_odd.resolve_left q2; omega)).mul_dvd_of_dvd_of_dvd
      even (dv.trans (Nat.ordCompl_dvd _ _))
    have := Nat.le_of_dvd (by omega : 0 < p+1) hh
    rw [pow_succ] at pl
    omega
  rw [← prod_filter_mul_prod_filter_not T (· < 2^n) (fun p => p), ← Nat.mul_assoc] at hd
  exact hbig.dvd_of_dvd_mul_right hd

/-- Every dyadic interval of index n contains at most Ω(d) + n support primes. -/
lemma remaining {T : Finset ℕ} {u d h : ℕ} (hd : d ≠ 0)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : u*(∏ p ∈ T, (1+p)) = 2^h*d*(∏ p ∈ T, p)) (n : ℕ) :
    ∃ r : ℕ, r ≠ 0 ∧ d*(∏ p ∈ T with p < 2^n, p) =
      (∏ p ∈ T with p < 2^(n+1), ordCompl[2] (p+1))*r ∧
      Ω r + (T.filter fun p => 2^n ≤ p ∧ p < 2^(n+1)).card ≤ Ω d + n := by
  let S := T.filter (· < 2^(n+1))
  let A := T.filter (· < 2^n)
  let f := fun p : ℕ => ordCompl[2] (p+1)
  have fnz (p : ℕ) : f p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : p+1 ≠ 0)).ne'
  have hA (p : ℕ) (hp : p ∈ A) := (ht p (mem_filter.mp hp).1).1
  have hA0 : (∏ p ∈ A, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hA p hp).ne_zero
  obtain ⟨r, hr⟩ : (∏ p ∈ S, f p) ∣ d * ∏ p ∈ A, p := strip_low ht bal n
  have rn : r ≠ 0 := by
    intro e
    rw [e, mul_zero] at hr
    exact mul_ne_zero hd hA0 hr
  refine ⟨r, rn, hr, ?_⟩
  have hF : (∑ p ∈ S, Ω (f p)) + Ω r = Ω d + A.card := by
    have he := congrArg (fun m => Ω m) hr
    rw [cardFactors_mul hd hA0, cardFactors_mul
      (prod_ne_zero_iff.mpr fun p _ => fnz p) rn, omega_prod S f (fun p _ => fnz p),
      omega_prod A (fun p => p) (fun p hp => (hA p hp).ne_zero)] at he
    have ha : (∑ p ∈ A, Ω p) = A.card := by
      simpa using sum_congr (s₁ := A) (s₂ := A) (f := fun p => Ω p)
        (g := fun _ => (1:ℕ)) rfl (fun p hp => cardFactors_apply_prime (hA p hp))
    omega
  have hm : (S.filter fun p => f p = 1).card ≤ n := by
    let j := fun p : ℕ => (p+1).factorization 2
    have he (p : ℕ) (hp : p ∈ S.filter fun q => f q = 1) : 2^(j p) = p+1 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
      change 2^j p * f p = p+1 at h
      simpa only [(mem_filter.mp hp).2, mul_one] using h
    have hc : (S.filter fun p => f p = 1).card ≤ (Icc 2 (n+1)).card := by
      apply card_le_card_of_injOn j
      · intro p hp
        obtain ⟨pt, hl⟩ := mem_filter.mp (mem_filter.mp hp).1
        have := (ht p pt).1.two_le
        apply mem_Icc.mpr
        constructor
        · have hh : 2^1 < 2^(j p) := by rw [he p hp]; omega
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
        · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
          rw [he p hp]
          omega
      · intro p hp q hq hj
        have := he p hp
        rw [hj, he q hq] at this
        omega
    simpa using hc
  have hn : (S.filter fun p => ¬ f p = 1).card ≤ Ω d + A.card - Ω r := by
    apply le_trans _ (show (∑ p ∈ S, Ω (f p)) ≤ Ω d + A.card - Ω r by omega)
    calc
      _ = ∑ _p ∈ S.filter (fun p => ¬ f p = 1), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => ¬ f p = 1), Ω (f p) := by
        refine sum_le_sum fun p hp => cardFactors_pos_iff_one_lt.mpr ?_
        have := fnz p
        have := (mem_filter.mp hp).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  have hs := card_filter_add_card_filter_not (s := S) (fun p => f p = 1)
  have hl : S.filter (· < 2^n) = A := by
    ext p
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)
    simp only [S, A, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le this⟩,h.2⟩⟩
  have hb : S.filter (fun p => ¬p < 2^n) = T.filter (fun p => 2^n ≤ p ∧ p < 2^(n+1)) := by
    ext p
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨h.1.1,not_lt.mp h.2,h.1.2⟩, fun h => ⟨⟨h.1,h.2.2⟩,not_lt.mpr h.2.1⟩⟩
  have hh := card_filter_add_card_filter_not (s := S) (· < 2^n)
  rw [hl,hb] at hh
  omega

/-- Every dyadic interval of index n contains at most Ω(d) + n support primes. -/
lemma window {T : Finset ℕ} {u d h : ℕ} (hd : d ≠ 0)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : u*(∏ p ∈ T, (1+p)) = 2^h*d*(∏ p ∈ T, p)) (n : ℕ) :
    (T.filter fun p => 2^n ≤ p ∧ p < 2^(n+1)).card ≤ Ω d + n := by
  obtain ⟨r, _, _, hr⟩ := remaining hd ht bal n
  omega

lemma reciprocal_tail {T : Finset ℕ} {u d h : ℕ} (hd : d ≠ 0)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : u*(∏ p ∈ T, (1+p)) = 2^h*d*(∏ p ∈ T, p)) (n : ℕ) :
    (∑ p ∈ T with 2^n ≤ p, 1/(1+(p:ℚ))) ≤ 2*((Ω d:ℚ)+n+1)/2^n := by
  suffices ∀ j m : ℕ, T.sup id < 2^(m+j) →
      (∑ p ∈ T with 2^m ≤ p, 1/(1+(p:ℚ))) ≤ 2*((Ω d:ℚ)+m+1)/2^m by
    exact this (T.sup id) n ((Nat.le_add_left _ _).trans_lt (Nat.lt_two_pow_self))
  intro j
  induction j with
  | zero =>
    intro m hm
    have hem : T.filter (2^m ≤ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp, hmp⟩ := mem_filter.mp hp
      exact (not_lt.mpr (hmp.trans (le_sup (f := id) hp))) hm
    rw [hem, sum_empty]
    positivity
  | succ j ih =>
    intro m hm
    have hn := ih (m+1) (by rw [show m+1+j = m+j.succ by omega]; exact hm)
    let U := T.filter (2^m ≤ ·)
    let B := T.filter fun p => 2^m ≤ p ∧ p < 2^(m+1)
    have h1 : U.filter (· < 2^(m+1)) = B := by simp [U, B, filter_filter]
    have h2 : U.filter (fun p => ¬p < 2^(m+1)) = T.filter (2^(m+1) ≤ ·) := by
      ext p
      simp only [U, mem_filter, not_lt]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
        ⟨⟨h.1, le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)) h.2⟩, h.2⟩⟩
    have hb : (∑ p ∈ B, 1/(1+(p:ℚ))) ≤ ((Ω d:ℚ)+m)/2^m := by
      calc
        _ ≤ ∑ _p ∈ B, (1:ℚ)/2^m := by
          apply sum_le_sum
          intro p hp
          have hl : (2:ℚ)^m ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (B.card:ℚ)/2^m := by simp [div_eq_mul_inv]
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast window hd ht bal m
    rw [← sum_filter_add_sum_filter_not U (· < 2^(m+1)), h1, h2]
    refine le_trans (add_le_add hb hn) (le_of_eq ?_)
    push_cast
    rw [pow_succ]
    field_simp
    ring

lemma loss (S : Finset ℕ) :
    (1 - ∑ p ∈ S, 1/(1+(p:ℚ))) * (∏ p ∈ S, (1+(p:ℚ))) ≤ ∏ p ∈ S, (p:ℚ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha, prod_insert ha]
    have hsum : 0 ≤ ∑ p ∈ S, 1/(1+(p:ℚ)) := by positivity
    have hprod : 0 ≤ ∏ p ∈ S, (1+(p:ℚ)) := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg a))
    have he : (1/(1+(a:ℚ)))*(1+a) = 1 := by field_simp
    linarith only [congrArg (fun q => q * (∏ p ∈ S, (1+(p:ℚ)))) he, mul_nonneg hsum hprod]

lemma gap {A B X Y : ℕ} {a n : ℕ} {c : ℚ}
    (ap : 0 < A) (xp : 0 < X) (xy : Y ≤ X)
    (e : (2^a+1)*A*X = 2^a*B*Y)
    (hn : n ≤ a) (hl : (1-c/2^n) * (X:ℚ) ≤ Y) :
    A < B ∧ (2:ℚ)^n*B ≤ 2^n*A + (B:ℚ)*(c+1) := by
  have lt : A < B := by
    by_contra! b
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left (2^a) b) xy
    have h2 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (Nat.lt_succ_self (2^a)) ap) xp
    exact (ne_of_lt (lt_of_le_of_lt h1 h2)) e.symm
  have eq : ((2:ℚ)^a+1)*A*X = 2^a*B*Y := by exact_mod_cast e
  have ub : (2:ℚ)^a*B*(1-c/2^n) ≤ (2^a+1)*A := by
    apply le_of_mul_le_mul_right _ (show 0 < (X:ℚ) by positivity)
    rw [eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  refine ⟨lt, ?_⟩
  have h1 : (A:ℚ) ≤ B := by exact_mod_cast lt.le
  have h2 : (2:ℚ)^n ≤ 2^a := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hn
  field_simp at ub
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2^a by positivity)
  linarith only [ub, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℚ) B),
    mul_le_mul_of_nonneg_right h1 (show (0:ℚ) ≤ 2^n by positivity)]

/-- A gap after the small support is bounded independently of the unknown
total number of primes or the size of a. -/
theorem prefix_bound {g r : ℕ} {T : Finset ℕ} {a k d n : ℕ} (hd : d ≠ 0) (hk : k ≤ a) (hn : n ≤ a)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p))
    (hg : g ∣ ∏ p ∈ T with p < 2^n, (1+p))
    (hr : d*(∏ p ∈ T with p < 2^n, p) = g*r) :
    ∃ b : ℕ, 2^k * (∏ p ∈ T with p < 2^n, (1+p)) = g*b ∧
      b < 2*r ∧ 2^n*(2*r) ≤ 2^n*b + (2*r) * (2*(Ω d+n+1)+1) := by
  let S := T.filter (· < 2^n)
  let R := T.filter (2^n ≤ ·)
  have part (f : ℕ → ℕ) : (∏ p ∈ S, f p) * (∏ p ∈ R, f p) = ∏ p ∈ T, f p := by
    simpa only [S, R, not_lt] using prod_filter_mul_prod_filter_not T (· < 2^n) f
  have e : (2^a+1)*(2^k * (∏ p ∈ S, (1+p)))*(∏ p ∈ R, (1+p)) =
      2^a*(2*d*(∏ p ∈ S, p))*(∏ p ∈ R, p) := by
    have he := congrArg (fun t => 2^k * t) bal
    change 2^k * _ = 2^k * (2^(a+1-k)*d*(∏ p ∈ T, p)) at he
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ a+1),
      pow_succ, ← part (fun p => 1+p), ← part (fun p => p)] at he
    linarith only [he]
  have hX : 0 < ∏ p ∈ R, (1+p) := by positivity
  have hxy : (∏ p ∈ R, p) ≤ ∏ p ∈ R, (1+p) := prod_le_prod' fun p _ => by omega
  have hl : (1 - 2*((Ω d:ℚ)+n+1)/2^n) * (↑(∏ p ∈ R, (1+p)) : ℚ) ≤ ↑(∏ p ∈ R, p) := by
    push_cast
    apply le_trans _ (loss R)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (reciprocal_tail hd ht bal n) _)
      (by positivity)
  have hA : 0 < 2^k * (∏ p ∈ S, (1+p)) := by positivity
  obtain ⟨b,hb⟩ : g ∣ 2^k * (∏ p ∈ S, (1+p)) := dvd_mul_of_dvd_right hg _
  rw [hb] at hA e
  have gp : 0 < g := Nat.pos_of_mul_pos_right hA
  have bp : 0 < b := Nat.pos_of_mul_pos_left hA
  change d*(∏ p ∈ S, p) = g*r at hr
  rw [Nat.mul_assoc 2 d, hr] at e
  have eh : (2^a+1)*b*(∏ p ∈ R, (1+p)) = 2^a*(2*r)*(∏ p ∈ R, p) := by
    apply Nat.eq_of_mul_eq_mul_left gp
    linarith only [e]
  refine ⟨b, hb, ?_⟩
  exact_mod_cast gap bp hX hxy eh hn hl

lemma bounded_factors {r b : ℕ} (hr : r ≠ 0)
    (hp : ∀ p : ℕ, p.Prime → p ∣ r → p ≤ b) : r ≤ b^(Ω r) := by
  have aux (L : List ℕ) (h : ∀ p ∈ L, p ≤ b) : L.prod ≤ b^L.length := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (h a (by simp)) (ih fun p hl => h p (List.mem_cons_of_mem _ hl))
  have hh := aux r.primeFactorsList fun p h =>
    hp p (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h)
  rwa [Nat.prod_primeFactorsList hr, ← cardFactors_apply] at hh

/-- An empty interval on the logarithmic scale forces an exponential inequality. -/
theorem gap_test {T : Finset ℕ} {a k d m n : ℕ} (hd : d ≠ 0) (hk : k ≤ a) (hn : n ≤ a)
    (hm : d ≤ 2^m) (hmn : m < n)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p))
    (skip : ∀ p ∈ T, 2^m ≤ p → 2^n ≤ p) :
    2^n ≤ 2^(m*(Ω d+m)+1) * (2*(Ω d+n+1)+1) := by
  obtain ⟨r,hr,he,ho⟩ := remaining hd ht bal m
  have hfac : ∀ p : ℕ, p.Prime → p ∣ r → p ≤ 2^m := by
    intro p hp hpr
    have hv : p ∣ d*(∏ p ∈ T with p < 2^m, p) := by
      rw [he]
      exact dvd_mul_of_dvd_right hpr _
    rcases hp.dvd_mul.mp hv with dp | dv
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) dp).trans hm
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp dv
    obtain ⟨hqt,hql⟩ := mem_filter.mp hq
    exact (Nat.le_of_dvd (ht q hqt).1.pos hpq).trans hql.le
  have rb : 2*r ≤ 2^(m*(Ω d+m)+1) := by
    rw [pow_succ', pow_mul]
    exact Nat.mul_le_mul_left _ ((bounded_factors hr hfac).trans
      (Nat.pow_le_pow_right (by positivity) (by omega)))
  have hsame (i : ℕ) (hi : m ≤ i) (hi' : i ≤ n) :
      T.filter (· < 2^i) = T.filter (· < 2^m) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hp, hl⟩
      exact ⟨hp, lt_of_not_ge fun h => not_le.mpr hl
        ((Nat.pow_le_pow_right (by decide) hi').trans (skip p hp h))⟩
    · exact fun h => ⟨h.1,h.2.trans_le (Nat.pow_le_pow_right (by decide) hi)⟩
  rw [hsame (m+1) (by omega) hmn, ← hsame n hmn.le le_rfl] at he
  have hg : (∏ p ∈ T with p < 2^n, ordCompl[2] (p+1)) ∣
      ∏ p ∈ T with p < 2^n, (1+p) := by
    apply prod_dvd_prod_of_dvd
    intro p _
    rw [Nat.add_comm 1]
    exact Nat.ordCompl_dvd _ _
  obtain ⟨b, _, hb, hu⟩ := prefix_bound hd hk hn ht bal hg he
  have hl := Nat.mul_le_mul_left (2^n) (show b+1 ≤ 2*r from hb)
  rw [Nat.mul_add, mul_one] at hl
  exact le_trans (by omega : 2^n ≤ 2*r*(2*(Ω d+n+1)+1)) (Nat.mul_le_mul_right _ rb)

/-- Beyond any cutoff 2^m at least as large as d, a sufficiently large
solution must contain a support prime before 2^(2s), with s quadratic in m. -/
theorem forced_window {T : Finset ℕ} {a k d m : ℕ} (hd : d ≠ 0) (hk : k ≤ a)
    (hm : d ≤ 2^m)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) :
    let s := m*(Ω d+m)+Ω d+m+6
    2*s ≤ a → ∃ p ∈ T, 2^m ≤ p ∧ p < 2^(2*s) := by
  intro s ha
  by_contra! hem
  have h := gap_test hd hk ha hm (by dsimp [s]; omega) ht bal hem
  have big : ∀ j : ℕ, 6 ≤ j → 6*j+3 < 2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have u : m*(Ω d+m)+1 ≤ s := by dsimp [s]; omega
  have v : 2*(Ω d+2*s+1)+1 < 2^s := by
    apply lt_of_le_of_lt _ (big s (by dsimp [s]; omega))
    dsimp [s]
    omega
  rw [two_mul s, pow_add] at h
  rw [two_mul s] at v
  exact (not_lt.mpr h) (Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide) u)
    v (by positivity))

/-- Diagonal extraction in the compact countable product of two-point spaces. -/
lemma extract_support {A : Set ℕ} (hA : A.Infinite) (T : ℕ → Finset ℕ) :
    ∃ P : ℕ → Bool, ∀ n : ℕ, ∃ a ∈ A, n ≤ a ∧ ∀ p < 2^n, P p = true ↔ p ∈ T a := by
  choose e he hgt using fun n : ℕ => hA.exists_gt n
  let x := fun i p => decide (p ∈ T (e i))
  obtain ⟨P, φ, hφ, lim⟩ := CompactSpace.tendsto_subseq x
  refine ⟨P, fun n => ?_⟩
  have hev : ∀ᶠ i in atTop, ∀ p ∈ range (2^n), x (φ i) p = P p := by
    refine (eventually_all_finset _).mpr fun p _ => ?_
    have hp := tendsto_pi_nhds.mp lim p
    rw [nhds_discrete, tendsto_pure] at hp
    exact hp
  obtain ⟨i, hi, hh⟩ := ((eventually_ge_atTop n).and hev).exists
  refine ⟨e (φ i), he _, hi.trans ((hφ.id_le i).trans (hgt _).le), fun p hp => ?_⟩
  rw [← hh p (mem_range.mpr hp)]
  exact decide_eq_true_iff

lemma agree {P : ℕ → Bool} {T : Finset ℕ} {m n : ℕ}
    (h : ∀ p < 2^n, P p = true ↔ p ∈ T) (hm : m ≤ n) :
    (range (2^m)).filter (fun p => P p = true) = T.filter (· < 2^m) := by
  ext p
  simp only [mem_filter, mem_range]
  by_cases hp : p < 2^m
  · simp [hp, h p (hp.trans_le (Nat.pow_le_pow_right (by decide) hm))]
  · simp [hp]

/-- Exclude the dyadic product by one finite prefix when the limiting
support contains only finitely many Mersenne primes. -/
def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2^k → 2^k < 2*d → d.primeFactors.card = 1 →
    (¬ ∃ W : Finset ℕ, W ⊆ d.primeFactors ∧
      2^k*(∏ q ∈ W, q) = d*(∏ q ∈ W, (q+1))) →
    ∀ P : ℕ → Bool,
    let S := fun n : ℕ => (range (2^n)).filter fun p => P p = true
    (∀ p, P p = true → p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d) →
    {p | P p = true}.Infinite →
    (∀ m : ℕ, d ≤ 2^m →
      let s := m*(Ω d+m)+Ω d+m+6
      ∃ p, P p = true ∧ 2^m ≤ p ∧ p < 2^(2*s)) →
    (∀ n, ∃ r : ℕ, r ≠ 0 ∧ d*(∏ p ∈ S n, p) =
      (∏ p ∈ S (n+1), ordCompl[2] (p+1))*r ∧
      Ω r + ((S (n+1)).filter (2^n ≤ ·)).card ≤ Ω d + n) →
    (∀ n, ∃ a : ℕ, n ≤ a ∧ a%24 ≠ 12 ∧ (2^a+1).Coprime d ∧ Squarefree (2^a+1) ∧
      ∀ p < 2^n, p.Prime → p ≠ 2 → p ∣ 2^a+1 →
        P p = true ∧ ∀ q ∈ S n, ¬p ∣ 1+q) →
    {p | P p = true ∧ ∃ j : ℕ, p+1 = 2^j}.Finite →
    ∃ n : ℕ, let A := 2^k*(∏ p ∈ S n, (1+p))
             let B := 2*d*(∏ p ∈ S n, p)
             B ≤ A ∨ 2^n*A + B*(2*(Ω d+n+1)+1) < 2^n*B

/-- The same separation question for supports containing infinitely many
Mersenne primes. No infinitude assumption on Mersenne primes is needed. -/
def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2^k → 2^k < 2*d → d.primeFactors.card = 1 →
    (¬ ∃ W : Finset ℕ, W ⊆ d.primeFactors ∧
      2^k*(∏ q ∈ W, q) = d*(∏ q ∈ W, (q+1))) →
    ∀ P : ℕ → Bool,
    let S := fun n : ℕ => (range (2^n)).filter fun p => P p = true
    (∀ p, P p = true → p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d) →
    {p | P p = true}.Infinite →
    (∀ m : ℕ, d ≤ 2^m →
      let s := m*(Ω d+m)+Ω d+m+6
      ∃ p, P p = true ∧ 2^m ≤ p ∧ p < 2^(2*s)) →
    (∀ n, ∃ r : ℕ, r ≠ 0 ∧ d*(∏ p ∈ S n, p) =
      (∏ p ∈ S (n+1), ordCompl[2] (p+1))*r ∧
      Ω r + ((S (n+1)).filter (2^n ≤ ·)).card ≤ Ω d + n) →
    (∀ n, ∃ a : ℕ, n ≤ a ∧ a%24 ≠ 12 ∧ (2^a+1).Coprime d ∧ Squarefree (2^a+1) ∧
      ∀ p < 2^n, p.Prime → p ≠ 2 → p ∣ 2^a+1 →
        P p = true ∧ ∀ q ∈ S n, ¬p ∣ 1+q) →
    {p | P p = true ∧ ∃ j : ℕ, p+1 = 2^j}.Infinite →
    ∃ n : ℕ, let A := 2^k*(∏ p ∈ S n, (1+p))
             let B := 2*d*(∏ p ∈ S n, p)
             B ≤ A ∨ 2^n*A + B*(2*(Ω d+n+1)+1) < 2^n*B

set_option maxHeartbeats 1200000 in
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R3.H4 := by
  intro h₁ h₂ _ _ _ d k ho hd hlo hhi hcard hex
  let F := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
  let step := fun R : Finset ℕ => R ∪ R.biUnion (fun z => F (1+z))
  let T := fun a : ℕ => step^[a] (F (2^a+1))
  let A := {a : ℕ | max 5 k ≤ a ∧ a%24 ≠ 12 ∧ (2^a+1).Coprime d ∧ Squarefree (2^a+1) ∧
      (2^a+1)*(∏ z ∈ T a, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T a, z)}
  change A.Finite
  have ht (a : ℕ) : ∀ p ∈ T a, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d := by
    have hf (x : ℕ) : ∀ p ∈ F x, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d := by
      intro p hp
      obtain ⟨h, h'⟩ := mem_filter.mp hp
      exact ⟨(Nat.mem_primeFactors.mp h).1,h'⟩
    suffices ∀ i : ℕ, ∀ p ∈ step^[i] (F (2^a+1)), p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d from this a
    intro i
    induction i with
    | zero => exact hf _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact ih p h
      · obtain ⟨z,_,hz⟩ := mem_biUnion.mp h
        exact hf _ p hz
  have hp (a : ℕ) : ∀ p ∈ T a, p.Prime ∧ p ≠ 2 :=
    fun p h => ⟨(ht a p h).1, (ht a p h).2.1⟩
  by_contra hA
  obtain ⟨P, matchP⟩ := extract_support (A := A) hA T
  let S := fun n : ℕ => (range (2^n)).filter fun p => P p = true
  have good (p : ℕ) (h : P p = true) : p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d := by
    obtain ⟨a, _, _, ha⟩ := matchP p
    exact ht a p ((ha p Nat.lt_two_pow_self).mp h)
  have hd0 : d ≠ 0 := by omega
  have freq (m : ℕ) (hm : d ≤ 2^m) :
      let s := m*(Ω d+m)+Ω d+m+6
      ∃ p, P p = true ∧ 2^m ≤ p ∧ p < 2^(2*s) := by
    intro s
    obtain ⟨a, ha, hl, he⟩ := matchP (2*s)
    obtain ⟨p, pt, pl, pu⟩ :=
      forced_window hd0 ((le_max_right 5 k).trans ha.1) hm (hp a) ha.2.2.2.2 hl
    exact ⟨p, (he p pu).mpr pt, pl, pu⟩
  have hi : {p | P p = true}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    have hu := Nat.lt_two_pow_self (n := b+d)
    obtain ⟨p, ht', hl, _⟩ := freq (b+d) (by omega)
    exact ⟨p, ht', by omega⟩
  have cap (n : ℕ) : ∃ r : ℕ, r ≠ 0 ∧ d*(∏ p ∈ S n, p) =
      (∏ p ∈ S (n+1), ordCompl[2] (p+1))*r ∧
      Ω r + ((S (n+1)).filter (2^n ≤ ·)).card ≤ Ω d + n := by
    obtain ⟨a, ha, _, he⟩ := matchP (n+1)
    dsimp only [S]
    rw [agree he (Nat.le_succ n), agree he le_rfl, filter_filter]
    rw [show (T a).filter (fun p => p < 2^(n+1) ∧ 2^n ≤ p) =
        (T a).filter (fun p => 2^n ≤ p ∧ p < 2^(n+1)) from
      filter_congr fun p _ => and_comm]
    exact remaining hd0 (hp a) ha.2.2.2.2 n
  have seed (n : ℕ) : ∃ a : ℕ, n ≤ a ∧ a%24 ≠ 12 ∧ (2^a+1).Coprime d ∧ Squarefree (2^a+1) ∧
      ∀ p < 2^n, p.Prime → p ≠ 2 → p ∣ 2^a+1 →
        P p = true ∧ ∀ q ∈ S n, ¬p ∣ 1+q := by
    obtain ⟨a, ha, hl, he⟩ := matchP n
    obtain ⟨_, hm, hc, hs, hb⟩ := ha
    refine ⟨a, hl, hm, hc, hs, fun p pl pr p2 dv => ?_⟩
    have pd : ¬p ∣ d := fun h => pr.not_dvd_one (hc ▸ Nat.dvd_gcd dv h)
    refine ⟨(he p pl).mpr ((flow (hp a) hb pr p2 pd).mpr (Or.inl dv)), ?_⟩
    intro q hq hdiv
    rw [show S n = _ from agree he le_rfl] at hq
    apply pd
    apply square_obstruction (fun z hz => (ht a z hz).1) pr p2 hb
    rw [pow_two]
    exact Nat.mul_dvd_mul dv (hdiv.trans (dvd_prod_of_mem (fun z => 1+z) (mem_filter.mp hq).1))
  have obstruction : ∃ n : ℕ,
      let X := 2^k*(∏ p ∈ S n, (1+p))
      let Y := 2*d*(∏ p ∈ S n, p)
      Y ≤ X ∨ 2^n*X + Y*(2*(Ω d+n+1)+1) < 2^n*Y := by
    by_cases h : {p | P p = true ∧ ∃ j : ℕ, p+1 = 2^j}.Finite
    · exact h₁ d k ho hd hlo hhi hcard hex P good hi freq cap seed h
    · exact h₂ d k ho hd hlo hhi hcard hex P good hi freq cap seed h
  obtain ⟨n, hbad⟩ := obstruction
  obtain ⟨a, ha, hl, he⟩ := matchP n
  obtain ⟨b, hb, hlt, hub⟩ := prefix_bound (g := 1) hd0 ((le_max_right 5 k).trans ha.1)
    hl (hp a) ha.2.2.2.2 (one_dvd _) (one_mul _).symm
  rw [one_mul] at hb
  dsimp only [S] at hbad
  rw [agree he le_rfl, hb] at hbad
  rw [← Nat.mul_assoc 2 d] at hlt hub
  exact hbad.elim (not_le.mpr hlt) (not_lt.mpr hub)
end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R3_H4_R1

