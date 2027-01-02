import OMAStatements.S_oeis_a078615

-- Credit: @retiredrats
-- Source: https://oeis.org/A078615 (De Koninck's conjecture).
-- For context see T. Yamada, https://arxiv.org/abs/1906.10001.
-- The bound here is uniform in the number of prime divisors. It uses
-- products of divisor sums and elementary divisibility, not a search.

namespace OMA.R_oeis_a078615_R3
open OMA.S_oeis_a078615 ArithmeticFunction Finset

lemma strict_sigma {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h := single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  exact Nat.lt_add_of_pos_left (show 0 < ∑ d ∈ n.properDivisors,d from h)

lemma prod_pos' {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    0 < ∏ p ∈ s,p :=
  prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors (hs hp))

lemma sigma_prod {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
  rw [sigma_one_apply,Nat.sum_divisors hn]
  exact prod_congr rfl (fun p hp =>
    (sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)).symm)

lemma sigma_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = p^2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [sum_range_succ]
  ring

/-- A prime dividing a quadratic geometric sum is 3 or is 1 modulo 3. -/
lemma three_or_one {p x : ℕ} (hp : p.Prime) (hd : p ∣ x^2+x+1) :
    p=3 ∨ p%3=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := x
  have hz : z^2 + z + 1 = 0 := by
    simpa [z] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hz3 : z^3 = 1 := by linear_combination (z-1)*hz
  have nz : z ≠ 0 := by
    intro e
    simp [e] at hz
  by_cases h : p=3
  · exact Or.inl h
  right
  by_contra h1
  have h3 : ¬ 3 ∣ p := fun d => h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
  have h2 : p%3=2 := by omega
  have hz1 := ZMod.pow_card_sub_one_eq_one nz
  rw [show p-1 = 3*(p/3)+1 by omega,pow_succ,pow_mul,hz3,one_pow,one_mul] at hz1
  have hzero : ((3:ℕ) : ZMod p) = 0 := by
    rw [hz1] at hz
    push_cast
    convert hz using 1
    ring
  exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hzero))

/-- A fixed prime can be supplied by at most two distinct blocks. -/
lemma two_slots {n z : ℕ} {s : Finset ℕ} (hn : n ≠ 0)
    (sol : a n = sigma 1 n) (hz : z.Prime) (hs : s ⊆ n.primeFactors)
    (hd : ∀ p ∈ s, z ∣ sigma 1 (p ^ n.factorization p)) : s.card ≤ 2 := by
  have div : z^s.card ∣ rad n ^ 2 := by
    change z^s.card ∣ a n
    rw [sol,sigma_prod hn]
    have hsub := prod_dvd_prod_of_subset s n.primeFactors
      (fun p => sigma 1 (p ^ n.factorization p)) hs
    have hprod := prod_dvd_prod_of_dvd (fun _ => z)
      (fun p => sigma 1 (p ^ n.factorization p)) hd
    rw [prod_const] at hprod
    exact hprod.trans hsub
  have sf : Squarefree (rad n) := by
    rw [rad, ← Nat.radical_eq_prod_primeFactors]
    exact UniqueFactorizationMonoid.squarefree_radical
  have nz : rad n ≠ 0 := (prod_pos' (Subset.refl n.primeFactors)).ne'
  have upper := (Nat.squarefree_iff_factorization_le_one nz).mp sf z
  have h := (hz.pow_dvd_iff_le_factorization (pow_ne_zero 2 nz)).mp div
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  omega

lemma simple_slots {n : ℕ} (hn : n ≠ 0) (sol : a n = sigma 1 n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 2 := by
  apply two_slots hn sol Nat.prime_two (filter_subset _ _)
  intro p hp
  obtain ⟨hm,h2,he⟩ := mem_filter.mp hp
  have qp := Nat.prime_of_mem_primeFactors hm
  rw [he,sigma_one_apply_prime_pow qp]
  have := Nat.odd_iff.mp (qp.odd_of_ne_two h2)
  simp [sum_range_succ]
  omega


/-- D is the product of primes whose exponents are not two.
Write S for the subproduct of primes occurring just once. Then D < S^2. -/
lemma nonsquare_mass {n : ℕ} (hn : 1 < n) (sol : a n = sigma 1 n) :
    (∏ p ∈ n.primeFactors with n.factorization p ≠ 2,p) <
      (∏ p ∈ n.primeFactors with n.factorization p = 1,p)^2 := by
  have hn0 : n ≠ 0 := by omega
  have point (p : ℕ) (hm : p ∈ n.primeFactors) :
      p^2 * (if n.factorization p ≠ 2 then p else 1) ≤
      p^n.factorization p * (if n.factorization p = 1 then p else 1)^2 := by
    have hp := Nat.prime_of_mem_primeFactors hm
    have he := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hm)
    by_cases h1 : n.factorization p = 1
    · rw [h1]
      norm_num
      exact le_of_eq (by ring)
    by_cases h2 : n.factorization p = 2
    · simp [h2]
    rw [if_pos h2,if_neg h1,one_pow,mul_one,← pow_succ]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have mass := prod_le_prod (fun i _ => Nat.zero_le _) point
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_pow,
    ← prod_filter (fun p => n.factorization p ≠ 2) (fun p => p),
    ← prod_filter (fun p => n.factorization p = 1) (fun p => p)] at mass
  have prodn : (∏ p ∈ n.primeFactors,p^n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn0
  rw [prodn] at mass
  have sn := prod_pos' (filter_subset (fun p => n.factorization p = 1) n.primeFactors)
  have main : n < (∏ p ∈ n.primeFactors,p)^2 := by
    change n < a n
    rw [sol]
    exact strict_sigma hn
  exact Nat.lt_of_mul_lt_mul_left
    (mass.trans_lt (Nat.mul_lt_mul_of_pos_right main (pow_pos sn 2)))

lemma erase_dvd (s : Finset ℕ) (q : ℕ) :
    (∏ p ∈ s,p) ∣ q * ∏ p ∈ s.erase q,p := by
  by_cases h : q ∈ s
  · rw [mul_prod_erase _ (fun x => x) h]
  rw [erase_eq_of_notMem h]
  exact dvd_mul_left _ _

lemma simple_mass {n : ℕ} :
    (∏ p ∈ n.primeFactors with n.factorization p = 1,p) ≤
      2 * ∏ p ∈ n.primeFactors with p ≠ 2 ∧ n.factorization p = 1,p := by
  apply Nat.le_of_dvd (Nat.mul_pos (by decide) (prod_pos' (filter_subset _ _)))
  have h := erase_dvd (n.primeFactors.filter (fun p => n.factorization p = 1)) 2
  have eq : (n.primeFactors.filter (fun p => n.factorization p = 1)).erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    ext p
    simp [and_left_comm]
  rwa [eq] at h

/-- E collects the primes of exact exponent two. A collects those among
them which are 1 modulo 3. Every other supplier in E is paid for by
the primes outside E and at most a factor 3. -/
lemma square_mass {n : ℕ} (hn : n ≠ 0) (sol : a n = sigma 1 n) :
    let E := n.primeFactors.filter (fun p => n.factorization p = 2)
    let A := E.filter (fun p => p%3 = 1)
    (∏ p ∈ E \ A,p) ≤
      3 * ∏ p ∈ n.primeFactors with n.factorization p ≠ 2,p := by
  intro E A
  let B := E \ A
  let D := n.primeFactors.filter (fun p => n.factorization p ≠ 2)
  let G := ∏ p ∈ E, sigma 1 (p^2)
  have eF : E ⊆ n.primeFactors := filter_subset _ _
  have aE : A ⊆ E := filter_subset _ _
  have dF : D ⊆ n.primeFactors := filter_subset _ _
  have pA := prod_pos' (aE.trans eF)
  have pD := prod_pos' dF
  have eprod : (∏ p ∈ E,p) = (∏ p ∈ B,p) * ∏ p ∈ A,p := (prod_sdiff aE).symm
  have rprod : rad n = (∏ p ∈ E,p)*(∏ p ∈ D,p) :=
    (prod_filter_mul_prod_filter_not _ (fun p => n.factorization p = 2) _).symm
  have hd : G ∣ rad n ^ 2 := by
    change G ∣ a n
    rw [sol,sigma_prod hn]
    have h := prod_dvd_prod_of_subset E n.primeFactors
      (fun p => sigma 1 (p ^ n.factorization p)) eF
    have g : G = ∏ p ∈ E,sigma 1 (p^n.factorization p) := by
      apply prod_congr rfl
      intro p hm
      rw [(mem_filter.mp hm).2]
    exact g.symm ▸ h
  have cop : G.Coprime (∏ p ∈ B.erase 3,p) := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨hr3,hrb⟩ := mem_erase.mp hr
    obtain ⟨hre,hra⟩ := mem_sdiff.mp hrb
    have rp := Nat.prime_of_mem_primeFactors (eF hre)
    apply Nat.Coprime.symm
    apply Nat.Coprime.prod_right
    intro p he
    rw [sigma_sq (Nat.prime_of_mem_primeFactors (eF he)),rp.coprime_iff_not_dvd]
    intro d
    exact hra (mem_filter.mpr ⟨hre,(three_or_one rp d).resolve_left hr3⟩)
  have d : rad n ∣ (3*(∏ p ∈ D,p)*(∏ p ∈ A,p)) * ∏ p ∈ B.erase 3,p := by
    rw [rprod,eprod]
    convert Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right (erase_dvd B 3) (∏ p ∈ A,p))
      (∏ p ∈ D,p) using 1
    ring
  have div := hd.trans (pow_dvd_pow_of_dvd d 2)
  rw [mul_pow] at div
  have hdiv := (cop.pow_right 2).dvd_of_dvd_mul_right div
  have hle : (∏ p ∈ E,p)^2 ≤ G := by
    rw [← prod_pow]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm
    rw [sigma_sq (Nat.prime_of_mem_primeFactors (eF hm))]
    omega
  have hmass := hle.trans (Nat.le_of_dvd (by positivity) hdiv)
  have hmass' := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp hmass
  rw [eprod] at hmass'
  exact Nat.le_of_mul_le_mul_right hmass' pA


lemma short_rest {A : Finset ℕ} {r : ℕ} (hp : ∀ p ∈ A,p.Prime)
    (hc : A.card ≤ 2) (hr : r ∈ A) (hmax : ∀ p ∈ A, p ≤ r) :
    (∏ p ∈ A.erase r,sigma 1 (p^2)) < r^2 := by
  have h := card_erase_of_mem hr
  by_cases empty : (A.erase r).card = 0
  · rw [card_eq_zero.mp empty,prod_empty]
    have := (hp r hr).two_le
    nlinarith
  obtain ⟨p,hp'⟩ := card_eq_one.mp (show (A.erase r).card = 1 by omega)
  have hm : p ∈ A.erase r := by rw [hp'];simp
  obtain ⟨hne,hm'⟩ := mem_erase.mp hm
  have he : p < r := lt_of_le_of_ne (hmax p hm') hne
  rw [hp',prod_singleton,sigma_sq (hp p hm')]
  have := (hp p hm').pos
  nlinarith

/-- If all but at most two primes have already been accounted for,
each remaining geometric sum is quadratic. The largest remaining
prime r must divide Y: it cannot divide its own geometric sum and
the only other available geometric sum is smaller than r^2. -/
lemma exception_bound {A : Finset ℕ} {X Y : ℕ}
    (hp : ∀ p ∈ A,p.Prime) (hc : A.card ≤ 2)
    (hx : 0 < X) (hy : 0 < Y)
    (eq : (X * ∏ p ∈ A,p)^2 = Y * ∏ p ∈ A,sigma 1 (p^2)) :
    (∏ p ∈ A,p) ≤ X^4 := by
  have ap : 0 < ∏ p ∈ A,p := prod_pos (fun p m => (hp p m).pos)
  have hle : (∏ p ∈ A,p)^2 ≤ ∏ p ∈ A,sigma 1 (p^2) := by
    rw [← prod_pow]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p m
    rw [sigma_sq (hp p m)]
    omega
  have hYX : Y ≤ X^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos ap 2)
    rw [mul_pow] at eq
    exact (Nat.mul_le_mul_left _ hle).trans_eq eq.symm
  have upper (p : ℕ) (hm : p ∈ A) : p ≤ X^2 := by
    let r := A.max' ⟨p,hm⟩
    have hr : r ∈ A := max'_mem _ _
    have hrp := hp r hr
    have hm' : ∀ x ∈ A, x ≤ r := fun _ h => le_max' _ _ h
    suffices r ∣ Y from (hm' _ hm).trans ((Nat.le_of_dvd hy this).trans hYX)
    by_contra h
    have rdiv : r ∣ ∏ x ∈ A,x := dvd_prod_of_mem (fun x => x) hr
    have hsq : r^2 ∣ Y * ∏ x ∈ A,sigma 1 (x^2) := by
      rw [← eq]
      exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right rdiv X) 2
    rw [← mul_prod_erase A (fun x => sigma 1 (x^2)) hr, ← mul_assoc] at hsq
    have free : ¬r ∣ sigma 1 (r^2) := by
      rw [sigma_sq hrp]
      have d : r ∣ r^2+r := dvd_add (dvd_pow_self _ (by decide)) (dvd_refl _)
      exact fun h' => hrp.not_dvd_one ((Nat.dvd_add_iff_right d).mpr h')
    have cop := ((hrp.coprime_iff_not_dvd.mpr h).mul_right
      (hrp.coprime_iff_not_dvd.mpr free)).pow_left 2
    have debt := cop.dvd_of_dvd_mul_left hsq
    have hprod : 0 < ∏ x ∈ A.erase r,sigma 1 (x^2) := by
      apply prod_pos
      intro x m
      rw [sigma_sq (hp x (mem_of_mem_erase m))]
      omega
    exact (short_rest hp hc hr hm').not_ge (Nat.le_of_dvd hprod debt)
  calc (∏ p ∈ A,p) ≤ ∏ _ ∈ A,X^2 := prod_le_prod (fun _ _ => Nat.zero_le _) upper
    _ = (X^2)^A.card := prod_const _
    _ ≤ (X^2)^2 := Nat.pow_le_pow_right (by positivity) hc
    _ = X^4 := by ring


lemma exceptional_count {n : ℕ} (hn : n ≠ 0) (sol : a n = sigma 1 n) :
    ((n.primeFactors.filter (fun p => n.factorization p = 2)).filter
      (fun p => p%3=1)).card ≤ 2 := by
  apply two_slots hn sol Nat.prime_three ((filter_subset _ _).trans (filter_subset _ _))
  intro p hp
  obtain ⟨hm,h3⟩ := mem_filter.mp hp
  obtain ⟨hm',he⟩ := mem_filter.mp hm
  rw [he,sigma_sq (Nat.prime_of_mem_primeFactors hm'),Nat.dvd_iff_mod_eq_zero]
  rw [Nat.add_mod,Nat.add_mod (p^2) p,Nat.pow_mod,h3]

/-- Quantitative bound in terms of the primes appearing with exponent
one. Neither the number nor the sizes of the other primes are fixed. -/
theorem simple_bound {n : ℕ} (hn : 1 < n) (sol : a n = sigma 1 n) :
    n < (3 * (∏ p ∈ n.primeFactors with n.factorization p = 1,p)^4)^10 := by
  let F := n.primeFactors
  let E := F.filter (fun p => n.factorization p = 2)
  let A := E.filter (fun p => p%3=1)
  let D := F.filter (fun p => n.factorization p ≠ 2)
  let U := F \ A
  let X := ∏ p ∈ U,p
  let Y := ∏ p ∈ U,sigma 1 (p^n.factorization p)
  let S := ∏ p ∈ F with n.factorization p = 1,p
  have hn0 : n ≠ 0 := by omega
  have eF : E ⊆ F := filter_subset _ _
  have dF : D ⊆ F := filter_subset _ _
  have aE : A ⊆ E := filter_subset _ _
  have uF : U ⊆ F := sdiff_subset
  have ap (p : ℕ) (hm : p ∈ A) := Nat.prime_of_mem_primeFactors (eF (aE hm))
  have xp : 0 < X := prod_pos' uF
  have yp : 0 < Y := by
    apply prod_pos
    intro p hm
    have hp := Nat.prime_of_mem_primeFactors (uF hm)
    rw [sigma_one_apply_prime_pow hp]
    have h := single_le_sum (f:=fun j : ℕ => p^j) (fun _ _ => Nat.zero_le _)
      (show 0 ∈ range (n.factorization p+1) by simp)
    rw [pow_zero] at h
    exact h
  have rpart : rad n = X*(∏ p ∈ A,p) := (prod_sdiff (aE.trans eF)).symm
  have eq : (X*(∏ p ∈ A,p))^2 = Y * ∏ p ∈ A,sigma 1 (p^2) := by
    rw [← rpart]
    change a n = _
    rw [sol,sigma_prod hn0,← prod_sdiff (aE.trans eF)]
    apply congrArg (Y * ·)
    apply prod_congr rfl
    intro p hp
    rw [(mem_filter.mp (aE hp)).2]
  have bound : (∏ p ∈ A,p) ≤ X^4 :=
    exception_bound ap (exceptional_count hn0 sol) xp yp eq
  have Xeq : X = (∏ p ∈ E \ A,p)*(∏ p ∈ D,p) := by
    apply Nat.eq_of_mul_eq_mul_right (prod_pos' (aE.trans eF))
    rw [← rpart]
    have h1 : rad n = (∏ p ∈ E,p)*(∏ p ∈ D,p) :=
      (prod_filter_mul_prod_filter_not _ (fun p => n.factorization p = 2) _).symm
    rw [h1,← prod_sdiff aE]
    ring
  have hD : (∏ p ∈ D,p) < S^2 := nonsquare_mass hn sol
  have hX : X ≤ 3 * S^4 := by
    rw [Xeq]
    calc (∏ p ∈ E \ A,p)*(∏ p ∈ D,p) ≤ (3*S^2)*S^2 :=
          Nat.mul_le_mul ((square_mass hn0 sol).trans (Nat.mul_le_mul_left _ hD.le)) hD.le
      _ = 3*S^4 := by ring
  have hr : rad n ≤ X^5 := by
    rw [rpart,pow_succ']
    exact Nat.mul_le_mul_left _ bound
  calc n < a n := by rw [sol]; exact strict_sigma hn
    _ ≤ (X^5)^2 := Nat.pow_le_pow_left hr 2
    _ = X^10 := by ring
    _ ≤ (3*S^4)^10 := Nat.pow_le_pow_left hX 10

/-- A uniform, explicit finite interval if there is a bound on the
odd prime divisors occurring exactly once. -/
theorem finite_given_bound (P : ℕ) :
    {n : ℕ | 1 < n ∧ a n = sigma 1 n ∧
      ∀ p ∈ n.primeFactors,p ≠ 2 → n.factorization p = 1 → p ≤ P}.Finite := by
  apply (Set.finite_Iio ((3*(2*(P+1)^2)^4)^10)).subset
  intro n hn
  obtain ⟨hn,sol,bd⟩ := hn
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hc : T.card ≤ 2 := simple_slots (by omega) sol
  have hT : (∏ p ∈ T,p) ≤ (P+1)^2 := by
    calc (∏ p ∈ T,p) ≤ ∏ _ ∈ T,(P+1) :=
          prod_le_prod (s:=T) (f:=fun p => p) (g:=fun _ => P+1) (fun _ _ => Nat.zero_le _) (by
            intro p hp
            obtain ⟨hm,hh,hv⟩ := mem_filter.mp hp
            exact (bd p hm hh hv).trans (Nat.le_succ P))
      _ = (P+1)^T.card := prod_const _
      _ ≤ (P+1)^2 := Nat.pow_le_pow_right (by omega) hc
  exact (simple_bound hn sol).trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (simple_mass.trans (Nat.mul_le_mul_left _ hT)) 4)) 10)


lemma simple_exists {n : ℕ} (hn : 1 < n) (sol : a n = sigma 1 n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).Nonempty := by
  let C := n.primeFactors.filter (fun p => n.factorization p = 1)
  let D := n.primeFactors.filter (fun p => n.factorization p ≠ 2)
  have hpD : 0 < ∏ p ∈ D,p := prod_pos' (filter_subset _ _)
  have hD : (∏ p ∈ D,p) < (∏ p ∈ C,p)^2 := nonsquare_mass hn sol
  have nc : C.Nonempty := by
    by_contra! empty
    have he : C = ∅ := empty
    rw [he,prod_empty,one_pow] at hD
    omega
  by_contra hnone
  obtain ⟨r,hr⟩ := nc
  have all2 (z : ℕ) (hz : z ∈ C) : z=2 := by
    by_contra hne
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    exact hnone ⟨z,mem_filter.mpr ⟨hm,hne,he⟩⟩
  have er := all2 r hr
  subst r
  have ceq : C = {2} := by
    ext p
    rw [mem_singleton]
    exact ⟨all2 p,fun h => h.symm ▸ hr⟩
  rw [ceq,prod_singleton] at hD
  obtain ⟨h2,e2⟩ := mem_filter.mp hr
  have d2 : 2 ∈ D := mem_filter.mpr ⟨h2,by omega⟩
  have dd := dvd_prod_of_mem (fun x : ℕ => x) d2
  have deq : (∏ p ∈ D,p) = 2 := by omega
  have hs : Odd (sigma 1 n) := by
    rw [Nat.odd_iff,sigma_prod (by omega : n ≠ 0)]
    apply Nat.ModEq.prod_one
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    by_cases e : n.factorization p = 2
    · rw [e,sigma_sq pp]
      change (p^2+p+1)%2 = 1%2
      rw [Nat.add_mod,Nat.add_mod (p^2) p,Nat.pow_mod]
      have dis : p%2=0 ∨ p%2=1 := by omega
      rcases dis with h|h <;> rw [h]
    · have hm : p ∈ D := mem_filter.mpr ⟨hp,e⟩
      have d := dvd_prod_of_mem (fun z : ℕ => z) hm
      rw [deq] at d
      have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d
      rw [eq,e2,sigma_one_apply_prime_pow Nat.prime_two]
      decide
  have d : 2 ∣ rad n := dvd_prod_of_mem (fun x : ℕ => x) h2
  have ha : 2 ∣ sigma 1 n := by rw [← sol,a,pow_two];exact dvd_mul_of_dvd_left d _
  exact Nat.not_even_iff_odd.mpr hs (even_iff_two_dvd.mpr ha)


lemma not_eight {n : ℕ} (sol : a n = sigma 1 n) : ¬8 ∣ sigma 1 n := by
  have sf : Squarefree (rad n) := by
    rw [rad,← Nat.radical_eq_prod_primeFactors]
    exact UniqueFactorizationMonoid.squarefree_radical
  have nz : rad n ≠ 0 := (prod_pos' (Subset.refl n.primeFactors)).ne'
  have h := (Nat.squarefree_iff_factorization_le_one nz).mp sf 2
  rw [← sol,a]
  intro d
  have e := (Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero 2 nz)).mp
    (show 2^3 ∣ rad n ^ 2 from d)
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at e
  omega

lemma pair_residues {n p q : ℕ} (hn : n ≠ 0) (sol : a n = sigma 1 n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (ne : p ≠ q)
    (ep : n.factorization p = 1) (eq : n.factorization q = 1) :
    p%4=1 ∧ q%4=1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have dp : (p+1)*(q+1) ∣ sigma 1 n := by
    rw [sigma_prod hn]
    have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors :=
      insert_subset hp (singleton_subset_iff.mpr hq)
    have h := prod_dvd_prod_of_subset _ _ (fun z => sigma 1 (z^n.factorization z)) sub
    rw [prod_pair ne,ep,eq,sigma_one_apply_prime_pow pp,sigma_one_apply_prime_pow qp] at h
    simpa only [sum_range_succ,sum_range_zero,pow_zero,zero_add,pow_one,
      Nat.add_comm 1 p,Nat.add_comm 1 q] using h
  have hpo := Nat.odd_iff.mp (pp.odd_of_ne_two hp2)
  have hqo := Nat.odd_iff.mp (qp.odd_of_ne_two hq2)
  have h4p : ¬4 ∣ p+1 := fun d => not_eight sol
    ((Nat.mul_dvd_mul d (show 2 ∣ q+1 by omega)).trans dp)
  have h4q : ¬4 ∣ q+1 := fun d => not_eight sol
    ((Nat.mul_dvd_mul (show 2 ∣ p+1 by omega) d).trans dp)
  omega

/-- For each fixed odd prime p, the remaining search has a finite
explicit upper limit. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 2 < p → 1 < n → n < (3*(2*p)^4)^10 →
    n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1) = {p} →
    a n = sigma 1 n → n = 1782

/-- Two distinct odd primes with exponent one, both 1 modulo 4.
Again every parameter pair leaves a bounded search for n. -/
def H2 : Prop :=
  ∀ p q n : ℕ, p.Prime → q.Prime → 2 < p → p < q →
    p%4=1 → q%4=1 → 1 < n → n < (3*(2*(p*q))^4)^10 →
    n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1) = {p,q} →
    a n ≠ sigma 1 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078615.main := by
  intro h1 h2 n hn
  constructor
  · intro sol
    by_cases e : n=1
    · exact Or.inl e
    right
    have h : 1 < n := by omega
    let T := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    have hc : T.card ≤ 2 := simple_slots hn.ne' sol
    have hc' : 0 < T.card := card_pos.mpr (simple_exists h sol)
    have limit : n < (3*(2*(∏ p ∈ T,p))^4)^10 :=
      (simple_bound h sol).trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left simple_mass 4)) 10)
    by_cases one : T.card = 1
    · obtain ⟨p,hp⟩ := card_eq_one.mp one
      have hm : p ∈ T := by rw [hp];simp
      obtain ⟨mf,ne,_⟩ := mem_filter.mp hm
      have pp := Nat.prime_of_mem_primeFactors mf
      rw [hp,prod_singleton] at limit
      exact h1 p n pp (by have := pp.two_le;omega) h limit hp sol
    have sorted : ∃ p q : ℕ, p < q ∧ T = {p,q} := by
      obtain ⟨p,q,hne,heq⟩ := card_eq_two.mp (show T.card = 2 by omega)
      rcases lt_or_gt_of_ne hne with lt|gt
      · exact ⟨p,q,lt,heq⟩
      · exact ⟨q,p,gt,by rw [heq,pair_comm]⟩
    obtain ⟨p,q,lt,eq⟩ := sorted
    have mp : p ∈ T := by rw [eq];simp
    have mq : q ∈ T := by rw [eq];simp
    obtain ⟨fp,nep,ep⟩ := mem_filter.mp mp
    obtain ⟨fq,neq,eq'⟩ := mem_filter.mp mq
    have pp := Nat.prime_of_mem_primeFactors fp
    have qp := Nat.prime_of_mem_primeFactors fq
    obtain ⟨p4,q4⟩ := pair_residues hn.ne' sol fp fq nep neq lt.ne ep eq'
    rw [eq,prod_pair lt.ne] at limit
    exact (h2 p q n pp qp (by have := pp.two_le;omega) lt p4 q4 h limit eq sol).elim
  · rintro (rfl|rfl) <;> decide +kernel

end OMA.R_oeis_a078615_R3
