import OMAReductions.R_oeis_a235919_R1
import Mathlib

-- Reduction of oeis-a235919.R1.H2
-- Credit: @kumagi
-- Source: https://oeis.org/A235919
-- The quantitative totient estimate below is adapted from my A232353 work
-- https://github.com/lefttosolve2/open-math-agents/pull/425200

namespace OMA.R_oeis_a235919_R1_H2_R1

/-- A complete arithmetic test for the first index. -/
def H1 : Prop := ∀ n : ℕ, 500 < n →
    ((∃ p : ℕ, p = 2 + (n-1).totient / 2 ∧ p.Prime ∧
      (Nat.nth Nat.Prime (p-1) - p + 1).Prime ∧
      ((p^2-1)/4 - Nat.nth Nat.Prime (p-1)).Prime) ↔
    ∃ r j t u v : ℕ, r.Prime ∧ r % 4 = 3 ∧
      (n-1 = r^(j+1) ∨ n-1 = 2*r^(j+1)) ∧ 4*t = 2 + r^j*(r-1) ∧
      (2*t+1).Prime ∧ u.Prime ∧ v.Prime ∧ u+v = t*(t-1) ∧
      (2*t+u).Prime ∧ Nat.primeCounting (2*t+u) = 2*t+1)

/-- On the complement, cover n by translates of nonexceptional totient fibers.
The triple test now only needs primality and prime counts. -/
def H2 : Prop := ∀ n : ℕ, 500 < n →
    (¬ ∃ r j t u v : ℕ, r.Prime ∧ r % 4 = 3 ∧
      (n-1 = r^(j+1) ∨ n-1 = 2*r^(j+1)) ∧ 4*t = 2 + r^j*(r-1) ∧
      (2*t+1).Prime ∧ u.Prime ∧ v.Prime ∧ u+v = t*(t-1) ∧
      (2*t+u).Prime ∧ Nat.primeCounting (2*t+u) = 2*t+1) →
    ∃ m q t u v : ℕ, 2 < m ∧ 4 ∣ m.totient ∧ q.Prime ∧ 2 < q ∧
      Nat.primeCounting q + m = n ∧ m.totient + 2*q = 4*t+2 ∧
      (2*t+1).Prime ∧ u.Prime ∧ v.Prime ∧ u+v = t*(t-1) ∧
      (2*t+u).Prime ∧ Nat.primeCounting (2*t+u) = 2*t+1

lemma twice {a : ℕ} (ha : 1 < a) (h : Nat.Coprime 2 a)
    (ih : 2 < a → ¬ 4 ∣ a.totient → a = 4 ∨ ∃ r j : ℕ,
      r.Prime ∧ r % 4 = 3 ∧ (a = r^(j+1) ∨ a = 2*r^(j+1)))
    (bad : ¬ 4 ∣ (2*a).totient) :
    2*a = 4 ∨ ∃ r j : ℕ, r.Prime ∧ r % 4 = 3 ∧
      (2*a = r^(j+1) ∨ 2*a = 2*r^(j+1)) := by
  have odd : ¬ 2 ∣ a := Nat.prime_two.coprime_iff_not_dvd.mp h
  rw [Nat.totient_mul h,Nat.totient_two,one_mul] at bad
  rcases ih (by omega) bad with e | ⟨r,j,hr,h3,e|e⟩
  · omega
  · exact Or.inr ⟨r,j,hr,h3,Or.inr (congrArg (2*·) e)⟩
  · omega

lemma support (m : ℕ) : 2 < m → ¬ 4 ∣ m.totient →
    m = 4 ∨ ∃ r j : ℕ, r.Prime ∧ r % 4 = 3 ∧
      (m = r^(j+1) ∨ m = 2*r^(j+1)) := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow r e hr =>
    intro hm bad
    cases e with
    | zero => simp at hm
    | succ j =>
      rw [Nat.totient_prime_pow_succ hr] at bad
      rcases hr.eq_two_or_odd with rfl | ho
      · cases j with
        | zero => norm_num at hm
        | succ j =>
          cases j with
          | zero => exact Or.inl rfl
          | succ j =>
            rw [pow_succ,pow_succ] at bad
            omega
      have nd : ¬ 4 ∣ r-1 := fun d => bad (dvd_mul_of_dvd_right d _)
      exact Or.inr ⟨r,j,hr,by omega,Or.inl rfl⟩
  | coprime a b ha hb h ia ib =>
    intro _ bad
    by_cases ea : a = 2
    · subst a
      exact twice hb h ib bad
    by_cases eb : b = 2
    · subst b
      rw [mul_comm] at bad ⊢
      exact twice ha h.symm ia bad
    rw [Nat.totient_mul h] at bad
    exact (bad (Nat.mul_dvd_mul (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
      (even_iff_two_dvd.mp (Nat.totient_even (by omega))))).elim

lemma value {m r j : ℕ} (hr : r.Prime) (h3 : r % 4 = 3)
    (e : m = r^(j+1) ∨ m = 2*r^(j+1)) : m.totient = r^j*(r-1) := by
  have o : Odd r := Nat.odd_iff.mpr (by omega)
  rcases e with rfl|rfl
  · exact Nat.totient_prime_pow_succ hr _
  rw [Nat.totient_two_mul_of_odd (show Odd (r^(j+1)) from o.pow),Nat.totient_prime_pow_succ hr]

theorem exceptional {m : ℕ} (hm : 4 < m) :
    (¬ 4 ∣ m.totient) ↔ ∃ r j : ℕ, r.Prime ∧ r % 4 = 3 ∧
      (m = r^(j+1) ∨ m = 2*r^(j+1)) := by
  refine ⟨fun h => (support m (by omega) h).resolve_left (by omega),?_⟩
  rintro ⟨r,j,hr,h3,e⟩
  rw [value hr h3 e,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod]
  have o : Odd r := Nat.odd_iff.mpr (by omega)
  have := Nat.odd_iff.mp (show Odd (r^j) from o.pow)
  rw [show (r-1)%4 = 2 by omega]
  omega


lemma rank {q : ℕ} (h : q.Prime) :
    Nat.primeCounting q = Nat.count Nat.Prime q + 1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos h]

lemma inverse {k : ℕ} (h : 0 < k) :
    Nat.primeCounting (Nat.nth Nat.Prime (k-1)) = k := by
  rw [rank (Nat.prime_nth_prime _), Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

lemma unrank {q : ℕ} (hq : q.Prime) :
    Nat.nth Nat.Prime (Nat.primeCounting q - 1) = q := by
  rw [rank hq,Nat.add_sub_cancel,Nat.nth_count hq]

/-- The two auxiliary primes constitute a Goldbach partition with
a prime of prescribed rank obtained by translating its first summand. -/
theorem pair (t : ℕ) (hp : (2*t+1).Prime) :
    ((Nat.nth Nat.Prime (2*t+1-1) - (2*t+1) + 1).Prime ∧
     (((2*t+1)^2-1)/4 - Nat.nth Nat.Prime (2*t+1-1)).Prime) ↔
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u+v = t*(t-1) ∧
      (2*t+u).Prime ∧ Nat.primeCounting (2*t+u) = 2*t+1 := by
  have lo := Nat.add_two_le_nth_prime (2*t+1-1)
  have pt := hp.two_le
  have sq : ((2*t+1)^2-1)/4 = t*(t-1) + 2*t := by
    have ht : t*(t-1) = t*t-t := by rw [Nat.mul_sub,mul_one]
    have e : (2*t+1)^2 = 4*(t*t+t)+1 := by ring
    rw [e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 4),ht]
    have : t ≤ t*t := by nlinarith
    omega
  rw [sq]
  constructor
  · rintro ⟨hu,hv⟩
    have := hv.pos
    refine ⟨_,_,hu,hv,by omega,?_⟩
    rw [show 2*t+(Nat.nth Nat.Prime (2*t+1-1)-(2*t+1)+1) =
        Nat.nth Nat.Prime (2*t+1-1) by omega]
    exact ⟨Nat.prime_nth_prime _,inverse (by omega)⟩
  rintro ⟨u,v,hu,hv,hs,hq,hr⟩
  have e := unrank hq
  rw [hr] at e
  have := hu.pos
  rw [e,show 2*t+u-(2*t+1)+1 = u by omega,show t*(t-1)+2*t-(2*t+u) = v by omega]
  exact ⟨hu,hv⟩

lemma oddOutput {m q p : ℕ} (hm : 2 < m) (hq : q.Prime)
    (eq : p = q + m.totient / 2) (hp : p.Prime) :
    ∃ t : ℕ, p = 2*t+1 ∧ m.totient + 2*q = 4*t+2 := by
  have := hq.two_le
  have := Nat.totient_pos.mpr (show 0 < m by omega)
  have := even_iff_two_dvd.mp (Nat.totient_even hm)
  have := hp.eq_two_or_odd
  exact ⟨p/2,by omega,by omega⟩

theorem firstIndex : H1 := by
  intro n hn
  constructor
  · rintro ⟨p,e,hp,hu,hv⟩
    obtain ⟨t,rfl,ht⟩ := oddOutput (by omega : 2 < n-1) Nat.prime_two e hp
    obtain ⟨r,j,hr,h3,hw⟩ := (exceptional (by omega : 4 < n-1)).mp (by omega)
    obtain ⟨u,v,h⟩ := (pair t hp).mp ⟨hu,hv⟩
    rw [value hr h3 hw] at ht
    exact ⟨r,j,t,u,v,hr,h3,hw,by omega,hp,h⟩
  rintro ⟨r,j,t,u,v,hr,h3,hw,ht,hp,h⟩
  rw [← value hr h3 hw] at ht
  exact ⟨2*t+1,by omega,hp,(pair t hp).mpr ⟨u,v,h⟩⟩

/-- In the residual branch the rank is never one, and the totient
is a multiple of four. No witnesses are lost by this restriction. -/
theorem residual (h : OMA.R_oeis_a235919_R1.H2) : H2 := by
  intro n hn miss
  obtain ⟨k,p,hk,lt,e,hp,hu,hv⟩ := h n hn
  have ne : k ≠ 1 := by
    rintro rfl
    apply miss
    apply (firstIndex n hn).mp
    rw [show 1-1 = (0:ℕ) by decide,Nat.nth_prime_zero_eq_two] at e
    exact ⟨p,e,hp,hu,hv⟩
  have hq := Nat.prime_nth_prime (k-1)
  have lo := Nat.add_two_le_nth_prime (k-1)
  have gt : 2 < Nat.nth Nat.Prime (k-1) := by omega
  obtain ⟨t,rfl,ht⟩ := oddOutput (by omega : 2 < n-k) hq e hp
  obtain ⟨u,v,hs⟩ := (pair t hp).mp ⟨hu,hv⟩
  have := hq.eq_two_or_odd
  exact ⟨n-k,_,t,u,v,by omega,by omega,hq,gt,by rw [inverse hk]; omega,ht,hp,hs⟩

theorem main : H1 → H2 → OMA.R_oeis_a235919_R1.H2 := by
  intro h1 h2 n hn
  by_cases hit : ∃ p : ℕ, p = 2 + (n-1).totient / 2 ∧ p.Prime ∧
      (Nat.nth Nat.Prime (p-1) - p + 1).Prime ∧
      ((p^2-1)/4 - Nat.nth Nat.Prime (p-1)).Prime
  · obtain ⟨p,e,hp,hu,hv⟩ := hit
    refine ⟨1,p,by decide,by omega,?_,hp,hu,hv⟩
    rw [show 1-1 = (0:ℕ) by decide,Nat.nth_prime_zero_eq_two,e]
  obtain ⟨m,q,t,u,v,hm,_,hq,_,en,et,hp,hs⟩ := h2 n hn (mt (h1 n hn).mpr hit)
  have pos : 0 < Nat.primeCounting q := by rw [rank hq]; omega
  refine ⟨Nat.primeCounting q,2*t+1,pos,by omega,?_,hp,(pair t hp).mpr ⟨u,v,hs⟩⟩
  rw [unrank hq,show n-Nat.primeCounting q = m by omega]
  omega

theorem equivalence : OMA.R_oeis_a235919_R1.H2 ↔ H2 :=
  ⟨residual,main firstIndex⟩


/-- One prime correction is multiplicative across coprime arguments. -/
lemma correction {p a b : ℕ} (hp : p.Prime) (h : a.Coprime b) (d : ℕ) :
    (if p ∣ a*b then d else 1) =
    (if p ∣ a then d else 1) * (if p ∣ b then d else 1) := by
  by_cases u : p ∣ a
  · have v : ¬p ∣ b := hp.coprime_iff_not_dvd.mp (h.of_dvd_left u)
    simp [hp.dvd_mul,u,v]
  simp [hp.dvd_mul,u]

lemma highPrime {p : ℕ} (h : 5 ≤ p) : p^6 ≤ (p-1)^7 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 5+d-1 = d+4 by omega]
  have diff : (d+4)^7 = (5+d)^6 +
      (d^7 + 27*d^6 + 306*d^5 + 1865*d^4 + 6460*d^3 + 12129*d^2 + 9922*d + 759) := by ring
  rw [diff]
  exact Nat.le_add_right _ _

lemma corrected (m : ℕ) :
    m^6 * (if 3 ∣ m then 128 else 1) ≤
    (if 2 ∣ m then 64 else 1) * (if 3 ∣ m then 729 else 1) * m.totient^7 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    cases n with
    | zero => simp
    | succ j =>
      have dv {q : ℕ} (hq : q.Prime) : q ∣ p^(j+1) ↔ q = p := by
        constructor
        · exact fun e => (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow e)
        · rintro rfl
          exact dvd_pow_self _ (by omega)
      simp only [dv Nat.prime_two,dv Nat.prime_three]
      rw [Nat.totient_prime_pow_succ hp,pow_succ p j,mul_pow,mul_pow]
      have base : p^6 * (if 3 = p then 128 else 1) ≤
          (if 2 = p then 64 else 1) * (if 3 = p then 729 else 1) * (p-1)^7 := by
        by_cases lo : p < 5
        · interval_cases p <;> first | decide | norm_num at hp
        simpa [show 2 ≠ p by omega,show 3 ≠ p by omega] using highPrime (p := p) (by omega)
      have adj : (p^j)^6 ≤ (p^j)^7 :=
        Nat.pow_le_pow_right (pow_pos hp.pos _) (by decide)
      convert Nat.mul_le_mul adj base using 1 <;> ring
  | coprime a b _ _ h ia ib =>
    rw [Nat.totient_mul h,mul_pow,mul_pow,correction Nat.prime_two h,
        correction Nat.prime_three h,correction Nat.prime_three h]
    convert Nat.mul_le_mul ia ib using 1 <;> ring

/-- The constant is attained at m = 6. -/
theorem totientLower (m : ℕ) : 2*m^6 ≤ 729*m.totient^7 := by
  have := corrected m
  split_ifs at this <;> omega

/-- Every successful split forces growth of the output p. -/
theorem fromSplit {n k m p : ℕ} (hk : 0 < k) (hm : 2 < m) (hn : k+m = n)
    (he : p = Nat.nth Nat.Prime (k-1) + m.totient/2) :
    2*n^6 ≤ 729*(2*(p-1))^7 := by
  have lo := Nat.add_two_le_nth_prime (k-1)
  have even := even_iff_two_dvd.mp (Nat.totient_even hm)
  have lower : k + m.totient ≤ 2*(p-1) := by omega
  have up := Nat.totient_le m
  have pos := Nat.totient_pos.mpr (show 0 < m by omega)
  have cmp : n*m.totient ≤ m*(2*(p-1)) := by
    rw [← hn,add_mul]
    apply le_trans _ (Nat.mul_le_mul_left m lower)
    rw [mul_add,mul_comm m k]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k up) _
  apply (Nat.mul_le_mul_right_iff (pow_pos pos 6)).mp
  calc
    2*n^6*m.totient^6 = 2*(n*m.totient)^6 := by ring
    _ ≤ 2*(m*(2*(p-1)))^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp _)
    _ = 2*m^6*(2*(p-1))^6 := by ring
    _ ≤ 729*m.totient^7*(2*(p-1))^6 := Nat.mul_le_mul_right _ (totientLower m)
    _ = 729*m.totient^6*(2*(p-1))^6*m.totient := by ring
    _ ≤ 729*m.totient^6*(2*(p-1))^6*(2*(p-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 729*(2*(p-1))^7*m.totient^6 := by ring

theorem largeOutput (h : ∀ B : ℕ, ∃ n > B, ∃ k p : ℕ, 0 < k ∧ k < n - 2 ∧
    p = Nat.nth Nat.Prime (k-1) + (n-k).totient / 2 ∧ p.Prime ∧
    (Nat.nth Nat.Prime (p-1)-p+1).Prime ∧ ((p^2-1)/4-Nat.nth Nat.Prime (p-1)).Prime) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (Nat.nth Nat.Prime (p-1)-p+1).Prime ∧
      ((p^2-1)/4-Nat.nth Nat.Prime (p-1)).Prime := by
  obtain ⟨n,hn,k,p,hk,lt,e,hp,hs⟩ := h (729*(2*B)^7)
  have b := fromSplit hk (by omega : 2 < n-k) (show k+(n-k) = n by omega) e
  refine ⟨p,?_,hp,hs⟩
  by_contra! le
  have := Nat.pow_le_pow_left (show 2*(p-1) ≤ 2*B by omega) 7
  have hi : n ≤ n^6 := Nat.le_pow (by decide)
  omega

/-- A crude explicit inversion of the lower Chebyshev estimate.
The fourth-root bound for log suffices for the quadratic subtraction. -/
theorem rankBound {x : ℕ} (hx : 2 ≤ x) :
    x^3 ≤ (8*(Nat.primeCounting x+2))^4 := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have pos : (0 : ℝ) < x := by linarith
  have h := (div_le_iff₀ (Real.log_pos (by linarith : (1:ℝ) < x))).mp
    (Chebyshev.pi_ge x)
  have e : Real.log ((x:ℝ)+1) ≤ 2*Real.log x := by
    rw [← show Real.log ((x:ℝ)^2) = 2*Real.log x by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have l : Real.log x ≤ 4*Real.sqrt (Real.sqrt x) := by
    have a := Real.log_sqrt pos.le
    have b := Real.log_sqrt (Real.sqrt_nonneg (x:ℝ))
    have c := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr pos))
    linarith
  have bound : (x:ℝ) ≤ 8*((Nat.primeCounting x:ℝ)+2)*Real.sqrt (Real.sqrt x) := by
    have g := mul_le_mul_of_nonneg_left l
      (show (0:ℝ) ≤ (Nat.primeCounting x:ℝ)+2 by positivity)
    have f := mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) pos.le
    linarith
  have q := pow_le_pow_left₀ pos.le bound 4
  have y : Real.sqrt (Real.sqrt x)^4 = (x:ℝ) := by
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt pos.le]
  rw [mul_pow,y,pow_succ (x:ℝ) 3] at q
  have := (mul_le_mul_iff_left₀ pos).mp q
  exact_mod_cast this

theorem smallRankPrime {p : ℕ} (hp : 16384 ≤ p) :
    16 * Nat.nth Nat.Prime (p-1) ≤ p^2 := by
  have h := rankBound (Nat.prime_nth_prime (p-1)).two_le
  rw [inverse (by omega : 0 < p)] at h
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  calc
    _ ≤ 16^3 * (8*(p+2))^4 := Nat.mul_le_mul_left _ h
    _ ≤ 16^3 * (16*p)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 16384^2 * p^4 := by ring
    _ ≤ p^2*p^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _)
    _ = (p^2)^3 := by ring

lemma doubleIndex (k : ℕ) : 2*(k+1)+1 ≤ Nat.nth Nat.Prime (k+1) := by
  induction k with
  | zero => rw [Nat.nth_prime_one_eq_three]
  | succ k ih =>
    have lt : Nat.nth Nat.Prime (k+1) < Nat.nth Nat.Prime (k+1+1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (k+1))
    have a := (Nat.prime_nth_prime (k+1)).eq_two_or_odd
    have b := (Nat.prime_nth_prime (k+1+1)).eq_two_or_odd
    obtain ⟨i,ei⟩ := Nat.odd_iff.mpr (a.resolve_left (by omega))
    obtain ⟨j,ej⟩ := Nat.odd_iff.mpr (b.resolve_left (by omega))
    omega

/-- Once p is large, the two translated primes are well separated. -/
theorem separated (p : ℕ) (hp : 16384 ≤ p) :
    p ≤ Nat.nth Nat.Prime (p-1)-p+1 ∧
    p + (Nat.nth Nat.Prime (p-1)-p+1) < (p^2-1)/4-Nat.nth Nat.Prime (p-1) ∧
    p^2 ≤ 8*((p^2-1)/4-Nat.nth Nat.Prime (p-1)) := by
  have hi := smallRankPrime hp
  have lo := doubleIndex (p-2)
  rw [show p-2+1 = p-1 by omega] at lo
  have := Nat.pow_le_pow_left hp 2
  omega

/-- Strengthening of the infinitude implication on OEIS. All three
primes can be simultaneously large, with the last dominating the sum
of the first two. Only an unbounded set of successful inputs is needed. -/
theorem manyTriples (h : ∀ B : ℕ, ∃ n > B, ∃ k p : ℕ, 0 < k ∧ k < n - 2 ∧
    p = Nat.nth Nat.Prime (k-1) + (n-k).totient / 2 ∧ p.Prime ∧
    (Nat.nth Nat.Prime (p-1)-p+1).Prime ∧ ((p^2-1)/4-Nat.nth Nat.Prime (p-1)).Prime) :
    Set.Infinite {p : ℕ | ∃ u v : ℕ, p.Prime ∧ u.Prime ∧ v.Prime ∧
      u = Nat.nth Nat.Prime (p-1)-p+1 ∧ v = (p^2-1)/4-Nat.nth Nat.Prime (p-1) ∧
      p ≤ u ∧ p+u < v ∧ p^2 ≤ 8*v} := by
  refine Set.infinite_iff_exists_gt.mpr ?_
  intro B
  obtain ⟨p,hp,pr,hu,hv⟩ := largeOutput h (B+16384)
  exact ⟨p,⟨_,_,pr,hu,hv,rfl,rfl,separated p (by omega)⟩,by omega⟩

theorem viaCover (h : H2) : Set.Infinite {p : ℕ | p.Prime ∧
    (Nat.nth Nat.Prime (p-1)-p+1).Prime ∧
    ((p^2-1)/4-Nat.nth Nat.Prime (p-1)).Prime} := by
  have h' := manyTriples fun B =>
    ⟨B+501,by omega,equivalence.mpr h (B+501) (by omega)⟩
  apply h'.mono
  rintro p ⟨u,v,hp,hu,hv,rfl,rfl,_⟩
  exact ⟨hp,hu,hv⟩

end OMA.R_oeis_a235919_R1_H2_R1

