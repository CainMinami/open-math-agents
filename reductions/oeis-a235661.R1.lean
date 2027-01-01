import OMAStatements.S_oeis_a235661
import Mathlib

/-!
# A235661 and the parity of sifted products

Let F(p) = p(p+1) - prime(p). In (N,2N], sieving p F(p) by N!
leaves just the prime-prime and prime-semiprime cases. The signed
sum below counts the first case exactly, including when the second
case involves a square. The last section bounds the size of any
witness obtained from Sun's related totient representation problem.
-/

-- Credit: @kumagi
-- Source: https://oeis.org/A235661
-- Source: https://oeis.org/A232353
namespace OMA.R_oeis_a235661_R1
open OMA.S_oeis_a235661 Finset
open ArithmeticFunction hiding log
open scoped Classical

def H1 : Prop := ∀ p : ℕ, 16 ≤ p → p < nthPrime p ∧ nthPrime p < p^2

def H2 : Prop := ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    0 < ∑ p ∈ Ioc N (2*N),
      let z := p * (p*(p+1) - nthPrime p)
      if z.Coprime N.factorial then 1 + liouville z else (0 : ℤ)


open Real in
lemma logBound {x : ℝ} (hx : 16 ≤ x) : 4 * log x ≤ x * log 2 := by
  have pos : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x/2^4 by positivity)
  rw [log_div pos.ne' (by norm_num), log_pow] at h
  norm_num at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ log 2 - 1/4 by linarith [log_two_gt_d9])]

/- Explicit threshold using the Chebyshev lower bound. -/
open Real in
lemma many {p : ℕ} (hp : 16 ≤ p) : p < Nat.primeCounting (p^2) := by
  have hx : (16 : ℝ) ≤ p := by exact_mod_cast hp
  have pos : (1 : ℝ) < p := by linarith
  have h := Chebyshev.pi_ge (p^2)
  push_cast at h
  have hsq : 1 < (p : ℝ)^2 := one_lt_pow₀ pos (by decide)
  rw [div_le_iff₀ (log_pos hsq), log_pow] at h
  have log3 : log ((p : ℝ)^2 + 1) ≤ log ((p : ℝ)^3) := by
    apply log_le_log (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ)-2 by linarith)
      (sq_nonneg (p : ℝ))]
  rw [log_pow] at log3
  norm_num at h log3
  by_contra! le
  have le' : ((Nat.primeCounting (p^2)) : ℝ) ≤ p := by exact_mod_cast le
  have l := log_pos pos
  have g := mul_le_mul_of_nonneg_left (logBound hx) (show (0 : ℝ) ≤ p by linarith)
  nlinarith [mul_le_mul_of_nonneg_right le' l.le, mul_le_mul_of_nonneg_right hx l.le]

theorem bounds : H1 := by
  intro p hp
  unfold nthPrime
  have lo := Nat.add_two_le_nth_prime (p-1)
  refine ⟨by omega,?_⟩
  by_contra! le
  have c := Nat.monotone_primeCounting' le
  rw [Nat.primeCounting'_nth_eq] at c
  have u := many hp
  unfold Nat.primeCounting Nat.primeCounting' at u
  unfold Nat.primeCounting' at c
  rw [Nat.count_succ] at u
  split at u <;> omega

lemma rangeBound (h : H1) {p : ℕ} (hp : 16 ≤ p) :
    p < p*(p+1) - nthPrime p ∧ p*(p+1) - nthPrime p < p^2 := by
  obtain ⟨l,u⟩ := h p hp
  rw [mul_add,mul_one,← sq]
  omega


lemma survives {N q : ℕ} (hq : q.Prime) : q.Coprime N.factorial ↔ N < q := by
  rw [hq.coprime_iff_not_dvd,hq.dvd_factorial,not_le]

lemma large {N d : ℕ} (hd : 1 < d) (c : d.Coprime N.factorial) : N < d := by
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd hd.ne'
  exact lt_of_lt_of_le ((survives hq).mp (c.of_dvd_left dq))
    (Nat.le_of_dvd (by omega) dq)

lemma splitRough {N x : ℕ} (h : 1 < x) (c : x.Coprime N.factorial) (np : ¬x.Prime) :
    ∃ r s : ℕ, x = r*s ∧ N < r ∧ N < s ∧ 1 < r ∧ 1 < s ∧
      r.Coprime N.factorial ∧ s.Coprime N.factorial := by
  obtain ⟨r,⟨s,e⟩,hr,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt h).mp np
  rw [e] at c lt
  have hs : 1 < s := by
    by_contra! le
    exact lt.not_ge (by simpa using Nat.mul_le_mul_left r le)
  have both := Nat.coprime_mul_iff_left.mp c
  exact ⟨r,s,e,large hr both.1,large hs both.2,hr,hs,both⟩

theorem belowSquare {N x : ℕ} (h : 1 < x) (c : x.Coprime N.factorial)
    (u : x < (N+1)^2) : x.Prime := by
  by_contra np
  obtain ⟨r,s,rfl,hr,hs,_⟩ := splitRough h c np
  exact u.not_ge (by rw [sq]; exact Nat.mul_le_mul hr hs)

theorem belowCube {N x : ℕ} (h : 1 < x) (c : x.Coprime N.factorial)
    (u : x < (N+1)^3) (np : ¬ x.Prime) :
    ∃ r s : ℕ, x = r*s ∧ r.Prime ∧ s.Prime ∧ N < r ∧ N < s := by
  obtain ⟨r,s,rfl,hr,hs,lr,ls,cr,cs⟩ := splitRough h c np
  rw [pow_succ] at u
  refine ⟨r,s,rfl,belowSquare lr cr ?_,belowSquare ls cs ?_,hr,hs⟩
  · exact lt_of_not_ge (fun bad => u.not_ge (Nat.mul_le_mul bad hs))
  · rw [mul_comm r s] at u
    exact lt_of_not_ge (fun bad => u.not_ge (Nat.mul_le_mul bad hr))

lemma sign {q : ℕ} (h : q.Prime) : liouville q = -1 := by
  rw [liouville_apply h.ne_zero,cardFactors_apply_prime h,pow_one]

lemma parity {N x : ℕ} (h : 1 < x) (c : x.Coprime N.factorial)
    (u : x < (N+1)^3) : liouville x = if x.Prime then -1 else 1 := by
  split
  · exact sign ‹_›
  · obtain ⟨r,s,e,hr,hs,_⟩ := belowCube h c u ‹_›
    rw [e,liouville_apply_mul,sign hr,sign hs]
    norm_num


/-- The pointwise detector works up to the three-factor threshold. -/
theorem detector (h : H1) {N p : ℕ} (hp : 16 ≤ p) (lo : N < p)
    (hi : p^2 ≤ (N+1)^3) :
    (let z := p * (p*(p+1) - nthPrime p)
     if z.Coprime N.factorial then 1 + liouville z else (0 : ℤ)) =
      2 * (if p ∈ S then 1 else 0) := by
  let x := p*(p+1) - nthPrime p
  have b : p < x ∧ x < p^2 := rangeBound h hp
  have mem : p ∈ S ↔ p.Prime ∧ x.Prime := by
    change (p.Prime ∧ nthPrime p < p*(p+1) ∧ x.Prime) ↔ _
    have pos : 0 < x := by omega
    exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,(by unfold x at pos; omega),v.2⟩⟩
  change (if (p*x).Coprime N.factorial then 1 + liouville (p*x) else (0 : ℤ)) = _
  by_cases c : (p*x).Coprime N.factorial
  · have sqBound : p < (N+1)^2 := by
      by_contra! le
      have lower := Nat.pow_le_pow_left le 2
      rw [← pow_mul] at lower
      have strict : (N+1)^3 < (N+1)^(2*2) := by
        have : 0 < N := by
          by_contra! z
          have : N = 0 := by omega
          rw [this] at hi
          nlinarith
        exact Nat.pow_lt_pow_right (by omega) (by decide)
      exact strict.not_ge (lower.trans hi)
    obtain ⟨cp,cx⟩ := Nat.coprime_mul_iff_left.mp c
    have pr := belowSquare (by omega) cp sqBound
    rw [if_pos c,liouville_apply_mul,sign pr,parity (by omega) cx (b.2.trans_le hi)]
    by_cases px : x.Prime <;> simp [mem,pr,px]
  · have no : p ∉ S := by
      intro hy
      obtain ⟨pp,px⟩ := mem.mp hy
      exact c (Nat.coprime_mul_iff_left.mpr
        ⟨(survives pp).mpr lo,(survives px).mpr (lo.trans b.1)⟩)
    simp [c,no]

theorem count (h : H1) {N : ℕ} (hn : 16 ≤ N)
    (A : Finset ℕ) (window : ∀ p ∈ A, N < p ∧ p^2 ≤ (N+1)^3) :
    (∑ p ∈ A,
      let z := p * (p*(p+1) - nthPrime p)
      if z.Coprime N.factorial then 1 + liouville z else (0 : ℤ)) =
      2 * ((A.filter (· ∈ S)).card : ℤ) := by
  rw [← sum_boole, mul_sum]
  refine sum_congr rfl ?_
  intro p hp
  obtain ⟨lo,hi⟩ := window p hp
  exact detector h (by omega) lo hi

lemma dyadic (h : H1) {N : ℕ} (hn : 16 ≤ N) :
    (0 < ∑ p ∈ Ioc N (2*N),
      let z := p * (p*(p+1) - nthPrime p)
      if z.Coprime N.factorial then 1 + liouville z else (0 : ℤ)) ↔
    ∃ p ∈ S, N < p ∧ p ≤ 2*N := by
  have win : ∀ p ∈ Ioc N (2*N), N < p ∧ p^2 ≤ (N+1)^3 := by
    intro p hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hp
    refine ⟨lo,(Nat.pow_le_pow_left hi 2).trans ?_⟩
    nlinarith [Nat.mul_le_mul_right (N^2) hn]
  rw [count h hn _ win, show ∀ n : ℕ, (0 : ℤ) < 2 * (n : ℤ) ↔ 0 < n from by
    intro n; omega,card_pos]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,(mem_filter.mp hp).2,mem_Ioc.mp (mem_filter.mp hp).1⟩
  · rintro ⟨p,inS,lo,hi⟩
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,inS⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235661.main := by
  intro h bias
  apply Set.infinite_iff_exists_gt.mpr
  intro L
  obtain ⟨N,large,hit⟩ := bias (max L 16)
  obtain ⟨p,hp,lo,_⟩ := (dyadic h (by omega : 16 ≤ N)).mp hit
  exact ⟨p,hp,by omega⟩

theorem equivalence : Set.Infinite S ↔ H2 := by
  refine ⟨?_,main bounds⟩
  intro inf L
  obtain ⟨p,hp,gt⟩ := inf.exists_gt (2*(L+16))
  exact ⟨(p+1)/2,by omega,(dyadic bounds (by omega : 16 ≤ (p+1)/2)).mpr
    ⟨p,hp,by omega,by omega⟩⟩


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


/-- A quantitative form of the OEIS implication from A232353.
Every successful split of n yields a point of S whose size grows
at least as a constant times n^(6/7). -/
theorem fromSplit {n k m p : ℕ} (hk : 0 < k) (hm : 0 < m) (hn : k+m = n)
    (he : p = Nat.nth Nat.Prime (k-1) + m.totient) (hp : p.Prime)
    (hs : (p*(p+1) - Nat.nth Nat.Prime (p-1)).Prime) :
    p ∈ S ∧ 2*n^6 ≤ 729*(p-1)^7 ∧ p ≤ nthPrime n + n := by
  have rank := Nat.add_two_le_nth_prime (k-1)
  have lower : k + m.totient ≤ p-1 := by omega
  have up := Nat.totient_le m
  have mono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (show k-1 ≤ n-1 by omega)
  refine ⟨⟨hp,?_,hs⟩,?_,?_⟩
  · unfold nthPrime
    have := hs.pos
    omega
  · have pos := Nat.totient_pos.mpr hm
    have cmp : n*m.totient ≤ m*(p-1) := by
      rw [← hn,add_mul]
      apply le_trans _ (Nat.mul_le_mul_left m lower)
      rw [mul_add,mul_comm m k]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left k up) _
    apply (Nat.mul_le_mul_right_iff (pow_pos pos 6)).mp
    calc
      2*n^6*m.totient^6 = 2*(n*m.totient)^6 := by ring
      _ ≤ 2*(m*(p-1))^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp _)
      _ = 2*m^6*(p-1)^6 := by ring
      _ ≤ 729*m.totient^7*(p-1)^6 := Nat.mul_le_mul_right _ (totientLower m)
      _ = 729*m.totient^6*(p-1)^6*m.totient := by ring
      _ ≤ 729*m.totient^6*(p-1)^6*(p-1) := Nat.mul_le_mul_left _ (by omega)
      _ = 729*(p-1)^7*m.totient^6 := by ring
  · rw [he]
    exact Nat.add_le_add mono (up.trans (by omega))

theorem viaUnboundedSplits (splits : ∀ L : ℕ, ∃ n > L, ∃ k m p : ℕ,
    0 < k ∧ 0 < m ∧ k+m = n ∧ p = Nat.nth Nat.Prime (k-1) + m.totient ∧
    p.Prime ∧ (p*(p+1) - Nat.nth Nat.Prime (p-1)).Prime) : Set.Infinite S := by
  refine Set.infinite_iff_exists_gt.mpr ?_
  intro B
  obtain ⟨n,hn,k,m,p,hk,hm,eq,he,pr,ps⟩ := splits (729*B^7)
  obtain ⟨hit,le,_⟩ := fromSplit hk hm eq he pr ps
  refine ⟨p,hit,?_⟩
  by_contra! small
  have := Nat.pow_le_pow_left (show p-1 ≤ B by omega) 7
  have hi : n ≤ n^6 := Nat.le_pow (by decide)
  omega

theorem viaSun (sun : ∀ n : ℕ, 7 < n → ∃ k m p : ℕ,
    0 < k ∧ 0 < m ∧ k+m = n ∧ p = Nat.nth Nat.Prime (k-1) + Nat.totient m ∧
    p.Prime ∧ (p*(p+1) - Nat.nth Nat.Prime (p-1)).Prime) : H2 :=
  equivalence.mp (viaUnboundedSplits fun L => ⟨L+8,by omega,sun _ (by omega)⟩)

end OMA.R_oeis_a235661_R1

