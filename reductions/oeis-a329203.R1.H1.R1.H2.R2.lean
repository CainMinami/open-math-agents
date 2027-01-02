import OMAReductions.R_oeis_a329203_R1_H1_R1

/-!
# OEIS A329203: squarefree shifts and the largest square divisor

The finite sieve below uses 179 square moduli and a kernel-checked
bitwise covering up to 2^25. Its only exceptions above 300 are the
five known terms 324, 496, 504, 564 and 1176.

For the unbounded part, replace the search over m with a search over
prime shifts p. Once p is specified, prime factorization produces the
entire set of witnesses as divisors of a single integer subject to
m² > p. The shifts 2 and 3 reduce to ordinary squarefreeness.

Source: https://github.com/lefttosolve2/open-math-agents/pull/367759
The lemma testBit_add_mul_two_pow is adapted from this Apache-2.0
proof in the same repository. The geometric progression technique there
is used with arbitrary residue sets in place of a single bit.
-/

namespace OMA.R_oeis_a329203_R1_H1_R1_H2_R2

lemma testBit_add_mul_two_pow (a b p i : ℕ) (ha : a < 2 ^ p) :
    (a + 2 ^ p * b).testBit i = if i < p then a.testBit i else b.testBit (i - p) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hi
  · have hsub : p = (p - i) + i := by omega
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = a / 2 ^ i + 2 ^ (p - i) * b := by
      rw [hsub, pow_add, mul_right_comm, mul_comm (2 ^ (p - i)) b]
      have hpos : 0 < 2 ^ i := by positivity
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_sub_cancel, mul_comm b]
    rw [hdiv]
    have h2 : 2 ∣ 2 ^ (p - i) := dvd_pow_self 2 (by omega)
    have hmod : (a / 2 ^ i + 2 ^ (p - i) * b) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2, zero_mul, Nat.zero_mod, add_zero,
        Nat.mod_mod]
    simp [hmod]
  · have hsub : i = p + (i - p) := by omega
    have hpos_p : 0 < 2 ^ p := by positivity
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = b / 2 ^ (i - p) := by
      rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos_p,
        Nat.div_eq_of_lt ha, zero_add, Nat.add_sub_cancel_left]
    simp [hdiv]


lemma block_pow (w : ℕ) : ((2:ℕ)^(w/4096))^4096 * 2^(w%4096) = 2^w := by
  rw [← pow_mul,← pow_add, mul_comm (w/4096), Nat.div_add_mod]

lemma geom_step (b k : ℕ) (hb : 0 < b) :
    (2^((k+1)*b)-1)/(2^b-1) = 1 + 2^b * ((2^(k*b)-1)/(2^b-1)) := by
  have h : 2 ≤ (2:ℕ)^b := by simpa using (Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) hb)
  have eq := Nat.mul_div_cancel' (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left b k))
  apply Nat.div_eq_of_eq_mul_right (by omega)
  rw [mul_add,mul_one,mul_left_comm (2^b-1) (2^b),eq,add_mul,one_mul,pow_add,mul_comm (2^(k*b))]
  rw [Nat.mul_sub,mul_one]
  have ge : 2^b ≤ (2:ℕ)^b * 2^(k*b) := Nat.le_mul_of_pos_right _ (by positivity)
  omega

lemma repeated_block {b x : ℕ} (hb : 0 < b) (hx : x < 2^b) (k i : ℕ) :
    (x * ((2^(k*b)-1)/(2^b-1))).testBit i = true ↔
      i < k*b ∧ x.testBit (i%b) = true := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [geom_step b k hb, mul_add, mul_one, mul_left_comm x (2^b),
        testBit_add_mul_two_pow _ _ _ _ hx]
    by_cases hi : i < b
    · rw [if_pos hi,Nat.mod_eq_of_lt hi,add_mul,one_mul]
      exact ⟨fun h => ⟨by omega,h⟩, And.right⟩
    · rw [if_neg hi,ih,← Nat.mod_eq_sub_mod (show i ≥ b by omega),add_mul,one_mul]
      exact and_congr_left (fun _ => by omega)

lemma shifted_block (x b i : ℕ) :
    (2^b * x).testBit i = true ↔ b ≤ i ∧ x.testBit (i-b) = true := by
  rw [mul_comm,← Nat.shiftLeft_eq,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]

lemma hits_in_union (f : ℕ → ℕ) (s : List ℕ) (a i : ℕ) :
    (s.foldl (fun t j => t ||| f j) a).testBit i = true ↔
      a.testBit i = true ∨ ∃ j ∈ s, (f j).testBit i = true := by
  induction s generalizing a with
  | nil => simp
  | cons j s ih =>
    rw [List.foldl_cons,ih,Nat.testBit_lor,Bool.or_eq_true,or_assoc]
    simp



/-- A periodic mask removes the multiples of d starting at 2d.
A bit not removed by any d up through B certifies primality below B²+1. -/
lemma prime_table (B i : ℕ) (hB : 1 < B)
    (C : ℕ → ℕ)
    (hc : ∀ d, C d = 2^(2*d) * ((2^(((B^2+1)/d+1)*d)-1)/(2^d-1)))
    (I : ℕ) (hi : I = 2^(B^2+1) - 4)
    (h : (I ^^^ (I &&& ((List.range (B-1)).foldl
        (fun a j => a ||| C (j+2)) 0))).testBit i = true) :
    Nat.Prime i := by
  let s := (List.range (B-1)).foldl (fun a j => a ||| C (j+2)) 0
  change (I ^^^ (I &&& s)).testBit i = true at h
  rw [Nat.testBit_xor,Nat.testBit_land] at h
  have pair : I.testBit i = true ∧ s.testBit i = false := by
    cases h1 : I.testBit i <;> cases h2 : s.testBit i <;> simp_all only [Bool.and_false,
      Bool.and_true, Bool.xor_false, Bool.xor_true,
      Bool.not_true, Bool.false_eq_true, and_self]
  have lower := pair.1
  have eqI : I = 2^2 * (2^(B^2+1-2)-1) := by
    have hw : 2 ≤ B^2+1 := by nlinarith
    rw [hi,Nat.mul_sub,← pow_add,Nat.add_sub_of_le hw,mul_one,show (2:ℕ)^2=4 from rfl]
  rw [eqI,shifted_block,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at lower
  have big : 2 ≤ i := lower.1
  have small : i < B^2+1 := by omega
  by_contra composite
  let d := i.minFac
  have dp : d.Prime := Nat.minFac_prime (by omega)
  have dl : 2 ≤ d := dp.two_le
  have sq : d^2 ≤ i := Nat.minFac_sq_le_self (by omega) composite
  have db : d ≤ B := by nlinarith
  have le : 2*d ≤ i := by nlinarith
  have dv : d ∣ i := Nat.minFac_dvd i
  have dm : (i-2*d)%d = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub dv (dvd_mul_left d 2))
  have high : i-2*d < ((B^2+1)/d+1)*d := by
    have e := Nat.div_add_mod (B^2+1) d
    have r := Nat.mod_lt (B^2+1) (show 0 < d by omega)
    rw [add_mul,one_mul,mul_comm ((B^2+1)/d)]
    omega
  have cb : (C d).testBit i = true := by
    rw [hc,shifted_block]
    refine ⟨le,?_⟩
    rw [← one_mul ((2^(((B^2+1)/d+1)*d)-1)/(2^d-1)),repeated_block
       (show 0 < d by omega) (one_lt_pow₀ (by decide : (1:ℕ) < 2) (by omega : d ≠ 0)),dm]
    exact ⟨high,rfl⟩
  have bad : s.testBit i = true :=
    (hits_in_union (fun j => C (j+2)) (List.range (B-1)) 0 i).mpr
      (Or.inr ⟨d-2,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel dl];exact cb⟩)
  rw [pair.2] at bad
  contradiction

lemma residue_bit (P N m i : ℕ) (hm : 1 < m)
    (h : (2^(m^2) * ((P &&& (2^(m^2)-1)) *
      ((2^((N/(m^2)+1)*m^2)-1)/(2^(m^2)-1)))).testBit i = true) :
    m^2 ≤ i ∧ P.testBit (i % (m^2)) = true := by
  have pos : 0 < m^2 := by positivity
  have small : P &&& (2^(m^2)-1) < 2^(m^2) := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  rw [shifted_block] at h
  obtain ⟨le,hit⟩ := h
  rw [repeated_block pos small, Nat.testBit_land, Bool.and_eq_true,← Nat.mod_eq_sub_mod le] at hit
  exact ⟨le,hit.2.1⟩

set_option maxHeartbeats 1200000 in
lemma sound (N B : ℕ) (indices : List ℕ)
    (hB : 1 < B) (bound : ∀ m ∈ indices, 1 < m) :
  let E := fun w : ℕ => ((2:ℕ)^(w/4096))^4096 * 2^(w%4096)
  let R := fun b N : ℕ => (E ((N/b+1)*b)-1)/(E b-1)
  let C := fun d : ℕ => E (2*d) * R d (B^2+1)
  let sieve := (List.range (B-1)).foldl (fun a i => a ||| C (i+2)) 0
  let I := E (B^2+1)-4
  let P := I ^^^ (I &&& sieve)
  let A := fun m : ℕ => E (m^2) * ((P &&& (E (m^2)-1)) * R (m^2) N)
  let start := (E 301 - 1) ||| E 324 ||| E 496 ||| E 504 ||| E 564 ||| E 1176
  let covered := indices.foldl (fun a i => a ||| A i) start
  let full := E (N+1)-1
  covered &&& full = full →
  ∀ n : ℕ, 300 < n → n ≤ N →
    (∀ m : ℕ, 1 < m → m*m < n → ¬(n % (m^2)).Prime) →
      n = 324 ∨ n = 496 ∨ n = 504 ∨ n = 564 ∨ n = 1176 := by
  intro E R C sieve I P A start covered full saturate n hlo hhi avoid
  have high : full.testBit n = true := by
    change (E (N+1)-1).testBit n = true
    rw [show E (N+1) = 2^(N+1) from block_pow _,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq]
    omega
  have hit : covered.testBit n = true := by
    have h : (covered &&& full).testBit n = true := by rw [saturate,high]
    rw [Nat.testBit_land,Bool.and_eq_true] at h
    exact h.1
  rcases (hits_in_union A indices start n).mp hit with small | ⟨m,mem,got⟩
  · simp only [start,Nat.testBit_lor,E,block_pow,Nat.testBit_two_pow_sub_one,
       Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at small
    omega
  · have hm := bound m mem
    change (E (m^2) * ((P &&& (E (m^2)-1)) * R (m^2) N)).testBit n = true at got
    have step : ∀ d, E d = 2^d := block_pow
    have pr (d l : ℕ) : R d l = (2^((l/d+1)*d)-1)/(2^d-1) := by
      unfold R
      rw [step,step]
    rw [step,pr] at got
    obtain ⟨le,good⟩ := residue_bit P N m n hm got
    have hp : (n % (m^2)).Prime := by
      apply prime_table B _ hB C _ I _ good
      · intro d
        unfold C
        rw [step,pr]
      · unfold I
        rw [step]
    have lt : m^2 < n := by
      by_contra! no
      have eq := le.antisymm no
      rw [← eq,Nat.mod_self] at hp
      exact Nat.not_prime_zero hp
    exact False.elim (avoid m hm (by simpa only [sq] using lt) hp)


def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 33554432 →
    (∀ m : ℕ, 1 < m → m*m < n → ¬(n % (m^2)).Prime) →
      n = 324 ∨ n = 496 ∨ n = 504 ∨ n = 564 ∨ n = 1176

set_option maxHeartbeats 16000000 in
theorem checked_interval : H1 := by
  let indices : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 99, 101, 103, 104, 105, 107, 109, 111, 112, 113, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 142, 143, 145, 147, 149, 151, 153, 155, 157, 159, 161, 163, 167, 169, 171, 173, 175, 179, 181, 185, 187, 189, 191, 193, 197, 199, 201, 203, 205, 207, 209, 211, 215, 217, 221, 223, 227, 229, 233, 235, 239, 241, 247, 251, 253, 257, 259, 263, 265, 269, 271, 275, 277, 281, 289, 293, 301, 307, 311, 317, 331, 337, 341, 359, 379, 445]
  have bound : ∀ m ∈ indices, 1 < m := by
    unfold indices
    decide +kernel
  refine sound 33554432 445 indices (by decide) bound ?_
  unfold indices
  decide +kernel


/-- The product with every exponent halved (rounding down) is the
largest square divisor's root, in the strong divisibility sense. -/
lemma largest {u : ℕ} (hu : 0 < u) :
    let D := (u.factorization.mapRange (fun e => e/2) rfl).prod (· ^ ·)
    0 < D ∧ ∀ m : ℕ, m^2 ∣ u ↔ m ∣ D := by
  let f := u.factorization.mapRange (fun e => e/2) rfl
  let D := f.prod (· ^ ·)
  have low : f ≤ u.factorization := by
    intro q
    simp only [f,Finsupp.mapRange_apply]
    omega
  have hd : 0 < D := Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization low) hu
  have ex : D.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization low
  refine ⟨hd,?_⟩
  intro m
  change m^2 ∣ u ↔ m ∣ D
  by_cases hm : m = 0
  · simp [hm,hu.ne',hd.ne']
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hm) hu.ne',
    ← Nat.factorization_le_iff_dvd hm hd.ne',ex,Nat.factorization_pow]
  simp only [Finsupp.le_def,Finsupp.smul_apply,smul_eq_mul,f,Finsupp.mapRange_apply]
  exact forall_congr' (fun q => by omega)

/-- For a fixed prime shift p, this classifies every witness m. -/
theorem witnesses {p n : ℕ} (hp : p.Prime) (hn : p < n) (m : ℕ) :
    let D := ((n-p).factorization.mapRange (fun e => e/2) rfl).prod (· ^ ·)
    (1 < m ∧ m*m < n ∧ n % (m^2) = p) ↔ m ∣ D ∧ p < m^2 := by
  intro D
  have exact_dvd : m^2 ∣ n-p ↔ m ∣ D := (largest (by omega : 0 < n-p)).2 m
  rw [← exact_dvd]
  have p2 := hp.two_le
  constructor
  · rintro ⟨hm,_,eq⟩
    have lt : p < m^2 := eq ▸ Nat.mod_lt n (show 0 < m^2 by positivity)
    exact ⟨(Nat.modEq_iff_dvd' hn.le).mp ((Nat.mod_eq_of_lt lt).trans eq.symm),lt⟩
  · rintro ⟨dvd,lt⟩
    have h := Nat.le_of_dvd (show 0 < n-p by omega) dvd
    have mme : p % (m^2) = n % (m^2) := (Nat.modEq_iff_dvd' hn.le).mpr dvd
    rw [Nat.mod_eq_of_lt lt] at mme
    have hm : 1 < m := by by_contra! small; nlinarith [Nat.pow_le_pow_left small 2]
    exact ⟨hm,by rw [← sq];omega,mme.symm⟩

theorem witness_exists {p n : ℕ} (hp : p.Prime) (hn : p < n) :
    let D := ((n-p).factorization.mapRange (fun e => e/2) rfl).prod (· ^ ·)
    (∃ m : ℕ, 1 < m ∧ m*m < n ∧ n % (m^2) = p) ↔ p < D^2 := by
  intro D
  constructor
  · rintro ⟨m,w⟩
    obtain ⟨div,lt⟩ := (witnesses hp hn m).mp w
    exact lt.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd
      (largest (by omega : 0 < n-p)).1 div) 2)
  · exact fun h => ⟨D,(witnesses hp hn D).mpr ⟨dvd_refl D,h⟩⟩

/-- The two smallest possible prime shifts need no search at all. -/
lemma tiny_shift {p n : ℕ} (hp : p.Prime) (hn : p < n) (hsmall : p < 4) :
    (∃ m : ℕ, 1 < m ∧ m*m < n ∧ n % (m^2) = p) ↔ ¬ Squarefree (n-p) := by
  constructor
  · rintro ⟨m,h1,h2,h3⟩ sf
    have h := ((largest (by omega : 0 < n-p)).2 m).mpr
      (((witnesses hp hn m).mp ⟨h1,h2,h3⟩).1)
    have u := sf m (by simpa only [sq] using h)
    exact h1.ne' (Nat.isUnit_iff.mp u)
  · intro h
    by_contra none
    apply h
    intro m hd
    have hm := Nat.pos_of_dvd_of_pos hd (by omega : 0 < n-p)
    by_cases one : m = 1
    · simpa only [Nat.isUnit_iff] using one
    · have div := ((largest (by omega : 0 < n-p)).2 m).mp (by simpa only [sq] using hd)
      have m2 : 2 ≤ m := by by_contra! t; interval_cases m <;> omega
      have lt : p < m^2 := by nlinarith
      exact (none ⟨m,(witnesses hp hn m).mpr ⟨div,lt⟩⟩).elim



/-- Remaining problem, with no quantifier over square moduli.
Primes 2 and 3 have already been tested via squarefreeness. -/
def H2 : Prop :=
  ∀ n : ℕ, 33554432 < n → Squarefree (n-2) → Squarefree (n-3) →
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ 2*p < n ∧
      p < (((n-p).factorization.mapRange (fun e => e/2) rfl).prod (· ^ ·))^2

theorem main : H1 → H2 → OMA.R_oeis_a329203_R1_H1_R1.H2 := by
  intro finite large n hlo data
  obtain ⟨_,avoid⟩ := data
  by_cases bound : n ≤ 33554432
  · have := finite n hlo bound avoid
    omega
  have forbid (p : ℕ) (hp : p.Prime) :
      ¬∃ m : ℕ, 1 < m ∧ m*m < n ∧ n % (m^2) = p := by
    rintro ⟨m,hm,lt,rfl⟩
    exact avoid m hm lt hp
  have s2 : Squarefree (n-2) := by
    by_contra bad
    exact forbid 2 Nat.prime_two
      ((tiny_shift Nat.prime_two (by omega : 2 < n) (by decide)).mpr bad)
  have s3 : Squarefree (n-3) := by
    by_contra bad
    exact forbid 3 Nat.prime_three
      ((tiny_shift Nat.prime_three (by omega : 3 < n) (by decide)).mpr bad)
  obtain ⟨p,hp,_,small,good⟩ := large n (by omega) s2 s3
  exact (forbid p hp ((witness_exists hp (by omega : p < n)).mpr good)).elim

/-- Conversely every solution to the parent step entails the prime-shift test. -/
theorem exact_reduction : OMA.R_oeis_a329203_R1_H1_R1.H2 ↔ H2 := by
  refine ⟨?_,main checked_interval⟩
  intro full n hn s2 s3
  have existsWitness : ∃ m : ℕ, 1 < m ∧ m*m < n ∧ (n % (m^2)).Prime := by
    by_contra! no
    have small := full n (by omega) ⟨by omega,no⟩
    omega
  obtain ⟨m,hm,lt,hp⟩ := existsWitness
  let p := n % (m^2)
  have ps : p < m^2 := Nat.mod_lt _ (by positivity)
  have pn : p < n := ps.trans (by simpa only [sq] using lt)
  have w : ∃ d : ℕ, 1 < d ∧ d*d < n ∧ n % (d^2) = p := ⟨m,hm,lt,rfl⟩
  have pl : 5 ≤ p := by
    have p2 : 2 ≤ p := hp.two_le
    have np4 : p ≠ 4 := fun eq => (show ¬Nat.Prime 4 by decide) (eq ▸ (show p.Prime from hp))
    by_contra! lo
    have bad := (tiny_shift (show p.Prime from hp) pn (by omega)).mp w
    rcases show p = 2 ∨ p = 3 by omega with h | h
    · rw [h] at bad
      exact bad s2
    · rw [h] at bad
      exact bad s3
  have dv : m^2 ∣ n-p := ((largest (by omega : 0 < n-p)).2 m).mpr
    (((witnesses (show p.Prime from hp) pn m).mp ⟨hm,lt,rfl⟩).1)
  have le := Nat.le_of_dvd (by omega : 0 < n-p) dv
  exact ⟨p,hp,pl,by omega,(witness_exists (show p.Prime from hp) pn).mp w⟩

end OMA.R_oeis_a329203_R1_H1_R1_H2_R2
