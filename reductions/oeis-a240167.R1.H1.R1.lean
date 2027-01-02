import OMAReductions.R_oeis_a240167_R1

-- Reduction oeis-a240167.R1.H1.R1 of step oeis-a240167.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a240167_R1_H1_R1
open OMA.S_oeis_a240167
open Finset

/-- Count shifts surviving trial division at both ends through the cube root. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 100 < n →
    let X := 10^n
    let S := (Ico (10^(n-1)) (X-4)).filter fun x =>
      ∀ d ∈ Icc 2 X, d^3 ≤ X → ¬d ∣ x ∧ ¬d ∣ x+4
    3*X ≤ 5*n^2*S.card

/-- Bound the sum of the two progression counts for medium divisors. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 100 < n →
    let X := 10^n
    let S := (Ico (10^(n-1)) (X-4)).filter fun x =>
      ∀ d ∈ Icc 2 X, d^3 ≤ X → ¬d ∣ x ∧ ¬d ∣ x+4
    let D := (Icc 2 X).filter fun d => X < d^3 ∧ d^2 ≤ X
    let I := ∑ d ∈ D, ((S.filter fun x => d ∣ x ∧ d^2 ≤ x).card +
                        (S.filter fun x => d ∣ x+4 ∧ d^2 ≤ x+4).card)
    20*n^2*I ≤ 11*X

/-- A factorization into three nonunits would force the cube of the least
prime factor to be small. Hence a divisor up to the square root is unique. -/
private lemma unique_factor (x d : ℕ) (hx : 2 ≤ x) (hd : 2 ≤ d)
    (dvd : d ∣ x) (sq : d^2 ≤ x) (rough : x < x.minFac^3) : d = x.minFac := by
  let m := x.minFac
  have hm : m.Prime := Nat.minFac_prime (by omega)
  have md : m ≤ d := Nat.minFac_le_of_dvd hd dvd
  obtain ⟨c,hc⟩ := dvd
  have dc : d ≤ c := Nat.le_of_mul_le_mul_left (by rw [← hc, ← pow_two]; exact sq) (by omega)
  by_contra ne
  have big (a b : ℕ) (ha : m < a) (hb : m ≤ b) (hab : x = a*b) (hma : m ∣ a) :
      False := by
    obtain ⟨l,hl⟩ := hma
    have hl2 : 2 ≤ l := by
      by_contra! h
      interval_cases l <;> simp at hl <;> omega
    have lm : m ≤ l := Nat.minFac_le_of_dvd hl2 (by rw [hab,hl]; exact dvd_mul_of_dvd_left (dvd_mul_left l m) b)
    exact rough.not_ge (calc
      m^3 = m*m*m := by ring
      _ ≤ m*l*b := Nat.mul_le_mul (Nat.mul_le_mul_left _ lm) hb
      _ = x := by rw [← hl, ← hab])
  have ml : m < d := lt_of_le_of_ne md (Ne.symm ne)
  rcases hm.dvd_or_dvd (show m ∣ d*c by rw [← hc]; exact Nat.minFac_dvd x) with h|h
  · exact big d c ml (md.trans dc) hc h
  · exact big c d (ml.trans_le dc) md (hc.trans (mul_comm d c)) h

/-- On a surviving endpoint, the medium progression sum detects compositeness
exactly, including when the endpoint is a square. -/
lemma medium (x X : ℕ) (hx : 2 ≤ x) (hX : x < X)
    (hr : ∀ d ∈ Icc 2 X, d^3 ≤ X → ¬d ∣ x) :
    (∑ d ∈ (Icc 2 X).filter (fun d => X < d^3 ∧ d^2 ≤ X),
      if d ∣ x ∧ d^2 ≤ x then 1 else 0) = if x.Prime then (0 : ℕ) else 1 := by
  rw [← card_filter]
  by_cases hp : x.Prime
  · rw [if_pos hp, card_eq_zero, eq_empty_iff_forall_notMem]
    intro d hd
    obtain ⟨hd,hdx,hs⟩ := mem_filter.mp hd
    have h2 := (mem_Icc.mp (mem_filter.mp hd).1).1
    rcases hp.eq_one_or_self_of_dvd d hdx with h|rfl
    · omega
    · nlinarith
  rw [if_neg hp, card_eq_one]
  have hd := Nat.minFac_dvd x
  have hm := (Nat.minFac_prime (n := x) (by omega)).two_le
  have hmX := (Nat.le_of_dvd (by omega) hd).trans hX.le
  have gt : X < x.minFac^3 := lt_of_not_ge fun h => hr _ (mem_Icc.mpr ⟨hm,hmX⟩) h hd
  have sq := Nat.minFac_sq_le_self (by omega) hp
  refine ⟨x.minFac, ?_⟩
  ext d
  rw [mem_singleton]
  constructor
  · intro hd'
    obtain ⟨h,hdx,hs⟩ := mem_filter.mp hd'
    exact unique_factor x d hx (mem_Icc.mp (mem_filter.mp h).1).1 hdx hs (hX.trans gt)
  · rintro rfl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,hmX⟩, gt, sq.trans hX.le⟩, hd, sq⟩

/-- Exact count including the correction for two composite endpoints. -/
lemma sieve_identity (X : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, 2 ≤ x ∧ x+4 < X ∧
      ∀ d ∈ Icc 2 X, d^3 ≤ X → ¬d ∣ x ∧ ¬d ∣ x+4) :
    let D := (Icc 2 X).filter fun d => X < d^3 ∧ d^2 ≤ X
    let I := ∑ d ∈ D, ((S.filter fun x => d ∣ x ∧ d^2 ≤ x).card +
                        (S.filter fun x => d ∣ x+4 ∧ d^2 ≤ x+4).card)
    (S.filter fun x => x.Prime ∧ (x+4).Prime).card + I =
      S.card + (S.filter fun x => ¬x.Prime ∧ ¬(x+4).Prime).card := by
  intro D I
  unfold I
  simp only [card_filter]
  have count : S.card = ∑ _x ∈ S, (1 : ℕ) := by simp
  simp_rw [← sum_add_distrib]
  rw [sum_comm, count, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨h2,hX,h⟩ := hs x hx
  rw [sum_add_distrib, medium x X h2 (by omega) (fun d hd hh => (h d hd hh).1),
    medium (x+4) X (by omega) hX (fun d hd hh => (h d hd hh).2)]
  by_cases hp : x.Prime <;> by_cases hq : (x+4).Prime <;> simp [hp,hq]

/-- Quantitative tail bound. The overlap can be discarded without
losing the lower bound of one twentieth on the normalized count. -/
theorem tail_count (h1 : H1) (h2 : H2) (n : ℕ) (he : n % 2 = 0) (hn : 100 < n) :
    let X := 10^n
    let S := (Ico (10^(n-1)) (X-4)).filter fun x =>
      ∀ d ∈ Icc 2 X, d^3 ≤ X → ¬d ∣ x ∧ ¬d ∣ x+4
    X ≤ 20*n^2*(S.filter fun x => x.Prime ∧ (x+4).Prime).card := by
  intro X S
  have low := h1 n he hn
  have high := h2 n he hn
  have bounds : ∀ x ∈ S, 2 ≤ x ∧ x+4 < X ∧
      ∀ d ∈ Icc 2 X, d^3 ≤ X → ¬d ∣ x ∧ ¬d ∣ x+4 := by
    intro x hx
    obtain ⟨h,r⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    have hx' : 10^1 ≤ x := (Nat.pow_le_pow_right (by decide) (show 1 ≤ n-1 by omega)).trans hl
    exact ⟨by omega, by omega, r⟩
  have eq := sieve_identity X S bounds
  dsimp only at low high eq
  have major := Nat.mul_le_mul_left (20*n^2) (le_of_eq eq.symm)
  rw [mul_add, mul_add (20*n^2)] at major
  change 3*X ≤ 5*n^2*S.card at low
  have hmul : 20*n^2*S.card = 4*(5*n^2*S.card) := by ring
  rw [hmul] at major
  dsimp only [S, X] at major low ⊢
  omega

/- Witnesses for even lengths through 100. For lengths through 12 we use
Abhiram R Devesh's https://oeis.org/A240167/b240167.txt. For larger lengths
search for Q = 3*t*2^b+1 with Q, P = 4*Q-3 and P+4 prime. This makes all
three predecessor factorizations accessible. No minimality is needed.
Lucas tests below check all three primalities from these factorizations. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378388
-- Credit: @kumagi
theorem power_correct (m a k e : ℕ) (he : e < 2^k) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at he; omega
    have tail := ih (e/2) half
    by_cases parity : e%2 = 0
    · have de : e/2*2=e := by omega
      simp only [parity, if_true, mul_one, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, de]
    · have de : e/2*2+1=e := by omega
      simp only [parity, if_false, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, ← pow_succ, de]


private lemma certify {p : ℕ} (a k : ℕ) (fs : List (ℕ × ℕ))
    (hp : ∀ f ∈ fs, Nat.Prime f.1)
    (test :
      let run := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % p) k
      (fs.map (fun f => f.1 ^ f.2)).prod = p-1 ∧ p < 2^k ∧
      run (p-1) = 1 ∧
      (fs.all fun f => decide (run ((p-1)/f.1) % p ≠ 1 % p)) = true) :
    Nat.Prime p := by
  dsimp only at test
  obtain ⟨hprod,hk,hpow,hne⟩ := test
  apply lucas_primality p (a : ZMod p)
  · rw [← power_correct p a k _ (by omega : p-1 < 2^k),hpow,Nat.cast_one]
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v,hv,hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp (hq.dvd_of_dvd_pow hd)
  rw [eq,← power_correct p a k _ ((Nat.div_le_self (p-1) f.1).trans_lt (by omega))]
  intro h
  rw [← Nat.cast_one (R := ZMod p)] at h
  exact of_decide_eq_true (List.all_eq_true.mp hne f hf) ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)

private lemma consP {q e : ℕ} {fs : List (ℕ × ℕ)}
    (h : Nat.Prime q) (hs : ∀ f ∈ fs, Nat.Prime f.1) :
    ∀ f ∈ (q,e)::fs, Nat.Prime f.1 := by
  simp only [List.forall_mem_cons]
  exact ⟨h,hs⟩

private lemma nilP : ∀ f ∈ ([] : List (ℕ × ℕ)), Nat.Prime f.1 := by simp

private lemma pr0 : Nat.Prime 2 := by norm_num
private lemma pr1 : Nat.Prime 3 := by norm_num
private lemma pr2 : Nat.Prime 5 := by norm_num
private lemma pr3 : Nat.Prime 7 := by norm_num
private lemma pr4 : Nat.Prime 11 := by norm_num
private lemma pr5 : Nat.Prime 13 := by norm_num
private lemma pr6 : Nat.Prime 17 := by norm_num
private lemma pr7 : Nat.Prime 19 := by norm_num
private lemma pr8 : Nat.Prime 23 := by norm_num
private lemma pr9 : Nat.Prime 29 := by norm_num
private lemma pr10 : Nat.Prime 31 := by norm_num
private lemma pr11 : Nat.Prime 37 := by norm_num
private lemma pr12 : Nat.Prime 41 := by norm_num
private lemma pr13 : Nat.Prime 43 := by norm_num
private lemma pr14 : Nat.Prime 47 := by norm_num
private lemma pr15 : Nat.Prime 53 := by norm_num
private lemma pr16 : Nat.Prime 59 := by norm_num
private lemma pr17 : Nat.Prime 61 := by norm_num
private lemma pr18 : Nat.Prime 71 := by norm_num
private lemma pr19 : Nat.Prime 79 := by norm_num
private lemma pr20 : Nat.Prime 97 := by norm_num
private lemma pr21 : Nat.Prime 101 := by norm_num
private lemma pr22 : Nat.Prime 103 := by norm_num
private lemma pr23 : Nat.Prime 107 := by norm_num
private lemma pr24 : Nat.Prime 113 := by norm_num
private lemma pr25 : Nat.Prime 131 := by norm_num
private lemma pr26 : Nat.Prime 137 := by norm_num
private lemma pr27 : Nat.Prime 149 := by norm_num
private lemma pr28 : Nat.Prime 151 := by norm_num
private lemma pr29 : Nat.Prime 163 := by norm_num
private lemma pr30 : Nat.Prime 167 := by norm_num
private lemma pr31 : Nat.Prime 173 := by norm_num
private lemma pr32 : Nat.Prime 191 := by norm_num
private lemma pr33 : Nat.Prime 197 := by norm_num
private lemma pr34 : Nat.Prime 199 := by norm_num
private lemma pr35 : Nat.Prime 211 := by norm_num
private lemma pr36 : Nat.Prime 223 := by norm_num
private lemma pr37 : Nat.Prime 233 := by norm_num
private lemma pr38 : Nat.Prime 239 := by norm_num
private lemma pr39 : Nat.Prime 251 := by norm_num
private lemma pr40 : Nat.Prime 257 := by norm_num
private lemma pr41 : Nat.Prime 277 := by norm_num
private lemma pr42 : Nat.Prime 311 := by norm_num
private lemma pr43 : Nat.Prime 349 := by norm_num
private lemma pr44 : Nat.Prime 359 := by norm_num
private lemma pr45 : Nat.Prime 373 := by norm_num
private lemma pr46 : Nat.Prime 383 := by norm_num
private lemma pr47 : Nat.Prime 401 := by norm_num
private lemma pr48 : Nat.Prime 409 := by norm_num
private lemma pr49 : Nat.Prime 443 := by norm_num
private lemma pr50 : Nat.Prime 463 := by norm_num
private lemma pr51 : Nat.Prime 509 := by norm_num
private lemma pr52 : Nat.Prime 599 := by norm_num
private lemma pr53 : Nat.Prime 653 := by norm_num
private lemma pr54 : Nat.Prime 877 := by norm_num
private lemma pr55 : Nat.Prime 947 := by norm_num
private lemma pr56 : Nat.Prime 1009 := by norm_num
private lemma pr57 : Nat.Prime 1013 := by norm_num
private lemma pr58 : Nat.Prime 1039 := by norm_num
private lemma pr59 : Nat.Prime 1093 := by norm_num
private lemma pr60 : Nat.Prime 1103 := by norm_num
private lemma pr61 : Nat.Prime 1117 := by norm_num
private lemma pr62 : Nat.Prime 1181 := by norm_num
private lemma pr63 : Nat.Prime 1217 :=
  certify 3 11 [(2,6),(19,1)] (consP pr0 (consP pr7 nilP)) (by decide +kernel)
private lemma pr64 : Nat.Prime 1321 :=
  certify 13 11 [(2,3),(3,1),(5,1),(11,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr4 nilP)))) (by decide +kernel)
private lemma pr65 : Nat.Prime 1583 :=
  certify 5 11 [(2,1),(7,1),(113,1)] (consP pr0 (consP pr3 (consP pr24 nilP))) (by decide +kernel)
private lemma pr66 : Nat.Prime 1709 :=
  certify 3 11 [(2,2),(7,1),(61,1)] (consP pr0 (consP pr3 (consP pr17 nilP))) (by decide +kernel)
private lemma pr67 : Nat.Prime 2003 :=
  certify 5 11 [(2,1),(7,1),(11,1),(13,1)] (consP pr0 (consP pr3 (consP pr4 (consP pr5 nilP)))) (by decide +kernel)
private lemma pr68 : Nat.Prime 2017 :=
  certify 5 11 [(2,5),(3,2),(7,1)] (consP pr0 (consP pr1 (consP pr3 nilP))) (by decide +kernel)
private lemma pr69 : Nat.Prime 2239 :=
  certify 3 12 [(2,1),(3,1),(373,1)] (consP pr0 (consP pr1 (consP pr45 nilP))) (by decide +kernel)
private lemma pr70 : Nat.Prime 2339 :=
  certify 2 12 [(2,1),(7,1),(167,1)] (consP pr0 (consP pr3 (consP pr30 nilP))) (by decide +kernel)
private lemma pr71 : Nat.Prime 2621 :=
  certify 2 12 [(2,2),(5,1),(131,1)] (consP pr0 (consP pr2 (consP pr25 nilP))) (by decide +kernel)
private lemma pr72 : Nat.Prime 3911 :=
  certify 13 12 [(2,1),(5,1),(17,1),(23,1)] (consP pr0 (consP pr2 (consP pr6 (consP pr8 nilP)))) (by decide +kernel)
private lemma pr73 : Nat.Prime 4007 :=
  certify 5 12 [(2,1),(2003,1)] (consP pr0 (consP pr67 nilP)) (by decide +kernel)
private lemma pr74 : Nat.Prime 4583 :=
  certify 5 13 [(2,1),(29,1),(79,1)] (consP pr0 (consP pr9 (consP pr19 nilP))) (by decide +kernel)
private lemma pr75 : Nat.Prime 5279 :=
  certify 7 13 [(2,1),(7,1),(13,1),(29,1)] (consP pr0 (consP pr3 (consP pr5 (consP pr9 nilP)))) (by decide +kernel)
private lemma pr76 : Nat.Prime 5573 :=
  certify 2 13 [(2,2),(7,1),(199,1)] (consP pr0 (consP pr3 (consP pr34 nilP))) (by decide +kernel)
private lemma pr77 : Nat.Prime 5741 :=
  certify 2 13 [(2,2),(5,1),(7,1),(41,1)] (consP pr0 (consP pr2 (consP pr3 (consP pr12 nilP)))) (by decide +kernel)
private lemma pr78 : Nat.Prime 6221 :=
  certify 3 13 [(2,2),(5,1),(311,1)] (consP pr0 (consP pr2 (consP pr42 nilP))) (by decide +kernel)
private lemma pr79 : Nat.Prime 6619 :=
  certify 2 13 [(2,1),(3,1),(1103,1)] (consP pr0 (consP pr1 (consP pr60 nilP))) (by decide +kernel)
private lemma pr80 : Nat.Prime 7823 :=
  certify 5 13 [(2,1),(3911,1)] (consP pr0 (consP pr72 nilP)) (by decide +kernel)
private lemma pr81 : Nat.Prime 8893 :=
  certify 5 14 [(2,2),(3,2),(13,1),(19,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr7 nilP)))) (by decide +kernel)
private lemma pr82 : Nat.Prime 10133 :=
  certify 2 14 [(2,2),(17,1),(149,1)] (consP pr0 (consP pr6 (consP pr27 nilP))) (by decide +kernel)
private lemma pr83 : Nat.Prime 14173 :=
  certify 2 14 [(2,2),(3,1),(1181,1)] (consP pr0 (consP pr1 (consP pr62 nilP))) (by decide +kernel)
private lemma pr84 : Nat.Prime 17569 :=
  certify 11 15 [(2,5),(3,2),(61,1)] (consP pr0 (consP pr1 (consP pr17 nilP))) (by decide +kernel)
private lemma pr85 : Nat.Prime 19447 :=
  certify 3 15 [(2,1),(3,1),(7,1),(463,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr50 nilP)))) (by decide +kernel)
private lemma pr86 : Nat.Prime 30319 :=
  certify 3 15 [(2,1),(3,1),(31,1),(163,1)] (consP pr0 (consP pr1 (consP pr10 (consP pr29 nilP)))) (by decide +kernel)
private lemma pr87 : Nat.Prime 30341 :=
  certify 2 15 [(2,2),(5,1),(37,1),(41,1)] (consP pr0 (consP pr2 (consP pr11 (consP pr12 nilP)))) (by decide +kernel)
private lemma pr88 : Nat.Prime 35573 :=
  certify 2 16 [(2,2),(8893,1)] (consP pr0 (consP pr81 nilP)) (by decide +kernel)
private lemma pr89 : Nat.Prime 37139 :=
  certify 2 16 [(2,1),(31,1),(599,1)] (consP pr0 (consP pr10 (consP pr52 nilP))) (by decide +kernel)
private lemma pr90 : Nat.Prime 42979 :=
  certify 3 16 [(2,1),(3,1),(13,1),(19,1),(29,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr7 (consP pr9 nilP))))) (by decide +kernel)
private lemma pr91 : Nat.Prime 53549 :=
  certify 2 16 [(2,2),(11,1),(1217,1)] (consP pr0 (consP pr4 (consP pr63 nilP))) (by decide +kernel)
private lemma pr92 : Nat.Prime 53551 :=
  certify 3 16 [(2,1),(3,2),(5,2),(7,1),(17,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr3 (consP pr6 nilP))))) (by decide +kernel)
private lemma pr93 : Nat.Prime 66173 :=
  certify 2 17 [(2,2),(71,1),(233,1)] (consP pr0 (consP pr18 (consP pr37 nilP))) (by decide +kernel)
private lemma pr94 : Nat.Prime 66191 :=
  certify 11 17 [(2,1),(5,1),(6619,1)] (consP pr0 (consP pr2 (consP pr79 nilP))) (by decide +kernel)
private lemma pr95 : Nat.Prime 73907 :=
  certify 2 17 [(2,1),(7,1),(5279,1)] (consP pr0 (consP pr3 (consP pr75 nilP))) (by decide +kernel)
private lemma pr96 : Nat.Prime 86501 :=
  certify 2 17 [(2,2),(5,3),(173,1)] (consP pr0 (consP pr2 (consP pr31 nilP))) (by decide +kernel)
private lemma pr97 : Nat.Prime 93139 :=
  certify 2 17 [(2,1),(3,1),(19,2),(43,1)] (consP pr0 (consP pr1 (consP pr7 (consP pr13 nilP)))) (by decide +kernel)
private lemma pr98 : Nat.Prime 100189 :=
  certify 2 17 [(2,2),(3,2),(11,2),(23,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr8 nilP)))) (by decide +kernel)
private lemma pr99 : Nat.Prime 100193 :=
  certify 3 17 [(2,5),(31,1),(101,1)] (consP pr0 (consP pr10 (consP pr21 nilP))) (by decide +kernel)
private lemma pr100 : Nat.Prime 124121 :=
  certify 3 17 [(2,3),(5,1),(29,1),(107,1)] (consP pr0 (consP pr2 (consP pr9 (consP pr23 nilP)))) (by decide +kernel)
private lemma pr101 : Nat.Prime 132383 :=
  certify 5 18 [(2,1),(66191,1)] (consP pr0 (consP pr94 nilP)) (by decide +kernel)
private lemma pr102 : Nat.Prime 135271 :=
  certify 11 18 [(2,1),(3,4),(5,1),(167,1)] (consP pr0 (consP pr1 (consP pr2 (consP pr30 nilP)))) (by decide +kernel)
private lemma pr103 : Nat.Prime 138977 :=
  certify 3 18 [(2,5),(43,1),(101,1)] (consP pr0 (consP pr13 (consP pr21 nilP))) (by decide +kernel)
private lemma pr104 : Nat.Prime 156257 :=
  certify 3 18 [(2,5),(19,1),(257,1)] (consP pr0 (consP pr7 (consP pr40 nilP))) (by decide +kernel)
private lemma pr105 : Nat.Prime 171917 :=
  certify 2 18 [(2,2),(42979,1)] (consP pr0 (consP pr90 nilP)) (by decide +kernel)
private lemma pr106 : Nat.Prime 246569 :=
  certify 3 18 [(2,3),(7,2),(17,1),(37,1)] (consP pr0 (consP pr3 (consP pr6 (consP pr11 nilP)))) (by decide +kernel)
private lemma pr107 : Nat.Prime 286751 :=
  certify 11 19 [(2,1),(5,3),(31,1),(37,1)] (consP pr0 (consP pr2 (consP pr10 (consP pr11 nilP)))) (by decide +kernel)
private lemma pr108 : Nat.Prime 516319 :=
  certify 3 19 [(2,1),(3,1),(11,1),(7823,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr80 nilP)))) (by decide +kernel)
private lemma pr109 : Nat.Prime 811627 :=
  certify 2 20 [(2,1),(3,1),(135271,1)] (consP pr0 (consP pr1 (consP pr102 nilP))) (by decide +kernel)
private lemma pr110 : Nat.Prime 821173 :=
  certify 5 20 [(2,2),(3,1),(11,1),(6221,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr78 nilP)))) (by decide +kernel)
private lemma pr111 : Nat.Prime 913589 :=
  certify 2 20 [(2,2),(13,1),(17569,1)] (consP pr0 (consP pr5 (consP pr84 nilP))) (by decide +kernel)
private lemma pr112 : Nat.Prime 1244609 :=
  certify 3 21 [(2,6),(19447,1)] (consP pr0 (consP pr85 nilP)) (by decide +kernel)
private lemma pr113 : Nat.Prime 1250057 :=
  certify 3 21 [(2,3),(156257,1)] (consP pr0 (consP pr104 nilP)) (by decide +kernel)
private lemma pr114 : Nat.Prime 1346693 :=
  certify 2 21 [(2,2),(197,1),(1709,1)] (consP pr0 (consP pr33 (consP pr66 nilP))) (by decide +kernel)
private lemma pr115 : Nat.Prime 1408079 :=
  certify 7 21 [(2,1),(7,1),(43,1),(2339,1)] (consP pr0 (consP pr3 (consP pr13 (consP pr70 nilP)))) (by decide +kernel)
private lemma pr116 : Nat.Prime 1827179 :=
  certify 2 21 [(2,1),(913589,1)] (consP pr0 (consP pr111 nilP)) (by decide +kernel)
private lemma pr117 : Nat.Prime 10000453 :=
  certify 5 24 [(2,2),(3,1),(7,1),(11,1),(79,1),(137,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr4 (consP pr19 (consP pr26 nilP)))))) (by decide +kernel)
private lemma pr118 : Nat.Prime 10000457 :=
  certify 3 24 [(2,3),(1250057,1)] (consP pr0 (consP pr113 nilP)) (by decide +kernel)
private lemma pr119 : Nat.Prime 1000000093 :=
  certify 14 30 [(2,2),(3,1),(7,1),(13,1),(409,1),(2239,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr5 (consP pr48 (consP pr69 nilP)))))) (by decide +kernel)
private lemma pr120 : Nat.Prime 1000000097 :=
  certify 3 30 [(2,5),(19,1),(1039,1),(1583,1)] (consP pr0 (consP pr7 (consP pr58 (consP pr65 nilP)))) (by decide +kernel)
private lemma pr121 : Nat.Prime 8333333339 :=
  certify 6 33 [(2,1),(11,1),(29,1),(151,1),(86501,1)] (consP pr0 (consP pr4 (consP pr9 (consP pr28 (consP pr96 nilP))))) (by decide +kernel)
private lemma pr122 : Nat.Prime 100000000069 :=
  certify 6 37 [(2,2),(3,1),(8333333339,1)] (consP pr0 (consP pr1 (consP pr121 nilP))) (by decide +kernel)
private lemma pr123 : Nat.Prime 100000000073 :=
  certify 5 37 [(2,3),(7,2),(41,1),(47,1),(132383,1)] (consP pr0 (consP pr3 (consP pr12 (consP pr14 (consP pr101 nilP))))) (by decide +kernel)
private lemma pr124 : Nat.Prime 2508998049793 :=
  certify 5 42 [(2,20),(3,3),(13,1),(17,1),(401,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr6 (consP pr47 nilP))))) (by decide +kernel)
private lemma pr125 : Nat.Prime 10035992199169 :=
  certify 7 44 [(2,22),(3,3),(13,1),(17,1),(401,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr6 (consP pr47 nilP))))) (by decide +kernel)
private lemma pr126 : Nat.Prime 10035992199173 :=
  certify 2 44 [(2,2),(2508998049793,1)] (consP pr0 (consP pr124 nilP)) (by decide +kernel)
private lemma pr127 : Nat.Prime 250572888342529 :=
  certify 17 48 [(2,26),(3,1),(1244609,1)] (consP pr0 (consP pr1 (consP pr112 nilP))) (by decide +kernel)
private lemma pr128 : Nat.Prime 1002291553370113 :=
  certify 5 50 [(2,28),(3,1),(1244609,1)] (consP pr0 (consP pr1 (consP pr112 nilP))) (by decide +kernel)
private lemma pr129 : Nat.Prime 1002291553370117 :=
  certify 2 50 [(2,2),(250572888342529,1)] (consP pr0 (consP pr127 nilP)) (by decide +kernel)
private lemma pr130 : Nat.Prime 25002069781905409 :=
  certify 11 55 [(2,38),(3,1),(30319,1)] (consP pr0 (consP pr1 (consP pr86 nilP))) (by decide +kernel)
private lemma pr131 : Nat.Prime 100008279127621633 :=
  certify 5 57 [(2,40),(3,1),(30319,1)] (consP pr0 (consP pr1 (consP pr86 nilP))) (by decide +kernel)
private lemma pr132 : Nat.Prime 100008279127621637 :=
  certify 2 57 [(2,2),(25002069781905409,1)] (consP pr0 (consP pr130 nilP)) (by decide +kernel)
private lemma pr133 : Nat.Prime 2543150603836588033 :=
  certify 10 62 [(2,41),(3,3),(7,1),(29,1),(211,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr9 (consP pr35 nilP))))) (by decide +kernel)
private lemma pr134 : Nat.Prime 10172602415346352129 :=
  certify 23 64 [(2,43),(3,3),(7,1),(29,1),(211,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr9 (consP pr35 nilP))))) (by decide +kernel)
private lemma pr135 : Nat.Prime 10172602415346352133 :=
  certify 2 64 [(2,2),(2543150603836588033,1)] (consP pr0 (consP pr133 nilP)) (by decide +kernel)
private lemma pr136 : Nat.Prime 250279316148046528513 :=
  certify 10 68 [(2,46),(3,3),(13,1),(10133,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr82 nilP)))) (by decide +kernel)
private lemma pr137 : Nat.Prime 1001117264592186114049 :=
  certify 7 70 [(2,48),(3,3),(13,1),(10133,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr82 nilP)))) (by decide +kernel)
private lemma pr138 : Nat.Prime 1001117264592186114053 :=
  certify 2 70 [(2,2),(250279316148046528513,1)] (consP pr0 (consP pr136 nilP)) (by decide +kernel)
private lemma pr139 : Nat.Prime 25082176627891400343553 :=
  certify 5 75 [(2,53),(3,2),(277,1),(1117,1)] (consP pr0 (consP pr1 (consP pr41 (consP pr61 nilP)))) (by decide +kernel)
private lemma pr140 : Nat.Prime 100328706511565601374209 :=
  certify 13 77 [(2,55),(3,2),(277,1),(1117,1)] (consP pr0 (consP pr1 (consP pr41 (consP pr61 nilP)))) (by decide +kernel)
private lemma pr141 : Nat.Prime 100328706511565601374213 :=
  certify 2 77 [(2,2),(25082176627891400343553,1)] (consP pr0 (consP pr139 nilP)) (by decide +kernel)
private lemma pr142 : Nat.Prime 2575831861319516163145729 :=
  certify 7 82 [(2,61),(3,2),(124121,1)] (consP pr0 (consP pr1 (consP pr100 nilP))) (by decide +kernel)
private lemma pr143 : Nat.Prime 10303327445278064652582913 :=
  certify 5 84 [(2,63),(3,2),(124121,1)] (consP pr0 (consP pr1 (consP pr100 nilP))) (by decide +kernel)
private lemma pr144 : Nat.Prime 10303327445278064652582917 :=
  certify 2 84 [(2,2),(2575831861319516163145729,1)] (consP pr0 (consP pr142 nilP)) (by decide +kernel)
private lemma pr145 : Nat.Prime 251983114342682833780211713 :=
  certify 5 88 [(2,71),(3,1),(35573,1)] (consP pr0 (consP pr1 (consP pr88 nilP))) (by decide +kernel)
private lemma pr146 : Nat.Prime 1007932457370731335120846849 :=
  certify 11 90 [(2,73),(3,1),(35573,1)] (consP pr0 (consP pr1 (consP pr88 nilP))) (by decide +kernel)
private lemma pr147 : Nat.Prime 1007932457370731335120846853 :=
  certify 2 90 [(2,2),(251983114342682833780211713,1)] (consP pr0 (consP pr145 nilP)) (by decide +kernel)
private lemma pr148 : Nat.Prime 25112543814206404881650024449 :=
  certify 11 95 [(2,74),(3,1),(7,1),(29,1),(37,1),(59,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr9 (consP pr11 (consP pr16 nilP)))))) (by decide +kernel)
private lemma pr149 : Nat.Prime 100450175256825619526600097793 :=
  certify 5 97 [(2,76),(3,1),(7,1),(29,1),(37,1),(59,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr9 (consP pr11 (consP pr16 nilP)))))) (by decide +kernel)
private lemma pr150 : Nat.Prime 100450175256825619526600097797 :=
  certify 2 97 [(2,2),(25112543814206404881650024449,1)] (consP pr0 (consP pr148 nilP)) (by decide +kernel)
private lemma pr151 : Nat.Prime 2535920774939011300445443325953 :=
  certify 5 102 [(2,79),(3,1),(349,1),(4007,1)] (consP pr0 (consP pr1 (consP pr43 (consP pr73 nilP)))) (by decide +kernel)
private lemma pr152 : Nat.Prime 10143683099756045201781773303809 :=
  certify 7 104 [(2,81),(3,1),(349,1),(4007,1)] (consP pr0 (consP pr1 (consP pr43 (consP pr73 nilP)))) (by decide +kernel)
private lemma pr153 : Nat.Prime 10143683099756045201781773303813 :=
  certify 2 104 [(2,2),(2535920774939011300445443325953,1)] (consP pr0 (consP pr151 nilP)) (by decide +kernel)
private lemma pr154 : Nat.Prime 261018651457040511591006987091969 :=
  certify 11 108 [(2,86),(3,2),(7,1),(53549,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr91 nilP)))) (by decide +kernel)
private lemma pr155 : Nat.Prime 1044074605828162046364027948367873 :=
  certify 5 110 [(2,88),(3,2),(7,1),(53549,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr91 nilP)))) (by decide +kernel)
private lemma pr156 : Nat.Prime 1044074605828162046364027948367877 :=
  certify 2 110 [(2,2),(261018651457040511591006987091969,1)] (consP pr0 (consP pr154 nilP)) (by decide +kernel)
private lemma pr157 : Nat.Prime 26897921559511485480839374367096833 :=
  certify 5 115 [(2,95),(3,1),(239,1),(947,1)] (consP pr0 (consP pr1 (consP pr38 (consP pr55 nilP)))) (by decide +kernel)
private lemma pr158 : Nat.Prime 107591686238045941923357497468387329 :=
  certify 7 117 [(2,97),(3,1),(239,1),(947,1)] (consP pr0 (consP pr1 (consP pr38 (consP pr55 nilP)))) (by decide +kernel)
private lemma pr159 : Nat.Prime 107591686238045941923357497468387333 :=
  certify 2 117 [(2,2),(26897921559511485480839374367096833,1)] (consP pr0 (consP pr157 nilP)) (by decide +kernel)
private lemma pr160 : Nat.Prime 2560704284659732406084699594636132353 :=
  certify 5 121 [(2,99),(3,1),(1346693,1)] (consP pr0 (consP pr1 (consP pr114 nilP))) (by decide +kernel)
private lemma pr161 : Nat.Prime 10242817138638929624338798378544529409 :=
  certify 7 123 [(2,101),(3,1),(1346693,1)] (consP pr0 (consP pr1 (consP pr114 nilP))) (by decide +kernel)
private lemma pr162 : Nat.Prime 10242817138638929624338798378544529413 :=
  certify 2 123 [(2,2),(2560704284659732406084699594636132353,1)] (consP pr0 (consP pr160 nilP)) (by decide +kernel)
private lemma pr163 : Nat.Prime 273798169703298165340627737707305500673 :=
  certify 5 128 [(2,106),(3,1),(17,1),(66173,1)] (consP pr0 (consP pr1 (consP pr6 (consP pr93 nilP)))) (by decide +kernel)
private lemma pr164 : Nat.Prime 1095192678813192661362510950829222002689 :=
  certify 14 130 [(2,108),(3,1),(17,1),(66173,1)] (consP pr0 (consP pr1 (consP pr6 (consP pr93 nilP)))) (by decide +kernel)
private lemma pr165 : Nat.Prime 1095192678813192661362510950829222002693 :=
  certify 2 130 [(2,2),(273798169703298165340627737707305500673,1)] (consP pr0 (consP pr163 nilP)) (by decide +kernel)
private lemma pr166 : Nat.Prime 25582643929281720049219639572927923355649 :=
  certify 13 135 [(2,113),(3,1),(821173,1)] (consP pr0 (consP pr1 (consP pr110 nilP))) (by decide +kernel)
private lemma pr167 : Nat.Prime 102330575717126880196878558291711693422593 :=
  certify 7 137 [(2,115),(3,1),(821173,1)] (consP pr0 (consP pr1 (consP pr110 nilP))) (by decide +kernel)
private lemma pr168 : Nat.Prime 102330575717126880196878558291711693422597 :=
  certify 2 137 [(2,2),(25582643929281720049219639572927923355649,1)] (consP pr0 (consP pr166 nilP)) (by decide +kernel)
private lemma pr169 : Nat.Prime 2625883924147120274800042780452049448337409 :=
  certify 37 141 [(2,119),(3,3),(11,1),(53,1),(251,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr15 (consP pr39 nilP))))) (by decide +kernel)
private lemma pr170 : Nat.Prime 10503535696588481099200171121808197793349633 :=
  certify 5 143 [(2,121),(3,3),(11,1),(53,1),(251,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr15 (consP pr39 nilP))))) (by decide +kernel)
private lemma pr171 : Nat.Prime 10503535696588481099200171121808197793349637 :=
  certify 2 143 [(2,2),(2625883924147120274800042780452049448337409,1)] (consP pr0 (consP pr169 nilP)) (by decide +kernel)
private lemma pr172 : Nat.Prime 250544207034241064928819711927336451977510913 :=
  certify 5 148 [(2,126),(3,3),(19,1),(5741,1)] (consP pr0 (consP pr1 (consP pr7 (consP pr77 nilP)))) (by decide +kernel)
private lemma pr173 : Nat.Prime 1002176828136964259715278847709345807910043649 :=
  certify 11 150 [(2,128),(3,3),(19,1),(5741,1)] (consP pr0 (consP pr1 (consP pr7 (consP pr77 nilP)))) (by decide +kernel)
private lemma pr174 : Nat.Prime 1002176828136964259715278847709345807910043653 :=
  certify 2 150 [(2,2),(250544207034241064928819711927336451977510913,1)] (consP pr0 (consP pr172 nilP)) (by decide +kernel)
private lemma pr175 : Nat.Prime 26513506235226290139397280880578278863302295553 :=
  certify 5 155 [(2,133),(3,1),(811627,1)] (consP pr0 (consP pr1 (consP pr109 nilP))) (by decide +kernel)
private lemma pr176 : Nat.Prime 106054024940905160557589123522313115453209182209 :=
  certify 13 157 [(2,135),(3,1),(811627,1)] (consP pr0 (consP pr1 (consP pr109 nilP))) (by decide +kernel)
private lemma pr177 : Nat.Prime 106054024940905160557589123522313115453209182213 :=
  certify 2 157 [(2,2),(26513506235226290139397280880578278863302295553,1)] (consP pr0 (consP pr175 nilP)) (by decide +kernel)
private lemma pr178 : Nat.Prime 2529556802310429684977040371877799159352229101569 :=
  certify 46 161 [(2,142),(3,2),(11,1),(4583,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr74 nilP)))) (by decide +kernel)
private lemma pr179 : Nat.Prime 10118227209241718739908161487511196637408916406273 :=
  certify 5 163 [(2,144),(3,2),(11,1),(4583,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr74 nilP)))) (by decide +kernel)
private lemma pr180 : Nat.Prime 10118227209241718739908161487511196637408916406277 :=
  certify 2 163 [(2,2),(2529556802310429684977040371877799159352229101569,1)] (consP pr0 (consP pr178 nilP)) (by decide +kernel)
private lemma pr181 : Nat.Prime 268884366601761841097139330071229643163015023951873 :=
  certify 5 168 [(2,147),(3,2),(7,1),(47,1),(509,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr14 (consP pr51 nilP))))) (by decide +kernel)
private lemma pr182 : Nat.Prime 1075537466407047364388557320284918572652060095807489 :=
  certify 23 170 [(2,149),(3,2),(7,1),(47,1),(509,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr14 (consP pr51 nilP))))) (by decide +kernel)
private lemma pr183 : Nat.Prime 1075537466407047364388557320284918572652060095807493 :=
  certify 2 170 [(2,2),(268884366601761841097139330071229643163015023951873,1)] (consP pr0 (consP pr181 nilP)) (by decide +kernel)
private lemma pr184 : Nat.Prime 25337882616682739177711556950485864772358536567980033 :=
  certify 5 175 [(2,153),(3,2),(246569,1)] (consP pr0 (consP pr1 (consP pr106 nilP))) (by decide +kernel)
private lemma pr185 : Nat.Prime 101351530466730956710846227801943459089434146271920129 :=
  certify 13 177 [(2,155),(3,2),(246569,1)] (consP pr0 (consP pr1 (consP pr106 nilP))) (by decide +kernel)
private lemma pr186 : Nat.Prime 101351530466730956710846227801943459089434146271920133 :=
  certify 2 177 [(2,2),(25337882616682739177711556950485864772358536567980033,1)] (consP pr0 (consP pr184 nilP)) (by decide +kernel)
private lemma pr187 : Nat.Prime 2513698049114187826941082098551709249393063929831227393 :=
  certify 5 181 [(2,161),(3,1),(7,1),(31,1),(1321,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr10 (consP pr64 nilP))))) (by decide +kernel)
private lemma pr188 : Nat.Prime 10054792196456751307764328394206836997572255719324909569 :=
  certify 13 183 [(2,163),(3,1),(7,1),(31,1),(1321,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr10 (consP pr64 nilP))))) (by decide +kernel)
private lemma pr189 : Nat.Prime 10054792196456751307764328394206836997572255719324909573 :=
  certify 2 183 [(2,2),(2513698049114187826941082098551709249393063929831227393,1)] (consP pr0 (consP pr187 nilP)) (by decide +kernel)
private lemma pr190 : Nat.Prime 272986711940996786696132073403176202859339089761835941889 :=
  certify 13 188 [(2,166),(3,1),(7,1),(138977,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr103 nilP)))) (by decide +kernel)
private lemma pr191 : Nat.Prime 1091946847763987146784528293612704811437356359047343767553 :=
  certify 5 190 [(2,168),(3,1),(7,1),(138977,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr103 nilP)))) (by decide +kernel)
private lemma pr192 : Nat.Prime 1091946847763987146784528293612704811437356359047343767557 :=
  certify 2 190 [(2,2),(272986711940996786696132073403176202859339089761835941889,1)] (consP pr0 (consP pr190 nilP)) (by decide +kernel)
private lemma pr193 : Nat.Prime 33430300715440781102227101259944380167707565003090604064769 :=
  certify 13 195 [(2,173),(3,1),(11,1),(191,1),(443,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr32 (consP pr49 nilP))))) (by decide +kernel)
private lemma pr194 : Nat.Prime 133721202861763124408908405039777520670830260012362416259073 :=
  certify 7 197 [(2,175),(3,1),(11,1),(191,1),(443,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr32 (consP pr49 nilP))))) (by decide +kernel)
private lemma pr195 : Nat.Prime 133721202861763124408908405039777520670830260012362416259077 :=
  certify 2 197 [(2,2),(33430300715440781102227101259944380167707565003090604064769,1)] (consP pr0 (consP pr193 nilP)) (by decide +kernel)
private lemma pr196 : Nat.Prime 2817309918664803192373247186946098972135609436809451660115969 :=
  certify 14 201 [(2,179),(3,2),(11,1),(37139,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr89 nilP)))) (by decide +kernel)
private lemma pr197 : Nat.Prime 11269239674659212769492988747784395888542437747237806640463873 :=
  certify 13 203 [(2,181),(3,2),(11,1),(37139,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr89 nilP)))) (by decide +kernel)
private lemma pr198 : Nat.Prime 11269239674659212769492988747784395888542437747237806640463877 :=
  certify 2 203 [(2,2),(2817309918664803192373247186946098972135609436809451660115969,1)] (consP pr0 (consP pr196 nilP)) (by decide +kernel)
private lemma pr199 : Nat.Prime 337493474948224892945751834917666541090706223635407442613895169 :=
  certify 11 208 [(2,188),(3,1),(286751,1)] (consP pr0 (consP pr1 (consP pr107 nilP))) (by decide +kernel)
private lemma pr200 : Nat.Prime 1349973899792899571783007339670666164362824894541629770455580673 :=
  certify 5 210 [(2,190),(3,1),(286751,1)] (consP pr0 (consP pr1 (consP pr107 nilP))) (by decide +kernel)
private lemma pr201 : Nat.Prime 1349973899792899571783007339670666164362824894541629770455580677 :=
  certify 2 210 [(2,2),(337493474948224892945751834917666541090706223635407442613895169,1)] (consP pr0 (consP pr199 nilP)) (by decide +kernel)
private lemma pr202 : Nat.Prime 26515965403384626189783403605722483158556965655656419758652260353 :=
  certify 10 215 [(2,192),(3,1),(1408079,1)] (consP pr0 (consP pr1 (consP pr115 nilP))) (by decide +kernel)
private lemma pr203 : Nat.Prime 106063861613538504759133614422889932634227862622625679034609041409 :=
  certify 7 217 [(2,194),(3,1),(1408079,1)] (consP pr0 (consP pr1 (consP pr115 nilP))) (by decide +kernel)
private lemma pr204 : Nat.Prime 106063861613538504759133614422889932634227862622625679034609041413 :=
  certify 2 217 [(2,2),(26515965403384626189783403605722483158556965655656419758652260353,1)] (consP pr0 (consP pr202 nilP)) (by decide +kernel)
private lemma pr205 : Nat.Prime 3741065056167049620276113459297736590635166384837403407476492075009 :=
  certify 19 222 [(2,199),(3,2),(7,1),(73907,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr95 nilP)))) (by decide +kernel)
private lemma pr206 : Nat.Prime 14964260224668198481104453837190946362540665539349613629905968300033 :=
  certify 11 224 [(2,201),(3,2),(7,1),(73907,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr95 nilP)))) (by decide +kernel)
private lemma pr207 : Nat.Prime 14964260224668198481104453837190946362540665539349613629905968300037 :=
  certify 2 224 [(2,2),(3741065056167049620276113459297736590635166384837403407476492075009,1)] (consP pr0 (consP pr205 nilP)) (by decide +kernel)
private lemma pr208 : Nat.Prime 324411017787806106060096904970033832388533253067677065861695350505473 :=
  certify 5 228 [(2,207),(3,1),(13,1),(37,1),(1093,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr11 (consP pr59 nilP))))) (by decide +kernel)
private lemma pr209 : Nat.Prime 1297644071151224424240387619880135329554133012270708263446781402021889 :=
  certify 7 230 [(2,209),(3,1),(13,1),(37,1),(1093,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr11 (consP pr59 nilP))))) (by decide +kernel)
private lemma pr210 : Nat.Prime 1297644071151224424240387619880135329554133012270708263446781402021893 :=
  certify 2 230 [(2,2),(324411017787806106060096904970033832388533253067677065861695350505473,1)] (consP pr0 (consP pr208 nilP)) (by decide +kernel)
private lemma pr211 : Nat.Prime 26007548375427813591940224783785626889559196696342244059155795529433089 :=
  certify 23 234 [(2,212),(3,1),(653,1),(2017,1)] (consP pr0 (consP pr1 (consP pr53 (consP pr68 nilP)))) (by decide +kernel)
private lemma pr212 : Nat.Prime 104030193501711254367760899135142507558236786785368976236623182117732353 :=
  certify 5 236 [(2,214),(3,1),(653,1),(2017,1)] (consP pr0 (consP pr1 (consP pr53 (consP pr68 nilP)))) (by decide +kernel)
private lemma pr213 : Nat.Prime 104030193501711254367760899135142507558236786785368976236623182117732357 :=
  certify 2 236 [(2,2),(26007548375427813591940224783785626889559196696342244059155795529433089,1)] (consP pr0 (consP pr211 nilP)) (by decide +kernel)
private lemma pr214 : Nat.Prime 3797151783378164801985042572981521678778501276012883616885897088867500033 :=
  certify 5 242 [(2,220),(3,1),(53,1),(14173,1)] (consP pr0 (consP pr1 (consP pr15 (consP pr83 nilP)))) (by decide +kernel)
private lemma pr215 : Nat.Prime 15188607133512659207940170291926086715114005104051534467543588355470000129 :=
  certify 11 244 [(2,222),(3,1),(53,1),(14173,1)] (consP pr0 (consP pr1 (consP pr15 (consP pr83 nilP)))) (by decide +kernel)
private lemma pr216 : Nat.Prime 15188607133512659207940170291926086715114005104051534467543588355470000133 :=
  certify 2 244 [(2,2),(3797151783378164801985042572981521678778501276012883616885897088867500033,1)] (consP pr0 (consP pr214 nilP)) (by decide +kernel)
private lemma pr217 : Nat.Prime 564772276033178543982088002907456650501573527261411915379327694351198322689 :=
  certify 7 249 [(2,227),(3,1),(43,1),(53,1),(383,1)] (consP pr0 (consP pr1 (consP pr13 (consP pr15 (consP pr46 nilP))))) (by decide +kernel)
private lemma pr218 : Nat.Prime 2259089104132714175928352011629826602006294109045647661517310777404793290753 :=
  certify 5 251 [(2,229),(3,1),(43,1),(53,1),(383,1)] (consP pr0 (consP pr1 (consP pr13 (consP pr15 (consP pr46 nilP))))) (by decide +kernel)
private lemma pr219 : Nat.Prime 2259089104132714175928352011629826602006294109045647661517310777404793290757 :=
  certify 2 251 [(2,2),(564772276033178543982088002907456650501573527261411915379327694351198322689,1)] (consP pr0 (consP pr217 nilP)) (by decide +kernel)
private lemma pr220 : Nat.Prime 29316465136306116313121163259123773690071146167780484925725192195141584027649 :=
  certify 11 255 [(2,235),(3,1),(17,1),(29,1),(359,1)] (consP pr0 (consP pr1 (consP pr6 (consP pr9 (consP pr44 nilP))))) (by decide +kernel)
private lemma pr221 : Nat.Prime 117265860545224465252484653036495094760284584671121939702900768780566336110593 :=
  certify 7 257 [(2,237),(3,1),(17,1),(29,1),(359,1)] (consP pr0 (consP pr1 (consP pr6 (consP pr9 (consP pr44 nilP))))) (by decide +kernel)
private lemma pr222 : Nat.Prime 117265860545224465252484653036495094760284584671121939702900768780566336110597 :=
  certify 2 257 [(2,2),(29316465136306116313121163259123773690071146167780484925725192195141584027649,1)] (consP pr0 (consP pr220 nilP)) (by decide +kernel)
private lemma pr223 : Nat.Prime 2733759421519549489100745807916982902369621941892492059810529559768609826275329 :=
  certify 13 261 [(2,240),(3,2),(171917,1)] (consP pr0 (consP pr1 (consP pr105 nilP))) (by decide +kernel)
private lemma pr224 : Nat.Prime 10935037686078197956402983231667931609478487767569968239242118239074439305101313 :=
  certify 5 263 [(2,242),(3,2),(171917,1)] (consP pr0 (consP pr1 (consP pr105 nilP))) (by decide +kernel)
private lemma pr225 : Nat.Prime 10935037686078197956402983231667931609478487767569968239242118239074439305101317 :=
  certify 2 263 [(2,2),(2733759421519549489100745807916982902369621941892492059810529559768609826275329,1)] (consP pr0 (consP pr223 nilP)) (by decide +kernel)
private lemma pr226 : Nat.Prime 270349311927824799212886437173355661904327524344094508198363147094772309439807489 :=
  certify 7 268 [(2,246),(3,1),(11,1),(13,1),(5573,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr5 (consP pr76 nilP))))) (by decide +kernel)
private lemma pr227 : Nat.Prime 1081397247711299196851545748693422647617310097376378032793452588379089237759229953 :=
  certify 10 270 [(2,248),(3,1),(11,1),(13,1),(5573,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr5 (consP pr76 nilP))))) (by decide +kernel)
private lemma pr228 : Nat.Prime 1081397247711299196851545748693422647617310097376378032793452588379089237759229957 :=
  certify 2 270 [(2,2),(270349311927824799212886437173355661904327524344094508198363147094772309439807489,1)] (consP pr0 (consP pr226 nilP)) (by decide +kernel)
private lemma pr229 : Nat.Prime 38638206326248669318371921676795596262920488932512978854605695843363501071602286593 :=
  certify 10 275 [(2,252),(3,1),(7,1),(97,1),(2621,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr20 (consP pr71 nilP))))) (by decide +kernel)
private lemma pr230 : Nat.Prime 154552825304994677273487686707182385051681955730051915418422783373454004286409146369 :=
  certify 23 277 [(2,254),(3,1),(7,1),(97,1),(2621,1)] (consP pr0 (consP pr1 (consP pr3 (consP pr20 (consP pr71 nilP))))) (by decide +kernel)
private lemma pr231 : Nat.Prime 154552825304994677273487686707182385051681955730051915418422783373454004286409146373 :=
  certify 2 277 [(2,2),(38638206326248669318371921676795596262920488932512978854605695843363501071602286593,1)] (consP pr0 (consP pr229 nilP)) (by decide +kernel)
private lemma pr232 : Nat.Prime 3602019553179020671935657104663540379355958331944144360660904634248590851417495830529 :=
  certify 17 281 [(2,262),(3,1),(11,2),(13,1),(103,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr5 (consP pr22 nilP))))) (by decide +kernel)
private lemma pr233 : Nat.Prime 14408078212716082687742628418654161517423833327776577442643618536994363405669983322113 :=
  certify 5 283 [(2,264),(3,1),(11,2),(13,1),(103,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr5 (consP pr22 nilP))))) (by decide +kernel)
private lemma pr234 : Nat.Prime 14408078212716082687742628418654161517423833327776577442643618536994363405669983322117 :=
  certify 2 283 [(2,2),(3602019553179020671935657104663540379355958331944144360660904634248590851417495830529,1)] (consP pr0 (consP pr232 nilP)) (by decide +kernel)
private lemma pr235 : Nat.Prime 474878675866134743516924802879093939412214300493523401384751203781324983465471343853569 :=
  certify 7 288 [(2,268),(3,1),(11,1),(30341,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr87 nilP)))) (by decide +kernel)
private lemma pr236 : Nat.Prime 1899514703464538974067699211516375757648857201974093605539004815125299933861885375414273 :=
  certify 10 290 [(2,270),(3,1),(11,1),(30341,1)] (consP pr0 (consP pr1 (consP pr4 (consP pr87 nilP)))) (by decide +kernel)
private lemma pr237 : Nat.Prime 1899514703464538974067699211516375757648857201974093605539004815125299933861885375414277 :=
  certify 2 290 [(2,2),(474878675866134743516924802879093939412214300493523401384751203781324983465471343853569,1)] (consP pr0 (consP pr235 nilP)) (by decide +kernel)
private lemma pr238 : Nat.Prime 25396085469246781765895861875611745021775356580432577305804669798552065335175302057295873 :=
  certify 5 294 [(2,275),(3,2),(53,1),(877,1)] (consP pr0 (consP pr1 (consP pr15 (consP pr54 nilP)))) (by decide +kernel)
private lemma pr239 : Nat.Prime 101584341876987127063583447502446980087101426321730309223218679194208261340701208229183489 :=
  certify 7 296 [(2,277),(3,2),(53,1),(877,1)] (consP pr0 (consP pr1 (consP pr15 (consP pr54 nilP)))) (by decide +kernel)
private lemma pr240 : Nat.Prime 101584341876987127063583447502446980087101426321730309223218679194208261340701208229183493 :=
  certify 2 296 [(2,2),(25396085469246781765895861875611745021775356580432577305804669798552065335175302057295873,1)] (consP pr0 (consP pr238 nilP)) (by decide +kernel)
private lemma pr241 : Nat.Prime 3009110579295288624504196956807637375076102570197684876419643594751943964898604139709202433 :=
  certify 5 301 [(2,280),(3,1),(516319,1)] (consP pr0 (consP pr1 (consP pr108 nilP))) (by decide +kernel)
private lemma pr242 : Nat.Prime 12036442317181154498016787827230549500304410280790739505678574379007775859594416558836809729 :=
  certify 7 303 [(2,282),(3,1),(516319,1)] (consP pr0 (consP pr1 (consP pr108 nilP))) (by decide +kernel)
private lemma pr243 : Nat.Prime 12036442317181154498016787827230549500304410280790739505678574379007775859594416558836809733 :=
  certify 2 303 [(2,2),(3009110579295288624504196956807637375076102570197684876419643594751943964898604139709202433,1)] (consP pr0 (consP pr241 nilP)) (by decide +kernel)
private lemma pr244 : Nat.Prime 276814091971578523316823002376505654166634697183010118309101773250547721313152177088703234049 :=
  certify 23 308 [(2,294),(3,1),(13,1),(223,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr36 nilP)))) (by decide +kernel)
private lemma pr245 : Nat.Prime 1107256367886314093267292009506022616666538788732040473236407093002190885252608708354812936193 :=
  certify 5 310 [(2,296),(3,1),(13,1),(223,1)] (consP pr0 (consP pr1 (consP pr5 (consP pr36 nilP)))) (by decide +kernel)
private lemma pr246 : Nat.Prime 1107256367886314093267292009506022616666538788732040473236407093002190885252608708354812936197 :=
  certify 2 310 [(2,2),(276814091971578523316823002376505654166634697183010118309101773250547721313152177088703234049,1)] (consP pr0 (consP pr244 nilP)) (by decide +kernel)
private lemma pr247 : Nat.Prime 43617531541439882257287800677759677878107745719571856240247177384111981276409458587509458993153 :=
  certify 5 315 [(2,292),(3,1),(1827179,1)] (consP pr0 (consP pr1 (consP pr116 nilP))) (by decide +kernel)
private lemma pr248 : Nat.Prime 174470126165759529029151202711038711512430982878287424960988709536447925105637834350037835972609 :=
  certify 13 317 [(2,294),(3,1),(1827179,1)] (consP pr0 (consP pr1 (consP pr116 nilP))) (by decide +kernel)
private lemma pr249 : Nat.Prime 174470126165759529029151202711038711512430982878287424960988709536447925105637834350037835972613 :=
  certify 2 317 [(2,2),(43617531541439882257287800677759677878107745719571856240247177384111981276409458587509458993153,1)] (consP pr0 (consP pr247 nilP)) (by decide +kernel)
private lemma pr250 : Nat.Prime 4417955199531866608433342169930429701049920949942784362391546266736747155836870980089498071728129 :=
  certify 7 322 [(2,299),(3,4),(53551,1)] (consP pr0 (consP pr1 (consP pr92 nilP))) (by decide +kernel)
private lemma pr251 : Nat.Prime 17671820798127466433733368679721718804199683799771137449566185066946988623347483920357992286912513 :=
  certify 10 324 [(2,301),(3,4),(53551,1)] (consP pr0 (consP pr1 (consP pr92 nilP))) (by decide +kernel)
private lemma pr252 : Nat.Prime 17671820798127466433733368679721718804199683799771137449566185066946988623347483920357992286912517 :=
  certify 2 324 [(2,2),(4417955199531866608433342169930429701049920949942784362391546266736747155836870980089498071728129,1)] (consP pr0 (consP pr250 nilP)) (by decide +kernel)
private lemma pr253 : Nat.Prime 327849109286084984889717286416931133352874451032102027782143110619857819950320017400628294495240193 :=
  certify 10 328 [(2,306),(3,3),(93139,1)] (consP pr0 (consP pr1 (consP pr97 nilP))) (by decide +kernel)
private lemma pr254 : Nat.Prime 1311396437144339939558869145667724533411497804128408111128572442479431279801280069602513177980960769 :=
  certify 17 330 [(2,308),(3,3),(93139,1)] (consP pr0 (consP pr1 (consP pr97 nilP))) (by decide +kernel)
private lemma pr255 : Nat.Prime 1311396437144339939558869145667724533411497804128408111128572442479431279801280069602513177980960773 :=
  certify 2 330 [(2,2),(327849109286084984889717286416931133352874451032102027782143110619857819950320017400628294495240193,1)] (consP pr0 (consP pr253 nilP)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block0 (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 10) :
    ∃ p : ℕ, IsCousinPairWithDigits (2*k) p := by
  interval_cases k
  · exact ⟨13, pr5, pr6, by decide +kernel, by decide +kernel⟩
  · exact ⟨1009, pr56, pr57, by decide +kernel, by decide +kernel⟩
  · exact ⟨100189, pr98, pr99, by decide +kernel, by decide +kernel⟩
  · exact ⟨10000453, pr117, pr118, by decide +kernel, by decide +kernel⟩
  · exact ⟨1000000093, pr119, pr120, by decide +kernel, by decide +kernel⟩
  · exact ⟨100000000069, pr122, pr123, by decide +kernel, by decide +kernel⟩
  · exact ⟨10035992199169, pr125, pr126, by decide +kernel, by decide +kernel⟩
  · exact ⟨1002291553370113, pr128, pr129, by decide +kernel, by decide +kernel⟩
  · exact ⟨100008279127621633, pr131, pr132, by decide +kernel, by decide +kernel⟩
  · exact ⟨10172602415346352129, pr134, pr135, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block1 (k : ℕ) (hl : 11 ≤ k) (hu : k ≤ 20) :
    ∃ p : ℕ, IsCousinPairWithDigits (2*k) p := by
  interval_cases k
  · exact ⟨1001117264592186114049, pr137, pr138, by decide +kernel, by decide +kernel⟩
  · exact ⟨100328706511565601374209, pr140, pr141, by decide +kernel, by decide +kernel⟩
  · exact ⟨10303327445278064652582913, pr143, pr144, by decide +kernel, by decide +kernel⟩
  · exact ⟨1007932457370731335120846849, pr146, pr147, by decide +kernel, by decide +kernel⟩
  · exact ⟨100450175256825619526600097793, pr149, pr150, by decide +kernel, by decide +kernel⟩
  · exact ⟨10143683099756045201781773303809, pr152, pr153, by decide +kernel, by decide +kernel⟩
  · exact ⟨1044074605828162046364027948367873, pr155, pr156, by decide +kernel, by decide +kernel⟩
  · exact ⟨107591686238045941923357497468387329, pr158, pr159, by decide +kernel, by decide +kernel⟩
  · exact ⟨10242817138638929624338798378544529409, pr161, pr162, by decide +kernel, by decide +kernel⟩
  · exact ⟨1095192678813192661362510950829222002689, pr164, pr165, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block2 (k : ℕ) (hl : 21 ≤ k) (hu : k ≤ 30) :
    ∃ p : ℕ, IsCousinPairWithDigits (2*k) p := by
  interval_cases k
  · exact ⟨102330575717126880196878558291711693422593, pr167, pr168, by decide +kernel, by decide +kernel⟩
  · exact ⟨10503535696588481099200171121808197793349633, pr170, pr171, by decide +kernel, by decide +kernel⟩
  · exact ⟨1002176828136964259715278847709345807910043649, pr173, pr174, by decide +kernel, by decide +kernel⟩
  · exact ⟨106054024940905160557589123522313115453209182209, pr176, pr177, by decide +kernel, by decide +kernel⟩
  · exact ⟨10118227209241718739908161487511196637408916406273, pr179, pr180, by decide +kernel, by decide +kernel⟩
  · exact ⟨1075537466407047364388557320284918572652060095807489, pr182, pr183, by decide +kernel, by decide +kernel⟩
  · exact ⟨101351530466730956710846227801943459089434146271920129, pr185, pr186, by decide +kernel, by decide +kernel⟩
  · exact ⟨10054792196456751307764328394206836997572255719324909569, pr188, pr189, by decide +kernel, by decide +kernel⟩
  · exact ⟨1091946847763987146784528293612704811437356359047343767553, pr191, pr192, by decide +kernel, by decide +kernel⟩
  · exact ⟨133721202861763124408908405039777520670830260012362416259073, pr194, pr195, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block3 (k : ℕ) (hl : 31 ≤ k) (hu : k ≤ 40) :
    ∃ p : ℕ, IsCousinPairWithDigits (2*k) p := by
  interval_cases k
  · exact ⟨11269239674659212769492988747784395888542437747237806640463873, pr197, pr198, by decide +kernel, by decide +kernel⟩
  · exact ⟨1349973899792899571783007339670666164362824894541629770455580673, pr200, pr201, by decide +kernel, by decide +kernel⟩
  · exact ⟨106063861613538504759133614422889932634227862622625679034609041409, pr203, pr204, by decide +kernel, by decide +kernel⟩
  · exact ⟨14964260224668198481104453837190946362540665539349613629905968300033, pr206, pr207, by decide +kernel, by decide +kernel⟩
  · exact ⟨1297644071151224424240387619880135329554133012270708263446781402021889, pr209, pr210, by decide +kernel, by decide +kernel⟩
  · exact ⟨104030193501711254367760899135142507558236786785368976236623182117732353, pr212, pr213, by decide +kernel, by decide +kernel⟩
  · exact ⟨15188607133512659207940170291926086715114005104051534467543588355470000129, pr215, pr216, by decide +kernel, by decide +kernel⟩
  · exact ⟨2259089104132714175928352011629826602006294109045647661517310777404793290753, pr218, pr219, by decide +kernel, by decide +kernel⟩
  · exact ⟨117265860545224465252484653036495094760284584671121939702900768780566336110593, pr221, pr222, by decide +kernel, by decide +kernel⟩
  · exact ⟨10935037686078197956402983231667931609478487767569968239242118239074439305101313, pr224, pr225, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma block4 (k : ℕ) (hl : 41 ≤ k) (hu : k ≤ 50) :
    ∃ p : ℕ, IsCousinPairWithDigits (2*k) p := by
  interval_cases k
  · exact ⟨1081397247711299196851545748693422647617310097376378032793452588379089237759229953, pr227, pr228, by decide +kernel, by decide +kernel⟩
  · exact ⟨154552825304994677273487686707182385051681955730051915418422783373454004286409146369, pr230, pr231, by decide +kernel, by decide +kernel⟩
  · exact ⟨14408078212716082687742628418654161517423833327776577442643618536994363405669983322113, pr233, pr234, by decide +kernel, by decide +kernel⟩
  · exact ⟨1899514703464538974067699211516375757648857201974093605539004815125299933861885375414273, pr236, pr237, by decide +kernel, by decide +kernel⟩
  · exact ⟨101584341876987127063583447502446980087101426321730309223218679194208261340701208229183489, pr239, pr240, by decide +kernel, by decide +kernel⟩
  · exact ⟨12036442317181154498016787827230549500304410280790739505678574379007775859594416558836809729, pr242, pr243, by decide +kernel, by decide +kernel⟩
  · exact ⟨1107256367886314093267292009506022616666538788732040473236407093002190885252608708354812936193, pr245, pr246, by decide +kernel, by decide +kernel⟩
  · exact ⟨174470126165759529029151202711038711512430982878287424960988709536447925105637834350037835972609, pr248, pr249, by decide +kernel, by decide +kernel⟩
  · exact ⟨17671820798127466433733368679721718804199683799771137449566185066946988623347483920357992286912513, pr251, pr252, by decide +kernel, by decide +kernel⟩
  · exact ⟨1311396437144339939558869145667724533411497804128408111128572442479431279801280069602513177980960769, pr254, pr255, by decide +kernel, by decide +kernel⟩

theorem through100 (n : ℕ) (he : n % 2 = 0) (hn : 1 ≤ n) (hu : n ≤ 100) :
    ∃ p : ℕ, IsCousinPairWithDigits n p := by
  have hx : n = 2*(n/2) := by omega
  rw [hx]
  by_cases h0 : n/2 ≤ 10
  · exact block0 _ (by omega) h0
  by_cases h1 : n/2 ≤ 20
  · exact block1 _ (by omega) h1
  by_cases h2 : n/2 ≤ 30
  · exact block2 _ (by omega) h2
  by_cases h3 : n/2 ≤ 40
  · exact block3 _ (by omega) h3
  exact block4 _ (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a240167_R1.H1 := by
  intro h1 h2 n he hn
  by_cases h : n ≤ 100
  · exact through100 n he hn h
  have ht := tail_count h1 h2 n he (by omega)
  dsimp only at ht
  have hpos : 0 < 10^n := by positivity
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hpos.trans_le ht))
  obtain ⟨hx,hp,hq⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hx).1
  exact ⟨x,hp,hq,hl,by omega⟩

end OMA.R_oeis_a240167_R1_H1_R1
