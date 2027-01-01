import OMAReductions.R_oeis_a069837_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Prime decimal digits, with a common prefix and suffix

The first 190 digits are sevens. The last r digits are a compatible
sequence of 2-adic lifts of 1. With D = 10^293, let Q = (D + 1)/11.
The middle consists of two 293-digit blocks. Modulo Q their combined
value is their difference, so we can adjust it using signed decimal
digits from -5 to 5. All these differences occur between pairs in {2,3,5,7}.
Changing both digits of a pair equally preserves the difference. Using
disjoint pairs gives independent choices for a search by Gray code.

We cover 857 through 1792, including 80 lengths beyond the requested
cutoff. For each prime divisor p, an order certificate forces 2^r Q to divide
p - 1. Thus a composite witness N would have the form (1+Fa)(1+Fb),
where F = 2^r Q and a,b are positive. The checked bound 2N < F^3 gives
2ab < F and hence a+b ≤ ab+1 < F. The bottom two digits of (N-1)/F in
base F would give a+b and ab, with square discriminant (a-b)^2.
All final digits and primality certificates are checked by the kernel.

The digit checker is adapted from the preceding PrimeDigits proof in
proofs/oeis-a069837.R1.H2.R1.H2.R1.H2.R1.H1.lean. The modular power
evaluator adapts DigitWalks800 from proofs/oeis-a087595.R1.H2.R1.H2.R1.H1.lean.
The cubic calculation uses the same argument as the earlier local A087595
interval proof. Upstream source: lefttosolve2/open-math-agents (Apache 2.0).
-/

/-!
An order certificate for the decimal prime at exponent 293 in OEIS A001562.
The five top-level auxiliary primes come from the Cunningham Project,
Tables 10− (73) and 10+ (73 and 146), November 29, 2026 edition:
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt
All primality claims and divisibilities are checked here.
-/
namespace Anchor293

/-- Evaluate a power modulo n in base 8. The explicit fuel bound
is checked along with each use, so running out cannot prove a false fact. -/
private def power8 (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | t+1, k =>
    if k = 0 then 1 % n else
    ((power8 n a t (k/8))^8 * a^(k%8)) % n

private theorem power8_eq (n a t k : ℕ) (hk : k < 8^t) :
    power8 n a t k = a^k % n := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, power8]
  | succ t ih =>
    rw [power8]
    split
    · rename_i he
      simp [he]
    · rw [pow_succ] at hk
      rw [ih (k/8) (by omega), Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [← pow_mul, ← pow_add, show k/8 * 8 + k%8 = k by omega]

private theorem member {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, (∀ r ∈ L, Nat.Prime r) → q ∣ L.prod → q ∈ L
  | [], _, h => (hq.not_dvd_one (by simpa using h)).elim
  | r :: L, hp, h => by
      rw [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with hr | hL
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
          (hp r (by simp))).mp hr))
      · exact List.mem_cons.mpr (.inr (member hq L
          (fun x hx => hp x (List.mem_cons.mpr (.inr hx))) hL))

private def test (n a : ℕ) (L : List ℕ) : Bool :=
  decide (1 < n ∧ n < 8^326 ∧ L.prod ∣ n-1 ∧ n < L.prod^2 ∧ power8 n a 326 (n-1) = 1) &&
    L.all (fun q => decide (Nat.gcd n (power8 n a 326 ((n-1)/q)-1) = 1))

private theorem certify {n a : ℕ} {L : List ℕ} (h : test n a L)
    (pr : ∀ q ∈ L, Nat.Prime q) : Nat.Prime n := by
  rw [test, Bool.and_eq_true] at h
  obtain ⟨hn, hlt, hd, hs, ha⟩ := of_decide_eq_true h.1
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp1 : 1 < p := hp.one_lt
  have hpn : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨hp⟩
  rw [power8_eq _ _ _ _ (by omega)] at ha
  have hpw : (a : ZMod p)^(n-1) = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
    rw [← Nat.mod_mod_of_dvd _ hpn, ha]
  have hnz : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n-1 ≠ 0)] at hpw
    exact zero_ne_one hpw
  let d := orderOf (a : ZMod p)
  obtain ⟨s, hns⟩ := (show d ∣ n-1 from orderOf_dvd_of_pow_eq_one hpw)
  have cop : Nat.Coprime L.prod s := by
    apply Nat.coprime_of_dvd
    intro q hq hqL hqs
    have hx := of_decide_eq_true (List.all_eq_true.mp h.2 q (member hq L pr hqL))
    rw [power8_eq _ _ _ _ ((Nat.div_le_self _ _).trans_lt (by omega))] at hx
    obtain ⟨v, hv⟩ := hqs
    have he : (n-1)/q = d*v :=
      Nat.div_eq_of_eq_mul_left hq.pos (by rw [hns,hv]; ring)
    have hg : (a : ZMod p)^((n-1)/q) = 1 := by
      rw [he, pow_mul]
      exact (congrArg (fun y : ZMod p => y^v) (pow_orderOf_eq_one (a : ZMod p))).trans
        (one_pow v)
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff'] at hg
    rw [← Nat.mod_mod_of_dvd _ hpn] at hg
    have hpd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hg)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (show n.Coprime _ from hx) hpn hpd)
  rw [hns] at hd
  have hpd : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
  have hL : L.prod ∣ p-1 := dvd_trans (cop.dvd_of_dvd_mul_right hd) hpd
  have hle : L.prod ≤ p := (Nat.le_of_dvd (by omega) hL).trans (by omega)
  have hp2 : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  exact Nat.not_lt_of_le ((Nat.pow_le_pow_left hle 2).trans hp2) hs
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check4049 : Nat.Prime 4049 := by
  apply certify (a := 2) (L := [23, 11]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check5911541 : Nat.Prime 5911541 := by
  apply certify (a := 2) (L := [4049]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check4049

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check1344151 : Nat.Prime 1344151 := by
  apply certify (a := 2) (L := [103, 29]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check13441511 : Nat.Prime 13441511 := by
  apply certify (a := 2) (L := [1344151]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check1344151

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check64455323117 : Nat.Prime 64455323117 := by
  apply certify (a := 2) (L := [251, 179, 101]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check182202742802607835615596881 : Nat.Prime 182202742802607835615596881 := by
  apply certify (a := 2) (L := [64455323117, 13441511]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact check64455323117
  · exact check13441511

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check34381 : Nat.Prime 34381 := by
  apply certify (a := 2) (L := [191]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check10909435111 : Nat.Prime 10909435111 := by
  apply certify (a := 2) (L := [34381, 1511]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact check34381
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check78990397668431939 : Nat.Prime 78990397668431939 := by
  apply certify (a := 2) (L := [10909435111]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check10909435111

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check631923181347455513 : Nat.Prime 631923181347455513 := by
  apply certify (a := 2) (L := [78990397668431939]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check78990397668431939

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check862271819412229996598761 : Nat.Prime 862271819412229996598761 := by
  apply certify (a := 2) (L := [631923181347455513]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check631923181347455513

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check10826684964539959837294043117 : Nat.Prime 10826684964539959837294043117 := by
  apply certify (a := 2) (L := [862271819412229996598761]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check862271819412229996598761

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check313991 : Nat.Prime 313991 := by
  apply certify (a := 2) (L := [1847]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check25756053749 : Nat.Prime 25756053749 := by
  apply certify (a := 2) (L := [313991]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check313991

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check391595041199797 : Nat.Prime 391595041199797 := by
  apply certify (a := 2) (L := [25756053749]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check25756053749

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check1566380164799189 : Nat.Prime 1566380164799189 := by
  apply certify (a := 2) (L := [391595041199797]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check391595041199797

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check15989608722270121313 : Nat.Prime 15989608722270121313 := by
  apply certify (a := 2) (L := [1566380164799189]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check1566380164799189

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check1183231045447988977163 : Nat.Prime 1183231045447988977163 := by
  apply certify (a := 2) (L := [15989608722270121313]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check15989608722270121313

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check286578888976194997999922592330908602103011 : Nat.Prime 286578888976194997999922592330908602103011 := by
  apply certify (a := 2) (L := [1183231045447988977163]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check1183231045447988977163

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check83563 : Nat.Prime 83563 := by
  apply certify (a := 2) (L := [733]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check33592327 : Nat.Prime 33592327 := by
  apply certify (a := 2) (L := [83563]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact check83563

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check1055881 : Nat.Prime 1055881 := by
  apply certify (a := 2) (L := [419, 7]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check2069 : Nat.Prime 2069 := by
  apply certify (a := 2) (L := [47]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check6402421189 : Nat.Prime 6402421189 := by
  apply certify (a := 2) (L := [2069, 1999]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact check2069
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check181862762862516417119 : Nat.Prime 181862762862516417119 := by
  apply certify (a := 2) (L := [6402421189, 1055881]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact check6402421189
  · exact check1055881

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check49207341634646326934001739482502131487446637 : Nat.Prime 49207341634646326934001739482502131487446637 := by
  apply certify (a := 2) (L := [181862762862516417119, 33592327]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact check181862762862516417119
  · exact check33592327

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem prime293 : Nat.Prime ((10^293+1)/11) := by
  apply certify (a := 2) (L := [49207341634646326934001739482502131487446637, 286578888976194997999922592330908602103011, 10826684964539959837294043117, 182202742802607835615596881, 5911541]) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact check49207341634646326934001739482502131487446637
  · exact check286578888976194997999922592330908602103011
  · exact check10826684964539959837294043117
  · exact check182202742802607835615596881
  · exact check5911541

end Anchor293

namespace SevenRuns

private theorem splitObstruction (F a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hf : 2 < F)
    (h : 2 * ((1+F*a)*(1+F*b)) < F^3) :
    let v := ((1+F*a)*(1+F*b)-1) / F
    let s := v % F
    let t := v / F
    4*t ≤ s^2 ∧ IsSquare (s^2 - 4*t) := by
  have hf' : 0 < F := by omega
  have hprod : 2*(a*b) < F := by
    apply Nat.lt_of_mul_lt_mul_left (a := F^2)
    nlinarith
  have sum : a + b < F := by
    have : a+b ≤ a*b+1 := by nlinarith
    omega
  have div : ((1+F*a)*(1+F*b)-1) / F = a+b+F*(a*b) := by
    rw [show (1+F*a)*(1+F*b) = 1 + F*(a+b+F*(a*b)) by ring,
      Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hf']
  dsimp only
  rw [div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sum,
      Nat.add_mul_div_left _ _ hf', Nat.div_eq_of_lt sum, zero_add]
  constructor
  · nlinarith [sq_nonneg ((a:ℤ)-b)]
  · rcases le_total b a with h|h
    · refine ⟨a-b,?_⟩
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      apply Nat.sub_eq_of_eq_add
      ring
    · refine ⟨b-a,?_⟩
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      apply Nat.sub_eq_of_eq_add
      ring

private def pass (n F : ℕ) : Bool :=
  let v := (n-1)/F
  let s := v%F
  let t := v/F
  let D := s^2 - 4*t
  decide (n < F^2 ∨ (2*n < F^3 ∧ (s^2 < 4*t ∨ (Nat.sqrt D)^2 ≠ D)))

private theorem pass_sound (n F : ℕ) (hn : 1 < n) (hf : 2 < F) (hd : F ∣ n-1)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ n → F ∣ p-1) (check : pass n F) : n.Prime := by
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp1 : 1 < p := hp.one_lt
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp2 : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  obtain ⟨a,ea⟩ := hdiv p hp hpn
  have ep : p = 1+F*a := by omega
  have ha : 0 < a := by
    by_contra! hz
    rw [show a=0 by omega, mul_zero] at ep
    omega
  have hle : F ≤ p := by
    have := Nat.le_mul_of_pos_right F ha
    omega
  obtain ⟨k,ek⟩ := hpn
  have hk : 1 < k := by
    have : p*p ≤ p*k := by rw [← ek, ← sq]; exact hp2
    exact lt_of_lt_of_le hp1 (Nat.le_of_mul_le_mul_left this (by omega))
  have hkdiv : F ∣ k-1 := by
    have e : n-1 = (k-1) + F*(a*k) := by
      rw [ek, ep, add_mul, one_mul, mul_assoc]
      omega
    rw [e] at hd
    exact (Nat.dvd_add_iff_left (dvd_mul_right F _)).mpr hd
  obtain ⟨b,eb⟩ := hkdiv
  have hb : 0 < b := by
    by_contra! hz
    rw [show b=0 by omega, mul_zero] at eb
    omega
  have en : n = (1+F*a)*(1+F*b) := by rw [ek, ← ep, show k = 1+F*b by omega]
  unfold pass at check
  dsimp only at check
  rcases of_decide_eq_true check with h|⟨h,h'⟩
  · exact Nat.not_lt_of_le ((Nat.pow_le_pow_left hle 2).trans hp2) h
  · rw [en] at h h'
    obtain ⟨h₁,⟨z,h₂⟩⟩ := splitObstruction F a b ha hb hf h
    rcases h' with h'|h'
    · exact Nat.not_lt_of_le h₁ h'
    · apply h'
      rw [h₂, Nat.sqrt_eq, sq]

private theorem combineOrder {p q N u r : ℕ} (hq : q.Prime)
    (ho : u ∣ p-1) (hd : u ∣ N) (hF : 2^r*q ∣ N)
    (h2 : ¬ u ∣ N/2) (hQ : ¬ u ∣ N/q) :
    2^r*q ∣ p-1 := by
  obtain ⟨w,hw⟩ := hd
  have exclude : ∀ d : ℕ, 0 < d → ¬ u ∣ N/d → ¬ d ∣ w := by
    rintro d pos h ⟨v,hv⟩
    apply h
    exact ⟨v,Nat.div_eq_of_eq_mul_left pos (by rw [hw,hv]; ring)⟩
  have hc : Nat.Coprime (2^r*q) w :=
    Nat.Coprime.mul_left ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (exclude 2 (by decide) h2)).pow_left _) (hq.coprime_iff_not_dvd.mpr (exclude q hq.pos hQ))
  rw [hw] at hF
  exact dvd_trans (hc.dvd_of_dvd_mul_right hF) ho

private lemma rem_cast {n p : ℕ} (h : p ∣ n) (a : ℕ) :
    ((a%n : ℕ) : ZMod p) = a := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ h]

private lemma away {n p : ℕ} (hp : p.Prime) (h : p ∣ n) {x : ℕ}
    (hc : Nat.gcd n (x-1) = 1) : (x : ZMod p) ≠ 1 := by
  intro he
  rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff'] at he
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he)
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (show n.Coprime (x-1) from hc) h hd)

private theorem force {q n r a x y : ℕ}
    (hq : q.Prime) (hn : 1 < n) (hr : 0 < r)
    (hd : 2^r*q ∣ n-1)
    (hx : x = a^((n-1)/(2*q)) % n) (hy : y = x^q % n)
    (hs : y+1=n) (hc : Nat.gcd n (y-1) = 1) (hx2 : Nat.gcd n (x*x-1) = 1)
    (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : 2^r*q ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  let z := (a : ZMod p)
  let e := (n-1)/(2*q)
  have hdiv : 2*q ∣ n-1 :=
    dvd_trans (mul_dvd_mul (dvd_pow_self _ hr.ne') (dvd_refl q)) hd
  have fac : n-1 = e*(2*q) := (Nat.div_mul_cancel hdiv).symm
  have hx' : z^e = (x : ZMod p) := by
    rw [hx, rem_cast hpn, Nat.cast_pow]
  have hy' : z^(e*q) = (y : ZMod p) := by
    rw [pow_mul, hx', hy, rem_cast hpn, Nat.cast_pow]
  have hneg : (y : ZMod p) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add_one, hs, ZMod.natCast_eq_zero_iff]
    exact hpn
  have hpow : z^(n-1) = 1 := by
    rw [fac, show e*(2*q) = e*q*2 by ring, pow_mul, hy', hneg, sq, neg_mul_neg, one_mul]
  have hz : z ≠ 0 := by
    intro he
    rw [he,zero_pow (by omega : n-1 ≠ 0)] at hpow
    exact zero_ne_one hpow
  apply combineOrder (N:=n-1) (u:=orderOf z) hq
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz))
    (orderOf_dvd_of_pow_eq_one hpow) hd
  · have half : (n-1)/2 = e*q :=
      Nat.div_eq_of_eq_mul_left (by decide) (by rw [fac]; ring)
    intro hh
    rw [half] at hh
    exact away hp hpn hc (hy'.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hh))
  · have part : (n-1)/q = e*2 :=
      Nat.div_eq_of_eq_mul_left hq.pos (by rw [fac]; ring)
    intro hh
    rw [part] at hh
    have h := orderOf_dvd_iff_pow_eq_one.mp hh
    rw [pow_mul, hx', sq] at h
    exact away hp hpn hx2 (by rw [Nat.cast_mul]; exact h)

private def good (q n r a : ℕ) : Bool :=
  let e := (n-1)/(2*q)
  let x := Anchor293.power8 n a 1750 e
  let y := Anchor293.power8 n x 325 q
  decide (1 < n ∧ 2 < 2^r*q ∧ 0 < r ∧ 2^r*q ∣ n-1 ∧
    e < 8^1750 ∧ q < 8^325 ∧ y+1 = n ∧
    Nat.gcd n (y-1) = 1 ∧ Nat.gcd n (x*x-1) = 1) && pass n (2^r*q)

private theorem good_sound {q n r a : ℕ} (hq : q.Prime)
    (ok : good q n r a) : n.Prime := by
  unfold good at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨hn,hf,hr,hd,he,hu,hs,hc,hx⟩ := of_decide_eq_true ok.1
  exact pass_sound n _ hn hf hd (force hq hn hr hd
    (Anchor293.power8_eq n a 1750 _ he) (Anchor293.power8_eq n _ 325 _ hu) hs hc hx) ok.2

private def digitsOK : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun p => Nat.beq p 0)
    (fun _ prev p =>
      let d := p%10
      (Nat.beq d 2 || Nat.beq d 3 || Nat.beq d 5 || Nat.beq d 7) && prev (p/10))

private lemma digits_ok {n p : ℕ} (h : digitsOK n p = true) :
    (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d=2 ∨ d=3 ∨ d=5 ∨ d=7 := by
  induction n generalizing p with
  | zero =>
    have hz := Nat.eq_of_beq_eq_true (show Nat.beq p 0 = true from h)
    simp [hz]
  | succ n ih =>
    change ((Nat.beq (p%10) 2 || Nat.beq (p%10) 3 || Nat.beq (p%10) 5 ||
      Nat.beq (p%10) 7) && digitsOK n (p/10)) = true at h
    rw [Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at h
    have hd : p%10=2 ∨ p%10=3 ∨ p%10=5 ∨ p%10=7 := by
      rcases h.1 with ((g|g)|g)|g
      · exact Or.inl (Nat.eq_of_beq_eq_true g)
      · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true g))
      · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true g)))
      · exact Or.inr (Or.inr (Or.inr (Nat.eq_of_beq_eq_true g)))
    obtain ⟨hl,ha⟩ := ih h.2
    rw [Nat.digits_def' (by decide) (by omega : 0<p)]
    refine ⟨by simp [hl],?_⟩
    intro d hm
    rcases List.mem_cons.mp hm with h'|h'
    · exact h'.symm ▸ hd
    · exact ha d h'

def Q : ℕ := (10^293+1)/11

def head : ℕ := 7 * ((10^190-1)/9)

/-- A decimal suffix whose reduction modulo 10^r is 1 modulo 2^r
for 1 ≤ r ≤ 1016. -/
def tail : ℕ :=
  22223222232223323233232323222233222323222322322222332322232332333223232332222233232232233232223322232222233322223233323332333332323332333233333332233233222232223222222322322333322322222332323222322333232222222232223322332333223232233232222222323333323323232232333322333332223223322232323333232333332323233333323322223332223322222222232223332332332333233333233232333333233322223322222333333223232223232232223323232323333222323333332222333332222323323332323233332233323233233232332232223323223323222222323322333333323232322232222333233332232232233233332232223322233233232222222323333322322222222322323322333233333222323222222223222223233333223323232333223233222333232233333222233333322332322233332222333222323232223223233323223232332222332323232233333223333232232323322222233222333332223222233322323233233233232332323332222222332323322232332233323222222322333223322323322332232332222333222233333323332322232232232222233232332323332232222233323332233323223222232232232232332222333332332333333332223233333323323232223233

/-- The compressed entry stores the upper block V and the one-digit
quotient U / Q of the lower block. Since Q ends in 1, (9*Q+1)/10
inverts 10 modulo Q. We check the reconstructed candidate directly. -/
private def candidate (j m : ℕ) : ℕ :=
  let r := 81+j
  let L := tail % 10^r
  let V := m/10
  let inv := Anchor293.power8 Q ((9*Q+1)/10) 4 r
  let U := (V + Q - head + (Q + 1 - L%Q)*inv) % Q + m%10*Q
  ((head * 10^293 + V) * 10^293 + U) * 10^r + L

def Works (n p : ℕ) : Prop :=
  p.Prime ∧ (Nat.digits 10 p).length = n ∧
    (∀ d ∈ Nat.digits 10 p, d=2 ∨ d=3 ∨ d=5 ∨ d=7) ∧
    p / 10^(n-190) = head ∧ p % 10^81 = tail % 10^81 ∧
    p % 10^(n-776) = tail % 10^(n-776) ∧ 2^(n-776)*Q ∣ p-1

/-- As the length increases, the prescribed suffix extends the earlier one. -/
theorem compatible {m n p q : ℕ} (hp : Works m p) (hq : Works n q) (h : m ≤ n) :
    q % 10^(m-776) = p % 10^(m-776) := by
  have hd : (10:ℕ)^(m-776) ∣ 10^(n-776) := pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mod_of_dvd q hd, hq.2.2.2.2.2.1, Nat.mod_mod_of_dvd _ hd, hp.2.2.2.2.2.1]

private def test (j m a : ℕ) : Bool :=
  let p := candidate j m
  good Q p (81+j) a && digitsOK (857+j) p &&
    decide (p / 10^(857+j-190) = head ∧ p % 10^81 = tail % 10^81 ∧
      p % 10^(857+j-776) = tail % 10^(857+j-776) ∧ 2^(857+j-776)*Q ∣ p-1)

private lemma sound (hq : Q.Prime) {j m a : ℕ} (h : test j m a) :
    Works (857+j) (candidate j m) := by
  unfold test at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨len,ds⟩ := digits_ok h.1.2
  exact ⟨good_sound hq h.1.1, len, ds, h.2⟩

private def tests : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | j, (m,a) :: xs => test j m a && tests (j+1) xs

private def span (i k : ℕ) : Prop := ∀ j, i ≤ j → j < k → ∃ p, Works (857+j) p

private lemma span_sound (hq : Q.Prime) {L : List (ℕ × ℕ)} {i : ℕ} (ok : tests i L)
    (j : ℕ) (lo : i ≤ j) (hi : j < i + L.length) : ∃ p, Works (857+j) p := by
  induction L generalizing i with
  | nil => simp at hi; omega
  | cons e L ih =>
    obtain ⟨m,a⟩ := e
    simp only [tests, Bool.and_eq_true] at ok
    simp only [List.length_cons] at hi
    rcases lo.eq_or_lt with h|h
    · subst j; exact ⟨_, sound hq ok.1⟩
    · exact ih ok.2 (by omega) (by omega)

private lemma band (hq : Q.Prime) {i k : ℕ} {L : List (ℕ × ℕ)}
    (ok : tests i L) (eq : i + L.length = k) : span i k := by
  intro j lo hi
  exact span_sound hq ok j lo (eq.symm ▸ hi)

private lemma chain {i j k : ℕ} (l : span i j) (r : span j k) : span i k := by
  intro n hn hk
  rcases lt_or_ge n j with h|h
  · exact l n hn h
  · exact r n h hk

private theorem anchorQ : Q.Prime := Anchor293.prime293

-- Entries for consecutive lengths, each with its compressed middle
-- digits and a modular order witness.

private def data857 : List (ℕ × ℕ) :=
  [(322232223722227532323327323275323223353223723372257375723332322572252232323732323737573535575535375555233532323737373735373232373237373235373537353335323532323535323733353332353335323337353737333735333335373733353537333733353735353535373332323533373333323335333533353737333235353732323333373328, 3),
   (753535373555377555355575553577553537757535353535553537353575353737377735353575353573232322732272777772755555755555757575555555757555755555757575555575557555757575755555557575755575755575755575555555755555757555755575557555757555557575555575755575555575755555555575755575555555755555757575755555, 5),
   (373575357537557737353737573537373535573735252535377535755537353575757775353537353553737373737373737373773737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373732, 3),
   (275727272727372737323232373772277727273232272727275727272727327227272737322722372727525252525252525252577727373237572732572732322737323257773232373232323232327732273237572732773232323232323732377727323227323732323237377732577732273232323277773227323232373757572732322757273232323232272777323222, 3),
   (535332225222532223255253552332352552522533322222522322222222533232222223225252555252527332357752357352333353535553535333335355553353533535555533533533355533535535353555355535535533555553355355355553533535335335555353335335353535553353353335555553553335335555535533333555553533535555353353353328, 3),
   (237353572337232737277323232723232223232223535737232252225737235323222222522323237323235373535553555575533333535353235353232333335373237323533323533353337353733353335373737333535353333353733333535323335353537333532373733373232333233323535323333333735323737373732333735323537333332323337333735324, 5),
   (323535322233723272227532373325323275323225323573723222757373723532322373727232323532323737375537553557253232323537323537333333323232353237373737353335323732353733323533373232333337373337323337373237333532323533373532353333323332353232353233373233323332353732323333353535353535323537333735373728, 3),
   (732323232223572327222753232327232327332357732337372357522222372373233722372723232373232373557575555553535353337353232333333323535323332323537353232323533373733353537353735373335373332373333333237373335333235333735373532353537333733323533333233333733333337373732323332373337333737333335353535328, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from857 : span 0 8 :=
  band anchorQ (L := data857) (by decide +kernel) (by rfl)

private def data865 : List (ℕ × ℕ) :=
  [(322322222335253322353232232222322322322523322223333323323535353522232335333235252322252523232323232323222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222238, 5),
   (557353737357535253755377735373737353777353577373535553537557525253735352535572535353735357373737373737237373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737372, 3),
   (537753555553735353555375555355555753557753537757537373537553737353575353735357735353555353577732273232375555575555575757555555555555575755575555555757575555555555575755555757575757575757555555575757575755575757555555555555575555555755555757555557555557555555575555555757555755555757575557555553, 5),
   (357237233532757323773572323227333237233232772233372222227232222372223527222222337273223322725737555735253232333233353232373233353532323235333237333733323533323233353533353535333335373732323537323232353337333232323333323232353237333737373332333732333737323233373733323535353237373235323235333528, 5),
   (757273727372727522722272777272732573227773252273237272727275727272727322727272727327227323232525252525332773777323732323232272737327732327777322737773232273232773227573232323757327737773257573777325732323277775732375777773232323232325727373232773232273237573232323232323232773737323232322777323, 5),
   (777737553555553535353575375775357555553555553537757535373537553537373555353735355735353575353722777323255555755555555575755555557575755575757555555555755555755575555555757555757575757555755555557575757555755555555555757575757575757555555555555575557575755555555555557575757555757555757555557556, 5),
   (535353537373737357725573535353737373537273537572537377575375535253555573727757575357757573727577373737237373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737372, 3),
   (222727375323733322233723273772732373272323277323577373375723572737373723732357572227232323232323555575537333533373337373233353233353337323233353337333335373733333532373535373733323532323235353232373333323532333533323732373233323237353235373332323733373732373232323733323335323733323235353537324, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from865 : span 8 16 :=
  band anchorQ (L := data865) (by decide +kernel) (by rfl)

private def data873 : List (ℕ × ℕ) :=
  [(535755737553575753535353577357555355557553575553537755535373535573735373575353737375735353575353723232355555555555555755555555575755555557555555555755555555575557555755555555555757555555555557575555555757555757555557555755575757575757555557555557575757555755575757575755575757555755575755575752, 5),
   (353757553755355575353537357537577535557555355755353575553537353557373735355535373537553535355535357323257575555575757555557575757575555555757555757555757575757575557575555575557555557555555575757575757575555575555575555555555575557555555555755555757555557555757575757575755555555555555575557552, 5),
   (757553535753777373725772577357535372737353737353757553737557527353525757527375755755535377737373737737237373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373, 5),
   (353537577737553555753535353555357775357575753555753537555535353535773537373555353537375735353575353723255555757575557555757555755575557575755555555575555575557555557555757575557555757575555555555555557555755555557555757555757555755575757555555575755555555555757575557555757555557555555575755552, 5),
   (537277535357537573737352725773535353737373537373537372537373575277535553555373777555535357777773737777237373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737372, 3),
   (235232532323532232222253325352235323223222232232232252332222533332332353533352225233535323523252223252722222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222254, 5),
   (532227272323372327532327222737332223233273232322732332272353272237272322223722732727572223572727735227335323532373732333533323532323335323532333532323337333232353333373735323232323335333732373535353237353533323235323532333532323733333737353732333535333532333332353532333737353537353237353335326, 3),
   (222532323523233522322222333235322335252232222322322522323322223335323323333533322232353535233232322232222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222235, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from873 : span 16 24 :=
  band anchorQ (L := data873) (by decide +kernel) (by rfl)

private def data881 : List (ℕ × ℕ) :=
  [(222253232332325332232222235323332253323223222232232252232332222353332332533353532223233353323323232223272222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222233, 3),
   (222223323233252333223222223332333223332522322225223223223233222233353233233335333222323335352332323222237222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222235, 3),
   (727323727322757272732273227275227523727373232325732277732322732322727222727272727225727272727575227273325253232773232277732323277323257327732322732573737323232773232325732322737573277323777273232573732573227772737773232325732273727323232325737325732323277273257273237323232323257323237323777373, 5),
   (535555535777535353535557575573775357535353577555535577535775535555735355735353735375577773537353575757777353555557575755555557555757575555555555575557555757555755575757575755575557575757575757575555555755555757575757575757555557555555555757555557575757575555575557575555555555575757575757575752, 5),
   (332373235752522323222327237327222737532223233273532327232322322353275722272357223737733227375723577227572525332323232353537353235373533373737373233323332353332323533353532373532323235323735333732333735373737333532333332353735353332373533323237333733353237353535373535333533353537353237333735324, 5),
   (537573737553535575775573537373555355537355727353737773537373535373735757535572555553537353535752775353725232327373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737372, 5),
   (737353737355727553535253737373775572557355535373737353727353737353737752557753575755537377775755535772755253737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373, 5),
   (372232333233752522323222327732327372222232223232723532327532327272373525722222322575737732727572223225325272525535353232323533323335373232323237333232373735333337323332323733373733373737373237323337373232353733353235333235373533323332353232373235333237353532353237333537323733333735353535353728, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from881 : span 24 32 :=
  band anchorQ (L := data881) (by decide +kernel) (by rfl)

private def data889 : List (ℕ × ℕ) :=
  [(537573537373527272535352537573737357755573525353737373537273537275537372555775535257555273757552535355735552555553737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737372, 3),
   (323523325555322525223252223523353522252223522252352335323523523525223533222223225222222223352322222252527323327273535355553335553335533533555535533333353553335355535555335535533335353333535553553335333335335355555353535335355555533553555533535535535533353535335333533535535353333355533535535326, 5),
   (555553577557557353537555735753575753535373557357775357577753575553537755537373535553535353575353737377523232373232375755555755575555555757575555575755555557575755575755555557555757555757555555555757575757555755555557555757575757575557555757555555575757555557575555575557555557575555575555555552, 3),
   (222322522322222352325323233322522222335253522333232252222322522322325322223353323323535333322232335333273232322232272222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222233, 5),
   (775775535575555573535357577377535755537353735573757753575555535775535377555353535355535353535753535373552232323732323557575557575557575757555755575555575557555755555557555555575557575557555557555755575755555755575755555757555557575757575555575555575555555757575555575757575557575757555755555756, 3),
   (557577753555557577353535777737553555553535353557357775355575553555753537755537373535573535373575353537552223232333232355557555555575557555755555757555555575757575557575757575757555755555755555755575755575757555555555555555555555555575557555755575555575557555757555755555555575757555555575555553, 5),
   (777327732222757325722272757772737272727272727327727773252577732322732722732322727522777272727273227273227572525253525255732277732373232273232275732325737325777773237323232572732327727325732573232323757323227323237572737577737325727273237323237773777322737373232773257323232323232573732323257774, 3),
   (352322252232252222253232352323352232222233323532253323223222252232252232332222353332332535333532223233377277737372237372222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222238, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from889 : span 32 40 :=
  band anchorQ (L := data889) (by decide +kernel) (by rfl)

private def data897 : List (ℕ × ℕ) :=
  [(535755577553575755575353535757535553575553535373577377575355575553555753537755535373537553535353575353525255223232333232375757575557575557575755575755555557555555555757575555575755575557555557575757555757555755555755575757575757555755575755575755555557555555555755575755555557555555575755575553, 5),
   (572727575732727732572752272777772732273757272727272727373232377727277777222732322727272737272727323227572525572525253525255732323232372737573227273257323237323227323232373257325727325727773257773277323232325732273232372757322732772727773232273737573232777732273232323227273732323227323232323755, 5),
   (232223232323323323237322725223232223273353273727573322232327735323275323272723733257225223373757575332753535373525252725253323735373735333535323737333535333737323535353735373733373737333333323232353337373733373337373332373537333335353232353735333537323237373537323732353232323532353332333237324, 3),
   (272727772727772227372777277227572727322237772727273227273757277777373227777227273227272227272727273277352525255725252535252537323277322732375732273257377732775732273232323232323232273227773232575757377732573232323232773277323257322732573232373232325737327732373232322732273232773232573237323773, 3),
   (535553755557575355575755735353755753755357555373535357535757535557775357755353775553537353757353535357723232525232323232323235555555575557555755575557575555555757555557575555555557575755575555575755575555575555555755575555555755555757555555575757575757555757575755555757575757555757555757555553, 5),
   (353525352522252232252222253232352323332232222233323332233525223222232232252232332222333532332535353532537372725777737372237372222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222238, 3),
   (555553555353735373735373735775755353555373737373577752735753537273735375735377755373725355775355555353725375353332337375525373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737372, 3),
   (223737272232333223232753532223232227273733237373222322232722725323333223235223232223332237232272575722272737353535253737372737373373733373237373233333233353535353535373735333537333735323337333235353235353533373333333737333735333235333737373735373232353735373235353537353235353333353733353335324, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from897 : span 40 48 :=
  band anchorQ (L := data897) (by decide +kernel) (by rfl)

private def data905 : List (ℕ × ℕ) :=
  [(553735353735355535557535557537555535353735577575553575355535353557757535577535777735757535355535353735723353372222232322553333527575755575755575755555557555757555757575757575755575757575757575555555555575757555755575755555555575557575757575555575757555757555755575755575557575555555757575557553, 5),
   (373575553535353735372735373735272755353535375737375537257735753537373735373735377755373725755775355535333725575333532357353725353537373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373732, 5),
   (332722222322232333232733237353227227232357232223232757272273372323272373232723232722232372222252232237253527252535353735252527252533332333732373732353532333232323732353232373535373533333732373533333732373537323735323235353337353233373235333535373337323537353737373535333732353737353735373332324, 3),
   (333273737233723235323723323233322323223233723227353525722223322232352735323322323277223233237377223372335352725253535373525252725255323732323533323233373233373332333333323535353232353733353732333535353333323537323332353532373337323737353333323335353733373237323233333732373232353233353533373528, 5),
   (573735253527257727375735373737373535353737753735373735753525373527273537372735375735353737353575353735335333252323533337332323272323273737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373735, 5),
   (372373372222523722732753232753332723232227275753232373372357235222275323732773232733233723232222232227253535372737353535253737372737375373737323235353332373532373737353233333237373335373237333337323237333732333735333537353233323532323233353232333337353533333235373533333332323732333337373335325, 3),
   (753737355575377537373757353737373735353527373527353737352535353735372735373777353757353577373525553537333353532723233333553323232523232737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737, 3),
   (775573735355537355757373735373737377535355727253735373735253555375537373537372735372735357737355575355733333353272323533335332323252323273737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737374, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from905 : span 48 56 :=
  band anchorQ (L := data905) (by decide +kernel) (by rfl)

private def data913 : List (ℕ × ℕ) :=
  [(327223323225722272227332753232773733223232232273753237333572322237257327323732753232723232223333757232325353535372737353535253737372737375333337323237353537353732353737333337353732373537353732373732323333373737373532373733333332323335333532353537333332353237323737323535323737353333323735323328, 3),
   (555737555535373555355755577535775575773535355557355535757535353535573575753575777535577535357575353535757523272223332322222753232323332323555575557555557555557555555555557555555555755555755575555555755555755575555555757575755575555575755555555575755575555555755555757575557555555555557555757573, 5),
   (373755773735353557352737372735372737377535353757352735373735353555373527273537373735373735352737352575735533333353252323335357532323252323273737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373732, 5),
   (755753535557737373537353575357775355555355557353537355575755537553555373535775575355755355757355577353537232222272773577225222325375573725575555555757575755575557555555575555575755575757575557555555575557575757575555555757555555575755555755555555555555575555555555555755575755555755575755555555, 3),
   (222373222323723722232223237323273323535322273223233723273353525727227322232352537323273323522723532757252537353535352725253535373525252725253373535353337323535373233373733373735333535333537373533333332323532353333353335323233323335353332323337333535333535353737333737323737373233373537323235324, 3),
   (372732772727322727275727377757322757323277225227575727375257372727275277277732273257322277322727323227252527372525272555252727255525252555252532323757322727573232327777325732323227322732573257325732323232377737323232375727573237323232575737325732573232772732773257322732773232323257323232373253, 5),
   (353755553735555735353537353575357775355555375775353537355555555737773775353535775555357755357755357555572273232522252323352725272327235353232575757555557555757555555575557575755575555555755575757575557555755575555555555555557555757555557555557555555575757575555555757575555575757575757555557552, 5),
   (323377323222353273722232223232323273323533357223223232223723333322272225337232332537323723323227223737335352537353535352725253535373525252725253323732353737323335323333333235353235323733323232353535323733373337333533373735333232333737333235353232353233333732333535353733373735353333353737333228, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from913 : span 56 64 :=
  band anchorQ (L := data913) (by decide +kernel) (by rfl)

private def data921 : List (ℕ × ℕ) :=
  [(532322555522255332222225222323352332352555552232322523222352335552225222352225233253332352532332322335577772277277777772333227777723223232332732335353335535353333555553335335353533535333335335533355355553353355535555333355355335333333555333533533355533555353555535335353553353353355533353335328, 5),
   (253232253552225535222222322232553255233253333225252252522233233535222522253222325325353233235255232253577777727227777772233277777772322277777772735533333535335555353355553555333553353533355353535355533353535333353353355535555553353353333353553355333333535533353533553533553555353353355535333526, 3),
   (735777735757735555535373577377775577535577575773535357777375535755535353535753555753555775535777535375723222723252523232323332325232552232323732323555575555575555555555555755575757575755555557575755555555575757575757555557575755555757575555555757555757555555555555575755575555555757575555575555, 5),
   (573555773575573775753735355737755575753555757577353537577737753555753535353577377575355577753577553537535322252322722227232353232725273323232373232375755575757555755575557555757575757575757575755575757555755555757575757555755555557575755555755575557575757575555555755575757555557555755575557573, 5),
   (223522323522223532222533353235323222322322322222352525323233322522222335233322353232252222322522322323222377575772737272577323777272577373232323777322222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222235, 3),
   (727727275772325727573227272727273727372727773227573227273757277727275727222772372727322232577727773272555535252725255727272525552527272757252525352525777757373232272732773232325737773232322727325777323237273232275757323232373257573257773232773232323732323277373232575732575732323257273757573258, 3),
   (537353735357737357537377555553555353735373735373735377755353555373737372537253735553537773735372735373233252733335553233333333527553333332335355525555737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737372, 3),
   (277237227757523777273277272727772757322732273737773727272777772732222732272727327727373227323732273732352755552725252537272527253525272525552525253525257732323232375737323227323232323227323257373777325732373232773737327737323232777727323237322727773237277727277727273257573257573237277727325722, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from921 : span 64 72 :=
  band anchorQ (L := data921) (by decide +kernel) (by rfl)

private def data929 : List (ℕ × ℕ) :=
  [(323322352232352222333222253533323532322232232232222233232332323332232222233525332233323225222232252232277273737772577273575772727372727272737272732223227222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222238, 5),
   (323575357532357232337235352572223372323332352532373535722522323222327735327373257733723232723532372232225253727253535253735353535272525353537352525272525537323532333537323533373233333737373335333337373237353732353237323335323335373533353735333233373737373332373735353337373737353537323732333328, 5),
   (735352735573535373735353737552535352535373537773537373537275535357537273737352775773555353737373537573725373325253353553323335333352537533333235755552735353737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373, 5),
   (322323322332252332222335222233353525352522252232252222233232332523352232222235323532233325223222232232327373577223727273732272725773737357575772737373737372222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222238, 5),
   (332252532253225233222233322223535352335252225223225222225323233232335223222223532333223352522322225223277737373237372577357725757727223735772732273737223737222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222236, 3),
   (535553535753775353755553735555735373537353555355555357575375575353535357555557535573575353535555575357523237772237333272532232223272353777223272327775723775375757575555555555575557575557575757575555555757575557575757575757575757555757555555555757555755575757575555555755555755575757555755555752, 3),
   (557357555357535577735555735555537353555355775777535577575753535355555355535557535353535573755553555575723755323232373252523273227272523332323222233232323232323555555755575757555755555757555555575555555555575757555755555555575555555557575557555755555757575557575757555557555555575755575755575752, 5),
   (322532232332233225253222253322223333352333252223223223222225323233252533223222223532333223332522322223337223237373222357727357775772577223735772732273737223737222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222238, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from929 : span 72 80 :=
  band anchorQ (L := data929) (by decide +kernel) (by rfl)

private def data937 : List (ℕ × ℕ) :=
  [(527352735357735373535573735553737252575355535373537373537373537275535357537273737253775773525353727373727372325575327275353573323333333572537535353233535372557373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737372, 3),
   (757735273535773537353537373555373735757535253537353757353737352757253535553737373755273527352535372737532757232757332527333357332353533357255733535323373557253555373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373738, 3),
   (537357535775735753577753555773555753537375735575555753577755555353535575735753575553735353577355755355757232353532322232327232322732225232373232323252223232323232355755575757575557555755555555555557555557555557555757575755555755555557575755555757575755555555555557555755575557555557575755555752, 5),
   (223352233223233223322323522223332222535353235323222322322322222332525323235322522222535233522353232252223722323737772737377577322737272727322232257577357777773777772222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222233, 5),
   (775373575357757355535755535755735555537353557357575555535757575573535375557357535555537353735753557553733522323373323235373252723235525232723332323272525232323532323755575757575757555755555555575757575555555557555757555755555755575555555755555555555557555755575757575757575757555557555557575756, 5),
   (325322253225325225322352522553322235352222225222525532352332555352252522323222532535532225222532225233533327332332327322333277772322277777777327777777777772777327732333535355355355333535355533353333535355335333335353355333555553333553553533533353535533533333353333355555553335555535335533533326, 3),
   (225223332233225233225322523322223332222333533253523222522322322222332323323253322322222353233322533252273737773722273737322237257735777725772737373725757777373722373722222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222233, 5),
   (327757273237223757273727577772322727322727272727275757275727277732572727277757275727772727222727372737352535353525355525273555252725275527272725552527272557252525352525777732773732323257773227325732322727573277273727373227277777327732273232322732273257323232277732323232277732577727327737325723, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from937 : span 80 88 :=
  band anchorQ (L := data937) (by decide +kernel) (by rfl)

private def data945 : List (ℕ × ℕ) :=
  [(737353755573557353577355735355737355537375555353575353735375735373735273755353535373737375557253735753725352723253523255753272733533533233353333727575353532355575525353537373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373, 5),
   (557577753535753575553577355777355557375575353537773777757575357555557535353777553575357575373537357735553323232233233323232373532527232355252722237323232522532323233323235575755575555575755555557555555575555575757555557555755575555555755555757555757575755575555555557555557555557575757555557573, 3),
   (575557555373575357575355735757735555537557537353575357775755535755555753535375575375535755535353535753573232333232323237323253333272323277225252223732322252577232323732323555575757575555575557575757575755575757555557575557555555575757575557575557575755555755555557575755555757575557575755575752, 3),
   (355555575535355535775535573557553575573575553737357735577557553575555575353537555735553575753535373575735233237377232322332325333327272323252725272323232523255523232353232355555555755575755575755555757575555575555555555575757555755555757575755575555555555555757575555555757575557555555575755572, 3),
   (755555553575375537753535753575353555753535555535373535353555357555357575375557353535357755555535553755772323777353233733232725237333232755232727222533522227272322572353222555755575557575755555755555757575555555555555557575557555555575555575557555757575555575557555557575555575755575555575555555, 5),
   (727257272777272777272777225727375772327727327727272757272757775772273732277227275777273227323227272732372555352555575525353525273555252525255527252525552527252735252525552525573777275777323727323227573227773227373732325732273232322757323732323732325757323232323257323277773227375732322757373258, 5),
   (353537373757357537253777353775372735373775773735355527355727375735372737372535357737553735373735753535553335352325275723255723235527233333233733535333272323533355532323272323273737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373733, 5),
   (373535555555753535773577573575357755357577377575373735573775557575355775757535353577773575357575353535533523352323337733235253232353532527232722222322233323222222252323233323235575755555557575757575555575555575757575555575557555757555755555755555757575557555557555757555555575757555555555557572, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from945 : span 88 96 :=
  band anchorQ (L := data945) (by decide +kernel) (by rfl)

private def data953 : List (ℕ × ℕ) :=
  [(253325222222322535223522323522352232352222333222233533323332322232232232222235232532323332232222233323227357737373222373732373732272237257727773575757577373225772737277777223227222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222236, 5),
   (553535357555575537357535775535573557753575573775553735375735775555553577555555353535577535553575753735532373272733237333732335732325737323252323232223232353232722257223232333232355755575755575757555557555557575755575755575557555555555757575755575755575555555555575557555757575555555555575555553, 3),
   (755353535557575753535753557753575357755355557375575373535753557557555355755757535353775753775357555353722235322727323532333232333232333532725232273222325233323272325532323237323235555555575555575557555555555755575755555557575755575555555755555757555755555755575555555557575557575757555757575755, 5),
   (377535353575557755353577357575357535577535755535755537373777375775755535755555773535357577375535557537532323752575332373573323533323225353252323253327222723732327272375232323232323757575555555757555757555555555755575755575557575757575557575557555557575555575555575757555555575755575755575557572, 5),
   (322335723237373527337232723322723222327722373523733332257222722275332332372533332232322222722332323732337353725352527372725273725273735272735353735253535353727373535352537373727373773735333735323732353332333237373732323737373735333732353733373333323537323232373335333335333737373332333532323278, 5),
   (535773575353737372735253725372725377537373537372577373575253755575737573537373737253535577775373537373733235325533555232725352325552323572723533323555353533325232333533553232327232327373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737372, 3),
   (577535773557755575355735553555353575355535355575373575573737353735357535557535755535557535353535775555532527232322232337332323752323273223732325272723272322257355322322232573233373737555557575757575757575755555757575757555757555757575557555557575755575557575755555755555757555755555757555757553, 5),
   (372775375577273737353735273577353557357735355737352537375535553575353735377735373735373735353575373737555357535723532325352523253523275533252753335753235333533527553333532357355525553737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373732, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from953 : span 96 104 :=
  band anchorQ (L := data953) (by decide +kernel) (by rfl)

private def data961 : List (ℕ × ℕ) :=
  [(533252233222323553332332225522552522552235252253552223553222222322252355233235233553223252232522255235227777777733222323323332733232777777233277777227777777777732772777772277773233323233533333333553553353533533533553335555533555355335535535535555353333535355553355535335335555553335355333533328, 3),
   (775575735773575555555357537753575353575377535355575353575573735353735355535577535555537755535353535575733732272275327232372232323772323335523537227273323272222227335372225232225722375237555755575757575757555757555757575555575557555555575555575555555555575755555555575557555555575757555557555556, 5),
   (753735352735353537373737355537253737353725373755373725773735355527353777375735375737373535357727255735572723532353275337572327273723255523235725235353235733333333272323535357532323252323273737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737, 5),
   (755373535273525353737372735353775372735372537775537377557373555252725575737773537573737753535577755373727272353235327333535232525572327572323352523533323553333535327232333535753232325232327373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373, 5),
   (525322232352233323222222522353225322523322332232332222333222235333323332522252232252222233232332523332272222372737273777277737223777372232373732373725773577772725773737372577322737372237372222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222258, 3),
   (325223352522552225235335523322253223525223522352522333322255332222225222525332552552555552252322323222232333327777777777773232733327327327777777333277777777777777777327727777723223227332732335333553355335535335535335533553553555533335335333353553355555535335353535333533553553533353555533535526, 3),
   (777572732272727272727327757322732772727572757272737273257273232272727272777327757272732327752272727572755253535272527253725355525553535255535252555352525252737252525255525252725572525253525252727322727373232322732373232323232773232777777775732372777773232323257573227325777323237773257273227574, 5),
   (275737273227275727722232273732277277275737275727275722322727573227272777272727372772375732575222277777553525553525252525572557552535575525373525273535272725253527272725552527252757252525352525273232272777573232372732323232773257323237573232773232322732573232275757323777323257773277573277322733, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from961 : span 104 112 :=
  band anchorQ (L := data961) (by decide +kernel) (by rfl)

private def data969 : List (ℕ × ℕ) :=
  [(357737353735357735753537373777357537253777753775373755373755573735253577357727372735373737373535352777335723252523532353275335352325275523275523235725235333233753535333272323333335532323272323273737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373732, 3),
   (552232322553252255222323535352532225322352522552235252255352225353222222322232535253233233335225252232377732733332777777777777773323333227777732777777777777227727777777733322777222277323233273235555333333555335535533555555535355553333555353553335555355535353333335535555335555335533553533355328, 5),
   (555223232253325225322252555553235222552253252255225523223333222335322222252225233325523525353522325225327773323327777777772777732277327773323273277773327777722772777777773327777777777732273327773553533555353553353533555355335353333355533553533333353333535335533353535535533333553333353333335528, 5),
   (373725353577375725372557573737353725573527353577355735355737355537373535353575353735372735373735275775732333255527253355533723532325572723255523273753272733535733235353333725355333532357353727373537373737373737373737373737373737373737373737373737373737373737373737373737373737373737373737373732, 3),
   (755555353535555775357535757575553577357535553535553755353555753735757537373535353555355775357555355557532325237273537722372373232323555373232373233337237355272522232222232333332222272322572273237255757555757555555555757575755555557575757555555575757575557575555555555555755555757555555555557575, 3),
   (575757735353575755535573775757555357535553775353555355535355555373575753737353735355535557535555535555523232523775323732273235327232373337323337323373323337723237223252322223372532322232333735355722575757555555555755575557555757555557555557575555575755575757575557555755575757555757575757555552, 5),
   (557575573535355557573557357755757535773575377535377537753537557537355577373735353535753575753555553555572323252372232323255222332723237373532373732373222373272522322325252523333535232523253337733235555575555555757575557575755575555575757555557555755555757575757575755555757555755575555575755573, 5),
   (233533352252322353252255222523353352332225522332322532233252255352223355222222522252355255253253353225527732277733233332772277727772323323332732733232727733327777227777777777233322777777277772733322735353535533553553355355333553533533333533333333555533335333355553335335535533333553353333335326, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from969 : span 112 120 :=
  band anchorQ (L := data969) (by decide +kernel) (by rfl)

private def data977 : List (ℕ × ℕ) :=
  [(573353332723235753275223223727533353232757232233235753227323575373572323272222232223237323275323332337752537373537252727253525352735373725272737252737252537272535352537353535352725253535373525252725253323733353735323232373533353735353235373533333733353737333237373333373735323537353737333735327, 5),
   (335222222233232352225253223332522222232233322352232332233223233222235322225333532333232223223223222223223227373577222722222727772735773722323737372737223227223775773227372727273237272575773727273222277722222222222222222222222222222222222222222222222222222222222222222222222222222222222222222256, 5),
   (525723237322232357537227237237527323332327377337532337335733235723332223535222572337232353232733237333252525373735372527272535253527353737252727372527372525372725353525373535353527252535353735252527252533537373732323533353533353732373737333335353733333537333333333337333335323535323735353735326, 5),
   (523352222222332323522232532253525222222322333223322323322352232352222333222253533323532322232252232222257727773737273777373775772732357737223222372232372227773737257732273577257732377777272737323232372732222222222222222222222222222222222222222222222222222222222222222222222222222222222222222258, 3),
   (777255737373725353527373775372557373737353725773537353577357735355737357537375525353575353735373735373723355533232333253527273335333523532325572523253523255733252733335553233353333725375353532355553527575737373737373737373737373737373737373737373737373737373737373737373737373737373737373737374, 5),
   (777773775557575353535555755355537575555553557377537753535553555353775553735555737353537353575357775355773232272232322237273735222572253272323572333235333237722237325252357232227252253373527252323273273272275555555557575755575555555757555757575557575557555757555755575755555557555755555555575756, 3),
   (772322752275732275727272727275727725227327732272757322777225727375727325727323227272777275757572732273355372525273555273525353525252725352555552535575525373525273535272525275527272525552527272535252525552525573732323732772732323227272732773237572732325732577732323737323727323257773232772732574, 3),
   (233232535222222233232352225253223332322222232233522352232352235223235222235322223353532333232223225223272237322727373577373237372577773235773737323737223237223227222225773227357577257737777725773732273222323222222222222222222222222222222222222222222222222222222222222222222222222222222222222254, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from977 : span 120 128 :=
  band anchorQ (L := data977) (by decide +kernel) (by rfl)

private def data985 : List (ℕ × ℕ) :=
  [(323323233322222223523253222323522353232222223223332253223233225322325322225332222333335253323222522322223737773737323225773737373727372722272777372222323737773737272237257737277575757737373577272727373737373722222222222222222222222222222222222222222222222222222222222222222222222222222222222236, 5),
   (232352323332222222332323522252332233525222222322335223322323322352232332222353222253335323532322232232273722372777273735773727373727277732357737223222373777373732272222272732273577272732373225757737322777223232222222222222222222222222222222222222222222222222222222222222222222222222222222222234, 5),
   (353535757735555575553535357575773557355775757535573775357535375537553535557537355555353735373535553557532333232353522323272327232325272525232523232773532335532352772353372523752325222525337275252523272335232275755555555555757575755575757555557575755555555575555555755575557555755555555575555552, 5),
   (253535773755373737377535357737372537757777373735373537357735355735273535373735353737352575352535373537352325252355355323233325372527333553372333232535272325572325355325275353353323533333572737535353235755372555353737373737373737373737373737373737373737373737373737373737373737373737373737373732, 5),
   (352737353535253737373537775537353527355535373737373575372537777537553727753737752737357535272537773757532757272753232337373337232525235323532533555723272555232757232337252353332357335333332523233353353323232723232737373737373737373737373737373737373737373737373737373737373737373737373737373732, 3),
   (272757272722277232273227272732322727322727273227572727723732372752377237272277372732772727273727777777352555555555252525375525552535352525272535273555255557352535352525355527272525572525252555252725253725252555252537323737323257323232777732777737327727322732273277323232327737573757273257777753, 3),
   (527253535577755373737372535353737572537255727373735375527352735352735373535273735753737255525353535373725552327272337355323235325572727335733372353232737272325572325355325253333573323533333552737335333235537352535553737373737373737373737373737373737373737373737373737373737373737373737373737372, 5),
   (353755353537777537373737553535373737353755273737373537553735373535573537353537373555373735355535753537732735232725233537332323332737272753573355235323255525232537232555332725335357532333535355273733535323575555275535373737373737373737373737373737373737373737373737373737373737373737373737373732, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from985 : span 128 136 :=
  band anchorQ (L := data985) (by decide +kernel) (by rfl)

private def data993 : List (ℕ × ℕ) :=
  [(535275535352737755737373735353557373755375577573737353755273557353557352735353737352537372555353555353723255723252723373533232353255725273335533523532325552723255723253753252753335553235353535727375353532335373727555537373737373737373737373737373737373737373737373737373737373737373737373737372, 5),
   (535357735353757773755555575353535555577355735555575553557377537553537753755353775753735755735373535353723233573237323222732232325235333537522352333232323533353235353237572237377222237232523252233235522232322523553372375755555755575555575555575557555555575557575555575557555757575755575757575553, 3),
   (235233233252332323332222222332525322232352233323222222322353225322325322532232332222533222233333323352372232372227223777373732272727373737372735773777323237373777373777373727373727273577772725772237357727277737373737372222222222222222222222222222222222222222222222222222222222222222222222222254, 3),
   (555353757353537755737555575753535375557753557375575755535573755375535355537753537555535355557353535353723332373732353232722772323252335537372223222232723232773232335532323222333372722572322252323332727222323255723532255557575557575755555557575757555757575755555755555757575555575757575757555753, 3),
   (353527553527777535355537373735277725373535273555353737373735553725373775375537375537375577373555752735375527572325552725532323553533372325272353233325533735232725372325552323572523535323555353533327232333533733232327232327373737373737373737373737373737373737373737373737373737373737373737373732, 5),
   (353535553535555535353735755555375575357535375535353575757555353557355775355735775735757735557537373757722753377323772373722323272573225323335325232223522325532373572323233323235373252523273223232223332325272753232323232323557555757575557555755575557555555555757575557575757555757555755555557552, 5),
   (323235727233727522323372323533357273223732322532223233323322337235223225223522352522353273773732222377335252725273725272725373735252535273727273537353725352527372725273725273735272735353735253535353727373535352537373727373723333333732323237353737373335323232323533333333323333333335323733333278, 5),
   (735353577753577372535352537373735373725373535373555353737377735253725372775373537373537373537373535352753373527372327572527532323555753372325272333235325335537232727552325352323352723335323575333535327232353333533232325232327373737373737373737373737373737373737373737373737373737373737373737373, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from993 : span 136 144 :=
  band anchorQ (L := data993) (by decide +kernel) (by rfl)

private def data1001 : List (ℕ × ℕ) :=
  [(233252322322522325225232225355355225252255323225522232553553235222332233252253223523225535222353322222327722733322773323333272323222777222773332777727773277232332333273272773277773327777777777777777722777777777777777773332273555553355553535553535535553555535555555333335335533335353335533335326, 5),
   (273227322727322737773227273232573227577752322727322727222732272727273727277727272777272732772732272727753527573557352555353535252525555727352555552725252537275555255555352535552525553527272527352527272555252725275525252535252577773237377727573277323232773257323257572732773232323732323232327733, 5),
   (353225232332332532323323253322222225323233222325322335252222223223352235223235223322323322223332222535227372737223722273722373732272737357737772222273225773577373732373722273737322722222575772737257575773777257727357777773777322222222222222222222222222222222222222222222222222222222222222222238, 3),
   (272737272727272227277732722752325732275737723727273227272732322757272727272777525727777727277727327727252757273535555525573535352525273555255525355525252525372557552555355525573525253555272725255725252725352527252535252525352525327732373232373232273232323277572757323277373227323727573237775772, 5),
   (553735775755353557353535577735757575753535357555773555375755555535553755357535357535553537555537357555772723272323332332732373732225572323272322537322235322732323233273232332332323332373522723322325272725235722222223223335535757555555755575555575555555557575555575557575755555555555755555555553, 5),
   (575373575577535355535353575553575557555353535555755355737777555553557355535553535553575353575753735757525232323232373237733235323227227232323232253332322322533272323273333233573233773237332252253232523272533222723222327327723335775755575757555557555557555757575755575757555555555555575755555552, 5),
   (737353537373725352725353557373537373737553535773737553725272737373537555735273535573577353557373555375253533323532327232757232727235535332323532755252753573335235323253725232755232557532725533355332353533355253753333323553557253757373737373737373737373737373737373737373737373737373737373737373, 5),
   (322225352232323523323525253232353222222233252532223233223532322222252235322532232532253223253222233522535757577773227372737222737377737357777772737372235773727377577323737222737372737372722372577357775772577373737257727273737373737222222222222222222222222222222222222222222222222222222222222238, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1001 : span 144 152 :=
  band anchorQ (L := data1001) (by decide +kernel) (by rfl)

private def data1009 : List (ℕ × ℕ) :=
  [(232222333223232332332332325323233322222223323233222323522353232222223223332253223233225322525322223352273727272775777722323722273737773737272777323737373727357722257777373737323737273737272235757737322727272737373725772777373722373722222222222222222222222222222222222222222222222222222222222234, 5),
   (553555553775353537553537777735353535755575355757355535355535353555755755373555355575357535557735755737537322222252272253725323355323572323252327272323737325232723552773732323735323777323255373232323273727222523232325272232232323232323557555755575755575555555755575757575555555757555555555757573, 3),
   (555555553535557775353775353537777737757575773535375575753555377555557535753575375535375537553537755537533323232523272323232373332373532335222323272375332355233223332323235723532377332353272323372527732325232322732257252723233752732357357575557575557575755555557555755555555555557575757555555573, 3),
   (357535757737753535355535355577353535355575553775773575353555353535555555753535773577573577357777357575535323252522352557537553233773732223232325272273237333252325232723377323337373235733232753532323232235272527237323272322372323235323237555757575557575557555755555757575555575557575557575557572, 5),
   (535753575773755353537753537775735353735755575357755355535377537353555755575353575357575357735575735757522332325222252232553237323772373722323237333272323535323232723332732232373232323353323277323252323232223272723532325272735232323332323757555757575755555557575555555755575557555755555757555553, 3),
   (352737373735253737375535575535353777553737373735353527377775372577273737353735573537353527357735353737735325275353532333232723253723252723355533232353255727255337333523532325352523273523253553252733533533235353333527373333332335575527353537373737373737373737373737373737373737373737373737373733, 3),
   (353775777555353555775535377735353755753575755555353535555777355537757555753557357537553537553575353755532323335222222323232353233223237353275553232327235773533325552753222323377323233233233272232377252355232727272753552325232325523373722255757575757575755555557575555555755575557575757575555552, 3),
   (272772325237572737272727772727373727272722775727272777275752273727272277775732273277277737227727377722353527555525272757255535373525553535372525253557253525553527252725352735552535555525553525273555272525275725252725352525272557252525352525327777323232373232323257775737327732777732275757275753, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1009 : span 152 160 :=
  band anchorQ (L := data1009) (by decide +kernel) (by rfl)

private def data1017 : List (ℕ × ℕ) :=
  [(537373555355557375535353555353575553535353555757535555535553537553535357575555535355735577735773577573733232273732322275225232355332327732372232327772527732323232723272355222773232323532352532322737322252325752727222323232322277523232373232355555555757575757555557575555575555575555555757575752, 3),
   (735557537353737553735353577553557572535353537373735572725373535573555353737373735553755373775373537573725275335252333335753573525552327572727332323575753372325272333235325535737232527572327552323572523533323353353335327232333335533232327232327373737373737373737373737373737373737373737373737373, 3),
   (222353332223222233322323235233235232532323532222222352325322232332235323222222322333225322325322332232572237773237357727277577773727372232373777373732322732373737372737273727273237373732373732373732223725773577757725773737372575777737372237372222222222222222222222222222222222222222222222222253, 5),
   (273227272777277727273222222757272737372752275277322727573772772727272722222727373227523752275727372737372535352735352725253725575557552537353555252527573725352555552725272557275755255537352535552525355525272525372527272555252725273525252555252532273232773257323727573232325777323237323232373723, 3),
   (752322727273252327727325227272722277757227227522732322727572732272727272222775757322732372737373257723255255535253535272727372757355735255755553525252535372555253535252527255725573525553555253535252755552725252537252727253525272525372525255525257727322732325737323232327757323732323232275757573, 3),
   (372732272727373232372757322727272727573752322772773732275777723227277727527227322732272777723737722727355725553727555525252755275555375525555555352525273737253525555525252525352735552555355525353525253555272725275727252525552527252735252525352525323232323232323757323232323257573732323277323233, 3),
   (332233322222333253532223525232252232252322325222533535522325225352322332225233333323322233223525225522577777333277733327777222772273332332332327777727777277772327333277777777777777777727777277277777777333277722322277777777777777777777723232332732335353555535533553553355333333553553355335555526, 3),
   (333372327572223277333572332323223577223232222525753333322232357535227237237275323732327222337532337732327373527273537272535353735373727372527372727352525373735372527272535253527353737252727372527372525372725353525373535353527252535353735252527252553237353733353337333532353232323737353237353278, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1017 : span 160 168 :=
  band anchorQ (L := data1017) (by decide +kernel) (by rfl)

private def data1025 : List (ℕ × ℕ) :=
  [(222235222333352225222235322525253235253232332525352222222332323322252332233525222222322333223322323322227373732373577373775772737273722373727373722357732273735772232223725777732372737372737373732373777773737772577273577257577222725772737272727373232222222222222222222222222222222222222222222235, 5),
   (277757223727273227273257273227272757322737572772273277577727272727322727322727227737372727277752575752352537372535352755352725253525375535352535353557252527375727352555352525252557273535255535552537552525355525272527572725272535252525253725252535252537323227572732323757273277323227577737323252, 3),
   (737373527373535573727373555373777353537253535375755373737375535355737575537253727373735375577352735353223352323352523532725533353233323252327352325252355353323233325572525333553572353232735252327372325573325255353355323333333372735335353235535552537553737373737373737373737373737373737373737373, 3),
   (232333522373375723232323722273232357272357725223235723335353372727237323573357232323533233372327232227272537252537272535272735353525352527252737252727253737352525352737272735373537253525273727252737252737352727353537352535353537273735353525373737273737237353732353733333237333735333735333335324, 3),
   (535557575357537353575355575377535353777353777573535353575757535755535553535553535357555555535355535557523552323552353552733332722273722733332332372237333232325233727332353332223222323227733232325232337532325533323252327352323222333232327223223232353232355755575557555755575757575555575757555553, 5),
   (233222222532223533322232222535223232332332352525323235322222223525233222323522353232222225223332233223277377737272722222732373577257727277737773737323737273737277777323737223577357737772777373722323722323737323737272737277575772722373725757777373737373722222222222222222222222222222222222222236, 3),
   (252255535522555222225532335522235232522522322523223252225355553223232233525225522252333555255222552255532233223277722777722333277777227723233323323323327777272777777772773333277227777777727327333272773277777773332777722777777777723327777777777777773277773533333533533353533553555355533355353526, 5),
   (725223535372235337222333235327225323232227232227522323372353237357322723532337732223237323273322237223352537253725253727253527273535352535252725273725272725373735252535273727273537353725352527372725273725273735272735353735253535353727373535352537373727373723335333532333737323737353533323337328, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1025 : span 168 176 :=
  band anchorQ (L := data1025) (by decide +kernel) (by rfl)

private def data1033 : List (ℕ × ℕ) :=
  [(272775373737753735353537353737557735353527553537775535355537373735275735373535373535353737372735353725555753275327555327253335252353335753373727372325572725532323355533572325272353235327333537232725352325372323352723335323553353335325232333533753232327232327373737373737373737373737373737373732, 3),
   (323232253232357735257225327533337232727522337272323575232377373732723235723227223522222332353232757532327373527352737352727353727253535373537372737252737272735252537373537252727253525352735373725272737252737252537272535352537353535352725253535373525252725253373237353535323735333333323532333528, 3),
   (225252532222225322235353222322223352232323523323325253232333222222235232532223233223532322222232235322373777773777373227372227323737257577757732223237377722372737357732273237222235773727377732323722373237373237372722357727372777257727373737257732273737223737222222222222222222222222222222222233, 3),
   (522323235222222332223333322252222353225252332332332323323233322222223323233222325322333252222223223332273237372737323737322235773737772577357737373737323737373727772737357737323737272777323727373777373722273737777737377727277735757577323727257727357727323777772222222222222222222222222222222238, 5),
   (525325252233535522353222223552533522235252522522322525225232223535333223232233323223522252553555253222577732777777773277772777722332777722227722732773323323333272277723227777773333277732222777777327333273323323272723327777722777777777723332277777232232273327323355533333535333555553553355333328, 5),
   (353557555535757575355537373555357557357535353555353557553535353575557535555735553535553735355575777537733223233523752352272353572223532227232327735352732337235372232322252522732333532323272327252733235357332355232323235325252322232223222353232325227223232373232355557575555575757555757555757552, 3),
   (572733232322535333223327225773323323572327277223222723232232725753335352232322732752232757327333732327252735273735273527373527273537272535353735373727372527372727352525373735372527272535253527353737252727372527372525372725353525373535353527252535353735252527252533332333737373733323235323735327, 5),
   (535232232323322222235222535332225222235322523253233233232352323352222222332323322232332233323222222322373235773737273732373577373577222225757735773722373777372222357727273737273727373775772732372737223237373777372227273737757727273577257577377775772737272732222777222222222222222222222222222238, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1033 : span 176 184 :=
  band anchorQ (L := data1033) (by decide +kernel) (by rfl)

private def data1041 : List (ℕ × ℕ) :=
  [(735353577775535557555355537373575357555375535353577353555773535373555557537777735553537553735355555577722237323357723522335252333772773232223235323553357232355335327232325537222532323532523252377227523232322532332532327232322232322532222252353232325255723232323232375757575555575557575757555555, 5),
   (272722327757572732273752372727222752325727322727272732272757722727222727322737772237272737272727327727352725352537552557253555255535275555272527572755555735253735353725252735352555253535252525253725573525355555255535252555552525252535252525253525272527552525255525255737777727375777323737275722, 5),
   (225333232252323322222233222333532223222253322323233253235252332323332222222332525322232352235323222222373577377737777737272227773722273222372577277727773777373777222227373577277732372222357735773727273237223777373732373577223725773727757727272237357725777737372237372222222222222222222222222233, 5),
   (255222232352525225535552233522222553235532223523252232232252322323222353533522323225532322532223233335223322227773323223322327322333277733327777777777773277332327333327777777277772327333327772722327777777777777327332327777332777772277777777772327777777777722732332732353555535535355355353553326, 3),
   (735553535357557553555557735753535355535557735553535377535375555353535357575753755573575353775353535555722732323532375232375235233233352223333232723722755333533233253335523232275272723232333232325233727332323537733237323232533332723232372232222232323272227372323235323235555755555755575555575555, 5),
   (222352222325325252233553322333222225352533322233232522322322525223252225355535225232233325223322232335233227722332232732227773277773332777327777777777777733273323323333277777777727222773327777777773322227777327773323272777723332777777777777777777777777777227777323332323553555355535353553553526, 5),
   (222253222232232323577353335733273737737223535723272227233727232322272737237323272323225327322322572773272737253527352737352735273735272735372725353537353737273725273727273525253737353725272725352535273537372527273725273725253727253535253735353535272525353537352525272525335323532373733353532324, 5),
   (272752272727272737575227325732322727273227325727327232277722277737272727525732322757777237272727275232355535352725352555372555253535253535255555252727352555355755253535555525252755372555253535272525253527355525555535255555252555352727252557272725255525252525372525255525253732575732323232323233, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1041 : span 184 192 :=
  band anchorQ (L := data1041) (by decide +kernel) (by rfl)

private def data1049 : List (ℕ × ℕ) :=
  [(725255735555737353535273737355737252557372737353537573725355775353537277527373737353535773777253775777727252327333523352323552337232335272353272553535323532327232737232525235737332323532535252553375357235323255527232537232737332725535337532333535337253753533323575737255537373737373737373737373, 5),
   (575353555373557553535375555553775753537755755553735577575353777353535775535555555773535377557553557355553235323222333272323253327732323235327237375252523232323332323332333232337552323222355733372252725232723237723732353532357222373372523552322232722735755222223257737232252557575555555555555752, 5),
   (232757222322222753232322535323573332225733273353572327275223372723235727222273233332232357732727232722352727273725352735273735273527373527273537272535353735373727372527372727352525373735372527272535253527353737252727372527372525372725353525373535353527252535353735252527252553735353533323237324, 5),
   (535573537553535577535353755555537757535355577557535355575773537773535375575377575557735353755575535773575237333237323732773232723227323235353222333532325232323233323533323533322522223232323333333332333232327232335332323553323372323337327223523232722253372272325232257752332227575557575557575752, 3),
   (232352223723222227232323373353335733272237532733233723722227232272232322275222337323522323227327222327252527272737253527352737352735273735272735372725353537353737273725273727273525253737353725272725352535273537372527273725273725253727253535253735353535272525353537352525272525335333335353335324, 3),
   (535357537355535375755353537557555357575373555777575373577575535377735353777773775757577353537755755355525335373532335222325732323332333232353732723732523252323232333233353235373222273232323233273237327722523272323575353235523233325235355222753232322222533555227252327277223232355757575757555752, 3),
   (555575537353575353535577555357575573575373735553555573555353535773535575735353535755575375575357535375723232373235273222357233227237723273323337523732323222377257733732323727353522323252553255323537322232223752225232333353323572323275353232523233725272323732322272322232323732323755555555555553, 3),
   (737577735255537252535372737253737372537355525373537375557353535573535377725353525373737352737253735353223532325252757233327532535332753255733272533372723333355533537275523255725255323235737333523252523332353253335552327273723273523235725235333235733533333272323533337332323272323273737373737373, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1049 : span 192 200 :=
  band anchorQ (L := data1049) (by decide +kernel) (by rfl)

private def data1057 : List (ℕ × ℕ) :=
  [(252523233222225522225233252322333553223352222235523555222552323223225225232252322235533332232322533232277777773333327777773272327772277732777733327777777777777777727327733227733332773227227777232733332722322232777772773327777727733227727777777777727777777727777777777777772733277735553553333526, 3),
   (352525252235333223353232252525322222233222333532223222253522323235233235252332323532222222352323322232227372737222237773577372737777737773732273737272737372725777727773727373732223727373732272727372237372737273727323237373727373727373732373577273727772575772237357725777737373737372222222222238, 3),
   (235252523223333322335323223232532222223322235333222322225352232323523323523253232353222222233232332223272737273737372232372722273727273777222777223777273737272577257732223237373222222737372732257737373735773577377727323722373237377737357722372577372777272727373737272727273737223737222222222234, 3),
   (322777273732272727272722277737772757325722772727272727772727323227275727272737277227523732272777375277252535252525355555552725572535372537253555255535275535272725572757553755253755355525252537552755253555252527253727375525555735255735252735552725252737252525253525252727372525255525253232773273, 3),
   (222332323232253533223335232232323322222233222333332223222235322523233235233232352523332222222332323322277772227323237223737772735773737323732373732223577373775772735773737373777372222357777773737273727223777322727372737377737373727373732272237772727773575757732377775772737277727373227222222235, 5),
   (335522323232352222233222232352323223553532255322222533253352223325232252252232522323222533553322325225377322277777733333323277727773323222777332277777777733277777777777773332277332333332227272322777327333327777777277772777733332327332277777333277777277277777722277777777223222727333232355535526, 3),
   (537377535353537557557353557373535352737373557372525273737373555375727353577353535273775273737373535352727555327533755252523273357233523233523572323572723332525535333235323252327572325272357375323235327352527333733552333232557272325352327575327253333555323533353552535333353235755552755553737372, 5),
   (352222332525252233353225333232252523322222253222353332223222233322323235233235252332323332222222332325237373732372737222222323577372722322737773777772237757737372577277577772232373777223777373732277732373737372735773775773237222232372227373727373727273577257727273737357575777737372237372222238, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1057 : span 200 208 :=
  band anchorQ (L := data1057) (by decide +kernel) (by rfl)

private def data1065 : List (ℕ × ℕ) :=
  [(322555522525252332222253222252352525225355332253522222355253532223325252252252232322325222555333522525522777277327722733333323322232722777777777777272333272233327777777777323277277777277777732277777777332333327773222327723233233327777332327272332777777777777777777333227777773222727277732335326, 3),
   (775355577353535357535357535375775353535757575375577353775757575373557757735377735353577753775555575353722732227233722577353232335223325732322532273232723732723732322252323232333232333237373237755232325237573235327572323232323325373237273237237235322222225232222232773772225222323237723522775756, 5),
   (323573333372732523322222352222323277252235373222323222223232373273773232322272357522723235723533373227325372737352735373727272527353725372525372537252537272535272735353525352527252737252727253737352525352737272735373537253525273727252737252737352727353537352535353537273735353525373737273737728, 5),
   (575553555753535353555373575373577753535357575753755573737555775553535757755353557353537555537757575773723232375552355255353232323372753227323252325332322333322235323272723272323732372732353332275322323252332333325225527332523233723532325332372752323522725252323252322232233232323255775735727253, 5),
   (252523322223323232322335352233332322323233222222332225353522232222353225232532352332323323233522222223237372737322737257732223737372732373237373237323737322235772222257577357737223737323737223727772737357722272222257777323727372232373737323737772722372725772737257727322232272577372732323727776, 5),
   (223232332222332525252233333223333232252323322222253222333332223222253522323235233233232532323332222222227772722373732357737373722323727222737777737272232273722257737357725777732322232373777373777373577772732372237372735773777272737373732373777373577223575773577757727272237372575777737373737353, 3),
   (532772272353522323232322572253223752232323227333735733325757232233332223322727232227232322323237533353253737352725253725352527272737253527352737352735273735272735372725353537353737273725273727273525253737353725272725352535273537372527273725273725253727253535253735353535272525353537352525272523, 3),
   (232232323522223323232522333332253532322325253222222532223535322232222333223232332532332325323233322222337272777373735773727372237377737272227223227372737772737372727373725773227322737323737273737773735777775773722373577372722272727372237773737773737322237272737277575772737373577257777373722353, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1065 : span 208 216 :=
  band anchorQ (L := data1065) (by decide +kernel) (by rfl)

private def data1073 : List (ℕ × ℕ) :=
  [(323223232352222332523232233333223353232252325322222233222333332223222253522323235253233252332323332222223577777722373727357737223737273577377737777722273727273737273222372575777577772232372232373727373727322727372222372735772225777737222227372232373732373575773732272727272237372577277737373732, 3),
   (357573232357232357272772532237232722232332522723237327232322572323235327373323232227232227272323222353372735252537273735273537372727252735372537252537253725253727253527273535352535252725273725272725373735252535273727273537353725352527372725273725273735272735353735253535353727373535352537373723, 5),
   (253232232323522223523232522333532233332322323253222222532223535322232222333223232352532332525323235322272237272727223737273577372222373235773777377727372737277737372732223575772777322737773737322237273737277775773722373577372737773232373737323737323735773737257737322575772722373577272727373732, 3),
   (337232323252332222532323232233533223333232232323522222233222333352223222233322325233233253232352325332522237773737322227773777277737373737257735773735773577373727223577373775757735773722372232373737357777773735773777223775777732357737372722372232373777773737257727773727257727377777272737277772, 5),
   (775772727557773575753535353557373755373755553535355575553775553537757755753535575575353775353537575735533323272323272352272325233373235323352233275323237327232327333325237332222723222323532323332323232257222323222352335373233527532223232373332337332355532353232227372323222523232353252323257353, 3),
   (527225772325232253332232323233222223522223253232522533335223332222255525533222532525225223225252232322333333327732277333232232777323333327777223277327272327777777733327223277777777277727277777733233332777777727777733233332777777727777277773333233232732732233327777777777777777233277777777322275, 3),
   (332257777255557535555535353535573535553537577535353755757535757535375577555535355555553537553535377575532353733523232733225723522732732323237227332773232773273323257333252373752227232323232323235323335322372523232223273333532352252327232337232323533323753723235222275723222225232333332223232728, 3),
   (527357537357575755373755353535377575273535575735353557373735273725255737573735753777573535277535353727333725272733232355253753275337352725232753572357232337235723235727235327255353332333232723255523272523353753232333275525275355535723332325372723273523275733252553533533233333333525573333332352, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1073 : span 216 224 :=
  band anchorQ (L := data1073) (by decide +kernel) (by rfl)

private def data1081 : List (ℕ × ℕ) :=
  [(232555235737323232273732222222723575723322223232727272333732223332257235323335222532323222223377227232235372727273525253727373527353737272725273537253725253725372525372725352727353535253525272527372527272537373525253527372727353735372535252737272527372527373527273535373525353535372737353535273, 5),
   (273237352737335353527373557775757355535372555353727372537373775373525553735373725573535357725352737553723532527252335553325232337235323272527352333253327555325332537532725535527233353573335552757232735272733232357353357232725233323532553553723252537232737232357252353332337333353532723233333535, 5),
   (533232372233725252522555322525232332222255222232352525225535332253522222533235552223323252232232232322577722333333277323223327772327223233333323322232723322723277777277277777232777777777777273332277332333327727322322777327333327722772327777732777777332327777277333277777777777777722332777777775, 3),
   (372727373527373353535273735373737373555253735553537772755373737753735755537353737552735353557353557777723235325252723555733252323352353232525253723332533253753273327355325253337252333535533373527552327372527532323553733572325272353233327533737232525372325572323352723335323575353333325232353538, 5),
   (352737552537252572227273237277737775727272777273232575737273257777257272752277277372732272727577227573225252525353555255557255525275525252555353535252537253537255525575725353527555525252757255735573525573535372525253537273525555527252525352757552535373525375525275535272525275727252525352525235, 5),
   (727552327552357573232337335337277227333722232722232327722723232327232322222353233352223323232227232252553737353727272735252537273735273537372727252735372537252537253725253727253527273535352535252725273725272725373735252535273727273537353725352527372725273725273735272735353735253535353727373535, 5),
   (372233372227772777535353555753557775555373535753735357555753575757735553737355535755535553535355735357575232327237333332533322353232533272323532327232223732325752353233723233325237333232525322273737353237573232723232272572753235333222327233525257323233333233553232773232323232723272325237323227, 5),
   (525273523255523575532323573373372227275337572327572323222272232353272333225723232323272273232322722322352537373537272727352525372737352735373727272527353725372525372537252537272535272735353525352527252737252727253737352525352737272735373537253525273727252737252737352727353537352535353537273733, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1081 : span 224 232 :=
  band anchorQ (L := data1081) (by decide +kernel) (by rfl)

private def data1089 : List (ℕ × ℕ) :=
  [(727272337572327532322323235222235232523223335322333323225232532222223322233353222322225332232323523323572777373727223722372727772237372735773737222232372737772232272227223227373777322235757732273232377737377722372737372777273237222235773577372732323737377737223237373237357727357725772577223735, 5),
   (252525232737232533232232323522223325232322353332253332322525253222222532223335322232222535223232332532232272737372722223737323227373737323577372237377735773727373227372737322737372577373727273227323237773722323737773735777727323737223727357737273232372237323737773735772235772737277575772737353, 3),
   (337373332532732357232325232532222532323232233535223533252232323522222233222535352225222233322323233235277373732322732372237773737272232273777273222373722272737323735773732373577223727222225757737273737372232372222373227273737273732222225777732357737377737372232373777273737757577773577272727373, 5),
   (235333532333232732275533232322553322323252532222235222252332325225535532255522222555255532223323232232277727777322777333332777277772777777777223233333323322232777777723277277277332777233327777777777273332277332333277732277772777332333327777777327722733233327327332327777333277777277277777777773, 5),
   (355555353527555525372525272272732272757777727272727372727272737572732273752272727225727572727323272273225273755252527255535352737372535252535272525553537352525372555552537253755255537253555272525352755355535253735355725252757572555253555272527255725553525353555255535252755352727252537272527258, 3),
   (323252725255523253723373532323222353377227527322222372372323722727235333272353572223532353722273232337353735252537373537272727352525372737352735373727272527353725372525372537252537272535272735353525352527252737252727253737352525352737272735373537253525273727252737252737352727353537352535353532, 5),
   (257527272727372527357537357377755373775353535375555273555772735353537373735373725755737573735353757372723573323233737335725272733232357255753275337572527232533572357232355233723233727233325275353532353232723253523272723575753232333275525255335335523532327372523273523255533252753535553233353555, 5),
   (277527372222375232373577373353535773735273737773575353755253537572735373737753735357537353737257735353757532335573323235325252523573533252323572333232525273523532753255753273327555325273335272353335533553527352327372525332323573553372327272333235325333755232525352327372323572523333323555353335, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1089 : span 232 240 :=
  band anchorQ (L := data1089) (by decide +kernel) (by rfl)

private def data1097 : List (ℕ × ℕ) :=
  [(375532737373232722732335232325252332222532323232233335223535252232323322222233222335352225222235322525277372777373727777732372237773737272227273775772737373737773237323735773577373732373727223777272735773737372232372237372777773735773727222227277732357737223222373777373727772237757577273575753, 5),
   (355737552525272325572327532322323233222235232523223533322533323223232532222225322233333222322225332232237322735777777373727373737373227773737373235773737372232372737773777272227372777223725772235757577773232377737373237222737372777773237223735773727222727773737372737223237372722357577372775753, 3),
   (223227752727272722252735753735777773537377535353537557537353527373535353737373577375535573757373575377755532355332323573533572525255323235527573327335737272523255335235523233523372323352723532725535333233323252327372327272357573323235327352525535753552353232535272325352325553327273353553323356, 3),
   (232775575725272723255723225323223232332222352523232235333223353232252325322222233222333332223222253322237373227372727273737272237373732322722373732372737223737773727222737322737273732273722257722372575772727273727372232373727373727277577373722357735773777323237223732373777373727373725773732253, 3),
   (537252523255555353725255733255532727222333272323232352222253575752332323225333733723275737732753235723252525373525373735252535272727253737352725253725352527272737253527352737352735273735272735372725353537353737273725273727273525253737353725272725352535273537372527273725273725253727253535253733, 5),
   (232337573257272525237735232553232232323322223525232522333332233532322325233222222532223335322232222535337373577273727777737357722373735777777223737273727373737377735773777373227372737777737377732373725757777277737773737773722273737322775773722223727372737273232372237323737323737322237257735773, 3),
   (252527375737553555352755552537252772227275732277727573227272727272722377727323232572777272727372732377255252525372527375525252725553535253557253525253525252535353735252557255755255725355725553527353525272735273735373525573555552525255555253525355527252725572737552535553525553525253535272725235, 5),
   (537353525232327252527552327552337553232322233322272727735737237237232332272723733332237322222353237327252737373525373525253737353727272735252537273735273537372727252735372537252537253725253727253527273535352535252725273725272725373735252535273727273537353725352527372725273725273735272735353732, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1097 : span 240 248 :=
  band anchorQ (L := data1097) (by decide +kernel) (by rfl)

private def data1105 : List (ℕ × ℕ) :=
  [(377732332335772222223733373777757777535353575553577557575373735553735355575553555757735553737355535757522532323232223235235232327235353732227222353232233272323532335732323352325252337237532233332255323232725232255732273237753537523232223372273235323252322232323373323335323232773232273532523237, 3),
   (527373722522525272727273725273575373577777553737253535353755253735557777353535773737352737255577373737535327555733235753232357373355252727532323572557332533375527272327533523572323552337232357252353252753333323332325232737232727233555532323532557252553355355235323275527232557232555532725533332, 5),
   (372277323323357737373722333737277727775353535757537755755753737355735353555555535757557357535373555357737223323232357232777232323222323535323733723732325532723237333227323233523337223722332222373572233732723275322775372732377737325232327333223732353332323272322225323233332232353732327237323228, 5),
   (255573232375753335272725233735232253232232323522223525252522353332233532322523253222222332223535322232537757737373577273577272737357737373737272777223735773727372222377735773777222777222737322722377727373725757777323237273737272222273737273227273737373727372722257777373737773737273737323735753, 5),
   (353233273573333222353537373332357722773332523225335225232323322222552222525525252233535322535222225532233277232732272277777773222777773333327777727233322723277777333333232777277777732232723277773327777333277777777223233277773273333277777777727223323332777777773277777332333277773323273223332773, 5),
   (327372332323323357737223737333737277577275353535757537775575753535357535353555775735555577357537353555533332235323232333232375272323272373335325575223532322332523232333273323237523223523372332722373252523232223252327772323732333232373232323537527332333332323272325252773233327532355532327735358, 5),
   (723275523232337275555252727237555232233232232323322223525252322333532233332322323233222222532223533322273737757737373727773727777737372737372237322777373737273727373737373237273777372727377737777722372727373577257727277737323737772237273735777777323737373727372737773227372237773737773735773735, 5),
   (322737322737373227253222373737323237352737335353577373557572737353555375575353757277537373755373555553723252553552323233553235537332323532725272335573327232357233323252727352333255325553325532557532525335727235353375337572537232735272733232357375355232727233323332753553523272555232757232357238, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1105 : span 248 256 :=
  band anchorQ (L := data1105) (by decide +kernel) (by rfl)

private def data1113 : List (ℕ × ℕ) :=
  [(573377773223232232277233333332723233225777727577553555573535353557353555373575553535355575753575573735533223732723752233232253232325333325235373222323222357332332252553537323322353233323255323332325532323233357252223252323232337532333332777352323232372233377227525732723237233732325232373352332, 5),
   (757337332337323223227723333333322323277577772777577357577353535355735357537355755353537555555355555353523273323252332772723255723232332522373335353232325337555235523233333732332252322732327332753232533532223333222272322232373237353235333275352232323233253232327572353232323773333237733235552233, 3),
   (323252755252735352525232555555535252557532737327272723732223232323223737735737272323232233233357235257252725272735372525253735253737352525352727272537373527252537253525272727372535273527373527352737352727353727253535373537372737252737272735252537373537252727253525352735373725272737252737252532, 5),
   (722223372323372253333322235323535533233222235555252522533322323232552222233222232332323223355332235322522333233332222772727777777777777277772333333322272772777777327772733333323277732723322772772327772333277232777777777777323277327327333277777272277777327333277777777277777777733332277777777778, 3),
   (533232527352525575525252325555535552525553325575273232235327232323232757577357223253232357732373372327253527252727353725252537352537373525253527272725373735272525372535252727273725352735273735273527373527273537272535353735373727372527372727352525373735372527272535253527353737252727372527372523, 5),
   (525353557253737252527375535555555352735552535252525227273237275727277727272777272227572757273232277277752525352555552555252527352525375725252725353555253535255525253527252535353535272555253537253725555725553527555527252735255735573525575555572525273537255525553527252725372537352555355525375522, 5),
   (555532325255525273735252523253535355525255533253552752322373272323232327375753372232532323375373332233353535272527273537252525373525373735252535272727253737352725253725352527272737253527352737352735273735272735372725353537353737273725273727273525253737353725272725352535273537372527273725273723, 3),
   (555253535572557572525273735355555553527375525372525227272732322727272732272727772772275727275237573727352527255525353727352525273725275557252527255535352757352555252555252525553555352525352555352537255557253557255535252527552757355755253735355725252737552735253555252527253725353525555535253732, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1113 : span 256 264 :=
  band anchorQ (L := data1113) (by decide +kernel) (by rfl)

private def data1121 : List (ℕ × ℕ) :=
  [(733537222233353233725223333222353735372332327222255232525223535225232525322222532222325523232253333522232777723332333277227777277322277772722727773333332723227233322777777727333333227772327732777732773322773333222332777777727223233272773323333277777773227773323332777777773277232332327777773278, 3),
   (737273575252737255237373752257527272727372527372537357375775373725353535375535373535377735353577373735372733535725572723532735353323355323235735335727272733232335255753253357372525232553372337232355235523235725233327253353532353232523275723272723353733232353255525275337533723532327372523273524, 3),
   (253727552323253723253557552523232527272755232737233535323235723532232522733373723223723232732272373232337273535372737272535273737352537352525373735372727273525253727373527353737272725273537253725253725372525372725352727353535253525272527372527272537373525253527372727353735372535252737272527355, 3),
   (535255525353557255737252527375737355535352735352535252572227273237273737273227272277272752377737273227352535252525552535552755252525552525573725252525353535273757255525255525252535355535252537253735253725355725355527555527272535255555555525353555372525255737255525555525252725572557352535555524, 5),
   (777322777257723373323223232232275733333327722777777223225775753555573535353575353575373575753535357555532353572225535773232323273723232552232322773723333333252323237322532327257553235323572233227323222325532322237325232335272523232323332332232323532525752323232327235372252723332323233233532373, 3),
   (777732333225757337777337772723377573333333273773272722322575555357575353535357535355537375755353537755773273332272273552353252335227223255223232537722553533375232322535372233223222353532377277327332323232533232373732323732323252322232323235773235353223355232325233553733727352273272323535353233, 5),
   (252535253525353757255557252527375737555555552757352537252522752277732277727273227272737272232277737273355552535252525552555552755252525552525353725252525355555253555255525255525252535553535272555255535255525375725355727553527252557273755353525573535552525253537255525553525252725552535352535535, 5),
   (722275323232357527723722523232735553253733353252773233523232323253222253232323225333522353325223232332222237273775773237323737272227272737322737373232272737373777373732377727372732273737372227273732373577373237372722372737372727273577373737373237223735772777373727373222222577273235773722323735, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1121 : span 264 272 :=
  band anchorQ (L := data1121) (by decide +kernel) (by rfl)

private def data1129 : List (ℕ × ℕ) :=
  [(233232227537552222332532337335333332223332333323323335225555323232235352232325253222225522223255232522233332773327777733323332772332277777777722732227322233333277777777777727777777323333327332223277332272327732777727777773332777777272227327777732733332773227777777733233327777777727777773323323, 3),
   (727353777372737252527372527373737272525272727272225273575373572727753737353535353755752735257757353535352727233525535335273727235327375733235733232335555335272527532323552557332753355727272325533723372323572337232355272353272753533323532325232735232527233757332323332535252533573355235323253524, 3),
   (272533532557273723232557232557573525232325272725352325372355373232337333357277272732222232722232327277337272725372735353727372725352737373525373525253737353727272735252537273735273537372727252735372537252537253725253727253527273535352535252725273725272725373735252535273727273537353725352527356, 5),
   (722232575773222277577377737233232332335773722222233373777772777535353555753775777755353735573735357575552323733223732523235323532327332323225523277222232323235353532732722373232753232323733332732323372377572373232732235333237373222222232552335553233553532323232325222773237373272322235725327324, 3),
   (255355272533235323323735237237232325753235232333232527232353232325252332222332323232253333223533252232237322222373237272577377722357737777727372777373727277577223737773737273777273727273222223737773237273737273577373732373577373775772735773722373732373737357777773735772232373777322732357737373, 5),
   (323335722223323232352532723727523232755575523235373257253235323232325233222233232323223333522353525223273732373737273777273237322235773777777737277737373227757737223777373732372727372577323737373777323727373732372737372737357722372575773727373737223237372237272777373577373237377577273235773732, 5),
   (523225237252275237732222335532335757233332223332323723323375223725523252255352232523233222225522225235532322333327723327722227773332772327772772777777727232277733333327227277333227232777273333332332223322332322327777777733332223332777777777232327727733233327723232232277233233277777277232777775, 5),
   (255723532725233755575323252735252755552525232535355535252537332535327222723537223232323273722333737223237373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535273527373527352737352727353727253535373537372737252737272735252537373537252727253525352735353, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1129 : span 272 280 :=
  band anchorQ (L := data1129) (by decide +kernel) (by rfl)

private def data1137 : List (ℕ × ℕ) :=
  [(737777577377777323327257573223323222727233775733333333223232775777775557553555753535353575353575373757532323223333732733222522735353732523777555232353232327352722235333372323277357332355273753733323322253273323222327732327232322235322252723252323332332232333232272322323252372533337272523532524, 5),
   (352737253525772537373737757727372727373732272777223737372777373577373353535373735377737273535353735753725353753252725532723333327232727333723232337332335355323235325272523373533272323372333232725273523332753255753275327575327253357272333535533575527572325552527532323555753572325272333235327537, 3),
   (353725253537272535253525353737255557252527373737555535352737552537252772727277732277737277727272737272325575555253535572555252525552535352735252525352527375525252725353555253757255525273525252535355555272557253555255525575525555527555527272755275535375525375535572525255737275525553527252525535, 3),
   (373372325335523225323232352535523372723232727553773733333255323235323232525253222233232323223353522353222737373732372237273775773237272235773727322737277737372727773237223727373577377727377727323722373775773732373732372737373237372722222577273577373737222737372237323227373577223222372732272732, 3),
   (325273323322553533523272327535733273753232375775537272527233737232333232232323322223525232322333532253373737777777223737272237272722372237257737373727773577777737357737222237322727223735773727372222222735773727222727372737322737222732223725757727323237323722322222273737273225773722223577357732, 5),
   (323335723235357252753232323553527237237232325352235235333232573332355232325232332222532323232233533223373227373737272237373237272577222722372737773227357777373732322727223737773737323777773777277722223737773237273737273577373732223727373775772737273737372232372237373232273737273732373777272722, 5),
   (252555372525353725253525352537375725355725252757573535555535273555253725257322727323227577737372727525727252557573725353555253525252535255555273525252537252737572525252555355525555525552525352525255555575525253525355725372555352555372555352725253727555555552537353557252527375725352555352725235, 3),
   (353735532737235327272355355553232527552525375525252325555535372525555325355522752235352232323233257227235352527373735272727352725353527252727353725252537352537373525253527272725373735272525372535252727273725352735273735273527373527273537272535353735373727372527372727352525373735372527272535255, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1137 : span 280 288 :=
  band anchorQ (L := data1137) (by decide +kernel) (by rfl)

private def data1145 : List (ℕ × ℕ) :=
  [(527332322372322523227225553523222233373233273373333222333733327332355522233332325225533223232523322222227777773277777233333277777777723277777777732777322277772272777777723332777772777732777773277227333333232772332232777233223322723332777333277777727772733323277773333277322777777772773333277775, 3),
   (525252555372525353727253525352535355725373725252757353755355555275735253525277272227373227272777322727255527252537355725353537253527252535253555255525252755252757372525272555553525555525352527552525255535575525253525555725372537352555372555552725253525353535352555555537252525375727552555352722, 3),
   (272777322223277577732575773237777577233237232727332335773737222233373777757777535353755553755575575373523752523232373772353732723332322235323533522732323233723253533232327235323332753372353232253252323335372232523722377732332235375235377225373272722222257735273232523333323232757532233233353228, 3),
   (253557353533253523532527233535555323252535252557372525232555355537252557532535572277223532723232323272335273535252737373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535273527373527352737352727353727253535373537372737252737272735252537373537252727273, 5),
   (272525252555372527353727253525552535355725353725252757353755555555273735253725257522227325727775757275227255525252535555525355555253527252535255557275525252737252557552525272555555527575725352525352525255535375527253525553525572557572535352755552725273725355557352555355557252525353525352535355, 3),
   (322232322777772227772737777727327725772322327322272723377573333277772322777577777775555355557353535355527237327223753232325537373253335252333573373272372335723272323232732272523337335232322535755235522553373232322223323332325332573232253532223533525222323232373235753237333237372232327232233338, 5),
   (732222727323327377775773777772727777577233733232232322322757333333327377327257727757577535755735353535552225332522757323232553737325535723233353537327237772252323252323222773275353537523232323252223732323737323235322532333232233275323232323252353222527232223232323752323237323373723232323535334, 5),
   (235727355537353327572353272723375537532325255525255755252523255535353725253533255557232272323522323232225353527353525273737352727273527253535272527273537252525373525373735252535272727253737352725253725352527272737253527352737352735273735272735372725353537353737273725273727273525253737353725255, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1145 : span 288 296 :=
  band anchorQ (L := data1145) (by decide +kernel) (by rfl)

private def data1153 : List (ℕ × ℕ) :=
  [(253527252525255537252735372727352555253535372555572525273757373535553527375525352525752272732772777375735272725552525255757572555555525352727253525553727352525255725255557252525253535352535572555252555272525553557552525352555552555255537255557273535272527372537553755253755553525252755552555275, 3),
   (233323732323232525232335252333372327232537572325352323235735523725272723253523255323223232332222352325532357577377577373727777737223727373727272237373777323737357777357732273737273737373727772737373577357737373737273577377737777737273732273722272737357727277577272232373727373777373727277577353, 3),
   (252735272525252535372525353727273525552535375725575725252737553555553555275735253525277222727373227377735552725253725252557555725353555255525252535253555273525252537252557552525252535353527555525352527352525253555373525253525555725572555372535372535352525253527555557352537355557252527353527355, 3),
   (227522233352537573523732223232252257237752222333532333327733332223333353373323327223255525232235552252377727777222777723233227777327777773327777233323332777777277722777772727777777233333327777322277777732777323333327327223322277277777727777732777723332777222277732333233232777777773227777277223, 3),
   (352527352725252525353725253537252535255525353757255737252527375737555555552737352535252572722272732273255373527272557252525355735255555572535252525352555552735252527572527553525252725553555273757253525253525252555353555272555255755253525553525555725355525252735255755373525373535372525253535238, 3),
   (353232753272323232333552323533525275323732355335723235523232775575533332373253323235523232323253222253273737377577273575773237373577222237273777273222323735773732272737277737373232272722372227373727377777377577772222373777323732373577373237357722357737222727273727372237377737223737277777373573, 3),
   (372537357737373737372732373527323535273727357775523725273737375227752727272737252735753735737773537375723232327533355235357572323235527272357275333372537252333253755332335332323353733572725255323233727573327335737272723253335235723235723352323352523532525535353235323272327552325272337555323258, 5),
   (255325352335255735555553275523332527233735375323252735252737552525232555353535252537532535527272223233337373737253535273535252737373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535273527373527352737352727353727253535373537372737252737272735252537353, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1153 : span 296 304 :=
  band anchorQ (L := data1153) (by decide +kernel) (by rfl)

private def data1161 : List (ℕ × ℕ) :=
  [(723235323532373232323272353233725533352232523255237232555332323372555372525252337552325332322323233222257777772737257737257737373232272237377737357577223737377727373735777737323227373577373722357777272237357735773722372227372722273727773727222777222227273735772727772732373237377722377737357727, 5),
   (273277577757733273227322222777577777725723237777577233237377777332335772237373733373777757727535353575532733752353232523352223235773532353737723732727232323537325232323233323233775232325232373232323752333232573252323732375232523772322772332232357237355253373232523552727533773232533532223232328, 3),
   (523255327572335255557573533253723332727235555555323252555252735552525232555555557252535332757572722723572537373737253535273535252737373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535273527373527352737352727353727253535373537372737252737272735252533, 5),
   (373737757727757737772777777737777727377775773327757573223323372732233777233333332737727775777777557573723552323232377272753222272532323237333232573332222537233532323233557232535232327375323332323722323222337532322255353335323722753235323253323532325233323232377272523252323732332732373532327328, 3),
   (272557233323235325232323235337232553372327332323235255272323552323273575332353332325775323332323232525237222737373722272732357727773737372722373577222727323727373577372732273577773735777727273737222737372722277737757732372237222732373237372737273737272235772222257727357737223737323737373577272, 3),
   (725552535233733253537375535252537332525335325352555232325552325573555252323272527275523255523573532323252727352525252735353725353737252525372727253727353537273727253527373735253735252537373537272727352525372737352735373727272527353725372525372537252537272535272735353525352527252737252727253735, 5),
   (737272527357737253727373737223527357535272725373737352527273732273737272775273722373727323735273733535733525235555555523333325533323273755332725255327235353252325253357232323553323375753232353272727235555332723235523332327252537233325532755532733255733272533352723533335333737253723255525275324, 5),
   (535333323232227322273555335233723727222232222255233372222332532333277333332223735373753323323223522525532233332227323232777772777223227777322333277773327777733323332777777322777722772777727777233333327777777777732227777323333327327223272327272332233227733332223332777777777777333232733233327775, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1161 : span 304 312 :=
  band anchorQ (L := data1161) (by decide +kernel) (by rfl)

private def data1169 : List (ℕ × ℕ) :=
  [(552557273725352525352725252525553725273537272735255525373737253537252527573735555555552755352535252772325275535253757573527272535252525553755255555352535272725552535572535252527572527573725252725355535255755255525255527252555553535272537255755253725575725353727553527272555273735353525355535337, 3),
   (253735252327332555235725573535355327352353252523553555332325273525275557252523255535355525253533273755325253727253737373725353527353525273737352727273527253535272527273537252525373525373735252535272727253737352725253725352527272737253527352737352735273735272735372725353537353737273725273727253, 3),
   (752372227252735273575372737373737352735753527272537223735753227373227373732277577222237372732373777373732323352523373735552333532553532325575753252527532523533325232527535523232357332335573323233325272523575753272323372353232525275723332553273553273327353327255335272353535553555727572325352724, 5),
   (233523253327332553235223232323232527232357273353572325232753577327353323233527323725272723773723233323737373577223577777727372727377727372232322737222227373727273737373725773737357777372777773737272222373577777722373727357737223737273727377737777737773777272237272737357725777732323732373727373, 5),
   (253333523323237522227222232332537232232752232372522523372322223335323332723333322237333533733235552225333227777327777322777777777732777727777323223333332233277777333232777773323227777727227777777772333332777322773327277277773233333323277777773277777777327272332777233277777777777323332332332322, 5),
   (232357232553525322332337233323232327273323322753535523272322525733253573232337353235272527232535232233222373735773735777777323575773725773737773227373737773735772722373737773237373577273732277737357722373737273227223737323727373722373237273727372727377737777722222577223727273227273237773737773, 3),
   (535572535552723253325552357253757553533275523332727235735355323252735252755552525232535355537252535532537325252537272537373737253535273535252737373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535273527373527352737352727353727253535373537372737252733, 3),
   (737373727372737773575373527373737373727323735273235357737273577755237252737372227277527272727222527357573737353733252553232323255353352333355523232335252523352533335725552523532757555323575323233537335725252533232357273733273357372725232553572335232337233523235727233327253353332333232523253724, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1169 : span 312 320 :=
  band anchorQ (L := data1169) (by decide +kernel) (by rfl)

private def data1177 : List (ℕ × ℕ) :=
  [(373737222737322232372537352737373737372732373775773535273727372525273725273737223225252727272722252737327373737553325253323232325533355235357352323233725272335275333572537252333273737332337532323375753572525273323235725555327333737272523275357235723233523372323372723332527335353235323272327338, 5),
   (337353735255725552537233553273537575757252557332525333325552537232325352325375735252323272725275523255772353273737352727352525252735353725353737252525372727253727353537273727253527373735253735252537373537272727352525372737352735373727272527353725372525372537252537272535272735353525352527252732, 5),
   (722323232573235725552333232753252323232333352325535525233323732357373723523723232525533723735333252723723322222323227222227373737377577323725773237373732372235772225772722322235773727772735777737357777773237223727373732372727372727773722373777323577373732373237357722357722377577273727373737377, 5),
   (725373737372737272232357537352737373737372732373775773537773727357575273725323737375225752727272722252773557373757353325255323232327533335233337372323233527272337273333552555252353255757532337332323575753572727275323235525575327335735272723273337235523235723352323572723532727535353233323272323, 3),
   (755275535352537552723255325372357255557375553255523532525235735355323252735252735352525232555555557252732357332325252537272537373737253535273535252737373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535273527373527352737352727353727253535373537372736, 5),
   (553525373555253535252327532755235725553537555327552333252723575535532325255525275537252523255535555725533532253232525253727253737373725353527353525273737352727273527253535272527273537252525373525373735252535272727253737352725253725352527272737253527352737352735273735272735372725353537353737258, 5),
   (722737272777333777233277777577757777777777323777777577732725773237277577233237232732332335772237222233237757535757323232223732737325253222223372523235537752323337723532722233323735322732323225323252533232325235373532535722353232533272323535323732523352325322325233723233353253373222225572325233, 3),
   (535255725252527352557273725352527352725252525353725253537272535255525373757255737252527375535355555552735332372737252525253535273735575527272535252525375557255555372555272725352555552535252527572527353525252525553535275537253525253525252555555555252555253555255725375525355727553527252755255754, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1177 : span 320 328 :=
  band anchorQ (L := data1177) (by decide +kernel) (by rfl)

private def data1185 : List (ℕ × ℕ) :=
  [(757732372727773337322332727775777577777727323237777775777777257777377775772332373777323323357737222222357377575355573232322532327537537332225232722232375222223332327232325272333232322255323232727232333552323222353733323777223332325532723233373525325235223572223752353332333722273732525275225233, 5),
   (537352537252525273525372737253725273527252525255537252735372527352535253735572537572525275757353535553725373572772325525252535552737355755252525572725253735372555553725552525253525553725552525273725273555252527255535552537572535252555252525555557552725372557352557255537255555253535272525552753, 5),
   (753235555273735352557352723275327572357253737353553255523532527233755555323252555252735552525232535353732257337322533325252537272537373737253535273535252737373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535273527373527352737352727353727253535373536, 3),
   (323533323222323232533232525372352232253272323232353372322533523275323532353537523252723232777273723532732233532223322222277777373777373737222727273577323237373727223737323727257737273737273732277737272737372777757737223727373732372777377732272237373777323577373727373237372737372737372577273722, 5),
   (223522253332323537333373335323322232722733235525573223577225237222225337522222333532332353333332223533752532222553225535277777732777777277732722223277777732777777333277777777772232773332722332273222777777727777777233333327777772333227227777273333332327773272277777327733227733327773277777777772, 5),
   (737357527372537373722273727222737253735272237373737273237357727353577372735777552372532373722272525272777237775737357737353537532725532323232733535723535535232323372527233725533335255725233327355533233533232337573355272725532323552535532533553527252327335523572323352337232335252353272553335324, 5),
   (323232552232753232323572327235573273323552323232323272233235727235357232723225755732737532323775737352522222257332223322223737357722357732323235757737757737377727772222372722372727373722377732373737272737322727373577373722372777273737372737273722222232372737773777773777377777373775773735757572, 5),
   (337372522225532325332533555333323552275722573232735253223225225237252277735752222333532332723533332223323232532222353223552772777733277732323232772223277773233227777333333223327777733322777777777322777777772777777777233332777777277333232227777323333332327772777277322277733227727777777777777772, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1185 : span 328 336 :=
  band anchorQ (L := data1185) (by decide +kernel) (by rfl)

private def data1193 : List (ℕ × ℕ) :=
  [(272323233733233523232327532377275723552322332523232323233723273337232353232323555557233727232325275253325232522553522233222222777272237273737373775757737273232373737272237373237257732373222372737322727357727373732322732223737773735773777273777273237373722273237323737323732373577373727223777253, 3),
   (327232323575323532323232753237525372333232233252323232323352322333522223323732333377523373723232735233332325252255332223322222322777222227373737372727273575772737373727223737272225773237323735773777322735777737357777757737223777373732372777377732323737372225773727373732372737373222372737377722, 5),
   (373332272777222737323227333777233323277577772233277727773772777722232727222737277577233237233232332335737575777555737755735557323232353732355333553222223252723232722222373735723532523235323737325732323255723235355232327237333332373352373232373232323537327232523352335322335232535233372233323228, 5),
   (373727373735253737773737375237372725273527372537273737372235273725352577253722373525322737322737372727375775757773755573775373723232357252357355737233353255353232557375325252753272333532523252533552323233553235735332323532525252335373325232337235323252527372333255327573325332757532527533525278, 5),
   (555572555573323555525353557253535272325532535233527353755355325352333272723575537332325255525273757252575733333333223233533723532525253727253737373725353527353525273737352727273527253535272527273537252525373525373735252535272727253737352725253725352527272737253527352737352735273735272735372723, 3),
   (323332723232357332353232323275323772737233323275327232323237335232753372727532353233335272373552323253553355232325222353222352222232277737377737373722272727372577273737373237223732372575772232373577222777773577773737272777322222377737372737772737757732223737222732373237373237323737323737272232, 5),
   (733332737772775773232777777772332333737377577777577373232323327372777273777757733272577233733232232322375735555555557755555537557522335223537323232323732725232722253323232533737323737223273322332327235755372322272323272275273333335223232353722723722773237353232222532533232553223323237323252324, 3),
   (727272737373735777737253737372227375237323575373527223737373727273737773235352737273725755237253237372277725277237523752323735573737573553252553232323255333352333375523232357272523372533535725372723532535375323573323233755333527272753232337273553253337572727232753372335232355233523233727235324, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1193 : span 336 344 :=
  band anchorQ (L := data1193) (by decide +kernel) (by rfl)

private def data1201 : List (ℕ × ℕ) :=
  [(753353535255737532335552755373525373527232733255723552735373755532555235325272337353753232525552525555523232573333333332323333572353252525372725373737372535352735352527373735272727352725353527252727353725252537352537373525253527272725373735272525372535252727273725352735273735273527373527273536, 5),
   (332222222332727777577773577323233372723332327772775773332277777222277757723272722322227757723323723273255757353777577755573775773555732323227353225235275322272322252323255577232353252373222223532333232253232325572323575323232323737323272577235323272327232333232533222325237552235223553523235258, 5),
   (525333555572735555323353527353535253555272325532755233525575737355325572333252523575537332325253525255532232773733333333523733732253232525253727253737373725353527353525273737352727273527253535272527273537252525373525373735252535272727253737352725253725352527272737253527352737352735273735272732, 5),
   (737253555352725252537352557252525275525572737253525253527252525253537252535372727352555253737372557572727753532723333333327323777727327525252535352557353555272525552725253537372555353725352727253525355525352525273525275737252525255555552737572535252555272525353537352725372555372537255755253553, 5),
   (552557272725353757572325572357555755275525352557235733253537355735272557532525533327372555232325352325223533232572232722273322223272353273737352727352525252735353725353737252525372727253727353537273727253527373735253735252537373537272727352525372737352735373727272527353725372525372537252537257, 3),
   (353333323353373357332222572322273753333233333232222537227332235223235237332232332522357333322223322323753333222222223232323322223532253533227272333277773227327777727777232332323223333327777777777327733277773277727777727727777777777333333322273223327277327772733333323277727773277722777777777273, 3),
   (252737253555552725252535352535252525273525372737253525253527252525253537252535372527352535253735372555237325773532723333333327373322727573525252755352537375735252725572725253757572555553525352525255525553527552525255525255535252527255555352757552535252735272525553537352725352555372535253535255, 5),
   (727332277723722332777777722323727777733222723332327757775772777777732377277257772757577273777757723323775555755757373757577775573755553575532323272323227577775323232353222323353275233373272333232323532373732223232322322323255223232523732323275273235323253327232373232723232355232322237723522324, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1201 : span 344 352 :=
  band anchorQ (L := data1201) (by decide +kernel) (by rfl)

private def data1209 : List (ℕ × ℕ) :=
  [(252327752333333327232323555323272323232753237527372355232553272323232333552327333525275323332353333523353722222237333332323232233552223522257777777222227373737377577273725777737373732223737323775773237323735773732277737277737373232257737373777373732377777372577273737372227323727373732357737352, 3),
   (377732233727333332223227257727777227777723323322372225777777323732277732773777772737777732277775772337357577555575755375555555577555575377575752535233352232323232723233323233523232325337323273335252733553373272353352723273223232777552253235325232323237353233523777373732372227325532327332733257, 5),
   (272537372737272727223737357527372537373722273732223237253735272237373737272737352577353527372735777527252775737375252753252377237573237353737373757532725532323232733535723335555232323372527233725335357255725233327575753235733232335555335252727532323372735332753575725252325335723572323552335277, 3),
   (537352527372535355527252525353525552525252735255727372537252535272525252535372525353725253525352535353773353373732735327733333333273733277273275252527553527355537552527253727252557573725355537255527272555253557253525252537252735572525252555355527573725552527352525255555353527253525575525572533, 3),
   (727232232232227333277377732257727277227322722773337373775777777272227772733273777772737777577332775757377557575575575757375555555577555575377555722577232372232323237327222323273353232323235353277337232523255373252327737723222723232227252773235327232327237227232325375333732322275325732327232234, 3),
   (235325255725273335555727573753235555253555552555352723273327372337275735555553275523332527235755575323332333732333352323222333333333237337337532325252537272537373737253535273535252737373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535273527373527355, 5),
   (335275553237553232527235323232255232733232323552325237233275323522323232323252573233325733337232723233332522332322222335335322723222253332225322223737373222373227322737257737757737223227773737377737372577373737222732373735777737277777373577222222373232272237357737273722372227357737772232273722, 3),
   (252333252755252753555535273737332335552755355725375525232733253523352537355755332755233325252337555753322322377327373723227573333333332323333223353252525372725373737372535352735352527373735272727352725353527252727353725252537352537373525253527272725373735272525372535252727273725352735273735253, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1209 : span 352 360 :=
  band anchorQ (L := data1209) (by decide +kernel) (by rfl)

private def data1217 : List (ℕ × ℕ) :=
  [(325233325255525273355355725373733235755255755372535352523273325572355273535353533253723532725235755355373732733232533322323222333333333232332337237325252537272537373737253535273535252737373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535273527373522, 5),
   (352725353227372727353722372737373575373777373737523722272527377735753727373737223527357535272725373737275257737555237373777755577777757725557372537372323233527235535555723333327533323253555332527253327233333252327273335232323555323575753232353272725233535532723233523332325252737235325332555377, 5),
   (335525335527232775235333232723232332532373232323277323372555233723233325232323233337232733552527332373323535552233572222235355355232323227553222332222232277722377737373737772727372732273737372722373577222577323732223577377777273727273737323227273722377737357722272737772727223737377577373237353, 3),
   (753352533572523272723337333272323233533237723232327232337253723532323532523232323735523223335252233237722353552225357222225373533525232522753522235222573232273737773737372227257735772732373737273737372737757727377737357722272777372777373732322727373737773737323727773777323222373722257735773736, 5),
   (273537273537572527572535353527252525373525572525252755253727372535252535272525252535372527353727273525277772733373353725737735327533333333253333227273225252527555527373535552527253725252537375725553535253525252535253555253525252755252537372525272535553527355525552527552525253535355527255725335, 3),
   (732723333725353323272327272723732323273523275323232335232773722327332355233323232325232323552323333723372225353332253332222253573333252327223237222332222373737322237323232323575773775773737777727373737772235757737373737757737373732273732322737372722372237277777373737323727373722377737273777377, 5),
   (272573552733575223257723532333272323233253237523232327232335253523532325332523232323333723233335222733725222333552225353222222535333525232522555322235222373232273722273737373777273237273232373737273737373237272732377722372737777777372777373577272727373737773737273732272227273237373737772735773, 3),
   (722222732357732253737273727272737373737257737253737373727375237323575373527223737373727323735772735357773737355557573732573737575235323772373752323735373735555733272533232323273333572333555723232357272523572533333727352523332735555323355323233737535525252553232355253733275355372725232533572353, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1217 : span 360 368 :=
  band anchorQ (L := data1217) (by decide +kernel) (by rfl)

private def data1225 : List (ℕ × ℕ) :=
  [(323237723333525573323555322272523232323233223275323232377232773575322532335233323232327273323372553535322272223353232253332222235353537222525223735222332222373737322237273232273575773775773722323227372237773735757737372222273237373732273727777737357737223735777777373737323727373737223235772222, 3),
   (253525255325235325275525273355355727575753233535275557552557552723255325372335275557575553275523332527323733373222232332732732372323257333333332257335322237325252537272537373737253535273535252737373527272735272535352725272735372525253735253737352525352727272537373527252537253525272727372535253, 5),
   (327552725332723532527352527535555372757575323353527575735255735272325332557235727575535353325552333252522373333337373223373253532232575733333333225733733753532525253727253737373725353527353525273737352727273527253535272527273537252525373525373735252535272727253737352725253725352527272737253522, 5),
   (537252727553725353737252757253555352725252537352555252525275525572737253725273527252525253537252735372572732332727275372337337323273732723333333575333323727327525252555552535553555272725552525253555352535355525352727255525555725352525253725255537252525255535552757372555252555272525553555552724, 3),
   (373725272735372735373725273725353535272525253735253525252527552537273725352527352725252525553725253537527273733373727733733537232327373277333333332735332575232252525253555275555555525252535252525555755255535352535272725552535572555252527572527553525252525555535255535255525253527252555555555236, 3),
   (327722323723273777273777772322273333323777272575773322322732227733223737757777773237273232332737277727275773555555535355775555775755757553555555555775555753575757252372353752323232322232733252377332323237353532573572225237333732223372552232232232325573523733323252323232353722337255753532323528, 5),
   (372532373737273235773225372227372727272237373575273725373737372737273777372537352722373737372732373777377275537723735753257373257373752572532373737375227373527373755355327273323232327535335235335372323235727252355275353372755272333255757532355532323573553552727255323235527575325535555252723238, 3),
   (535232535353527253325252355352535252527355535572325572337353755253525352537233533255557375755252557332573323577352332737223372223353333232372252227253322223272373273737352727352525252735353725353737252525372727253727353537273727253527373735253735252537373537272727352525372737352735373727272523, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1225 : span 368 376 :=
  band anchorQ (L := data1225) (by decide +kernel) (by rfl)

private def data1233 : List (ℕ × ℕ) :=
  [(322737233233333777772223373233227772222232777777757732372777273337273777777777277577777727277722227777257553537555755773737555737555555575737375777775557375555355553232327733322575522232323237223232337535223335332235327272353232357253323232572232573532323272333337325737723732322332223237333228, 5),
   (255755232755252553252353252757252533555557273537332355352757355725375527232733255523552735573755532537523222752235333333737323332322323523237373333333322323353572323252525372725373737372535352735352527373735272727352725353527252727353725252537352537373525253527272725373735272525372535252727253, 5),
   (527373775273727323527253527773727273522373727373735753737773737373237222725273777357537273737373735273753732353557377737752552375552373737775575775777573775773725373723232337252357355557235333253333232735575327252753252353532523272753352323233733233755532323332527252335353325232337235323272722, 3),
   (537252535372527275537273537352527372535553527252525373525572525252755255727372535252535272525252555372572757373227323332272733723373377727535327233333332773733227273225252527353525575557352725255727252535573525555555255525252535255535273525252737252737352525272535353525555525552525552725255534, 5),
   (273725255737252727553725353755252757253555552725252535352535252525273525372737253525273527252525255537357272752322737333237277337332352272773532723333333275333325722772525252755352757373735252525572525253755572555353725552527253525553725552525253725253537252525253555352555552535252755272525576, 3),
   (322372323375723272523372753553523277523332323272323233253232323232325332325255723372322532723232323733522233235232332225222353555225355222223523535325232522353522235222577727773722273737373777273235773227373737323722357737757732223237372737323227372777373732277732223722273737323727273777323232, 3),
   (537232755552327572725332723532525572527533555552737553323555525373755255735272325532535235527575557355727352232252272323333357223233373253335232323733333333522733535723332525253727253737373725353527353525273737352727273527253535272527273537252525373525373735252535272727253737352725253725352523, 3),
   (275523273755232537272533272353252757252733553555275557532357552755553525375525232553273523572757373755222732723222752235333735737322357325353223232223333333322323353222333252525372725373737372535352735352527373735272727352725353527252727353725252537352537373525253527272725373735272525372535256, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1233 : span 376 384 :=
  band anchorQ (L := data1233) (by decide +kernel) (by rfl)

private def data1241 : List (ℕ × ℕ) :=
  [(552525372525553725272755372735373525275725355535272525253735255725252527552537273725352527352725252525227722727377227273233572727337233537227325373275333333327732332272727552525253535253737355525272557252525573757255535352535252525552535572735252525572525553525252525355535273737255525273527258, 5),
   (723555325573723253735352525332725235555255725272555373537232557233557353525572535255723553325355757355522733732252332322335253722222332222333333323222225252723332222352235327373735272735252525273535372535373725252537272725372735353727372725352737373525373525253737353727272735252537273735273535, 5),
   (352355532537572325575535272553252523573525552727253555373523273723373755352735255525552335332535553737272723373575233232253327327372233222233732332325722722222233222232723532737373527273525252527353537253537372525253727272537273535372737272535273737352537352525373735372727273525253727373527375, 3),
   (232753235333232733532323572533552337532377732327272373232323522325532323233523257333732253233723232323522225522235253232352227222533353227375222223357353322272322573522253222237373732373732272732357727372727372227777722372227373577272237222227273737372727357727273737272222223577777722373727353, 3),
   (323273323325323275573232327252332255753233553252727237323232337232553232323552327237333225323552373232722222332223325323233222222253537522235322222523535332223232257352225322223737372722373232277735772737772737377727773737377722357577373737222732373737272737322777373727372222372727273737373232, 3),
   (255555273523253735232537272553252353252757252733353557253737532355552735355725353525232753275523352757223233322732723222232233333332222323332322353323277373333333372273353222373252525372725373737372535352735352527373735272727352725353527252727353725252537352537373525253527272725373735272525355, 3),
   (327552322572233355322372533335232225233235333377233735235237532223723253553273377333332353223722253355353555252235322322525223532333222222532222335332222222232523235222255322535332277723333222777322777772327777272773227233333272332722223332333272233227777777777272777777773333333223227727772773, 3),
   (372737552757232555352327372725532723332525572525535535552555353323553525375537255735272327332555233725223533333223327232227272333335322573223573233237232273733333333523233532273232525253727253737373725353527353525273737352727273527253535272527273537252525373525373735252535272727253737352725276, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1241 : span 384 392 :=
  band anchorQ (L := data1241) (by decide +kernel) (by rfl)

private def data1249 : List (ℕ × ℕ) :=
  [(555275535253523255755232735252533272353252557252753353555253557332357552537375525573525232533275523372533323233322232723223272237333232222327332327353523277223333333332323373222373252525372725373737372535352735352527373735272727352725353527252727353725252537352537373525253527272725373735272524, 5),
   (525272525552525372525553725272755372735375525273725353535272525253735253525252527552557273725372525352722732373377373227773727273733577727533733337232327373275333333332533337572732352525275555275537555525252555272525553555253555372555252525552555372555252527552525355525252525555535255755253522, 5),
   (723235323253323375323253353237335257353277553235733272725235323232233232553232323352325533273273323572532222222222352223525523235222722253337322537322222325733372727272252332223322223737372737372777273237257737757737377732272237222722357727223722372732373737277737323227373577222237373227772235, 5),
   (323735773722273575273722252737272735272535277737522735222237273737352537377737373732373727252735773575237373737377757373537323535573757377525523755573737527775757777775737557737253737232323552523375555372333332753332327353553272725532523533325232527335523232335332337353323235327252723355733238, 3),
   (357232353232533233523232557232323352553572557532355232525252333232327552327532323237723252327732753233322322222222223522235255232332222222333323222333222223557353527272222553222253222237373577223577277732357577222577372227777737223777223575773737223777323737372777357727773737272222373577777733, 3),
   (235523235323253323523323255553237377237333232733232553252527237323232535232533232323352327235533223323232252222222222332223323523233222522233535522332322222333333332323252253332225322223737357722372732323237272737772737377777772237372737372577373737377727373737322737322777373577372237372732253, 5),
   (252735252525253525273725253537252727353727353755252737253555552725252535352537252525273525372737253525327277232323233777277277772222727333227272372335352325773732723333333325323323752372525252555552535375735252725552525253757352555553525352725253525355527552525273725253537252527255555352737535, 3),
   (725255525272525552527372525573725272735372535375725273725353555272525253535253725252527552537273725372572757377777273337373227773727273733325727333733737227777373272333333332735332272732552525253555253735373527272555252525573755255535352535252725552535552555252527572525555725252725355555275733, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1249 : span 392 400 :=
  band anchorQ (L := data1249) (by decide +kernel) (by rfl)

private def data1257 : List (ℕ × ℕ) :=
  [(727373237357737377735752737377527372732352725353227375227353722372737373525373727373737273722272527352773577373737373757323735775735352737773735255737757737373757752557577757375557372537372323233727235535353723335325535323275755332727255327235333252325253337232323353323555533232353272525233553, 5),
   (353352235353277553272322332773223725323352352272332723333532333322377727222223532337323333335337323752535522332355555332522533223223252235325552222225522225335322222222523232532222553223532777777732777777277727777773322222777732322333332723277722233273333222327322773222723227227777733333277723, 3),
   (337253525573527575527372325573523273527253325233325253725255335555525375733235555275537552537552523255377327232253332333332233272322272723333373222232733232735332323737333333333232333357733325252537272537373737253535273535252737373527272735272535352725272735372525253735253737352525352727272532, 3),
   (533727552535552537352757232537352325372525532523332525372527535535552757555323575525353735255735252327257732723725333237333227322232227272323337337373273373223732232573733333333525733333733732525253727253737373725353527353525273737352727273527253535272527273537252525373525373735252535272727277, 5),
   (235327232553232223235223275523232257232527235525533753232527235323732723232355332322232323275323372757523322233222222222223235222332372525322252223533522235322222253355353232523225353222332222232277737377737373737772732372727323737357722373732222727323732223727373232273577773737277775773737373, 3),
   (355335273725375527353525552327573523253727255327235325275525255335353527553733235555275555552555352523373375372235253735373332253722322223223233373373732733732332322323737333333335232337322235325252537272537373737253535273535252737373527272735272535352725272735372525253735253737352525352727255, 5),
   (357533725572555572537552735232737552327372525532723332525552527533555352757375323575527375535253535252523322332723223333537333223327232272272333332322573223573223733232322233333333323733733773532525253727253737373725353527353525273737352727273527253535272527273537252525373525373735252535272723, 3),
   (735253527252755252725253525273725253737252727353725353737252737253555352725252537352557252525273525372775227273227273727327733773732277737522777335777273337332372327753732733333333277323377752325525252535352535375555252725552725255535572535355525352525255525355725352525273525253737252525253536, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1257 : span 400 408 :=
  band anchorQ (L := data1257) (by decide +kernel) (by rfl)

private def data1265 : List (ℕ × ℕ) :=
  [(525373537273577373727372227357527373725273727273527253527273752273537223727373737753737273737373237222727737253735573737373737773237357757353537375737755557375552373752525535577777773755773775373723232357272335373537233353255353232557553325272533272333332523252733352323233753233735532323332523, 3),
   (725273577223735273735373725373527373725323737372577352732253722273577272722373735777737253737372227373275557355737553757373737373577372535777735373737355577775232773737775275325237723777323735273735355553252553232323253333352333353723232355252723372553535727372523332557573323553323235557533524, 3),
   (533233733552557255537275555253723275735232555252553252353252737252733355557253535532355552557373725573727222332253322372735373533322232723222727232333335757325357325323523232223333333332323353375333252525372725373737372535352735352527373735272727352725353527252727353725252537352537373525253523, 3),
   (557222257272327523233725735327272233225322325337335237222233273733352273332337357352225273237532223327322322233225332233253535355252233522522325225352555222222532222355532222222252523235222233522533327777723332777732322777777327772273273227233333272277777773332333277233232277777777777773227776, 5),
   (352535352535272525552525252557252737252537372527275537253537372527372535355527252525353525552525252735333373752577277273237273277337737572777725227323332272773373333373232535327333333337753333777723235252527555527573535352527253527252537575725355535253525252535255557255525252737252735552525235, 3),
   (373235333235325232753232523232223233523232357232727335727533525232525233373732723232335532377232323277722532237223322253225222222225232222332332323322252223533332255572222235733335252323223555222352223727777722377737373737257577357732323737357722223732377577272232373727377777773732273735777772, 5),
   (555555323375337273525355725575525572327353523253527255325235325253525275355355527373733233555253535372732332222273223372232233335373332233222322722723533333375732233232737322323757333333337232333322335325252537272537373737253535273535252737373527272735272535352725272735372525253735253737352523, 3),
   (535357522222523733752372522277232353223527232235753733323522323322523332322373373273377222233327257377523552232225322353223525355553325223332232252322555253522222255222233555222222223232325322225532255333227772333277777732327777777777727277322773333332232777777333227777773272727777727777777775, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1265 : span 408 416 :=
  band anchorQ (L := data1265) (by decide +kernel) (by rfl)

private def data1273 : List (ℕ × ℕ) :=
  [(252525552325572535375325553337572357332557352325575555252533252523375525552525273535555523255723555557232537233573372233337233373532352273333222733232233225327572233522233237332325722727272533222532723732737373527273525252527353537253537372525253727272537273535372737272535273737352537352525353, 5),
   (755553525353525352725255525272525552525372525553725272735372535373525275725353535272525253735253725252725332335237372752272727377732773337373727377227272733777727333733737257327353273333333332733337272732752525253535255737353525252537252525375735255555372535272525552535552735252525552527373726, 3),
   (232527255723255725355753253733373523373325555523255535352725332525235755255527252535573755232557235537253325322333233722333577333532373222733232227332357737233722222337222337333323237222272522332222327233327373735272735252525273535372535373725252537272725372735353727372725352737373525373525273, 5),
   (332333333225772777273732233227773232777777372777772232372327377727377232233777333332372727757727327232355775555575737753575553577557575555537557735377557355555553535575555575575575757375555555557575555357555272773235372232323237222233325277333232327737373232377232273377323232373377223253523228, 5),
   (737322222373775373537273732373727373727372527373775273727523527253527773727273537223727373737753722273773737773757373237353735377237373737573237355727353537377737757552375557373752525575575777777275773735373723232335272355375537235353253353232535375325272533252333532723272533552323235533235554, 5),
   (573525555557332357333527572555552737552757232535352325572725332523532525372525535535552555553323375527253233233733252225322232723522373335333223327232232722373335357223223373233533232322233333333723233532253232525253727253737373725353527353525273737352727273527253535272527273537252525373525358, 5),
   (555552535355553233553372757255735253535273723275535232737272553272333252535252753353537275755332355352537373223333325222332233272332235333533322332723227222232333735722323332322333323232223333333372323333227333252525372725373737372535352735352527373735272727352725353527252727353725252537352534, 3),
   (323233233333277575777732377723322777273277777722277777373222227737757722777723377733333237772775772733255755557555557773755377575357775757555553775773537557735555575373757555557757577575735555555555757557535557523532523337723232323752327332525553323232223237325535725227377735325237537732322228, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1273 : span 416 424 :=
  band anchorQ (L := data1273) (by decide +kernel) (by rfl)

private def data1281 : List (ℕ × ℕ) :=
  [(373737252727273725773727223735273735373725373532373725323722372577377732253722523727272722373737257737577373737573772575577353737253757373737373557375535775755373737357557575232573737775225275237723757273735773735553553252553232323273333372333375723232335252523572553533527552723332735355323538, 5),
   (273333232323737772222272733353235725232773227722335373223273373322372232332277333272735357327232522235322335535322533223222552255522552335555532322553223223232253525352222223322223355322222222523232532222555223533273227233327732273232777722777723233227772333332723277777733323327772327272772774, 5),
   (323775723237333775222773257373723532222552322332237253322357735332233223233272733357233233737537322225352255533332235522322233225332253233555333232255522522323223352355222222352222355552222222232525233222235322355527273223332772727772777777327722277777732233332777332777723332333322227732277773, 5),
   (222725525323237355522255525533732325352572732552223233732237733733223522223327523333525353733755757222335225533533223352232223322533223325535335525225552252232322333255322222253222235535222222225232323522225352255327732322333272277777327777233222232277777723333277733277777333233277773277777722, 5),
   (332723232377333323235733235325232773232223235223235523233755232727733523335772232735233353232723232357222235222222223222332535223322233227222222223233222332352323322232223333552255332222253233335252325223555222352223777272737377737373737272577357732323737373222223732222727323732373727222777755, 3),
   (535527573735255535575323575335273525353527375527552327355523255727253325235325273525275335355727373733323235733732332332332322273223327233273332353332273722322327223333353375732533232232322323237333333337232332337732325252537272537373737253535273535252737373527272735272535352725272735372525278, 5),
   (327277727323273333332257727273237772277777227777777773727777737322223273777273777322337773333273732277773555577555557755555777377535557735575575755555375575353777573575555535355755555775555757573755555555575755553555753725522323232323232375232533222273332323275333332233572222333523332223773328, 3),
   (332727777727332333332775772725772227777777723232777777377777773732372327377577227727232227333327222777335355555555575775575577737753575573577757555555537757735377755357555753737575557575555575757375555555577575555377555222373232352232323233222255327223733232327735323272332272333252323222322728, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1281 : span 424 432 :=
  band anchorQ (L := data1281) (by decide +kernel) (by rfl)

private def data1289 : List (ℕ × ℕ) :=
  [(372577353737372527272737257737273737352737353737253735323737253237222227273527322537372735772727223737235353737773737375237725755773537377537773737373735773725357777553737373575327752577737375757353237723737523237353737375535532727332323232753535723335555232323372727235727335355275725233327338, 5),
   (275322272357232323337377222227727235352327372227532325223555732237353733723322723327273335727333733532355222533223335353225532232223322553223325553553323225532232232322553233522222235222253353222222225252323322223552253533232322333277777732327777777777727327777723333277733277722327733277723274, 5),
   (753252323332323255525272322572325235323372323332327532352232327325323335525535322773323557325272723732722253522223222222257222332335223322233225222222223253222332352323522252223353732233232222233373332232725223532222332222373737322237277777773727273725773722322777373722272235757737373737773236, 5),
   (575325232333232325352725232532232523232355232353232553235323232535732353752333332235532327732527252323722223352223322222225322223235322532223522322222222325322235253232332223222333375223375222225355353327232522373322233222237373727223727777777372727377577373732272722223727373577273737372227278, 5),
   (772773327277777323323333332257727273237772327277732332227772232327737773723273777272277272337773333323755555353555555575757755555757377535557535577575755555377577353755573575557537375755575755757757553555555555775755553575757533252333732323232377252723252253332323233373732373252322732353332223, 3),
   (272527555337273757352555553753235753572757255737253755253723275755232537252533252333252755252753555535553735322232357232373323333322222532233322322732333233322533223227227233333333722327332327353523277573333333352323333225323252525372725373737372535352735352527373735272727352725353527252727373, 3),
   (272577232353222323237373733323375323332523222323272323322323572323753723272533352353575223253723533333332222223532225322222225322233223222332225322222222222523722253233252532223222333337223353222223553535525232322535522233222577727272222273737372225773235773232373737272222373237772727373222352, 3),
   (525532357272553555535232725273523273525355553253733373523575325553523255755352725532525235555255527252533373332737235223532333325372337733522353225333337323525233232227332337537233272222335222337353323257223232525332223322233327373735272735252525273535372535373725252537272725372735353727372722, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1289 : span 432 440 :=
  band anchorQ (L := data1289) (by decide +kernel) (by rfl)

private def data1297 : List (ℕ × ℕ) :=
  [(332327372737777732273237373737777722322233322737322732273732272327323723273333377275777337323323277237255557555573555773575555557755755575575355535555555757577555555375555353555777555353755573755755557573737575777755737557735757323232773732233757533272523522323237237232353537523532722237323258, 5),
   (223333232273322523722333233373523222322277327723322322372325222232353322337233332232225233235333355253325323353332223532255355552233322322255223532253253555535252235522522323223532553222222332222535332222222252525233222253322535527772772777777777323277772277772277777777233333277332777723277322, 5),
   (352737255525353525252525573555552537352535272527352525252557252737252557372527273537253537372527572535233577227273727323327323232533233523737775232275772373277337737372727372227323357272773373373723257735327533333333253733227273255252525555525355737352727253527252557555725553535253527272535257, 3),
   (535273725372535352725252555353555253735253527252735252525255525273725253537252727353725353755252757253733332523277272757332777773253323337377257322727323732373233273732272737272737333257272337333372323773732723333333327353777772773525252755552535375735252525352525253755552535355725352527255522, 3),
   (735373227322737353577373737773737373525373537273727373727373777372527373775273727323527253527773732273575757373737375557377537373737773777373237753735373737373737572737353777353577377737355552377577373737527555577777775275573735373723232337252337373757233353255333232555553325272533252333532524, 5),
   (537273732352537272735373737252727273575773727223735273735373725373777373727773737372732352577253722323753737375737373535377237373737523737775577355737753757373737523557375535773735373737355532777232773737525235277237373757273735573735555733272533232323273333552333373523232337272723572733333723, 5),
   (777772723377277777577772777327333327775757725773777733227722732777777222732773777372277377727232232233753555555775755537357555755575575575577737553755753557757575755537755735375575357555553537577557577555775755375555555577575555377575773237235337232323232327232323225753232327333323233332232333, 5),
   (372735372727277722353727373737322222373775373537273727373727372227372527372225273727273527253527773727537575777523737373577377537373752573752523737253735377237373737773237352727353537375737352557377557373737525575777777775255773775373723232335272335555755235353275333232757373325272553272333578, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1297 : span 440 448 :=
  band anchorQ (L := data1297) (by decide +kernel) (by rfl)

private def data1305 : List (ℕ × ℕ) :=
  [(553337273525532337252753555535232527255723253727353733275733553723355325375723253535352525532525233755533725272533333737237733223237373322352335733272373225333535323227233532227332322532223273722333222337323323237227272227332227322232327373735272735252525273535372535373725252537272725372735378, 3),
   (273727353752257727373535773737377722223737753735372737323735773737773575273737252737272735272535277737352377777775237373755273755373737375737773737373537353752373737375727373557773535273757377575523775523737375275557757777737557737553737232323352723575757372333332533332327353733252725332723335, 3),
   (727372735372727272737353577373722272237373525373537273727373577372227357527372225273727273527253527273725237577757523737373527375537373772573752373237753735573737373737772737357732353527377737553552375557373737525535775757777255573775373723232337272355375755233333273353232735555325252553252333, 5),
   (325232223332755275223735322232323555353332355332353252323232322232322232337232372572325272335273335372522322232523222222222333222532222222332223223372233222332252222222252352225323323233222322233353522533222222737353332525252255552223322237773227373727373737222577323725772737373732223737323772, 5),
   (272237353577372735253727273537373725272727357527372722373527373537372537352737372532373737272735273225237775735377237773737357537725737373752373757555735373725377737373737355737353577775537523735757757373277373757527527723752377732373577373555575325275323232327535335233357352323233727252355235, 5),
   (272373235327232573355325232333232327572725232537232723232337232333232533233523232555232373372353572235222252322527232252222223332223322222225222255233522532223522322222222223322233253232332225222535353227375222225353333725272322373522233222237373732223727273227357577222577373732277737223777373, 5),
   (323273732252252333223273352532375555323232335222277525733322357232355332232223555232232723333223222223525552223525232532335333222333225535533223352232223522355223325555555525223352232232522355235322222253222235355222222223232523522223352233327732272333272272727777772227772232277772777777777723, 5),
   (357275557535727352553233725275355353523272727352327352755355327353337352355332537572325573555272553272722323323332723253333323222253522323237332335233773332232357233323335322323373572733232223323327572233722233732332323722222252233222332223532737373527273525252527353537253537372525253727272533, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1305 : span 448 456 :=
  band anchorQ (L := data1305) (by decide +kernel) (by rfl)

private def data1313 : List (ℕ × ℕ) :=
  [(533252323235325233723373325272353232327572727232337232323232355232333232733233323232535332323272223572355322237522325222232222225352225322222225722225255322532223522322222222525322233235232352225222335325227333222225532353527272222533322233222237373732373732277777372727222727372227777722373723, 3),
   (227233273727777732233722773275777232323273333277757727772722322327777732277777772227777737272223273777337577557575535555577557575373555577555555755755777377537755535577555557555377555353775773555555535355755555775555757553755555555575555753775752333272333272323232352252723222372732323225323326, 5),
   (252337255557333727552533235527273355555723252725372327552555375325555357352337532555572325355555272553527322353323332527253335373272223322373333332233233273322232322333373535372273333222733233753223322222233522233535332322222325232333222535223332737373527273525252527353537253537372525253727255, 5),
   (223323533237352772723335232333225322355573235353775222753235357323377725732325322233777322323735333235325222235322253252323523353352225332235535552255322522235223532255253555355232233522522525225532555222222352222355352222222232525235222235522335277772777777723227323277777327777323277727733323, 5),
   (725322722372737273537272727773735372737372232372237377537353727373237372737372737252737372527372727352753732753752523777777737373737255737553737375277375737773775373577723737373777323735573235353737773755557737555737377252755577775777727557375537372323233727235755355523535325535323273555532724, 5),
   (333377532523732333272335233733272223332323275727252325552325233323552323332325332352532325377323232727323325353222373225272222322222253322233222222237222252353225322233225222222227233222332352323522222225353332253732222237533333232222225232222332222373737323737272777773577273775773737273227375, 5),
   (525232527553727352533572525252555333525373735255555375323375337273725555727575525372325353523255525255522723225773223223233333323373732223233253735372337332722223225327237253232373332253522322322723333333222232333232333352322737333333337232337322733325252537272537373737253535273535252737373523, 5),
   (252522332553753232277225333223237322372752373323333377722225725235752333322337532573223237232235773533322522522225552225525232532555353222333225355555225332232223522353223325355555323225352232232522533255322222255222255553222222225252325522223532235352777777777777272777327777732777732277322773, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1313 : span 456 464 :=
  band anchorQ (L := data1313) (by decide +kernel) (by rfl)

private def data1321 : List (ℕ × ℕ) :=
  [(777777737723332222777757723372322332727777777777333333225772777323777233232222777772777223232773777222353777353755555757753555557755557535357557557555775575575737553575773577757575755537757735375777355555753535575557577575775755355555555577555555377555733577237355232323235225272323225723232323, 3),
   (377777772277333237777727322337232232772777777733233333272575777727223223322722322777277737772777377722255377535375775575775355555577555753735755775755577555557773755377557357755755575553775553537577735755575353757555757555557575535555555557755557535555575272323735223232323222323532225253323258, 3),
   (273535352725372722373535772232352537272735373737252727273725773577373735273735373725373532373727773722252355725357757375277355252377737373555377257373737773752777577353737553777373737373577372535577755375237353532577232773737575225325272373752773735573737373733252553232323275333372353375723227, 5),
   (255353533725532723732353222327233553272223332323255725272327352322235323572323532327532352532325525323325525323323533222353225222222322222253522273222222255222552555225322233223222222222233222332332323522232223333232273352222253553533222523223535222532222373737322237322777323575773727273737773, 3),
   (553252525232527555525372533552525252735333727575755253535553323555335275525573725553525552327353523273525233222723223253723233233333327323233723732753337372335332322223223327235273333323332233722322272223333333373732532732735332323222333333335227332322735325252537272537373737253535273535252734, 5),
   (373527272725277722372735773537272732273735372737373732222237357537353727357737357737377735752737377527252377777352737553772523727575772373737757737753737373757375252573725373557523737373757373735575735357737573775357737555737377252757557777777525557372537372323233725233537373523535325333323238, 3),
   (727273777777737773332377777272723222272332732222777332333332775757775772232232777773227777777373232773757777553757353755757757553555555755555537357555555575775575575737553555773577557575755537755535377757357555753735577555577575775755355555555577555575375575772353233333232323235722277322257773, 5),
   (772727377777772272327737277775772337227732757722323232733333277575777727377723322772323322277722323277255775755377535375555775755355555777575553535755755557557555557773775375575355755557555553775553537777535755575373757555757757557575535555555557757557537757533555323737323232323552523232223573, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1321 : span 464 472 :=
  band anchorQ (L := data1321) (by decide +kernel) (by rfl)

private def data1329 : List (ℕ × ℕ) :=
  [(727575327252723252735572535273335252525253553352555575525555555532335335525552537572735352557232755552722332723322272322327372327323333332532373222353377373533233233222227357733223322373237333227327232227722353333357573273273273733232322233333333323233232273532525253727253737373725353527353526, 3),
   (575777723272727233577373332273222332327373237722577777737222237777577277232777737777732323727257327323775575555775553557573575575577775755557555753775573555757557755755555577357535755555557557755575355755353755577557373755573755755557573737775757755737755535757323232523732753323723252323732322, 3),
   (235337352533335325233727553733352555255323352525533555352325252735232755273557532557535557233533253557322335333322233222732232332335232223333735327373332232353233253323332332723233753335333337272337322273323222332737237223332223353533232222252722273322233272333273737352727352525252735353725373, 3),
   (755272525372525273735255527252525352757253525353525252525355535352535352535272525352527252557252737252732737273753277227777322577372273333325232773727323352773232733233723772772277273272323232332752322777522227323377572723523353523227737327333333333253333727272725252525553525355557352725255524, 5),
   (727772737352725757527772237273577353727273227223537273737372722373735253735372737323737273737773575273777532377252573235575775373752372777773737373755773775373737725737573737372537357772373737375732373577373535373757372555523755523737725255557757575772755737253737232323352523355757372353332533, 3),
   (722253537357735353777253727373735372722323525372577353737372527272735777735773737352737353737253735273775225773777523577753557373757573537373777373735253772573737375237377775573557373537573737377235773735357737253772373525275752277737375752757772523737773237352737373537332527532323232553533523, 5),
   (537277727373527272575277722372735773537322577772235357737372232372237352537353727372737357737222737252773755323772525732352737753737523777777737373737355737553737377277375772373755373527373737373777323735273235355737573725755237555737375252552577575757527577377537372323235525235555553723333323, 5),
   (757737777732273777777737773332377777257723377777327727777732332333333225757775773732232727723232777777275755537557777553757353755557757553555557755557535357555557575575555575737553555573557555575555537757535375755355555753737577555575575775757375555555557575575375555777522235353232323233523223, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1329 : span 472 480 :=
  band anchorQ (L := data1329) (by decide +kernel) (by rfl)

private def data1337 : List (ℕ × ℕ) :=
  [(252737253537357735353532253727223735357737323525372577353737372527272737277735772237352737353737253735357373775573757773577553557773752773572723757373735553737573737375737375755573537373537573737373735573755355737753737373555375737325737377752353272375237773237353737375737532725332323232533355, 3),
   (552337252725355325252523252755352537275355252525255553372557553525553557332355333727352555572535352755522733337227352223322272322327332327323333322533333222323273323332233333232225337732723223333233333223327232222322323332322573273573233337232772233333333323233332253332525253727253737373725357, 5),
   (735333255522232355222325357323232723272353277727272333532523232323337373233533233327232573232323232723333722223537222222523323323335222235223232522722222235322235222222225222332237223322253227222222225235222532322525322232223335522233372222233735353252323225555222332225777777737377737373737757, 3),
   (533322373327222272332322223322333333272552223332232773722322237553233323737222573235377523535525357323332225335222255323223225225222255322253232525323353332225332233335552253322322255225352235253553355232233522522325223532553222222552222353352222222232525255222255322533527773223327777777323275, 5),
   (235377532775272323572723273775237325232323532535223723233325232323257373332332332353272323732327232377322537222235332227225235253237552227372232525227222222333222532222222252223327372233222532222222222232352223323525253222522235335522535222222337553352523252225552223322257277777372227373737372, 5),
   (552527522325533323273333333557532723732333232327733733252523532323273525272323522327237323572323532327222235522227355222323725523323323222373223222522522222233322223222222257222232535223322233225222222227253222352352323522232225353552273252222233353333252225225235222332222373737273737322732278, 3),
   (355535373527372525253727252737572555272525253527372735255535272525255555355525373525352725275525272525272772737323327525737735752277753273753522733333237377727273233273232327332335237373752322732373237323357525727277227272733372727335233533732325353277333333332532332775237552525275555253535538, 3),
   (722373532257332723572237232722332373353572272255333523277372522277573323233333322225527537322357352375322355222533522225552522322522522223332223525252552533353222353225553333223352252223322353223523533555525225552232232322535235522222253222235355222222223252323522223552235327777772332777322778, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1337 : span 480 488 :=
  band anchorQ (L := data1337) (by decide +kernel) (by rfl)

private def data1345 : List (ℕ × ℕ) :=
  [(357527272527372535373577353535322537272237353727375235253725773537373725272727357577357722373527373537272573725573752755737575735575535775737577735373737773737352537377737373752375257755735573755377737373772357737753557573537523735753257373277373752525532373772377757373557373537353325255323277, 3),
   (575325553523372527273533272525232527355727552553552525252535535527373755255535355323353355275725553525273325327222323372273223233222723223223223223233333523333235723733733335322332332222253372332235223333323332223522322223223233333372232237732533322323222333333332237333357537325252537272537358, 3),
   (523275725273223775353232233333357555327232323532323553357332727235323232757272723275223252353233723235522233222333222233352225255233233255332223332252227225222222335222332222222522225323532253222352232222222222332223325523235222522233332522535522222575235332725252232372225322223737372722357775, 5),
   (253735273737253752272737352727257527772237273577353752272777373535773737223237223737753735372735773737337377537352737377532373752573235573275375257373777775237373755273755373737525737527232375537357752373737375777373537323535773777372535523775523737375775257777777737755737753737232323352723535, 3),
   (252737232527232755233337552533533325233727353753572555255323572727535757552327272755232537255535532537223732223235733537222333333322233227232233332332752223333232352223372237373233253723332332723335773332323332222332322223323223322235257223372223353233232222272725273322273222323273737352727375, 3),
   (323235522333532273332322722235252522332323733733255222333523273332752522222323335332222275527737722335352355322555222355522223532522522322522223552225325252332355533222353223355355223552252223322553223325533355523223352252252322533255322222255222235355222222225232523322223352233327727277333272, 5),
   (373735253755353535275727252537272525375725552725272535275727572535352525252557555555253735253527252755527222733273227727733277227377327372737532737533757333357525777572727335232322773323352375227723227373732273233273777277737322737335777275372335337322773732723333333327323577752772525252555575, 3),
   (257535232735252732237553332323333333323753272323235323232523373327272333232327372727232557232523532355322232222732223532222335522252572552352533322232322523222252222225352223322222225522273235322532223522322222222323322233255232352223222333323225373222225337333225252522333722253222237373732373, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1345 : span 488 496 :=
  band anchorQ (L := data1345) (by decide +kernel) (by rfl)

private def data1353 : List (ℕ × ℕ) :=
  [(733323225722373232272332225352235222222332373553522277255333523235322732273777323332337222223527733232555332533322355222335522223552322522322522223552225323252352355355222353225555555223552252225522553225323353333525223332252252322555253322222233222253535222222223252325522225552235532777777328, 5),
   (273523233733253535235525252737532527252325253557275527333725252527355335275555552555555733233753552737333237233237723522223333222232232332227232232737232532333332273333322232332737333323373325222332223272332733323333322732723227252237333533737325377325323523232223333333372273333227353252525356, 3),
   (325552323553325555523552525253553252525232527355725372533572527252735535527373735253555573323573355275573333523373377327223333322223727233222723225723523223233333227373735723235733533322333332522233225322235273232353332233272322273223333373573732335732233372323237333333335277333357232325252532, 5),
   (233325333323253725255523255333232773535353355325232323532323555355532522235323232757252723225223272373723722223222273222353222223532223235253233255232223752252327223222222533222232222222532227323332233222332232222222232332223323523235222222233537522332522222523235332525222255352225322223737353, 5),
   (772272332325322232323225233232772523525252233222377375725227533322323337253223773332353535772225272323353223353233552235322235552222535232252252252222555222552323255233533522253522553553322335223222332233522552553355532522533223223232255525532222223322225535522222222323252532222353225335322778, 5),
   (532333273255232737252535237753532322533333535753252333233327233573573327252353232327352525232732232323322237222232222732223332222733522232372352332532322235522325252232222223352225322222225322275235322332223522322222222323522233235232332222222333373225333222225353333222252222323222233222237357, 3),
   (322722273323223222333732237332722373237232722332253353537222222333523257372332332735323337373222232227323552255552335322553222353522223352522522322522225552225325252332533535222335223355333223532252223322353223523533535325225532252252522553233322222253222255555222222223232323322223552255552722, 3),
   (552733253523235753253555235525252555532525252325253537275527333725272527353355255537352555355553233733232732733532723233773722273333222733272332227232277735232232333332273533357232327235323523353322222532233522322232323333322332723222727232333733737323332327373223237573333333352573353372353257, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1353 : span 496 504 :=
  band anchorQ (L := data1353) (by decide +kernel) (by rfl)

private def data1361 : List (ℕ × ℕ) :=
  [(727532753272257232337252535235553532322533333552733252373233325233573375327272353232327372725232535232322322233222232222732223332222733522252372332332332322255522525222232222225352222322222223222223235522532223322522222222523322233255232332227222533333222353222225737333223272322523222233222235, 3),
   (727253725372777273725272725273725353737323535353225372722373535772227352537257735373737252727273575273753757373237377737377737257737377577375752357735355227375277355252375737373535373777373737523737777557355737753757373737523577377535572725377237355527573777773737577735323737723752273735773733, 5),
   (327255325332753552325552725372335333323272353333555332723732333252377335753252223332323275527272327552723223222352222322223322235522222333222523323523523523222375225222222522222253322253222222237222552535225322235223222222227255222332332323322222223333332223232222233373537252325223333222332255, 3),
   (332525332333273325232335252737232733532322533333332753252333233325232573553325272333232327372527232737722322322232222232222332223332222533522252352352352535322255322527222252222225332223322222223222253255322332223522522222222225322235255232332223222535375227335222225335353725272322573522253238, 3),
   (222553525532535232337532555552355252525373327272523252535352735275357252525255533552537575525355557532737323225322332352537327335222735332222332723322272322323372322323333322537333572373577333235233333232225337332223522373237333223372232227272333335322223253323223232232323733333333223233335724, 5),
   (335333335233323375753235523337253255323232355252225355523332523252333273722532353332223232332335373233332223225222532222522223522253722223333222523323525323553222753223232522222222233322235222222253222532337223322253227222222225235222532372323322232223535522255322222255333333252525223333222326, 3),
   (235332527532333277755232357272552235753332323333333377733272323235323233533575327232333232327552727232333222522322235222232222532223332222533522252552532352532322252322527252232222223352227322222225522275253322332223322522222222525322233233232352225222333373223323222225257333527222522353322224, 5),
   (332222732323322353323235222353332255332227335235272322332523773277235225333323275352552255322323335373322233525325352253552535522535222353322223332522522522322225332225525232332355333222533225335335225352252223522535225523535553525225552252252322533253322222253222233553222222223252525322225326, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1361 : span 504 512 :=
  band anchorQ (L := data1361) (by decide +kernel) (by rfl)

private def data1369 : List (ℕ × ℕ) :=
  [(373525337222735273725253735773737753727772737352725757527773737273577353727272777373535773737373237373775527372772373557373537375537353237375537377237573235575775373757377757577237373725273755373737375737523757373537353772373737375727373537273535373757372535773775523737727775357777777772755732, 3),
   (322235352727532353277255232337272737235733532325235353352533272323235327237773353327252333232325552725222335222322522237222232222232223332222335322252352332332557322232522525272232222223352222322222223222225235322532223322322222222525522233233232332222222535325222355222225537353227252522573338, 5),
   (757372575727253725372727773725272725272225353737323535377725372722373537272227352537272735373737252727337355537353757377737373737373737255737723557375752355755355257375257355272377737373555373757373737523752775577357737553777373737523577375535775755375237352532775237573737575275323752523777323, 3),
   (722732272755555253525373735253535555735275527252537272727373525352725272535275725552555352525252537355733237273237323732332732223233725727375733275232375327722777735232537227333332723732272732332732273253273372373777723227377237773233573737273737272757333277277337332337273273732733333333575328, 5),
   (575775553573327777722333737277573333275773777777777377777772322277737777727322337727733273222323227733355575373575355775575575577575557577375575553755577755377735375755575755355555777555753735555775557557555557773775375557357755555575553775773537557535755575373757555557555577575537555555555752, 5),
   (373535753535222372775772322722777372235773335757777227577257337322232772727773323273577377775777777373775755573575777555553775553575773555375555773555755557555535755735555755555757755555755735555735757575575577555555553575355555757575775755753555553537757775773537557737555555575737375757575553, 3),
   (357353575373522235777577377322277722223577333577277773272725733577377777772777332327373237777732323237257777555375557755555377555355557355535557557355575555775553777573575575575575755555575753555573555757557555755575557355537555555555557555555377555353755777575373755773755555557573737577777752, 5),
   (533577575773773332772722333735777573333277272277777777377777773777332737277777322322227732772772323233255555555353555357775755575777575575557377555573755577755377735375555775775355555777575553735755755555577557557773755355577355755555575553755753537777535755575373557555557757557575537555555553, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1369 : span 512 520 :=
  band anchorQ (L := data1369) (by decide +kernel) (by rfl)

private def data1377 : List (ℕ × ℕ) :=
  [(372357755577357333322257733373727757277777577227772277737777777232233273727777577233772723327277777323355555555537357535577575555575557557555537555555377577575537553537557557577535555557755555353555575555757755755757375535555735577555757555375575353775753555557537355755575755557757553755555552, 3),
   (353377353575373523737277732227777277737373572333575777773272727233732373332272777332277357737772577323273777777557357555555575375555357557355537555557375575555775553577573555575577777775557555773575773555755557757755555557355535555575757577775555375755353755577555353755773755557557573537575772, 5),
   (255527553537357533737773527372525373532223775372775773735257727252777373727357735372727272737353577373775577577737552737273737355737353737553735573737757737373777323557325537375737577757373737377527377537373737773752375737553735375237373737577737355777353557377737355552377552373737777555775772, 5),
   (575552555353735253223777357737252537377737372537277727373527272725522737372737273537522732273735372737237557777773735373777373735773735373755373532373775573737375732353732553772523777775737373737557737553737373757375252273755373557723737373777573735373235357737573725757737757737373777557557772, 3),
   (727272523277232272755535253725373735253555553735275527252537252725375525552725272535275727372535352525332335333333737273757273757533237277733275727725733273732375327372737532737733737333332523257272757333232323253773337373757322727277232373233575232273737522727333777273352333337273273732773333, 3),
   (272727252327277727275353725352557373525375535553527572525253725252537572535272527253527372735255535272725733533333573727777777375723277727773352372737573327372752535737272753223753377733332772323257273233325757325327335237725732372727523232773337372727375227273233327727337233737257325353273353, 3),
   (735373733273535753535237372777323772777777222235773337257777777577257337322233277577723337773732377777355757737775755753755575555553775753555773575375575573555755557555537555735555755755757755555755537755735755555575557555555773555375555755555575555553577553535557755573537555737557575575735375, 5),
   (535552555255535373575337372737772225253735773737753727757737352727272527772237273727353727272727223537337373775777757377527377772373557373537377537353237377527375272773235777775373757377757573737373775373775373737525737525237377537353772373737377732373577323535373777377575523755573737725775752, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1377 : span 520 528 :=
  band anchorQ (L := data1377) (by decide +kernel) (by rfl)

private def data1385 : List (ℕ × ℕ) :=
  [(322222222227322753272223535255327352323553325555523352525273753252525232525355527352533352525252535535573333533233333333572333233223273323273333277372222373322233325233227223223233523253233333225353232223733233735332333332522223575327232273233373332233272322277223233333222232233732732332322754, 5),
   (223335333532233232223333272733255325377723235525275223553353232373535357253325235323332223355357332725523222222533232222233522232252223522223222253222335222273532223237233235233332225752232723223222222333222532222222332222525352253222352232222222232332223523523233222722253333522235522222335275, 3),
   (332272727272523522732272755555253725573735253555555735275527252537272725373725552725272535275727352535257273257333333335727273237323757533277527733323227373733275277377357722737533237533727333327373732772732332732323273573352373727325727373732323233773727275772322732335757275337332352323253528, 5),
   (332253335353272332322233333332323522357555323377353725325572523233725232235732333272327235327252375232532252222223532525222353222322322233222232222552223332222553322232552372532335522233222323232222222223332225522222223322255233222332225322222222222323222233237232532223222333357223537222225326, 5),
   (335225353335327253252223353373532355235555332332333327532752272323352225233727233325232723532535233323323223222222553232522233322232222225322225222233222337222233332223255232233235552227522232523223222222333222352222222732225322322235222332232222222232352225323223253222322235353222533522222228, 5),
   (233322533333335225523222333335352233523553553233233337233255325232357272727573723332523222333253525522752322322222255325252223532223225222352222522225322233722223332222523523223323333222255223232522222222233322253222222275222322535223522253222222222225232222332322523322232223333322235572222226, 3),
   (577377535373737337735355537352223727772723227777772222357733372727777277272723373237333225777733227737357575535757557377777755535755775557537555535757735753555557737557555577755375557357557557757775555755577355577357555755775775557555735553775557555755755557535755535375577557535375577375575554, 3),
   (533355557373737377355757557355333322257733373727757333327732227777322737777777227233323727777727233773255553577757575575555555535357535777557555557555555557737557555375577575537753537555577575535555577555555353575555575555755555757377535755735575575755555377575353777773575555535355755555775552, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1385 : span 528 536 :=
  band anchorQ (L := data1385) (by decide +kernel) (by rfl)

private def data1393 : List (ℕ × ℕ) :=
  [(252322255222222222332232353222223532332233332322552235373227533252753223323222233235333357325322233332725325253255535322232325532225552552353223353233532255522253552222335252232232232222355222532325253235553522253522553355522535225222552253322552335555552322355223225252233323532222225322223526, 3),
   (353525323775252555252727573725357272537253727277737252727252737253537373235353532253727223735372722523573737353727373772323772373575373537573777373777373727373577373775573777523577253552273757573537373757373735353737573737377737377755773557372537773737373735573725355757553772373535777772375732, 5),
   (252323222332222222223322523552222235327322223323225722333232222332322772237222722332373233233253223333322233252552533355222325233322235323525552253532553522553222335522223332522322522322223352223523232532533535222535225535353225332232223322535225323533353325225332232232322333235522222235222226, 3),
   (535353335557735373535535575755737732777775773337373227233332757737777732273777777722773332372777773223255555555357575557555555555753735753557555555757755755755753775755537555757553777353757555757753555557755557535357557755555575575577737753755753577755575755537557535375755355555553735577557572, 3),
   (232323232225322222222233223255522223373227223733232755223735322553323235522332725223322735337772252533723222532523525333532225252555222553235235522555523553225532223533222235325223225225222255522235252323323535552225532255553552235322522233225532233253335355252233322522525225532535222222332256, 5),
   (573232275222533737222237522323232222525235523372525273523272523253523533755253333332523372755575357253723322235252532333537222222223275773527333732273232333222323223333325733533332273357273223333233225272533373532257733223535333323372335733272373375333332353322733532227332322535253722222333257, 3),
   (322525252322253222222222332232335222253332332277332325522237373227733232357223727272233237372322723225322232223325253233533522232525552223332332335223533235352255522253352222335232252232252222353222332325253233533322255322555555322335223222552235322532533353552522355223225252255323332222225536, 5),
   (555353535333555773737373723557775553753332777577333737322723333277273777777777377777772277333237777227357577555755535577575755755555555353555357775775575755575575575375575573755577755377735375575575775355555777555553535755555757557557557773755355555355775757575553755753537557735555555353557553, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1393 : span 536 544 :=
  band anchorQ (L := data1393) (by decide +kernel) (by rfl)

private def data1401 : List (ℕ × ℕ) :=
  [(377535353533355557353537375355777575375327777272233373577757333277732227772277737777777227733273727722755757755575553575757555555555555535357535575555557575557555555537755555377577575537773537555577577535555557555575353555575555557755755757375535755735575575755555377557353775753555557535355752, 3),
   (253233252322733522353535353372323222353525253323332737572322572725532377333323227353533325532723332353732253523532272322322222253325222225332223223222372222322223322235522225335222523323323525323222323223232222322222253322273222222237222332535225322235225222222227233222332552323322222223353526, 5),
   (777353775577757375535353737335735357535352373577757723232227773737372233372577777777272573372737327727377555755373577577535557557377777755535755575555537757535757735753555557737557555575555375557357557555557575555755555377557357575755775575557555535753555555575755777557535575535377557757737376, 3),
   (723225223232337223332222237222727527372572555527532555232355532555552335252525373327272523252755352737533237232727733332332237323573333333322237323327322332352537332332722733332222332223322322322772332325323333322237373372353775333333233333232225322535223222353235333222327232272522333332357223, 3),
   (223253235232523253522333333353375323222333525255322532523522325572727352335535323252333335525332523332532252253523532272322322222233725222223332223223222322222322222322233322227335222325523323523333222553223232322322222233522223222222235222752535225322233225222222222253222332532323522272225324, 3),
   (323757322737773757732727272727252327273227275355525372537373525355555373527552725253727252737552555272572777275352532733773772773233333333327727773737373753575727323327322772273327722737737737272773722753377733333237323227273733723232777332333737373772322757522732273337375727575252272733323723, 3),
   (323272723222772225222732222222257522323332222725233723572525273523272723253523533757255333532523352735233232773323322237252232323533222722233225733723333532233332353322323373373525733333332273337523223733233275252233323233222533223733323322332337733722333575333333373523233533727332357737253278, 5),
   (557537753537757757553755373735373377353555373523737277727377772277722373577333727322722772577233732223355535755557553735775775357555573757577555375555755555377555355577355537557557375575555757553757573575575575575755555555573555773555755557557755555577355535555575557577555575355555353755775573, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1401 : span 544 552 :=
  band anchorQ (L := data1401) (by decide +kernel) (by rfl)

private def data1409 : List (ℕ × ℕ) :=
  [(322222323325323232323552253335333272532522233533735523322355373323553323325325232523233525222535722373332225223227352535223232232222225532523222333222322522253222232222352223352222533222272352332332335322235222325232232222223532223322222227322237233522352223322222222222323522233233252532225238, 5),
   (323553323223225252523222552222222223322325532222735323522773323277722323532232332323222237252722332223332355233253222322255232532353555222325255522255325525332253332533322555222553522225552522522322322225532223323252552333355222333225333535225332252223522353223523335535325225552232232322353226, 3),
   (232373272357322323233722332722225737273227732237235352733253523233733253555233725272537532525252325255737233272323523232327333237223232337333333232223532372737233337273333223272253335722735222332227232257335232332333337223232357232327232323523373325222332233272322535353333322733223225227235333, 3),
   (233235533232232232523232225322222222233225253522227323223223233232732223337322333323225552372223223325323323552332352223222352523525535332225232335222335233255522555523535225332223355222233523223223223222233522235252325523353332225332253333532235322522235225352253233553533232253522322325223326, 3),
   (325323333323223223232523222332222222223322525332222332322322553323233522323232252332325753235252722332352552555255235222322235232532335535222323253322255325523352235352333522533222353322223552322522522322223552223523232352553355222553225533533225552252223322553225323535533325225552252252322326, 3),
   (325257573257572727277757375332272727272523272727272753537253525373735253555553735273527252537272527373523332723227777773372352332732227732333333333237273257277227535732273233523227373233273732527337522727733237535277333377725732772732332777323773773337375237723227323732325733775232273752222733, 3),
   (537773537372535275535353525323735352555752227573725757272537253727777735752727252737253537357735353527337373757375735375277273737353777373737373752373555373537573732373777373757373557373775773777523577553552773752773572373777373735253737273737375737375775573527375537573737375235773725355757352, 5),
   (777535757555777535355557573737753535353733373535753535237357777322322722777222235773335773232232575772373577755555355755575537357757753555557737577775553755575555753775753555773555355555573555755557575537755735555755757777755555557537557735557575575557555755553555375555757555777555753555553536, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1409 : span 552 560 :=
  band anchorQ (L := data1409) (by decide +kernel) (by rfl)

private def data1417 : List (ℕ × ℕ) :=
  [(223223225222223233235232325233222333535333223323222333525273325332757752325352527322355335323233333335355322222322232232257323532252522322222223523222223332225225222322222322225322233522223355222325223323523373222353225222322322222253522273222222255222732535225322235223222222222255222352332352, 5),
   (232322322322222323325323232323532233335353272532522233533737323322327555323357353273327522523235522232333532232252225223223332355223232252222225552323222353222322322235222232222552225372222553522252332322532325322223322323232252222223332223322222225522237253722332223322522222222523522253232223, 3),
   (227232232252225732332332325232532223533333532253232223533252553255325523323255525255723753333232773335733553227225222322522523235322323223222222337272722233322232232223222223222223222333222223552225235233233233332225232252227223222222335222232222222532222323352253222352252222222252332223523552, 3),
   (777777553577757577753537555755573775373537353337353575373522237277577227277777737373577333577277722757753557357755555535577557553735775555355575773777577577355577755555375555355557357537557557355575555777553777573555575557575755555575573755573575557557557755575577355537555555555557755575357555, 5),
   (752723233235223533222232232272727225337222237575223233322225272335235525252537232727232535235337552533223223223525333332352733233222352277323735372227222232237732273335322532323737223232233735237333333322733222232235332332222522333337327223322235323333233723332332723232233333373237272332322323, 3),
   (377252353737353737253537753535352537377575752575272737377535727253575372727773725272727772225353735773577725522737375737273537525732773735377737377232377237355537353757373237372737525737755737727577377752357755355777375257353772375737373555375257373737573772775577353737253757373737723557375532, 5),
   (233325252352532353532322522323232322253222222222332252535222273232532252332323572235353227333232355723323252222235255255523325322232225525235253333522232325552225552352535223355253532253522233332222353252252252232222553222532323255233535322235522333553522535225222352255522532353555552522353236, 5),
   (532222232322322522237323323325252323352235353335337232322235332525332733273533232737272753232553532323323232353232222232223223223232353223232232222223372225222335222522522235222232222732223532222733522232522332352552322235522523222252222223332222322222225322235233522532223522522222222523322228, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1417 : span 560 568 :=
  band anchorQ (L := data1417) (by decide +kernel) (by rfl)

private def data1425 : List (ℕ × ℕ) :=
  [(522727575777353757373577753577375727357735355535252755353735253222227352722252537357737377537277727373723535353275377772373537773752357537572735373737755777773725573777523735573735373775373527373775323772375737352732753752573727575752373737552737753737373757375237773725373557373737373757323734, 3),
   (572372757573735373737372755352777273755573525757555255535373555322372735273725253735323737753727772737232353535327537775237353727725235753777773537373755575757373527377772373557373537375537353737375532377252573235373275375257373777773737373735573755373737375737525257377537357772373737377732372, 3),
   (753777277757273537273735773535577757375577352575357525553537353533737773527222525373527373725372777273773235353532753777723735373737773575377777353737375557575737352737273737355737353737753735773737753237725257773527327537375237275777373737373537375537373737773777723237253735377237373737773237, 3),
   (222522533232323523323335323225223252323222332222222223322525352222235325522223323277522333732222332322355225252522222532332333255253222522235252352535353222523253522233523525552233532553322353222353322225532322522322322223552223323232332555335222555223553333223532232223522533223523555533325256, 3),
   (573757357555553555753555733535553535353337555737373535535555557535527777775723337357775733332772737777757537777775375575557775777535775777577555355775757555555555553535753577757555557575755775753775555737555777553757353757757757553555555755557535355557557575575575575737553755553557755555555536, 3),
   (375577753752523537273537372535772535353525323735755555772757273755357272535753727322735752727257737253573735775777357777373777377735375257275737353757373772773737373575373537773732373777375257377557375235573777523557353552773777573537373757373735753772773737375237725755573527375537773737373732, 5),
   (333222522333232525523525555323223225232523222532222222223322523532222232327222733323257522373332275332323333223232522222532532553235255222322235252552553553222325235522255325525352253552553522533222353522223352522322522522223332223525232532553353222353223355553223552232223322353225323535355536, 3),
   (537255572772757777735372737372755353777573725773555353575257535373575322222735772225253735272237753727335373757353535327537573737353777375735553757773537373755775757377577377752373577373537375537355737375527375237573235277775377252377757573737373725373755373737375737527277375537355772373737373, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1425 : span 568 576 :=
  band anchorQ (L := data1425) (by decide +kernel) (by rfl)

private def data1433 : List (ℕ × ℕ) :=
  [(353725553757277757573537773737572535575727552577353525755527553537355532222273527222525373532373775372753537377735353527753777373735375772773575375727353737377557577737552737773737357737353737553735323737557737373757773577375537375237577777373737372557375537373772573752523237553735575237373732, 5),
   (337222353253222523252232252225732332352325232332223335333332233232223335252553275325553523235725253223323232222352323235333222225222322322533235322523223222222333252722233522252252223522223222273222333222233352223253235233253732225252252223223222222335222332222222532225325532253222332232222238, 3),
   (772375527273735333377273227323257572227775737373332272727272523272732272753555253725573735253755353735573275227573752272753723377727752373253373322332732325777335333333277273257323727533757723233723227373233277277377327522727732732533777333357373232372737332732573273323337377257723727327232574, 5),
   (233572223332552222252322322522237323323523252275372235353335322332322233352725332533273755232537252733223732322223523232333332222252223225223732373225232232222227352325222335222322522233222232222332223552222235522232322332352537322255322323222252222223332225322222225722273235522332223522522236, 5),
   (232253533222522335232525525525553323223223232523222352222222223322523552222532325722223323275322353232535222323333225232522222352352533233253222522253232532355333222325233322253323525532255552533522335222533322223532522522522322225352223325252552353533222353225335555223352252225522553225525326, 3),
   (352332222233323522232525223223222223253235252322753222353335353222323222353327255327332552352327552725232235323222235232323553322522322232252232523732222322322222233722222223332223223222372222322223322233522222335222325725523523353222555225232222322222233522233222222255222332553223322233223238, 3),
   (222322333332225223352325235253253553232252232323232223322222222233225253322223323223227233232535223533522352223255532232525222225523525532332352225222532323323335332225232535222335255253322355325553225532225555222255525225225225222233322233252523325555532223532255533532235322322235225552255226, 3),
   (272757275775272237753333375727373232572727273727275753322727272725232727322727555352535253737352537553732757733227273737273227535233323727723732733733273337372732323373333327272757577772323332327257337237275232332772577253575227575332325337773333323732777727773327323732533733373737772732273233, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1433 : span 576 584 :=
  band anchorQ (L := data1433) (by decide +kernel) (by rfl)

private def data1441 : List (ℕ × ℕ) :=
  [(575753557273775277535373735377735373725357725353535253237252535753727773737253572725357537277777357527337553757372737357757577552373737773777353752773727723537273737377772723735753735377737573737273772273725773772257737777735775535773737577735523737573737353537523737373752373757555735773725374, 5),
   (527373537535555355735755555357555355573353557353535333755773535373753557775773753332777572333735772723355573557555755553755775537577555575575553577577757755535557555755555555575373575357775775555557575577575375575553775775755375535375575575775355555577575753735555775755577555557773755357555352, 5),
   (755272737722275273237353333273227773232373732272777373723572727272725232772322727535352535255737352535233332732732752573737273227733233273757272732735233723377272257573353333332372732777737375332323227333237275257332752273753773727575332775337273333325237327727323372323232535733373737772732273, 3),
   (353775753577273725277537375235373735373725353735353535253237253525257527775737255572725372537273227372573737553752772737357727277577773737573727353777773257373537373737373737373735553735377737323737373737773755773772355737577735577535525737575735373737573737352537725737373752373777557735773732, 3),
   (225223535253572223332332227222322322522222325323523232525352235353333337732322235352725332753272377232337232733223732322223323232335332252232223225223532353222232232222227332322222333222322522232222232222532223552222335322252522532332535322253322527232232222225332222322222225722275233322532253, 3),
   (373535557535372735552755373772353757353737253537353535352537373535352535522757377525727253575372777773753737377537572757373557777725523737375737573537527737373735377737375232375237353537353777373237375737525737355737723557375757357725355277377777357272375737373575377227373737523737575577352732, 5),
   (322232253332332222233325322252523225223222223233233232323233522535333335225523222533335353235323355553323332523532235325222232252523323322522522252232255725352252322522222253323252223532223222222352222322225322253722225333222325323723323735222533223252522522222235322235222222223222572533223338, 5),
   (223532332222322333532223225332325233233253553252252252323232225522222222233223235522222353225222533232355222323222532223233352252325222225525525532532332225222332325525353332223252553222555253233522335323555223552223553222255325223225225222233322253232323523533332223552233553552253322522233236, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1441 : span 584 592 :=
  band anchorQ (L := data1441) (by decide +kernel) (by rfl)

private def data1449 : List (ℕ × ℕ) :=
  [(737755773373577357573373555535757575535575555577735355755777737753735373733273535553735237357775773773275573757573555573535757555353535573557555555355555575537357757553555557737777775573555575555553775553575773575355575573755555557775537775735755755757777555555755735757735555555575577555555553, 5),
   (332237323273723222733323772235333332327332333272357222323235757332722223722273227532757255552553273523523233733332723723232533322272227227753332253327323223222322333232253333332333333235723232352735233337253533723272223333222333222332232232232733232532333337223733322232332232333223323322222278, 3),
   (237723232332222337273327372223333333232733232327235752232323373733725757223727775273273725555273327352522333223333272372322723332252722722323333725332732352325232233323225353533233333353222333232233523353322373777352227353322273725233227223223233723223233333723323233723233233535332333332722224, 3),
   (232733222322353325322222333235222327252232252222232532352325232332223535333332233232223533252733273327333322233222233322533232222332323233373227223222322322353232322223223222222337272322253522252232223722223222253222333222273352225233253235233532223732232522223222222335222532222222532222325526, 3),
   (532332235323322223572773272222233333332327732353272357722323235737332737372222273227533222255352533253722223532233337723523732737322322727222753337223272323523227322333232253333377333333532223232372237233335273733223272223233222332252332232232277537232332333337253337322237332335373723373323258, 3),
   (335232225552532222522535332225223332523253255253533232252232523232223322222222233225233522227323223222322222333222523222332223253352232323222223325325352532532225222552323323355552225252353222553233255522353323333225332225355222255523225223223222255322233252323325535332223552253355352253522556, 3),
   (753535573555353737353753555535773575555535577535755335355535353533355555353537352357775577375332777757255737357537555557357755555555377555553755755557755575355757775775553557757555555555557537357535775557557555555557755537557555377577575537753537557577577535555577555575373555575555755755755757, 5),
   (272727522223522737222223332722233227222232732327537332322322525227322253222222223732232353225752523552737232327327227232373332232333273323235732235273337323277332332223222253233353722232223322222327333323222353233332237337333352573333333227333727322323323372323273333333223723522373335332733273, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1449 : span 592 600 :=
  band anchorQ (L := data1449) (by decide +kernel) (by rfl)

private def data1457 : List (ℕ × ℕ) :=
  [(233535252223332532222322533532225225332325235255235333232232252325232223522222222233223233522225353252225522222533222323222552223255552252325222225323323352532552225222332523323553532225232355222333233235322333523535223332225553222253525225223223222255322235252323525553552225352233533552255336, 3),
   (753737353735373535252535372737757775353737353727353737253537353535352532372575253555525777372535727253757752555537355737523537575727373557573775525737375737373537525732573735373737375232375237357537353757373237377737723737357737375557375752355775357757377777357237377737373525373727373737523737, 5),
   (727253537332732375527273732377527273725333357322737573257773227775757377337272727272523272732272755555327223337375757333333272753722732273727522773723332373752772753373332337727723232335333333277273227273732337732277733222727723233273732725337372757732732737227333332373232272732333232577773323, 3),
   (233322222323332225223535253222223532552222272322322322257325323523252273322235353335337232322235352527222332233353222337232233223332322223323232333532252252223223225332333227232232222223332323222335222522522232222232222532223332222233522252552352332352322232522325252252222223352225322222223336, 3),
   (552223333323222335233222252253553222522335232525325325353323223223232323222552222222223322323332222532525322532222255322252522233222323535223232522222352352333233235222522235252532335353222525255522235523323532235552333522533222355322223532322322322322225532223323252552555535222555223555333238, 5),
   (725727352537332732373527272727572527223735333357772757325757572227377757375332272727272523522732272755737237523337375757233333273273222277777272322753273332723272573753372327333737275732337333333727273227573732233257223233277727722733277277525357522727532777537227333357373277772732332257372738, 3),
   (223522233535232223352532222522335332223225332523235233233333252252232323232225522222222233225253522222532253223522222353222523222552225233552232523222225525523552532332223222352525525333352223232335222355253235522533523535225332223553222255325223223225222235322255252525523533532223532233555326, 5),
   (535553735755535573575357735353573557735573535555535555535755335377535353533375555373537372355555557357355557537755737355537555555355757775575375575553757755557757755355757755555553555755575555555555535357535577557555575757555755537557557377577575537573537555557575535555577757575373555557555752, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1457 : span 600 608 :=
  band anchorQ (L := data1457) (by decide +kernel) (by rfl)

private def data1465 : List (ℕ × ℕ) :=
  [(375537252727275755273777252577253537257537772777573735375737377775355727377525773555555555255535373575375775372537525727373557775527525535373757353535327537777237353727527735753777373537373755775777375577372737373577373537375537353237377577377252573235773755377277373757573737373735573755373732, 5),
   (222332235337222325532223223333233222375332732225252322322322222323323323232323552253535333272532322253372325322352232333222335232533222532322223725252335532232222225223223332333223232252222225552525222353222322522235222232222332225332222533722252332332532353322223322325232252222223332225522233, 3),
   (373272327372727325237237227575727235327372332275252273323723323522223372727273222732257225757522323332335723223272332325773272252325753322323337233232357322322533333232753323322237232732333233222725223272273222333332223532333522333573333222233533332273357723223733233275252533353732722533223278, 3),
   (555552253222333352322235325322225225333322232233323232532352533532322322323232322253222222222332232555277252522552235222225352225252225322232555322525252222235253253525325322232223325235255533522252323532223352532535225335235352233322233332222553232252232232222555222552323233255533522255322328, 3),
   (322222532253322222527352223223533253572223532332227232322322522257523323325252323332233353535322732322257732722322532235353222333232735225532322223523232333732222232223225225352333227252232222222372527222535222322522233222232222332223332222735522232372352352557322253322325222252222225352222356, 5),
   (553737352735253535355255373535355535572735555775353737353757353737253527353535352557377575252557222727753333373737355737755537353237723537573737373577575775575752377737773537575737577235373737373727525237355537353757373237375737373737255737722577375777357725357757375777353737375737373525373725, 3),
   (737557575357735735355573755775335375735255337355553777775753555757537753537577757753755353535373337353773222377773575355755555575375777377557353555755535353757355775557535575557553735775555355575773757775575357577755555377575355557355535555557375575555775553757573575575557575775555555553775573, 5),
   (332732775727772725553733272727552727572722252752373533333727275732273777222777777737733227272727252332255527253333725727333737573753333327277327273257522772277322333252372777327337332733273727372733733333327727773757523223277727573322322737573327727737537737273753277773525733337737323277272724, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1465 : span 608 616 :=
  band anchorQ (L := data1465) (by decide +kernel) (by rfl)

private def data1473 : List (ℕ × ℕ) :=
  [(537377575753557355353555735757573373557352573353555535777755535557555777735377775753537553737353533373723232523777735573557555575553757573755573535557555353537573577755575355755575537355775553575557737577775553775777555753755753575573575375555773755555557755535555735755755757777755555755737552, 5),
   (353737555555357537735377573555777335377535257337355753775777553577755527573535575577553775353735373357532373272757773557357755555555377777375557353575575535353757357755555535775557553735775555357555573757577575357575555575375575357557357537555577355555555777553577573555575555575775557575753752, 3),
   (732332737327727372755755733277727352727772737252722375533333732273732773777272737772757333227272727252225255525273333327722333737572773333327325327222727522252277372337737327277325337532733273232323233233333323727322757372723773227323322272772323327523752737737275753323753522733333737273277273, 3),
   (722322375353272327222727227257732727572272235327222327277252727323273373522723222232272722733737223757373737273535723223222352323273522232722253322323732733232337322352733323232753323322235232332373337222323233322253273333532233232373722353223333322233533332723337273223233233277252233323332758, 3),
   (553775553555553755373525553555355535573535357355553557357555553557553575733535753535353337557735373735323373537525255557753575573735553755555535575577757537757577375775555755557535775775557555355775555557555555753535553577555555755775555555553775555537757757553777353757555757753555555755555532, 3),
   (577735373755757535553773537577355557733737753535733535555357575555357775552775353555757527375537373537723723237327227777357735575557755737777735755735357557553535355735775555553555555755373557557535557577375757755737757755557537755535755735753555757735555555577555377757357557555757577555557552, 5),
   (757355732353737355735753737353725373537353535272737355775377252353737353737253537253535352527372555753737255735273333375257353737757537353252523537523777373577275755572737375737373537527732273735375737377232725237355537353757377737372737722737757737527577377777355775355777375257357272377737373, 3),
   (557553755553555753575373555753557355535553535355375753757352555553575553575733537753535353335557737373523323777532325255557553775573735753755555735575575757537755755375775557775557535775755577555357575757557555555553735553577557755555575755755753775755737757757553755353755555757553555557775552, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1473 : span 616 624 :=
  band anchorQ (L := data1473) (by decide +kernel) (by rfl)

private def data1481 : List (ℕ × ℕ) :=
  [(255223225222255533223522253333232223352532222322333332225223352525253233233553232232252323232223322222277757377733277773232255223322222553222325222352223253352232523222225323525352532552225222532523523353532223232553222335233255522535523333223352223535222253523223225225222255522233232525523526, 3),
   (332255235233332222235223532237232553222337333323522257335253222523232252232222232352332323232353223353372725777727222727252332233223535322233523255322335252222372323253333223222222322322253253322323223222222553232322235322232232223322225222253222335222255322222233233233235532227332232525222256, 3),
   (355737573535755737373537255727272755273777253537353737257552272757772735375737353735352727372555573525335333232323252353577755372537523277372577577527527535373757353535375537575237353737725735553777573537373775775777375527377737373557373537377537353237375532377252773235373255375252375757575232, 5),
   (523322532352355322222332233337222323532223223333233222223352235723232322522322222323523323232323332233557577252332322225772525522352255373222355252533227552522223725232533332232232225223223522335223232232222223352523222333222322522253222252222532223372222353222222232332532333522225322323252228, 5),
   (723577332272322575353272372372727522257737227372222235327222357275232522323225323272723222727322722732335353537323737273535723223272322775773272272723753322323232733232357322352233323232773323322235227232323535222223253722223725333732233532373322323223333723733733332273322273223233233223252333, 3),
   (535773557553555553575753755373525253555357535273735357375573557357555553557753555533535573535353337557527222725523237332722255555753755573735753755555535775755557537757757375555557755777535575775577555355775755557555555553535553577755755557755555775753775755737757777553755353755555757753555553, 3),
   (352323322352332555322222332233322222325532223373353233222373332332223232322322322222323523323232323352327272725752332323777272525322332257353222333252353225552522223225252537552252232223223227572535223232252222225352325222353222322322235222232222552223352222333522222732372332353322275722323228, 5),
   (337275735775537775535755535753535355535553575352537353553753537573535555535557535757335355735353533355775252323253235523355272555555537555737357535555557357755557575377775773755755557557575357757555575553557757575555555557537357535775555557575557557557537755557377577575537753537577557577535552, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1481 : span 624 632 :=
  band anchorQ (L := data1481) (by decide +kernel) (by rfl)

private def data1489 : List (ℕ × ℕ) :=
  [(323525233227323325553222223522333222223255322233753332352223733327357232323225223222223235233232323233237772575757523277722257723255223322533232223332325332233523222232252523353522522222232232273323332252322522222235325252223332223222222532222322225322233322225337222222323225323335222753223228, 3),
   (377533353775575735373755755735753553737577375555733735773525533735577357777555357575755775353777775577752322232527223523235322237757357535575555757737575737555735357577553535355735575555753575555755373577555535557577377757755735755555557537757535757735753555557737557555575555355757355557555552, 5),
   (373335557535775535555735755535753535753535573555357535353773553537773525555535755535555335355735353533733325272723275233375353272555555535555737357535555557357755577575377557573757755557755555355757775755553555755555555555557535357535577575557577555555757537555555375557775537773537557577577532, 5),
   (735323523233222323323533222223522353375723233322235753532332223753327322232523223223222223233253232323273322272575757573272737757723235223322533732223552325532255525222235252523333522522522232232223223532232322522222235325252223332223223222552222522225522253322223532222725323323323555222753238, 3),
   (373533373575355755355555357575377535353535355735553537353535537527357735355555357575355573353575353535722333722325232252337523732225555575357557373555355555553557555755753757575737575555775555753577577557555535577575755555555575353555355775755555557575577577377575573775777755377735375755775772, 5),
   (235353232732332225233255332222235223533722232353222337333323522222335223572525232252232222232352532323257733377575757727733232377577232552233223533322233325253322555232222322325253335223223222322322532233322523223222222555232322233322232222223322223222255222337222255352223235232253237552222324, 3),
   (535753525253775375235577735373735373555373535372537353725353577273575275535373735373735373725357775353723235527535353333225373525533337527735773775553735577237553757577737355727772577777237773737353752772757523537273737373252373735553735375737323737773772773755573772755737775235575535525737573, 5),
   (325373533377577357755375555357575375537355525355535553557373535735537355735755555355555357573353755353723222233222323222352337753322325555555377557373575375555553557557555553755557537555555575557553577577557755535777555755755555555373555355755575575775575557577377575573755575755375735375775572, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1489 : span 632 640 :=
  band anchorQ (L := data1489) (by decide +kernel) (by rfl)

private def data1497 : List (ℕ × ℕ) :=
  [(372235535233232332252233235352222253225332222232235222322333323357222353235222727232232232225752532332377725773235772577257527372235773252532233222535522233527223522573232222532323233573227223222322322535237322325223222222235232722233322252252223222223222253222353222223332225252255233233732257, 5),
   (233332222232232322332232252222353552235222333332522235325322223225355322232233523232552332535532322322373227572227777777777573727332777732522352253222223332223252223522232555522323232222235233233325323322232223325253233353322252525532225552332535225335235532255522233352222353232232232252222326, 5),
   (532222553352532323522322532323522222332253322222523352225223335233222223532532227272322322522237525323222732252727357725772575273737372732523322532233353222332222533223332322223323232333232222252223225223332333222252232222227372722222333222322322237222232222732223332222233522252572552352332358, 3),
   (553333775737773335375557753537355575573555357373775735557773373775357573373557535777575535757555355735723725375227332523222722552323332225577735773557555755753757773775573535555555353537573557755575355575575537357777753575555737577775573775757555753755753575573575375575773755555557775537775733, 3),
   (553723253735333775753557553777573575553555353575553557355535253535355375553557355555553555553575533537552323232227337227272725523253333227255557753575573735753755555735575777757537577757375775557775577535775755557555357555755557555555753535553557555555557755555755573755555737557757553775353753, 3),
   (232737273232222737232273322723223723537223273727272732373327272222722333275723322722227253232723532722273525252575372735353535353237372735355252235223723232235222322222233223233352332323223223322333532372733233222352227323735352225232332737332723332322337323737223232233337222337333322733575224, 5),
   (375537533537353337755735575537775535755535553735755535553575352737353553752535573555555535575535755335722223232322233353232523225235257352232555555535755737355537555557357755577575375777773755755557555575357757555575553577557575575555555535357535777557555575755557557737755557375577775537773533, 5),
   (223225322223353273323235225725323335222223322533222223223322232233332532222233325322252523223225222373327357777322527323727272575752737223727327273223322733352223322527352235323222233232323357322722522232232255523732252322322222273525252223352223223222332222322227322235522222353222523325523336, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1497 : span 640 648 :=
  band anchorQ (L := data1497) (by decide +kernel) (by rfl)

private def data1505 : List (ℕ × ℕ) :=
  [(537373535253575552525775537773537325537373537355535353552553735355575357727372577553737373537773537372723353323232323552753333353522557352533337237273577377575373577725275375237573735773777557757373777377735377757325772353727373737577252373535373537773777373737377277377577373725773757523557752, 3),
   (353577357727355555252577553752352757753737353735553535353725373537552535772735357755373737353737353737332337332323232335253353335357255737275353723727352772557537353272522537522757373577772735773737375737573537775732573735377737377237373737357537353777373237373737723737557737523577377777355772, 5),
   (572725372527273725577525352772577535755737377537357727273755573737252557753737257552772777573735377737525753233755573253552333333333275323252353377775375537523237377577575537727535373732353535275537773737353757375235553777273537373755575757373537377772373577373537377537353237377532373737777733, 5),
   (755357775352355373533375755355755377757357575375537355575355735553575353535537555355735755555357575357722232535232323222333752722222332322573732725555555355557373575375555553557557555753757555737577555777577753557577557555535555575555555555575353555355775575555755575555555377555553775577755375, 3),
   (723372527372555273727572572273253372773273237372727273575573327325735272727523775273237753333373727273335375525275735573527352727272723372525352527333327275233373732377333332732532727327752275227532733273732525757737223273327325237373353333377772737772737572377327257332737275232332737327253773, 5),
   (357332352735727532222575732722332332252272333235773372333332332233323273723222753275722235333332327532227273735253737373535572535353535275525272535233332235723322223332233333223323732535322222727225753333253272323223272323333232733335337333333335723532352233233232223533273322233333722532232328, 3),
   (372222727232257275232375257232223322223222253332723272227272722223322275737272333272223272722723233233327257525373525252525372735353535373237372735357232233223723232532722222222333223232372332323573223523333232327733233222352327323735352227222332757535233333322737323337223235733737257332333338, 3),
   (322332232232253372255332753232352253233233352222233225352222252333222522333323337222333253222523252232532373527773727777725775235757577257527372237273252732233223353322253227273522523232222532323233533225223222322522333237322225223222222337232222233322252252223222223222223222353222233332225228, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1505 : span 648 656 :=
  band anchorQ (L := data1505) (by decide +kernel) (by rfl)

private def data1513 : List (ℕ × ℕ) :=
  [(553735577725372525272755373525357737573535755737372537555727277775373777257537753537252537372777772735555525253533235535375733352333333353277323272353377755372537523227373577777537527535373727353535577537573737353727525235753757573537373755577757373557372752373577373537375537352737375532373735, 5),
   (555735323535273537253575552537573537573537327537373557355535353552353735355525357727373537753737723537352325252323375323232323352733533333332557552533533772773557375575373577373775377777773735775757755757373777372735377757273737353727373772327237373535373537773732373727375237375557377225573775, 3),
   (235322333232232253372255533253232352237233232332222233225352222252233222322353323322222353253222223232273732223777773732273225272735772725757527372237273252332233225333522253722233522323232222532323233523227223222322322353235322525223222222732232222253522252232223522223222273222335222273532256, 5),
   (733535753775733575335357573777333535755757353735757575355535737375573755575335357735357337355553775777532355733337732323373537352733272722272237232323232357573575355755575557375777377557353575755535353757357755557535557557553735777755355575573777777575357555755575377575355557355537555557355555, 5),
   (735553735323535773575273575352575772537523537275537373557355537353572553735377575352727372527553772723725372325252323555323232323352553533333332535552753333737273557375555373557523755375727273735773757555227523757377735375257272752353737373737323737373555373537573757373757373757373577373735773, 5),
   (273527227723375527772555773727372527273273273253272727272737277535773327322755272727722235275237353333353525355555355725273557353527352527272723372525352525333332272733373777273333332732732252377737522227732233575232527732535233273377322757773323333327772777273272323327272727337277273732332733, 5),
   (537352577353235357735352535555525257735375235573235373735773525373735372537353735353537273775575535375323273723252723233553232323233527333333333725575725335372527735273755553735323737353777273737357777577552373737773757353757773277723537373737373237373735753735377737323737773737373725573752352, 5),
   (533222353225332322322333722553352332323522522532333522222532233322222323352225223533233222223332552222527323737773737777737323227257727357577257575273722357732227322532233355222537222235225332322223323232335332272232223225223552373225252232222223332727222535222522322237222232222232223552222278, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1513 : span 656 664 :=
  band anchorQ (L := data1513) (by decide +kernel) (by rfl)

private def data1521 : List (ℕ × ℕ) :=
  [(337275527523723372527572535273727572552273253377233277732572737273555273327322725272757222235272737253237375525553555373725253757353727352727272723372525552725333327272733373732777333332777532227373772223227532733773737272737737273523357272757273353333332572777272772327332322777332737273727777, 3),
   (323223273723322227272322372727322227372322533252232237532352232722272727523733272722222723332722232727272725273725272575253735252525753727353535353727373727353572722327232232773352222252373332232323273323232232235233337323272332332223325223232333722252527322377327533333225323232322237322333326, 5),
   (527553553373577375553355733337557355733353555575535373775757535573553737777375557533735773525533735557557753733233553333273232357333253272327222523225723233322275777357735775755757737775735755735355555553535375735577555753577755755373577577535557577375757555735557775555537755535555735753555753, 3),
   (327535322235322533252232253372233332733232352253233235332222233223352222252533222322333523357222353235272325232373727223532273727272777772735772575757527372235773252532233222535322253325223522523232222552323233523225225222322522375232322525223222222537222322253522252232223322223222223222335238, 5),
   (355777553725253775772725372527272755773525355752772535752737373537753727273755573757257527553537252552372777275523253725273533233555355553372353333333233323252353577775375537523227372577775537377535373732353535325537577237353777375235753777373537373775577777377537372772373557373537377537353233, 3),
   (333323553222333223372322322333722555332332323322522332323522222532233522222325332225223535233222223532232222732273722322235322737277777752732357727272575273737372732222322332235535222337252535223532322223323232335232232232223225225232333222232232222225322325222333222322522233222232222732223528, 5),
   (535352235322233322537232232233372255335253232352233253235352222253225332222252233222522333325357222333227777272727372227373777273577277725272737272577257527373735773232332253225355322253727223522353232222532323235523223225222322522535233322525223222222532232522233322232232223722223222233222328, 3),
   (372727233727252732377357552237255557372757252727327337273327323277273727752527332732572527273727573527352753575757552557353537372527553757352755272525272337252535272533332777723337373237333333273253272732573722272753273377373752573273723327337727273757337333333227275727773732233227223233523222, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1521 : span 664 672 :=
  band anchorQ (L := data1521) (by decide +kernel) (by rfl)

private def data1529 : List (ℕ × ℕ) :=
  [(522222232222533222552223253235223335222223223232233223223222233353225322233335252223352532222522335332323222732337777733233325777727777777757723277777777757377733322223232235223322222355222523222532225233332252525222223523523332552352223222332325325533352225252353222333235253322535325533225328, 3),
   (252222223222253322255222323325322333322222322325223522322522225553322332225333325222353253222252253333277337773232273277773327572772777777775722277777777775722272777777325223522552222255322232322235222323555225232322222532352333233233222322253232332553333222523255522253323525552255352553322326, 3),
   (557557575225577373557355735352735772535753525372725375235273755373735373555373735373537353725753537273553557327252523273723252523235553232323233525533333533725555527535372727735573775553735323772753757773737357737273552377237773727353777573277723537273737377752723735553735377737373737773752572, 5),
   (353555373757553573373555377773357533737555357533353575575735373755555735553573535777375557733737753555522223355257772323235553235575232525522557273323222225223723233322257777355535575755555737577737555735355555553535375735777555753557555755373577777535557577375777757535755555557537555535557732, 5),
   (753552557527523537257537755727253775252732553555253557377775357527373775372557272777755737772525772535552333253727353535232537252337332355375733333523533353532253232723533757753725375732773775777775777275353737273535357775375737373537273757355537573735373737757777773735773777373735573735373755, 3),
   (322223222222322225332223322252532352233352222232232322332232232222333532253222333352522235525322223225232577733777323377327332332757772277773227577377777777777573727777777252522552235222223332223252225322252555322323252222253233253325323522252223323255235533522232523352223352552535223555255528, 5),
   (527353557353757553553353555377553355733237557377533353755577535373755755535753553537557357575533737753733722523352275273223232323533752232552357357252325252727223723235322277757357535775555757537775735755735357557553535375735577555553577755755373557775535757557375777757737755775557537755535552, 5),
   (222533522333332333322233522333233732235222235333233252332273233253332222235223533757232353222337333323377235273227352323373727372237773727773737357733222725757725227777372577232552235225337322233325235322733232222372323233733223225222522322733235522323223222222353232322235322232272223322225233, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1529 : span 672 680 :=
  band anchorQ (L := data1529) (by decide +kernel) (by rfl)

private def data1537 : List (ℕ × ℕ) :=
  [(727232727372727233727252727775357353237255527372737252727775337522327573757725727255537332732775527273725353327252533373735552555555535572527375535372735272525272337252555272733332737273337375727233333273273727232373772222773273337375752775753372327332757723737337333333237273257273727533737273, 3),
   (777723272737272723373225272757335755225725557737275725522732737727332757775722372775352733273257252727372535332525253337575535255555353535252535353535275527272525233725253527253333727727333737323773333327277327723277522722275327335737572777327337732733373227327733333333272727773732377723777728, 5),
   (555552735355535355757355335355537555335753353555537773335357557573537355555773575375353555735555753373572233322222335722777725323223353572723233575773525732523232222372323232223775735753577575555773757573775573535757555353537573557755575355555575537357775553555755737577775553755575555753755552, 5),
   (533223322223322222523223275723322227272327372727325732372337733252232222333327232722272772522223322722252535772735375525525225273725272575253735252525752227353535353527373727353522222327232227573332227232225332232323223323235732235273337323525332332223725253232373222222327327227327733353225326, 5),
   (253325532222322222232222533222552225253255223333222223223232253225225222255555225522253535232223352332272322257757773377732323232733233325727777727277757722777777777757222733277773252253225322222555222325222332223253352252323222223325525532332332225222332323323555332225252555222335235255322326, 5),
   (352223257733325533327235322233322337232232233222233532733232352257233235332222233225352222232733222522377272735377727227777272777373777223527273577772775273235757575757527373735773272232253223353522233727233322573232222532323233323225225222322322333235322523223222222535272722253322232232223238, 3),
   (553575357355375737373357355557357537553527553753753737333537553577553777573575553555353555353557357535372723237233332757235333332375532373222323752323232227337322252723323223535723255557753575573735553555555735575757555537775777375555557775555535575755555555355775757555555555753535553577555553, 5),
   (353575577557373557353727553573373557375753357733235555373533353575577535373555757735553553735757375555522525352333322223375235372273237773233375232727523737257323222527223523237323277777355535775755757737775737555735355577553535375735775555753577555755373557557535557557375777555535555555555533, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1537 : span 680 688 :=
  band anchorQ (L := data1537) (by decide +kernel) (by rfl)

private def data1545 : List (ℕ × ℕ) :=
  [(737735553553573757373733573555773555355535257535733537353335255535575535755735755535553535552535573575735525232532233322372333333323253323233223233723232322233325252323233232775352252555555537755737355537555555355755577575377777573755555577757575355757775555553575757555575555557537357535775555, 5),
   (337233222523773532353532725332223332233525223225337223553325323233223323323733222225322535222225233322527772732273537757722777227322737377737357777373227777527523725772725752737223577327273225322735532223372325352237323222233232323335322322522232232235523332272322322222273723252225332223225238, 5),
   (352223322232225533223535325533257333223552337322332222323332332323322532352535322222332233322572323332337352727357722357727273523233737323737377735777737373577333777272727252332273777272523522332235323222335252353225532322223225252537352232272223223223532335225232252222225552525222353222322538, 5),
   (252727253735372735375525352755773725273532353727357725357575255537553757357732353737352735553737357225552322535323352722333533232525232757232725232355532323232355275353533353255757253333525227355737557537353252523537527777373557772735773772377737773537575732773735377737377232723737357537353752, 3),
   (222253522355255322223222222322223532223322232532552233352222232232322352232252222353552233222335352522333272577772777577577733727323232327777777772272277777777572227777777777573727777777232322332253222225532223252223522232353322525252222233233255525525522232225523235233555522252325352223332326, 5),
   (222223532253725352222337373732322327372327222727232737272732572737233753322723222253332723275727272732252725253535253577253537552727272527372527257525373525252575222735353535337737372735357252237223323257735222322222333223233372332323573223725333732327333233222332527323337322222272235237732724, 5),
   (537373525377555552735355737375755355337355537575335753333775735553335375557773537377555753555355373775225532372222225235322272337727555573323755373572723227573773325532323252322572323332725777735773577575755573777773775573535555755353535573577555555355555575537357755553575757737577775773575572, 5),
   (523533322235222322233332533333223532223332233525223225337223353275323233225523323733222223322335222223327272227772727773537757723322232277737222722353227372732272777523725772575752737223727327253225322533552223332323332255323222233232323335322522522232232252323332222322322222223327252223332238, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1545 : span 688 696 :=
  band anchorQ (L := data1545) (by decide +kernel) (by rfl)

private def data1553 : List (ℕ × ℕ) :=
  [(555373535253575775537353555373577573553373557375773357733537755373533353555575535373575755735573573535535235357722522222353322523375237253253235523335535232327775537253322252223225723232327275757355535575557557537577737555735355557553535355735775555553557755755373557555535755577377757555537552, 5),
   (557553735537735753573573577373533573555773575375535577537237537373337257735775537555735555535553535255723332373233723232752233722572333333323333323537223272223232322273372272525253233522335222555577537555737357537555555355755555555375555753757755557557755357757575755553555757555555555555537352, 5),
   (757775353773553575355357377737373357377535377537553527753553253735333525773557553557573575753575353525332332235323332723272253522257235333332357232333222327322323232227335223222722523257732722255557553555573735753755555735575757557537777757375775557775755535575755577555357575557555555555753535, 3),
   (557555353735753575575577353557353537553553373575375773357733737557375533353755575735373755555535573573525555225373322527532333322523323225553723237223335773232577273753275327232222223723232322235777357735575757555737775735555735357575553535375735775555753555755755373577755535757577375757757732, 3),
   (755555537373575375557755737355735372757357335355737557335753323755737253335377557753537377555573557355522722525533732272725233332222335522737737323325333325323235377273225732522272322572323332523577735573577575575753777773755573535757755353535573577755575357555575537355755553555555737775755553, 5),
   (725737775535772775373537273537755525727577375577353735357735752535557525357725377735777735373735273525772723255327232553532357272333352325252523253523272523235533232323235527535333533725355525333337373735573775553735323737553752575737355727375552577237773727353752573277523537273737523237523736, 5),
   (377737373535553735373727355525373525257725372525375557572537352527325535752535373757753575373737753755352527575357275723335733252523532557277527352327552725553323375735535355233353335322332327233337577537553752377737557777752752553537373235353577553777523735372772773555377727353737377577575732, 3),
   (232233333357222333372352535222235722223232232737237222222723275727277722273723373332272322373353522372252725255235272525353525357727353735272727252737252725752537352525277522273535353533773737273535323223272372773723522222725773322323732233232337322332533373232753323322233227232333232222325224, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1553 : span 696 704 :=
  band anchorQ (L := data1553) (by decide +kernel) (by rfl)

private def data1561 : List (ℕ × ℕ) :=
  [(572332333222225727222323232737377222225732577327577357332352732227532237573732222372332227372323232253253577273735372735753537352725753552372757373725273727253735253737373535372535353535273525272535233332735753322223335733333223722727235322722727223753333223322323223227327333233233332332333357, 5),
   (353557555555373735753555777557373555353527573553353557375573355733737557375733353555577535373575755535572522525377255332222522232333222523373277357523233773735772232527737753255323272525225523237327237757357535575555755737777737555735355575553535355735577555753557755755373557575535757577377752, 5),
   (537355755555535373555377575552735355737353757355337355737575335553353575535353335357557753537357575773737233272532525237772222273233332272333725537233323752323325323232222525225232523272722372323732223775735573557555555773757773755573535755755353537573557755575355575575537355775553555757737772, 3),
   (357357557555777373553773555355357377737373357355575375535553535753553553735333737773577553777573575553523272353532332233323572723255273372355235333332353732353322323722323232227335323272723323355535527255557553555573735753755555735575577555537555577375575555775555535775775557555355555755555552, 3),
   (222333225522232353533723522232223333255353277353222353223372322322332222335352332323522532532333522222573775777722322732222777273227353775772332225227773737773735322737277727252727357727257575273722372732727322332235333222533222535223732322223523232333732272252223223223332373227252232222223324, 3),
   (535337233233733322372333225327333237237757223277232722232722222723323727273222273723223332222322575323253725352527252735272525353525357725353735275227252737252727252537352525257522273535353535323737273535225223272332323233322232222253322323233233232337322322733333232773323322233232732353535258, 3),
   (357222727333732372727722227322732232722372727233722752727773357352727253527372757252227577337727327323337253725335337572735553325273725353327252753573737552537355537352525575755352735272725252337252535252533332727273337373237733333273273272257575227272773723332373227773253723327335777273732278, 3),
   (223535222532253525222225332233323332222522222232222533222532225253255223333222223223252235225225222235233222777725772733773327257722277757757223222732323233232733327227777777777757723277777777757222733277775232253225522222333222323222332225233352232525222225323323552332352223222532525525335325, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1561 : span 704 712 :=
  band anchorQ (L := data1561) (by decide +kernel) (by rfl)

private def data1569 : List (ℕ × ℕ) :=
  [(723222227523352573727275257273777572327273727272337527527273723373527372555373727372552273273375223273355572537253353573727355533252535253553272525333737553525373555355525253537573527352527252523372525352525333352772733373732773333332727532727575737222727535233323737273732535253273337322232373, 3),
   (535537355355557557775353753773575357355377735353357377527377537553557753733353737333557773577553777573753532333232353532333237323572223232253532535233333332327232353222327552323232222332722252225523377235525255555553755573735553555555735775757755537777757375775557775757535575777577555357555553, 3),
   (333322222353223522232353333723322252575333255333327533222333225322522322532222333327532323522532332333222237273725777772272732377775757727353775772327772727323737773735272735772777752727357727257575273737357732522322532253353222332232233225532322225323232335232252232223225225332373223232232236, 5),
   (322225727222223322372272222277223332327325722375757322223272223223323272322273322225722272723523337523337272735273535772737353727357535373525257535273727573737252737272737352537373735353725353535352755252725352333323357533222237322333337235277272333222727272232533372332773237232273233332352228, 3),
   (727277322222752333777372727525727572732232727372727233727552752577357352727253577372737252227775327275227555557255527533335572535573325275725353325252553575737552555555537352525355737352755252527252337252535272733332727273337373237233333273273272732273732522773223332372727377773372327332732323, 3),
   (527252555373525375237723555553535373757355575527525375235372555375557772537752527273537352535575277253733552727332753552527577357253523333533252523532555273775372327372722353323555555573327233353333323332325235357575537353757277737557757752772753537373235353577753757523735375737573555377727352, 3),
   (573535375373553755575577773537737735553573553577373533573775353755375535277535733537353337555535575535573323732322332523535323352323233722232772735727552353333323237323737223253323232322273337222322225233752333252555557537555737355535555555355755777555375577773757555557757575355757775755553572, 3),
   (755373555753535353757373735755537355737273575755235252577753725553735577725373525277755577525353752773723235527275327535527253553552755233337532325235325372775275523275725275533233537555533552353535333273323272353577755377537573257375577777557375535373732353535327537577237353757525235753757773, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1569 : span 712 720 :=
  band anchorQ (L := data1569) (by decide +kernel) (by rfl)

private def data1577 : List (ℕ × ℕ) :=
  [(525352333327222333225322232353335723322252577333235333275333222353225352322322533722533327532323322322373725773737773777277777772727377777272777353777272327772727273737772235277737323227752732357727257575273722357732222322532223533222533272533223732322223323232335232222252223225225552373223228, 5),
   (535573535375373553775575557553537537535753573553777353533573755753755375535375535532537353335755735575727253523735325332323533323352373233727232772735727252333333323535323235223235223232322233332222227223237255323252555577537555737355535555557357755555555377575553757555577755575357757575775552, 5),
   (577573577373775753535575555553537355535755755573535553535375735733735773757733577333355553737333535555753232725737323232227727237372373572225252323335223233332772572532323237355222323777277522533222323222255232353232257573555357757575577377777375557353575575535353757355755557535555557553735772, 5),
   (225733273727733722272733527737272727222732573223275237272723372235272737337735327725355737273725522732575725272535355725552753335757253535532725352535332525253337375555255735553737252735575735275525272525233725253527253333275727333737322773333327325327273237722752277322333237775257377337332753, 5),
   (232232733233337222233322532225233333572332225257533323533327753322235322532232232253222255335253232332732777372732372227377727777777273237777725772735377577232772323232373732223777773727777775272737257577257527372237273232332233222355522253323253322333232222532323233573225225222322522525235354, 5),
   (535372775772575773735353752375235353537357737273755255275255557253725553755572725373525273255575525353225373323533527275325533727253753372557233357532327235325372577575723253725235753233537355353372353335353272323252333575755377537572727372577575557725535373732353535325537773737353727725735552, 5),
   (223233272372737225353222352335333223723532273722332572332223732322327222327222727232737277277572757232327572537373527272537253525252532352725273535253727273537552527272527372527272525373525252775372735353535353237372735352272232723323727532722723237333223232372332323373223322333532372233233235, 3),
   (555755535573535355353753755577577753737737535553573553757353533573555573555375535355535537537353335557523353325233223232327232523535323372323235327232222235323352333333323522323232223225223232322273373222327275235353352222555555535755737357535555557355755575575375577573757555557555555357757553, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1577 : span 720 728 :=
  band anchorQ (L := data1577) (by decide +kernel) (by rfl)

private def data1585 : List (ℕ × ℕ) :=
  [(222232352322252222235332225522535252222233522335255322223222222322225332223322232532352233352222232232577332232232222333332227777257577337733322577777777577722232227323232327332277757277777777727722377777777777572227332772232522532235222225532223232223522252335322525232222233255255523325522223, 5),
   (522223237222572737225353222372337333372223532253725352222332572252322327572327222727232737272757572757273527222537373527272537253525272527352725273535253727253537352552522527372527272525373525252775372735353535353237372735353252232723223232532722523222733223235332332323573223223333732322233236, 5),
   (733332722273327772723573727723337275227272222273277322327223727272337323527523773775522372555373727372725273527572527253535552555273333373725355733252755253533252525335737555525353535355725255755353727352725252723372525552525333327272733373732572333332737537272277737275227532733275227272727733, 5),
   (273333277257332757272337572752335232372727272227777732232722372727233722752727573327552727253577372757532525552735252727553537253727533337572555373327273725355327252733375735552535355535352525555535372735252725252337252555252533337277223337377777533333275773277232273727322753323357377727573233, 3),
   (335233332322325332333327222333225522252333535723322252373333253353277533222333223352322322332222533327357737322352273727322237773777277777772732377775772777353777272332222732273737323735777737322732252727357727272575273722357732727322332253533222532252233225732322223323232353532252252223225236, 3),
   (322252222525325222322222353322235225552322222335223552533222232222223222233322255222325325322333322222377572723323777773723333322327722577323377332775777727727277222337773232273323273332577777777777775722327777777775722323327777525223322352222233522232322255222325553223232322222332352355233226, 5),
   (232225222252352322232222235352223522555232222233322355253322223222222322223332223522232332352233352222257772322332227777377333327727777757577337733277577777777727577232227323227277777277757277777322777577232777777777573727332777232522332233222225532225252225522252553322325252222255233255525336, 5),
   (223222357372773237723222237277257333253722222222722233323272722522222373237532757735733232753372733222337377525375257352535372727352735357577373537273575353735272575355237275757372527372725373525373737353557253535353775552527253523333273372332222323223333772352573223732222272722322333727327275, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1585 : span 728 736 :=
  band anchorQ (L := data1585) (by decide +kernel) (by rfl)

private def data1593 : List (ℕ × ℕ) :=
  [(737272733532752773327372773575727223352327227277222273237772327723727272337222527277723772522572555573725352325255527552527253535572555275333353727353533272757253553252525533757375525555535375725275737353527352727272723372525552525333352577233373777372333332727532752323772222727737233323732223, 3),
   (355323332232323225223325353275723532273222523535322235222322223332553532773532223332253523223223322223225757577372723277737273222377722272777777727323777772577273537757737777727323237373222357777373232277577523577272575752737223727327233225322555552223332325352232323222255232323557322722322228, 3),
   (522223572332772753233223225727273222333233223237222772232323273737525757373257232757332233235223572753523537357525372757352535372727352735357727375537273575353735272575352737275737372527372725373525373737373557253535353527352527253523335723373332222373223333372352775253732272327222775333327326, 3),
   (772737372733232727573327772723572227723372273727272737273277322327323727272337273527273773775532572555372527352325275527552527253555572537253333573725353553252757253553252527335757555525375535375525273557373727352525252723372525552525333327372733373732573333332732735227323737722727735233573737, 5),
   (222333523352333323223233323353272223532273222523335357235222522223332553332725332223532233725223223337273327252577357723272737272737372737757777772727322227757577273537772723277732277737377722377727373227777777273725772575752737223727322253225322753552223322523332253323222233232323532322522333, 3),
   (235322272757222223232752222722223353572372337333222223532223525332222327225752322327572322222727233257572535352535373527222537223527272537253527252552352725273535253577253537552552272527372527272525373525252525372735353535373237372735352232232723723227533222225237233223235332332323573223323334, 5),
   (332225323233323555232232553233335222233322552227253533222532223222533522333332373322253322333232252233275372725772527273733357732772237357735773535372327223735257735777735273227352323373732372237773727773737357733377577257575733232372577252332235223737322235325233322735232222352525233253225238, 3),
   (355737255535757237372735725535552727273527375737777525272755373537325557557555727527372527353735375735332223733323355553275523353533272523572333222323255325232753332335272353353323252523273723272523233553232323233527335353335525575727533352723735573755553735373772353752277737355727377557373732, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1593 : span 736 744 :=
  band anchorQ (L := data1593) (by decide +kernel) (by rfl)

private def data1601 : List (ℕ × ℕ) :=
  [(753755753735353555575575355535353753535537755755777537375375355535535735773537335735752735553555357775575253252322223527237533223235233373223325233333233223232353232327322352227523533333232523237372232233232323222233752325272232352723272525555575355557373555355555553557577755753755575737555555, 3),
   (353225532222322252222523323222322222353522233223352522222333225332533222232222223222255322253222525325577555773777577573223322322322223333277277777727273377333225777227227325772337773232277777773332577772777777777223777777777775722277777722523225522552222253522232322255222523353225232522222328, 5),
   (222233222335525332537323223223525333272223332233222323333337233222525723532553533275332223532233323223277575723325752577357723272737272722372737757777722727322227757727773537757737777232277737223237377727372732277527323725757725752737223727323273223322535552225332722352232323222235232323535354, 3),
   (753553555553735353555557755355735373553537537755755775537355355355535735535773735335737755737753755355553223233272322233253233533225733232333232327233333233523332333222327527332232723533333237733235332232232232323222733322225222732333553272525555575375557373555375555553577577555753775557737575, 3),
   (753537353735327775375575353777555735557535353537523737352575353557372735555572757537572537257537755737732533232535535733232337255553235357272753273355252737333525572353373323272333253727255757232557272257332337353733333523535333332353232523333777553735375732273775577755577275353737323535353255, 3),
   (322533322353222252223222232352322252222235332223522335232222233522535255322225222222322223532225522252372277755732377757772277332377777377333327732777757732337777772577222777577577732227323232332332333257277777772727577227777777777573777277777752522532233222225552225252225322252335522523232258, 5),
   (273727732253322223372332572223235723372257272222733233727257372722233323273237723737373222535257235733257527357727223535357525373257352555372727352735372577375537273575353735272575355235773757372527372727373525373737373557253535353527552527253523332723572332222353223333322332777253532272222755, 5),
   (233223333225552222322232222525525222322222353322233225352322222335225532353222252222223222253322235222222723277557323777577572773322277773723332777777777727323372327725777777725775772337273232323323273332572777772727775722327777777775737323327777525225522552222235522252522255222323355225252334, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1601 : span 744 752 :=
  band anchorQ (L := data1601) (by decide +kernel) (by rfl)

private def data1609 : List (ℕ × ℕ) :=
  [(223322335322535222232225222252352522232222235352223522555232222233322333253322225222222322223532225322327772327755727377757772322332377732377332777232722257732337232777577777722732577232227323232327332333257277772277777577232777777777573727327777732322532255222225332223252225322232553322323223, 3),
   (527527272735773755753555723277573552753555322727255737773757552577275537353727357755352572757735257735352322352353252373332332575327552357553325252337233327252325332723235333233727225335532725252325352325272323553323232323552553335333572537572753337237573577727555373527523725375237373735575734, 5),
   (555753575375377557373535355757755535573535375373553755575557573735537535753573553757373733573575773555553323375327323327222222333323353327553223332325732523335323372323233522232532233723752333333323553323537223232523232322233353272322225237522322252555575537555737355535555557355757777555377552, 3),
   (333322732273357237222232223573732732332233722272727227332333222573727272373232757575257575732573332222235373725273527272235353525253752573525553727273527353577273735372737253537352727253527357737373725273727273735253737373535372535353535275525272535233337232233322223335733337723227772332322277, 5),
   (737527527272735573725553535373277273572253555772727757752773757752577272537353722357755253527757735553223552325372335252323532357575327252335353325272335235327232325532723235353233527233335532225252327352327252323555323232323352733533353532535572553337252573527527555373532723725375237373735573, 5),
   (222723537232222532223353253322353232252335233537222235322752223235333222352225222733323333327235322233237775227773775757732757525773732232777372577223777377727772227273237777725777735377727233222522732372232223527773577773225772735757727257527373737273252732253223535322253727233322373232222525, 3),
   (757333335235257572732273757273333272757332737272322572772335237372727272227322727232727372727233727753225572757532555233355252735232525552735252727353535253725535357572535353327255525353327252553575735552557555535352527353557352755272727272337252535252533333237523337377737733333273253525232573, 3),
   (373233333523272237273727372727332327322733273727233757275233373237272727572732273723275237272723372725772555275553255523333527273523252735275725272555555725572733533557255555532727372535332725253337373535255535353535252535573735275527272527233725255527273333527727333737325723333327577332225753, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1609 : span 752 760 :=
  band anchorQ (L := data1609) (by decide +kernel) (by rfl)

private def data1617 : List (ℕ × ℕ) :=
  [(575755777533735357735753757573577373535777737573537252537357755755535353555357555752737355737375755355727235325353223272232353325372223257335232325222373332352227252577525537332252327233332232333225537322323322373537523225537573525532727252322372323232327775735773577555775773757573775573535553, 3),
   (332322252352253222233222332323332333323223255323335522223352233222725333522253222322255332735333233352277577373337377737257537272575752777375337323327223737323577353537232722373525773732223527322735232337377737373777357727373735773337257577272577773237772723235223522553732223332525532275325236, 5),
   (727373233333523323737273227373727335352277733272727532222272733373252272752372737273223272737272723373333252537275753253523335725253523252535273525272755555725352553535537273537332525372535332725275337575535253755353737252537555735273525252525233725255525253333273727333737577733333327375327273, 5),
   (322252355232233223355225352222522232222323323222522222333522255225532322222335223552533222252222223222532577777723777573277557323777577722773323777273773327777277222725773222332777222232227325722337273233773323323332577777773227775772277777777775722273277772325225322352222235522252322233222336, 5),
   (252225253325223322533522535222232223222232332522252222233352225522355252222253522533253322223222222322523257722777232257327755732377757757772332377732222333327777777757727322233322577773222577577733727323232327777327757322277777727572377777777777573777277777752322552235222225332223252225322224, 3),
   (223222525552322332253532235322225222322225253232225222223333222532255523222223332235325532222322222232272325772277237725777775572737775777227233222722737733332777777725773232223332257777777273257773377732322732733233277227777227272757723277777777757372777777723232255223522222355222525222332235, 5),
   (335235323222325272352222332225323233325335252232533235353222233522352225233533222332223222533527353532225773527273733373527357775372725757777272253372732773737357735773535372277223735257735777235272727352323373732372237773732273737357733372575757727777732222727232532235223732322235525233322226, 5),
   (757553735355555572357737535555737353535555577553557353535537355357557757775373573573575355357357737353537255337277322332335732332332522222352772357332772352333332773272353532337232323372723232223522735235333332322232323522327252323232222332327232222523575237527255557553555573735753555555535575, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1617 : span 760 768 :=
  band anchorQ (L := data1617) (by decide +kernel) (by rfl)

private def data1625 : List (ℕ × ℕ) :=
  [(275555373535555557335753753755753735353555557755355535353753737535555775575735355375355535735735773535723525333327732333235223255253252322273235235733223232235333225322233333233523532352272322725333255723333333235753237322232553232323222233332523232252373333252325555755375557373555355555573572, 5),
   (352273322232353333227322773223327222322235777272323322322372727322253327332322222272723732327773772222337573527253527353737252737752737353735252537273735253537272735273537272737353727372535373527257535323577573737252737272737352537373735353725353535352535252725352333377337233222233322333332378, 3),
   (735277735353537727275272727353737357535557232573735375535253227272537727737573525272735373537275537555753255337233337235523225723522523535323353553252523375553252723552353232723253325232253532355272233552325252523255723272523235553232323233525335353333325375525533372525735373755753735273737553, 3),
   (332722222737275322222732235327233322372257722223232772225237225333572332333333373723535723327332372332253527553725353725222525372535252555377537373527572537223527272537253525272532352725273535253577253537552732522527372527257525373525252525222735353535372737372735357232237223223232532722525233, 3),
   (755533737773755755757532735557535553755553577373535557735773537357535357755555535353575375575753735355523273732233222237227377223532232253727322223223335752327272373752377223272273725333222272575235372252333527535377323277373522523277527775225232725272222572323732722575735573557575775753757573, 5),
   (223327222222227223723227322353222373373272373222232332325727222233335723523373332237235357532723523723353535325537253537253725253725352725553775353735272225372235272725372535272525273527252735352535772735375527525225273725272575253735252527753727353535353377373727353572222332232232323327223223, 3),
   (233522237372535232227273375322225322235532533273232322525332333327222333222522252333532223322232225333232727253277377727377727277722257522332725257737272352273727273737273777277777322727377775773227353777272327772727323737773735322737322777752727372575757575273722357732727322332225353222333224, 3),
   (223352555323272777373333352352372727272737272733732227573327272733222227273352273727272757273237322327352725253725253325255527575325552333552525352325255527352527253555372555275333355725355553272535253533272525535757573525553535373725253537353727552725252523372525352525333352372233373732272334, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1625 : span 768 776 :=
  band anchorQ (L := data1625) (by decide +kernel) (by rfl)

private def data1633 : List (ℕ × ℕ) :=
  [(222553257333523532322252327233222235222333323332353525223255323333522225352233222325333322233222322233227257725732732357732373337357735777537272575757777225337323277223735773577353537377722373525773577773527322735232337377737223777357727373735773337757577257573322722257723255223322333232223326, 3),
   (357237522235352535232222235372357225322235352335223732322327332535327572353227322232353333723522232575377232575752777377577372727777737757577332725757737322332273727272237273727277777272732377777272777353777272327222727323737772235277737272727777752372575757575273722372732325322332235553222528, 3),
   (532225572225335233323222525272352222352223323235325533252232353235353222253522552223233335222532223222377272577257327323577323733373532357775372575757577772233373233273737372735773535372327223735772737277235257727352323372227373737773727273737357733372575757577733232377577232332235225233322228, 3),
   (337257735275732337277732333335233257272777273727273373722757332727277322222772337277722727275727275732272725272727372525532725552735532535233335272537232527352737252727353535255725535357372555355327273725353325252753575757552555355537572527355555372735252727252337252555272533332727523337372753, 3),
   (377537355737255577352757377752257535372537353727357755753537375557555557353575377737723525353735773727737353255333355533252333273377352325332325353333532323552555332333572727532733372525353355253723535733272523532557252575572327572722573323373537575327233353535323532325233357777537353777577732, 5),
   (533223532233272222272227533272773223533223332232272252222323225222272222333322235233733322222333572372272735373535353235372735372537252537253527255535253737352722253737352727253725352725252735272527353525357727353735253227252737252725752537352525252522273535353533773737273535727223222352573226, 5),
   (323722353223327222227222223222237522353272353373227227222232332322272372253332223323353333737233357732327273537353535275537253537252225253725372725553525353735272225372235272725372535272525523527252735352535772535375525323225273725272575253735252527753727353535353527373727353552722372232237278, 5),
   (555557352537555337377537757577775357355557355535575737573735357557357737375555373577555555373535353775552357252333272257322352272325252572235522327737223522232733352323252273537523552732327575222335722223232333522723327255752223235753335533232752755733252322222722225723235327225777357735575552, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1633 : span 776 784 :=
  band anchorQ (L := data1633) (by decide +kernel) (by rfl)

private def data1641 : List (ℕ × ℕ) :=
  [(572373372572337557323272757323333352322225727322737272733232232373327272733225727323372575227272737273357353725252727273727253325253727575325372333552527352325255527352527273555352557273353555727555753272757253533272527335737373525355555373525253737573527552725252523372525552725333327777233372, 5),
   (225222235222335257533323332322232572233222235222533323332353325223253323533522225332232222525333322233273737727727257725732732352732373337357735777537272575752727223335773277223735773577353537377737373527273577773527272735232337222737373777373227373735773337772577257573272722257723233223322524, 5),
   (537573752772737573732573535353737727732572735573775553555372777773537353535572727252752573777555527275727232725533733335325235522335723352322552352252373332355553327252335355327252337235325222325332723273353233527235355232325252325552325252323555323232323552733533353552557372553335252373527372, 5),
   (335775555577355575527555537353555555733577355355557373535355555555535573535375353773775575577573737735523232332332575222322372533532323273323373322325325232223323223353322533223232323332723335323332333233527232732335727572353333323275323532223225223232322273352232525255237553375232555555535552, 3),
   (323223222233222352257355523332322252352255222233222535323532335325223253323533522223332235222525333522277373737727732272575732732377732373337352735757537257577252777225337323327372235773577353537232737373525773727773577322735232337223237373777357777373735773322272575757773277737757723255223538, 5),
   (735273237375537355237257577555737375757257535372537353777357775753537577527355555353555377737373525553523572755253353255353375553272353255337352325532325555352332323572575532353352727532733352727377335275523533753272723532535272527572327572722553323555535375335233353333322232327235337777537553, 5),
   (223252232222332223552223535253525222723322332222532223335253322353232252735253532722233322332225235333253727223235257722757725332737772722275227773775757777757775773732232777372577223727377577777232273237777725777735377577232722522732372227373532273732322775272735772575757527372237273252332222, 3),
   (332737353732335222533755732357272732333335232737573232273737273323722737332757273322222722333732372727353525555755372725252525372725532725352757532555233335272535232527552737252725555555253725535357372755553325253525353325252733375757352535553535572527353757352735272727272337252535252533337232, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1641 : span 784 792 :=
  band anchorQ (L := data1641) (by decide +kernel) (by rfl)

private def data1649 : List (ℕ × ℕ) :=
  [(233357235273233227523253277733572323233332273727532273322223572332322753233223222237277222533253322722252525372737275535323535373735272535273537372527352727373537377525372757352555372727352735372577375537273725353735252575353235773757372527372725373525373737353557253535353577552527253523333224, 3),
   (273327372572373327577337355323372757773333352327573727272737772733732772273327272753222227273337573727772535275535353725252725253725253327255527575325372333372727372325275527552527253555352535273353573725355753252757253553252525333737375525555555353525253537573727552725272523372525552725333323, 3),
   (735523525357737722727277735323235553537373775275727352737555535353732577735525535257727272557377737773733352733252325255357335333255337225355233523223523332223233323375533252523573553272523352333252323253325232353532335272533553325252523273723252523235533232323233525535353535725555727335352723, 3),
   (272537352537773752272727573737773525353752377732272735773725553555727727573572353555772727552737773757333337255325232525533573533325333725533523352327352353232333332333353325252337553325252355235327272325532523223333235725235337532225252325372325252323355323232323552533335353372555552533533733, 5),
   (372223333723527373772727327327323337232323333227322773227327222357233227325323772357377727723733325372753535272537273727353527353537223525753527355735752735752722353737752537273735253537272735273535757737553727357535373525272535273577373737252737272737352537373737355725353535352735252725352335, 3),
   (757222333372332733332275232233232332223233333322727272357532722233723323227332357232222372752227332332325353525253727372555352735353722352575352735573575273773772235353575253732573525553727273527353725773755372737253537352527253527372757373725273727273735253737373535572535353535253525272535234, 3),
   (725277552352537573772372777573732323525353752375527272735573755553555372727273552353575322727257737573757535335273325232725535723335325335527535523352322372332222323332335373327252357353327252357233327272325332723235333233725275337532725252327372327272323375323232323552533535353332557372753533, 5),
   (523722273357573537573322222337355323272737323333352352223727372737772733232727273327572753223727323337352527272535275555353727252727273727253325253727553325552333352525372325253527552527253555352557275353373727553733252555253533272527535737575525573535375525253557553527552525272523372525352523, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1649 : span 792 800 :=
  band anchorQ (L := data1649) (by decide +kernel) (by rfl)

private def data1657 : List (ℕ × ℕ) :=
  [(523323522525232332333322333222333222252225253525223322335522535222252223222252332522232222235352225522233227777777322332777737773377777723772757773277377257277755727377757757277332377232372333332227777757732337777777577772777732572232227323232327332332757777777323227577377777777777573732332775, 5),
   (525757222733773775373733272253725553535727375733333523272277225727377727335352223733275727732257272733755525272725352755575537252527252737272553272535273533253723333527253723252555273725272555555725572733535557275535532527552535332725253357573535255555353755252557575537275525272525233725253522, 3),
   (537527372723333723325353322727327332273322232323333227772733375327222322233732527323272322227727275773522727253535272537273725553527353537223527253527355737252735272737353735252537273735253537272735273535772737553727372535373525272535273727375737252737272737352537373735355725353535352535252722, 3),
   (552322232233232525223222223222375222373725332522222553733572253222355325352332323223223525333275723532353372337272735372722323525772325757527773775773777322777377577777777277577357723277737273237372737257777773227272227757727773537757723277727323237377737353227373232322577273727272725752737378, 5),
   (325355273772233357233223233227273273523233372323233332272727333733272223372377322753233223573757272257775727322535352725372737253535273535352235257535273557357527352377373537352525372737352535372727352735357577375537273725353735272575353237273757372527372727373525373737373557253535353527352522, 3),
   (525273572527557235253557373727277757372727357535375237772737273537377575355537577757357235357532272775352527253533335525332523272553572353332533372753372355232337235527237353235337532735233755332725235723332723232533252325533323552527535723252525232557232727232335532323232335275333535355255752, 3),
   (752552323727235252275223222253372353222373325352522222333723222233222335523332237323223223525333223723372253222335772735373222273525772325772527773777272227277777222577723275752577372723522737257737372722272777722727273777772727773537772722777227273237373237353227372777777577323727272725752736, 5),
   (777723277733377355533355775555773555755575755353535755557335753753755773735353557575775355535373553735525533773777722233277233323723523552727223723733725732533235223235253272722275523232533222233235323277322233353233323532337252325327337235523333333237533235322232722232323222233252722272552353, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1657 : span 800 808 :=
  band anchorQ (L := data1657) (by decide +kernel) (by rfl)

private def data1665 : List (ℕ × ℕ) :=
  [(777253237335373557577537273737753735523725755735773737775725753537753735327755275575353737755775555537735327252725233333272335255723533325535357553325233327335755232553222755335353232355253533232357272533255335252757335725552353573322252353253527557737232755272235332355575533533523335333332273, 3),
   (352523255752757272333372332535327272732532732335723235333322732275322332722235723323732532332233722772725352722273225353525253727372535355235353722352575352735373725273527272235353525253727573525353727273527353725773755372737253537352725753527357757373725273727253735253737373735572535353535237, 3),
   (272527752735725275537352537773752272777773777323555353752527722272735273775553525375777273552253525272725333525352775335357275327232525535733533325333727535523552323552335222353332332355325752355555327272337235327272325532723253333233527223357232325252325552327252323353323232323552553333353526, 5),
   (227322772327753337735553335577555577355577527555537353575555733557355355575373537355755757535553535375772522523357377752523727323232332332535232222352273372573253323325325525327232225333323753323353323737322732723533323372333233527232522335223372353333323373323337223275723232322253375272327226, 5),
   (333537357737275577535575777535575773525375553373777377755575753373535753555375775377737353555773755377233532523373353332325233322232253352323332322353323722323232535322335223233322733222323333573232522733327232227322233572333577227272223335227233572357777232357537333522323272225522553252223228, 5),
   (325223272527323223225323232337222223522233223735332333232223232725522223322253532353235332322325532333377777272723272227757577772722372223273225757573272737757737333737773727753725757725277737333577327737223727357735353723273737357577372777357577273523233722323737377737322737373577333725757722, 5),
   (272225252525273572527257235253777373727277777353277357535373752552277273557373575353537322727353725353755252553572535277733333725332523272553555333332523552533352355232557233523232353235257532525233735532727235523532323232553252325333323372722335773222525232535232525232337532323232335275353555, 3),
   (252337255733372322227233272273225222233572323222353525352522222352233222253222355525352233323223223325377253537272253372335757735372737323525772325757552773775773777272777372575223275752577373223277737273237372737772777723225772227772732273537772723277752273237373237357727372777777577523577253, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1665 : span 808 816 :=
  band anchorQ (L := data1665) (by decide +kernel) (by rfl)

private def data1673 : List (ℕ × ℕ) :=
  [(552535252323232737352332232323227337322235322332722222237272372523732235322233322572737722223235272377335377577353727572757353537273527252732353735353527553725353725372527372535272535377535373527372537223527272537253525252532352725253535253727273537552732322527372527272525373525252525372735358, 3),
   (737273727252525273572527757235253777377227273277377732353535375237753237273527377555353537322727355275533335272533572537275733533725532723272553555333332573572353372335232755233327237353233555532735235755332725233523532223232553252327535323352725535773222525232737232725232335332323232335275354, 5),
   (232373277253323223232232233232323372222255222532222533323532322252552235222233222333323332335523223233237272777777732233237277575777227223722227732272575732727357727373337377737257537257577257777223337277777223735773727353537227722373525773577223525772735232337377737223777357777373735773337252, 5),
   (333227773772777723322733357355533355755555753755755555755373535755557335773753555773735353555575555355523252232523723733753357523277237233323523525552227223723735322732233233353235233272322275527235733257537232323232325233353233323232333272323727357277523533333235223233332232325232323222233528, 5),
   (327232723252555553523237272352225252252222335723732223732253325222223322732222332223555253523323232252357777272535372722533723357577353727373235272723257725532737772737773227772225777727757525773727232727372577373777377727777777257737777577322735377577232777325232373732223527773727773225772732, 3),
   (537273727372725277527357252725373525377737377727377735323235553537525255272727357737555535557232572735755323333527275335252527373333372533272325253335233333257335275357235523235523532523535323553753257523573553252523372333272723253327232253532335272533372327252523255723252523233733232323233523, 3),
   (727373722372777322577373372735377755777237375535355737257557757777377752255537372537352777555775553537355337335373222353257525252353332723372537237333255353553553252333255357352325532527553332332323552537332333552727332553572725353335273523535553252723332537273737352325372523355323573557553334, 5),
   (577272232373335373577372753525377775557355557735353755533737573557757757537735357535753557753777373535577725772727333323233733233322232353225325533723233522273532235222232325733223532252373327322223235337272327232323322357277272775523737532232255233322272333322757375323777373377523237773255723, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1673 : span 816 824 :=
  band anchorQ (L := data1673) (by decide +kernel) (by rfl)

private def data1681 : List (ℕ × ℕ) :=
  [(253537273727222725277527357252775373525355737373727375737323235553537373777522727353737555535255277572723255323533525253337253727553353552553252325253337335353253357233337233523275723332523735323355753272523555533272523372333232323255327232353532357272533355325252523255723252523235733232323255, 5),
   (752353252325237527575735232373223527227322322222357235522232332535252223225225337225322235352333253332237772727772725353577223322233577273537323777352577227575753327377577372727777737757577327725757737322327773727322222273775777777272727377775773227353775773777775232273722322237777737322777278, 5),
   (555233327232723372535535723222272332725232232222335723752223337253325222322537333722532223553253523333273727257725772535372722333723357577353727223235257722757575277737757737775227773775777733257575773732232777372732373727222577777732257737777727277735377727377777525232373777373527273727277772, 5),
   (272537275537553525352523253552757272333572352737332273232235232333723235333322732273322733222232223323325273755373535552525352722272725353525253727372555353235353737352725352735373575273523772235373525253752573525353727273527353577273735372737253537352725753527372737373725273727253735253737353, 3),
   (722375722277733323772727723322733357355533355775755553755775375555373535755557535753553555753735373555722573233523222732323723733773757522273235237323323323352523223723335722232333235773253233272322223732237533227233232323252325233353233223532353222327525355222523533333233733233332232233232323, 5),
   (727222535372737273725252525273572527255235253757373757277757353277355535375252777257273557373575355572353537232533233335252753552557253733533527332723252533372333532533552753572355232257235527235353233257332775233535332725235723532225232553272323335323552522333723272525232735232725232337332324, 5),
   (272373333233357533533532322232723323522525232332355522335222353222232225235525223322533522535222232225222232332337777772372577773322333227777777277333232737773377777723777757777772232257327755732377757757277332227732377333332232777257732337233277572223222727577732227323227327332277772277772274, 3),
   (735372733252535253527335737375525737222733373735373233272233523573533727572733333523273727273227375727372725255737275525273535252557255525272525352555373537272527272537272533272535273553255523333527253523252535275725272555353525352753333737253555532527372535332725253337375735255735353757252534, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1681 : span 824 832 :=
  band anchorQ (L := data1681) (by decide +kernel) (by rfl)

private def data1689 : List (ℕ × ℕ) :=
  [(372255557233325232723552735555723257272332722752252222532223752223332253525222222337332222532223353253222727372227257777272535357722332223372727353727222735257737772575332737772737772727773775752232757575773727235227372577222227377727777732257737777725772735377577227777273232373777223527773572, 3),
   (252333272535255557355725352523253732737222333572352737332272732732732335723235333322732272322532722232337553525273735373535552725352722275225353525253727372755355235353522352575352735573725273773772235373525253727573525353727273527353575773735372737253537352727253527372737573725273727253735273, 5),
   (253527252522533527372755222323232555327532232222727335352235322332722222222323372322732235327235322327335272237372532352535222727353732372757353537273527252727353735353532353725353725222525372533752535352537373527572537373527272537253527272527352725273535253727253537552752522527372527272525353, 5),
   (725352525352333372755255523232323273533253227252272733537223332233272222723727233232275223332723232257353527223737253235253537757735375237275735353727352725272735375535352735372735372522252537253527255535753737352737253722352727253725352527252735272525353525357725353735273232252737252727252535, 3),
   (572555272525255355253527552223232327573273337327252273333322353223327222272372723225277522333272333223325352737373725323525353775773537275727373535372735272527273537553535273537273537253725273725337725553575373735275725373735272725372535252525323527252535352537272735375527322725273725272725278, 5),
   (332753232525272353272327232727373737232222723323232522522223322233322237322333252227255225322223322235577773227273737322727757725353577225322233727273535772227352727227727253327377577222727777722257572277575757737322352273727273737773777277777322732372775757777353777273777725227273722322235773, 3),
   (252337275357352223237323232522733357732322322332323232272222552223532375333233323222525722552222332225227357723277732372327357732777727272352225225772777772237377327272727272327273527273733373532372775372725772527273753373233272237357735773535372327373735272737322235773227352323373732372237753, 5),
   (272535252333272537253555353725352523253552737272333372352535332273232235232333723232333322732272337537337373537555525273755373535552725352722272725353525253727372755353235353757352575352735373575273525272235373575253752573525353727273527353577273735372737253537352727253532357757373725273727233, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1689 : span 832 840 :=
  band anchorQ (L := data1689) (by decide +kernel) (by rfl)

private def data1697 : List (ℕ × ℕ) :=
  [(525275527235327253727355735552535252325553275727233357235223537727323273272733222323333332273227733723753737353755352527373537353535272535273727272535352725372737255535523535375735272535273557357527352377373537377525375257352535372727352735372727375537273725353735252575355237273757372527372722, 5),
   (252727552523532725352555575535253525232555527372223335723327353322727325352273322232333333227372723225225223735373535252737553735355525253527372752253535252537273725353532353537573525753527355735752737737722353735252537273735253537272735273537257737353727372535373527272535273577573737252737255, 5),
   (275727253727353727332725352555273337573755252375727332737357232335222735275735377275777333335232757577335272557255727252557572735252735352725572535252527253525353755372725252527372525532725552755532555233357272535232525352757252727555535253527333357572555575325273725355327252533573737552535576, 3),
   (372727273727253533277727373722372772322532373357535375777772237377537355237257577353727375777257537373725233535333533532327377337533337252333272527252333532523372757235353255353332553252353275325372327332727355353532323552575532353372527332733552525375337275723333753222523332535257777552327338, 3),
   (323577373272323237555233325232523572535323723237272332523252232222733723252223733233525222325537335722573737327777322727373732257777272535372722332223357577353732377735257722757575332737757722272777773775777233257525773577232727372732223777372727777777257722277577277735377727232777272777372222, 5),
   (373732272722272535332777272237373727777727773733757353777572732373755373557372555777527773777522775355253272335355355333323273523575333332323332555252523333322233525372533532553333735532723332553255723253322253553573323233725373323333725255327333527255523352735233337332227233325352535753523238, 3),
   (353753255555255527255525335725572555252323232735352333772322727332322235322332722222222277372223752233225372735552535322237372552352535372577353727372757353537273527252732353735353532553727353725372525372537272535377535373527222537223527272537253527272532352725253535253577273537352727522527355, 5),
   (577322737777723277773533527323777373335373577372753735377775355355755735753755733737553775755757533735335723232333532525252323535527572725535322235733233322272353275327533727233727253537233223233727375223372252533225522223272337252327272333552323277252533723332732252723235322222335523727725322, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1697 : span 840 848 :=
  band anchorQ (L := data1697) (by decide +kernel) (by rfl)

private def data1705 : List (ℕ × ℕ) :=
  [(252525275727253727353727532725552555273355553735277372227332757555232332722237235332377273737333335237335552555272535275727252537372755272735352725372555252727253527555555372725252525372525532525352757532537233335252537232527352755252727355535253527335355372755373327273525355327252733375757355, 3),
   (727277777233277233277735335273222323733353735773777557753577555553555557352537555337375537777577575337733337233325322322272723233777253325255353272335337333252223332573535337222333252357372332252372275322232322522537273222232233355323272573237323552732527737252325222723372353222723353277353333, 3),
   (557255755252525352723332725352735375537253525232535327572723333723527323372727327327573357232353333227352727352725223735373555252737353735353727253527222727253535252537273725553527353537373527253527355735752737737722353737752537275735253537272735273535757737353727372535373527257535323577575734, 3),
   (373727373732272737272535332777273737373727777725273733535357777253772373775373557372555577537373777522533222733272335555357332323273753555353752223532575272523535323233525352233332533335535332723532533553523275325255553553323233725755323533725273325533525253553572755235355332725235325572557738, 5),
   (373735373735272237523775773725353727372737252525752735725277537352535773752572732573737573525353737377525372523572533332333253535552325332353352527533525752777533337255325232525535733535325235523333523552322572333272323332357373327552335353327252335233322272325332523255353233725273335732725278, 3),
   (525252525252537272557273537275327255525552733553537352523737273327573552323372227352353373772777573333733725355725552525372737272525573725352727353525253725352525272535275535553725252527253727255325255727355325572333352725352325273527552527273535572555253353355727355733252537253553272525535733, 5),
   (572272777777773223733373577223757723277777737727775732775333753555333577555557735757552555553535357555753237527323535525232723333232232335232327327235277335737722222572532373232237233723232235277352223322332335532752332727222353352327332572322333232733252333332333232323572723253233332525233332, 3),
   (333232323232325752723572553553532272323235327223753523323223223325232337222225522235325733332333232223532777772235773777273577233277773722773727277777773223272227757727777722373777757727257573257735772737333735323725753725757575277737533732332722373577357735353737773737352727372722357732273533, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1705 : span 848 856 :=
  band anchorQ (L := data1705) (by decide +kernel) (by rfl)

private def data1713 : List (ℕ × ℕ) :=
  [(323253535273557252527352723332725372755553555253525232537327372723335723525373272722327352323337232353375777552527352725373735373555252737353735353727253527372752253535252537273725353527353537223525753527353735752735237737353535752537525735253537272735273537257737353727372535373525272535323572, 5),
   (575553232353232357733325235527552523532723252375273552352325727233252275223222223222375222353325332522527527527353727373733322732272737373227277727253537273733222337257735357722323525772275772533273775773777277777377575723325777577372723277737272737377737272777777725773727757577773537757722776, 3),
   (372525373735373735273737523725772225353727372737252525752735725277537352537773752572727573532373575353725257725552523552553532333255535372325532353352725535525552535335335253325232525535773333325535722533723352327572357252373332357373327552355555327252335233323252325532723255353235527253337578, 5),
   (373577222777777777733722332235772237577232773277227322757777753337535553335777575577377577557555535353733333532332273277373252322233735557323322322253252722533352335252322727223532322372235272322352753332373253323525322325325222225377223253325333223532327732323535323322353235525232252535523237, 3),
   (327232327575727575725252735252333272537275555355525352523255732737272333372332532377275232735232332223272737577555272735272522373537353525273735373535352725352737272725353525253727372555355235353537352575352735373725273527272235373525253727373525553727273527353725773755372735753537352527253522, 5),
   (257333553323235323235773732533332255772353272327237725575737232372723325227322522225322237322237322333327372727752735377722373277257727273722322727772725353577375337233575773537273732352577227727255327377577372727777722257577332575757737322332273727323737773775777777272577222775757727353777253, 3),
   (377332757577777727272723333237777773333577272227223335373577377755555357775355355755735553755533737753557537757323523333223332332322535252323233725732725535323233733333322232353222322535725233525235532235227235527235223532252373223522223252335222327225333572323257232555723532552222537235322228, 5),
   (727273775753737353737355222372722273237253537273727372525252527357252725723525377737377727277737773235332327252527253527235725537323332535555723253323333527273355252725353333572733272327253337533333257335275335235523233723332523535323325533253523375553252723372333272223255325232333332355252233, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1713 : span 856 864 :=
  band anchorQ (L := data1713) (by decide +kernel) (by rfl)

private def data1721 : List (ℕ × ℕ) :=
  [(372525552323553733373533253555253527257522333527552535272323232737327532272272727332332235322332722223335252732275532357725372735352535273737372527352535372577353732572737353535773527252577353735353527353725353725222527372533752555357537373527372537223527272537253527272552352725253535253577236, 3),
   (227372327757727777732322737777737777773533527323732223335373577377752575377757757355757735253755733737532522333777325723535523732333352375272323355525222227533323235733733323222353257337333722233523253533237223233225377223572252733227372223273335552325235323252352237272552725335252252757235326, 3),
   (537373527277527373727373732272737272535532775772237223727223225323733527353757775722373775353552372555553355352775552723252553252355555355333323275573553353732323532555272523333323235727352533332553535525532723532553355523255327273533535323233725575323533725253325335527275573552537233335332722, 3),
   (733372732222575373735373735323737322227322225353727372722272525252735725275572352537773737772777773732352333232725257525572523552533732333253535572325332333352725333525372755535357255327232725533723333325333727533723552322552337222373532355575327352357355327252355235325232325532723223353235524, 5),
   (222232377777757577322727272737777723327723533527322232223335373577372755775357755755355555735553755733725532533333577323523333223332737552577272323752725752327333325237733233325232353235372735527233527225735232222233227755223272252733327352223252335772327257353772377235222725722532252272735276, 3),
   (355355553325232325553727373725272535272333272537275555555525352523253532737272333372352333332272732233355573537372757372735252735272537373537353525273735373535552725352722272725353525253727372755355235353722352575352735373575273773773735373525253752573525553727273527353727273755372735753537375, 3),
   (252527572725552323555733573753255537255527252527533725552755222323232555327332222722727332332233322337222222535252727323732357725372735552535272237372527352535222577353752372737353537273527252727353755353532553727353725372527372533752555357537373527222537223527272537253525252527352725273535253, 5),
   (373733523735727575723232323232537272335273357353222233323332722533333532322322532323233722222332225552253333357737222323252277773732377727372723332777373777372732777777322352372775757777772237377777272725757327273527323733373527372775372575757527772253372732773722373235773535372277373735257732, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1721 : span 864 872 :=
  band anchorQ (L := data1721) (by decide +kernel) (by rfl)

private def data1729 : List (ℕ × ℕ) :=
  [(252727275727255523235755535535532555352535272525253355253725352223232327353523322523232273373722333223227372225352527522735323577253727353525352722373725523525353777273537273727573535372735272527273537353537775537273537252225253725352525353525353735273725373735272725372535272525273527252735375, 3),
   (232725223325257357525323235323233733732573772775272333252327235727373355232572723327252522322222322237237772732257727375227752735222722373327772727273737272577757725353577373337233725773537323777352577227575753277377727377727777737757577327727757737272332273727322237273725777222322732372775753, 5),
   (272727252757252555232355373335373325355525352525552753352555255523232323275732753577227322733537223332537252237253525275252337737272537273555253532223737252735253537772735373257273735353577352725273235373535353255372535372537252737253375255535253537352757253722352727253725352725252735272525353, 5),
   (272525272533252333225233232353232335332327535522355723532523252355275555552323727233252525223222273222233377727272577773727327527352227223732777577272737377727322577253537273753222335772735373237773525772327272532773775772227277777377575772775777577372723277737273222372737772772222727323777753, 5),
   (533722323727333223732222232532377322332322337325235335525333553333353232223757532332232323253253352253372227722237777273332323572227327733322377777337222777733772777735772722332233337777772727733322773772337777772372325772327723227232775573237775777232233237777737733332773277775757733773327755, 5),
   (337257727273337272737757537373537373527373727377732222735372737273727252525273572527253735253557373757575555233535233323252525252535272357273333233325555757232533235335272753552557255733333527532523272553375333532533352553552355232237233227237353235257332535235755332527235723332722232553252338, 3),
   (727332732777727332737357577272777777773222233373727222257773327277737732277232775333573555333557757557523237535533332723232333353232725323232225232223353575532333232727322275235337733535272352222333233235222522252235227353273323332335232352332727222333522357332357372373732323232333332335237323, 3),
   (253737352237355722352725752737372737373227273727253553277727373722372777777532373353735775755777237377722232525233357335757273525232325275327235555535523232325352355535373222353273527252333332323572555232333253353372553252333255337572327332525555333332323352557532323372527532733372525373335235, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1729 : span 872 880 :=
  band anchorQ (L := data1729) (by decide +kernel) (by rfl)

private def data1737 : List (ℕ × ℕ) :=
  [(255523533323535523733725325523232723232325252377273335372223233323232522352335332322322532323232252222377773327353333357737372323277327223732377727357723327732372277357727777777322327372775772777273737377775772727272325773527323733373532372775372575757527272233357777772222357735773535372327373, 5),
   (323752332733332727332737357577277777772773372233223727223757773332333237577777233225333553555333537557732527237333535332323232333375237222327337325232223333327732337232722325275222337537755232232732323233235232527222237277333272322332353332252332725222235372355332533372353232323232353532333228, 5),
   (773273773777373722272223327577323227323227233277233272233335772737772233353735773777527353577772753555755233327332225272723557375273257235355232325372325772523235275255223253333232355332333232723332253527337232337232555332372232355272572237322527733275222232773355223272373232523332252525775223, 5),
   (253725572235222235373735272575273735773737322727222725355327757737372237277777277737337573557573527227227532223352723733553355527773523332225332523355753573333232555535553337523235325552725233353252355275725533325333335553325235325337555232553222555533533232337255753235335272533255337252757755, 5),
   (377737333725772727333725773775253737353737352722375222272737253537273727372725252527357252755723525355225255527353527355523332327252557255725235527333323532555353723253323333525255337253527775333352733272325255357235333255335275337235523233723352523535323335753255523353533272523552353272323278, 5),
   (555273527572527252727352725352323353753375733253537253525255525335527552735222323232737327332222273227372727372722372522222535252727275732372725372735352535523737372527352535377727353732572737353537273527252727353735353527553725353725372525372533752555377537373527222537373527272537253525272526, 5),
   (555525552737252725252735252555232355575335575325555725552725552353552557255522232323275532733572227322737272735773737253722253525273232573237272537273555253532373737252735253537772735372737275735353727352725272735373535357735372735372522252737253377255535253737352722253722352727253725352525258, 3),
   (723273527222535355555222555372737352525252525253727255727353727532525552555273335373555257572227333737332535372535272533272737275555573723372535552535252557253727252555372537252735352725572535252727253527355735372525252725372525532525572755332557233355252735232525552757252727355557253727335353, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1737 : span 880 888 :=
  band anchorQ (L := data1737) (by decide +kernel) (by rfl)

private def data1745 : List (ℕ × ℕ) :=
  [(272327352737255535553537255537273735252525252527372725372735372733272555255527535537375525757222733272233255537253527255327275527373537372337253555253527273525372725253557273725273535272557255525252725352535355537252525272737252533272535273733255723333527253523252735273725272535553725552533525, 3),
   (572737233523253533555533773553252323253757253557252525352523332725352735353557253525232537527573223332237272727352525222725555735373727572225352727352725373735373535252737553735355727253527222727253535272537273725553532353535223527253527355737252735237737353535252537323735253537272735273537256, 5),
   (375533352555275727252525275725253523235537335737332535552555272525235357273727352523232327573275322222775253727523727223727373725352527273235273727253727353525355237373725273525353727273537275727373535372735272527323537553535273537273537253725253725352725553525353735272225372235272725372535235, 3),
   (272727372335233755335555533755332523232735372757572525273525235327253727355755372535252325373273752233235357727275527252227255537353737273722275525273527252237353735552527375537353535252535272227272535352725372737275535323535375735257535273557357527357527373535357525373237352555372727352735353, 5),
   (272727232735272225553555353725553727353525252525252557272557273537273325253525552733355537552573722273255355325553725352725332727352535553737233725355525352527552537272525555727372527353527253725352525272535273555553727252527253727253327255527355325572333352527372325255527572527253555372535235, 5),
   (333323277777733237737722222223222233275757777773227772327772327772333377577223222333537357737275375535553537523323372353253352252725223523277732552333752323223325225725232337772735272753532723273323332722235327333323552723332227373223722323752725522332225277332755222322233772232723732353232538, 3),
   (333733333237223333327222727233325255355335323233323233533732533722335752333252325232527375255232573223225227777322222735373337772732272777375252752735377722373327772727273737772577757725353577223337233727273535773732352727232577253277377577372727277737257777332727757737322332273727323737773722, 3),
   (272727372577253725573735373735372235272525273735773735772727372725353327772722372237277227252737335553757273255252525532723552523732553573727353523732227532723555753573323232557535553532527233327352725233353222335273723235325533332253327235325337557232753272555535253232337252533232337252733235, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1745 : span 888 896 :=
  band anchorQ (L := data1745) (by decide +kernel) (by rfl)

private def data1753 : List (ℕ × ℕ) :=
  [(727252757273723352377353355553357355327232325555525575725252735272353272535275555353525352523255532737753737353577272735272537272535373537372737572535252735272537373537555525273735373535352725352722272725353525253727372735352735353522352725352735573725273573773735353575253727373525353727273525, 5),
   (327272725272227332735235353332335235335255732232325232322352723772733373722232323233325225323372323223277723357735522223277233523533333577373723232772777737323777273577227777323722773577327777773223272227272577772722373722773227257573272735757737333735323577753725757575322722333727777737223722, 3),
   (355535553755523525352755272725272755272555232357373337555325555725352525752333352735255523232323253735327353225252757272735773737272237253525275227573237272537273555253552373737252735253537257735375237275735353577352725272735373535353255372535372522252537253377255535753737352722253737352727255, 5),
   (323732353273333532273253333253333277537232322223223523753723333573373232353337222357735733532322235535377277337757772333337773222327237377777733323235737773277332773727723373732327337732222357732223322333227777775777333227737773377777723773257723322227257277755732377757772272332227777222333272, 5),
   (527372727273725772537255722353722355737352725257737357737373227272227253553277727373722372777322527373773223355733572525277323237525237327335537272755257327253327233537535533732325375355333375272353273525252353532523372755275333253353332533272333253335572325332227553352332323572537532333552522, 3),
   (525553535353755535525552755252525272755272555232335573357353325555725552525352253352555275527232323273572577352727752537272737273757272237253525273227372735772537273535253527223737252735253537257735373257275735353727352725273235373535353255372535372522252737253377253535753737352757253722352723, 3),
   (735273727272737257725372557223537373557223527252577373727373732272722272535532775773737223727777775323772237235527355725272533232355272353255355352757352253252733272335375357732323273573573333552523332555272523333325233527372253532553335375532523332533355723273323255553525323233725253323533524, 5),
   (373527372727275725772537255722353722355722352727757737357737373227272227253533277577223722372777277527237233223357752352527272325232525233327535757275535257322255327233555533773232325377357335353272353252525252333532323572555277333253333337553252353255337372325532325355332332323352575332323538, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1753 : span 896 904 :=
  band anchorQ (L := data1753) (by decide +kernel) (by rfl)

private def data1761 : List (ℕ × ℕ) :=
  [(537352737272727372577253725373735373735573735272777773737273737272727372725355327757722373737277777252773725332335255735252527532523252723732533555527773522532725532523355733573323232755533753332322235325352525235353272357255727533325333355253327233327533735232553232735535533232355252733237353, 5),
   (222322732373735333532375237533272525252333252233325533232353232337332327332323557723332723272327255537252223525373227253223223727353733377727277577322232277527353727223577777732272737223225777577253535772253372337257735372737273527272325772532773775773777522777372575723277252577372723322737253, 5),
   (372232232733333332327527773322323777373772323777777577322777277727233327232777733337773237773733353735737757352532775335772337377233327333227277323272327553237233323235325325323572723237775225222255353252355333333222723332553337355272333252357352352252322257722235222322537223722232223355323238, 5),
   (722222773323333333233253322332227377737372227377277757732277727777723277723332223533527323732223335373773755733553233533575233235723532533322727722522232555325523332723232332222257252323572527372527535327233733333323272333235373733723233325255735237222237727272223372232773227572223257335272323, 5),
   (755232323532353532333232323235533272527272533272323773333232353232355237325532722752523332723252337273533372223525372732252773222227353753377727277577322227327527353777223733322727272737377727272727253537272253222335757735357737773527272327272527773777272227277777222575223275777577373223277736, 3),
   (332352335232723735355533523225325753325323227723723532222733272723752335373332327235335322237553553333722222532757577733775727233333777272377573737777773332323572227332232777373222337377777732222777735757777332233337772222732233323273777337777772372325772332223227232775572737775777232233222773, 3),
   (737273537352737272727372577253725372235373735372235272775273735773737322727372725355327772722373737322255535773725352335255237252527332223252523532553555527357527232325332523555553553353232755235533532723235325752725235353252337253723733325333355753325235327533537232733272555533733232335255534, 3),
   (277373777277332333333323275277732722737772222223237733275772727772777272333322277722353352727372737333573735377553375325372253223323372333253352252522275233553532372333522353273735255725232322552753222533532223253333332323235327335553552723322225573723722323522737722377223233332257222323733527, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1761 : span 904 912 :=
  band anchorQ (L := data1761) (by decide +kernel) (by rfl)

private def data1769 : List (ℕ × ℕ) :=
  [(722277325772737323722372737723732372777773327772777772235757227777727772337223337357722375777777733272335555355555522275233322233753233522773723573533222323333337323232732733272523232335337323233523232232327527733533555227232255235323323327352225223522535725532333233323255253272722223725232533, 3),
   (325352325253725575555355755323525552737252525272755272535232357375335373325355725352525252533372735253725222222233272777353227752737272735773737252237253525272727372737272537273535253552223737255235253537757735372737273735353577352725273235375535353255372535372537252737253375253535253537352752, 5),
   (777372772772727372722223732375737323727332733332732332737357572277777277773373733373577222257773332332775355573555555222552333222355332333527237735235332323232333355237527327733525232323323373332335232722323225275337237572232532532333232233237722232235257352233327332333532232532725222257222375, 5),
   (527372535353525372527272752272327352737255535553537253537273537252527252525572725372735372753252555253725323232753577535352557553753253557253527253327273525373557572337253535255527255525372725255557253725273535252557253525252525352755553537272525252737272553252535273753253723333525253523252553, 5),
   (775723273737773223323333333232753277332377377722377232377332757732322732322723332723332223533527272232255575737373755735253225575522233732723332533322725372535537575323723537523332333772357252323225725352225335322232733333322222353255353335723233722233532235227232725732223722252723327522223223, 3),
   (525332537232725352555355535373555352555273725252725275527255523233735533755332555372555272535235355273525332322222225325752735522575275727273577373725373725352527275233773577253727353525353237373725323525352227273537273727573535372735272527273537353535325537253537253725253725337525553525353733, 5),
   (353527372555553525372527272727272327352722255535355537253537273537252527252527372725572735372733252535533575323532773323537352757573733255537253527253327275725375557572337253537253525255525572725255557255525273535272557253525252525352735375537272525272537252553252537275733255523335525253723255, 3),
   (737775577773737773223323333333233253272277377377237372377377332757732277732322723332723327773533527272255755572737373755733233275723555233533523332733722727252255532525325523533723732232232357252323257722532225533327237533333325252353275357333723233525275735232222232225733223222232533722322224, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1769 : span 912 920 :=
  band anchorQ (L := data1769) (by decide +kernel) (by rfl)

private def data1777 : List (ℕ × ℕ) :=
  [(232725332537232725572537555555575553352555273725252525273527255523233535533735532555552555272525255337253327332522222222327252735272525275727273577373725373725352527325253773577253727355525355222373725323525353777273537275727573535372735272527323537353535275537273537253725273725337525353525333, 3),
   (523252533255523252555253535555537355255273527352525252527372525352323575733555533255537253527255522333522352533252225722532577773527277525372727372737572522222535252732323527357725372735352535323737372532352535372727353752572757353537273527252732353755353532553727353725222527372533752555377532, 3),
   (333737775577773722222773323333333233277777277232377237372377372332757727277577322723333223327773333777377557755577737373775733253227573332233735723332533722525532523532737325523537523332535722555252323575523252525535325235733233325252353255325335727233522233532237227233727723223272252753225528, 3),
   (727575535273725355535253725272727522723273527222555353535372535372737352525252525273727255727353727532523377333253233327233275353525575735332555572535272553272737275535373723372535572555252537253727252557572557272735352525572555252727253525555735372725252525372725332725552755332555233335252733, 3),
   (737332332752232732322227233523232357235523272325353322323527733723332222333352773232337327333327235333323525552532232222222553257727232275777233333777322227723722777773332323573727332233322377777322373232733777777237272777332233322777777727733323273777337777772372277222327723225777775573237775, 3),
   (223723232575772232777577773777223722523757357737273327327777273327223575777727772777732222332237272237755755575555753555735557572223223332223375373375235357335353325232333333752375273277372252322233737323323352327253252552353377377772725325523732372372227232322372353532533253323377327323327226, 3),
   (272727553537773725355535253725272727272723273527222535353535372555372737352525272525253727253727353727237273332337773235327532735353525373537532535572535272533272755255535573723372535572555272555255727252557372737272735352725372535252725253525353555372525272725372725332725552737532537233357235, 5),
   (252727252533372325352553353325352727275725372337235735533555335555332523232537352537352527273527233327237227333333332273232223323253525373735373227273527253727255537353737273757775527273527252237353735352527373537353537252535272227272535352725372737255535273535372235257535273537372527357527373, 5)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1777 : span 920 928 :=
  band anchorQ (L := data1777) (by decide +kernel) (by rfl)

private def data1785 : List (ℕ × ℕ) :=
  [(327272525253353232755255335532737272725372537235723775553553533555533252323253755273737252725552523533227732233353335277323737332325352537373537322727552525222725555735373727573777352727352725373735373535252737553735353727253527222732253535252537273725353532353537223525753527355737252737737732, 3),
   (525353535232725332537232725572537555535373557552555275725252525275525255523235537535537532555372555272733233235233222332322222223327252735272525275727523577223727372225352527273235273727253727355525352722373725323525352227273537273727373535372735272525773537553535323537273537252225253725352722, 5),
   (725273327523235337527377735373527372727273725772537253722353722353737352725252737357737357727272227253577255353777377737557575757737275323553755372525277327233527235375333735277525257322253325233557333553332325375355533375272353273527252333532523572757255333253333355533272333275355352325532723, 5),
   (727372727275555352737255755352537252727275227232735272225353535352225353727353725252525252537272557273575253222233773337732323273332753735255757355325553725352725532727352535355737233725353525352725552757272525553725572527353525255725552525272535275557553727252525273725255325253727553325572333, 3),
   (727232527252525335723273525535733255727272757253523352375355355353357353325232327355525355525272755272532252772723337333223777325733732735253757353732272735252522257555373537372737577735252735272537373537353525273735373535372725352722272725353527253727372535352735353537352575352735573575273523, 5),
   (537275725352573333325372337233323572327272725252227332755237353232355237355273235232327232322752523352532352532232252225225325355333225775777723357735273723272233323533333727372223232573277737272227273577233332273723273577277777773223272252272727777722373772772725757723273235772737333735323722, 3),
   (332373722222237727725773732777732272227222237523772357737523327333277273327223575773232222727732222333773537775375555555557753555737557572225723332223573373377275352352323322232323333752375223237357272325233732372323372325273252732253355337732723223223232352352277272322372523352573223323335358, 3),
   (527355525352555232725332537232725552555355535573552352555273525272525273525253523233755535557532555552733227333233233253325332322257223325752735272525253727273577225725372225352527522755323727253727353525352722373725273525352227273537273727573535372735272527273537553535323537253537253725253722, 3)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem from1785 : span 928 936 :=
  band anchorQ (L := data1785) (by decide +kernel) (by rfl)

private theorem full : span 0 936 :=
  (chain (chain (chain (chain (chain (chain from857 (chain from865 from873))
            (chain (chain from881 from889) (chain from897 from905)))
          (chain (chain from913 (chain from921 from929))
            (chain (chain from937 from945) (chain from953 from961))))
        (chain (chain (chain from969 (chain from977 from985))
            (chain (chain from993 from1001) (chain from1009 from1017)))
          (chain (chain (chain from1025 from1033) (chain from1041 from1049))
            (chain (chain from1057 from1065) (chain from1073 from1081)))))
      (chain (chain (chain (chain from1089 (chain from1097 from1105))
            (chain (chain from1113 from1121) (chain from1129 from1137)))
          (chain (chain from1145 (chain from1153 from1161))
            (chain (chain from1169 from1177) (chain from1185 from1193))))
        (chain (chain (chain from1201 (chain from1209 from1217))
            (chain (chain from1225 from1233) (chain from1241 from1249)))
          (chain (chain (chain from1257 from1265) (chain from1273 from1281))
            (chain (chain from1289 from1297) (chain from1305 from1313))))))
    (chain (chain (chain (chain (chain from1321 (chain from1329 from1337))
            (chain (chain from1345 from1353) (chain from1361 from1369)))
          (chain (chain from1377 (chain from1385 from1393))
            (chain (chain from1401 from1409) (chain from1417 from1425))))
        (chain (chain (chain from1433 (chain from1441 from1449))
            (chain (chain from1457 from1465) (chain from1473 from1481)))
          (chain (chain (chain from1489 from1497) (chain from1505 from1513))
            (chain (chain from1521 from1529) (chain from1537 from1545)))))
      (chain (chain (chain (chain from1553 (chain from1561 from1569))
            (chain (chain from1577 from1585) (chain from1593 from1601)))
          (chain (chain (chain from1609 from1617) (chain from1625 from1633))
            (chain (chain from1641 from1649) (chain from1657 from1665))))
        (chain (chain (chain from1673 (chain from1681 from1689))
            (chain (chain from1697 from1705) (chain from1713 from1721)))
          (chain (chain (chain from1729 from1737) (chain from1745 from1753))
            (chain (chain from1761 from1769) (chain from1777 from1785)))))))

/-- All the witnesses share the first 190 digits and the last 81 digits. -/
theorem run (n : ℕ) (lo : 857 ≤ n) (hi : n ≤ 1792) :
    ∃ p : ℕ, Works n p := by
  have h := full (n-857) (by omega) (by omega)
  rw [show 857+(n-857) = n by omega] at h
  exact h

end SevenRuns

theorem OMA.solution : OMA.R_oeis_a069837_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨p,hp,hl,ds,_⟩ := SevenRuns.run n (by omega) (by omega)
  exact ⟨p,hp,hl,ds⟩
