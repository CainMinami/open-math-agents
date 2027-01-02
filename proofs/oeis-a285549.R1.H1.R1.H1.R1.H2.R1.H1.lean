import OMAReductions.R_oeis_a285549_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Step H1: an explicit non-Carmichael weak pseudoprime for every `n ≤ 302`

Let `P` be the product of the primes up to `prime(302) = 1997`, `p = 22728·P + 1` and
`q = 2·22728·P + 1`; both are prime (Lucas certificates: `p - 1` and `q - 1` factor into
primes at most `1997` and the factors of `22728`). Put `K = p q`.

* `p - 1 ∣ K - 1`, and every prime `b ≤ 1997` is a square modulo `q` (since `q ≡ 1` modulo `8` and
  modulo every odd prime up to `1997`), so `b ^ K ≡ b (mod K)`; modulo `p` this is Fermat, and modulo `q` it is Euler's criterion:
  `b` is a square modulo `q` by quadratic reciprocity (`q ≡ 1 (mod 8)`, `q ≡ 1 (mod b)`).
* `K` is not a Carmichael number: `1999 ^ K ≢ 1999 (mod K)`.

Since `nthPrime n ≤ nthPrime 302 = 1997` for `n ≤ 302`, the same `K` works for every such `n`.
-/

namespace OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H2_R1_H1

open OMA.S_oeis_a285549

def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

theorem mem_factors {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : ∀ d ∈ fs, Nat.Prime d) (h : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

theorem modPower_eq (a n m : ℕ) (hm : 0 < m) : modPower a n m = a ^ n % m := by
  have h := cast_modPower a n m
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (modPower_lt a n m hm)] at h

def allAt (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => f i && allAt f n (i+1)

def Seg (f : ℕ → Bool) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → f i = true

theorem cert {f : ℕ → Bool} {n lo : ℕ} (h : allAt f n lo = true) : Seg f lo (lo+n) := by
  induction n generalizing lo with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    simp only [allAt, Bool.and_eq_true] at h
    intro i h1 h2
    by_cases e : i = lo
    · subst e; exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem join {f : ℕ → Bool} {lo mid hi : ℕ} (L : Seg f lo mid) (R : Seg f mid hi) :
    Seg f lo hi := by
  intro i l h
  by_cases m : i < mid
  · exact L i l m
  · exact R i (by omega) h

def isP (b : ℕ) : Bool := @decide b.Prime (Nat.decidablePrime' b)

theorem isP_of {b : ℕ} (h : b.Prime) : isP b = true := @decide_eq_true _ (Nat.decidablePrime' b) h

/-- Lucas condition at a prime divisor `b` of `N - 1`. -/
def fl (N a b : ℕ) : Bool := !isP b || !((N - 1) % b == 0) || !(modPower a ((N - 1) / b) N == 1)

/-- `b` divides `q - 1` at a prime `b`. -/
def fd (q b : ℕ) : Bool := !isP b || (q - 1) % b == 0

theorem euler_one (q b : ℕ) (hq : q.Prime) (hb : b.Prime) (hq8 : q % 8 = 1) (hbq : b < q)
    (hdiv : (q - 1) % b = 0) : (b : ZMod q) ^ ((q - 1) / 2) = 1 := by
  have := Fact.mk hq
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff b q).mp h
    exact absurd (Nat.le_of_dvd hb.pos hd) (by omega)
  have hsq : IsSquare (b : ZMod q) := by
    rcases hb.eq_two_or_odd' with rfl | hodd
    · have h := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).mpr (Or.inl hq8)
      simpa using h
    · have := Fact.mk hb
      have hb2 : b ≠ 2 := by
        rintro rfl
        exact absurd hodd (by decide)
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) hb2]
      have h1 : ((q : ℕ) : ZMod b) = 1 := by
        rw [show q = (q - 1) + 1 by omega, Nat.cast_add, Nat.cast_one,
          (ZMod.natCast_eq_zero_iff (q - 1) b).mpr (Nat.dvd_of_mod_eq_zero hdiv), zero_add]
      rw [h1]
      exact ⟨1, by simp⟩
  have h := (ZMod.euler_criterion q hb0).mp hsq
  rwa [show q / 2 = (q - 1) / 2 by omega] at h

theorem pseudo (p q b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hbp : b < p)
    (hb0 : 0 < b) (h1 : p * q = (p - 1) * (q + 2) + 1) (h2 : p * q = (q - 1) / 2 * (2 * p + 1) + 1)
    (he' : (b : ZMod q) ^ ((q - 1) / 2) = 1) : b ^ (p * q) % (p * q) = b % (p * q) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hA : ((b ^ (p * q) : ℕ) : ZMod p) = (b : ZMod p) := by
    have hb : (b : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff b p).mp h
      exact absurd (Nat.le_of_dvd hb0 hd) (by omega)
    rw [Nat.cast_pow, h1, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hb, one_pow, one_mul]
  have hB : ((b ^ (p * q) : ℕ) : ZMod q) = (b : ZMod q) := by
    rw [Nat.cast_pow, h2, pow_succ, pow_mul, he', one_pow, one_mul]
  have c1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hA
  have c2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hB
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hpq)).mp ⟨c1, c2⟩

theorem allPrime {fs : List ℕ} (h : fs.all isP = true) : ∀ d ∈ fs, d.Prime := by
  intro d hd
  exact @of_decide_eq_true _ (Nat.decidablePrime' d) (List.all_eq_true.mp h d hd)

theorem lucas_cert2 (N a M : ℕ) (fs : List ℕ) (hN : 1 < N)
    (hprod : fs.prod = N - 1) (hf : ∀ d ∈ fs, Nat.Prime d) (hM : fs.all (· < M) = true)
    (hfirst : modPower a (N - 1) N = 1) (hseg : Seg (fl N a) 0 M) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_factors hq fs hf (hprod.symm ▸ hd)
    have hqM : q < M := of_decide_eq_true (List.all_eq_true.mp hM q hmem)
    have hc := hseg q (Nat.zero_le _) hqM
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    have h1 : modPower a ((N - 1) / q) N = 1 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hN] using hcong
    have hdv : (N - 1) % q = 0 := Nat.mod_eq_zero_of_dvd hd
    simp [fl, isP_of hq, hdv, h1] at hc

def pp : ℕ := 3290098480507167403154701821226322272900452720111041410002366988625399930549376898995186628178788608443474114736862380657520510438574222350516603555574592722314299935584545820723774986625441861109554325136601330096725752441491270043257073394558814299682999165772512593040377871323051394684247420073896066076826420816714170701355791529639590171501723724681743273864961706882870930883566312802669817311601577475299425999649802888986125628075257118710329184058081575675035389332813661509232704462495825536827274241326197234741273334571562739497420459859058829372147669147985377094429117962782152401460218111007908082296135709511876462732678382866757255946022524106504707106233875671126463687606948382620761389089058471934192338357357851106952766112987944304064578249447168134997801004932514099779986034430987764225253930252670240632181216933140241

def qq : ℕ := 6580196961014334806309403642452644545800905440222082820004733977250799861098753797990373256357577216886948229473724761315041020877148444701033207111149185444628599871169091641447549973250883722219108650273202660193451504882982540086514146789117628599365998331545025186080755742646102789368494840147792132153652841633428341402711583059279180343003447449363486547729923413765741861767132625605339634623203154950598851999299605777972251256150514237420658368116163151350070778665627323018465408924991651073654548482652394469482546669143125478994840919718117658744295338295970754188858235925564304802920436222015816164592271419023752925465356765733514511892045048213009414212467751342252927375213896765241522778178116943868384676714715702213905532225975888608129156498894336269995602009865028199559972068861975528450507860505340481264362433866280481

set_option maxRecDepth 100000 in
theorem lp0 : Seg (fl pp 2069) 0 100 := cert (n := 100) (lo := 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp1 : Seg (fl pp 2069) 100 200 := cert (n := 100) (lo := 100) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp2 : Seg (fl pp 2069) 200 300 := cert (n := 100) (lo := 200) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp3 : Seg (fl pp 2069) 300 400 := cert (n := 100) (lo := 300) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp4 : Seg (fl pp 2069) 400 500 := cert (n := 100) (lo := 400) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp5 : Seg (fl pp 2069) 500 600 := cert (n := 100) (lo := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp6 : Seg (fl pp 2069) 600 700 := cert (n := 100) (lo := 600) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp7 : Seg (fl pp 2069) 700 800 := cert (n := 100) (lo := 700) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp8 : Seg (fl pp 2069) 800 900 := cert (n := 100) (lo := 800) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp9 : Seg (fl pp 2069) 900 1000 := cert (n := 100) (lo := 900) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp10 : Seg (fl pp 2069) 1000 1100 := cert (n := 100) (lo := 1000) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp11 : Seg (fl pp 2069) 1100 1200 := cert (n := 100) (lo := 1100) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp12 : Seg (fl pp 2069) 1200 1300 := cert (n := 100) (lo := 1200) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp13 : Seg (fl pp 2069) 1300 1400 := cert (n := 100) (lo := 1300) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp14 : Seg (fl pp 2069) 1400 1500 := cert (n := 100) (lo := 1400) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp15 : Seg (fl pp 2069) 1500 1600 := cert (n := 100) (lo := 1500) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp16 : Seg (fl pp 2069) 1600 1700 := cert (n := 100) (lo := 1600) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp17 : Seg (fl pp 2069) 1700 1800 := cert (n := 100) (lo := 1700) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp18 : Seg (fl pp 2069) 1800 1900 := cert (n := 100) (lo := 1800) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp19 : Seg (fl pp 2069) 1900 1998 := cert (n := 98) (lo := 1900) (by decide +kernel)

theorem lp_all : Seg (fl pp 2069) 0 1998 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join lp0 lp1) lp2) lp3) lp4) lp5) lp6) lp7) lp8) lp9) lp10) lp11) lp12) lp13) lp14) lp15) lp16) lp17) lp18) lp19)

set_option maxRecDepth 100000 in
theorem lq0 : Seg (fl qq 2063) 0 100 := cert (n := 100) (lo := 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq1 : Seg (fl qq 2063) 100 200 := cert (n := 100) (lo := 100) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq2 : Seg (fl qq 2063) 200 300 := cert (n := 100) (lo := 200) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq3 : Seg (fl qq 2063) 300 400 := cert (n := 100) (lo := 300) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq4 : Seg (fl qq 2063) 400 500 := cert (n := 100) (lo := 400) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq5 : Seg (fl qq 2063) 500 600 := cert (n := 100) (lo := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq6 : Seg (fl qq 2063) 600 700 := cert (n := 100) (lo := 600) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq7 : Seg (fl qq 2063) 700 800 := cert (n := 100) (lo := 700) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq8 : Seg (fl qq 2063) 800 900 := cert (n := 100) (lo := 800) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq9 : Seg (fl qq 2063) 900 1000 := cert (n := 100) (lo := 900) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq10 : Seg (fl qq 2063) 1000 1100 := cert (n := 100) (lo := 1000) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq11 : Seg (fl qq 2063) 1100 1200 := cert (n := 100) (lo := 1100) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq12 : Seg (fl qq 2063) 1200 1300 := cert (n := 100) (lo := 1200) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq13 : Seg (fl qq 2063) 1300 1400 := cert (n := 100) (lo := 1300) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq14 : Seg (fl qq 2063) 1400 1500 := cert (n := 100) (lo := 1400) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq15 : Seg (fl qq 2063) 1500 1600 := cert (n := 100) (lo := 1500) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq16 : Seg (fl qq 2063) 1600 1700 := cert (n := 100) (lo := 1600) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq17 : Seg (fl qq 2063) 1700 1800 := cert (n := 100) (lo := 1700) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq18 : Seg (fl qq 2063) 1800 1900 := cert (n := 100) (lo := 1800) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq19 : Seg (fl qq 2063) 1900 1998 := cert (n := 98) (lo := 1900) (by decide +kernel)

theorem lq_all : Seg (fl qq 2063) 0 1998 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join lq0 lq1) lq2) lq3) lq4) lq5) lq6) lq7) lq8) lq9) lq10) lq11) lq12) lq13) lq14) lq15) lq16) lq17) lq18) lq19)

set_option maxRecDepth 100000 in
theorem pp_prime : pp.Prime :=
  lucas_cert2 pp 2069 1998 [2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997]
    (by decide +kernel) (by decide +kernel) (allPrime (by decide +kernel))
    (by decide +kernel) (by decide +kernel) lp_all

set_option maxRecDepth 100000 in
theorem qq_prime : qq.Prime :=
  lucas_cert2 qq 2063 1998 [2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997]
    (by decide +kernel) (by decide +kernel) (allPrime (by decide +kernel))
    (by decide +kernel) (by decide +kernel) lq_all

set_option maxRecDepth 100000 in
theorem d0 : Seg (fd qq) 0 100 := cert (n := 100) (lo := 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d1 : Seg (fd qq) 100 200 := cert (n := 100) (lo := 100) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d2 : Seg (fd qq) 200 300 := cert (n := 100) (lo := 200) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d3 : Seg (fd qq) 300 400 := cert (n := 100) (lo := 300) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d4 : Seg (fd qq) 400 500 := cert (n := 100) (lo := 400) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d5 : Seg (fd qq) 500 600 := cert (n := 100) (lo := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d6 : Seg (fd qq) 600 700 := cert (n := 100) (lo := 600) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d7 : Seg (fd qq) 700 800 := cert (n := 100) (lo := 700) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d8 : Seg (fd qq) 800 900 := cert (n := 100) (lo := 800) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d9 : Seg (fd qq) 900 1000 := cert (n := 100) (lo := 900) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d10 : Seg (fd qq) 1000 1100 := cert (n := 100) (lo := 1000) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d11 : Seg (fd qq) 1100 1200 := cert (n := 100) (lo := 1100) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d12 : Seg (fd qq) 1200 1300 := cert (n := 100) (lo := 1200) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d13 : Seg (fd qq) 1300 1400 := cert (n := 100) (lo := 1300) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d14 : Seg (fd qq) 1400 1500 := cert (n := 100) (lo := 1400) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d15 : Seg (fd qq) 1500 1600 := cert (n := 100) (lo := 1500) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d16 : Seg (fd qq) 1600 1700 := cert (n := 100) (lo := 1600) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d17 : Seg (fd qq) 1700 1800 := cert (n := 100) (lo := 1700) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d18 : Seg (fd qq) 1800 1900 := cert (n := 100) (lo := 1800) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d19 : Seg (fd qq) 1900 1998 := cert (n := 98) (lo := 1900) (by decide +kernel)

theorem d_all : Seg (fd qq) 0 1998 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join d0 d1) d2) d3) d4) d5) d6) d7) d8) d9) d10) d11) d12) d13) d14) d15) d16) d17) d18) d19)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nthB : Nat.nth Nat.Prime 301 = 1997 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1997) (by norm_num)
  have hc' : @Nat.count Nat.Prime (fun n => Nat.decidablePrime' n) 1997 = 301 := by
    decide +kernel
  have hc : Nat.count Nat.Prime 1997 = 301 := by convert hc'
  rw [hc] at h
  exact h

theorem Kpos : 0 < pp * qq := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isTerm_K (n : ℕ) (hn : n ≤ 302) : isTerm (pp * qq) n := by
  refine ⟨⟨Nat.not_prime_mul (by decide +kernel) (by decide +kernel), by decide +kernel, ?_⟩, ?_⟩
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨_, hbB⟩, hbp⟩ := hb
    have hle : nthPrime n ≤ 1997 := by
      unfold nthPrime
      rw [← nthB]
      exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    have hc := d_all b (Nat.zero_le _) (by omega)
    simp only [fd, isP_of hbp, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    have hBp : 1997 < pp := by decide +kernel
    have hpq : pp < qq := by decide +kernel
    exact pseudo pp qq b pp_prime qq_prime (by decide +kernel) (by omega) hbp.pos
      (by decide +kernel) (by decide +kernel)
      (euler_one qq b qq_prime hbp (by decide +kernel) (by omega) hc)
  · intro h
    have h1 := h 1999
    rw [← modPower_eq _ _ _ Kpos] at h1
    exact absurd h1 (by decide +kernel)

end OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a285549_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a285549_R1_H1_R1_H1_R1_H2_R1.H1
  intro n
  intros
  exact ⟨_, OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H2_R1_H1.isTerm_K n (by omega)⟩
