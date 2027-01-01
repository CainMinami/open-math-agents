import OMAReductions.R_oeis_a323250_R1_H2_R2
import Mathlib

/-!
For p < q, the factor 1 + q + q² of the divisor sum forces it to divide
p⁶ - 9. It is odd, so only the odd part of that number is needed. Each row
gives its prime factors with multiplicities. We check the product, primality,
and both choices for every factor. An empty row marks a composite index.
-/
namespace Strip323250
open OMA.R_oeis_a323250_R1

def tri (q : ℕ) : ℕ := q^2 + q + 1

theorem restrict {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (h : ((p*q)^2)^3 ≡ ((p*q)^2).divisors.card [MOD ∑ d ∈ ((p*q)^2).divisors, d]) :
    tri q ∣ p^6 - 9 := by
  rw [mul_comm p q, mul_pow] at h
  have cp := (Nat.coprime_primes hq hp).mpr (Ne.symm hlt.ne)
  have x := local_reduced hq (le_refl 2) (show ¬ q ∣ p^2 from
    fun hd => (not_le.mpr hlt) (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hd))) h
  have tc : (q^2*p^2).divisors.card = 9 := by
    rw [((cp.pow_left 2).pow_right 2).card_divisors_mul, tau_pow hq, tau_pow hp]
  have sc : (∑ d ∈ (q^2).divisors, d) = tri q := by
    rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ, tri, add_comm, add_left_comm, add_assoc]
  rw [tc, sc, Nat.sub_self, pow_zero, one_mul, ← pow_mul] at x
  exact (Nat.modEq_iff_dvd' (show 9 ≤ p^6 by
    exact le_trans (by decide : 9 ≤ 3^6) (Nat.pow_le_pow_left hp3 6))).mp x.symm

/-- Product of the integers in (s, s + 2^k]. -/
def block : ℕ → ℕ → ℕ
  | 0, s => s+1
  | k+1, s => block k s * block k (s+2^k)

theorem block_dvd {d s k : ℕ} (lo : s < d) (hi : d ≤ s + 2^k) : d ∣ block k s := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero] at hi
    rw [block, show d = s+1 by omega]
  | succ k ih =>
    rw [block]
    rw [pow_succ] at hi
    by_cases h : d ≤ s+2^k
    · exact dvd_mul_of_dvd_left (ih lo h) _
    · exact dvd_mul_of_dvd_right (ih (lt_of_not_ge h) (by omega)) _

def isP (r : ℕ) : Bool :=
  if r ≤ 256 then decide r.Prime else
  let k := if r ≤ 65536 then 8 else if r ≤ 16777216 then 12 else 15
  decide (r < (2^k + 1)^2) && Nat.gcd r (block k 0) == 1

theorem soundP {r : ℕ} (h : isP r = true) : r.Prime := by
  unfold isP at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hsize, hg⟩ := h
    by_contra hn
    have b := Nat.minFac_sq_le_self (by omega : 0 < r) hn
    have hmin := Nat.minFac_prime (by omega : r ≠ 1)
    have lt := hmin.two_le
    apply hmin.not_dvd_one
    rw [← hg]
    apply Nat.dvd_gcd (Nat.minFac_dvd r)
    apply block_dvd (by omega)
    rw [zero_add]
    by_contra! ht
    exact hsize.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt ht) 2).trans b)

/-- At the leaves the only possible index of a triangular sum d is floor(sqrt d). -/
def scan (p : ℕ) : List ℕ → ℕ → Bool
  | [], d => decide (d ≤ tri p) || !(tri d.sqrt == d)
  | r::rs, d => scan p rs d && scan p rs (d*r)

theorem scan_ok {p q : ℕ} (hlt : p < q) (rs : List ℕ) (hprs : ∀ r ∈ rs, Nat.Prime r)
    (d t : ℕ) (hdt : d*t = tri q) (ht : t ∣ rs.prod) (test : scan p rs d = true) : False := by
  induction rs generalizing d t with
  | nil =>
    have ht1 := Nat.eq_one_of_dvd_one ht
    rw [ht1, mul_one] at hdt
    have sq : (tri q).sqrt = q := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by unfold tri; nlinarith))
      · exact le_of_not_gt fun h => (by have := Nat.sqrt_lt.mp h; unfold tri at this; nlinarith)
    have hlt' : tri p < tri q := by unfold tri; nlinarith
    simp [scan, hdt, sq, not_le.mpr hlt'] at test
  | cons r rs ih =>
    rw [List.prod_cons] at ht
    rw [scan, Bool.and_eq_true] at test
    have pr := hprs r List.mem_cons_self
    have tail : ∀ v ∈ rs, Nat.Prime v := fun v hv => hprs v (List.mem_cons_of_mem _ hv)
    by_cases hr : r ∣ t
    · obtain ⟨u,rfl⟩ := hr
      exact ih tail (d*r) u (by rwa [mul_assoc]) ((Nat.mul_dvd_mul_iff_left pr.pos).mp ht) test.2
    · exact ih tail d t hdt ((pr.coprime_iff_not_dvd.mpr hr).symm.dvd_of_dvd_mul_left ht) test.1

def check (p : ℕ) (rs : List ℕ) : Bool :=
  if rs.isEmpty then decide (¬ p.Prime) else
  let n := p^6 - 9
  let a := (n / rs.prod).log2
  (n == 2^a * rs.prod) && rs.all isP && scan p rs 1

theorem check_ok {p q : ℕ} (hp : p.Prime) (hlt : p < q)
    (rs : List ℕ) (test : check p rs = true) (hd : tri q ∣ p^6 - 9) : False := by
  unfold check at test
  split at test
  · exact (of_decide_eq_true test) hp
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at test
    rw [test.1.1] at hd
    have odd : Odd (tri q) := by
      rw [Nat.odd_iff]
      rw [tri, sq, Nat.add_mod, Nat.add_mod (q*q), Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one q with h|h <;> simp [h]
    exact scan_ok hlt rs (fun r hr => soundP (test.1.2 r hr)) 1 (tri q) (one_mul _)
      (((Nat.coprime_two_right.mpr odd).pow_right _).dvd_of_dvd_mul_left hd) test.2

def cover : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | s, rs::rest => check s rs && cover (s+1) rest

def Good (a b : ℕ) : Prop := ∀ p : ℕ, a ≤ p → p < b → p.Prime →
  ∀ q : ℕ, p < q → ¬ tri q ∣ p^6 - 9

theorem cover_ok (s : ℕ) (ls : List (List ℕ)) (h : cover s ls = true) :
    Good s (s+ls.length) := by
  induction ls generalizing s with
  | nil =>
    intro p hlo hhi
    simp at hhi
    omega
  | cons rs ls ih =>
    rw [cover, Bool.and_eq_true] at h
    intro p hlo hhi hp q hlt hd
    rw [List.length_cons] at hhi
    rcases hlo.eq_or_lt with rfl|lt
    · exact check_ok hp hlt rs h.1 hd
    · exact ih (s+1) h.2 p lt (by omega) hp q hlt hd

theorem join {a b c : ℕ} (l : Good a b) (r : Good b c) : Good a c := by
  intro p lo hi
  rcases lt_or_ge p b with lt|ge
  · exact l p lo lt
  · exact r p ge hi

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part3 : Good 3 101 := by
  exact cover_ok 3
    [ [3, 3, 5], [], [61], [], [5, 17, 173], [], [], [],
      [83, 23, 29], [], [1097, 5, 5, 11], [], [], [], [5, 491, 1229], [],
      [857, 47, 73], [], [], [], [3041, 5, 1217], [], [], [],
      [], [], [89, 137, 3049], [], [11, 677, 14897], [], [], [],
      [], [], [5, 5, 1013, 1583], [], [], [], [17, 2027, 17231], [],
      [4969, 5, 7951], [], [], [], [5, 29, 179, 51913], [], [], [],
      [], [], [11, 67, 101, 5, 1861], [], [], [], [], [],
      [3209, 103, 997], [], [113489, 17, 1669], [], [], [], [], [],
      [5, 73, 103, 150383], [], [], [], [89477, 67, 2671], [], [194507, 5, 53, 367], [],
      [], [], [], [], [123259, 11, 73, 307], [], [], [],
      [71473, 5, 57179], [], [], [], [], [], [352483, 176243], [],
      [], [], [], [], [], [], [5, 11, 8297, 401, 569], [],
      [], [] ]
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part101 : Good 101 201 := by
  exact cover_ok 101
    [ [515149, 11, 2927], [], [273181, 5, 23, 4751], [], [], [], [5, 15313, 367, 1669], [],
      [17, 41, 929, 161879], [], [], [], [61, 11827, 5, 5, 47, 307], [], [], [],
      [], [], [], [], [], [], [], [],
      [], [], [5, 23, 61, 73, 29, 35317], [], [], [], [151, 1861, 61, 18427], [],
      [], [], [], [], [5, 5, 51427, 41, 15679], [], [53, 3167, 103, 13037], [],
      [], [], [], [], [], [], [], [],
      [1653973, 23, 89, 101], [], [881, 977, 1721477], [], [], [], [], [],
      [5, 386989, 227, 2131], [], [], [], [], [], [11, 29, 1697, 5, 5, 5, 17, 1019], [],
      [], [], [5, 59, 3947, 11, 269, 787], [], [], [], [], [],
      [23, 112559, 5, 129443], [], [], [], [], [], [716917, 53, 61, 887], [],
      [2964869, 370609], [], [], [], [], [], [], [],
      [], [], [41, 42487, 3483937], [], [1879, 1913, 5, 113, 3181], [], [], [],
      [5, 67, 11411, 17, 7027], [], [1970149, 3940301], [] ]
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part201 : Good 201 301 := by
  exact cover_ok 201
    [ [], [], [], [], [], [], [], [],
      [], [], [17, 69073, 11, 426997], [], [], [], [], [],
      [], [], [], [], [], [], [2772391, 5, 1108957], [],
      [], [], [5, 292427, 617, 9479], [], [11, 545863, 375281], [], [], [],
      [6324667, 5, 11, 11, 5227], [], [], [], [], [], [107, 167, 191, 61, 317, 353], [],
      [193, 36263, 23, 152147], [], [], [], [], [], [], [],
      [], [], [11, 11, 1021, 7906627], [], [], [], [], [],
      [5, 1697459, 4243649], [], [], [], [], [], [47, 96763, 5, 5, 363829], [],
      [], [], [], [], [1061, 9173, 2433139], [], [2111, 2357, 9951257], [],
      [], [], [], [], [5, 2125393, 11, 197, 613], [], [], [],
      [11094019, 5547011], [], [708287, 5, 2266519], [], [], [], [], [],
      [], [], [], [], [1823, 6899, 5, 157211], [], [], [],
      [], [], [], [] ]
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part301 : Good 301 401 := by
  exact cover_ok 301
    [ [], [], [], [], [], [], [5, 723361, 1597, 9059], [],
      [], [], [23, 557, 587, 73, 179, 1151], [], [17, 901891, 5, 5, 306643], [], [], [],
      [5, 11, 73, 3967, 67, 103, 577], [], [], [], [], [], [], [],
      [], [], [], [], [], [], [67, 33829, 761, 23827], [],
      [], [], [], [], [5, 5, 5, 29, 5279, 9568189], [], [], [],
      [], [], [], [], [], [], [5, 17, 15361, 131, 159473], [],
      [21254273, 67, 71, 1117], [], [], [], [67, 103, 3187, 5, 173, 12713], [], [], [],
      [], [], [73, 193, 821, 29, 797729], [], [], [], [], [],
      [], [], [5, 911, 2713, 17, 257, 5657], [], [], [], [], [],
      [25947557, 5, 648689], [], [], [], [], [], [13291, 23, 1183477], [],
      [], [], [11, 1276861, 5, 41, 137029], [], [], [], [], [],
      [29431933, 229937], [], [], [], [], [], [], [],
      [5, 6257077, 151, 51797], [], [], [] ]
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part401 : Good 401 501 := by
  exact cover_ok 401
    [ [271, 271, 439, 17, 948253], [], [], [], [], [], [], [],
      [34208963, 11, 461, 3373], [], [], [], [], [], [], [],
      [], [], [73, 125959, 113, 325487], [], [547, 68207, 499, 4673], [], [], [],
      [], [], [], [], [], [], [61, 328127, 11, 233, 15619], [],
      [151, 268817, 5, 1223, 3319], [], [], [], [], [], [131, 161459, 467, 90583], [],
      [], [], [1358411, 5, 419, 20749], [], [], [], [], [],
      [11, 17, 17, 23, 619, 22629713], [], [], [], [], [], [], [],
      [5, 53, 101, 1783, 73, 326863], [], [], [], [48986089, 12246523], [], [73, 339907, 5, 5, 1985057], [],
      [], [], [5, 353, 7213, 6079, 8377], [], [], [], [], [],
      [], [], [], [], [], [], [61, 103, 4373, 54951121], [],
      [], [], [], [], [], [], [5, 5, 67, 17239, 83, 695791], [],
      [], [], [449, 16477, 71, 833597], [], [], [], [], [],
      [], [], [307, 50591, 62125751], [] ]
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part501 : Good 501 601 := by
  exact cover_ok 501
    [ [], [], [71, 448111, 5, 17, 748609], [], [], [], [], [],
      [83, 151, 5261, 16484029], [], [], [], [], [], [], [],
      [], [], [], [], [59, 1198481, 5197, 6803], [], [8940979, 5, 103, 138889], [],
      [], [], [], [], [], [], [], [],
      [], [], [], [], [], [], [], [],
      [23, 3442183, 11, 59, 30497], [], [], [], [], [], [5, 367, 11149, 41, 281, 7103], [],
      [], [], [], [], [], [], [], [],
      [5, 499, 34631, 3449, 6263], [], [], [], [], [], [53, 89, 4729, 5, 5, 11, 23, 14107], [],
      [], [], [], [], [29, 1249, 2543, 46055003], [], [683, 4259, 17, 5475571], [],
      [], [], [], [], [5, 137, 281, 499, 48025009], [], [], [],
      [], [], [], [], [], [], [5, 5, 5, 23, 4397, 101131003], [],
      [], [], [], [], [104263927, 5, 479, 21767], [], [], [],
      [], [], [67, 801947, 107460901], [] ]
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part601 : Good 601 701 := by
  exact cover_ok 601
    [ [41, 61, 43399, 54270451], [], [], [], [], [], [5, 11182427, 11, 67, 151729], [],
      [], [], [], [], [115173197, 5, 5, 287933], [], [], [],
      [5, 1009, 23279, 67, 107, 8191], [], [17, 871973, 61, 1944071], [], [], [], [], [],
      [], [], [], [], [], [], [62809897, 125619797], [],
      [], [], [], [], [], [], [], [],
      [11159, 11801, 65843681], [], [33230963, 5, 26584771], [], [], [], [5, 11, 1231091, 135420013], [],
      [], [], [], [], [17, 8189561, 5, 83, 83869], [], [], [],
      [], [], [101, 271, 1307, 59, 2425349], [], [257, 367, 1531, 523, 34513], [], [], [],
      [], [], [], [], [], [], [], [],
      [1303, 116969, 5, 11, 17, 149, 547], [], [], [], [5, 31028873, 47, 103, 2003], [], [], [],
      [], [], [41, 485689, 5, 89, 271, 1321], [], [], [], [], [],
      [], [], [11, 3749311, 164969687], [], [], [], [], [],
      [], [], [], [] ]
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part701 : Good 701 801 := by
  exact cover_ok 701
    [ [131, 1314779, 23, 23, 23, 3539], [], [], [], [], [], [], [],
      [178200413, 53, 105071], [], [], [], [], [], [], [],
      [], [], [151, 615389, 67, 2773843], [], [], [], [], [],
      [], [], [5, 19212029, 61, 307, 10259], [], [], [], [], [],
      [47, 67, 62533, 5, 9845821], [], [], [], [], [], [50447927, 11, 18344701], [],
      [], [], [29, 3535969, 5, 41017241], [], [], [], [], [],
      [], [], [193, 227, 2417, 67, 3160931], [], [], [], [], [],
      [5, 11, 59, 66841, 103, 263227], [], [], [], [3023, 72893, 11, 1303, 7687], [], [], [],
      [], [], [], [], [643, 353621, 6247, 18199], [], [], [],
      [719, 321203, 5, 721703], [], [], [], [], [], [], [],
      [], [], [], [], [], [], [5, 5, 71, 34327, 243721703], [],
      [], [], [], [], [], [], [], [],
      [5, 61, 73, 11369, 63282697], [], [], [] ]
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part801 : Good 801 901 := by
  exact cover_ok 801
    [ [], [], [], [], [], [], [], [],
      [264737563, 17, 73, 106663], [], [151, 220783, 659, 404713], [], [], [], [], [],
      [], [], [], [], [2963, 93383, 34586729], [], [11, 17, 745243, 5, 29, 1922213], [],
      [], [], [5, 47, 37607, 11, 991, 25943], [], [439, 648887, 71215349], [], [], [],
      [], [], [], [], [], [], [9343, 15803, 23, 12838907], [],
      [], [], [], [], [], [], [], [],
      [], [], [], [], [310325237, 5, 67, 115793], [], [], [],
      [5, 17, 67, 73, 757, 157355699], [], [29, 61, 11197, 316919891], [], [], [], [23, 6986257, 5, 5, 61, 359, 587], [],
      [], [], [], [], [], [], [], [],
      [], [], [], [], [5, 67452613, 17, 4959751], [], [], [],
      [53, 107, 60289, 29, 257, 22937], [], [86058173, 5, 103, 251, 2663], [], [], [], [5, 5, 6978641, 348932053], [],
      [], [], [], [], [], [], [], [],
      [], [], [], [] ]
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem part901 : Good 901 1001 := by
  exact cover_ok 901
    [ [], [], [], [], [], [], [5, 167, 55849, 191, 1953253], [],
      [], [], [11, 2269, 7573, 17, 61, 364541], [], [], [], [], [],
      [], [], [61, 89, 103, 347, 388075781], [], [], [], [], [],
      [], [], [], [], [41, 71, 137713, 200441273], [], [], [],
      [], [], [], [], [5, 5, 113, 145603, 11, 18696749], [], [], [],
      [17837, 23357, 104154703], [], [], [], [], [], [5, 1493, 14221, 3517, 120739], [],
      [], [], [], [], [432761587, 5, 43276159], [], [], [],
      [], [], [], [], [], [], [], [],
      [], [], [5, 61, 233, 3181, 271, 1668323], [], [], [], [103, 555521, 61, 149, 50363], [],
      [], [], [], [], [5, 11, 11, 547, 1409, 23, 10136683], [], [], [],
      [], [], [2753, 86257, 5, 94986209], [], [], [], [], [],
      [], [], [67, 3631501, 593, 820609], [], [], [], [], [],
      [5, 99102697, 29, 73, 14629], [], [], [] ]
    (by decide +kernel)
theorem strip : Good 3 1001 := by
  exact (join (join (join part3 part101) (join part201 (join part301 part401))) (join (join part501 part601) (join part701 (join part801 part901))))

end Strip323250

theorem OMA.solution : OMA.R_oeis_a323250_R1_H2_R2.H3 := by
  intro p q hp hq hp3 hp1 hlt h
  exact Strip323250.strip p hp3 (by omega) hp q hlt (Strip323250.restrict hp hq hp3 hlt h)
