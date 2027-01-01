import OMAStatements.S_oeis_a147638_c2

open OMA.S_oeis_a147638_c2
namespace Records

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def calcRad : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n =>
    if n ≤ 1 then 1 else
    let p := n.minFac
    let m := n / p
    (if m % p = 0 then 1 else p) * calcRad f m

def primes : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]

-- x 是已选素因子的乘积，r = rad x。每步可再次选 p，也可跳到下一个素数。
-- 两个剪枝条件分别利用 x 和 rad x 在整除关系下的单调性。
def scan (c l t : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | _+1, [], x, r => decide (t ≤ r * calcRad 20 (c-x))
  | f+1, p::ps, x, r =>
    let y := x*p
    let s := if x % p = 0 then r else p*r
    (decide (c ≤ y) || decide (l < s) || scan c l t f (p::ps) y s) &&
      scan c l t f ps x r

theorem rad_one : rad 1 = 1 := by simp [rad]

theorem rad_pos {n : ℕ} : 0 < rad n :=
  Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

theorem rad_mono {m n : ℕ} (hd : m ∣ n) (hn : n ≠ 0) : rad m ≤ rad n :=
  Nat.le_of_dvd rad_pos (Finset.prod_dvd_prod_of_subset _ _ (fun i => i)
    (Nat.primeFactors_mono hd hn))

theorem rad_step {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    rad (n*p) = if n % p = 0 then rad n else p * rad n := by
  unfold rad
  rw [Nat.primeFactors_mul hn.ne' hp.ne_zero, hp.primeFactors, Finset.union_comm,
    Finset.singleton_union]
  split
  · next h => rw [Finset.insert_eq_of_mem (Nat.mem_primeFactors.mpr
      ⟨hp, Nat.dvd_of_mod_eq_zero h, hn.ne'⟩)]
  · next h =>
      apply Finset.prod_insert
      exact fun he => h (Nat.mod_eq_zero_of_dvd (Nat.mem_primeFactors.mp he).2.1)

theorem calc_eq (f n : ℕ) (hn : 0 < n) (hb : n < 2^f) : calcRad f n = rad n := by
  induction f generalizing n with
  | zero => simp at hb; omega
  | succ f ih =>
    rw [calcRad]
    split
    · have : n = 1 := by omega
      rw [this, rad_one]
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have he := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd hn (Nat.minFac_dvd n)) hp.pos
      have hl := Nat.mul_le_mul_right (n / n.minFac) hp.two_le
      rw [he] at hl
      rw [pow_succ] at hb
      have hs := rad_step hp hm
      rw [Nat.mul_comm, he] at hs
      dsimp only
      rw [ih _ hm (by omega), hs]
      split <;> simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem scan_sound (c l t f : ℕ) (ps : List ℕ) (x n : ℕ)
    (hc : c ≤ 2^20) (hx : 0 < x) (hn : 0 < n) (hb : x*n < c)
    (hf : n * 2^ps.length < 2^f)
    (hr : rad (x*n) ≤ l)
    (hp : ∀ p ∈ ps, Nat.Prime p)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ ps)
    (ok : scan c l t f ps x (rad x) = true) :
    t ≤ rad (x*n) * rad (c-x*n) := by
  induction f generalizing ps x n with
  | zero => simp [scan] at ok
  | succ f ih =>
    cases ps with
    | nil =>
      have he : n = 1 := by
        by_contra h
        simpa using hs _ (Nat.minFac_prime h) (Nat.minFac_dvd n)
      subst n
      simp only [mul_one] at hb ⊢
      rw [scan, decide_eq_true_eq, calc_eq _ _ (by omega) (by omega)] at ok
      exact ok
    | cons p ps =>
      have pp := hp p (by simp)
      have ppos := pp.pos
      rw [List.length_cons, pow_succ, pow_succ, ← mul_assoc] at hf
      rw [scan, Bool.and_eq_true] at ok
      by_cases hd : p ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have hm : 0 < m := Nat.pos_of_mul_pos_left hn
        rw [← mul_assoc] at hb hr ⊢
        have hy := rad_mono (dvd_mul_right (x*p) m) (by positivity)
        have hle := hy.trans hr
        have hxc : x*p < c := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hm) hb
        have ho := ok.1
        rw [← rad_step pp hx] at ho
        simp only [not_le.mpr hxc, not_lt.mpr hle, decide_false, Bool.false_or] at ho
        apply ih (p::ps) (x*p) m (by positivity) hm hb _ hr hp _ ho
        · rw [List.length_cons, pow_succ, ← mul_assoc]
          have hw := Nat.mul_le_mul_right (2^ps.length) (Nat.mul_le_mul_right m pp.two_le)
          rw [Nat.mul_assoc] at hw
          omega
        · exact fun q hq h => hs q hq (dvd_mul_of_dvd_right h p)
      · apply ih ps x n hx hn hb (by omega) hr (fun q h => hp q (by simp [h])) _ ok.2
        intro q hq h
        exact (List.mem_cons.mp (hs q hq h)).resolve_left (by rintro rfl; contradiction)

theorem primes_ok : ∀ p ∈ primes, Nat.Prime p := by
  unfold primes
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem covered : ∀ p : Fin 84, Nat.Prime p.val → p.val ≠ 2 → p.val ∈ primes := by
  decide +kernel

theorem small_side {c l t n : ℕ} (hc : c ≤ 2^20) (hl : l ≤ 83)
    (hn : 0 < n) (hb : n < c) (hodd : ¬ 2 ∣ n) (hr : rad n ≤ l)
    (ok : scan c l t 45 primes 1 1 = true) : t ≤ rad n * rad (c-n) := by
  have hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ primes := by
    intro p hp hd
    have h := rad_mono hd hn.ne'
    have he : rad p = p := by simp [rad, hp.primeFactors]
    rw [he] at h
    exact covered ⟨p, by omega⟩ hp (by rintro rfl; contradiction)
  have hf : n * 2^primes.length < 2^45 := by
    change n * 4194304 < 35184372088832
    omega
  simpa using scan_sound c l t 45 primes 1 n hc (by decide) hn (by simpa)
    hf (by simpa) primes_ok hs (by rwa [rad_one])

-- 若两侧的根基都大于 l，乘积已达下界。否则枚举较小的一侧即可。
theorem prod_bound {c l t a b : ℕ} (hc : c ≤ 2^20) (hl : l ≤ 83)
    (ht : t ≤ (l+1)*(l+1)) (hv : valid a b c) (he : 2 ∣ c)
    (ok : scan c l t 45 primes 1 1 = true) : t ≤ rad a * rad b := by
  obtain ⟨ha,hab,hab',hcop⟩ := hv
  have hca : Nat.Coprime a c := hab ▸ Nat.coprime_self_add_right.mpr hcop
  have hcb : Nat.Coprime b c := hab ▸ Nat.coprime_add_self_right.mpr hcop.symm
  have oddA := Nat.prime_two.coprime_iff_not_dvd.mp (hca.symm.of_dvd_left he)
  have oddB := Nat.prime_two.coprime_iff_not_dvd.mp (hcb.symm.of_dvd_left he)
  by_cases ra : rad a ≤ l
  · have h := small_side hc hl ha (by omega) oddA ra ok
    rwa [show c-a=b by omega] at h
  by_cases rb : rad b ≤ l
  · have h := small_side hc hl (show 0 < b by omega) (by omega) oddB rb ok
    rwa [show c-b=a by omega, mul_comm] at h
  exact ht.trans (Nat.mul_le_mul (by omega) (by omega))

theorem rad_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    rad (a*b) = rad a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union h.disjoint_primeFactors]

theorem exp_ge {a b k : ℕ} (h : valid a b (2^k)) : 2 ≤ k := by
  obtain ⟨ha,hab,hab',_⟩ := h
  by_contra! hk
  interval_cases k <;> norm_num at hab <;> omega

theorem rad_abc {a b k : ℕ} (h : valid a b (2^k)) :
    rad (a*b*2^k) = 2 * (rad a * rad b) := by
  have hk := exp_ge h
  obtain ⟨ha,hab,hab',hcop⟩ := h
  have hca : Nat.Coprime a (2^k) := hab ▸ Nat.coprime_self_add_right.mpr hcop
  have hcb : Nat.Coprime b (2^k) := hab ▸ Nat.coprime_add_self_right.mpr hcop.symm
  have hb : 0 < b := by omega
  rw [rad_mul (by positivity) (by positivity) (hca.mul_left hcb), rad_mul ha hb hcop,
    mul_comm (rad a * rad b)]
  have hr : rad (2^k) = 2 := by
    simp [rad, Nat.primeFactors_pow 2 (show k ≠ 0 by omega), Nat.prime_two.primeFactors]
  rw [hr]

-- 每个指数对应 (rad a * rad b 的下界, 较小一侧的枚举上限)。
def bounds : ℕ → ℕ × ℕ
  | 2 => (3, 1)
  | 3 => (7, 2)
  | 4 => (15, 3)
  | 5 => (15, 3)
  | 6 => (21, 4)
  | 7 => (15, 3)
  | 8 => (25, 4)
  | 9 => (40, 6)
  | 10 => (65, 8)
  | 11 => (105, 10)
  | 12 => (171, 13)
  | 13 => (277, 16)
  | 14 => (451, 21)
  | 15 => (732, 27)
  | 16 => (1190, 34)
  | 17 => (1934, 43)
  | 18 => (3143, 56)
  | 19 => (5109, 71)
  | 20 => (7035, 83)
  | _ => (0, 0)

def checked (k : ℕ) : Bool :=
  scan (2^k) (bounds k).2 (bounds k).1 45 primes 1 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lower (checks : ∀ k : ℕ, 2 ≤ k → k ≤ 20 → checked k = true)
    {a b k : ℕ} (h : valid a b (2^k)) (hk : k ≤ 20) :
    2 * (bounds k).1 ≤ rad (a*b*2^k) := by
  have hk' := exp_ge h
  rw [rad_abc h]
  apply Nat.mul_le_mul_left
  exact prod_bound (Nat.pow_le_pow_right (by decide) hk)
    (show (bounds k).2 ≤ 83 by interval_cases k <;> decide)
    (by interval_cases k <;> decide) h (dvd_pow_self _ (by omega)) (checks k hk' hk)

theorem log_pos {a b k : ℕ} (hv : valid a b (2^k)) :
    0 < Real.log (rad (a*b*2^k) : ℝ) := by
  apply Real.log_pos
  rw [rad_abc hv]
  have hp := Nat.mul_pos (rad_pos (n:=a)) (rad_pos (n:=b))
  exact_mod_cast (show 1 < 2 * (rad a * rad b) by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem earlier {a b x y k j : ℕ} (hv : valid a b (2^j)) (hw : valid x y (2^k))
    (h : rad (a*b*2^j)^k < rad (x*y*2^k)^j) :
    quality x y (2^k) < quality a b (2^j) := by
  have hp := rad_pos (n:=a*b*2^j)
  have hlog := Real.log_lt_log (x := (rad (a*b*2^j) : ℝ)^k)
    (y := (rad (x*y*2^k) : ℝ)^j) (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at hlog
  change Real.log (↑(2^k : ℕ) : ℝ) / Real.log (rad (x*y*2^k) : ℝ) <
    Real.log (↑(2^j : ℕ) : ℝ) / Real.log (rad (a*b*2^j) : ℝ)
  rw [div_lt_div_iff₀ (log_pos hw) (log_pos hv)]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  convert mul_lt_mul_of_pos_left hlog (Real.log_pos (by norm_num : (1:ℝ) < 2)) using 1 <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem record (checks : ∀ k : ℕ, 2 ≤ k → k ≤ 20 → checked k = true)
    (a b j : ℕ) (hj : j ≤ 20) (hv : valid a b (2^j))
    (hr : calcRad 20 a * calcRad 20 b = (bounds j).1)
    (hs : ∀ k : Fin j, 2 ≤ k.val →
      (2 * (bounds j).1)^k.val < (2 * (bounds k.val).1)^j) :
    IsRecord a b (2^j) := by
  have h0 := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have ha := hv.1
  have hab := hv.2.1
  have hb := hv.2.2.1
  rw [calc_eq 20 a ha (by omega), calc_eq 20 b (by omega) (by omega)] at hr
  have he := rad_abc hv
  rw [hr] at he
  refine ⟨hv, ⟨j, rfl⟩, ?_, ?_⟩
  · intro x y hw
    have hle := lower checks hw hj
    rw [← he] at hle
    have hlog := Real.log_le_log (show 0 < (rad (a*b*2^j) : ℝ) by
      exact_mod_cast (rad_pos (n:=a*b*2^j))) (Nat.cast_le.mpr hle)
    exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ 2^j by exact Nat.one_le_pow _ _ (by decide)))) (log_pos hv) hlog
  · intro x y k hk hw
    have hkj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk
    apply earlier hv hw
    rw [he]
    exact (hs ⟨k,hkj⟩ (exp_ge hw)).trans_le
      (Nat.pow_le_pow_left (lower checks hw (by omega)) j)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem finish (checks : ∀ k : ℕ, 2 ≤ k → k ≤ 20 → checked k = true) :
    type_of% @OMA.S_oeis_a147638_c2.main := by
  intro i
  fin_cases i
  · exact record checks 1 3 2 (by decide) (by unfold valid; decide)
      (by decide +kernel) (by decide +kernel)
  · exact record checks 1 7 3 (by decide) (by unfold valid; decide)
      (by decide +kernel) (by decide +kernel)
  · exact record checks 1 15 4 (by decide) (by unfold valid; decide)
      (by decide +kernel) (by decide +kernel)
  · exact record checks 5 27 5 (by decide) (by unfold valid; decide)
      (by decide +kernel) (by decide +kernel)
  · exact record checks 1 63 6 (by decide) (by unfold valid; decide)
      (by decide +kernel) (by decide +kernel)
  · exact record checks 3 125 7 (by decide) (by unfold valid; decide)
      (by decide +kernel) (by decide +kernel)
  · exact record checks 1701 1046875 20 (by decide) (by unfold valid; decide)
      (by decide +kernel) (by decide +kernel)

theorem check2 : checked 2 = true := by decide +kernel
theorem check3 : checked 3 = true := by decide +kernel
theorem check4 : checked 4 = true := by decide +kernel
theorem check5 : checked 5 = true := by decide +kernel
theorem check6 : checked 6 = true := by decide +kernel
theorem check7 : checked 7 = true := by decide +kernel
theorem check8 : checked 8 = true := by decide +kernel
theorem check9 : checked 9 = true := by decide +kernel
theorem check10 : checked 10 = true := by decide +kernel
theorem check11 : checked 11 = true := by decide +kernel
theorem check12 : checked 12 = true := by decide +kernel
theorem check13 : checked 13 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem check14 : checked 14 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem check15 : checked 15 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem check16 : checked 16 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem check17 : checked 17 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem check18 : checked 18 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem check19 : checked 19 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem check20 : checked 20 = true := by decide +kernel

theorem all_checked : ∀ k : ℕ, 2 ≤ k → k ≤ 20 → checked k = true := by
  intro k hk hl
  interval_cases k
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20

end Records

theorem OMA.solution : type_of% @OMA.S_oeis_a147638_c2.main :=
  Records.finish Records.all_checked
