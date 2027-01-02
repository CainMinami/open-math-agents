import OMAReductions.R_oeis_a345755_R1_H1_R1

/-!
# A345755 on the first sixteen binary scales
-- Credit: @djinyus
-- Source: https://oeis.org/A345755

Use z = (n-2^k)/(n+2^k), k = floor(log₂ n). Since 0 ≤ z ≤ 1/3,
five terms of atanh give an enclosure of width 21 millionths for
log₂ n, including the integer rounding. Only integer arithmetic is
needed to find witnesses between the resulting inner endpoints.
-/

namespace PrimeLogWindows
open Real OMA.S_oeis_a345755

def numerator (a b : ℕ) : ℕ :=
  315*a*b^8 + 105*a^3*b^6 + 63*a^5*b^4 + 45*a^7*b^2 + 35*a^9

def estimate (n : ℕ) : ℕ :=
  let k := n.log2
  let a := n - 2^k
  let b := n + 2^k
  1000000*k + 20000000000000*numerator a b / (6931472*315*b^9)

def low (n : ℕ) := n*(estimate n)^2/1000000000000
def high (n : ℕ) := n*(estimate n+21)^2/1000000000000

def checkPrime (p : ℕ) : Bool :=
  if p ≤ 128 then decide p.Prime
  else if p ≤ 16384 then p.gcd (Nat.factorial 128) == 1
  else p ≤ 16777216 && p.gcd (Nat.factorial 4096) == 1

def checkWindow (n : ℕ) : Bool :=
  let h := high n
  (List.range' (h+1) (low (n+1)-h)).any checkPrime

theorem series {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/3) :
    let S := z + z^3/3 + z^5/5 + z^7/7 + z^9/9
    2*S ≤ log ((1+z)/(1-z)) ∧ log ((1+z)/(1-z)) ≤ 2*S+13/1000000 := by
  intro S
  have h : z < 1 := by linarith
  have low := Real.sum_range_le_log_div hz h 5
  have high := Real.log_div_le_sum_range_add hz h 5
  have tail : z^11 / (1-z^2) ≤ 13/2000000 := by
    have t := pow_le_pow_left₀ hz hu 2
    rw [div_le_iff₀ (by linarith : 0 < 1-z^2)]
    linarith [pow_le_pow_left₀ hz hu 11]
  norm_num [Finset.sum_range_succ] at low high
  unfold S
  constructor <;> linarith

theorem scaling {L u : ℝ} (h : u*0.6931472 ≤ 1000000*L)
    (j : 1000000*L ≤ u*0.6931472+13) (top : L ≤ log 2) (pos : 0 ≤ u) :
    u ≤ 1000000*(L/log 2) ∧ 1000000*(L/log 2) ≤ u+20 := by
  have lo := Real.log_two_gt_d9
  have hi := Real.log_two_lt_d9
  have size : u ≤ 1000000 := by linarith
  have p : 0 < log 2 := by linarith
  rw [← mul_div_assoc,le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hi.le pos]
  · linarith [mul_le_mul_of_nonneg_left lo.le pos]

theorem transform {n v : ℕ} (hv : 0 < v) (lo : v ≤ n) (hi : n < 2*v) :
    let a := n-v
    let b := n+v
    let q := (20000000000000*numerator a b : ℕ)
    let d := (6931472*315*b^9 : ℕ)
    (q/d : ℕ) ≤ 1000000*(log ((n:ℝ)/v)/log 2) ∧
      1000000*(log ((n:ℝ)/v)/log 2) ≤ ((q/d : ℕ):ℝ)+21 := by
  intro a b q d
  have hp : 0 < (v:ℝ) := by positivity
  have bp : 0 < (b:ℝ) := by unfold b; positivity
  have av : (a:ℝ) = n - (v:ℝ) := Nat.cast_sub lo
  have bv : (b:ℝ) = n + (v:ℝ) := Nat.cast_add _ _
  let z := (a:ℝ)/b
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : z ≤ 1/3 := by
    have h : (n:ℝ) < 2*v := by exact_mod_cast hi
    unfold z
    rw [div_le_iff₀ bp,av,bv]
    linarith
  have ident : (1+z)/(1-z) = (n:ℝ)/v := by
    rw [div_eq_div_iff (by linarith : 1-z ≠ 0) hp.ne']
    unfold z
    field_simp
    rw [av,bv]
    ring
  obtain ⟨hl,hh⟩ := series hz hu
  rw [ident] at hl hh
  have pd : 0 < d := by unfold d b; positivity
  have dr : 0 < (d:ℝ) := by positivity
  have eq : ((q:ℝ)/d)*0.6931472 =
      1000000*(2*(z+z^3/3+z^5/5+z^7/7+z^9/9)) := by
    unfold q d numerator z
    push_cast
    field_simp
    ring
  have top : log ((n:ℝ)/v) ≤ log 2 := by
    have hn : 0 < n := by omega
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hp]
    exact_mod_cast hi.le
  obtain ⟨lb,ub⟩ := scaling (u := (q:ℝ)/d) (by linarith) (by linarith) top (by positivity)
  have down : ((q/d : ℕ):ℝ) ≤ (q:ℝ)/d := by
    rw [le_div_iff₀ dr]
    exact_mod_cast Nat.div_mul_le_self q d
  have up : (q:ℝ)/d < ((q/d : ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ dr]
    exact_mod_cast Nat.lt_mul_div_succ q pd |>.trans_le (le_of_eq (mul_comm _ _))
  constructor <;> linarith

theorem encloses {n : ℕ} (hn : 0 < n) :
    (estimate n : ℝ) ≤ 1000000*(log n/log 2) ∧
    1000000*(log n/log 2) ≤ (estimate n : ℝ)+21 := by
  let k := n.log2
  have lo : 2^k ≤ n := by
    unfold k
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self _ hn.ne'
  have hi : n < 2*2^k := by
    unfold k
    rw [Nat.log2_eq_log_two,mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have p := Real.log_two_gt_d9
  obtain ⟨hl,hu⟩ := transform (by positivity) lo hi
  have l : log ((n:ℝ)/(↑(2^k : ℕ))) / log 2 = log n/log 2 - k := by
    rw [Real.log_div (by positivity) (by positivity),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    field_simp [show log 2 ≠ 0 by linarith]
  rw [l] at hl hu
  unfold estimate
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  unfold k at hl hu
  constructor <;> linarith

theorem inner {n : ℕ} (hn : 0 < n) :
    (low n : ℝ) ≤ boundary n 2 ∧ boundary n 2 < (high n : ℝ)+1 := by
  obtain ⟨hl,hu⟩ := encloses hn
  have d : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have z : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have dn : (low n : ℝ)*1000000000000 ≤ n*(estimate n : ℝ)^2 := by
    exact_mod_cast Nat.div_mul_le_self (n*(estimate n)^2) 1000000000000
  have up : (n:ℝ)*((estimate n:ℝ)+21)^2 < 1000000000000*((high n:ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (n*(estimate n+21)^2)
      (by decide : 0 < 1000000000000)
  unfold boundary
  rw [Real.rpow_two]
  have ll := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) (Nat.cast_nonneg (α := ℝ) n)
  have uu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (Nat.cast_nonneg (α := ℝ) n)
  constructor <;> linarith

theorem prime_by_gcd {m k : ℕ} (hm : 1 < m) (hu : m ≤ k^2)
    (hg : m.gcd (Nat.factorial k) = 1) : m.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  have hb : m.minFac ≤ k := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge (hs.trans hu)
  exact Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime hm.ne').one_lt
    (Nat.minFac_dvd m) (Nat.dvd_factorial (Nat.minFac_pos m) hb)
    (Nat.coprime_iff_gcd_eq_one.mpr hg)

theorem check_prime {p : ℕ} (h : checkPrime p = true) : p.Prime := by
  unfold checkPrime at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · exact prime_by_gcd (k := 128) (by omega) (by omega) (beq_iff_eq.mp h)
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact prime_by_gcd (k := 4096) (by omega) (by omega) h.2

theorem sound {n : ℕ} (hn : 0 < n) (h : checkWindow n = true) : HasPrime n 2 := by
  obtain ⟨p,hp,hc⟩ := List.any_eq_true.mp h
  rw [List.mem_range'] at hp
  obtain ⟨i,hi,e⟩ := hp
  simp only [one_mul] at e
  have upper : (p:ℝ) ≤ low (n+1) := by exact_mod_cast (show p ≤ low (n+1) by omega)
  have lower : (high n:ℝ)+1 ≤ p := by exact_mod_cast (show high n+1 ≤ p by omega)
  exact ⟨p,check_prime hc,(inner hn).2.trans_le lower,upper.trans (inner (by omega)).1⟩

theorem glue {a b c : ℕ} (h : (List.range' a b).all checkWindow = true)
    (j : (List.range' (a+b) c).all checkWindow = true) :
    (List.range' a (b+c)).all checkWindow = true := by
  rw [← List.range'_append_1,List.all_append,h,j]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block1 : (List.range' 1 1023).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block1024 : (List.range' 1024 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block2048 : (List.range' 2048 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block3072 : (List.range' 3072 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block4096 : (List.range' 4096 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block5120 : (List.range' 5120 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block6144 : (List.range' 6144 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block7168 : (List.range' 7168 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block8192 : (List.range' 8192 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block9216 : (List.range' 9216 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block10240 : (List.range' 10240 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block11264 : (List.range' 11264 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block12288 : (List.range' 12288 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block13312 : (List.range' 13312 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block14336 : (List.range' 14336 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block15360 : (List.range' 15360 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block16384 : (List.range' 16384 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block17408 : (List.range' 17408 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block18432 : (List.range' 18432 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block19456 : (List.range' 19456 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block20480 : (List.range' 20480 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block21504 : (List.range' 21504 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block22528 : (List.range' 22528 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block23552 : (List.range' 23552 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block24576 : (List.range' 24576 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block25600 : (List.range' 25600 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block26624 : (List.range' 26624 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block27648 : (List.range' 27648 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block28672 : (List.range' 28672 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block29696 : (List.range' 29696 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block30720 : (List.range' 30720 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block31744 : (List.range' 31744 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block32768 : (List.range' 32768 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block33792 : (List.range' 33792 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block34816 : (List.range' 34816 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block35840 : (List.range' 35840 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block36864 : (List.range' 36864 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block37888 : (List.range' 37888 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block38912 : (List.range' 38912 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block39936 : (List.range' 39936 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block40960 : (List.range' 40960 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block41984 : (List.range' 41984 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block43008 : (List.range' 43008 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block44032 : (List.range' 44032 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block45056 : (List.range' 45056 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block46080 : (List.range' 46080 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block47104 : (List.range' 47104 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block48128 : (List.range' 48128 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block49152 : (List.range' 49152 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block50176 : (List.range' 50176 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block51200 : (List.range' 51200 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block52224 : (List.range' 52224 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block53248 : (List.range' 53248 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block54272 : (List.range' 54272 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block55296 : (List.range' 55296 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block56320 : (List.range' 56320 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block57344 : (List.range' 57344 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block58368 : (List.range' 58368 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block59392 : (List.range' 59392 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block60416 : (List.range' 60416 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block61440 : (List.range' 61440 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block62464 : (List.range' 62464 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block63488 : (List.range' 63488 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem block64512 : (List.range' 64512 1024).all checkWindow = true := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem table : (List.range' 1 65535).all checkWindow = true :=
  (@glue 1 32767 32768 (@glue 1 16383 16384 (@glue 1 8191 8192 (@glue 1 4095 4096 (@glue 1 2047 2048 (@glue 1 1023 1024 block1 block1024)
      (@glue 2048 1024 1024 block2048 block3072))
      (@glue 4096 2048 2048 (@glue 4096 1024 1024 block4096 block5120)
      (@glue 6144 1024 1024 block6144 block7168)))
      (@glue 8192 4096 4096 (@glue 8192 2048 2048 (@glue 8192 1024 1024 block8192 block9216)
      (@glue 10240 1024 1024 block10240 block11264))
      (@glue 12288 2048 2048 (@glue 12288 1024 1024 block12288 block13312)
      (@glue 14336 1024 1024 block14336 block15360))))
      (@glue 16384 8192 8192 (@glue 16384 4096 4096 (@glue 16384 2048 2048 (@glue 16384 1024 1024 block16384 block17408)
      (@glue 18432 1024 1024 block18432 block19456))
      (@glue 20480 2048 2048 (@glue 20480 1024 1024 block20480 block21504)
      (@glue 22528 1024 1024 block22528 block23552)))
      (@glue 24576 4096 4096 (@glue 24576 2048 2048 (@glue 24576 1024 1024 block24576 block25600)
      (@glue 26624 1024 1024 block26624 block27648))
      (@glue 28672 2048 2048 (@glue 28672 1024 1024 block28672 block29696)
      (@glue 30720 1024 1024 block30720 block31744)))))
      (@glue 32768 16384 16384 (@glue 32768 8192 8192 (@glue 32768 4096 4096 (@glue 32768 2048 2048 (@glue 32768 1024 1024 block32768 block33792)
      (@glue 34816 1024 1024 block34816 block35840))
      (@glue 36864 2048 2048 (@glue 36864 1024 1024 block36864 block37888)
      (@glue 38912 1024 1024 block38912 block39936)))
      (@glue 40960 4096 4096 (@glue 40960 2048 2048 (@glue 40960 1024 1024 block40960 block41984)
      (@glue 43008 1024 1024 block43008 block44032))
      (@glue 45056 2048 2048 (@glue 45056 1024 1024 block45056 block46080)
      (@glue 47104 1024 1024 block47104 block48128))))
      (@glue 49152 8192 8192 (@glue 49152 4096 4096 (@glue 49152 2048 2048 (@glue 49152 1024 1024 block49152 block50176)
      (@glue 51200 1024 1024 block51200 block52224))
      (@glue 53248 2048 2048 (@glue 53248 1024 1024 block53248 block54272)
      (@glue 55296 1024 1024 block55296 block56320)))
      (@glue 57344 4096 4096 (@glue 57344 2048 2048 (@glue 57344 1024 1024 block57344 block58368)
      (@glue 59392 1024 1024 block59392 block60416))
      (@glue 61440 2048 2048 (@glue 61440 1024 1024 block61440 block62464)
      (@glue 63488 1024 1024 block63488 block64512))))))

end PrimeLogWindows

theorem OMA.solution : OMA.R_oeis_a345755_R1_H1_R1.H1 := by
  intro n hn hu
  apply PrimeLogWindows.sound hn
  apply List.all_eq_true.mp PrimeLogWindows.table
  rw [List.mem_range']
  exact ⟨n-1,by omega,by simp only [one_mul]; omega⟩
