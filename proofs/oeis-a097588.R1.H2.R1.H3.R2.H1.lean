import OMAReductions.R_oeis_a097588_R1_H2_R1_H3_R2
import Mathlib

open Finset

private def advanceD (a k : ℕ) : ℕ → ℕ
  | 0 => a
  | t+1 =>
    let m := advanceD a k t
    let r := k+t+1
    if Nat.gcd r m = 1 then m*r else m

private def bulkD : ℕ → ℕ
  | 0 => 1
  | t+1 => advanceD (bulkD t) (1+1000*t) 1000

private def cutoffD := bulkD 35

private def poolD (p : ℕ) := if p ≤ 4000 then
    [4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519]
  else
    [10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601]

private def keptD (p m : ℕ) : List ℕ :=
  (poolD p).filter (fun q => decide (Nat.gcd (m-q) cutoffD = 1))

private def checkD (n a : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 =>
    let p := n+1
    if Nat.gcd p a = 1 then
      decide (34 ≤ (keptD p (a*p)).length) && checkD p (a*p) t
    else checkD p a t

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem certD :
    ∀ i : Fin 9, checkD (1+1000*(i.val+1)) (bulkD (i.val+1)) 1000 = true := by
  decide +kernel

private theorem nextD (n : ℕ) (hn : 0 < n) :
    Nat.gcd (n+1) (primorial n) = 1 ↔ (n+1).Prime := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hc
    by_contra hnp
    let r := (n+1).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hd : r ∣ n+1 := Nat.minFac_dvd _
    have hsq : r^2 ≤ n+1 := Nat.minFac_sq_le_self (by omega) hnp
    have hr2 := hr.two_le
    have hrn : r ≤ n := by nlinarith
    exact hr.ne_one ((Nat.Coprime.of_dvd_left hd hc).eq_one_of_dvd (hr.dvd_primorial_iff.mpr hrn))
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_succ_le_self _)
      (hp.dvd_primorial_iff.mp h))

private theorem stepD (n : ℕ) : primorial (n+1) =
    if (n+1).Prime then primorial n*(n+1) else primorial n := by
  unfold primorial
  simp only [prod_filter,range_add_one]
  rw [prod_insert (by simp)]
  split_ifs <;> simp_all [mul_comm]

private theorem advanceEqD (k l : ℕ) (hk : 0 < k) :
    advanceD (primorial k) k l = primorial (k+l) := by
  induction l with
  | zero => rfl
  | succ i ih =>
    rw [advanceD,ih,← Nat.add_assoc,stepD (k+i)]
    simp only [nextD (k+i) (by omega)]

private theorem bulkEqD (t : ℕ) : bulkD t = primorial (1+1000*t) := by
  induction t with
  | zero => exact primorial_one.symm
  | succ i ih =>
    rw [bulkD,ih,advanceEqD _ _ (by omega)]
    exact congrArg primorial (by omega)

private theorem readD (n l : ℕ) (hn : 0 < n)
    (h : checkD n (primorial n) l = true) (p : ℕ)
    (hp : p.Prime) (hlo : n < p) (hhi : p ≤ n+l) :
    34 ≤ (keptD p (primorial p)).length := by
  induction l generalizing n with
  | zero => omega
  | succ l ih =>
    rw [checkD] at h
    by_cases he : (n+1).Prime
    · rw [if_pos ((nextD n hn).mpr he),Bool.and_eq_true,decide_eq_true_eq] at h
      have hrec : primorial (n+1) = primorial n*(n+1) := by rw [stepD,if_pos he]
      by_cases heq : p = n+1
      · rw [heq,hrec]
        exact h.1
      exact ih (n+1) (by omega) (by rw [hrec]; exact h.2) (by omega) (by omega)
    · rw [if_neg (mt (nextD n hn).mp he)] at h
      have hrec : primorial (n+1) = primorial n := by rw [stepD,if_neg he]
      have hne : p ≠ n+1 := fun hh => he (hh ▸ hp)
      exact ih (n+1) (by omega) (by rw [hrec]; exact h) (by omega) (by omega)

private theorem fromGcdD (q : ℕ) (hq : 4000 < q) (hhi : q < 11000)
    (hg : Nat.gcd q (advanceD 1 1 106) = 1) : q.Prime := by
  have hc : q.Coprime (primorial 107) := by
    have ha : advanceD 1 1 106 = primorial 107 := by
      simpa only [primorial_one] using (advanceEqD 1 106 (by decide))
    rw [ha] at hg
    exact Nat.coprime_iff_gcd_eq_one.mpr hg
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (show 0 < q by omega) hn
  have hr : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hb : q.minFac ≤ 107 := by nlinarith
  exact hr.ne_one ((Nat.Coprime.of_dvd_left (Nat.minFac_dvd q) hc).eq_one_of_dvd
    (hr.dvd_primorial_iff.mpr hb))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem poolSpecD (p : ℕ) (hp : 1000 < p) (hhi : p ≤ 10000) :
    (poolD p).Nodup ∧ ∀ q ∈ poolD p, p < q ∧ q < 8*p ∧ q.Prime := by
  unfold poolD
  split_ifs
  · have h : ∀ q ∈ ([4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519] : List ℕ),
        4000 < q ∧ q < 8000 ∧ Nat.gcd q (advanceD 1 1 106) = 1 := by decide +kernel
    refine ⟨by decide +kernel,?_⟩
    intro q hq
    obtain ⟨h1,h2,h3⟩ := h q hq
    exact ⟨by omega,by omega,fromGcdD q (by omega) (by omega) h3⟩
  · have h : ∀ q ∈ ([10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601] : List ℕ),
        10000 < q ∧ q < 11000 ∧ Nat.gcd q (advanceD 1 1 106) = 1 := by decide +kernel
    refine ⟨by decide +kernel,?_⟩
    intro q hq
    obtain ⟨h1,h2,h3⟩ := h q hq
    exact ⟨by omega,by omega,fromGcdD q (by omega) (by omega) h3⟩

set_option maxRecDepth 4000 in
private theorem survivorsD (p : ℕ) (hp : p.Prime) (hlo : 1000 < p) (hhi : p ≤ 10000) :
    34 ≤ ((Ico (p+1) (8*p)).filter (fun q =>
      q.Prime ∧ (primorial p-q).Coprime (primorial 35001))).card := by
  have h1001 : p ≠ 1001 := by
    intro he
    rw [he] at hp
    have hd := (Nat.dvd_prime hp).mp (by decide : 7 ∣ 1001)
    omega
  let i : Fin 9 := ⟨(p-1002)/1000,by omega⟩
  have ha : 0 < 1+1000*(i.val+1) := Nat.add_pos_left (by decide) _
  have hl : 1+1000*(i.val+1) < p := by dsimp only [i]; omega
  have hu : p ≤ 1+1000*(i.val+1)+1000 := by dsimp only [i]; omega
  have h := certD i
  rw [bulkEqD] at h
  have hsize := readD _ _ ha h p hp hl hu
  obtain ⟨hnod,hrange⟩ := poolSpecD p hlo hhi
  have hnd : (keptD p (primorial p)).Nodup := hnod.filter _
  rw [← List.toFinset_card_of_nodup hnd] at hsize
  refine hsize.trans (card_le_card ?_)
  intro q hq
  obtain ⟨hm,hg⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
  obtain ⟨h1,h2,h3⟩ := hrange q hm
  have hcut : cutoffD = primorial 35001 := bulkEqD 35
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,h2⟩,h3,?_⟩
  rw [← hcut]
  exact Nat.coprime_iff_gcd_eq_one.mpr (of_decide_eq_true hg)

theorem OMA.solution : OMA.R_oeis_a097588_R1_H2_R1_H3_R2.H1 := survivorsD
