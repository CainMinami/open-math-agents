import OMAReductions.R_oeis_a352991_R1_H2_R1_H3_R3_H2_R1_H1_R1

-- Parts of this file are adapted from the merged proof of oeis-a352991.R1.H2.R1.H3.R3.H2.R1.H2.R1.H1
-- by @BAIPIAOKER: https://github.com/lefttosolve2/open-math-agents/commit/683ed91c4f33a81bd019515218375ed109e73ad0

-- Step oeis-a352991.R1.H2.R1.H3.R3.H2.R1.H1.R1.H1 (m <= 150)
/-!
Keep exact decimal prefixes and scales to compute each rotation.
If v = b^p, then gcd(v, 1000#) divides b by squarefreeness.
A nontrivial gcd gives a high power divisibility test. When it equals one,
the base exceeds 1000, bounding p below 114 for m <= 150 (v < 10^342).
For each possible prime p use a short list of primes q = p t + 1.
A nonzero p-th power modulo q must have t-th power one.
-/

open OMA.S_oeis_a352991 (concat)
open OMA.R_oeis_a352991_R1 (concat_snoc range'_snoc)
open OMA.R_oeis_a352991_R1_H2_R1 (concat_append)

namespace PrimeRotation

private def radix (n : ℕ) : ℕ :=
  if n < 10 then 10 else if n < 100 then 100 else if n < 1000 then 1000 else 10000

private def value : ℕ → ℕ
  | 0 => 0
  | n+1 => n+1 + radix (n+1) * value n

private def scale : ℕ → ℕ
  | 0 => 1
  | n+1 => radix (n+1) * scale n

private def cut (m r : ℕ) : ℕ :=
  scale r * value m + value r - scale m * value r

private def wheel : ℕ :=
  19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

private def tests : List (ℕ × List ℕ) :=
  [(7, [4, 6, 10, 16, 18]),
   (11, [2, 6, 8, 18]),
   (13, [4, 6, 10, 12]),
   (17, [6, 8, 14]),
   (19, [10, 12, 22, 24]),
   (23, [2, 6, 12]),
   (29, [2, 8, 12]),
   (31, [10, 12, 22]),
   (37, [4, 6, 16]),
   (41, [2, 18, 20]),
   (43, [4, 10, 22, 24]),
   (47, [6, 14, 20]),
   (53, [2, 14, 20]),
   (59, [12, 14, 18]),
   (61, [6, 12, 16]),
   (67, [4, 24]),
   (71, [8, 12, 18]),
   (73, [4, 6]),
   (79, [4, 18]),
   (83, [2, 6, 12]),
   (89, [2, 12, 24]),
   (97, [4, 10, 16]),
   (101, [6, 8, 12]),
   (103, [6, 10]),
   (107, [6, 8]),
   (109, [10, 22, 24]),
   (113, [2, 14])]

private def witness (v p t : ℕ) : Bool :=
  let q := p * t + 1
  let z := v % q
  z != 0 && z ^ t % q != 1

private def reject (v : ℕ) : Bool :=
  let d := v.gcd wheel
  v % d ^ 7 != 0 ||
    ((if d == 1 then decide (1 < v ∧ v < 1000 ^ 114) else v % d ^ 31 != 0) &&
      tests.all fun test => test.2.any (witness v test.1))

private def omitCut (r : ℕ) : Bool :=
  (decide (10 ≤ r) && (r % 4 == 2 || (r % 25 != 0 && r % 5 == 0))) ||
  (decide (100 ≤ r) && ((r % 8 != 0 && r % 2 != 1) || (r % 125 != 0 && r % 5 == 0))) ||
  (r != 0 && decide (r < 10) && !decide (r ∈ ([1, 2, 3, 6, 7, 9] : List ℕ)))

private def row (m : ℕ) : Bool :=
  !decide (m % 9 ∈ ([0, 1, 4, 7, 8] : List ℕ)) ||
    (List.range m).all fun r => omitCut r || reject (cut m r)

private def simple (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 160).all fun i =>
    decide (n ≤ i + 2) || n % (i + 2) != 0

private theorem simple_iff (n : ℕ) (h : n < 160 ^ 2) : simple n = true ↔ n.Prime := by
  simp only [simple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨hn, test⟩
    by_contra bad
    have sq := Nat.minFac_sq_le_self (show 0 < n by omega) bad
    have lo := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    have hi : n.minFac < 160 := by nlinarith
    have lt : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).mp bad
    have u := test (n.minFac - 2) (by omega)
    rw [Nat.sub_add_cancel lo] at u
    exact u.elim (not_le.mpr lt) (fun no => no (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)))
  · intro hn
    refine ⟨hn.two_le, fun i _ => ?_⟩
    rcases le_or_gt n (i+2) with hle | hlt
    · exact Or.inl hle
    · exact Or.inr fun hzero =>
        (Nat.prime_def_lt'.mp hn).2 _ (by omega) hlt (Nat.dvd_of_mod_eq_zero hzero)

private def product : ℕ → ℕ
  | 0 => 1
  | i+1 => if simple (i+1) then product i * (i+1) else product i

private theorem prod_eq (n : ℕ) (hn : n ≤ 1000) : product n = primorial n := by
  induction n with
  | zero => exact primorial_zero.symm
  | succ n ih =>
    rw [product, ih (by omega)]
    have eq := simple_iff (n+1) (by omega)
    simp only [primorial, Finset.prod_filter]
    rw [Finset.prod_range_succ _ (n+1)]
    by_cases hp : (n + 1).Prime
    · rw [if_pos (eq.mpr hp), if_pos hp]
    · rw [if_neg (mt eq.mp hp), if_neg hp, mul_one]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem wheel_spec : wheel = primorial 1000 := by
  rw [← prod_eq 1000 le_rfl]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem primes : (tests.all fun test =>
    test.2.all fun t => decide (test.1 * t + 1 < 160 ^ 2) && simple (test.1 * t + 1)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem table : ∀ i : Fin 114, simple i.val = true → 7 ≤ i.val →
    i.val ∈ tests.map Prod.fst := by decide +kernel

private theorem covers (i : Fin 114) (hi : i.val.Prime) (lo : 7 ≤ i.val) :
    i.val ∈ tests.map Prod.fst :=
  table i ((simple_iff _ (by omega)).mpr hi) lo

private def shift (l : List ℕ) : ℕ :=
  10 ^ (l.reverse.flatMap (Nat.digits 10)).length

private theorem radix_eq (n : ℕ) (lo : 1 ≤ n) (hi : n < 10000) :
    10 ^ (Nat.digits 10 n).length = radix n := by
  unfold radix
  have len (k : ℕ) (a : 10^k ≤ n) (b : n < 10^(k+1)) :
      (Nat.digits 10 n).length = k + 1 := by
    have h := (Nat.lt_digits_length_iff (b := 10) (k := k) (by decide) n).mpr a
    have e := (Nat.digits_length_le_iff (b := 10) (k := k+1) (by decide) n).mpr b
    omega
  split
  · rw [len 0 (by omega) (by omega)]; rfl
  split
  · rw [len 1 (by omega) (by omega)]; rfl
  split
  · rw [len 2 (by omega) (by omega)]; rfl
  · rw [len 3 (by omega) (by omega)]; rfl

private theorem shift_append (l t : List ℕ) : shift (l ++ t) = shift t * shift l := by
  simp only [shift, List.reverse_append, List.flatMap_append, List.length_append, pow_add]

private theorem prefix_eq (m : ℕ) (hm : m < 10000) :
    concat (List.range' 1 m) = value m ∧ shift (List.range' 1 m) = scale m := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have w := radix_eq (m+1) (by omega) hm
    have s : shift [m+1] = radix (m+1) := by simpa [shift] using w
    rw [range'_snoc, concat_snoc, w, shift_append, s, value, scale, a, b]
    exact ⟨rfl, rfl⟩

private theorem cut_identity (m r : ℕ) (hr : r < m) :
    concat ((List.range' 1 m).rotate r) + shift (List.range' 1 m) * concat (List.range' 1 r) =
    shift (List.range' 1 r) * concat (List.range' 1 m) + concat (List.range' 1 r) := by
  let l := List.range' 1 m
  have decomp : l = List.range' 1 r ++ l.drop r := by
    have t := (List.take_append_drop r (List.range' 1 m)).symm
    rw [List.take_range'_of_length_ge (by omega)] at t
    exact t
  have join (s t : List ℕ) : concat (s ++ t) = concat t + shift t * concat s :=
    concat_append _ _
  have A := (congrArg concat decomp).trans (join _ _)
  have W := (congrArg shift decomp).trans (shift_append _ _)
  rw [List.rotate_eq_drop_append_take (by simp; omega),
    List.take_range'_of_length_ge (by omega), join]
  dsimp only [l] at A W
  rw [A, W]
  ring

private theorem cut_eq (m r : ℕ) (hr : r < m) (hm : m < 10000) :
    concat ((List.range' 1 m).rotate r) = cut m r := by
  obtain ⟨am,wm⟩ := prefix_eq m hm
  obtain ⟨ar,wr⟩ := prefix_eq r (by omega)
  have h := cut_identity m r hr
  rw [am, wm, ar, wr] at h
  rw [cut, ← h, Nat.add_sub_cancel]

private theorem blocked {b p t : ℕ} (hq : Nat.Prime (p * t + 1)) :
    witness (b ^ p) p t ≠ true := by
  let q := p * t + 1
  have hp : q.Prime := hq
  by_cases hd : q ∣ b
  · by_cases h : p = 0
    · have hn := hp.ne_one; simp [q, h] at hn
    have zero : b ^ p % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hd h)
    simp [witness, show b ^ p % (p * t + 1) = 0 from zero]
  · have h := Nat.ModEq.pow_card_sub_one_eq_one hp
      (hp.coprime_iff_not_dvd.mpr hd).symm
    have ht : q - 1 = p * t := by simp [q]
    rw [ht, pow_mul] at h
    have one : (b ^ p % q) ^ t % q = 1 := by
      rw [← Nat.pow_mod]
      exact Eq.trans h (Nat.mod_eq_of_lt hp.one_lt)
    simp [witness, show (b ^ p % (p * t + 1)) ^ t % (p * t + 1) = 1 from one]

private theorem excluded {p b v : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hv : reject v = true) (he : v = b ^ p) : False := by
  let d := v.gcd wheel
  have sf : Squarefree d :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right v wheel)
      (wheel_spec.symm ▸ squarefree_primorial 1000 : Squarefree wheel)
  have hd : d ∣ b := (sf.dvd_pow_iff_dvd hp.ne_zero).mp
    (by rw [← he]; exact Nat.gcd_dvd_left v wheel)
  have high (k : ℕ) (hk : k ≤ p) : v % d ^ k = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [he]
    exact (pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow b hk)
  change (v % d ^ 7 != 0 || ((if d == 1 then decide (1 < v ∧ v < 1000 ^ 114)
      else v % d ^ 31 != 0) && _)) = true at hv
  rw [high 7 h7] at hv
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hv
  obtain ⟨size, testsOk⟩ := hv
  have bound : p < 114 := by
    by_cases h : d = 1
    · rw [if_pos (beq_iff_eq.mpr h)] at size
      obtain ⟨lower, upper⟩ := of_decide_eq_true size
      rw [he] at lower upper
      have hb : b ≠ 1 := by intro e; simp [e] at lower
      have big : 1000 < b := by
        by_contra! small
        have prime := Nat.minFac_prime hb
        apply prime.not_dvd_one
        rw [← h]
        apply Nat.dvd_gcd
        · rw [he]; exact dvd_pow (Nat.minFac_dvd b) hp.ne_zero
        · rw [wheel_spec]
          have hb0 : 0 < b := Nat.pos_of_ne_zero (by
            intro hzero
            simp [hzero, zero_pow hp.ne_zero] at lower)
          exact prime.dvd_primorial_iff.mpr ((Nat.le_of_dvd hb0 (Nat.minFac_dvd b)).trans small)
      by_contra! large
      have mono : b ^ 114 ≤ b ^ p :=
        Nat.pow_le_pow_right (lt_trans (Nat.zero_lt_succ 999) big) large
      exact (not_le.mpr upper) (le_trans (Nat.pow_le_pow_left big.le 114) mono)
    · by_contra! large
      rw [if_neg (by simpa using h), high 31 (by omega)] at size
      simp at size
  obtain ⟨test, ht, heq⟩ := List.mem_map.mp (covers ⟨p, bound⟩ hp h7)
  obtain ⟨t, hmem, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp testsOk test ht)
  have valid := List.all_eq_true.mp (List.all_eq_true.mp primes test ht) t hmem
  rw [Bool.and_eq_true] at valid
  have hq := (simple_iff _ (of_decide_eq_true valid.1)).mp valid.2
  change test.1 = p at heq
  rw [heq] at hq hw
  rw [he] at hw
  exact blocked hq hw

private theorem keep (r : ℕ)
    (a : 10 ≤ r → r % 4 ≠ 2 ∧ (r % 25 = 0 ∨ r % 5 ≠ 0))
    (b : 100 ≤ r → (r % 8 = 0 ∨ r % 2 = 1) ∧ (r % 125 = 0 ∨ r % 5 ≠ 0))
    (c : r ≠ 0 → r < 10 → r ∈ ([1, 2, 3, 6, 7, 9] : List ℕ)) :
    omitCut r = false := by
  by_cases h : r = 0
  · subst r; decide
  by_cases h10 : 10 ≤ r
  · obtain ⟨a₁,a₂⟩ := a h10
    by_cases h100 : 100 ≤ r
    · obtain ⟨b₁,b₂⟩ := b h100
      rcases a₂ with ha | ha <;> rcases b₁ with hb | hb <;> rcases b₂ with hc | hc <;>
        simp [omitCut, h10, h100, a₁, ha, hb, hc, not_lt.mpr h10]
    · rcases a₂ with ha | ha <;> simp [omitCut, h10, a₁, ha, h100, not_lt.mpr h10]
  · simp [omitCut, h10, show ¬ 100 ≤ r by omega, c h (by omega)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block2 : ∀ i : Fin 10, row (2 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block12 : ∀ i : Fin 10, row (12 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block22 : ∀ i : Fin 10, row (22 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block32 : ∀ i : Fin 10, row (32 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block42 : ∀ i : Fin 10, row (42 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block52 : ∀ i : Fin 10, row (52 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block62 : ∀ i : Fin 10, row (62 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block72 : ∀ i : Fin 10, row (72 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block82 : ∀ i : Fin 10, row (82 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block92 : ∀ i : Fin 10, row (92 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block102 : ∀ i : Fin 10, row (102 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block112 : ∀ i : Fin 10, row (112 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block122 : ∀ i : Fin 10, row (122 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block132 : ∀ i : Fin 10, row (132 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block142 : ∀ i : Fin 9, row (142 + i.val) = true := by
  decide +kernel

private theorem checked (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 150) : row m = true := by
  by_cases h2 : m < 12
  · have z : row (2 + (m - 2)) = true := block2 ⟨m - 2, by omega⟩
    rwa [show 2 + (m - 2) = m by omega] at z
  by_cases h12 : m < 22
  · have z : row (12 + (m - 12)) = true := block12 ⟨m - 12, by omega⟩
    rwa [show 12 + (m - 12) = m by omega] at z
  by_cases h22 : m < 32
  · have z : row (22 + (m - 22)) = true := block22 ⟨m - 22, by omega⟩
    rwa [show 22 + (m - 22) = m by omega] at z
  by_cases h32 : m < 42
  · have z : row (32 + (m - 32)) = true := block32 ⟨m - 32, by omega⟩
    rwa [show 32 + (m - 32) = m by omega] at z
  by_cases h42 : m < 52
  · have z : row (42 + (m - 42)) = true := block42 ⟨m - 42, by omega⟩
    rwa [show 42 + (m - 42) = m by omega] at z
  by_cases h52 : m < 62
  · have z : row (52 + (m - 52)) = true := block52 ⟨m - 52, by omega⟩
    rwa [show 52 + (m - 52) = m by omega] at z
  by_cases h62 : m < 72
  · have z : row (62 + (m - 62)) = true := block62 ⟨m - 62, by omega⟩
    rwa [show 62 + (m - 62) = m by omega] at z
  by_cases h72 : m < 82
  · have z : row (72 + (m - 72)) = true := block72 ⟨m - 72, by omega⟩
    rwa [show 72 + (m - 72) = m by omega] at z
  by_cases h82 : m < 92
  · have z : row (82 + (m - 82)) = true := block82 ⟨m - 82, by omega⟩
    rwa [show 82 + (m - 82) = m by omega] at z
  by_cases h92 : m < 102
  · have z : row (92 + (m - 92)) = true := block92 ⟨m - 92, by omega⟩
    rwa [show 92 + (m - 92) = m by omega] at z
  by_cases h102 : m < 112
  · have z : row (102 + (m - 102)) = true := block102 ⟨m - 102, by omega⟩
    rwa [show 102 + (m - 102) = m by omega] at z
  by_cases h112 : m < 122
  · have z : row (112 + (m - 112)) = true := block112 ⟨m - 112, by omega⟩
    rwa [show 112 + (m - 112) = m by omega] at z
  by_cases h122 : m < 132
  · have z : row (122 + (m - 122)) = true := block122 ⟨m - 122, by omega⟩
    rwa [show 122 + (m - 122) = m by omega] at z
  by_cases h132 : m < 142
  · have z : row (132 + (m - 132)) = true := block132 ⟨m - 132, by omega⟩
    rwa [show 132 + (m - 132) = m by omega] at z
  by_cases h142 : m < 152
  · have z : row (142 + (m - 142)) = true := block142 ⟨m - 142, by omega⟩
    rwa [show 142 + (m - 142) = m by omega] at z
  omega

end PrimeRotation

open PrimeRotation in
theorem OMA.solution : OMA.R_oeis_a352991_R1_H2_R1_H3_R3_H2_R1_H1_R1.H1 := by
  intro m r x b p hm150 hm2 hr hx hp h7 hm a c e _ _ eq
  have hcut : omitCut r = false := by
    by_cases h : r = 0
    · subst r; decide
    rw [if_neg h] at hx
    subst x
    exact keep r a c (fun _ => e)
  have rows := checked m hm2 hm150
  simp only [row, decide_eq_true hm, Bool.not_true, Bool.false_or] at rows
  have test := List.all_eq_true.mp rows r (List.mem_range.mpr hr)
  rw [hcut, Bool.false_or] at test
  rw [cut_eq m r hr (by omega)] at eq
  exact excluded hp h7 test eq
