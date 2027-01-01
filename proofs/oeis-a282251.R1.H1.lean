import OMAReductions.R_oeis_a282251_R1

-- Step oeis-a282251.R1.H1: hypothesis H1 of reduction oeis-a282251.R1
-- Credit: @huurou

open OMA.S_oeis_a282251

namespace IndexedSieve

/- 素数をhビットおきにふるい、h=15のとき下位15xビットを2^15-1で割った
   余りからx未満の素数の個数を読み取る。第q素数tと第t素数uをこの方法で
   検算し、u以外の素数のビット列をuだけずらして、すべての対象を覆う。 -/

-- Credit: @huurou
-- Source: https://lefttosolve.com/r/201660#proofs/oeis-a137997.R1.H1.lean
-- A137997のふるいをビット間隔と上限について一般化した。
private def stripe (lim d : ℕ) : ℕ :=
  (2 ^ (d * (lim / d + 1)) - 1) / (2 ^ d - 1)

private def multiples (lim h : ℕ) : ℕ → ℕ
  | 0 => 1 ||| 2^h
  | i+1 => multiples lim h i ||| (stripe lim (h*(i+2)) ^^^ 2^(h*(i+2)) ^^^ 1)

private def sieve (N h L : ℕ) : ℕ :=
  let bits := stripe (h*N) h
  bits ^^^ (bits &&& multiples (h*N) h L)

-- Credit: @BAIPIAOKER
-- Source: https://lefttosolve.com/r/192513#proofs/oeis-a247225.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @Falcury
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9784f8bc32bba7afa8bf15948855bd933f46be96/proofs/oeis-a247225.R1.H2.R2.H2.R1.H2.R1.H1.lean
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/917f6ce8b2186d7667975ee47bbad426d4ae8b65/proofs/oeis-a247225.R1.H2.R2.H2.R1.H1.lean#L30-L240
-- 等比数列の補題はA247225のgeom_bitsとstripe_iffを利用し、上限を本問に合わせた。
private theorem geom_bits {p : ℕ} (hp : 0 < p) (n m : ℕ) (hm : m < p*n) :
    (∑ j ∈ Finset.range n, ((2:ℕ)^p)^j).testBit m = true ↔ p ∣ m := by
  induction n generalizing m with
  | zero => simp at hm
  | succ n ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _
      (Nat.one_lt_pow hp.ne' (by decide : 1 < (2:ℕ)))]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact dvd_zero _
      · intro hd
        by_contra h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
        omega
    · rw [Nat.mul_succ] at hm
      rw [ih (m-p) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl p)]

private theorem stripe_iff {lim p m : ℕ} (hp : 0 < p) (hm : m ≤ lim) :
    (stripe lim p).testBit m = true ↔ p ∣ m := by
  have h : 1 < (2:ℕ)^p := Nat.one_lt_pow hp.ne' (by decide)
  rw [stripe, Nat.pow_mul, ← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]
  apply geom_bits hp
  have d := Nat.mod_add_div lim p
  have r := Nat.mod_lt lim hp
  rw [Nat.mul_succ]
  omega

private theorem mark {N h m d : ℕ} (hh : 0 < h) (hm : m ≤ N) (hd : 2 ≤ d)
    (hm2 : 2 ≤ m) :
    (stripe (h*N) (h*d) ^^^ 2^(h*d) ^^^ 1).testBit (h*m) = false ↔
      (d ∣ m → d = m) := by
  have h₁ : (1:ℕ).testBit (h*m) = false := by
    rw [← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact (Nat.mul_pos hh (by omega)).ne'
  have hs := (stripe_iff (Nat.mul_pos hh (by omega : 0 < d))
    (Nat.mul_le_mul_left h hm)).trans (Nat.mul_dvd_mul_iff_left hh)
  rw [Nat.testBit_xor, Nat.testBit_xor, h₁, Bool.xor_false, Nat.testBit_two_pow]
  by_cases e : d = m
  · subst d
    rw [hs.mpr (dvd_refl _), decide_eq_true rfl, Bool.xor_self]
    simp
  · have ne : h*d ≠ h*m := fun he => e (Nat.eq_of_mul_eq_mul_left hh he)
    rw [decide_eq_false ne, Bool.xor_false, ← Bool.not_eq_true, hs]
    simp [e]

private theorem sift {N h m : ℕ} (hh : 0 < h) (hm : m ≤ N) (i : ℕ) :
    (multiples (h*N) h i).testBit (h*m) = false ↔
    2 ≤ m ∧ ∀ d : ℕ, 2 ≤ d → d ≤ i+1 → d ∣ m → d = m := by
  induction i with
  | zero =>
    have h₁ : h = h*m ↔ 1 = m := by
      constructor
      · intro e
        exact Nat.eq_of_mul_eq_mul_left hh ((Nat.mul_one h).trans e)
      · rintro rfl
        exact (Nat.mul_one h).symm
    rw [multiples, Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow,
      ← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Nat.mul_eq_zero, decide_eq_false_iff_not, h₁]
    constructor
    · rintro ⟨hz,hne⟩
      exact ⟨by omega, fun d hd hu => by omega⟩
    · rintro ⟨hm2,_⟩
      omega
  | succ i ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨⟨hm2,prev⟩,last⟩
      refine ⟨hm2, fun d hd hu hdiv => ?_⟩
      by_cases e : d = i+2
      · subst d
        exact (mark hh hm (by omega) hm2).mp last hdiv
      · exact prev d hd (by omega) hdiv
    · rintro ⟨hm2,all⟩
      exact ⟨⟨hm2, fun d hd hu => all d hd (by omega)⟩,
        (mark hh hm (by omega) hm2).mpr (all _ (by omega) (by omega))⟩

private theorem sieve_iff {N h L m : ℕ} (hh : 0 < h) (hm : m ≤ N)
    (hL : N < (L+2)*(L+2)) :
    (sieve N h L).testBit (h*m) = true ↔ m.Prime := by
  have hs := (stripe_iff hh (Nat.mul_le_mul_left h hm)).mpr (dvd_mul_right h m)
  unfold sieve
  rw [Nat.testBit_xor, Nat.testBit_and, hs, Bool.true_and, Bool.true_xor,
    Bool.not_eq_true', sift hh hm]
  constructor
  · rintro ⟨hm2,all⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hm2, ?_⟩
    intro d hd hu hdiv
    have hsqrt : m.sqrt < L+2 := Nat.sqrt_lt.mpr (hm.trans_lt hL)
    exact (hu.trans_lt (Nat.sqrt_lt_self (by omega))).ne (all d hd (by omega) hdiv)
  · intro hp
    refine ⟨hp.two_le, fun d hd _ hdiv => ?_⟩
    exact ((Nat.dvd_prime hp).mp hdiv).resolve_left (by omega)

private theorem sieve_gap {N h L j : ℕ} (hh : 0 < h) (hj : j ≤ h*N) (he : ¬h ∣ j) :
    (sieve N h L).testBit j = false := by
  have hn : (stripe (h*N) h).testBit j = false := by
    rw [← Bool.not_eq_true, stripe_iff hh hj]
    exact he
  unfold sieve
  rw [Nat.testBit_xor, Nat.testBit_and, hn, Bool.false_and, Bool.xor_false]

private def small := sieve 20063 15 140
private def large := sieve 100000 1 315

private def rank (bits x : ℕ) := bits % 2^(15*x) % 32767

private def valid (bits : ℕ) (row : ℕ × ℕ × ℕ) : Bool :=
  let (q,t,u) := row
  decide (q ≤ 20063 ∧ t ≤ 20063 ∧ u ≤ 20063 ∧
    bits.testBit (15*q) = true ∧ bits.testBit (15*t) = true ∧ bits.testBit (15*u) = true ∧
    rank bits t = q-1 ∧ rank bits u = t-1)

private def cover (bits : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_,_,u)::xs => ((bits ^^^ 2^u) <<< u) ||| cover bits xs

private def need := stripe 100000 2 &&& ((2^100001 - 1) ^^^ (2^5962 - 1))

private def rows : List (ℕ × ℕ × ℕ) :=
  [(2, 3, 5), (3, 5, 11), (5, 11, 31), (7, 17, 59),
   (11, 31, 127), (13, 41, 179), (17, 59, 277), (19, 67, 331),
   (23, 83, 431), (29, 109, 599), (31, 127, 709), (37, 157, 919),
   (41, 179, 1063), (43, 191, 1153), (47, 211, 1297), (53, 241, 1523),
   (59, 277, 1787), (61, 283, 1847), (67, 331, 2221), (71, 353, 2381),
   (73, 367, 2477), (79, 401, 2749), (83, 431, 3001), (89, 461, 3259),
   (97, 509, 3637), (101, 547, 3943), (103, 563, 4091), (107, 587, 4273),
   (109, 599, 4397), (113, 617, 4549), (127, 709, 5381), (131, 739, 5623),
   (137, 773, 5869), (139, 797, 6113), (149, 859, 6661), (151, 877, 6823),
   (157, 919, 7193), (163, 967, 7607), (167, 991, 7841), (173, 1031, 8221),
   (179, 1063, 8527), (181, 1087, 8719), (191, 1153, 9319), (193, 1171, 9461),
   (197, 1201, 9739), (199, 1217, 9859), (211, 1297, 10631), (223, 1409, 11743),
   (227, 1433, 11953), (229, 1447, 12097), (239, 1499, 12547), (251, 1597, 13469),
   (257, 1621, 13709), (263, 1669, 14177), (269, 1723, 14723), (271, 1741, 14867),
   (281, 1823, 15641), (311, 2063, 17987), (337, 2269, 20063)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem check_rows : rows.all (valid small) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem check_cover : cover large rows &&& need = need := by
  decide +kernel

private theorem small_iff {m : ℕ} (hm : m ≤ 20063) :
    small.testBit (15*m) = true ↔ m.Prime :=
  sieve_iff (by decide) hm (by decide)

private theorem large_iff {m : ℕ} (hm : m ≤ 100000) :
    large.testBit m = true ↔ m.Prime := by
  simpa only [large, one_mul] using sieve_iff (h := 1) (L := 315) (by decide) hm (by decide)

-- 第x区画の15ビットは、xが素数なら1、それ以外は0。
private theorem digit {x : ℕ} (hx : x < 20063) :
    small / 2^(15*x) % 2^15 = if x.Prime then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : i = 0
  · subst i
    rw [zero_add, decide_eq_true (by decide : 0 < 15), Bool.true_and]
    split
    · exact (small_iff hx.le).mpr (by assumption)
    · rw [Nat.zero_testBit, ← Bool.not_eq_true, small_iff hx.le]
      assumption
  · have h₁ : (1:ℕ).testBit i = false := by
      rw [← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact h
    have hr : (if x.Prime then (1:ℕ) else 0).testBit i = false := by
      split
      · exact h₁
      · exact Nat.zero_testBit _
    rw [hr]
    by_cases hi : i < 15
    · rw [decide_eq_true hi, Bool.true_and]
      exact sieve_gap (by decide) (by omega) (by omega)
    · rw [decide_eq_false hi, Bool.false_and]

private theorem rank_eq {x : ℕ} (hx : x ≤ 20063) :
    rank small x = Nat.count Nat.Prime x := by
  induction x with
  | zero => simp [rank, Nat.mod_one]
  | succ x ih =>
    have hpow : 2^(15*x) ≡ 1 [MOD 32767] := by
      rw [Nat.pow_mul]
      simpa only [one_pow] using (show 2^15 ≡ 1 [MOD 32767] by decide).pow x
    have hp : small % 2^(15*x) ≡ Nat.count Nat.Prime x [MOD 32767] := by
      show rank small x = Nat.count Nat.Prime x % 32767
      rw [ih (by omega), Nat.mod_eq_of_lt ((Nat.count_le Nat.Prime).trans_lt (by omega))]
    have he := hp.add (hpow.mul_right (if x.Prime then 1 else 0))
    rw [one_mul, ← Nat.count_succ] at he
    unfold rank
    rw [Nat.mul_succ, Nat.pow_add, Nat.mod_mul, digit (by omega)]
    exact (show _ = Nat.count Nat.Prime (x+1) % 32767 from he).trans
      (Nat.mod_eq_of_lt ((Nat.count_le Nat.Prime).trans_lt (by omega)))

private theorem value {k x : ℕ} (hx : x ≤ 20063) (hp : small.testBit (15*x) = true)
    (hr : rank small x = k-1) : pr k = x := by
  rw [pr, ← hr, rank_eq hx, Nat.nth_count ((small_iff hx).mp hp)]

private theorem cover_ok {n : ℕ} (hn : n ≤ 100000) (xs : List (ℕ × ℕ × ℕ))
    (hv : xs.all (valid small) = true) (hc : (cover large xs).testBit n = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ pr (pr q) ∧ n = p + pr (pr q) := by
  induction xs with
  | nil => simp [cover] at hc
  | cons a xs ih =>
    obtain ⟨q,t,u⟩ := a
    rw [List.all_cons, Bool.and_eq_true] at hv
    rw [cover, Nat.testBit_or, Bool.or_eq_true] at hc
    rcases hc with hc|hc
    · have ok := hv.1
      simp only [valid, decide_eq_true_eq] at ok
      obtain ⟨hq,ht,hu,pq,pt,pu,rt,ru⟩ := ok
      have htu : pr (pr q) = u := by
        rw [value ht pt rt, value hu pu ru]
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hle,hb⟩ := hc
      rw [Nat.testBit_xor, Nat.testBit_two_pow] at hb
      have hne : u ≠ n-u := by
        intro he
        rw [← he, (large_iff (hu.trans (by decide))).mpr ((small_iff hu).mp pu),
          decide_eq_true rfl, Bool.xor_self] at hb
        exact (by decide : false ≠ true) hb
      rw [decide_eq_false hne, Bool.xor_false] at hb
      refine ⟨n-u,q,(large_iff ((Nat.sub_le _ _).trans hn)).mp hb,(small_iff hq).mp pq,?_⟩
      rw [htu]
      exact ⟨hne.symm, (Nat.sub_add_cancel hle).symm⟩
    · exact ih hv.2 hc

private theorem covered {bits n : ℕ} (hl : 5962 ≤ n) (hn : n ≤ 100000) (he : Even n)
    (hc : bits &&& need = need) : bits.testBit n = true := by
  have hn' : need.testBit n = true := by
    rw [need, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : n < 100001),
      decide_eq_false (by omega : ¬ n < 5962),
      (stripe_iff (by decide : 0 < 2) hn).mpr (even_iff_two_dvd.mp he)]
    rfl
  have h := congrArg (fun x : ℕ => x.testBit n) hc
  change (bits &&& need).testBit n = need.testBit n at h
  rw [Nat.testBit_and, hn', Bool.and_true] at h
  exact h

end IndexedSieve

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a282251_R1.H1 := by
  intro n hl hn he
  exact IndexedSieve.cover_ok hn IndexedSieve.rows IndexedSieve.check_rows
    (IndexedSieve.covered hl hn he IndexedSieve.check_cover)
