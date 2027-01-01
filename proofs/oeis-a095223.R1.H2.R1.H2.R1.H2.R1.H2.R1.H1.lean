import OMAReductions.R_oeis_a095223_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex, for the extended cut and batch gcd sieve.
-- Credit: @Qnia28. Source: https://oeis.org/A095223
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21244b4cc6379c5e983ff933b146d8bc1b3edf2e/proofs/oeis-a095223.R1.H2.R1.H2.R1.H2.R1.H1.lean
/-!
A reachable value at most F(2456) is still in the prefix ending at F(385).
We reuse Qnia28's prefix certificates and near-jump test, generalizing the
Fermat witness length. For the extended range the far-jump sieve leaves
215 candidates. A single gcd per candidate handles 183 of them. The other
32 fail the base-two test. Nothing here asserts an infinite continuation.
-/
namespace FibCut2456

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9035b9a44376ff040f9373a0eab04887623308fa/proofs/oeis-a095223.R1.H2.R1.H2.R1.H1.lean
-- Adapted from @BAIPIAOKER's finite path, using only the Lucas rows needed
-- to reach 385. See also @ErwinTxp #387964, @jdehorty, #384582 and
-- @chrisneeley #368139. Reductions by @perturbedmuffin and @walterreade.
open Nat (fib)

private def walk (n b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, t => ((walk n b h (t/16))^16 * b^(t%16)) % n

private lemma unfold_walk (n b h t : ℕ) (ht : t < 16^h) :
    (walk n b h t : ZMod n) = (b : ZMod n)^t := by
  induction h generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this,walk]
  | succ h ih =>
    rw [pow_succ] at ht
    rw [walk, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ (by omega),
        ← pow_mul, ← pow_add, show t/16*16+t%16=t by omega]

private lemma walk_lt (n b h t : ℕ) (hn : 1 < n) : walk n b h t < n := by
  cases h with
  | zero => exact hn
  | succ h => exact Nat.mod_lt _ (by omega)

-- A row records the witness and a complete factorization of the return time.
private def table : List (ℕ × List ℕ) := [
  (2, [2, 5, 13]),
  (13, [2, 5, 5, 47]),
  (11, [2, 2, 3, 7, 19]),
  (13, [2, 3, 79, 89]),
  (3, [2, 3, 3, 11]),
  (5, [2, 2, 2, 2, 3, 3, 199]),
  (2, [2, 3, 3, 5, 11, 11]),
  (5, [2, 11, 31, 10891]),
  (5, [2, 7427663]),
  (11, [2, 2, 2, 2, 2, 2, 2, 2, 3]),
  (6, [2, 3, 3, 5, 19, 41]),
  (7, [2, 2, 2, 2, 3, 3, 769, 70111]),
  (5, [2, 2, 2, 2, 2, 2, 3]),
  (2, [2, 2, 5, 5]),
  (2, [2, 2, 3, 3, 3, 7]),
  (3, [2, 2, 2, 2, 757]),
  (3, [2, 3, 13, 17]),
  (5, [2, 3, 1327]),
  (7, [2, 7963, 12113]),
  (19, [2, 2, 2, 2, 2, 3, 7, 192911639]),
  (2, [2, 3, 37, 43]),
  (5, [2, 2, 2, 2, 2, 2, 2, 3, 17, 17]),
  (3, [2, 3, 3, 5, 110977]),
  (10, [2, 2, 2, 2, 3, 7]),
  (3, [2, 3, 3, 7, 337]),
  (10, [2, 2, 2, 3, 7, 9547, 42463, 9987931, 129636621409]),
  (17, [2, 5, 13, 83, 101, 193, 88184065169146226689917197593]),
  (3, [2, 2, 2, 29]),
  (2, [2, 5, 7, 7]),
  (7, [2, 5, 5, 491]),
  (5, [2, 24551]),
  (13, [2, 2, 2, 3, 5, 11]),
  (3, [2, 3, 1321]),
  (3, [2, 2, 2, 2, 2, 2, 7927]),
  (5, [2, 3, 7, 17, 29]),
  (2, [2, 7, 20707, 507329]),
  (11, [2, 2, 2, 2, 3, 3, 7]),
  (2, [2, 2, 3, 59]),
  (2, [2, 13, 17]),
  (5, [2, 443]),
  (3, [2, 3, 19, 887]),
  (5, [2, 17, 101119]),
  (3, [2, 2, 2, 2, 23, 3438047]),
  (13, [2, 2, 2, 2, 3, 37, 709, 1265201297]),
  (2, [2, 7, 1009, 147073662443, 1593121229961649]),
  (2, [2, 2, 11, 23, 31, 47, 233, 49103, 3309809014010967324463646809883]),
  (2, [2, 2, 3, 3, 71]),
  (2, [2, 3, 3, 2557]),
  (13, [2, 2, 2, 3, 3, 3, 59, 61, 46027]),
  (2, [2, 2, 73]),
  (2, [2, 293]),
  (5, [2, 587, 35780653369]),
  (6, [2, 2, 3, 47, 42006487055207]),
  (2, [2, 3, 23]),
  (7, [2, 3, 3, 3, 3, 5, 59]),
  (3, [2, 2, 2, 7, 23, 139, 47791]),
  (2, [2, 5, 5, 8556118313]),
  (5, [2, 2, 2, 2, 2, 3, 7]),
  (2, [2, 2, 673]),
  (6, [2, 3, 3, 3, 5]),
  (2, [2, 2, 31, 53, 271, 2693]),
  (5, [2, 3, 4796265317]),
  (3, [2, 2, 2, 2, 28777591903]),
  (11, [2, 2, 2, 2, 3, 5, 5, 5, 31, 1321, 427805915651, 460441470449]),
  (5, [2, 3, 17]),
  (3, [2, 3, 19, 103]),
  (13, [2, 5, 11743]),
  (2, [2, 3, 3, 3, 7]),
  (2, [2, 3, 7, 379, 117431, 23691658699136749, 48399065879853793134824948094001]),
  (3, [2, 2, 2, 13, 5483, 65380237500626931684447493766238298396130976116662136393356231]),
  (2, [2, 2741]),
  (2, [2, 2, 5, 137]),
  (3, [2, 2, 2, 17]),
  (3, [2, 3, 5, 641, 35339, 13861136777, 6940873106131487721794912784891536605920367]),
  (3, [2, 2, 2, 2, 2, 2, 2, 5]),
  (2, [2, 17669]),
  (2, [2, 2, 7, 631]),
  (3, [2, 3, 3, 5, 7]),
  (3, [2, 2, 2, 1732642097]),
  (3, [2, 2, 2, 2, 419, 258449]),
  (2, [2, 11, 19]),
  (3, [2, 2, 2, 2, 29, 557]),
  (2, [2, 2, 139]),
  (2, [2, 3, 23]),
  (3, [2, 3, 3, 3, 17, 17, 19, 22075972199, 1060349565233931434396571281]),
  (7, [2, 7, 12149, 129793]),
  (2, [2, 2, 3037]),
  (2, [2, 2, 3, 11, 23]),
  (7, [2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 13]),
  (11, [2, 2, 2, 2, 5, 7, 7, 31, 61, 61, 4813, 37699, 12923969957]),
  (2, [2, 2, 3, 401]),
  (3, [2, 2, 2, 2, 5, 5]),
  (3, [2, 3, 61, 103]),
  (5, [2, 3, 17]),
  (2, [2, 2, 11867, 272267]),
  (2, [2, 17, 349]),
  (2, [2, 2, 3, 29]),
  (2, [2, 136133]),
  (2, [2, 2, 34033]),
  (7, [2, 2, 2, 2, 3, 709]),
  (2, [2, 2, 3, 59]),
  (6, [2, 3, 3, 139, 461, 1513568410787, 141881863810472010275909397587800087889596582349135235393167]),
  (2, [2, 2, 5, 23]),
  (2, [2, 245681, 3080353]),
  (3, [2, 2, 2, 2, 5, 37, 83]),
  (10, [2, 2, 2, 2, 2, 3, 11, 2917]),
  (5, [2, 2, 3, 3, 3, 3, 3, 3]),
  (5, [2, 73, 106759, 2001933625897, 40623158341191817991, 111929914494958091047]),
  (6, [2, 3, 3, 3, 3, 659]),
  (2, [2, 7, 47]),
  (5, [2, 2, 2, 3, 3, 3, 38453, 241027]),
  (2, [2, 2, 9613]),
  (2, [2, 2, 3, 3, 3, 89]),
  (2, [2, 3, 17, 17, 139]),
  (23, [2, 5, 4062315834119181799]),
  (3, [2, 3, 3, 89, 854957, 2965971007]),
  (2, [2, 2, 23, 9293]),
  (2, [2, 2, 23, 101]),
  (2, [2, 2, 5, 5]),
  (5, [2, 3, 3, 3, 3, 3, 6102821]),
  (3, [2, 2, 5, 23, 13267]),
  (3, [2, 3, 3, 11, 67]),
  (5, [2, 3, 23, 16151419, 50217651893]),
  (7, [2, 3, 3, 897301]),
  (7, [2, 2, 3, 3, 5, 5, 997]),
  (7, [2, 2, 3, 83]),
  (2, [2, 2, 12554412973]),
  (2, [2, 2, 3, 1046201081]),
  (3, [2, 2, 2, 5, 17, 1538531]),
  (6, [2, 5, 7, 31, 709]),
  (21, [2, 2, 2, 2, 3, 3, 5, 733, 62459, 245987179021379, 15884668200357589534393472747563726051828556695568348657]),
  (6, [2, 2, 3, 61]),
  (6, [2, 11, 17, 167]),
  (5, [2, 83]),
  (2, [2, 2381, 51656274469]),
  (3, [2, 2, 5, 7, 17]),
  (2, [2, 2, 3, 3, 79, 18163247]),
  (5, [2, 41, 359, 617]),
  (7, [2, 179]),
  (2, [2, 89]),
  (3, [2, 2, 2, 7, 11]),
  (3, [2, 2, 2, 2, 14939, 181039, 22540586388529541, 16285432086311177202816597031]),
  (2, [2, 7, 11, 97]),
  (5, [2, 2, 2, 2, 2, 3]),
  (3, [2, 3, 11, 13, 211]),
  (2, [2, 3, 5, 7]),
  (2, [2, 2, 5, 16183, 247391, 281509]),
  (3, [2, 3, 3, 29, 31]),
  (7, [2, 5, 11, 13, 173]),
  (2, [2, 2, 43]),
  (6, [2, 2, 3, 23459]),
  (2, [2, 37, 317]),
  (2, [2, 2, 79]),
  (13, [2, 3, 3, 5, 2231357, 6190199, 13100356249069]),
  (2, [2, 2, 43, 12973]),
  (14, [2, 2, 3, 23, 47]),
  (7, [2, 7, 442157]),
  (2, [2, 2, 11, 13, 773]),
  (2, [2, 2, 193]),
  (5, [2, 2, 2, 2, 2, 2, 3]),
  (2, [2, 2, 3, 11, 79, 4957, 253433]),
  (2, [2, 2, 3, 7, 59]),
  (3, [2, 2, 2, 79, 401]),
  (2, [2, 5, 13])]

private def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
private def book := small ++ table.map (fun r => r.2.prod + 1)

private def certificateDepth (k : ℕ) : ℕ :=
  if k < 16 ^ 48 then 48 else 72

set_option maxRecDepth 4096 in
private lemma checks : ∀ r ∈ table,
    let k := r.2.prod
    0 < k ∧ k < 16 ^ certificateDepth k ∧ walk (k+1) r.1 (certificateDepth k) k = 1 ∧
    ∀ q ∈ r.2, q ∈ book ∧ walk (k+1) r.1 (certificateDepth k) (k/q) ≠ 1 := by
  decide +kernel

private lemma prime (p : ℕ) (h : p ∈ book) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases List.mem_append.mp h with hm|hm
    · exact (by decide +kernel : ∀ n ∈ small, Nat.Prime n) _ hm
    obtain ⟨⟨a,L⟩,hr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hp,hs,he,hq⟩ := checks (a,L) hr
    change 0 < L.prod at hp
    apply lucas_primality (L.prod+1) (a : ZMod (L.prod+1))
    · rw [Nat.add_sub_cancel, ← unfold_walk _ _ (certificateDepth L.prod) _ hs,he,Nat.cast_one]
    intro q primeq dvd
    rw [Nat.add_sub_cancel] at dvd ⊢
    obtain ⟨r,hr',hqr⟩ := (Prime.dvd_prod_iff primeq.prime).mp dvd
    have rp := ih r (Nat.lt_succ_of_le (Nat.le_of_dvd hp (List.dvd_prod hr'))) (hq r hr').1
    have hmem : q ∈ L := ((Nat.prime_dvd_prime_iff_eq primeq rp).mp hqr).symm ▸ hr'
    intro eq
    rw [← unfold_walk _ _ (certificateDepth L.prod) _ ((Nat.div_le_self _ _).trans_lt hs),
      ← Nat.cast_one (R := ZMod (L.prod+1)),ZMod.natCast_eq_natCast_iff'] at eq
    apply (hq q hmem).2
    have hn := Nat.succ_lt_succ hp
    simpa only [Nat.mod_eq_of_lt (walk_lt _ _ _ _ hn), Nat.mod_eq_of_lt hn] using eq

private def gaps : List (ℕ × ℕ) := [(2, 4), (4, 5), (5, 6), (6, 7), (7, 12), (12, 13), (13, 18), (18, 19), (19, 24), (24, 25), (25, 36), (36, 49), (49, 180), (180, 211), (211, 276), (276, 325), (325, 372), (372, 385)]
private def factors : List ℕ := [2,3,5,7,11,13,29,37,43,53,59,73,89,101,103,149,179,181,199,227,233,277,331,359,521,607,787,1361,1597,1907,6257,6709,8689,10369,21481,99251,239441,36823771,429718981,4405291409,1030142028151,184236592132584877,505471005740691524853293621]

-- A single base suffices for the differences with no divisor in the pool.
private lemma fermatTwo (n : ℕ) {h : ℕ} (hn : 2 < n) (bound : n - 1 < 16 ^ h)
    (fails : walk n 2 h (n - 1) ≠ 1) : ¬ n.Prime := by
  intro hp
  let : Fact n.Prime := ⟨hp⟩
  have baseNonzero : (2 : ZMod n) ≠ 0 := by
    intro eq
    have dvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa only [Nat.cast_two] using eq)
    exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) dvd)
  have power : ((2 : ℕ) : ZMod n) ^ (n - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one baseNonzero
  rw [← unfold_walk n 2 h _ bound, ← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff'] at power
  exact fails (by
    have h₁ : 1 < n := by omega
    simpa only [Nat.mod_eq_of_lt (walk_lt _ _ _ _ h₁), Nat.mod_eq_of_lt h₁] using power)

set_option maxRecDepth 4096 in
private theorem path : ∀ e ∈ gaps,
    2 ≤ e.1 ∧
    (∀ k ∈ List.range' (e.1+1) (e.2-e.1-1),
      let n := fib k - fib e.1
      n < 2 ∨ (∃ d ∈ factors, 2 ≤ d ∧ d < n ∧ d ∣ n) ∨
        (2 < n ∧ n - 1 < 16 ^ 214 ∧ walk n 2 214 (n - 1) ≠ 1)) ∧
    (fib e.2 - fib e.1) ∈ book ∧ e.2 ≤ 385 ∧
    (e.2 < 385 → ∃ s ∈ gaps, s.1 = e.2) := by
  decide +kernel

private def Step (x y : ℕ) := IsLeast {z : ℕ | (∃ k, fib k = z) ∧ (z-x).Prime} y

private theorem nextIndex (e : ℕ × ℕ) (he : e ∈ gaps) {y : ℕ}
    (h : Step (fib e.1) y) :
    y = fib 385 ∨ ∃ s ∈ gaps, y = fib s.1 := by
  obtain ⟨lo, skip, hp, hi, link⟩ := path e he
  obtain ⟨k, rfl⟩ := h.1.1
  have hk := (Nat.fib_lt_fib lo).mp (Nat.lt_of_sub_pos h.1.2.pos)
  have hj : e.2 ≤ k := by
    by_contra! hlt
    have mem : k ∈ List.range' (e.1+1) (e.2-e.1-1) := by
      rw [List.mem_range']
      exact ⟨k-(e.1+1),by omega,by rw [one_mul]; omega⟩
    rcases skip k mem with bad | ⟨d, _, hd, hs, dv⟩ | ⟨hn, bound, fails⟩
    · exact bad.not_ge h.1.2.two_le
    · exact Nat.not_prime_of_dvd_of_lt dv hd hs h.1.2
    · exact fermatTwo _ hn bound fails h.1.2
  have eq := le_antisymm (h.2 ⟨⟨_,rfl⟩,prime _ hp⟩) (Nat.fib_mono hj)
  rw [eq]
  rcases hi.eq_or_lt with last | prev
  · exact .inl (congrArg fib last)
  obtain ⟨s, hs, es⟩ := link prev
  exact .inr ⟨s, hs, congrArg fib es.symm⟩

-- Composite certificates for the first long jump. The product is only
-- a reservoir of divisors. No assertion of primality about it is needed.
private def reservoir : ℕ :=
  19814932443426298048842535578420815865973802829903177065816969315910986699363072650357545565136966583211896691658029922839033431665265483734277951407326549039644317416728640043855050914000418127559

private def width (n : ℕ) : ℕ := if n < 16 ^ 214 then 214 else 427

-- Consecutive entries are six Fibonacci steps apart.
private def stride : ℕ → ℕ × ℕ
  | 0 => (fib 390, fib 391)
  | t+1 =>
    let v := stride t
    (v.1 * 5 + v.2 * 8, v.1 * 8 + v.2 * 13)

private lemma stride_eq (t : ℕ) :
    stride t = (fib (390+6*t), fib (390+6*t+1)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stride, ih, show 390+6*(t+1) = 390+6*t+5+1 by omega]
    exact Prod.ext (Nat.fib_add _ 5).symm (Nat.fib_add _ 6).symm

private def checkAt (t : ℕ) : Prop :=
    Nat.gcd 385 (390 + 6*t) ≤ 2 →
    let n := (stride t).1 - fib 385
    let d := n.gcd reservoir
    (2 ≤ d ∧ d < n) ∨
      (2 < n ∧ n - 1 < 16 ^ width n ∧ walk n 2 (width n) (n - 1) ≠ 1)

set_option maxRecDepth 4096 in
private lemma block0 : ∀ t : Fin 69, checkAt (0 + t.val) := by
  unfold checkAt
  decide +kernel

set_option maxRecDepth 4096 in
private lemma block1 : ∀ t : Fin 69, checkAt (69 + t.val) := by
  unfold checkAt
  decide +kernel

set_option maxRecDepth 4096 in
private lemma block2 : ∀ t : Fin 69, checkAt (138 + t.val) := by
  unfold checkAt
  decide +kernel

set_option maxRecDepth 4096 in
private lemma block3 : ∀ t : Fin 69, checkAt (207 + t.val) := by
  unfold checkAt
  decide +kernel

set_option maxRecDepth 4096 in
private lemma block4 : ∀ t : Fin 69, checkAt (276 + t.val) := by
  unfold checkAt
  decide +kernel

private theorem excludeTable (t : Fin 345) : checkAt t.val := by
  by_cases h0 : t.val < 69
  · have eq : t.val = 0 + (t.val - 0) := by omega
    exact eq.symm ▸ block0 ⟨t.val - 0, by omega⟩
  by_cases h1 : t.val < 138
  · have eq : t.val = 69 + (t.val - 69) := by omega
    exact eq.symm ▸ block1 ⟨t.val - 69, by omega⟩
  by_cases h2 : t.val < 207
  · have eq : t.val = 138 + (t.val - 138) := by omega
    exact eq.symm ▸ block2 ⟨t.val - 138, by omega⟩
  by_cases h3 : t.val < 276
  · have eq : t.val = 207 + (t.val - 207) := by omega
    exact eq.symm ▸ block3 ⟨t.val - 207, by omega⟩
  have eq : t.val = 276 + (t.val - 276) := by omega
  exact eq.symm ▸ block4 ⟨t.val - 276, by omega⟩

private theorem noJump (j : ℕ) (hi : j ≤ 2456) : ¬ (fib j - fib 385).Prime := by
  intro hp
  have near : ∀ d ∈ ([1,2,4] : List ℕ), ¬ (fib (385+d) - fib 385).Prime := by
    have cert : ∀ d ∈ ([1,2,4] : List ℕ),
        let n := fib (385+d) - fib 385
        ∃ p ∈ [2, fib 193], 2 ≤ p ∧ p < n ∧ p ∣ n := by decide +kernel
    intro d hd
    obtain ⟨p, _, h₁, h₂, h₃⟩ := cert d hd
    exact Nat.not_prime_of_dvd_of_lt h₃ h₁ h₂
  obtain ⟨lo, odd, mod3, cop⟩ :=
    OMA.R_oeis_a095223_R1.far_jump_sieve (by decide) hp near
  have h3 : 3 ∣ j := by by_contra h; exact (by decide : ¬ 3 ∣ 385) (mod3.mpr h)
  obtain ⟨t, rfl⟩ : ∃ t : Fin 345, j = 390 + 6*t.val :=
    ⟨⟨(j-390)/6, by omega⟩, by simp only; omega⟩
  have cert := excludeTable t cop
  rw [stride_eq] at cert
  rcases cert with ⟨hd, lt⟩ | ⟨hn, bound, fails⟩
  · exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left _ reservoir) hd lt hp
  · exact fermatTwo _ hn bound fails hp

-- Once a reachable value leaves the certified prefix it exceeds F(2456).
-- There is no assumption that the next term actually exists.
private lemma barrier {y : ℕ} (h : Step (fib 385) y) : fib 2456 < y := by
  obtain ⟨j, eq⟩ := h.1.1
  have hp := h.1.2
  rw [← eq] at hp ⊢
  have hj : 2456 < j := lt_of_not_ge fun le => noJump j le hp
  exact (Nat.fib_lt_fib (by decide : 2 ≤ 2456)).mpr hj

private theorem cut {x : ℕ} (h : Relation.ReflTransGen Step 1 x)
    (hx : x ≤ fib 2456) : x = fib 385 ∨ ∃ e ∈ gaps, x = fib e.1 := by
  induction h with
  | refl => exact .inr ⟨(2, 4), by decide, rfl⟩
  | @tail x y _ h ih =>
    have lt : x < y := Nat.lt_of_sub_pos h.1.2.pos
    rcases ih (lt.le.trans hx) with eq | ⟨e, he, eq⟩
    · exact ((barrier (eq ▸ h)).not_ge hx).elim
    · exact nextIndex e he (eq ▸ h)

end FibCut2456

open FibCut2456 in
theorem OMA.solution : OMA.R_oeis_a095223_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro i hlo hhi _ hr _
  have hb : Nat.fib 385 < Nat.fib i := (Nat.fib_lt_fib (by decide : 2 ≤ 385)).mpr (by omega)
  exfalso
  rcases cut hr (Nat.fib_mono hhi) with eq | ⟨e, he, eq⟩
  · exact hb.ne eq.symm
  · have smallIndex : ∀ p ∈ gaps, p.1 ≤ 385 := by decide
    exact hb.not_ge (eq.trans_le (Nat.fib_mono (smallIndex e he)))
