import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H2_R1

-- Reduction Erdos11.erdos_11.variants.finite_bound2.R2.H2.R1.H2.R1.H1.R1 of step Erdos11.erdos_11.variants.finite_bound2.R2.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H2_R1_H1_R1

/-!
Christian Hercher proves the finite bound in Theorem 5 of
On the Sum of Squarefree Integers and a Power of Two
(https://arxiv.org/abs/2411.01964). The twenty shifts and the restriction
on repeated primes are from the parent reduction by @kimihiro64.

A cover forces at least sixteen distinct primes above 3. We check a
four-modulus CRT sieve inside this file to show that the nine primes
from 7 through 37 cannot all occur. Thus at least seven primes at
least 41 have squares dividing one or more shifts.

Let Q be the product of primes from 41 to 16383, D the product of the
twenty shifts, and g the gcd of Q and D. Every one of those seven primes
divides both g and D / g, since Q is squarefree. The remaining tests
only need the gcd of these two numbers. They allow extra factors from
primes dividing two different shifts. The lists record the exceptions
to the bounds, all eliminated here by checking one shift apiece.

For generating the inputs, make 3 the witness at its unique position
among the first six shifts. Take the following cases.
* Two large primes. Use any such pair. There is at most one odd lift.
* One large prime. All six congruences give at most one integer.
* All small. Their product modulus gives at most 34 lifts before parity.

For the last two tests start with the six possible odd residues mod 18.
Extend a residue r mod m by one prime square b at a time, taking the
large witness first if present. Use r + m * u with u the least residue
of (2^k - r) / m mod b. When m reaches the upper bound only r needs
testing against the remaining positions. The thresholds use the five,
six or seven smallest primes starting at 41, after accounting for
the selected large primes.
-/

private lemma square_res (n : ℕ) (lo : 2 ^ 32 ≤ n) (p : ℕ) (i : Fin 20)
    (h : p ^ 2 ∣ n - 2 ^ (i.val + 1)) :
    n % (p ^ 2) = 2 ^ (i.val + 1) % (p ^ 2) := by
  have le : 2 ^ (i.val + 1) ≤ n := le_trans
    (Nat.pow_le_pow_right (by decide) (show i.val + 1 ≤ 32 by omega)) lo
  exact (Nat.modEq_iff_dvd' le).mpr h |>.symm

-- CRT basis for 23, 29, 31 and 37. Adding the product of the four
-- squares sets parity, since each shifted power of two is even.

private lemma root_eq (n a b c d : ℕ) (odd : Odd n)
    (ha : n % 529 = 2 ^ (a + 1) % 529)
    (hb : n % 841 = 2 ^ (b + 1) % 841)
    (hc : n % 961 = 2 ^ (c + 1) % 961)
    (hd : n % 1369 = 2 ^ (d + 1) % 1369) :
    n % 1170599944802 = (585299972401 + 38724950915 * 2 ^ (a+1) + 157982275547 * 2 ^ (b+1) +
    230831102539 * 2 ^ (c+1) + 157761643401 * 2 ^ (d+1)) % 1170599944802 := by
  change n ≡ _ [MOD 2 * (529 * (841 * (961 * 1369)))]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp
  constructor
  · obtain ⟨t, ht⟩ := odd
    unfold Nat.ModEq
    rw [pow_succ 2 a, pow_succ 2 b, pow_succ 2 c, pow_succ 2 d, ht]
    simp [Nat.add_mod, Nat.mul_mod]
  · refine (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp
      ⟨?_, (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp
        ⟨?_, (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨?_, ?_⟩⟩⟩
    · have h : n ≡ 2 ^ (a + 1) [MOD 529] := ha
      refine h.trans ?_
      have z : 0 ≡ 585299972401 [MOD 529] := by decide
      have z1 := z.add ((by decide : 1 ≡ 38724950915 [MOD 529]).mul_right (2 ^ (a + 1)))
      have z2 := z1.add ((by decide : 0 ≡ 157982275547 [MOD 529]).mul_right (2 ^ (b + 1)))
      have z3 := z2.add ((by decide : 0 ≡ 230831102539 [MOD 529]).mul_right (2 ^ (c + 1)))
      have z4 := z3.add ((by decide : 0 ≡ 157761643401 [MOD 529]).mul_right (2 ^ (d + 1)))
      simpa only [zero_mul, one_mul, zero_add, add_zero] using z4
    · have h : n ≡ 2 ^ (b + 1) [MOD 841] := hb
      refine h.trans ?_
      have z : 0 ≡ 585299972401 [MOD 841] := by decide
      have z1 := z.add ((by decide : 0 ≡ 38724950915 [MOD 841]).mul_right (2 ^ (a + 1)))
      have z2 := z1.add ((by decide : 1 ≡ 157982275547 [MOD 841]).mul_right (2 ^ (b + 1)))
      have z3 := z2.add ((by decide : 0 ≡ 230831102539 [MOD 841]).mul_right (2 ^ (c + 1)))
      have z4 := z3.add ((by decide : 0 ≡ 157761643401 [MOD 841]).mul_right (2 ^ (d + 1)))
      simpa only [zero_mul, one_mul, zero_add, add_zero] using z4
    · have h : n ≡ 2 ^ (c + 1) [MOD 961] := hc
      refine h.trans ?_
      have z : 0 ≡ 585299972401 [MOD 961] := by decide
      have z1 := z.add ((by decide : 0 ≡ 38724950915 [MOD 961]).mul_right (2 ^ (a + 1)))
      have z2 := z1.add ((by decide : 0 ≡ 157982275547 [MOD 961]).mul_right (2 ^ (b + 1)))
      have z3 := z2.add ((by decide : 1 ≡ 230831102539 [MOD 961]).mul_right (2 ^ (c + 1)))
      have z4 := z3.add ((by decide : 0 ≡ 157761643401 [MOD 961]).mul_right (2 ^ (d + 1)))
      simpa only [zero_mul, one_mul, zero_add, add_zero] using z4
    · have h : n ≡ 2 ^ (d + 1) [MOD 1369] := hd
      refine h.trans ?_
      have z : 0 ≡ 585299972401 [MOD 1369] := by decide
      have z1 := z.add ((by decide : 0 ≡ 38724950915 [MOD 1369]).mul_right (2 ^ (a + 1)))
      have z2 := z1.add ((by decide : 0 ≡ 157982275547 [MOD 1369]).mul_right (2 ^ (b + 1)))
      have z3 := z2.add ((by decide : 0 ≡ 230831102539 [MOD 1369]).mul_right (2 ^ (c + 1)))
      have z4 := z3.add ((by decide : 1 ≡ 157761643401 [MOD 1369]).mul_right (2 ^ (d + 1)))
      simpa only [zero_mul, one_mul, zero_add, add_zero] using z4

private lemma inMask (n q mask : ℕ) (i : Fin 20)
    (eq : n % (q ^ 2) = 2 ^ (i.val + 1) % (q ^ 2))
    (good : ∀ j : Fin 20,
      (((mask >>> (2 ^ (j.val + 1) % (q ^ 2))) &&& 1) == 0) = false) :
    (((mask >>> (n % (q ^ 2))) &&& 1) == 0) = false := by
  rw [eq]
  exact good i

private lemma endCases (n : ℕ) (exc : n = 581348279983 ∨ n = 579732315241 ∨ n = 1734962297105)
    (q : ℕ) (lo : 2 < q) (hi : q < 2 ^ 14) (hd : q ^ 2 ∣ n - 32) : False := by
  have ck : ((List.range 128).all fun a => (List.range 128).all fun b =>
      (n - 32) % ((128 * a + b + 3) ^ 2) != 0) = true := by
    rcases exc with rfl | rfl | rfl <;> decide +kernel
  have l := List.all_eq_true.mp ck ((q - 3) / 128) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp l ((q - 3) % 128) (List.mem_range.mpr (by omega))
  rw [show 128 * ((q - 3) / 128) + (q - 3) % 128 + 3 = q by omega, Nat.mod_eq_zero_of_dvd hd] at h
  contradiction

-- A bit at residue r means r is one of the first twenty powers of
-- two modulo that prime square. Test 19, 17, 13, 11 and 7 in order.

set_option maxHeartbeats 60000000 in
private lemma crt_filter (n : ℕ) (hi : n < 2 ^ 41) (a b c d : Fin 20)
    (eq : n % 1170599944802 = (585299972401 + 38724950915 * 2 ^ (a.val+1) + 157982275547 * 2 ^ (b.val+1) +
    230831102539 * 2 ^ (c.val+1) + 157761643401 * 2 ^ (d.val+1)) % 1170599944802) :
    (((8148144391005285016988360397337881831634947542028796747895439476759004665442650300411347220 >>> (n % 361)) &&& 1) == 0 ||
      ((115792089257536157030872009113906804341670038557337388307614906355974337003796 >>> (n % 289)) &&& 1) == 0 ||
      ((1464356143945632947783033575652480290101834876212 >>> (n % 169)) &&& 1) == 0 ||
      ((90875653180534790358972123268071828 >>> (n % 121)) &&& 1) == 0 ||
      ((97518889569044 >>> (n % 49)) &&& 1) == 0 ||
      n % 3 == 0 || n == 581348279983 || n == 579732315241 || n == 1734962297105) = true := by
  let ok (n : ℕ) : Bool :=
    ((8148144391005285016988360397337881831634947542028796747895439476759004665442650300411347220 >>> (n % 361)) &&& 1) == 0 ||
    ((115792089257536157030872009113906804341670038557337388307614906355974337003796 >>> (n % 289)) &&& 1) == 0 ||
    ((1464356143945632947783033575652480290101834876212 >>> (n % 169)) &&& 1) == 0 ||
    ((90875653180534790358972123268071828 >>> (n % 121)) &&& 1) == 0 ||
    ((97518889569044 >>> (n % 49)) &&& 1) == 0 ||
    n % 3 == 0 || n == 581348279983 || n == 579732315241 || n == 1734962297105
  let scan (a : ℕ) := (List.range 20).all fun b => (List.range 20).all fun c =>
    (List.range 20).all fun d =>
      let r := (585299972401 + 38724950915 * 2 ^ (a+1) + 157982275547 * 2 ^ (b+1) +
        230831102539 * 2 ^ (c+1) + 157761643401 * 2 ^ (d+1)) % 1170599944802
      ok r && ok (r + 1170599944802)
  have good : ∀ k : Fin 20, scan k.val = true := by
    intro k
    unfold scan ok
    fin_cases k <;> decide +kernel
  have x := good a
  have y := List.all_eq_true.mp x b.val (List.mem_range.mpr b.isLt)
  have z := List.all_eq_true.mp y c.val (List.mem_range.mpr c.isLt)
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp z d.val (List.mem_range.mpr d.isLt))
  change ok n = true
  let r := n % 1170599944802
  have res : ok r = true ∧ ok (r + 1170599944802) = true := by
    unfold r
    rw [eq]
    exact h
  have alt : n = r ∨ n = r + 1170599944802 := by unfold r; omega
  exact alt.elim (fun he => congrArg ok he |>.trans res.1)
    (fun he => congrArg ok he |>.trans res.2)

private lemma excluded (n : ℕ) (odd : Odd n) (lo : 2 ^ 32 ≤ n) (hi : n < 2 ^ 41)
    (h3 : ¬ 3 ∣ n) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ 5 ≤ q ∧ q < 2 ^ 14 ∧
      ∃ i : Fin 20, q ^ 2 ∣ n - 2 ^ (i.val + 1))
    (p5 : ℕ) (hl : 2 < p5) (hh : p5 < 2 ^ 14) (hd : p5 ^ 2 ∣ n - 32)
    (allp : ({7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) ⊆ s) : False := by
  have hit (q : ℕ) (hq : q ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ)) :
      ∃ i : Fin 20, n % (q ^ 2) = 2 ^ (i.val + 1) % (q ^ 2) := by
    obtain ⟨i, hi⟩ := (hs q (allp hq)).2.2.2
    exact ⟨i, square_res n lo q i hi⟩
  obtain ⟨i23, h23⟩ := hit 23 (by decide)
  obtain ⟨i29, h29⟩ := hit 29 (by decide)
  obtain ⟨i31, h31⟩ := hit 31 (by decide)
  obtain ⟨i37, h37⟩ := hit 37 (by decide)
  obtain ⟨i19, h19⟩ := hit 19 (by decide)
  obtain ⟨i17, h17⟩ := hit 17 (by decide)
  obtain ⟨i13, h13⟩ := hit 13 (by decide)
  obtain ⟨i11, h11⟩ := hit 11 (by decide)
  obtain ⟨i7, h7⟩ := hit 7 (by decide)
  have h := crt_filter n hi i23 i29 i31 i37 (root_eq n i23.val i29.val i31.val i37.val odd h23 h29 h31 h37)
  have b19 := inMask n 19 8148144391005285016988360397337881831634947542028796747895439476759004665442650300411347220 i19 h19 (by decide +kernel)
  change ((((8148144391005285016988360397337881831634947542028796747895439476759004665442650300411347220 : ℕ) >>> (n % 361)) &&& 1) == 0) = false at b19
  have b17 := inMask n 17 115792089257536157030872009113906804341670038557337388307614906355974337003796 i17 h17 (by decide +kernel)
  change ((((115792089257536157030872009113906804341670038557337388307614906355974337003796 : ℕ) >>> (n % 289)) &&& 1) == 0) = false at b17
  have b13 := inMask n 13 1464356143945632947783033575652480290101834876212 i13 h13 (by decide +kernel)
  change ((((1464356143945632947783033575652480290101834876212 : ℕ) >>> (n % 169)) &&& 1) == 0) = false at b13
  have b11 := inMask n 11 90875653180534790358972123268071828 i11 h11 (by decide +kernel)
  change ((((90875653180534790358972123268071828 : ℕ) >>> (n % 121)) &&& 1) == 0) = false at b11
  have b7 := inMask n 7 97518889569044 i7 h7 (by decide +kernel)
  change ((((97518889569044 : ℕ) >>> (n % 49)) &&& 1) == 0) = false at b7
  have hn : n % 3 ≠ 0 := fun he => h3 (Nat.dvd_of_mod_eq_zero he)
  simp only [b19, b17, b13, b11, b7, Bool.false_or, Bool.or_eq_true, beq_iff_eq, hn,
    false_or] at h
  exact endCases n (by tauto) p5 hl hh hd

-- Every shift is positive. Only one residue class of exponents
-- modulo six can be assigned to the prime 3.

private lemma many_indices (n : ℕ) :
    16 ≤ (Finset.univ.filter (fun i : Fin 20 => n % 9 ≠ 2 ^ (i.val + 1) % 9)).card := by
  have check : ∀ a : Fin 9, 16 ≤ (Finset.univ.filter
      (fun i : Fin 20 => a.val ≠ (2 : ℕ) ^ (i.val + 1) % 9)).card := by decide +kernel
  exact check ⟨n % 9, Nat.mod_lt _ (by decide)⟩

private lemma many_primes (n : ℕ) (lo : 2 ^ 32 ≤ n) (p : Fin 20 → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 2 < p i ∧ p i < 2 ^ 14 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1))
    (hu : ∀ i j, p i = p j → p i = 3 ∨ i = j) :
    ∃ s : Finset ℕ, 16 ≤ s.card ∧ ∀ q ∈ s, Nat.Prime q ∧ 5 ≤ q ∧ q < 2 ^ 14 ∧
      ∃ i : Fin 20, q ^ 2 ∣ n - 2 ^ (i.val + 1) := by
  let t := Finset.univ.filter (fun i : Fin 20 => n % 9 ≠ 2 ^ (i.val + 1) % 9)
  have h3 (i : Fin 20) (hi : i ∈ t) : p i ≠ 3 := by
    intro he
    have h := (hp i).2.2.2
    rw [he] at h
    have le : 2 ^ (i.val + 1) ≤ n := le_trans
      (Nat.pow_le_pow_right (by decide) (show i.val + 1 ≤ 32 by omega)) lo
    exact (Finset.mem_filter.mp hi).2 (Nat.ModEq.symm ((Nat.modEq_iff_dvd' le).mpr h))
  have inj : Set.InjOn p t := by
    intro i hi j _ hij
    exact (hu _ _ hij).resolve_left (h3 i hi)
  refine ⟨t.image p, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr inj]
    exact many_indices n
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨a, b, c, d⟩ := hp i
    have ne4 : p i ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ a)
    exact ⟨a, by have := h3 i hi; omega, c, i, d⟩

private lemma seven (n : ℕ) (lo : 2 ^ 32 ≤ n) (p : Fin 20 → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 2 < p i ∧ p i < 2 ^ 14 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1))
    (hu : ∀ i j, p i = p j → p i = 3 ∨ i = j)
    (odd : Odd n) (hi : n < 2 ^ 41) (h3 : ¬ 3 ∣ n) :
    7 ≤ ((Finset.Ico 41 (2 ^ 14)).filter fun q : ℕ =>
      q.Prime ∧ ∃ i : Fin 20, n % (q ^ 2) = 2 ^ (i.val + 1) % (q ^ 2)).card := by
  obtain ⟨s, cnt, hs⟩ := many_primes n lo p hp hu
  let A : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37}
  have lt : (s ∩ A).card < A.card := by
    apply Finset.card_lt_card
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro sub
    obtain ⟨_, hl, hh, hd⟩ := hp 4
    apply excluded n odd lo hi h3 s hs (p 4) hl hh hd
    intro q hq
    have mem : q ∈ A := Finset.mem_insert_of_mem hq
    exact (Finset.mem_inter.mp (sub mem)).1
  have diff : 7 ≤ (s \ A).card := by
    have card := Finset.card_sdiff_add_card_inter s A
    have size : A.card = 10 := by unfold A; decide
    omega
  apply diff.trans
  apply Finset.card_le_card
  intro q hq
  obtain ⟨mem, nm⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨pr, l, u, i, d⟩ := hs q mem
  have low : 41 ≤ q := by
    by_contra! small
    have incl : ∀ k : Fin 41, 5 ≤ k.val → k.val.Prime → k.val ∈ A := by
      unfold A
      decide +kernel
    exact nm (incl ⟨q, small⟩ l pr)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨low, u⟩, pr, i, square_res n lo q i d⟩

private lemma normalizeSix (n : ℕ) (lo : 2 ^ 32 ≤ n) (h3 : ¬ 3 ∣ n)
    (p : Fin 20 → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 2 < p i ∧ p i < 2 ^ 14 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1))
    (hu : ∀ i j, p i = p j → p i = 3 ∨ i = j) :
    ∃ q : Fin 6 → ℕ, Function.Injective q ∧ (∃ i, q i = 3) ∧
      ∀ i, (q i).Prime ∧ 2 < q i ∧ q i < 2 ^ 14 ∧ n ≡ 2 ^ (i.val + 1) [MOD q i ^ 2] := by
  have cycle : ∀ a : Fin 9, a.val % 3 ≠ 0 →
      ∃ k : Fin 6, ∀ j : Fin 6, a.val = (2 ^ (j.val + 1)) % 9 ↔ j = k := by decide +kernel
  have rem : n % 9 % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)]
    exact fun e => h3 (Nat.dvd_of_mod_eq_zero e)
  obtain ⟨k, hk⟩ := cycle ⟨n % 9, Nat.mod_lt _ (by decide)⟩ rem
  let f : Fin 6 → Fin 20 := Fin.castLE (by decide)
  let q (i : Fin 6) := if i = k then 3 else p (f i)
  have orig (i : Fin 6) : n ≡ 2 ^ (i.val + 1) [MOD p (f i) ^ 2] :=
    square_res n lo _ (f i) (hp (f i)).2.2.2
  have iff3 (i : Fin 6) : q i = 3 ↔ i = k := by
    constructor
    · intro e
      by_contra h
      have oh := orig i
      rw [show p (f i) = 3 from (if_neg h : q i = _).symm.trans e] at oh
      exact h ((hk i).mp oh)
    · intro e
      exact if_pos e
  refine ⟨q, ?_, ⟨k, (iff3 k).mpr rfl⟩, ?_⟩
  · intro i j eq
    by_cases hi : q i = 3
    · exact ((iff3 i).mp hi).trans ((iff3 j).mp (eq.symm.trans hi)).symm
    have hj : q j ≠ 3 := fun h => hi (eq.trans h)
    have ei : q i = p (f i) := if_neg (mt (iff3 i).mpr hi)
    have ej : q j = p (f j) := if_neg (mt (iff3 j).mpr hj)
    have eqf := (hu (f i) (f j) (ei.symm.trans (eq.trans ej))).resolve_left (ei ▸ hi)
    exact Fin.castLE_injective (by decide : 6 ≤ 20) eqf
  · intro i
    by_cases h : i = k
    · rw [(iff3 i).mpr h]
      exact ⟨by decide, by decide, by decide, (hk i).mpr h⟩
    · rw [show q i = p (f i) from if_neg h]
      exact ⟨(hp (f i)).1, (hp (f i)).2.1, (hp (f i)).2.2.1, orig i⟩

private lemma sixProd (q : Fin 6 → ℕ) (inj : Function.Injective q)
    (hp : ∀ i, (q i).Prime ∧ 2 < q i) :
    65155115025 ≤ ((List.finRange 6).map fun i => q i ^ 2).prod := by
  let A : Finset ℕ := {3,5,7,11,13,17}
  let B := Finset.univ.image q
  let f := fun p : ℕ => p ^ 2
  have card : A.card = B.card := by
    unfold B
    rw [Finset.card_image_of_injective _ inj]
    unfold A
    decide
  have eqB : B.prod f = ((List.finRange 6).map fun i => q i ^ 2).prod := by
    unfold B
    rw [Finset.prod_image inj.injOn, ← List.prod_toFinset _ (List.nodup_finRange 6),
      List.toFinset_finRange]
  have eqA : A.prod f = 65155115025 := by unfold A f; decide +kernel
  rw [← eqB, ← eqA, ← Finset.prod_inter_mul_prod_sdiff A B f,
    ← Finset.prod_inter_mul_prod_sdiff B A f, Finset.inter_comm B A]
  apply Nat.mul_le_mul_left
  have upper : ∀ x ∈ A, x ≤ 17 := by
    unfold A
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intros
    omega
  have lower (x : ℕ) (h : x ∈ B \ A) : 17 ≤ x := by
    obtain ⟨mem, nm⟩ := Finset.mem_sdiff.mp h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
    by_contra! he
    have incl : ∀ k : Fin 17, k.val.Prime → 2 < k.val → k.val ∈ A := by
      unfold A
      decide +kernel
    exact nm (incl ⟨q i, he⟩ (hp i).1 (hp i).2)
  calc
    _ ≤ ∏ _x ∈ A \ B, (17 : ℕ) ^ 2 :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun x hx =>
        Nat.pow_le_pow_left (upper x (Finset.mem_sdiff.mp hx).1) _
    _ = ∏ _x ∈ B \ A, (17 : ℕ) ^ 2 := by
      rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_comm card]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun x hx =>
      Nat.pow_le_pow_left (lower x hx) _

private lemma oneProd (q : Fin 6 → ℕ) (inj : Function.Injective q)
    (hp : ∀ i, (q i).Prime ∧ 2 < q i) (t k : Fin 6)
    (ht : q t = 3) (hk : 1024 ≤ q k) :
    2 ^ 41 ≤ ((List.finRange 6).map fun i => q i ^ 2).prod := by
  let b := fun t k i : Fin 6 => (if i = k then 1024 else if i = t then 3 else 5 : ℕ) ^ 2
  have low : ∀ t k : Fin 6, t ≠ k → 2 ^ 41 ≤ ((List.finRange 6).map (b t k)).prod := by
    unfold b
    decide +kernel
  refine (low t k (by intro he; rw [he] at ht; omega)).trans (List.prod_le_prod' ?_)
  intro i _
  apply Nat.pow_le_pow_left
  by_cases e : i = k
  · simpa [e] using hk
  by_cases h : i = t
  · simp [h, ht, show t ≠ k by omega]
  · have ne3 : q i ≠ 3 := fun e3 => h (inj (e3.trans ht.symm))
    have ne4 : q i ≠ 4 := fun e4 => (by decide : ¬ Nat.Prime 4) (e4 ▸ (hp i).1)
    have hl := (hp i).2
    simp only [if_neg e, if_neg h]
    omega

-- The gcd detects every prime square hit, even when some shifts
-- share prime divisors. A false positive only enlarges the bound.

private lemma prodDiv (s : Finset ℕ) (x : ℕ) (hp : ∀ p ∈ s, p.Prime)
    (hd : ∀ p ∈ s, p ∣ x) : (∏ p ∈ s, p) ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s miss ih =>
    have hq (q : ℕ) (hq : q ∈ s) : q.Prime := hp q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert miss]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hd p (Finset.mem_insert_self _ _))
      (ih hq (fun q mem => hd q (Finset.mem_insert_of_mem mem)))
    apply Nat.coprime_prod_right_iff.mpr
    intro q mem
    exact (Nat.coprime_primes (hp p (Finset.mem_insert_self _ _)) (hq q mem)).mpr
      (fun e => miss (e.symm ▸ mem))

private lemma lift_square (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime)
    (D q : ℕ) (mem : q ∈ P) (d : q ^ 2 ∣ D) :
    let g := Nat.gcd (∏ p ∈ P, p) D
    q ∣ Nat.gcd g (D / g) := by
  let Q := ∏ p ∈ P, p
  let g := Nat.gcd Q D
  have hq := pr q mem
  have gD : g ∣ D := Nat.gcd_dvd_right _ _
  have qg : q ∣ g := Nat.dvd_gcd (Finset.dvd_prod_of_mem (fun p => p) mem)
    (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) d)
  apply Nat.dvd_gcd qg
  obtain ⟨t, eq⟩ := qg
  have div : q * t ∣ q * (∏ p ∈ P.erase q, p) := by
    rw [← eq, Finset.mul_prod_erase P (fun p => p) mem]
    exact Nat.gcd_dvd_left _ _
  have cop : q.Coprime (∏ p ∈ P.erase q, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    obtain ⟨ne, hm⟩ := Finset.mem_erase.mp h
    exact (Nat.coprime_primes hq (pr p hm)).mpr ne.symm
  have no : ¬ q ∣ t := fun h => hq.coprime_iff_not_dvd.mp cop
    (dvd_trans h (Nat.dvd_of_mul_dvd_mul_left hq.pos div))
  have dv : q * q ∣ q * (t * (D / g)) := by
    rw [← Nat.mul_assoc, ← eq, Nat.mul_div_cancel' gD, ← pow_two]
    exact d
  exact (hq.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hq.pos dv)).resolve_left no

private lemma screen_lower (n : ℕ) (lo : 2 ^ 32 ≤ n) :
    let S := (Finset.Ico 41 (2 ^ 14)).filter fun q : ℕ =>
      q.Prime ∧ ∃ i : Fin 20, n % (q ^ 2) = 2 ^ (i.val + 1) % (q ^ 2)
    (∏ p ∈ S, p) ≤
    (let Q := ∏ p ∈ (Finset.Ico 41 (2 ^ 14)).filter Nat.Prime, p
     let D := ∏ i : Fin 20, (n - 2 ^ (i.val + 1))
     let g := Nat.gcd Q D
     Nat.gcd g (D / g)) := by
  let P := (Finset.Ico 41 (2 ^ 14)).filter Nat.Prime
  let D := ∏ i : Fin 20, (n - 2 ^ (i.val + 1))
  have pr : ∀ q ∈ P, q.Prime := fun _ h => (Finset.mem_filter.mp h).2
  have pos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p h => (pr p h).pos)
  dsimp only
  refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left D pos)) ?_
  apply prodDiv _ _ (fun _ h => (Finset.mem_filter.mp h).2.1)
  intro q hq
  obtain ⟨mem, prime, i, eq⟩ := Finset.mem_filter.mp hq
  have le : 2 ^ (i.val + 1) ≤ n := le_trans
    (Nat.pow_le_pow_right (by decide) (show i.val + 1 ≤ 32 by omega)) lo
  have dvd : q ^ 2 ∣ n - 2 ^ (i.val + 1) := (Nat.modEq_iff_dvd' le).mp eq.symm
  exact lift_square P pr D q (Finset.mem_filter.mpr ⟨mem,prime⟩)
    (dvd_trans dvd (Finset.dvd_prod_of_mem (fun j : Fin 20 => n - 2 ^ (j.val + 1))
      (Finset.mem_univ i)))

private lemma least_primes (A S : Finset ℕ) (t : ℕ)
    (small : ∀ x ∈ A, x ≤ t)
    (incl : ∀ x : Fin t, 41 ≤ x.val → x.val.Prime → x.val ∈ A)
    (hp : ∀ p ∈ S, 41 ≤ p ∧ p.Prime) (cnt : A.card ≤ S.card) :
    (∏ p ∈ A, p) ≤ ∏ p ∈ S, p := by
  obtain ⟨T, sub, card⟩ := Finset.exists_subset_card_eq cnt
  have hT (p : ℕ) (h : p ∈ T \ A) : t ≤ p := by
    obtain ⟨mem, nm⟩ := Finset.mem_sdiff.mp h
    by_contra! e
    obtain ⟨l, pr⟩ := hp p (sub mem)
    exact nm (incl ⟨p,e⟩ l pr)
  apply le_trans _ (Nat.le_of_dvd (Finset.prod_pos (fun i h => (hp i h).2.pos))
    (Finset.prod_dvd_prod_of_subset T S (fun x => x) sub))
  rw [← Finset.prod_inter_mul_prod_sdiff A T (fun p => p),
    ← Finset.prod_inter_mul_prod_sdiff T A (fun p => p), Finset.inter_comm T A]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _x ∈ A \ T, t := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      fun x hx => small x (Finset.mem_sdiff.mp hx).1
    _ = ∏ _x ∈ T \ A, t := by
      rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_comm card.symm]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hT

private lemma lower5 (S : Finset ℕ) (hp : ∀ p ∈ S, 41 ≤ p ∧ p.Prime)
    (cnt : 5 ≤ S.card) : 259106347 ≤ ∏ p ∈ S, p := by
  let A : Finset ℕ := {41, 43, 47, 53, 59}
  have e : (∏ p ∈ A, p) = 259106347 := by unfold A; decide +kernel
  rw [← e]
  apply least_primes A S 59 _ _ hp
  · rwa [show A.card = 5 by unfold A; decide]
  · unfold A
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intros
    omega
  · unfold A
    decide +kernel

private lemma lower6 (S : Finset ℕ) (hp : ∀ p ∈ S, 41 ≤ p ∧ p.Prime)
    (cnt : 6 ≤ S.card) : 15805487167 ≤ ∏ p ∈ S, p := by
  let A : Finset ℕ := {41, 43, 47, 53, 59, 61}
  have e : (∏ p ∈ A, p) = 15805487167 := by unfold A; decide +kernel
  rw [← e]
  apply least_primes A S 61 _ _ hp
  · rwa [show A.card = 6 by unfold A; decide]
  · unfold A
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intros
    omega
  · unfold A
    decide +kernel

private lemma lower7 (S : Finset ℕ) (hp : ∀ p ∈ S, 41 ≤ p ∧ p.Prime)
    (cnt : 7 ≤ S.card) : 1058967640189 ≤ ∏ p ∈ S, p := by
  let A : Finset ℕ := {41, 43, 47, 53, 59, 61, 67}
  have e : (∏ p ∈ A, p) = 1058967640189 := by unfold A; decide +kernel
  rw [← e]
  apply least_primes A S 67 _ _ hp
  · rwa [show A.card = 7 by unfold A; decide]
  · unfold A
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intros
    omega
  · unfold A
    decide +kernel

-- Each pair is a candidate n and a zero-based index i. The checked
-- difference n - 2^(i+1) has no odd square divisor in the given range.

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4096 in
private lemma exceptions (n : ℕ) (p : Fin 20 → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 2 < p i ∧ p i < 2 ^ 14 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) :
    n ∉ [186189732641, 359497837391, 712759501969, 743274975499, 827585695021,
      895823619719, 940515181327, 958173799819, 1411550667121, 1431494780459,
      1558268362915, 1590451399165, 1743090645155, 1798353390259, 1813543272097,
      2030039725417, 2109998459993, 976207984397, 1415868883883, 1715428085147] ∧
    n ∉ [42468893029, 113897471227, 138607231397, 159167813639, 239143929889,
      564456819929, 612735139057, 668961641629, 715350763289, 831871006157,
      941377810507, 1023808613479, 1044075685531, 1090645304429, 1130512090891,
      1234053322727, 1319584626655, 1361585745329, 1394734216807, 1435243338889,
      1452476725121, 1645068338591, 1698547930439, 1848294299783, 1955187660611,
      2016439277341, 2040722654447, 2047031815889, 2148027664441, 147157989281,
      901870857485, 1395037256057, 2183450583689] := by
  let casesList : List (ℕ × Fin 20) :=
    [(186189732641, 8), (359497837391, 8), (712759501969, 8), (743274975499, 8), (827585695021, 8),
      (895823619719, 8), (940515181327, 8), (958173799819, 8), (1411550667121, 8), (1431494780459, 8),
      (1558268362915, 8), (1590451399165, 8), (1743090645155, 8), (1798353390259, 8), (1813543272097, 8),
      (2030039725417, 8), (2109998459993, 8), (976207984397, 3), (1415868883883, 3), (1715428085147, 3)] ++
    [(42468893029, 8), (113897471227, 8), (138607231397, 8), (159167813639, 8), (239143929889, 8),
      (564456819929, 8), (612735139057, 8), (668961641629, 8), (715350763289, 8), (831871006157, 8),
      (941377810507, 8), (1023808613479, 8), (1044075685531, 8), (1090645304429, 8), (1130512090891, 8),
      (1234053322727, 8), (1319584626655, 8), (1361585745329, 8), (1394734216807, 8), (1435243338889, 8),
      (1452476725121, 8), (1645068338591, 8), (1698547930439, 8), (1848294299783, 8), (1955187660611, 8),
      (2016439277341, 8), (2040722654447, 8), (2047031815889, 8), (2148027664441, 8), (147157989281, 6),
      (901870857485, 6), (1395037256057, 6), (2183450583689, 6)]
  have ok : (casesList.all fun z =>
      (List.range 64).all fun a => (List.range 128).all fun b =>
        (z.1 - 2 ^ (z.2.val + 1)) % ((2 * (128 * a + b) + 3) ^ 2) != 0) = true := by
    unfold casesList
    simp only [List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_eq_true]
    repeat' first | apply And.intro | decide +kernel
  have out : n ∉ casesList.map Prod.fst := by
    intro mem
    obtain ⟨⟨m, i⟩, pair, e⟩ := List.mem_map.mp mem
    change m = n at e
    subst m
    obtain ⟨pr, hl, hu, hd⟩ := hp i
    obtain ⟨k, hk⟩ := pr.odd_of_ne_two (by omega)
    have row := List.all_eq_true.mp ok (n, i) pair
    have a := List.all_eq_true.mp row ((k-1)/128) (List.mem_range.mpr (by omega))
    have b := List.all_eq_true.mp a ((k-1)%128) (List.mem_range.mpr (by omega))
    rw [show 2 * (128 * ((k-1)/128) + (k-1)%128) + 3 = p i by omega,
      Nat.mod_eq_zero_of_dvd hd] at b
    contradiction
  have eq : casesList.map Prod.fst =
    [186189732641, 359497837391, 712759501969, 743274975499, 827585695021,
      895823619719, 940515181327, 958173799819, 1411550667121, 1431494780459,
      1558268362915, 1590451399165, 1743090645155, 1798353390259, 1813543272097,
      2030039725417, 2109998459993, 976207984397, 1415868883883, 1715428085147] ++
    [42468893029, 113897471227, 138607231397, 159167813639, 239143929889,
      564456819929, 612735139057, 668961641629, 715350763289, 831871006157,
      941377810507, 1023808613479, 1044075685531, 1090645304429, 1130512090891,
      1234053322727, 1319584626655, 1361585745329, 1394734216807, 1435243338889,
      1452476725121, 1645068338591, 1698547930439, 1848294299783, 1955187660611,
      2016439277341, 2040722654447, 2047031815889, 2148027664441, 147157989281,
      901870857485, 1395037256057, 2183450583689] := by
    unfold casesList
    decide +kernel
  rw [eq, List.mem_append, not_or] at out
  exact out

def H1 : Prop :=
  ∀ (i j : Fin 6), i < j → ∀ (p q : ℕ), p.Prime → q.Prime →
    1024 ≤ p → p < 2 ^ 14 → 1024 ≤ q → q < 2 ^ 14 →
    ∀ co : (p ^ 2).Coprime (q ^ 2), ∀ t : Fin 2,
    let r := (Nat.chineseRemainder co (2 ^ (i.val + 1)) (2 ^ (j.val + 1))).val
    let n := r + p ^ 2 * q ^ 2 * t.val
    Odd n → 2 ^ 32 ≤ n → n < 2 ^ 41 → ¬ 3 ∣ n →
    p * q * 259106347 ≤
      (let Q := ∏ p ∈ (Finset.Ico 41 (2 ^ 14)).filter Nat.Prime, p
       let D := ∏ i : Fin 20, (n - 2 ^ (i.val + 1))
       let g := Nat.gcd Q D
       Nat.gcd g (D / g)) →
    n ∈ [186189732641, 359497837391, 712759501969, 743274975499, 827585695021,
      895823619719, 940515181327, 958173799819, 1411550667121, 1431494780459,
      1558268362915, 1590451399165, 1743090645155, 1798353390259, 1813543272097,
      2030039725417, 2109998459993, 976207984397, 1415868883883, 1715428085147]

def H2 : Prop :=
  ∀ q : Fin 6 → ℕ, Function.Injective q → (∃ i, q i = 3) →
    (∀ i, (q i).Prime ∧ 2 < q i ∧ q i < 2 ^ 14) →
    ∀ k, 1024 ≤ q k → (∀ i, i ≠ k → q i < 1024) →
    ∀ co : (List.finRange 6).Pairwise (Function.onFun Nat.Coprime (fun i => q i ^ 2)),
    let n := (Nat.chineseRemainderOfList (fun i => 2 ^ (i.val + 1))
      (fun i => q i ^ 2) (List.finRange 6) co).val
    Odd n → 2 ^ 32 ≤ n → n < 2 ^ 41 → ¬ 3 ∣ n →
    (let Q := ∏ p ∈ (Finset.Ico 41 (2 ^ 14)).filter Nat.Prime, p
     let D := ∏ i : Fin 20, (n - 2 ^ (i.val + 1))
     let g := Nat.gcd Q D
     Nat.gcd g (D / g)) < q k * 15805487167

def H3 : Prop :=
  ∀ q : Fin 6 → ℕ, Function.Injective q → (∃ i, q i = 3) →
    (∀ i, (q i).Prime ∧ 2 < q i ∧ q i < 1024) →
    ∀ co : (List.finRange 6).Pairwise (Function.onFun Nat.Coprime (fun i => q i ^ 2)),
    ∀ t : Fin 34,
    let r := (Nat.chineseRemainderOfList (fun i => 2 ^ (i.val + 1))
      (fun i => q i ^ 2) (List.finRange 6) co).val
    let n := r + ((List.finRange 6).map fun i => q i ^ 2).prod * t.val
    Odd n → 2 ^ 32 ≤ n → n < 2 ^ 41 → ¬ 3 ∣ n →
    1058967640189 ≤
      (let Q := ∏ p ∈ (Finset.Ico 41 (2 ^ 14)).filter Nat.Prime, p
       let D := ∏ i : Fin 20, (n - 2 ^ (i.val + 1))
       let g := Nat.gcd Q D
       Nat.gcd g (D / g)) →
    n ∈ [42468893029, 113897471227, 138607231397, 159167813639, 239143929889,
      564456819929, 612735139057, 668961641629, 715350763289, 831871006157,
      941377810507, 1023808613479, 1044075685531, 1090645304429, 1130512090891,
      1234053322727, 1319584626655, 1361585745329, 1394734216807, 1435243338889,
      1452476725121, 1645068338591, 1698547930439, 1848294299783, 1955187660611,
      2016439277341, 2040722654447, 2047031815889, 2148027664441, 147157989281,
      901870857485, 1395037256057, 2183450583689]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H2_R1.H1 := by
  intro pair one small n odd lo hi h3 p family hu
  have many := seven n lo p family hu odd hi h3
  have out := exceptions n p family
  obtain ⟨q, inj, has3, hp⟩ := normalizeSix n lo h3 p family hu
  let S := (Finset.Ico 41 (2 ^ 14)).filter fun q : ℕ =>
      q.Prime ∧ ∃ i : Fin 20, n % (q ^ 2) = 2 ^ (i.val + 1) % (q ^ 2)
  have hS (p : ℕ) (h : p ∈ S) : 41 ≤ p ∧ p.Prime := by
    obtain ⟨mem, prime, _⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Ico.mp mem).1, prime⟩
  have member (i : Fin 6) (large : 1024 ≤ q i) : q i ∈ S := by
    obtain ⟨pr, _, u, eq⟩ := hp i
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, u⟩, pr, i.castLE (by decide), eq⟩
  have lower := screen_lower n lo
  change 7 ≤ S.card at many
  have pq (i : Fin 6) : (q i).Prime ∧ 2 < q i := ⟨(hp i).1, (hp i).2.1⟩
  have ne (i : Fin 6) : q i ^ 2 ≠ 0 := pow_ne_zero _ (hp i).1.ne_zero
  have cp {i j : Fin 6} (h : i ≠ j) : (q i ^ 2).Coprime (q j ^ 2) :=
    (((Nat.coprime_primes (hp i).1 (hp j).1).mpr (fun eq => h (inj eq))).pow_left 2).pow_right 2
  by_cases two : ∃ i j, i < j ∧ 1024 ≤ q i ∧ 1024 ≤ q j
  · obtain ⟨i,j,lt,li,lj⟩ := two
    let d := q i ^ 2 * q j ^ 2
    have bound : 2 ^ 40 ≤ d := by
      change 1024 ^ 2 * 1024 ^ 2 ≤ d
      exact Nat.mul_le_mul (Nat.pow_le_pow_left li 2) (Nat.pow_le_pow_left lj 2)
    have idx : n / d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have co := cp lt.ne
    have eq := Nat.chineseRemainder_modEq_unique co (hp i).2.2.2 (hp j).2.2.2
    have lim := Nat.chineseRemainder_lt_mul co (2 ^ (i.val + 1)) (2 ^ (j.val + 1))
      (ne i) (ne j)
    have r := ((Nat.mod_modEq n d).trans eq).eq_of_lt_of_lt (Nat.mod_lt n (by omega)) lim
    have checked := pair i j lt (q i) (q j) (hp i).1 (hp j).1 li (hp i).2.2.1
      lj (hp j).2.2.1 co ⟨n / d, idx⟩
    dsimp only at checked
    rw [← r, show q i ^ 2 * q j ^ 2 = d from rfl, Nat.mod_add_div] at checked
    have mi := member i li
    have mj : q j ∈ S.erase (q i) := Finset.mem_erase.mpr
      ⟨fun e => lt.ne (inj e.symm), member j lj⟩
    have rem := lower5 ((S.erase (q i)).erase (q j))
      (fun p h => hS p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
      (by rw [Finset.card_erase_of_mem mj, Finset.card_erase_of_mem mi]; omega)
    have le : q i * q j * 259106347 ≤ ∏ p ∈ S, p := by
      rw [← Finset.mul_prod_erase S (fun p => p) mi,
        ← Finset.mul_prod_erase (S.erase (q i)) (fun p => p) mj, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rem)
    exact out.1 (checked odd lo hi h3 (le.trans lower))
  let m := fun i => q i ^ 2
  let a : Fin 6 → ℕ := fun i => 2 ^ (i.val + 1)
  let l := List.finRange 6
  let d := (l.map m).prod
  have co : l.Pairwise (Function.onFun Nat.Coprime m) :=
    List.Pairwise.imp (fun {_ _} h => cp h) (List.nodup_finRange 6)
  have eq := Nat.chineseRemainderOfList_modEq_unique a m l co
    (z := n) (fun i _ => (hp i).2.2.2)
  have lim := Nat.chineseRemainderOfList_lt_prod a m l co (fun i _ => ne i)
  by_cases big : ∃ k, 1024 ≤ q k
  · obtain ⟨k, hk⟩ := big
    have only (i : Fin 6) (hne : i ≠ k) : q i < 1024 := by
      by_contra! ge
      rcases lt_or_gt_of_ne hne with lt | gt
      · exact two ⟨i,k,lt,ge,hk⟩
      · exact two ⟨k,i,gt,hk,ge⟩
    have checked := one q inj has3 (fun i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1⟩)
      k hk only co
    obtain ⟨t, ht⟩ := has3
    have r := eq.eq_of_lt_of_lt (hi.trans_le (oneProd q inj pq t k ht hk)) lim
    dsimp only at checked
    rw [← r] at checked
    have mk := member k hk
    have rem := lower6 (S.erase (q k)) (fun p h => hS p (Finset.mem_of_mem_erase h))
      (by rw [Finset.card_erase_of_mem mk]; omega)
    have le : q k * 15805487167 ≤ ∏ p ∈ S, p := by
      rw [← Finset.mul_prod_erase S (fun p => p) mk]
      exact Nat.mul_le_mul_left _ rem
    exact (Nat.not_lt_of_ge (le.trans lower)) (checked odd lo hi h3)
  · have bound : 65155115025 ≤ d := sixProd q inj pq
    have idx : n / d < 34 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have r := ((Nat.mod_modEq n d).trans eq).eq_of_lt_of_lt (Nat.mod_lt n (by omega)) lim
    have checked := small q inj has3
      (fun i => ⟨(hp i).1, (hp i).2.1, lt_of_not_ge (fun h => big ⟨i,h⟩)⟩) co ⟨n / d, idx⟩
    dsimp only at checked
    rw [← r, show ((List.finRange 6).map fun i => q i ^ 2).prod = d from rfl,
      Nat.mod_add_div] at checked
    exact out.2 (checked odd lo hi h3 ((lower7 S hS many).trans lower))

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H2_R1_H1_R1
