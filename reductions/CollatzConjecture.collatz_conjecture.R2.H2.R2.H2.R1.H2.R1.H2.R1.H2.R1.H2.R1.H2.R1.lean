import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Terras-Everett 2-adic parity-vector lifting reduction of step
CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.

The five surviving residue classes mod 256 split into two affine-collapsed families
after their forced 8-halving prefixes:
- {91, 111, 155} all complete 8 halvings in 14 steps (odd exponent 6, debt 26), collapsing
  to a single shared post-prefix state y = collatzStep^[14] n. Lifting y to mod 2^15 = 32768
  (i.e. n mod 2^23 = 8388608, within m <= 37 steps) permanently discharges 33.49% of all
  2^18-surviving infinite residue classes inline (leaving 5810 of 8736 classes in y mod 32768,
  split across H1 and H2).
- {103, 127} both complete 8 halvings in 15 steps (odd exponent 7, debt 53), collapsing
  to y = collatzStep^[15] n. Lifting y to mod 2^13 = 8192 (i.e. n mod 2^21 = 2097152,
  within m <= 34 steps) permanently discharges 20.92% of all 2^18-surviving infinite
  residue classes inline (leaving 3587 of 4536 classes in y mod 8192, split across H3 and H4).

Overall, 26.19% of the surviving infinite residue classes from the 2^18 parent mask are
permanently proved inside main via modular parity-vector walks, leaving four strictly smaller
infinite residue-class targets H1..H4.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.lean
-- Credit: @Bytes007

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 10400 < n → n % 3 ≠ 2 → n % 256 ∈ ([91, 111, 155] : List ℕ) →
    let y := collatzStep^[14] n
    let L : List ℕ := [7,9,18,19,25,27,31,39,41,47,54,55,57,62,63,71,73,78,79,82,83,91,94,95,97,103,105,107,110,111,121,123,125,126,127,129,137,139,142]
    y % 256 ∈ L →
    Nat.testBit 0x14c444c584cd45c5908d05c594cd45458b8b211a0b8b299a8a8a2988898b099adb7ddddddb19dbdfdb755f5fda7ddfdf08d05c594cd454514c444c584cd45c59fffdfffffffd7ffffffcfffffffdddfdefedbaafafed3eefefedbeeeeeed8ced45c5908d05c594cd454514c444c584cd299a8a8a2988898b099a8b8b211a0b8bfbfb6fbbbbbb633b7bfb6eabebfb4fbb9dbdfdb755f5fda7ddfdfdb7ddddddb13515145311131613351716423417165371653351514531113161335171642341d05c594cd454514c444c584cd45c5908fff9fffffffbbbfbfffbfffffffaffff9a8a8a2988898b099a8b8b211a0b8b291613351716423417165335151453111316133517164234171653351514531113b19dbdfdb755f5fda7ddfdfdb7ddddddb6eabebfb4fbbfbfb6fbbbbbb633b7bfb6eabebfb4fbbfbfb6fbbbbbb633b7bf2262c266a2e2c84682e2ca66a2a28a622262c266a2e2c84682e2ca66a2a28a62716423417165335151453111316133516fbbbbbb633b7bfb6eabebfb4fbbfbfbfb4fbbfbfb6fbbbbbb633b7bfb6eabebfb4fbbfbfb6fbbbbbb633b7bfb6eabeb6a2e2c84682e2ca66a2a28a622262c267f6df777776c676f7f6dd57d7f69f77f7f6df777776c676f7f6dd57d7f69f77f7d7f69f77f7f6df777776c676f7f6dd569f77f7f6df777776c676f7f6dd57d7f0b8b299a8a8a2988898b099a8b8b211adbdfdb755f5fda7ddfdfdb7ddddddb19fffffbbbfbfffbfffffffafffffff9ff98b099a8b8b211a0b8b299a8a8a29888a28a622262c266a2e2c84682e2ca66a2a28a622262c266a2e2c84682e2ca66a211a0b8b299a8a8a2988898b099a8b8b22c84682e2ca66a2a28a622262c266a2e (128 * L.idxOf (y % 256) + y % 32768 / 256) = true →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H2 : Prop :=
  ∀ n : ℕ, 10400 < n → n % 3 ≠ 2 → n % 256 ∈ ([91, 111, 155] : List ℕ) →
    let y := collatzStep^[14] n
    let L : List ℕ := [143,155,157,158,159,161,167,169,171,175,182,183,187,189,190,191,199,206,207,210,211,214,215,219,222,223,225,231,233,235,239,242,243,246,247,249,251,253,254,255]
    y % 256 ∈ L →
    Nat.testBit 0xfffffffefffffffffffffffffffffffffffffffafffffff9fffffffbbbfbfffbeefefedbeeeeeed8cedefedbaafafed3ddb19dbdfdb755f5fda7ddfdfdb7dddd8b211a0b8b299a8a8a2988898b099a8ba2e2c84682e2ca66a2a28a622262c266a2e2c84682e2ca66a2a28a622262c26694cd454514c444c584cd45c5908d05c594cd454514c444c584cd45c5908d05c5ff7fffffff5fffffff3fffffff777f7fbbbbb633b7bfb6eabebfb4fbbfbfb6fbbeeeeeed8cedefedbaafafed3eefefed9f77f7f6df777776c676f7f6dd57d7f6b19dbdfdb755f5fda7ddfdfdb7ddddddebfb4fbbfbfb6fbbbbbb633b7bfb6eabebfb4fbbfbfb6fbbbbbb633b7bfb6eabcd454514c444c584cd45c5908d05c5948b099a8b8b211a0b8b299a8a8a2988898b099a8b8b211a0b8b299a8a8a298889988898b099a8b8b211a0b8b299a8a8a2988898b099a8b8b211a0b8b299a8a8a2d57d7f69f77f7f6df777776c676f7f6dd57d7f69f77f7f6df777776c676f7f6d1a0b8b299a8a8a2988898b099a8b8b21fffffe7ffffffeeefefffefffffffebf099a8b8b211a0b8b299a8a8a2988898b099a8b8b211a0b8b299a8a8a2988898b171653351514531113161335171642346423417165335151453111316133517164234171653351514531113161335171316133517164234171653351514531114682e2ca66a2a28a622262c266a2e2c8ffffcfffffffdddfdfffdfffffffd7ffddddddb19dbdfdb755f5fda7ddfdfdb716533515145311131613351716423417f7fffffff5fffffff3fffffff777f7ff22262c266a2e2c84682e2ca66a2a28a622262c266a2e2c84682e2ca66a2a28a6f6df777776c676f7f6dd57d7f69f77f714c444c584cd45c5908d05c594cd4545 (128 * L.idxOf (y % 256) + y % 32768 / 256) = true →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H3 : Prop :=
  ∀ n : ℕ, 10400 < n → n % 3 ≠ 2 → n % 256 ∈ ([103, 127] : List ℕ) →
    let y := collatzStep^[15] n
    let L : List ℕ := [1,2,3,4,5,6,7,9,11,12,13,14,15]
    y % 32 ∈ L →
    Nat.testBit 0xdefeeffbcedffffbfefffefbdaffdefefcffeefafefbe7febeffeeefdefffffefc7ccd59cc7d7d59f47d7c59f0dd7c5cf455cc58fcd94d5c34fdc44dfcddfd5cac288c0c8828280ca4282c0ca4882c08a4008c08a8880c0820a8840ca888ac08ac288c0c8828280ca4282c0ca4882c08a4008c08a8880c0820a8840ca888ac08b3e8faf8b3e1baf8b9e8ab98b1f9b29ab869fb889bf9bbfab9f8f99ab398fafaf9ffafbffbbbf7bfffffb7bfbbfef3b7fffeffbfffbef6bff7bfbf3ffbbebfbeeefdefffffedefeeffbcedffffbfefffefbdaffdefefcffeefafefbe7febeffeb02290023022a220302082a21032a222b022b0a2303220a0a03290a0b0329220b02290023022a220302082a21032a222b022b0a2303220a0a03290a0b0329220b02290023022a220302082a21032a222b022b0a2303220a0a03290a0b032922040604105442065444560456144606441414065214160652441604520046045444060410544206544456045614460644141406521416065244160452004604544889bf9bbfab9f8f99ab398fafab3e8faf8b3e1baf8b9e8ab98b1f9b29ab869fb (256 * L.idxOf (y % 32) + y % 8192 / 32) = true →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H4 : Prop :=
  ∀ n : ℕ, 10400 < n → n % 3 ≠ 2 → n % 256 ∈ ([103, 127] : List ℕ) →
    let y := collatzStep^[15] n
    let L : List ℕ := [17,18,19,22,23,24,25,26,27,28,29,30,31]
    y % 32 ∈ L →
    Nat.testBit 0xfbfbfffffffdfffffbfffbffffbffffffffffefffffffffffbfffffffbfffffffbdaffdefefcffeefafefbe7febeffeeefdefffffedefeeffbcedffffbfefffef99ab398fafab3e8faf8b3e1baf8b9e8ab98b1f9b29ab869fb889bf9bbfab9f8f99ab398fafab3e8faf8b3e1baf8b9e8ab98b1f9b29ab869fb889bf9bbfab9f8ddf5fdf7cffd7dffdddfbdfffffdbdfddff79dbffff7fdfffdf7b5ffbdfdf9ffc8828280ca4282c0ca4882c08a4008c08a8880c0820a8840ca888ac08ac288c08b3e1baf8b9e8ab98b1f9b29ab869fb889bf9bbfab9f8f99ab398fafab3e8fafc8828280ca4282c0ca4882c08a4008c08a8880c0820a8840ca888ac08ac288c0e7a2ae62c7e6ca6ae1a7ee226fe6efeae7e3e66ace63ebeacfa3ebe2cf86ebe2e7a2ae62c7e6ca6ae1a7ee226fe6efeae7e3e66ace63ebeacfa3ebe2cf86ebe2d5c34fdc44dfcddfd5cfc7ccd59cc7d7d59f47d7c59f0dd7c5cf455cc58fcd94d5c34fdc44dfcddfd5cfc7ccd59cc7d7d59f47d7c59f0dd7c5cf455cc58fcd945442065444560456144606441414065214160652441604520046045444060410 (256 * L.idxOf (y % 32) + y % 8192 / 32) = true →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

section Helpers

private lemma collatzStep_mod_even {m q b : ℕ} (hm : m % 2 = 0) (hb : b % 2 = 0) :
    collatzStep (m * q + b) = (m / 2) * q + b / 2 := by
  have hm2 : m = 2 * (m / 2) := by omega
  have hmq : m * q = 2 * ((m / 2) * q) := by
    calc m * q = (2 * (m / 2)) * q := by rw [← hm2]
      _ = 2 * ((m / 2) * q) := by ring
  unfold collatzStep
  have hev : Even (m * q + b) := by rw [Nat.even_iff, hmq]; omega
  rw [if_pos hev, hmq]
  omega

private lemma collatzStep_mod_odd {m q b : ℕ} (hm : m % 2 = 0) (hb : b % 2 = 1) :
    collatzStep (m * q + b) = m * (3 * q + (3 * b + 1) / m) + (3 * b + 1) % m := by
  have hm2 : m = 2 * (m / 2) := by omega
  have hmq : m * q = 2 * ((m / 2) * q) := by
    calc m * q = (2 * (m / 2)) * q := by rw [← hm2]
      _ = 2 * ((m / 2) * q) := by ring
  unfold collatzStep
  have hnev : ¬ Even (m * q + b) := by rw [Nat.even_iff, hmq]; omega
  rw [if_neg hnev]
  have hdiv : m * ((3 * b + 1) / m) + (3 * b + 1) % m = 3 * b + 1 := Nat.div_add_mod (3 * b + 1) m
  calc 3 * (m * q + b) + 1 = m * (3 * q) + (3 * b + 1) := by ring
    _ = m * (3 * q) + (m * ((3 * b + 1) / m) + (3 * b + 1) % m) := by rw [hdiv]
    _ = m * (3 * q + (3 * b + 1) / m) + (3 * b + 1) % m := by ring

private lemma evens_succ (n m : ℕ) :
    ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
      ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card +
        (if collatzStep^[m] n % 2 = 0 then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private def prefixEv : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, e => some e
  | s + 1, mod2, b, e =>
    if mod2 % 2 = 1 then none
    else if b % 2 = 0 then prefixEv s (mod2 / 2) (b / 2) (e + 1)
    else prefixEv s mod2 ((3 * b + 1) % mod2) e

private lemma prefixEv_sound (n : ℕ) : ∀ s mod2 b e m q res,
    prefixEv s mod2 b e = some res →
    collatzStep^[m] n = mod2 * q + b →
    ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e →
    ((Finset.range (m + s)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = res
  | 0, _, _, e, m, _, res, h, _, hev => by
    simp [prefixEv] at h
    subst h; simpa using hev
  | s + 1, mod2, b, e, m, q, res, h, hit, hev => by
    have hm0 : mod2 % 2 = 0 := by
      by_contra hc
      have : mod2 % 2 = 1 := by omega
      simp [prefixEv, this] at h
    have hm1 : ¬ mod2 % 2 = 1 := by omega
    have hpar : collatzStep^[m] n % 2 = b % 2 := by
      rw [hit]
      have hm2 : mod2 = 2 * (mod2 / 2) := by omega
      have hmq : mod2 * q = 2 * ((mod2 / 2) * q) := by
        calc mod2 * q = (2 * (mod2 / 2)) * q := by rw [← hm2]
          _ = 2 * ((mod2 / 2) * q) := by ring
      rw [hmq]; omega
    simp only [prefixEv, hm1, if_false] at h
    by_cases hb : b % 2 = 0
    · rw [if_pos hb] at h
      have hev' : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e + 1 := by
        rw [evens_succ, hev, hpar, if_pos hb]
      have hit' : collatzStep^[m + 1] n = (mod2 / 2) * q + b / 2 := by
        rw [Function.iterate_succ_apply', hit, collatzStep_mod_even hm0 hb]
      have := prefixEv_sound n s (mod2 / 2) (b / 2) (e + 1) (m + 1) q res h hit' hev'
      rwa [show m + 1 + s = m + (s + 1) by omega] at this
    · rw [if_neg hb] at h
      have hb1 : b % 2 = 1 := by omega
      have hev' : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e := by
        rw [evens_succ, hev, hpar, if_neg hb]; omega
      have hit' : collatzStep^[m + 1] n = mod2 * (3 * q + (3 * b + 1) / mod2) + (3 * b + 1) % mod2 := by
        rw [Function.iterate_succ_apply', hit, collatzStep_mod_odd hm0 hb1]
      have := prefixEv_sound n s mod2 ((3 * b + 1) % mod2) e (m + 1) (3 * q + (3 * b + 1) / mod2) res h hit' hev'
      rwa [show m + 1 + s = m + (s + 1) by omega] at this

private def walkMod : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, mod2, b, e, m =>
    if mod2 % 2 = 1 then false
    else if b % 2 = 0 then
      if 27 * (m + 1) ≤ 44 * (e + 1) then true
      else walkMod f (mod2 / 2) (b / 2) (e + 1) (m + 1)
    else
      walkMod f mod2 ((3 * b + 1) % mod2) e (m + 1)

private lemma walkMod_sound (n : ℕ) : ∀ f mod2 b e m q,
    walkMod f mod2 b e m = true →
    collatzStep^[m] n = mod2 * q + b →
    ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e →
    ∃ m' : ℕ, 1 ≤ m' ∧
      27 * m' ≤ 44 * ((Finset.range m').filter (fun i => collatzStep^[i] n % 2 = 0)).card
  | 0, _, _, _, _, _, h, _, _ => by simp [walkMod] at h
  | f + 1, mod2, b, e, m, q, h, hit, hev => by
    have hm0 : mod2 % 2 = 0 := by
      by_contra hc
      have : mod2 % 2 = 1 := by omega
      simp [walkMod, this] at h
    have hm1 : ¬ mod2 % 2 = 1 := by omega
    have hpar : collatzStep^[m] n % 2 = b % 2 := by
      rw [hit]
      have hm2 : mod2 = 2 * (mod2 / 2) := by omega
      have hmq : mod2 * q = 2 * ((mod2 / 2) * q) := by
        calc mod2 * q = (2 * (mod2 / 2)) * q := by rw [← hm2]
          _ = 2 * ((mod2 / 2) * q) := by ring
      rw [hmq]; omega
    simp only [walkMod, hm1, if_false] at h
    by_cases hb : b % 2 = 0
    · rw [if_pos hb] at h
      have hev' : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e + 1 := by
        rw [evens_succ, hev, hpar, if_pos hb]
      by_cases hc : 27 * (m + 1) ≤ 44 * (e + 1)
      · exact ⟨m + 1, by omega, by rw [hev']; exact hc⟩
      · rw [if_neg hc] at h
        refine walkMod_sound n f (mod2 / 2) (b / 2) (e + 1) (m + 1) q h ?_ hev'
        rw [Function.iterate_succ_apply', hit, collatzStep_mod_even hm0 hb]
    · rw [if_neg hb] at h
      have hb1 : b % 2 = 1 := by omega
      have hev' : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e := by
        rw [evens_succ, hev, hpar, if_neg hb]; omega
      refine walkMod_sound n f mod2 ((3 * b + 1) % mod2) e (m + 1) (3 * q + (3 * b + 1) / mod2) h ?_ hev'
      rw [Function.iterate_succ_apply', hit, collatzStep_mod_odd hm0 hb1]

private def checkRow (M mod_lo stride mod_hi e0 m0 fuel i r0 : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 =>
    (Nat.testBit M (stride * i + q) || walkMod fuel mod_hi (r0 + mod_lo * q) e0 m0) &&
      checkRow M mod_lo stride mod_hi e0 m0 fuel i r0 q

private lemma checkRow_sound (M mod_lo stride mod_hi e0 m0 fuel i r0 : ℕ) :
    ∀ k, checkRow M mod_lo stride mod_hi e0 m0 fuel i r0 k = true →
    ∀ q < k, Nat.testBit M (stride * i + q) = false →
    walkMod fuel mod_hi (r0 + mod_lo * q) e0 m0 = true
  | 0, _, _, hq, _ => by omega
  | k + 1, h, q, hq, hbit => by
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true] at h
    by_cases hqk : q = k
    · subst hqk
      rcases h.1 with ht | hw
      · rw [ht] at hbit; cases hbit
      · exact hw
    · exact checkRow_sound M mod_lo stride mod_hi e0 m0 fuel i r0 k h.2 q (by omega) hbit

private def checkBlock (L : List ℕ) (M mod_lo stride mod_hi e0 m0 fuel start : ℕ) : ℕ → Bool
  | 0 => true
  | cnt + 1 =>
    let i := start + cnt
    checkRow M mod_lo stride mod_hi e0 m0 fuel i L[i]! stride &&
      checkBlock L M mod_lo stride mod_hi e0 m0 fuel start cnt

private lemma checkBlock_sound (L : List ℕ) (M mod_lo stride mod_hi e0 m0 fuel start : ℕ) :
    ∀ cnt, checkBlock L M mod_lo stride mod_hi e0 m0 fuel start cnt = true →
    ∀ i q, start ≤ i → i < start + cnt → q < stride →
    Nat.testBit M (stride * i + q) = false →
    walkMod fuel mod_hi (L[i]! + mod_lo * q) e0 m0 = true
  | 0, _, _, _, h1, h2, _, _ => by omega
  | cnt + 1, h, i, q, h1, h2, hq, hbit => by
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hi : i = start + cnt
    · subst hi
      exact checkRow_sound M mod_lo stride mod_hi e0 m0 fuel (start + cnt) L[start + cnt]! stride h.1 q hq hbit
    · exact checkBlock_sound L M mod_lo stride mod_hi e0 m0 fuel start cnt h.2 i q h1 (by omega) hq hbit

private def checkLow (L1 L2 : List ℕ) (mod_lo e0 m0 fuel : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    (decide (r ∈ L1) || decide (r ∈ L2) || walkMod fuel mod_lo r e0 m0) &&
      checkLow L1 L2 mod_lo e0 m0 fuel r

private lemma checkLow_sound (L1 L2 : List ℕ) (mod_lo e0 m0 fuel : ℕ) :
    ∀ k, checkLow L1 L2 mod_lo e0 m0 fuel k = true →
    ∀ r < k, r ∉ L1 → r ∉ L2 → walkMod fuel mod_lo r e0 m0 = true
  | 0, _, _, hr, _, _ => by omega
  | k + 1, h, r, hr, h1, h2 => by
    simp only [checkLow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_cases hrk : r = k
    · subst hrk
      rcases h.1 with (hc1 | hc2) | hw
      · exact (h1 hc1).elim
      · exact (h2 hc2).elim
      · exact hw
    · exact checkLow_sound L1 L2 mod_lo e0 m0 fuel k h.2 r (by omega) h1 h2

private def L1 : List ℕ := [7,9,18,19,25,27,31,39,41,47,54,55,57,62,63,71,73,78,79,82,83,91,94,95,97,103,105,107,110,111,121,123,125,126,127,129,137,139,142]
private def L2 : List ℕ := [143,155,157,158,159,161,167,169,171,175,182,183,187,189,190,191,199,206,207,210,211,214,215,219,222,223,225,231,233,235,239,242,243,246,247,249,251,253,254,255]
private def L3 : List ℕ := [1,2,3,4,5,6,7,9,11,12,13,14,15]
private def L4 : List ℕ := [17,18,19,22,23,24,25,26,27,28,29,30,31]

private def M1 : ℕ := 0x14c444c584cd45c5908d05c594cd45458b8b211a0b8b299a8a8a2988898b099adb7ddddddb19dbdfdb755f5fda7ddfdf08d05c594cd454514c444c584cd45c59fffdfffffffd7ffffffcfffffffdddfdefedbaafafed3eefefedbeeeeeed8ced45c5908d05c594cd454514c444c584cd299a8a8a2988898b099a8b8b211a0b8bfbfb6fbbbbbb633b7bfb6eabebfb4fbb9dbdfdb755f5fda7ddfdfdb7ddddddb13515145311131613351716423417165371653351514531113161335171642341d05c594cd454514c444c584cd45c5908fff9fffffffbbbfbfffbfffffffaffff9a8a8a2988898b099a8b8b211a0b8b291613351716423417165335151453111316133517164234171653351514531113b19dbdfdb755f5fda7ddfdfdb7ddddddb6eabebfb4fbbfbfb6fbbbbbb633b7bfb6eabebfb4fbbfbfb6fbbbbbb633b7bf2262c266a2e2c84682e2ca66a2a28a622262c266a2e2c84682e2ca66a2a28a62716423417165335151453111316133516fbbbbbb633b7bfb6eabebfb4fbbfbfbfb4fbbfbfb6fbbbbbb633b7bfb6eabebfb4fbbfbfb6fbbbbbb633b7bfb6eabeb6a2e2c84682e2ca66a2a28a622262c267f6df777776c676f7f6dd57d7f69f77f7f6df777776c676f7f6dd57d7f69f77f7d7f69f77f7f6df777776c676f7f6dd569f77f7f6df777776c676f7f6dd57d7f0b8b299a8a8a2988898b099a8b8b211adbdfdb755f5fda7ddfdfdb7ddddddb19fffffbbbfbfffbfffffffafffffff9ff98b099a8b8b211a0b8b299a8a8a29888a28a622262c266a2e2c84682e2ca66a2a28a622262c266a2e2c84682e2ca66a211a0b8b299a8a8a2988898b099a8b8b22c84682e2ca66a2a28a622262c266a2e
private def M2 : ℕ := 0xfffffffefffffffffffffffffffffffffffffffafffffff9fffffffbbbfbfffbeefefedbeeeeeed8cedefedbaafafed3ddb19dbdfdb755f5fda7ddfdfdb7dddd8b211a0b8b299a8a8a2988898b099a8ba2e2c84682e2ca66a2a28a622262c266a2e2c84682e2ca66a2a28a622262c26694cd454514c444c584cd45c5908d05c594cd454514c444c584cd45c5908d05c5ff7fffffff5fffffff3fffffff777f7fbbbbb633b7bfb6eabebfb4fbbfbfb6fbbeeeeeed8cedefedbaafafed3eefefed9f77f7f6df777776c676f7f6dd57d7f6b19dbdfdb755f5fda7ddfdfdb7ddddddebfb4fbbfbfb6fbbbbbb633b7bfb6eabebfb4fbbfbfb6fbbbbbb633b7bfb6eabcd454514c444c584cd45c5908d05c5948b099a8b8b211a0b8b299a8a8a2988898b099a8b8b211a0b8b299a8a8a298889988898b099a8b8b211a0b8b299a8a8a2988898b099a8b8b211a0b8b299a8a8a2d57d7f69f77f7f6df777776c676f7f6dd57d7f69f77f7f6df777776c676f7f6d1a0b8b299a8a8a2988898b099a8b8b21fffffe7ffffffeeefefffefffffffebf099a8b8b211a0b8b299a8a8a2988898b099a8b8b211a0b8b299a8a8a2988898b171653351514531113161335171642346423417165335151453111316133517164234171653351514531113161335171316133517164234171653351514531114682e2ca66a2a28a622262c266a2e2c8ffffcfffffffdddfdfffdfffffffd7ffddddddb19dbdfdb755f5fda7ddfdfdb716533515145311131613351716423417f7fffffff5fffffff3fffffff777f7ff22262c266a2e2c84682e2ca66a2a28a622262c266a2e2c84682e2ca66a2a28a6f6df777776c676f7f6dd57d7f69f77f714c444c584cd45c5908d05c594cd4545
private def M3 : ℕ := 0xdefeeffbcedffffbfefffefbdaffdefefcffeefafefbe7febeffeeefdefffffefc7ccd59cc7d7d59f47d7c59f0dd7c5cf455cc58fcd94d5c34fdc44dfcddfd5cac288c0c8828280ca4282c0ca4882c08a4008c08a8880c0820a8840ca888ac08ac288c0c8828280ca4282c0ca4882c08a4008c08a8880c0820a8840ca888ac08b3e8faf8b3e1baf8b9e8ab98b1f9b29ab869fb889bf9bbfab9f8f99ab398fafaf9ffafbffbbbf7bfffffb7bfbbfef3b7fffeffbfffbef6bff7bfbf3ffbbebfbeeefdefffffedefeeffbcedffffbfefffefbdaffdefefcffeefafefbe7febeffeb02290023022a220302082a21032a222b022b0a2303220a0a03290a0b0329220b02290023022a220302082a21032a222b022b0a2303220a0a03290a0b0329220b02290023022a220302082a21032a222b022b0a2303220a0a03290a0b032922040604105442065444560456144606441414065214160652441604520046045444060410544206544456045614460644141406521416065244160452004604544889bf9bbfab9f8f99ab398fafab3e8faf8b3e1baf8b9e8ab98b1f9b29ab869fb
private def M4 : ℕ := 0xfbfbfffffffdfffffbfffbffffbffffffffffefffffffffffbfffffffbfffffffbdaffdefefcffeefafefbe7febeffeeefdefffffedefeeffbcedffffbfefffef99ab398fafab3e8faf8b3e1baf8b9e8ab98b1f9b29ab869fb889bf9bbfab9f8f99ab398fafab3e8faf8b3e1baf8b9e8ab98b1f9b29ab869fb889bf9bbfab9f8ddf5fdf7cffd7dffdddfbdfffffdbdfddff79dbffff7fdfffdf7b5ffbdfdf9ffc8828280ca4282c0ca4882c08a4008c08a8880c0820a8840ca888ac08ac288c08b3e1baf8b9e8ab98b1f9b29ab869fb889bf9bbfab9f8f99ab398fafab3e8fafc8828280ca4282c0ca4882c08a4008c08a8880c0820a8840ca888ac08ac288c0e7a2ae62c7e6ca6ae1a7ee226fe6efeae7e3e66ace63ebeacfa3ebe2cf86ebe2e7a2ae62c7e6ca6ae1a7ee226fe6efeae7e3e66ace63ebeacfa3ebe2cf86ebe2d5c34fdc44dfcddfd5cfc7ccd59cc7d7d59f47d7c59f0dd7c5cf455cc58fcd94d5c34fdc44dfcddfd5cfc7ccd59cc7d7d59f47d7c59f0dd7c5cf455cc58fcd945442065444560456144606441414065214160652441604520046045444060410

private theorem pref_91 : prefixEv 14 256 91 0 = some 8 := by decide
private theorem pref_111 : prefixEv 14 256 111 0 = some 8 := by decide
private theorem pref_155 : prefixEv 14 256 155 0 = some 8 := by decide
private theorem pref_103 : prefixEv 15 256 103 0 = some 8 := by decide
private theorem pref_127 : prefixEv 15 256 127 0 = some 8 := by decide

private theorem lowA_ok : checkLow L1 L2 256 8 14 13 256 = true := by decide +kernel
private theorem lowB_ok : checkLow L3 L4 32 8 15 7 32 = true := by decide +kernel

private theorem blkA1_ok_0 : checkBlock L1 M1 256 128 32768 8 14 24 0 8 = true := by
  decide +kernel

private theorem blkA1_ok_8 : checkBlock L1 M1 256 128 32768 8 14 24 8 8 = true := by
  decide +kernel

private theorem blkA1_ok_16 : checkBlock L1 M1 256 128 32768 8 14 24 16 8 = true := by
  decide +kernel

private theorem blkA1_ok_24 : checkBlock L1 M1 256 128 32768 8 14 24 24 8 = true := by
  decide +kernel

private theorem blkA1_ok_32 : checkBlock L1 M1 256 128 32768 8 14 24 32 7 = true := by
  decide +kernel

private theorem blkA1_sound (i q : ℕ) (hi : i < 39) (hq : q < 128)

    (hbit : Nat.testBit M1 (128 * i + q) = false) :

    walkMod 24 32768 (L1[i]! + 256 * q) 8 14 = true := by

  by_cases h_16 : i < 16
  ·
    by_cases h_8 : i < 8
    ·
      exact checkBlock_sound L1 M1 256 128 32768 8 14 24 0 8 blkA1_ok_0 i q (by omega) (by omega) hq hbit
    ·
      exact checkBlock_sound L1 M1 256 128 32768 8 14 24 8 8 blkA1_ok_8 i q (by omega) (by omega) hq hbit
  ·
    by_cases h_24 : i < 24
    ·
      exact checkBlock_sound L1 M1 256 128 32768 8 14 24 16 8 blkA1_ok_16 i q (by omega) (by omega) hq hbit
    ·
      by_cases h_32 : i < 32
      ·
        exact checkBlock_sound L1 M1 256 128 32768 8 14 24 24 8 blkA1_ok_24 i q (by omega) (by omega) hq hbit
      ·
        exact checkBlock_sound L1 M1 256 128 32768 8 14 24 32 7 blkA1_ok_32 i q (by omega) (by omega) hq hbit

private theorem blkA2_ok_0 : checkBlock L2 M2 256 128 32768 8 14 24 0 8 = true := by
  decide +kernel

private theorem blkA2_ok_8 : checkBlock L2 M2 256 128 32768 8 14 24 8 8 = true := by
  decide +kernel

private theorem blkA2_ok_16 : checkBlock L2 M2 256 128 32768 8 14 24 16 8 = true := by
  decide +kernel

private theorem blkA2_ok_24 : checkBlock L2 M2 256 128 32768 8 14 24 24 8 = true := by
  decide +kernel

private theorem blkA2_ok_32 : checkBlock L2 M2 256 128 32768 8 14 24 32 8 = true := by
  decide +kernel

private theorem blkA2_sound (i q : ℕ) (hi : i < 40) (hq : q < 128)

    (hbit : Nat.testBit M2 (128 * i + q) = false) :

    walkMod 24 32768 (L2[i]! + 256 * q) 8 14 = true := by

  by_cases h_16 : i < 16
  ·
    by_cases h_8 : i < 8
    ·
      exact checkBlock_sound L2 M2 256 128 32768 8 14 24 0 8 blkA2_ok_0 i q (by omega) (by omega) hq hbit
    ·
      exact checkBlock_sound L2 M2 256 128 32768 8 14 24 8 8 blkA2_ok_8 i q (by omega) (by omega) hq hbit
  ·
    by_cases h_24 : i < 24
    ·
      exact checkBlock_sound L2 M2 256 128 32768 8 14 24 16 8 blkA2_ok_16 i q (by omega) (by omega) hq hbit
    ·
      by_cases h_32 : i < 32
      ·
        exact checkBlock_sound L2 M2 256 128 32768 8 14 24 24 8 blkA2_ok_24 i q (by omega) (by omega) hq hbit
      ·
        exact checkBlock_sound L2 M2 256 128 32768 8 14 24 32 8 blkA2_ok_32 i q (by omega) (by omega) hq hbit

private theorem blkB3_ok_0 : checkBlock L3 M3 32 256 8192 8 15 20 0 5 = true := by
  decide +kernel

private theorem blkB3_ok_5 : checkBlock L3 M3 32 256 8192 8 15 20 5 5 = true := by
  decide +kernel

private theorem blkB3_ok_10 : checkBlock L3 M3 32 256 8192 8 15 20 10 3 = true := by
  decide +kernel

private theorem blkB3_sound (i q : ℕ) (hi : i < 13) (hq : q < 256)

    (hbit : Nat.testBit M3 (256 * i + q) = false) :

    walkMod 20 8192 (L3[i]! + 32 * q) 8 15 = true := by

  by_cases h_5 : i < 5
  ·
    exact checkBlock_sound L3 M3 32 256 8192 8 15 20 0 5 blkB3_ok_0 i q (by omega) (by omega) hq hbit
  ·
    by_cases h_10 : i < 10
    ·
      exact checkBlock_sound L3 M3 32 256 8192 8 15 20 5 5 blkB3_ok_5 i q (by omega) (by omega) hq hbit
    ·
      exact checkBlock_sound L3 M3 32 256 8192 8 15 20 10 3 blkB3_ok_10 i q (by omega) (by omega) hq hbit

private theorem blkB4_ok_0 : checkBlock L4 M4 32 256 8192 8 15 20 0 5 = true := by
  decide +kernel

private theorem blkB4_ok_5 : checkBlock L4 M4 32 256 8192 8 15 20 5 5 = true := by
  decide +kernel

private theorem blkB4_ok_10 : checkBlock L4 M4 32 256 8192 8 15 20 10 3 = true := by
  decide +kernel

private theorem blkB4_sound (i q : ℕ) (hi : i < 13) (hq : q < 256)

    (hbit : Nat.testBit M4 (256 * i + q) = false) :

    walkMod 20 8192 (L4[i]! + 32 * q) 8 15 = true := by

  by_cases h_5 : i < 5
  ·
    exact checkBlock_sound L4 M4 32 256 8192 8 15 20 0 5 blkB4_ok_0 i q (by omega) (by omega) hq hbit
  ·
    by_cases h_10 : i < 10
    ·
      exact checkBlock_sound L4 M4 32 256 8192 8 15 20 5 5 blkB4_ok_5 i q (by omega) (by omega) hq hbit
    ·
      exact checkBlock_sound L4 M4 32 256 8192 8 15 20 10 3 blkB4_ok_10 i q (by omega) (by omega) hq hbit

private lemma getBang_idxOf {L : List ℕ} {x : ℕ} (hx : x ∈ L) :
    L[L.idxOf x]! = x := by
  have hlt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
  rw [getElem!_pos L (L.idxOf x) hlt]
  exact List.getElem_idxOf hlt

private lemma evens14_of_mem {n : ℕ} (hb : n % 256 ∈ ([91, 111, 155] : List ℕ)) :
    ((Finset.range 14).filter (fun i => collatzStep^[i] n % 2 = 0)).card = 8 := by
  have hsplit : collatzStep^[0] n = 256 * (n / 256) + n % 256 := by
    simp only [Function.iterate_zero, id_eq]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h
  · rw [h] at hsplit; exact prefixEv_sound n 14 256 91 0 0 (n / 256) 8 pref_91 hsplit (by simp)
  · rw [h] at hsplit; exact prefixEv_sound n 14 256 111 0 0 (n / 256) 8 pref_111 hsplit (by simp)
  · rw [h] at hsplit; exact prefixEv_sound n 14 256 155 0 0 (n / 256) 8 pref_155 hsplit (by simp)

private lemma evens15_of_mem {n : ℕ} (hb : n % 256 ∈ ([103, 127] : List ℕ)) :
    ((Finset.range 15).filter (fun i => collatzStep^[i] n % 2 = 0)).card = 8 := by
  have hsplit : collatzStep^[0] n = 256 * (n / 256) + n % 256 := by
    simp only [Function.iterate_zero, id_eq]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h
  · rw [h] at hsplit; exact prefixEv_sound n 15 256 103 0 0 (n / 256) 8 pref_103 hsplit (by simp)
  · rw [h] at hsplit; exact prefixEv_sound n 15 256 127 0 0 (n / 256) 8 pref_127 hsplit (by simp)

end Helpers


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hlo h256 _ h3mod
  have hsplit256 : n % 256 ∈ ([91, 111, 155] : List ℕ) ∨ n % 256 ∈ ([103, 127] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h256 ⊢
    rcases h256 with h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr (Or.inr h))
  rcases hsplit256 with hA | hB
  · have hev14 := evens14_of_mem hA
    set y := collatzStep^[14] n
    by_cases hL1 : y % 256 ∈ L1
    · cases hbit : Nat.testBit M1 (128 * L1.idxOf (y % 256) + y % 32768 / 256)
      · have hidx : L1.idxOf (y % 256) < 39 := List.idxOf_lt_length_of_mem hL1
        have hq : y % 32768 / 256 < 128 := by omega
        have hw := blkA1_sound (L1.idxOf (y % 256)) (y % 32768 / 256) hidx hq hbit
        rw [getBang_idxOf hL1] at hw
        have hy_eq : y = 32768 * (y / 32768) + (y % 256 + 256 * (y % 32768 / 256)) := by omega
        exact walkMod_sound n 24 32768 (y % 256 + 256 * (y % 32768 / 256)) 8 14 (y / 32768) hw hy_eq hev14
      · exact h1 n hlo h3mod hA hL1 hbit
    · by_cases hL2 : y % 256 ∈ L2
      · cases hbit : Nat.testBit M2 (128 * L2.idxOf (y % 256) + y % 32768 / 256)
        · have hidx : L2.idxOf (y % 256) < 40 := List.idxOf_lt_length_of_mem hL2
          have hq : y % 32768 / 256 < 128 := by omega
          have hw := blkA2_sound (L2.idxOf (y % 256)) (y % 32768 / 256) hidx hq hbit
          rw [getBang_idxOf hL2] at hw
          have hy_eq : y = 32768 * (y / 32768) + (y % 256 + 256 * (y % 32768 / 256)) := by omega
          exact walkMod_sound n 24 32768 (y % 256 + 256 * (y % 32768 / 256)) 8 14 (y / 32768) hw hy_eq hev14
        · exact h2 n hlo h3mod hA hL2 hbit
      · have hw := checkLow_sound L1 L2 256 8 14 13 256 lowA_ok (y % 256) (by omega) hL1 hL2
        have hy_eq : y = 256 * (y / 256) + y % 256 := by omega
        exact walkMod_sound n 13 256 (y % 256) 8 14 (y / 256) hw hy_eq hev14
  · have hev15 := evens15_of_mem hB
    set y := collatzStep^[15] n
    by_cases hL3 : y % 32 ∈ L3
    · cases hbit : Nat.testBit M3 (256 * L3.idxOf (y % 32) + y % 8192 / 32)
      · have hidx : L3.idxOf (y % 32) < 13 := List.idxOf_lt_length_of_mem hL3
        have hq : y % 8192 / 32 < 256 := by omega
        have hw := blkB3_sound (L3.idxOf (y % 32)) (y % 8192 / 32) hidx hq hbit
        rw [getBang_idxOf hL3] at hw
        have hy_eq : y = 8192 * (y / 8192) + (y % 32 + 32 * (y % 8192 / 32)) := by omega
        exact walkMod_sound n 20 8192 (y % 32 + 32 * (y % 8192 / 32)) 8 15 (y / 8192) hw hy_eq hev15
      · exact h3 n hlo h3mod hB hL3 hbit
    · by_cases hL4 : y % 32 ∈ L4
      · cases hbit : Nat.testBit M4 (256 * L4.idxOf (y % 32) + y % 8192 / 32)
        · have hidx : L4.idxOf (y % 32) < 13 := List.idxOf_lt_length_of_mem hL4
          have hq : y % 8192 / 32 < 256 := by omega
          have hw := blkB4_sound (L4.idxOf (y % 32)) (y % 8192 / 32) hidx hq hbit
          rw [getBang_idxOf hL4] at hw
          have hy_eq : y = 8192 * (y / 8192) + (y % 32 + 32 * (y % 8192 / 32)) := by omega
          exact walkMod_sound n 20 8192 (y % 32 + 32 * (y % 8192 / 32)) 8 15 (y / 8192) hw hy_eq hev15
        · exact h4 n hlo h3mod hB hL4 hbit
      · have hw := checkLow_sound L3 L4 32 8 15 7 32 lowB_ok (y % 32) (by omega) hL3 hL4
        have hy_eq : y = 32 * (y / 32) + y % 32 := by omega
        exact walkMod_sound n 7 32 (y % 32) 8 15 (y / 32) hw hy_eq hev15

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
