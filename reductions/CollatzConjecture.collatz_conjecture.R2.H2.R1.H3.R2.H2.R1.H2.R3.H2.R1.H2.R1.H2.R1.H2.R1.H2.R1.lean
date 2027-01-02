import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Terras-Everett 2-adic parity-vector lifting reduction of step
CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.

Lift the 11 surviving residue classes q mod 16 (q % 16 not in [4, 5, 9, 11, 13]) to
q mod 2^15 = 32768 (22528 infinite residue classes). For each residue class q = 2^r * t + q0,
the 2-adic valuations k = v2(138 + 19683 * q) and e = v2(3^k * u - 1) and the residue
v mod 2^(r - k - e) are determined whenever k + e < r. Inside main, kernel-certified
modular parity-vector walks and vacuous valuation bounds permanently discharge 14684 of
22528 infinite residue classes (65.18% eliminated, within m <= 22 steps of v), leaving
7844 surviving classes mod 2^15 packed cleanly across four bitmask hypotheses H1..H4
indexed by the 38 surviving residues q mod 64.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.lean
-- Credit: @Bytes007, @ilakkmanoharan

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Function CollatzConjecture

def H1 : Prop :=
  ∀ q k u e v : ℕ, 2400 < q → 8 ≤ q → q % 3 ≠ 2 →
    let L : List ℕ := [0,1,2,3,6,7,8,10,12,14]
    q % 64 ∈ L →
    Nat.testBit 0x1850191011581041105050101810010008401900195811410040500018501140185059100908110108401900191811011050101018501140000050001810110028000c0808800c280c8808ac0820882828080c08008004200c800cac08a0802028000c2808a00c282c880484088084200c800c8c0880882808080c2808a0000fffda3dffdfd7d7dfdbdb71d9dcdadddfdf5a395b5fdb7fcfffdb557f5fdf5bdbdfd879d9dddbfd5f3fdb3d7d5ddf5ddfd7db31dbdfdbffdcfdda757d5d9f3dd91a1a8e2b9aab9b013a1b8f0b8b8b8d299c888aad0a2b8b2938098f099b839f218e9b8faf89a98b2038088e299aab9f29be9a86878a8b8f219c898f8d9b8a1a2f9fed9ebeaeefaeefebed98edefedffee7eed3abeaecf9eefffed1effefebebefededb8ecee6d6eefefad1cadafedbfe7ffedaabfafefadedefec3ceceeedfeadbfe7ffedaabfafefadedefec3ceceeedfeaf9fed9ebeaeefaeefebed98edefedffee7eed3abeaecf9eefffed1effefebebefededb8ecee6d6eefefad1cadafe0032b022820080a00030a0228030a0b22012102202108032003230220220a0202030a022800000a0003020220030a0322022b0208220a0a02030200200108032d4343c545c790ce44c7c6cdc50d148d0d4715cd55cd809d0dc785c5c5c694ce4445568515c5949c04c784cdc1cf90c74dc7d7c4d4c5901c044714cd55cf94df410010008401900195811410040500018501140185059100908110108401900191811011050101018501140000050001810110018501910115810411050501018e4339131f1b3714345234351c573557360274371e1717171a533911155a1457165270131e1337073e431d371f5f1353164070111c5335573e537d350d0f15171 (512 * L.idxOf (q % 64) + q % 32768 / 64) = true →
    138 + 19683 * q = 2 ^ k * u → u % 2 = 1 →
    3 ^ k * u = 2 ^ e * v + 1 → v % 2 = 1 →
    17 * e < 39 + 10 * k →
    ∃ m : ℕ, 27 * m + 39 + 10 * k ≤
      44 * ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e

def H2 : Prop :=
  ∀ q k u e v : ℕ, 2400 < q → 8 ≤ q → q % 3 ≠ 2 →
    let L : List ℕ := [15,16,17,18,22,23,24,26,28,32]
    q % 64 ∈ L →
    Nat.testBit 0xffb9fbb4eafabb3e7bbfffb47bffbfafafbfb7b6e3b3b9b5bbbfbeb472b6bfb6ff9fffb6aafebfbeb7b7bfb0f3b3bbb7fabe7fb67afabbbebbbfafb663b7bfb72c880484088084200c800c8c0880882808080c2808a0000028000c0808800c280c8808ac0820882828080c08008004200c800cac08a0802028000c2808a00c2808800c280c8808ac0820882828080c08008004200c800cac08a0802028000c2808a00c282c880484088084200c800c8c0880882808080c2808a0000028000c08000014000604044006140644045604104414140406040040021006400656045040101400061404500614164402420440421006400646044044140404061404500440421006400646044044140404061404500000140006040440061406440456041044141404060400400210064006560450401014000614045006141644024206560450401014000614045006141644024204404210064006460440441404040614045000001400060404400614064404560410441414040604004002100640dff7d7ffffffd5dfdfffdfff7fffdfffffffffdfcfffc7dfdfffdffffdffcdffffffffffffffdddfdfefcffff7ffc7fffffdfdfeffffd5ffffbfffffffdfcfdf01140000050001810110018501910115810411050501018100100084019001958114100405000185011401850591009081101084019001918110110501010185428ae2ca4e0263c266e0e7c863a6e3ebe26a62c80e02238a66aae7ca6fa6a1a1e2a2e3c8672263e366e2868a4686a38ae6aae6c04e86e3c2e2e2e34a672222ab01900195811410040500018501140185059100908110108401900191811011050101018501140000050001810110018501910115810411050501018100100084 (512 * L.idxOf (q % 64) + q % 32768 / 64) = true →
    138 + 19683 * q = 2 ^ k * u → u % 2 = 1 →
    3 ^ k * u = 2 ^ e * v + 1 → v % 2 = 1 →
    17 * e < 39 + 10 * k →
    ∃ m : ℕ, 27 * m + 39 + 10 * k ≤
      44 * ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e

def H3 : Prop :=
  ∀ q k u e v : ℕ, 2400 < q → 8 ≤ q → q % 3 ≠ 2 →
    let L : List ℕ := [34,35,38,39,40,42,46,47,48]
    q % 64 ∈ L →
    Nat.testBit 0x85011400000500018101100185019101158104110505010181001000840190019581141004050001850114018505910090811010840190019181101105010101d350d0f15171e4339131f1b3714345234351c573557360274371e1717171a533911155a1457165270131e1337073e431d371f5f1353164070111c5335573e537e431d371f5f1353164070111c5335573e537d350d0f15171e4339131f1b3714345234351c573557360274371e1717171a533911155a1457165270131e13370738d0d4715cd55cd809d0dc785c5c5c694ce4445568515c5949c04c784cdc1cf90c74dc7d7c4d4c5901c044714cd55cf94df4d4343c545c790ce44c7c6cdc50d14614164402420440421006400646044044140404061404500000140006040440061406440456041044141404060400400210064006560450401014000614045000e02238a66aae7ca6fa6a1a1e2a2e3c8672263e366e2868a4686a38ae6aae6c04e86e3c2e2e2e34a672222ab428ae2ca4e0263c266e0e7c863a6e3ebe26a62c8e2ca4e0263c266e0e7c863a6e3ebe26a62c80e02238a66aae7ca6fa6a1a1e2a2e3c8672263e366e2868a4686a38ae6aae6c04e86e3c2e2e2e34a672222ab428a1a1e2a2e3c8672263e366e2868a4686a38ae6aae6c04e86e3c2e2e2e34a672222ab428ae2ca4e0263c266e0e7c863a6e3ebe26a62c80e02238a66aae7ca6fa6aed98edefedffee7eed3abeaecf9eefffed1effefebebefededb8ecee6d6eefefad1cadafedbfe7ffedaabfafefadedefec3ceceeedfeaf9fed9ebeaeefaeefeb (512 * L.idxOf (q % 64) + q % 32768 / 64) = true →
    138 + 19683 * q = 2 ^ k * u → u % 2 = 1 →
    3 ^ k * u = 2 ^ e * v + 1 → v % 2 = 1 →
    17 * e < 39 + 10 * k →
    ∃ m : ℕ, 27 * m + 39 + 10 * k ≤
      44 * ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e

def H4 : Prop :=
  ∀ q k u e v : ℕ, 2400 < q → 8 ≤ q → q % 3 ≠ 2 →
    let L : List ℕ := [49,50,51,54,55,58,60,62,63]
    q % 64 ∈ L →
    Nat.testBit 0x200c800c8c0880882808080c2808a0000028000c0808800c280c8808ac0820882828080c08008004200c800cac08a0802028000c2808a00c282c880484088084a0802028000c2808a00c282c880484088084200c800c8c0880882808080c2808a0000028000c0808800c280c8808ac0820882828080c08008004200c800cac081a8e2b9aab9b013a1b8f0b8b8b8d299c888aad0a2b8b2938098f099b839f218e9b8faf89a98b2038088e299aab9f29be9a86878a8b8f219c898f8d9b8a1a291a839f218e9b8faf89a98b2038088e299aab9f29be9a86878a8b8f219c898f8d9b8a1a291a1a8e2b9aab9b013a1b8f0b8b8b8d299c888aad0a2b8b2938098f099b55cd809d0dc785c5c5c694ce4445568515c5949c04c784cdc1cf90c74dc7d7c4d4c5901c044714cd55cf94df4d4343c545c790ce44c7c6cdc50d148d0d4715cd43c545c790ce44c7c6cdc50d148d0d4715cd55cd809d0dc785c5c5c694ce4445568515c5949c04c784cdc1cf90c74dc7d7c4d4c5901c044714cd55cf94df4d4390019181101105010101850114000005000181011001850191011581041105050101810010008401900195811410040500018501140185059100908110108401be7fb67afabbbebbbfafb663b7bfb7ffb9fbb4eafabb3e7bbfffb47bffbfafafbfb7b6e3b3b9b5bbbfbeb472b6bfb6ff9fffb6aafebfbeb7b7bfb0f3b3bbb7fa457165270131e1337073e431d371f5f1353164070111c5335573e537d350d0f15171e4339131f1b3714345234351c573557360274371e1717171a533911155a1 (512 * L.idxOf (q % 64) + q % 32768 / 64) = true →
    138 + 19683 * q = 2 ^ k * u → u % 2 = 1 →
    3 ^ k * u = 2 ^ e * v + 1 → v % 2 = 1 →
    17 * e < 39 + 10 * k →
    ∃ m : ℕ, 27 * m + 39 + 10 * k ≤
      44 * ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e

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

private lemma evens_succ (v m : ℕ) :
    ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] v % 2 = 0)).card =
      ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card +
        (if collatzStep^[m] v % 2 = 0 then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma pow2_mul_odd_eq {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at h; exact ⟨rfl, h⟩
    | succ b => rw [pow_zero, one_mul, pow_succ', mul_assoc] at h; omega
  | succ a ih =>
    cases b with
    | zero => rw [pow_zero, one_mul, pow_succ', mul_assoc] at h; omega
    | succ b =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
      have h' : 2 ^ a * x = 2 ^ b * y := by omega
      obtain ⟨hab, hxy⟩ := ih h'
      exact ⟨congrArg Nat.succ hab, hxy⟩

private lemma pow2_le_of_dvd_mul_odd {a b y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a ∣ 2 ^ b * y) : a ≤ b := by
  by_contra hlt
  have hba : b < a := by omega
  obtain ⟨t, ht⟩ := h
  have hsplit : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hba)]
  rw [hsplit, mul_assoc] at ht
  have hpos : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
  have hy2 : y = 2 ^ (a - b) * t := Nat.eq_of_mul_eq_mul_left hpos ht
  have hge1 : 1 ≤ a - b := by omega
  have h2dvd : 2 ∣ 2 ^ (a - b) := dvd_pow_self 2 (by omega)
  obtain ⟨s, hs⟩ := h2dvd
  rw [hs, mul_assoc] at hy2
  omega

private def strip2 : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0, x)
  | fuel + 1, x =>
    if x % 2 = 0 then
      let p := strip2 fuel (x / 2)
      (p.1 + 1, p.2)
    else (0, x)

private lemma strip2_spec : ∀ fuel x,
    x = 2 ^ (strip2 fuel x).1 * (strip2 fuel x).2 ∧
    (strip2 fuel x).1 ≤ fuel ∧
    ((strip2 fuel x).1 < fuel → (strip2 fuel x).2 % 2 = 1)
  | 0, x => by simp [strip2]
  | fuel + 1, x => by
    unfold strip2
    by_cases hx : x % 2 = 0
    · rw [if_pos hx]
      dsimp only
      obtain ⟨h1, h2, h3⟩ := strip2_spec fuel (x / 2)
      refine ⟨?_, by omega, fun hlt => h3 (by omega)⟩
      rw [pow_succ', mul_assoc, ← h1]
      omega
    · rw [if_neg hx]
      exact ⟨by simp, by omega, fun _ => by omega⟩

private def walkModV : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, mod2, b, k, e, ev, m =>
    if mod2 % 2 = 1 then false
    else if b % 2 = 0 then
      if 27 * (m + 1) + 39 + 10 * k ≤ 44 * (ev + 1) + 17 * e then true
      else walkModV fuel (mod2 / 2) (b / 2) k e (ev + 1) (m + 1)
    else
      walkModV fuel mod2 ((3 * b + 1) % mod2) k e ev (m + 1)

private lemma walkModV_sound (v k e : ℕ) : ∀ fuel mod2 b ev m t,
    walkModV fuel mod2 b k e ev m = true →
    collatzStep^[m] v = mod2 * t + b →
    ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card = ev →
    ∃ m' : ℕ, 27 * m' + 39 + 10 * k ≤
      44 * ((Finset.range m').filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e
  | 0, _, _, _, _, _, h, _, _ => by simp [walkModV] at h
  | fuel + 1, mod2, b, ev, m, t, h, hit, hev => by
    have hm0 : mod2 % 2 = 0 := by
      by_contra hc
      have : mod2 % 2 = 1 := by omega
      simp [walkModV, this] at h
    have hm1 : ¬ mod2 % 2 = 1 := by omega
    have hpar : collatzStep^[m] v % 2 = b % 2 := by
      rw [hit]
      have hm2 : mod2 = 2 * (mod2 / 2) := by omega
      have hmt : mod2 * t = 2 * ((mod2 / 2) * t) := by
        calc mod2 * t = (2 * (mod2 / 2)) * t := by rw [← hm2]
          _ = 2 * ((mod2 / 2) * t) := by ring
      rw [hmt]; omega
    simp only [walkModV, hm1, if_false] at h
    by_cases hb : b % 2 = 0
    · rw [if_pos hb] at h
      have hev' : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] v % 2 = 0)).card = ev + 1 := by
        rw [evens_succ, hev, hpar, if_pos hb]
      by_cases hc : 27 * (m + 1) + 39 + 10 * k ≤ 44 * (ev + 1) + 17 * e
      · exact ⟨m + 1, by rw [hev']; exact hc⟩
      · rw [if_neg hc] at h
        refine walkModV_sound v k e fuel (mod2 / 2) (b / 2) (ev + 1) (m + 1) t h ?_ hev'
        rw [Function.iterate_succ_apply', hit, collatzStep_mod_even hm0 hb]
    · rw [if_neg hb] at h
      have hb1 : b % 2 = 1 := by omega
      have hev' : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] v % 2 = 0)).card = ev := by
        rw [evens_succ, hev, hpar, if_neg hb]; omega
      refine walkModV_sound v k e fuel mod2 ((3 * b + 1) % mod2) ev (m + 1) (3 * t + (3 * b + 1) / mod2) h ?_ hev'
      rw [Function.iterate_succ_apply', hit, collatzStep_mod_odd hm0 hb1]

private def classElim (r q0 fuel : ℕ) : Bool :=
  let mod_r := 2 ^ r
  let N0 := (138 + 19683 * q0) % mod_r
  let p1 := strip2 r N0
  let k0 := p1.1
  let u0 := p1.2
  if k0 ≥ r then false
  else
    let rem1 := r - k0
    let mod1 := 2 ^ rem1
    let M0 := (3 ^ k0 * u0 - 1) % mod1
    let p2 := strip2 rem1 M0
    let e0 := p2.1
    let v0 := p2.2
    if e0 ≥ rem1 then decide (39 + 10 * k0 ≤ 17 * rem1)
    else if 39 + 10 * k0 ≤ 17 * e0 then true
    else walkModV fuel (2 ^ (rem1 - e0)) v0 k0 e0 0 0

private lemma classElim_sound {r q k u e v fuel : ℕ}
    (hcel : classElim r (q % 2 ^ r) fuel = true)
    (hN : 138 + 19683 * q = 2 ^ k * u) (hu : u % 2 = 1)
    (hM : 3 ^ k * u = 2 ^ e * v + 1) (hv : v % 2 = 1)
    (he : 17 * e < 39 + 10 * k) :
    ∃ m : ℕ, 27 * m + 39 + 10 * k ≤
      44 * ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e := by
  unfold classElim at hcel
  dsimp only at hcel
  set N0 := (138 + 19683 * (q % 2 ^ r)) % 2 ^ r
  set p1 := strip2 r N0
  set k0 := p1.1
  set u0 := p1.2
  have hk0_lt : k0 < r := by
    by_contra hge
    have : k0 ≥ r := by omega
    simp [this] at hcel
  have hk0_notge : ¬ k0 ≥ r := by omega
  simp only [hk0_notge, if_false] at hcel
  obtain ⟨hN0_eq, _, hu0_odd_fn⟩ := strip2_spec r N0
  have hu0_odd : u0 % 2 = 1 := hu0_odd_fn hk0_lt
  have hq_split : q = 2 ^ r * (q / 2 ^ r) + q % 2 ^ r := (Nat.div_add_mod q (2 ^ r)).symm
  have hN_mod : ∃ t1 : ℕ, 138 + 19683 * q = 2 ^ r * t1 + N0 := by
    refine ⟨19683 * (q / 2 ^ r) + (138 + 19683 * (q % 2 ^ r)) / 2 ^ r, ?_⟩
    have hdiv := Nat.div_add_mod (138 + 19683 * (q % 2 ^ r)) (2 ^ r)
    calc 138 + 19683 * q = 138 + 19683 * (2 ^ r * (q / 2 ^ r) + q % 2 ^ r) := by rw [← hq_split]
      _ = 2 ^ r * (19683 * (q / 2 ^ r)) + (138 + 19683 * (q % 2 ^ r)) := by ring
      _ = 2 ^ r * (19683 * (q / 2 ^ r)) + (2 ^ r * ((138 + 19683 * (q % 2 ^ r)) / 2 ^ r) + N0) := by rw [hdiv]
      _ = 2 ^ r * (19683 * (q / 2 ^ r) + (138 + 19683 * (q % 2 ^ r)) / 2 ^ r) + N0 := by ring
  obtain ⟨t1, ht1⟩ := hN_mod
  set rem1 := r - k0
  have hr_split : 2 ^ r = 2 ^ k0 * 2 ^ rem1 := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk0_lt)]
  have hN_fact : 2 ^ k * u = 2 ^ k0 * (2 ^ rem1 * t1 + u0) := by
    calc 2 ^ k * u = 138 + 19683 * q := hN.symm
      _ = 2 ^ r * t1 + N0 := ht1
      _ = (2 ^ k0 * 2 ^ rem1) * t1 + 2 ^ k0 * u0 := by rw [hr_split, hN0_eq]
      _ = 2 ^ k0 * (2 ^ rem1 * t1 + u0) := by ring
  have hrem1_even : 2 ∣ 2 ^ rem1 := dvd_pow_self 2 (by omega)
  have hu_rhs_odd : (2 ^ rem1 * t1 + u0) % 2 = 1 := by
    obtain ⟨s, hs⟩ := hrem1_even
    rw [hs, mul_assoc]; omega
  obtain ⟨hk_eq, hu_eq⟩ := pow2_mul_odd_eq hu hu_rhs_odd hN_fact
  subst hk_eq
  have h3u0_pos : 1 ≤ 3 ^ k0 * u0 := Nat.mul_pos (by positivity) (by omega)
  set M0 := (3 ^ k0 * u0 - 1) % 2 ^ rem1
  have hM_mod : ∃ t2 : ℕ, 2 ^ e * v = 2 ^ rem1 * t2 + M0 := by
    refine ⟨3 ^ k0 * t1 + (3 ^ k0 * u0 - 1) / 2 ^ rem1, ?_⟩
    have hdiv : 2 ^ rem1 * ((3 ^ k0 * u0 - 1) / 2 ^ rem1) + M0 = 3 ^ k0 * u0 - 1 :=
      Nat.div_add_mod (3 ^ k0 * u0 - 1) (2 ^ rem1)
    have h1 : 2 ^ e * v = 3 ^ k0 * u - 1 := by omega
    have h2 : 3 ^ k0 * (2 ^ rem1 * t1 + u0) - 1 = 2 ^ rem1 * (3 ^ k0 * t1) + (3 ^ k0 * u0 - 1) := by
      have : 3 ^ k0 * (2 ^ rem1 * t1 + u0) = 2 ^ rem1 * (3 ^ k0 * t1) + 3 ^ k0 * u0 := by ring
      omega
    calc 2 ^ e * v = 3 ^ k0 * u - 1 := h1
      _ = 3 ^ k0 * (2 ^ rem1 * t1 + u0) - 1 := by rw [hu_eq]
      _ = 2 ^ rem1 * (3 ^ k0 * t1) + (3 ^ k0 * u0 - 1) := h2
      _ = 2 ^ rem1 * (3 ^ k0 * t1) + (2 ^ rem1 * ((3 ^ k0 * u0 - 1) / 2 ^ rem1) + M0) :=
            congrArg (2 ^ rem1 * (3 ^ k0 * t1) + ·) hdiv.symm
      _ = 2 ^ rem1 * (3 ^ k0 * t1 + (3 ^ k0 * u0 - 1) / 2 ^ rem1) + M0 := by ring
  obtain ⟨t2, ht2⟩ := hM_mod
  set p2 := strip2 rem1 M0
  set e0 := p2.1
  set v0 := p2.2
  obtain ⟨hM0_eq, _, hv0_odd_fn⟩ := strip2_spec rem1 M0
  by_cases he0_ge : e0 ≥ rem1
  · simp only [he0_ge, if_true, decide_eq_true_eq] at hcel
    have hdvd : 2 ^ rem1 ∣ 2 ^ e * v := by
      have hM0_dvd : 2 ^ rem1 ∣ M0 := by
        rw [hM0_eq]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 he0_ge) v0
      obtain ⟨s, hs⟩ := hM0_dvd
      refine ⟨t2 + s, ?_⟩
      rw [ht2, hs]; ring
    have hle := pow2_le_of_dvd_mul_odd hv hdvd
    omega
  · simp only [he0_ge, if_false] at hcel
    have he0_lt : e0 < rem1 := by omega
    have hv0_odd : v0 % 2 = 1 := hv0_odd_fn he0_lt
    set rem2 := rem1 - e0
    have hrem1_split : 2 ^ rem1 = 2 ^ e0 * 2 ^ rem2 := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt he0_lt)]
    have hM_fact : 2 ^ e * v = 2 ^ e0 * (2 ^ rem2 * t2 + v0) := by
      calc 2 ^ e * v = 2 ^ rem1 * t2 + M0 := ht2
        _ = (2 ^ e0 * 2 ^ rem2) * t2 + 2 ^ e0 * v0 := by rw [hrem1_split, hM0_eq]
        _ = 2 ^ e0 * (2 ^ rem2 * t2 + v0) := by ring
    have hrem2_even : 2 ∣ 2 ^ rem2 := dvd_pow_self 2 (by omega)
    have hv_rhs_odd : (2 ^ rem2 * t2 + v0) % 2 = 1 := by
      obtain ⟨s, hs⟩ := hrem2_even
      rw [hs, mul_assoc]; omega
    obtain ⟨he_eq, hv_eq⟩ := pow2_mul_odd_eq hv hv_rhs_odd hM_fact
    subst he_eq
    by_cases hvac : 39 + 10 * k0 ≤ 17 * e0
    · omega
    · simp only [hvac, if_false] at hcel
      refine walkModV_sound v k0 e0 fuel (2 ^ rem2) v0 0 0 t2 hcel ?_ (by simp)
      simpa only [Function.iterate_zero, id_eq] using hv_eq

private def checkRow (M fuel i r0 : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 =>
    (Nat.testBit M (512 * i + q) || classElim 15 (r0 + 64 * q) fuel) &&
      checkRow M fuel i r0 q

private lemma checkRow_sound (M fuel i r0 : ℕ) :
    ∀ k, checkRow M fuel i r0 k = true →
    ∀ q < k, Nat.testBit M (512 * i + q) = false →
    classElim 15 (r0 + 64 * q) fuel = true
  | 0, _, _, hq, _ => by omega
  | k + 1, h, q, hq, hbit => by
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true] at h
    by_cases hqk : q = k
    · subst hqk
      rcases h.1 with ht | hw
      · rw [ht] at hbit; cases hbit
      · exact hw
    · exact checkRow_sound M fuel i r0 k h.2 q (by omega) hbit

private def checkBlock (L : List ℕ) (M fuel start : ℕ) : ℕ → Bool
  | 0 => true
  | cnt + 1 =>
    let i := start + cnt
    checkRow M fuel i L[i]! 512 && checkBlock L M fuel start cnt

private lemma checkBlock_sound (L : List ℕ) (M fuel start : ℕ) :
    ∀ cnt, checkBlock L M fuel start cnt = true →
    ∀ i q, start ≤ i → i < start + cnt → q < 512 →
    Nat.testBit M (512 * i + q) = false →
    classElim 15 (L[i]! + 64 * q) fuel = true
  | 0, _, _, _, h1, h2, _, _ => by omega
  | cnt + 1, h, i, q, h1, h2, hq, hbit => by
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hi : i = start + cnt
    · subst hi
      exact checkRow_sound M fuel (start + cnt) L[start + cnt]! 512 h.1 q hq hbit
    · exact checkBlock_sound L M fuel start cnt h.2 i q h1 (by omega) hq hbit

private def checkLow64 (L1 L2 L3 L4 : List ℕ) (fuel : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    (decide (r % 16 ∈ ([4, 5, 9, 11, 13] : List ℕ)) ||
     decide (r ∈ L1) || decide (r ∈ L2) || decide (r ∈ L3) || decide (r ∈ L4) ||
     classElim 6 r fuel) && checkLow64 L1 L2 L3 L4 fuel r

private lemma checkLow64_sound (L1 L2 L3 L4 : List ℕ) (fuel : ℕ) :
    ∀ k, checkLow64 L1 L2 L3 L4 fuel k = true →
    ∀ r < k, r % 16 ∉ ([4, 5, 9, 11, 13] : List ℕ) →
    r ∉ L1 → r ∉ L2 → r ∉ L3 → r ∉ L4 →
    classElim 6 r fuel = true
  | 0, _, _, hr, _, _, _, _, _ => by omega
  | k + 1, h, r, hr, h16, h1, h2, h3, h4 => by
    simp only [checkLow64, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_cases hrk : r = k
    · subst hrk
      rcases h.1 with ((((hc0 | hc1) | hc2) | hc3) | hc4) | hw
      · exact (h16 hc0).elim
      · exact (h1 hc1).elim
      · exact (h2 hc2).elim
      · exact (h3 hc3).elim
      · exact (h4 hc4).elim
      · exact hw
    · exact checkLow64_sound L1 L2 L3 L4 fuel k h.2 r (by omega) h16 h1 h2 h3 h4

private def L1 : List ℕ := [0,1,2,3,6,7,8,10,12,14]
private def L2 : List ℕ := [15,16,17,18,22,23,24,26,28,32]
private def L3 : List ℕ := [34,35,38,39,40,42,46,47,48]
private def L4 : List ℕ := [49,50,51,54,55,58,60,62,63]

private def M1 : ℕ := 0x1850191011581041105050101810010008401900195811410040500018501140185059100908110108401900191811011050101018501140000050001810110028000c0808800c280c8808ac0820882828080c08008004200c800cac08a0802028000c2808a00c282c880484088084200c800c8c0880882808080c2808a0000fffda3dffdfd7d7dfdbdb71d9dcdadddfdf5a395b5fdb7fcfffdb557f5fdf5bdbdfd879d9dddbfd5f3fdb3d7d5ddf5ddfd7db31dbdfdbffdcfdda757d5d9f3dd91a1a8e2b9aab9b013a1b8f0b8b8b8d299c888aad0a2b8b2938098f099b839f218e9b8faf89a98b2038088e299aab9f29be9a86878a8b8f219c898f8d9b8a1a2f9fed9ebeaeefaeefebed98edefedffee7eed3abeaecf9eefffed1effefebebefededb8ecee6d6eefefad1cadafedbfe7ffedaabfafefadedefec3ceceeedfeadbfe7ffedaabfafefadedefec3ceceeedfeaf9fed9ebeaeefaeefebed98edefedffee7eed3abeaecf9eefffed1effefebebefededb8ecee6d6eefefad1cadafe0032b022820080a00030a0228030a0b22012102202108032003230220220a0202030a022800000a0003020220030a0322022b0208220a0a02030200200108032d4343c545c790ce44c7c6cdc50d148d0d4715cd55cd809d0dc785c5c5c694ce4445568515c5949c04c784cdc1cf90c74dc7d7c4d4c5901c044714cd55cf94df410010008401900195811410040500018501140185059100908110108401900191811011050101018501140000050001810110018501910115810411050501018e4339131f1b3714345234351c573557360274371e1717171a533911155a1457165270131e1337073e431d371f5f1353164070111c5335573e537d350d0f15171
private def M2 : ℕ := 0xffb9fbb4eafabb3e7bbfffb47bffbfafafbfb7b6e3b3b9b5bbbfbeb472b6bfb6ff9fffb6aafebfbeb7b7bfb0f3b3bbb7fabe7fb67afabbbebbbfafb663b7bfb72c880484088084200c800c8c0880882808080c2808a0000028000c0808800c280c8808ac0820882828080c08008004200c800cac08a0802028000c2808a00c2808800c280c8808ac0820882828080c08008004200c800cac08a0802028000c2808a00c282c880484088084200c800c8c0880882808080c2808a0000028000c08000014000604044006140644045604104414140406040040021006400656045040101400061404500614164402420440421006400646044044140404061404500440421006400646044044140404061404500000140006040440061406440456041044141404060400400210064006560450401014000614045006141644024206560450401014000614045006141644024204404210064006460440441404040614045000001400060404400614064404560410441414040604004002100640dff7d7ffffffd5dfdfffdfff7fffdfffffffffdfcfffc7dfdfffdffffdffcdffffffffffffffdddfdfefcffff7ffc7fffffdfdfeffffd5ffffbfffffffdfcfdf01140000050001810110018501910115810411050501018100100084019001958114100405000185011401850591009081101084019001918110110501010185428ae2ca4e0263c266e0e7c863a6e3ebe26a62c80e02238a66aae7ca6fa6a1a1e2a2e3c8672263e366e2868a4686a38ae6aae6c04e86e3c2e2e2e34a672222ab01900195811410040500018501140185059100908110108401900191811011050101018501140000050001810110018501910115810411050501018100100084
private def M3 : ℕ := 0x85011400000500018101100185019101158104110505010181001000840190019581141004050001850114018505910090811010840190019181101105010101d350d0f15171e4339131f1b3714345234351c573557360274371e1717171a533911155a1457165270131e1337073e431d371f5f1353164070111c5335573e537e431d371f5f1353164070111c5335573e537d350d0f15171e4339131f1b3714345234351c573557360274371e1717171a533911155a1457165270131e13370738d0d4715cd55cd809d0dc785c5c5c694ce4445568515c5949c04c784cdc1cf90c74dc7d7c4d4c5901c044714cd55cf94df4d4343c545c790ce44c7c6cdc50d14614164402420440421006400646044044140404061404500000140006040440061406440456041044141404060400400210064006560450401014000614045000e02238a66aae7ca6fa6a1a1e2a2e3c8672263e366e2868a4686a38ae6aae6c04e86e3c2e2e2e34a672222ab428ae2ca4e0263c266e0e7c863a6e3ebe26a62c8e2ca4e0263c266e0e7c863a6e3ebe26a62c80e02238a66aae7ca6fa6a1a1e2a2e3c8672263e366e2868a4686a38ae6aae6c04e86e3c2e2e2e34a672222ab428a1a1e2a2e3c8672263e366e2868a4686a38ae6aae6c04e86e3c2e2e2e34a672222ab428ae2ca4e0263c266e0e7c863a6e3ebe26a62c80e02238a66aae7ca6fa6aed98edefedffee7eed3abeaecf9eefffed1effefebebefededb8ecee6d6eefefad1cadafedbfe7ffedaabfafefadedefec3ceceeedfeaf9fed9ebeaeefaeefeb
private def M4 : ℕ := 0x200c800c8c0880882808080c2808a0000028000c0808800c280c8808ac0820882828080c08008004200c800cac08a0802028000c2808a00c282c880484088084a0802028000c2808a00c282c880484088084200c800c8c0880882808080c2808a0000028000c0808800c280c8808ac0820882828080c08008004200c800cac081a8e2b9aab9b013a1b8f0b8b8b8d299c888aad0a2b8b2938098f099b839f218e9b8faf89a98b2038088e299aab9f29be9a86878a8b8f219c898f8d9b8a1a291a839f218e9b8faf89a98b2038088e299aab9f29be9a86878a8b8f219c898f8d9b8a1a291a1a8e2b9aab9b013a1b8f0b8b8b8d299c888aad0a2b8b2938098f099b55cd809d0dc785c5c5c694ce4445568515c5949c04c784cdc1cf90c74dc7d7c4d4c5901c044714cd55cf94df4d4343c545c790ce44c7c6cdc50d148d0d4715cd43c545c790ce44c7c6cdc50d148d0d4715cd55cd809d0dc785c5c5c694ce4445568515c5949c04c784cdc1cf90c74dc7d7c4d4c5901c044714cd55cf94df4d4390019181101105010101850114000005000181011001850191011581041105050101810010008401900195811410040500018501140185059100908110108401be7fb67afabbbebbbfafb663b7bfb7ffb9fbb4eafabb3e7bbfffb47bffbfafafbfb7b6e3b3b9b5bbbfbeb472b6bfb6ff9fffb6aafebfbeb7b7bfb0f3b3bbb7fa457165270131e1337073e431d371f5f1353164070111c5335573e537d350d0f15171e4339131f1b3714345234351c573557360274371e1717171a533911155a1

private theorem low64_ok : checkLow64 L1 L2 L3 L4 8 64 = true := by decide +kernel

private theorem blk1_ok_0 : checkBlock L1 M1 23 0 2 = true := by
  decide +kernel

private theorem blk1_ok_2 : checkBlock L1 M1 23 2 2 = true := by
  decide +kernel

private theorem blk1_ok_4 : checkBlock L1 M1 23 4 2 = true := by
  decide +kernel

private theorem blk1_ok_6 : checkBlock L1 M1 23 6 2 = true := by
  decide +kernel

private theorem blk1_ok_8 : checkBlock L1 M1 23 8 2 = true := by
  decide +kernel

private theorem blk1_sound (i q : ℕ) (hi : i < 10) (hq : q < 512)

    (hbit : Nat.testBit M1 (512 * i + q) = false) :

    classElim 15 (L1[i]! + 64 * q) 23 = true := by

  by_cases h_4 : i < 4
  ·
    by_cases h_2 : i < 2
    ·
      exact checkBlock_sound L1 M1 23 0 2 blk1_ok_0 i q (by omega) (by omega) hq hbit
    ·
      exact checkBlock_sound L1 M1 23 2 2 blk1_ok_2 i q (by omega) (by omega) hq hbit
  ·
    by_cases h_6 : i < 6
    ·
      exact checkBlock_sound L1 M1 23 4 2 blk1_ok_4 i q (by omega) (by omega) hq hbit
    ·
      by_cases h_8 : i < 8
      ·
        exact checkBlock_sound L1 M1 23 6 2 blk1_ok_6 i q (by omega) (by omega) hq hbit
      ·
        exact checkBlock_sound L1 M1 23 8 2 blk1_ok_8 i q (by omega) (by omega) hq hbit

private theorem blk2_ok_0 : checkBlock L2 M2 23 0 2 = true := by
  decide +kernel

private theorem blk2_ok_2 : checkBlock L2 M2 23 2 2 = true := by
  decide +kernel

private theorem blk2_ok_4 : checkBlock L2 M2 23 4 2 = true := by
  decide +kernel

private theorem blk2_ok_6 : checkBlock L2 M2 23 6 2 = true := by
  decide +kernel

private theorem blk2_ok_8 : checkBlock L2 M2 23 8 2 = true := by
  decide +kernel

private theorem blk2_sound (i q : ℕ) (hi : i < 10) (hq : q < 512)

    (hbit : Nat.testBit M2 (512 * i + q) = false) :

    classElim 15 (L2[i]! + 64 * q) 23 = true := by

  by_cases h_4 : i < 4
  ·
    by_cases h_2 : i < 2
    ·
      exact checkBlock_sound L2 M2 23 0 2 blk2_ok_0 i q (by omega) (by omega) hq hbit
    ·
      exact checkBlock_sound L2 M2 23 2 2 blk2_ok_2 i q (by omega) (by omega) hq hbit
  ·
    by_cases h_6 : i < 6
    ·
      exact checkBlock_sound L2 M2 23 4 2 blk2_ok_4 i q (by omega) (by omega) hq hbit
    ·
      by_cases h_8 : i < 8
      ·
        exact checkBlock_sound L2 M2 23 6 2 blk2_ok_6 i q (by omega) (by omega) hq hbit
      ·
        exact checkBlock_sound L2 M2 23 8 2 blk2_ok_8 i q (by omega) (by omega) hq hbit

private theorem blk3_ok_0 : checkBlock L3 M3 23 0 2 = true := by
  decide +kernel

private theorem blk3_ok_2 : checkBlock L3 M3 23 2 2 = true := by
  decide +kernel

private theorem blk3_ok_4 : checkBlock L3 M3 23 4 2 = true := by
  decide +kernel

private theorem blk3_ok_6 : checkBlock L3 M3 23 6 2 = true := by
  decide +kernel

private theorem blk3_ok_8 : checkBlock L3 M3 23 8 1 = true := by
  decide +kernel

private theorem blk3_sound (i q : ℕ) (hi : i < 9) (hq : q < 512)

    (hbit : Nat.testBit M3 (512 * i + q) = false) :

    classElim 15 (L3[i]! + 64 * q) 23 = true := by

  by_cases h_4 : i < 4
  ·
    by_cases h_2 : i < 2
    ·
      exact checkBlock_sound L3 M3 23 0 2 blk3_ok_0 i q (by omega) (by omega) hq hbit
    ·
      exact checkBlock_sound L3 M3 23 2 2 blk3_ok_2 i q (by omega) (by omega) hq hbit
  ·
    by_cases h_6 : i < 6
    ·
      exact checkBlock_sound L3 M3 23 4 2 blk3_ok_4 i q (by omega) (by omega) hq hbit
    ·
      by_cases h_8 : i < 8
      ·
        exact checkBlock_sound L3 M3 23 6 2 blk3_ok_6 i q (by omega) (by omega) hq hbit
      ·
        exact checkBlock_sound L3 M3 23 8 1 blk3_ok_8 i q (by omega) (by omega) hq hbit

private theorem blk4_ok_0 : checkBlock L4 M4 23 0 2 = true := by
  decide +kernel

private theorem blk4_ok_2 : checkBlock L4 M4 23 2 2 = true := by
  decide +kernel

private theorem blk4_ok_4 : checkBlock L4 M4 23 4 2 = true := by
  decide +kernel

private theorem blk4_ok_6 : checkBlock L4 M4 23 6 2 = true := by
  decide +kernel

private theorem blk4_ok_8 : checkBlock L4 M4 23 8 1 = true := by
  decide +kernel

private theorem blk4_sound (i q : ℕ) (hi : i < 9) (hq : q < 512)

    (hbit : Nat.testBit M4 (512 * i + q) = false) :

    classElim 15 (L4[i]! + 64 * q) 23 = true := by

  by_cases h_4 : i < 4
  ·
    by_cases h_2 : i < 2
    ·
      exact checkBlock_sound L4 M4 23 0 2 blk4_ok_0 i q (by omega) (by omega) hq hbit
    ·
      exact checkBlock_sound L4 M4 23 2 2 blk4_ok_2 i q (by omega) (by omega) hq hbit
  ·
    by_cases h_6 : i < 6
    ·
      exact checkBlock_sound L4 M4 23 4 2 blk4_ok_4 i q (by omega) (by omega) hq hbit
    ·
      by_cases h_8 : i < 8
      ·
        exact checkBlock_sound L4 M4 23 6 2 blk4_ok_6 i q (by omega) (by omega) hq hbit
      ·
        exact checkBlock_sound L4 M4 23 8 1 blk4_ok_8 i q (by omega) (by omega) hq hbit

private lemma getBang_idxOf {L : List ℕ} {x : ℕ} (hx : x ∈ L) :
    L[L.idxOf x]! = x := by
  have hlt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
  rw [getElem!_pos L (L.idxOf x) hlt]
  exact List.getElem_idxOf hlt

end Helpers


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 q k u e v hlo h8 h3mod h16 hN hu hM hv he
  by_cases hL1 : q % 64 ∈ L1
  · cases hbit : Nat.testBit M1 (512 * L1.idxOf (q % 64) + q % 32768 / 64)
    · have hidx : L1.idxOf (q % 64) < 10 := List.idxOf_lt_length_of_mem hL1
      have hq : q % 32768 / 64 < 512 := by omega
      have hcel := blk1_sound (L1.idxOf (q % 64)) (q % 32768 / 64) hidx hq hbit
      rw [getBang_idxOf hL1] at hcel
      have hmod : q % 64 + 64 * (q % 32768 / 64) = q % 2 ^ 15 := by omega
      rw [hmod] at hcel
      exact classElim_sound hcel hN hu hM hv he
    · exact h1 q k u e v hlo h8 h3mod hL1 hbit hN hu hM hv he
  · by_cases hL2 : q % 64 ∈ L2
    · cases hbit : Nat.testBit M2 (512 * L2.idxOf (q % 64) + q % 32768 / 64)
      · have hidx : L2.idxOf (q % 64) < 10 := List.idxOf_lt_length_of_mem hL2
        have hq : q % 32768 / 64 < 512 := by omega
        have hcel := blk2_sound (L2.idxOf (q % 64)) (q % 32768 / 64) hidx hq hbit
        rw [getBang_idxOf hL2] at hcel
        have hmod : q % 64 + 64 * (q % 32768 / 64) = q % 2 ^ 15 := by omega
        rw [hmod] at hcel
        exact classElim_sound hcel hN hu hM hv he
      · exact h2 q k u e v hlo h8 h3mod hL2 hbit hN hu hM hv he
    · by_cases hL3 : q % 64 ∈ L3
      · cases hbit : Nat.testBit M3 (512 * L3.idxOf (q % 64) + q % 32768 / 64)
        · have hidx : L3.idxOf (q % 64) < 9 := List.idxOf_lt_length_of_mem hL3
          have hq : q % 32768 / 64 < 512 := by omega
          have hcel := blk3_sound (L3.idxOf (q % 64)) (q % 32768 / 64) hidx hq hbit
          rw [getBang_idxOf hL3] at hcel
          have hmod : q % 64 + 64 * (q % 32768 / 64) = q % 2 ^ 15 := by omega
          rw [hmod] at hcel
          exact classElim_sound hcel hN hu hM hv he
        · exact h3 q k u e v hlo h8 h3mod hL3 hbit hN hu hM hv he
      · by_cases hL4 : q % 64 ∈ L4
        · cases hbit : Nat.testBit M4 (512 * L4.idxOf (q % 64) + q % 32768 / 64)
          · have hidx : L4.idxOf (q % 64) < 9 := List.idxOf_lt_length_of_mem hL4
            have hq : q % 32768 / 64 < 512 := by omega
            have hcel := blk4_sound (L4.idxOf (q % 64)) (q % 32768 / 64) hidx hq hbit
            rw [getBang_idxOf hL4] at hcel
            have hmod : q % 64 + 64 * (q % 32768 / 64) = q % 2 ^ 15 := by omega
            rw [hmod] at hcel
            exact classElim_sound hcel hN hu hM hv he
          · exact h4 q k u e v hlo h8 h3mod hL4 hbit hN hu hM hv he
        · have h16' : (q % 64) % 16 ∉ ([4, 5, 9, 11, 13] : List ℕ) := by
            rwa [show (q % 64) % 16 = q % 16 by omega]
          have hcel := checkLow64_sound L1 L2 L3 L4 8 64 low64_ok (q % 64) (by omega) h16' hL1 hL2 hL3 hL4
          have hmod : q % 64 = q % 2 ^ 6 := by omega
          rw [hmod] at hcel
          exact classElim_sound hcel hN hu hM hv he

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
