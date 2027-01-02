import OMAReductions.R_oeis_a238393_R1_H3_R1_H2_R1_H2_R1

-- Credit: @AmbiguousBazooka for the preceding proof's pentagonal recurrence
-- and Pocklington soundness lemmas adapted here.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/267f8f065c1ab325135523e7cf26734e9d3fc462/proofs/oeis-a238393.R1.H3.R1.H2.R1.H1.lean
-- This extension uses a new packed representation for partition values,
-- certificate data and witnesses. Every table is checked by the kernel.
-- In the new range, the same 218 possible indices suffice for every n.

namespace PartitionMinus
open OMA.S_oeis_a238393
open PowerSeries PowerSeries.WithPiTopology

-- Euler's recurrence up to 1204. Both pentagonal indices at 29 exceed 1204.
private def sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

private def pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

private def pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

private def gP (j : ℕ) : ℕ := j * (3 * j - 1) / 2

private def gN (j : ℕ) : ℕ := j * (3 * j + 1) / 2

private lemma gP_eq {j : ℕ} (hj : j ≤ 28) : gP j = pP j := by
  interval_cases j <;> decide

private lemma gN_eq {j : ℕ} (hj : j ≤ 28) : gN j = pN j := by
  interval_cases j <;> decide

private lemma neg_one_pow_eq_sgn (j : ℕ) : (-1 : ℤ) ^ j = sgn j := by
  unfold sgn
  split_ifs with h
  · exact Even.neg_one_pow (Nat.even_iff.2 h)
  · exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))

private lemma negOnePow_natCast (j : ℕ) : ((Int.negOnePow (j : ℤ) : ℤˣ) : ℤ) = sgn j := by
  unfold sgn
  split_ifs with h
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat j).2 (Nat.even_iff.2 h))]; rfl
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat j).2 (Nat.odd_iff.2 (by omega)))]; rfl

private lemma coeff_pP (j : ℕ) : coeff (pP j) (pentagonalSeries ℤ) = sgn j := by
  rw [pP, coeff_pentagonalSeries_pentagonal]
  simp [negOnePow_natCast]

private lemma coeff_pN (j : ℕ) : coeff (pN j) (pentagonalSeries ℤ) = sgn j := by
  rw [pN, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg]
  simp [negOnePow_natCast]

private lemma pP_inj : Function.Injective pP := fun a c h => by
  have := pentagonal_injective h
  exact_mod_cast this

private lemma pN_inj : Function.Injective pN := fun a c h => by
  have := pentagonal_injective h
  have : (a : ℤ) = c := by linarith
  exact_mod_cast this

private lemma sum_reindex_fn (N : ℕ) (hN : N ≤ 1204) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * f i =
      ∑ j ∈ Finset.range 29,
        sgn j * ((if pP j ≤ N then f (pP j) else 0) +
          (if 0 < j ∧ pN j ≤ N then f (pN j) else 0)) := by
  have hJ1 : N < pentagonal (29 : ℤ) := by
    have : pentagonal (29 : ℤ) = 1247 := by decide
    omega
  have hJ2 : N < pentagonal (-29 : ℤ) := by
    have : pentagonal (-29 : ℤ) = 1276 := by decide
    omega
  set P := pentagonalSeries ℤ
  set A := ((Finset.range 29).filter (fun j => pP j ≤ N)).image pP
  set B := ((Finset.range 29).filter (fun j => 0 < j ∧ pN j ≤ N)).image pN
  have hA : ∑ j ∈ Finset.range 29, (if pP j ≤ N then sgn j * f (pP j) else 0) =
      ∑ i ∈ A, coeff i P * f i := by
    rw [Finset.sum_image (fun x _ y _ h => pP_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pP]
  have hB : ∑ j ∈ Finset.range 29, (if 0 < j ∧ pN j ≤ N then sgn j * f (pN j) else 0) =
      ∑ i ∈ B, coeff i P * f i := by
    rw [Finset.sum_image (fun x _ y _ h => pN_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pN]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiA
    obtain ⟨c, hc, hac⟩ := Finset.mem_image.1 hiB
    have hc0 := (Finset.mem_filter.1 hc).2.1
    have h := pentagonal_injective hac
    omega
  have hterm : ∀ j, sgn j * ((if pP j ≤ N then f (pP j) else 0) +
      (if 0 < j ∧ pN j ≤ N then f (pN j) else 0)) =
      (if pP j ≤ N then sgn j * f (pP j) else 0) +
      (if 0 < j ∧ pN j ≤ N then sgn j * f (pN j) else 0) := by
    intro j; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2.2; omega)
  · intro i hi hni
    have hiN : i ≤ N := by have := Finset.mem_range.1 hi; omega
    by_contra hne
    have hc : coeff i P ≠ 0 := left_ne_zero_of_mul hne
    have hr : i ∈ Set.range pentagonal := by
      by_contra h
      exact hc (coeff_pentagonalSeries_eq_zero _ h)
    obtain ⟨k, rfl⟩ := hr
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have hjJ : j ≤ 28 := by
        by_contra hjJ
        have := pentagonal_strictMonoOn.monotoneOn (a := (29 : ℤ)) (b := (j : ℤ))
          (by simp only [Set.mem_Ici]; positivity) (by simp) (by omega)
        omega
      apply hni
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hiN⟩, rfl⟩
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = -(c : ℤ) := ⟨(-k).toNat, by omega⟩
      have hc0 : 0 < c := by omega
      have hcJ : c ≤ 28 := by
        by_contra hcJ
        have := pentagonal_strictAntiOn.antitoneOn (a := -(c : ℤ)) (b := (-29 : ℤ))
          (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) (by omega)
        omega
      apply hni
      apply Finset.mem_union_right
      exact Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0, hiN⟩, rfl⟩

private lemma partitionNumber_eq_card (n : ℕ) :
    (p n : ℤ) = ((Nat.Partition.restricted n (fun _ => True)).card : ℤ) := by
  simp [p, Nat.Partition.restricted]

private lemma gf : PowerSeries.mk (fun n => (p n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (p n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp only [coeff_mk]
    exact partitionNumber_eq_card n
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

private def pentSum (f : ℕ → ℕ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    let j := k + 1
    let t1 : ℤ := if gP j ≤ n then (f (n - gP j) : ℤ) else 0
    let t2 : ℤ := if gN j ≤ n then (f (n - gN j) : ℤ) else 0
    pentSum f n k + sgn j * (t1 + t2)

private lemma pentSum_eq_finset (f : ℕ → ℕ) (n m : ℕ) :
    pentSum f n m = ∑ k ∈ Finset.range m,
      sgn (k + 1) * ((if gP (k + 1) ≤ n then (f (n - gP (k + 1)) : ℤ) else 0) +
        (if gN (k + 1) ≤ n then (f (n - gN (k + 1)) : ℤ) else 0)) := by
  induction m with
  | zero => simp [pentSum]
  | succ m ih =>
    rw [pentSum, ih, Finset.sum_range_succ]

private lemma pentSum_congr {f g : ℕ → ℕ} {n m : ℕ}
    (hfg : ∀ x < n, f x = g x) : pentSum f n m = pentSum g n m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [pentSum]
    have hgP : 0 < gP (k + 1) := by
      unfold gP
      have h1 : 2 ≤ 3 * (k + 1) - 1 := by omega
      have h2 : 2 ≤ (k + 1) * (3 * (k + 1) - 1) :=
        calc 2 = 1 * 2 := by norm_num
          _ ≤ (k + 1) * (3 * (k + 1) - 1) := Nat.mul_le_mul (by omega) h1
      omega
    have hgN : 0 < gN (k + 1) := by
      unfold gN
      have : 2 ≤ (k + 1) * (3 * (k + 1) + 1) := by nlinarith
      omega
    have ht1 : (if gP (k + 1) ≤ n then (f (n - gP (k + 1)) : ℤ) else 0) =
        (if gP (k + 1) ≤ n then (g (n - gP (k + 1)) : ℤ) else 0) := by
      split_ifs with h1
      · rw [hfg _ (by omega)]
      · rfl
    have ht2 : (if gN (k + 1) ≤ n then (f (n - gN (k + 1)) : ℤ) else 0) =
        (if gN (k + 1) ≤ n then (g (n - gN (k + 1)) : ℤ) else 0) := by
      split_ifs with h2
      · rw [hfg _ (by omega)]
      · rfl
    rw [ih, ht1, ht2]

private lemma p_zero_eq_one : p 0 = 1 := by
  have h := congrArg (coeff 0) gf
  rw [PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    constantCoeff_mk, ← PowerSeries.coeff_zero_eq_constantCoeff,
    show (0 : ℕ) = pP 0 by decide, coeff_pP 0,
    show sgn 0 = 1 by decide, mul_one] at h
  exact_mod_cast h

private lemma p_recurrence {n : ℕ} (hpos : 0 < n) (hle : n ≤ 1204) :
    (p n : ℤ) + pentSum p n 28 = 0 := by
  have h := congrArg (coeff n) gf
  rw [PowerSeries.coeff_one, if_neg (by omega)] at h
  rw [PowerSeries.coeff_mul] at h
  rw [← Finset.Nat.sum_antidiagonal_swap] at h
  simp only [Prod.fst_swap, Prod.snd_swap] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun a b => coeff b (PowerSeries.mk fun m => (p m : ℤ)) * coeff a (pentagonalSeries ℤ))] at h
  have hcomm : ∑ k ∈ Finset.range (n + 1),
      coeff (n - k) (PowerSeries.mk fun m => (p m : ℤ)) * coeff k (pentagonalSeries ℤ) =
      ∑ k ∈ Finset.range (n + 1), coeff k (pentagonalSeries ℤ) * (p (n - k) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_mk, mul_comm]
  rw [hcomm, sum_reindex_fn n hle (fun k => (p (n - k) : ℤ))] at h
  rw [Finset.sum_range_succ'] at h
  have h0 : sgn 0 * ((if pP 0 ≤ n then (p (n - pP 0) : ℤ) else 0) +
      (if 0 < 0 ∧ pN 0 ≤ n then (p (n - pN 0) : ℤ) else 0)) = (p n : ℤ) := by
    have hp0 : pP 0 = 0 := by decide
    have hs0 : sgn 0 = 1 := by decide
    simp [hp0, hs0]
  rw [h0, add_comm] at h
  have hsum : ∑ k ∈ Finset.range 28,
      sgn (k + 1) * ((if pP (k + 1) ≤ n then (p (n - pP (k + 1)) : ℤ) else 0) +
        (if 0 < k + 1 ∧ pN (k + 1) ≤ n then (p (n - pN (k + 1)) : ℤ) else 0)) =
      pentSum p n 28 := by
    rw [pentSum_eq_finset]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk28 : k + 1 ≤ 28 := by have := Finset.mem_range.mp hk; omega
    rw [← gP_eq hk28, ← gN_eq hk28]
    simp
  rw [hsum] at h
  exact h


-- In each block the low field comes first. The field width depends on
-- the largest entry in that block. No property of the packing is assumed.
private def getP (i : ℕ) : ℕ :=
  if i < 608 then
    if i < 288 then
      if i < 128 then
        if i < 64 then
          if i < 32 then
            ((0xd5d57923aae865e12610f4c6272738fa86302730f506042520e7058021c0ca04d01c00a803c016007802c00e0050018008002001 : ℕ) >>> (13 * (i % 32))) % (1 <<< 13)
          else
            ((0xb7c6dcf5af2239c2ebf43658a62ba7512be14809e7371661791aca119644bf51d4a38c770854baa23f490f3a90671582b85c125a707b8e833ed815c4e091da03ce881967c0a90a0463901d1180c05804f3e0209d : ℕ) >>> (21 * (i % 32))) % (1 <<< 21)
        else
          if i < 96 then
            ((0xc79b5376181c6271b020c52c72f7a48dced80acf57d704aaa1094d4a2c1f282b3ec8e6289e995062c2c83bca4e39a3c895cb38f108fc1a6a0942e47d105105eb88dbd830f7bff01b0b5702f316c852498f08f58ea0f982801b1e1482f1d77051c71208dd1000f5ac701a933e : ℕ) >>> (27 * (i % 32))) % (1 <<< 27)
          else
            ((0xe948d467d1c313a4bc897e38a9649214982197418892c8507a8e54536dee8a786290fb395856a81f4f233f7c46dd4cd83f6d8e4338bf23e932bef9f42d5bf8ac28867fe324309562204d71801cd1aafc19b2d14d16e79770146779cd122ae655102aee360e616ae30cc8b8e60b5bdb4c0a163e3308f3d77807f0f152070a4800 : ℕ) >>> (32 * (i % 32))) % (1 <<< 32)
      else
        if i < 192 then
          if i < 160 then
            ((0xb5e937cb5d2a812afca58bf5c44310cfb5c2f7bda6b848b83626fc01981220488b9188982553ee94863260c2b99c513e0134807cfb383e9389a72af519a0939adcb995e053253f87176d25fb2da32912c822f207c34d0f70381ff0e77195a34e838b72b9011c52af13fb0254f9a5f010d49f5560796e1f8dc36bc9571018aa1dca90b1c1d33805009f132024068c97c1035830c8 : ℕ) >>> (37 * (i % 32))) % (1 <<< 37)
          else
            ((0xd3f51f05366113132b0f6c7313365134593a9bba395034d3eee442fb516a55f31b59c502e4482446ae68634a3e3bafb91e3348d5d004fea0a9f7aa4585848dbafcbb02147048d45cf3210eab366efe7ab58a32a8b5c293171d9fefcf8a8b8ba40ee4cf3111d5d2315f78f800ffe5f17aa8749ea5767635220fe14f18339e08c30b054f07acc504677327e2489212c5f109fbde0ed078fde377f43705a89a161903d0366a : ℕ) >>> (41 * (i % 32))) % (1 <<< 41)
        else
          if i < 224 then
            ((0xc58f4d82ad7db0b29433dbe9f3054741b3353401f58578e6b25f26bcc1960da8cefde32b8b74214de6da02b06166606f068ebaf1cb7784a1d5ad231a9e6c9f8afdf968b4960e628423a1be1cc6ebecf836e1e30ce7218b877759346fc9eb3fd181823519a20b11aaca0f785158b3a7a37255b33dbf129126c8568b0c7df8d281b2e39d0932228c1a8756d12fe8c2b9d6787485950907920428f5181004712c730834f6889b87c7bd543f1d87f1d7a1ceb2ee5c2b : ℕ) >>> (45 * (i % 32))) % (1 <<< 45)
          else
            if i < 256 then
              ((0x9a17d4068cb4475eeb28f06a610d44a1b3fa0f4dd9f8523e3715d58323b97b479f3f4c2425849a716f02a2b3d4caca1bc85334f6da9d25267e5dbffc8091ce321b0229483c1a359c63d3ced1f4726fc1c2b41a90ca2cd0594178da9c604ca1b434ad2c80beb335d094901decff14497ff2bd544de463591c2a4d8206ce65305d38ef91118f018c6e9b1034b7f2330eae68ede31790a5e41b7c0adfda81fbe005046ffd0373e250869b7ec621114b103247507e07ecf4155c3a1c3289e1ba1ac9ebfc7df6 : ℕ) >>> (49 * (i % 32))) % (1 <<< 49)
            else
              ((0xcf9ddd28cfa8dc1215ac210755b3a20ef033ec5a70f0ea6311539b5889f52508f906fba08552028646d010a1b6f7cd0e571c49d47401ecbfdbd636bcea3db036a0642c86bff69f55d11c356f6b5356752ddfc97e7504e363fd1eca4a94ddd83ba574541ae2536f6d404dafd2efa2e3bb262854d36d3769b5055dc31336dfe0dcf6c82fb9f56f0115e2c48adc097f3729158e5e6f904261c4de371fca2358ece51b0af20c7b11f120601e6520d6176c11c2dfe9ebf38e1a1f45536aa23183624631be0c166ffc4880efd14ca5b50294fe : ℕ) >>> (52 * (i % 32))) % (1 <<< 52)
    else
      if i < 448 then
        if i < 352 then
          if i < 320 then
            ((0xf7469171acc27dcdafb9024a9a7b5dec03c73000a648f441ac907a3bbb212fce854ed5e4c90532f066a8db312d4416b4cc3c064fdcd5bb8e3b7cb700686309567a8e1a27b1eef0d6272094fb9b1fff3b2409f6b98deddb341d4c8a365437868157617bd50bac942b96c9edb53f195141213eb9a930977325297a9f9d1a41558dc9916a0dfa1418548923d40976492c682721ddf99c54f00d494ff9ca1dfc18bf675f6744f72e1731063c8d6055d48872e0ce6c9fd0a80fd3a069298a1fc3c3948229e2f83605c28406f844bcd725877ec1793538ab8df29afbd9f60e : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
          else
            ((0x847c3393559e578f81fdde562ad621d0a850aeb32b5eb66136116e8cf8665d13dc3f99c7fcbe9e8d379fcd06d64d6cf708cc52ba9bf0de4e40f3744e227788e092fc2923a3a8f990585111a2eaf6ddd06f200027fec8197283bdf2a933ec17207001c1d8289ac0cd185380485a3da187e46a24953be42dcef6c9855dd3a55aa374f236d020a02f0a48bdb1fb92b7f252a45dc5f22feaa5fc5732ee416ad19ae2e438c7a467b667c317d0e487965f9ec5b61ab12fe94967ae031e088742ec5cc45d30f9c3399ef08ae1a5f8cde23f31453b6f670b275825f7c9a18a7b02046e951116991db8846cdfe3896e2d : ℕ) >>> (59 * (i % 32))) % (1 <<< 59)
        else
          if i < 384 then
            ((0x817f6214bed6bdc1e65de6816a92c8b7228d07094f9f735acb1177ffe67f14649b2289755dd0d979bc494e140b99558a21ecf76aefadd4cbaa7a5f30b3594e0f68e39339b45924fd7e63e1e635c44b9dc04577f217501e9c81b7688b623c7cf76adad22e98e2f60081b1df6d235385aaf4c2699f4c7a83371fefdc1d2ecf507f7359a2acaf944215c1040f72928661f5e5828509a5a5863c90fff8242d0e55913906bc87a58dc8d7bf5451fc94e88f2e3ecdc772aac5604171311beb74f7c2bd7a5068a71a4f25d10bc1883d70c8a3151945bdfe263a9a149a158496f09018379c50a0d740d59e9b512e16f9323cffe5046bbcf86abb647c : ℕ) >>> (62 * (i % 32))) % (1 <<< 62)
          else
            if i < 416 then
              ((0xe97a39b03f8e6ed8dbbf29e66bf1ef7acecf1830e7470628c29e81b037367970b722879d17a76336ac50e64fd172496ea21fecc22fcfdb5498867486fdbfead28f7bda2f812286e986f7f61a7035a4617ef315a58a9fb0227765f4bdd6a9e3d47049b7c84e6623ad6997e5df73417365634a636027028a315d5b6cc2aa16c50657c591baa3790fb55283b09b703123254d90f1fc17849ac848e8c49875bb713b4486d96b6804a9a740671fffd636d05b3c85c2f4c80ccc5238df24b2a54e59e7356fdc4e28573d423234b2975db9a5c72f2a9f5189d671932c4ec69283f31b9a299e7646a95b5462271723d82702e10824b669f6ff0e9b35227a0680b25001c4 : ℕ) >>> (64 * (i % 32))) % (1 <<< 64)
            else
              ((0xc3dc91cedb38c45757178d49ef0c0dcbd6b8eceb2442f77c7a522825ae64737364c9af35c70abc087cc7243940a3158563a162712d4a5d70c8e0040f24fa372e0445597a75c3b00e14e9bace6e3c5fdac1ab8c5db34c52056f22fb17b349e0cdef5f01ed560aea16855f524d80b63d6921c7142e375577d05870d747afda875e80818b78e2174c4027333730c916c8fb090d83f6378da90ec1b4ef2ea7c5c89fe2820170fb4f38d3c12ad2a584a0a6fc712c70e50e66afdf4d532899a06e075ad991988f90a58f04c62f46d6185ceab11d6590ac793088025678a7b14f57198587fc93bcb07e3a82c8bab252a66154919ca6c045fab8a5b8a2cd96c83c16673050e9d568f80c7801ab3d4624 : ℕ) >>> (67 * (i % 32))) % (1 <<< 67)
      else
        if i < 512 then
          if i < 480 then
            ((0x9a0971ff2ed08afad646437a0b8d3192e00898d8a8a6f5700319e07e4ea601cb2c34fe7ace068f0461d04eedd01955acfc822bbad6d9cd92fbb8f96e8d99e322c28365fc0c8961d0a7a7b38a1df0617192aeec2c8f6bfe9574450ad6328dd476149ae25f020962fdcd4dd67fbe0a299e7315260643433e21a60e545694b29687ea964c10629af23a0a3776bd3de1dbd1e7b6a463bce9b2b8f690091a72737281daf06f5df929cd0462988d1c3e719131267837146f938674b992335657920af4c2bc98dea489df051d4a54d7de8a7c9f719a2700024c63ba10cb38933649a3d9feb628522ba45ab2c81ac7e048311a99ba325d7e8e1eea661fcb3389171474aad14551f36a9c01b83e5471be50c504067d274115bd8c0482 : ℕ) >>> (70 * (i % 32))) % (1 <<< 70)
          else
            ((0xe48f854202bd77e0b2d85dfb1d9fcf8f8b1cccd0407e74c74550d6c1dde0b1701ae8ffe7b77ed4ed9214397b75adab7ed690aeed47fca45ca3447ceda227c69b8b654d27d6a8121d9331418c0594a4f6c48b4809a59b3055408183c9e0038202e798847cb133c6546763319375f8bcead47681e6f96f9b789fe0d7b6aabb6994a5cac7c6ea608763dfc1b7c6e9a3360a5e7884f481a0d064c3595ae05271977278e85482fa0f4f8883d75d4fed2b21a834abcbec4b95fca7cb07aed4eb477a25777224c06687439687cc7c8580f6713fe82f15418fc8f3163c6c4ddafe0598d21839203bc505ad329551360173b55d3357aec4330d91fd8843c66e07304252aa4fb2a1e6e62d9d8fe56943a9a0af2b1d406be24964c07428bf76185173d838d7 : ℕ) >>> (72 * (i % 32))) % (1 <<< 72)
        else
          if i < 544 then
            ((0xa0cf17614d424ae61e730f16b1d8f39c4085d6423cece5e36d4c65f34486983a2d319979dad81ed62801e50ce88d1cf655c0dbe4f53b74269d303dfade191bf88abb755991b03846a20c2b68e5513356c43f9433ec6d6995bb2054d9f76d78e53ecc1cf58b5d322ca5db0909d1d5526d4549f09f96e63da07b08a06003635e05d0966692fedf5d1e275df54ce23ff42af051f5c889bb4436477832d98a9e6b481402bbaf18c30eb088f4e593cd28551dc2209cffe4dd10c704d389636f0f83290c0cfeaae4681583ac68e2fa53a24c52c508e71c4828ca11757fb9e21a40084ff02c378c93b53f537a72653c01b5e3066bc6f5009e9f2bd120bb5cbab812c69543e6ac0d02905238ea738f1cb99505f043559ef69a9eabeb27c7f8111b479a093c3870f16dc74eb455bbabb2 : ℕ) >>> (75 * (i % 32))) % (1 <<< 75)
          else
            if i < 576 then
              ((0xd790386c7bee7cdebfee6579f6660a5feb4cd1709629793049d5c63477710b517fe2665d8b685af2fd5e0c1a939e281f532885a5b58fb0a85c12778dcb00209f2edb4792bc2fc43a2e14b84d458e45e40965b6da67288c385ce4012ac9e50bffe00b7778ae861754b56af35033d1ff3f340de327375fad1907f72971c736c9b057aa8cca1bcf999ff17b5dfdfebda6bc0c55a72dcee29334fa575da2631242d9f0b6979ac6c3d508ba181c39c3d5131246adcf0ca6dd009ff57f36d896d7fbd124be0f56f635f19d2515a3fe131ea740674e9a611126c11cd11f75ea8e4818e2580ce2630e84323d71ec37a5c7749df181d23fc8a3bd2bdda1ae0dd1c489b6e9298e34c868da5690e4b929104b431b8520e4f9d0c4025c979356455726345a3b5cb2d9e0771a300ed86b454cc10aa251c28b41b4 : ℕ) >>> (77 * (i % 32))) % (1 <<< 77)
            else
              ((0x8a2d31849c6afefd234c83611026475585d275187ce93f3f608998139af876c1b8bbd631ac83776c70e6a6f29ef437ce044b6b546267e1e02a92279066076fa948a13a9ae2db60fc7d43500a597047965c3061ce768302244fb057a01a133664952ec26b5348c743c4c6eae4c8344f27ad4a9a90063658364b3a312cd717d2f9b3eb477dd77f97f23184f56743f042ef6a0f10237c77408f32d903a4aa21d9a73d5881f27e29958ba0fc3a4a250452003a6ec872376229b15c8ce3c6a26e349eb54d42f60becffe231fe03c08a3c8bbdad812f7e6679c61ba60651072d1e436b45f45d210b412adc1414af15ab43220f28b66497f8f9d524760526abd2d94779b57ba50f24bb0da923bd39c6441022e2d3f89b80e2e288f02121f416d299a6ac587c1f774af798e57c24fc6f1de1c3829abe14d7123e1c6055eac7c7db967821 : ℕ) >>> (80 * (i % 32))) % (1 <<< 80)
  else
    if i < 896 then
      if i < 736 then
        if i < 672 then
          if i < 640 then
            ((0xa9fe0e1705f7ca2914b928752680ca4a9819330ca9a0dff0e7c106f45e599a4a9686b696b4ace192f18b971c81cb570f3b7d20e1378f793e99bed3310677e7705928d4327f56b9b9e17689a9463343cfe570728e704d41db1f0034ae1b417d84acdbbb7d32b4767c0e394e3d73178180dd8af03f4f7d71145fabd85df4772dc3948a2d2cf15659ce6adb560ec2c2eb955119960aaebe8c94decd43c3e37c585cd827a24f4d02d9bac2a82ae1020b125136c7fdf8055f6069f45b4b879334d111e928c509412092f3029f719acd3f157a391a6629a991f04f0095d5ef1a8f98cd2263914ff8d3e52a320d9e94d92ea4fa8f93cbc83a2e33a4a022fd920888cd900c47911239deac052fbc32eb709275baf2867cd2fcb1b5d2e55b598b547e3b2a401ea3d3789aacbcbbca0b6bd9698b252d8d2392634df90c9822bf2fce609151dc32b82f603c3fdd : ℕ) >>> (82 * (i % 32))) % (1 <<< 82)
          else
            ((0xc94b5830321fd7a9dd604bfd9b405e7946b70e8f5ab6d7dc240af6ca3569f10ae40b81149403a642d81fa60f69ee86e88164cd5e79e3f4bde96d8b6dc0682d96cbed8aef256716daecb8fb111c41c8e011f8be7f88eaac3cc2c2f332855648274df5e04efb842c8e487c4bfa343df3e8d991aad766c7672fc1c3d10eade170d2f68f3f1b49e9ddc466b7c43ef0267d9c1daab166654d2d282b7b34aed7c618b2470e366acdce333b5ceafdd7c91dcea6a641558822df1ba045c9a2f5b2544e284dde845e286ce91504c7e17f7db3c609c6754c7adcc550b86fcf1f73c48d70cd09feea57639957455ef08436d4f525f4c74421082d1dc718e15742903ee9d637bcfba7e7cb5013be913b1dc23767b62c4a390c79b77e774c5b2421436525b44048fa321dc29633b91eeab813c4b8d8686313f3df510786d4b74aad2ee3438afa4bf9b6e8e222ca3cbe4b13af151ca01b : ℕ) >>> (84 * (i % 32))) % (1 <<< 84)
        else
          if i < 704 then
            ((0xe60877e1bd9577c10157036de7ede2513f6835a2a96d165c6e2d36f9fe524ee9b1f199663ea0bf15f8b2b3be96a080e4afa5dd3330e2d745ed0f3aa89c2552120ad7231c185c52893d35c8a95d0d67e160907ceee9539dd32bf2d5dcc4fa0e64165a2bac0e255e272f37caa8f977828c59bcd9117126e23d416f1350a5b743a4e8829ff1248c32734288978df25303d0cb58aad6786ff76d0231e76603df759a65dc53bacfc5930d3b1c7eec6c0e10f5506ece77afefc99c2ab943d85cf0499936b6241fe50dd25069bbd992576c56dc7c1ad7ce7d21cc59563e4e2a6cbd8f0c372554b8f12b3506fe3cf722051370655318f18feee6f9535b99eb6365c6059f913e49d244bf1befce4221f391198268143ff3abe7df64943177afbcc407e688df7c0ffd44477529317231c8683cf79aebfc57e5d3370e00e875ac01519431e421f7c3764e72b6539ee4a1dfb8cd3321e6d099ed26876775 : ℕ) >>> (86 * (i % 32))) % (1 <<< 86)
          else
            ((0xfe4a1c14bf3e33351926abf2dd1499df62ba45a630aee7f1acade29f4de5f96e5cdd8239fe302f9988d6d045d38950bc67172a38f98a35ca01c0f5fc3a888aaf8e8dc0e694085f7473881b7e89b8330a3079b9b3c1cc9a39afe29834628af516baf51ca7f0e52636e9d42d20ff73a059c83f073c34558019c5991946d0dc8e5c6b2d5cd3922b924edff6796531365f8b8d066ab903e317ef21cd853a274641a4a4abc74faa7f2f9fb8b74715effc66c1796a3fa699bbea44ea6b0173e6fa6b70fbdab638ba3c6ea2e554bb00443c4f9205699b362d4acef7ab9b762964cd41d8694145ccfc2a0e60367afc0f5ee76ca2a3fd5bd470b998f5b0c1f089f257a4cd7454d3c7a43ee85d53a555a55e4ecf5e37c0164fd3e6bc31f702e1b9824e4c2e760b75195a5ed8aa4d48b30fc16d6ac3ea11de47455fd5ebab8426fb4c6ec64232ff85701a0e3a5ede363f2ad79058bb685c7738c23c45bc36e5bb3f32a97b21 : ℕ) >>> (88 * (i % 32))) % (1 <<< 88)
      else
        if i < 800 then
          if i < 768 then
            ((0x883f78eea70d72286351941047f4c0599399780900db79f20a28e9392acb532cae203b82a4d54175b9c892199c071c5275a4296fa1541ebdf2d97f07ef067482f52075a5d9fc7726a3518e826eb8d9431ace4cb1d9e3a250151d385ef4fd54bc78efaac26de2eb5828680b220e971576ae895af1fadee7288f8b414456a97255069e2359819b33f674f37d590e02fd58c66cd8ba97684d48bde451bbe9c89b9215f5b640fb2add3994a31a290998b6fa62a3def1846c420e9accf1db0b97af0ae807e3cfe53e7ff235bb9f7284f13d897577ad5a8d69e0819ccfeb702d4d69938b656ce370e7ec652c16a3636b1e5e69341629803189c74d08f0cc904ec87f2eb3f9185da4c18016dfd62a4acb85d02ca82dddc7ce2795a20872c629c57a1cabf34b034092600984a76c9dfbf4f39e4d75b01593fdc64321974623ca4b16f26311ddc8b45ff5a268b53648f5defcde6f11367931e908b607e2d417ddfc0bf522b90a3eaebb7688c68a0ef825 : ℕ) >>> (91 * (i % 32))) % (1 <<< 91)
          else
            ((0x8dccc6dd73967b731a6309943d690ef6ba7f474878c97ba07412b898d56a42d1f7def4f866e57822341b6786c43ff76d3e817aef924a0a776c8538d78b2004b9bb16420eb1a9b30a0fcae2200402edf8b1cd017a480204b9dc590ecaf96388bb76b7bcbb970478c0daf9b890d38ed737136a5cce16c52ff9685c2d85ad3772b8ae3f89aa3db782e0b679e7d5356363df32a13bf21ef0b727db1ef64a1aaf5355cdb75d30f8653500c9464a8e5fee891d8313a3659ca3bbbae01645be9e23b498d9c7184490aa15a0eba4f576cdeb3c5d578ff2c6ae312d388c6439e08c7a0453fe61380e73c34dbee3a57ee94f381172ff6eea0a9be58d31f3d44958786c93b4d569b56015d0ab7c451e248660969960f3e91af36a3eb030c8caf61dbcd534760b6b61752cb34b7445596ef079428b2682624b85c8672fc961d8554a44201ca4b0c24c2f27628c5e896d27c429b7881a17137db81068514b173f0988b8951356b4b8304792e530cda47427f994b627342954aaf1 : ℕ) >>> (93 * (i % 32))) % (1 <<< 93)
        else
          if i < 832 then
            ((0x8f93121c24927798e68f12e312fa6467e1fc2342014ff00e0ea1fcd4d60398277543db0bf092411e06f66cab93ac96a78b7f818669a22f0d5eed0b0e72e2a3f8ed2c2a19d2af06dbab4fc9256ddd7512d31ac6b4fc17727179f014532f0ef66575b4f206eac109409fc6eec24771756d51c6a6370a9ad17400de7b923583a7ba916daac84a2068392077a2a23be82553d04a86832571c8c8c5a1ca33366f0421ac59ba00c08f538767479b356e83b74fe57da563900bfe4d895330b2f7274794ac02fcac7a697eda3160890981dafafc768d973262ad0657baabd646020bbe697841f636a184a5935d1f90d56893c161ef823a9d5b9f4f4c4dc730514d25c61274ade9d2028dc2b7d20de1369b6ab112fe9a56f995de3f8c53fae1905f326aa7f6c8649a4124ece1f6607fd6b1c805fd2cd2900f40b8b2d94ca349e4aea729fba9618066121fe8b4a4fd2a4712a48fced37318fd5f43d874450ed3e314e3eae15554a30bc9ae0547a2569a1e4199943892864505029b3e8ccda87c6b : ℕ) >>> (95 * (i % 32))) % (1 <<< 95)
          else
            if i < 864 then
              ((0x8da5727ee1f7c963797bc301c3dff4aff52093660ec1981c60861ab33444c8cd1047cc12af958e4a141f53fa6013df02d777995478439852023a548cc393ec0ecb0548fba743109ae1b6d7f7faa1e003bda48ee7c6d241cd1df6142f7227c11b9364bc2e593515f56518f413603042eea24965f1f8bde363b8571f03dea297d6a7ddd5db72ab139e932116e8b1c346e7b0754e6ceecbd5276782bb46595a8abf95992cc65d85bbba32ed37bb15902b71412c00eac79095537a045279b92281bfa1c447875f72b871d06b23b6f4d3224320edc91a99bea6a67d48d0694201ed29cb1cd8432cec87dc4c7a3c309e14ae3ede5f63c3d14951d786ec01a4e1f451cd9f3516a8d3481f1a4f781cdd16caf9bdf3c530b613784a69e2bb3c3078d8161e6c9b0832b5d7708d26f65b32d8725b18490db3dec49ebedee4db4c0ba14bd202c6894feaa684d9e591c45f7fcaf9c7851945b1e2aac102c41ee593f95ea451c946f0ceddd3b62065d3316a649c8db01e4600d1d2c61b9d144af6769618d6cf473dd9fe92 : ℕ) >>> (97 * (i % 32))) % (1 <<< 97)
            else
              ((0x885aca807b20f56c7aa3842f5058d50184f4902bec6780424df5b0e18b96e2d8ccf974bd9ebc24971ca42d266c811d33e03735b537b475555f9f7e995ea6dd4110ca0c8ad3c2093c78ce5a85b0a91f691d6e86d6d308bb2de0641d7d162827a5e87242618e841b15bdc562c9b3926f2bb18b517ee50ab3bbaba1c1a566cf4d096c58ec78a256d8dd2b01a19f266fdf13f8858666d527910642ab972a87c865ec0a9e2761a774d3a7143ba7635a52f46a91707e663084cccbd0c2458c8b7f26bb450962fd53d845b2096e884abcebfc505e64085a3866908be7728f90d981c5003df401a2a197ad35b305b61eb500eb8f2ff681e2d27e3933ae02903b36e3e4e042916ae670e1ab3837cec974eadb290e0d86bd82ae5b4f049971c641a19eec1ce3cdebdab0e849b66331b782135f755eb4c02eb50a85f4ffe7a938fd536cd92b8edcb6b84a3b4617e93b12302a5f95e46e6109b5512c238c48a1b29f78779412200f958a43f2d0507289c9a7ecbed2e09dc2d649a353db4f5daa63c26782765127974aff9e1d06e6bc287fcf : ℕ) >>> (99 * (i % 32))) % (1 <<< 99)
    else
      if i < 1056 then
        if i < 960 then
          if i < 928 then
            ((0x803dd5a0aea6bc76cd48b07c83d8a8048eb8d3b07cc9268c80dd882a1078b58d767190c5bdf0e2bd7a9d4444b36805e858a2f6ccd44c7c8cb15d0209da215234352bb3433cd9d597f281c98990d08332cd3e754d2099cce28c051bd9690927a77837b4d9005c46e0afdd9b0956239badfff2c46434c75e776ec052958310d53e103423b8e7804ab35c1ad8a3111e5b1a27e1b80df2f48f34e3c007a653a3c5f19cdd4071a58898f1157e2d4febe1b6c875201b398be44212fd9657d4b2e8a371c8b87f63c066642dd705424e369b59a1bc60c857eb8509fcecc5f2dfce21af4724d853cf42247681bc270cb280c1db86751c14eb26e4a1cd07acf6ef4382cf6040b2942b83528ec0e41af2293c311bcac50dcdc53e7ccecc9f76b70566d84f0c11f2863310fe69f4c3f6917dab36302f938dccf141a300f66bbf2d796d1aebb143b5c7cb4697e99f4af1c8e668e95efc050988fe6a53fc2a5774fde79ae706c93f628476f1842ed0935052c2084613513af9c53f404360ea8787bc9439d6b957cf4afa6c74c72264715829993581ce15ca22998a : ℕ) >>> (101 * (i % 32))) % (1 <<< 101)
          else
            ((0xebf368fee2986ea6ac88584d9b8a712736d3b01c32f5fef0be6d9a2ad1b62170af79bbfa8e987440bd845ca799bb87124a58dbc8b9ab25a9a1d7fbe8bf8a6c6f030dd3153e7538edd73d1d2c3b91d1c0d2e085f7aa295e1e83ac70e26371119e8b309a5554f2aab3c41b42b2e86f2d3df27dde8fabbea373125e0c348f770729d664c2f074f7a034ee9422f0a5c8cd270ef3a19fcefabaa0ac911f1dcfdd6231a06e24ef7a622d5e567b7f37f5e604a41d86185ca41e1d43ca965fd46cbb53e01d37e300bbf0a0b50c44eed37b5541cb3c3d199105c8c6e285d9a544c03973982b22dc7f60671af0ade108e60d14d94c72ed1b491ff0fdc00d5864f06de0cf68c7d3db25b6859f72e64414cd925cf5b9ed6c68a9a1c56a03c609104680f7de4b4469391725d72ce069689374a537c29a10dc58fd1e537e3c37caa0e257e19555b14d363945790ac390f580c51ffa8866e371e83fb05c9791d3ad6d1d0eca121d600cd201ca4b8d1b82ef0921841d587637ed22123e3043bedcd2fa4f784e1459acf53885248319b1a1a65c90b3a982587bf748f5f46af1ce : ℕ) >>> (102 * (i % 32))) % (1 <<< 102)
        else
          if i < 992 then
            ((0xd48c3dd42c5b55d3ab9aea07f5cc43cf993f85d3f84c9feee383c44d0774b22ae9c69003de13b4bca4ca228d28337beca6ed8ab1b5481a448a456237f7ec36de34ae341745c5cb93801354409800a765fc48df8483f002d9b7a878a0db1f202a3f4c5d052d5af4aa9a90ef4f8c710b64c2ab1a757c9484f517b7e1506a09c71baa408eb4d08a618cf8c2618ca4469f891e38a72607f3cfb410ea0f4e83befa80c9a7a87ed1db42dff77e94f86a86a5e6e4bf84f82ab2799e292d1e37f752ba010be04d74d897436447c8989ef7a085007042601e0016f87ef4c6a64a0a6bd9b36e1e95b32101e5a6f97e679cd276d5a2a33c1e99f80e8a638a0f64f9be93517423d2df835f9fccad29fe5651b4169a3b595bdc7c6fd831315de1d16add55583e9fe31549adb9e92f64fd5e54c4c6c1ec1b7cb2300073617e516d8ec116734486970ec6fc0d4e37a308da6dc03154763084be4b21bbb3dfc2e13eef21abfe22482a9d52ce78871053c9a253f6455118748a1f272a9a1ef7994e42940932de5a4d1b5f45ff21f93ff256c37307642fcbbeb0f26b3d6af30cdfd79b567e7e67f68d : ℕ) >>> (104 * (i % 32))) % (1 <<< 104)
          else
            if i < 1024 then
              ((0xbbab9954bc28a7d3f198239d9b6d1de60c864aea2aa17fd867a0aad89895d3a99e1be9b3d228aeda9b7b3655610faa8f3a81eb9587a074de77e521346591208e290d26925365de5fe9c2909df68fa039459c39b2c421638dd2d587662a3a8ffd9837e2f970b007ba07d68925d5467b596d3f55ec351ff260f74b8b3fcfc7f9252a94b76e47ec806ea7ee35e3ea3a83cd5391e791bdd5b5dde1402d67fcef5e75308a35c6a19582eb09e7abdb5c2aa2d5e46a8eadc9b640053866c50b823b15b107478093697519a085997b1ac0b77b9aae603b29641afbadee8a7ea15193676bdc980efb404923363f6129bd00d765c82be0317367bb5d0fe01cddd163b80238ec96ede602d5b875ae557c5426ed3511bc94f405ec2fd48b195e9d371042fcfd34389614efcede2b9e7413c4160ba94b912fb2cbba08b7497cc0aa1c42f748fa85ee0d814c7549fb37db2e918950e0f9e0caaa58bc468ce93436bd339c88640591603d3e44a503349c657ffc65cfc5fe53fca53e483b48e45e0cc343b1bf48fd0ef7056ad15de44a90203274f163987c583dfddbe73f9e96c8880cdd298c764304467ddaf5e1685e : ℕ) >>> (106 * (i % 32))) % (1 <<< 106)
            else
              ((0xa2918d420923bfb685ebad1274a9c6b90d0aeb475484852e0ed3b396806b9f0fc3d2d6f00779e7de390cdf111c992c2585057b6bfe4e8b5208e1dec658cbdabb7f2822c860aae60d383d8c68cd5f61dda280f5efc37dffc19f0f4779acf8e7c11ed734ef49a10a8f493295cc775cd965d792847f5d7314b2c2672d4f67a548276cb76d09f677936e7897dd078fb21f278e9d0e0136a4620702b7084f8e28fb5ee584663c023a4efcfb53cead8f12a4e6258bdd9e6e78f91cd781b04aa75e9ae1fde6c1a9ea5327a0478825b010ae333bc626b35f7da1efdf5789e1d6c52df9b6d60f6464bae54341cbc486e6b84e426f1ba0b250fe7d991f19c2309e30f257bd34de7d2239035f7f2edb34d0a5c64aeef356061c980a510665124ee4812c506345e7af924964ad6bc34552358002223d8347d874dd00d42ac3d2416bcecfed4d7641e597401fde09e77826c5f45044ee8fb3dac23a526a207532d5d5209f643b50226e75220bb3cbbaf533001390af78f38e2e19278d785780ce36dbc8907b6c5577bf91b8861a234c1c30cb50a815b8aa59fda2ea32bc1c6469d85060bc257d59f9a30ca11757ef3beaaa2ee4685527 : ℕ) >>> (108 * (i % 32))) % (1 <<< 108)
      else
        if i < 1120 then
          if i < 1088 then
            ((0x8a46c861dc376ce4e85ee55cbb0e147c0e35132c34ddb3ff0622ecf8027e3b408854a052e6cb2ce90d5ed7e8c466c2db4d014ea415885f76c48c3a142b230c87b0d06f5dd9c953e614a2e07fc9e49ecb62e1e6e0f547e629e50ce4245ae18e945a7c85569a59fd170df242a3aa7265fbc2712e12d1e4b2afecace9ed88abbef33a766bd8f6499f5095e5e7e3e5d0736cf3fb997c7e755156bd1707c21a6cc093da0c79cc9b578c03098b0c77eb496fc160750d510fe3b3f0345374ebfac5ed0de511b0ef79b88d270ccee466aec5138408535af76de72203b9ca052d4b2216a3ce9d1ca3270e9c9e46c1213f7f82b9d08bccefa4a0846af459877bd1641f993f7506cf1f8910beb89ac5ab4452c7e4ff198f6f40762d3edc97feb1d2a50c302d2cf825b96b6f747bf222a041d31453bb3c45ef2b56dd980dda6c57290e5d15869ac8eb6e7b9d5b11adfd374a5240c0a952b3af80062b3624d4d3bc8445bb6f08703117b5a9b33336a6022e5ac7a7e3846c53f8cc51422d38af9583d39f360d13362f6915a74ddbcb61c05421b119bcb67b8d469ec9ff955e9b5c0e8882be5ca23ed4221dc15bf8efe48cca8f4a2a5be470203032e599b9d1 : ℕ) >>> (110 * (i % 32))) % (1 <<< 110)
          else
            ((0xe727a6c9c9ba2a72503a7e66f807bd4fbfdd4bc27f21a0ff00fedb8f59dccb8e2a20e7e52d3f3ebd26be74963ded42f6a0a577d0959451dc6f7e071862c742068abcfbb71697f47afd477b850ac014d7c605152e25084a310cb9ec02d3cd26a78358e323358f055a7e83c5b47b50c9ab37e85af8580523ba06bfe0896b49cd7a874d2990e1ff8cf7de0b3e7b42413c75b9614f52e0348bbcb4c79a064dce101df6212fe05b5df934cc16c960fa04462700e69c2791bb62f5c69261c6ac4e0a88812ca22716c6518b64fde57fa8e45841c1c75a54ac177b8ac9ea3c572b427eb05e2d34e4cfe71a8619ffd146f3ff435d893aa780935e1afc2d09d5eb6380fa08e016f375f6d6fcc389036473d2c74c55278896cadc36ceed41835cf957b3d05b4268c02d1c929d44315dc6b2fb9b88f444d940107fe2e9e74aebce7f31bce0b0a03db3bf6a36b685477bd61b875da3edce2e8fcfb718e8ea33fc96b452a41514d9b6c986c30a0bc6015b3db2bf4e46fd48b9905c81452a9ca86d188720f0594ba678fd7c350790fb43f8f6af70ccdb665ef389af4b0763d7cde52da1d59a2c8212a5f5addda0fde64e11043e7946a3e8423a5d83d8f32875890d0d1d : ℕ) >>> (111 * (i % 32))) % (1 <<< 111)
        else
          if i < 1152 then
            ((0xbe0096f27969f3b2f86ada4766735b8e1776ac7849e0dfaaddf910ebac1dc485d3433d56b3e620b079fe7541e0342ca661845df473e38cb52a3e1d2e706d96eb540231a1cbb504ef6b75d6a37a6ab09c93c46242b260bf42e6e564851ae65ff11d956f254e0d47cb2a3b92972dd9eec5618d512fbb8572daa5c7f9d75acc8bc4163e1481c2756181d1cbe65b08e0cdcb192927e4e03089e8f5b0938fcdf214a9eac45e9739a8e97b5da79d4085451f8e75412ffa8a1d107bab180c2fdcc80502ad9578278c3dc46be1db78366bf434ba89b06120d9f4ee1b20c00890997621ea9ae969001460ca61e7831e158246a6cbb2953a20d9c196ccea33f0a6ed65985e11b29010fcdd5f6ce7d7f9f78bbd08fdef5b6273ed393434ffbfa5a793f1794db4646794bb188ec962b94ff59d06418ce3979f64ba10854fe58f734ea9029dde007b81ea9aa1ccabea5f881cdc5a15ba1526e54defc64b7a96f3d13b796e9c2616a58a57e130b31050ddf90b5e8edf1215059eac1839213b5f19037c0368b5a0f01031b6c16c0d47c1ff4ac431e987b4978614814968c62dc79a053f3b054436d384cad7bcd5aff0f92068a7a2c6edce246e2c179e6877fcbd18205f6f8c43a076b6f0b6 : ℕ) >>> (113 * (i % 32))) % (1 <<< 113)
          else
            if i < 1184 then
              ((0x99b05388fb1a3559179cc1352acf9285f945d7202d0159b71c468416123b8482fc1f8072b00c4b80b455bc44e14c09462ca5b6d2c1a0d956b1784d2807f0e10e48c25b3442142b39001e729f3e9b33c2fe8fa593596d9eddcc1057c0d37ac27e539b03aefbb84708256e3cd8d205b2443e860472c2d4c2af810cf86437ccd62683add47434de9cb9e799cbd72d95c241aaa7a9b4a4607ad9888a8495dca3336a2ef9506f0387153163627bebf6321b6cbaa174284a57e25f3b4e82bf2175b8f65f74e79f6c13b6ffa997080ebd68d7dfb44d591029bfe44ac678939eec92fb8ae472662912f9559c26e328d1eca4be28d6e3b2b92a50ccf4a1409a0871c47834ce9f413e3336676f19c3b784a0b6393263a6572d668900f66b5af0e085557c249ea1a2457dbf00bc9530891a90228e7e3e22de9ffa4338d0dc105d15112b2151aeadeaa1f5fb37d1206d9a118b8372c9eabe2f7663a44194513fcd0be3c0002cad77a38e3498eb27afd14df74da152035366d8dab808ed14981af41ea544bb5ee5fb9a2f1c900fc4bb484ec3537907fbc0ce5370ebe878c20aaff3ecd933ab59c46a20a208daef84a8d9ebe08147dc4cc90acf8bd7a1ae0a4c558882a6c18a4d3bb2d4a35174367d54ae8aeb : ℕ) >>> (115 * (i % 32))) % (1 <<< 115)
            else
              ((0xa4aacdbfd90bb515ce6483d5366379ed257fc5769ace5469773be3619d992e6e4f0856cfc60e0954175e5a593bd3d7a8e7816efbfeb8d40d8b8f8e7d024f1acdab304f896d667b559896c091ec3748cf1a5f9d5e5051708488ad368c4a553ecda4d5a7bf4827fd1585bf97c1762cddacc766975f7b44824f0559ee4dfef1d9c832f3f76e0b050540e50f171be8d503607372a474ab811340d5e2bfd864077ee6e8e6e4563701c4a09acf32566c326a9d482e26f1a789dc7f0a84c093f66cfb93719ab0eb5ef49e88ba52ec6324838c0e2285ecad497321b14db5f9a7450339710c08c8e315a97a535c30633e46cf2a2eb36fca92b8b5758e5324bfed9c8c54485b12ea9d0355b7cd509a1cd6b22c0295399271352a729ae70f5ed2627e7d3ad9f49c4fb245ff741438435720289890cdf : ℕ) >>> (116 * (i % 32))) % (1 <<< 116)

private def checkPent : ℕ → ℕ → Bool
  | _, 0 => true
  | start, cnt + 1 =>
    decide ((getP start : ℤ) + pentSum getP start 28 = 0) && checkPent (start + 1) cnt

private lemma getP_zero : getP 0 = 1 := by decide +kernel

private lemma checkPent_sound {start cnt : ℕ} (h : checkPent start cnt = true) :
    ∀ j < cnt, (getP (start + j) : ℤ) + pentSum getP (start + j) 28 = 0 := by
  induction cnt generalizing start with
  | zero => intro j hj; omega
  | succ cnt ih =>
    simp only [checkPent, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have h1 := ih h.2 j (by omega)
      have heq : start + 1 + j = start + (j + 1) := by omega
      exact Eq.mp (congrArg (fun x => (getP x : ℤ) + pentSum getP x 28 = 0) heq) h1

private lemma checkPent_mem {start cnt n : ℕ} (h : checkPent start cnt = true)
    (hlo : start ≤ n) (hhi : n < start + cnt) :
    (getP n : ℤ) + pentSum getP n 28 = 0 := by
  have h1 := checkPent_sound h (n - start) (by omega)
  have heq : start + (n - start) = n := by omega
  exact Eq.mp (congrArg (fun x => (getP x : ℤ) + pentSum getP x 28 = 0) heq) h1

private lemma checkPentOK0 : checkPent 1 172 = true := by decide +kernel
private lemma checkPentOK1 : checkPent 173 172 = true := by decide +kernel
private lemma checkPentOK2 : checkPent 345 172 = true := by decide +kernel
private lemma checkPentOK3 : checkPent 517 172 = true := by decide +kernel
private lemma checkPentOK4 : checkPent 689 172 = true := by decide +kernel
private lemma checkPentOK5 : checkPent 861 172 = true := by decide +kernel
private lemma checkPentOK6 : checkPent 1033 172 = true := by decide +kernel

private lemma getP_recurrence {n : ℕ} (hpos : 0 < n) (hle : n ≤ 1204) :
    (getP n : ℤ) + pentSum getP n 28 = 0 := by
  if h0_7 : n < 517 then
    if h0_3 : n < 173 then
      exact checkPent_mem checkPentOK0 (by omega) (by omega)
    else
      if h1_3 : n < 345 then
        exact checkPent_mem checkPentOK1 (by omega) (by omega)
      else
        exact checkPent_mem checkPentOK2 (by omega) (by omega)
  else
    if h3_7 : n < 861 then
      if h3_5 : n < 689 then
        exact checkPent_mem checkPentOK3 (by omega) (by omega)
      else
        exact checkPent_mem checkPentOK4 (by omega) (by omega)
    else
      if h5_7 : n < 1033 then
        exact checkPent_mem checkPentOK5 (by omega) (by omega)
      else
        exact checkPent_mem checkPentOK6 (by omega) (by omega)

private lemma p_eq_getP (n : ℕ) (hle : n ≤ 1204) : p n = getP n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [p_zero_eq_one, getP_zero]
    · have hp := p_recurrence hpos hle
      have hg := getP_recurrence hpos hle
      have hcongr : pentSum p n 28 = pentSum getP n 28 :=
        pentSum_congr (fun x hx => ih x hx (by omega))
      rw [hcongr] at hp
      have heq : (p n : ℤ) = (getP n : ℤ) := by linarith
      exact_mod_cast heq

-- Primality from trial division and Pocklington's criterion.
private def noDivFrom (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivFrom p (d + 2) fuel

private lemma noDivFrom_sound {p d fuel : ℕ}
    (hd_odd : d % 2 = 1)
    (hfuel : p < (d + 2 * fuel) * (d + 2 * fuel))
    (h : noDivFrom p d fuel = true) :
    ∀ m, d ≤ m → m * m ≤ p → m % 2 = 1 → ¬ m ∣ p := by
  induction fuel generalizing d with
  | zero =>
    intro m hdm hmp _
    have hlt : p < d * d := by simpa using hfuel
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ fuel ih =>
    unfold noDivFrom at h
    split at h
    · rename_i hlt
      intro m hdm hmp _
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · split at h
      · cases h
      · rename_i _ hndiv
        have hfuel' : p < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
          have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
          rw [this]
          exact hfuel
        have hd_odd' : (d + 2) % 2 = 1 := by omega
        intro m hdm hmp hmod hdvd
        by_cases hmeq : m = d
        · subst hmeq
          have : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hndiv
        · have hge2 : d + 2 ≤ m := by omega
          exact ih hd_odd' hfuel' h m hge2 hmp hmod hdvd

private def isPrimeTD (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 then true
  else if p % 2 == 0 then false
  else if p < 317 * 317 then noDivFrom p 3 157
  else false

private lemma isPrimeTD_sound {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  unfold isPrimeTD at h
  split at h
  · cases h
  · rename_i hge2
    split at h
    · rename_i hp2
      have : p = 2 := by simpa using hp2
      subst this
      exact Nat.prime_two
    · rename_i hne2
      split at h
      · cases h
      · rename_i hpodd
        split at h
        · rename_i hlt
          by_contra hnp
          have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
          have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
          have hsq : p.minFac * p.minFac ≤ p := by
            simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          have hmne2 : p.minFac ≠ 2 := by
            intro heq
            rw [heq] at hdvd
            have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
            simp [this] at hpodd
          have hmge3 : 3 ≤ p.minFac := by
            have := hmp.two_le
            omega
          have hmodd : p.minFac % 2 = 1 := by
            rcases hmp.eq_two_or_odd with h2 | hodd
            · exact (hmne2 h2).elim
            · exact hodd
          have hfuel : p < (3 + 2 * 157) * (3 + 2 * 157) := by
            simpa using hlt
          exact noDivFrom_sound (by decide) hfuel h p.minFac hmge3 hsq hmodd hdvd
        · cases h

private def powMod (a e p : ℕ) : ℕ :=
  e.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1

private lemma powMod_spec (a e p : ℕ) :
    (powMod a e p : ZMod p) = (a : ZMod p) ^ e := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    simp only [powMod] at ih ⊢
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private def facProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: qs => q ^ e * facProd qs

private lemma coprime_facProd {m : ℕ} {facs : List (ℕ × ℕ)}
    (h : ∀ qe ∈ facs, Nat.Coprime qe.1 m) : Nat.Coprime (facProd facs) m := by
  induction facs with
  | nil => simp [facProd]
  | cons qe qs ih =>
    rcases qe with ⟨q, e⟩
    simp only [facProd]
    have hq : Nat.Coprime q m := h (q, e) (List.mem_cons_self ..)
    have hqs : Nat.Coprime (facProd qs) m := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact (hq.pow_left e).mul_left hqs

private lemma pocklington_prime {p a R : ℕ} {facs : List (ℕ × ℕ)}
    (h1 : 1 < p)
    (hF : facProd facs * R = p - 1)
    (hsq : p ≤ facProd facs * facProd facs)
    (hprimes : ∀ qe ∈ facs, qe.1.Prime)
    (ha : powMod a (p - 1) p = 1)
    (hgcd : ∀ qe ∈ facs, 1 ≤ powMod a ((p - 1) / qe.1) p ∧
      Nat.gcd (powMod a ((p - 1) / qe.1) p - 1) p = 1) :
    p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrdvd : r ∣ p := Nat.minFac_dvd p
  have hrsq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact r.Prime := ⟨hr⟩
  have ha_p : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← powMod_spec, ha, Nat.cast_one]
  have ha_r : (a : ZMod r) ^ (p - 1) = 1 := by
    have hmap := congrArg (ZMod.castHom hrdvd (ZMod r)) ha_p
    simpa [map_pow, map_natCast, map_one] using hmap
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at ha_r
    exact zero_ne_one ha_r
  set d := orderOf (a : ZMod r)
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha_r
  have hd_dvd_rm1 : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  set m := (p - 1) / d
  have hdm : d * m = p - 1 := Nat.mul_div_cancel' hd_dvd_pm1
  have hcop : Nat.Coprime (facProd facs) m := by
    apply coprime_facProd
    intro qe hmem
    have hq : qe.1.Prime := hprimes qe hmem
    rw [hq.coprime_iff_not_dvd]
    intro hqm
    obtain ⟨t, ht⟩ := hqm
    have hdiv : (p - 1) / qe.1 = d * t := by
      rw [← hdm, ht, show d * (qe.1 * t) = (d * t) * qe.1 by ring, Nat.mul_div_cancel _ hq.pos]
    have hpow_r : (a : ZMod r) ^ ((p - 1) / qe.1) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    set v := powMod a ((p - 1) / qe.1) p
    have hv_p : (v : ZMod p) = (a : ZMod p) ^ ((p - 1) / qe.1) := powMod_spec a _ p
    have hv_r : (v : ZMod r) = 1 := by
      have hmap := congrArg (ZMod.castHom hrdvd (ZMod r)) hv_p
      simpa [map_pow, map_natCast, hpow_r] using hmap
    obtain ⟨hv1, hg1⟩ := hgcd qe hmem
    have hvsub : ((v - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub hv1, hv_r, Nat.cast_one, sub_self]
    have hrdvd_sub : r ∣ v - 1 := (ZMod.natCast_eq_zero_iff (v - 1) r).mp hvsub
    have hrdvd_one : r ∣ 1 := by
      rw [← hg1]
      exact Nat.dvd_gcd hrdvd_sub hrdvd
    have : r ≤ 1 := Nat.le_of_dvd (by decide) hrdvd_one
    have := hr.two_le
    omega
  have hFdvd_dm : facProd facs ∣ d * m := by
    rw [hdm, ← hF]
    exact dvd_mul_right _ _
  have hFdvd_d : facProd facs ∣ d := hcop.dvd_of_dvd_mul_right hFdvd_dm
  have hFdvd_rm1 : facProd facs ∣ r - 1 := dvd_trans hFdvd_d hd_dvd_rm1
  have hr1_pos : 0 < r - 1 := by have := hr.two_le; omega
  have hFle : facProd facs ≤ r - 1 := Nat.le_of_dvd hr1_pos hFdvd_rm1
  have hFlt : facProd facs < r := by omega
  have : facProd facs * facProd facs < r * r := Nat.mul_lt_mul'' hFlt hFlt
  omega

private def getCertVal (i : ℕ) : ℕ :=
  if i < 2016 then
    if i < 992 then
      if i < 480 then
        if i < 224 then
          if i < 96 then
            if i < 32 then
              ((0x837f716d6b67656159534f4947433d3b352f2b29251f1d1713110d0b07050302 : ℕ) >>> (8 * (i % 32))) % (1 <<< 8)
            else
              if i < 64 then
                ((0x9bcce4b1b8cc561f0d83c05f6f177ba5cae36fb4d8ec560afd6ab356a9d469d4ba551689 : ℕ) >>> (9 * (i % 32))) % (1 <<< 9)
              else
                ((0xfbfcfd7e7eff4f9fcde4f0777b7d8ebf4ba3cce471b85bfdeeeb6fb3d86bb5ba8d2e7b39 : ℕ) >>> (9 * (i % 32))) % (1 <<< 9)
          else
            if i < 160 then
              if i < 128 then
                ((0xb8ed7b3ec5af6b3aaea5a8695a4e8da0e819de6b9a66597e5995e5192e418e6338b6238760b825fd : ℕ) >>> (10 * (i % 32))) % (1 <<< 10)
              else
                ((0xf7fd7f47cbf1fb9ecfadea78fe2f77dcf71db75fd6f59d573dcef37cd72bca71dc4f05c06f9bd6ef : ℕ) >>> (10 * (i % 32))) % (1 <<< 10)
            else
              if i < 192 then
                ((0x9ff3f670cd599b31e60cbd9632a651c9d91720634c638ab13e24c458870fe16c2583706607c097fafd5f8be5 : ℕ) >>> (11 * (i % 32))) % (1 <<< 11)
              else
                ((0xc2f83703dfbbe776eeadcfb97726dfdb3b5767eccd95b2763ec0d65abb55ea8d29a4f46e8bd15a2342e84d03 : ℕ) >>> (11 * (i % 32))) % (1 <<< 11)
        else
          if i < 352 then
            if i < 288 then
              if i < 256 then
                ((0xe9fd2fa2f37e4fc7f89efddf7bdf78edfd9bb175ceadd47a8742e83cf39972ae4dc9391f20e3dc5f8af11e1f : ℕ) >>> (11 * (i % 32))) % (1 <<< 11)
              else
                ((0x8ef8e18dd8db8cb8bf88387186985f85d85985385183f8338278238218057ed7eb7e17cf7c979d78b77977376d757751 : ℕ) >>> (12 * (i % 32))) % (1 <<< 12)
            else
              if i < 320 then
                ((0xabdab5aa9a93a8ba7ba75a67a49a3da39a219f79ef9e39c79a99a398996b95f95594f94d94994393592f92b91d907905 : ℕ) >>> (12 * (i % 32))) % (1 <<< 12)
              else
                ((0xcebce3cc7cbbcb9c89c77c73c6dc61c5bc25c11c0bbfbbf5bcfbcbbc3bb9bb7b47b3fb23b03af3aedae7ae5ad9acfac1 : ℕ) >>> (12 * (i % 32))) % (1 <<< 12)
          else
            if i < 416 then
              if i < 384 then
                ((0xf7ff67f5bf47f43f29edbed5ed1ec3eb7eb1e8fe87e5de35e09dffdc7da3d85d81d79d69d4fd3fd3dd2dd1fd0fd03cf7 : ℕ) >>> (12 * (i % 32))) % (1 <<< 12)
              else
                ((0x960cafe56b28f938c91e41b1f58f7c79e34316f8a2c3ce1930bb84ec2160f3073834c146057025810c07e006fef7ddbe9df46f95 : ℕ) >>> (13 * (i % 32))) % (1 <<< 13)
            else
              if i < 448 then
                ((0xb03d75eb8b5c1addd60eaff567ab2d50ea834e7a71d3568eb44da1dd0ce85f421a0dcfe67e73bb9c5cdee6db3699b3cd5e66f319 : ℕ) >>> (13 * (i % 32))) % (1 <<< 13)
              else
                ((0xcbce56f2678fdc72e35f1738adc53e1f70cf84dc1de0d70277ffbf0df56f7f79fbcdde36ef76f9b7bdabecd364fb19d86ec2b609 : ℕ) >>> (13 * (i % 32))) % (1 <<< 13)
      else
        if i < 736 then
          if i < 608 then
            if i < 544 then
              if i < 512 then
                ((0xedbf5c7a73d09e52f22f867c27e04ef6774fb83dbfedaf683b37d97ec8f5f7ae3d67eab7557aa7d49e9a746ba2dd0be80f38f999 : ℕ) >>> (13 * (i % 32))) % (1 <<< 13)
              else
                ((0x8fce3c58eb63a78e3e3838cce329892e22187ee1c7870618583fe0fb838e0a1818e04780b5fff7e75f4b7c6dec77ab5e717925e3d7785ddb : ℕ) >>> (14 * (i % 32))) % (1 <<< 14)
            else
              if i < 576 then
                ((0xa84e9eda7569aba66e947a48e905a2ee867a0f681b9dce74d9cde7359bd66cb9b2669f9a6e665994e63598165cd941e4f79286479910e417 : ℕ) >>> (14 * (i % 32))) % (1 <<< 14)
              else
                ((0xc4270dfc347023bf0ef4dbd16ed3ba76e7fb9e6e57b8cedc5b6a6d9db4eed1db2b6c59afe6bebae66b97adeeb55ab8eaddaa0ea6ba97ea1d : ℕ) >>> (14 * (i % 32))) % (1 <<< 14)
          else
            if i < 672 then
              if i < 640 then
                ((0xe4778e1e11f821dfdf7a9dd3f749dba76e3db376b9d8ef57dd4cf4d3d327463d0df3a1ce0f37fcd9f35fcb2f277c96721dc8571a9c67f14b : ℕ) >>> (14 * (i % 32))) % (1 <<< 14)
              else
                ((0x87530c9e192c2dd85970a76121c1bf822303e5ffebfdd7d02f95df02bdc97b82f5d5eb7bd0d79baf345e06bbe17786eeddda2bafd750ee98dd09b929 : ℕ) >>> (15 * (i % 32))) % (1 <<< 15)
            else
              if i < 704 then
                ((0xa1db414e766ce5f9c1737e66e7cd0f9933324e639cc57977f2ed6562c9d39357251642cc7898f071df637cc6e58ac315562a9c5318a2712b6250c417 : ℕ) >>> (15 * (i % 32))) % (1 <<< 15)
              else
                ((0xb4ff68eecbad95db0bb5ebeb80d68dacd758beafed5b1aaa35436a54d43ba86f4fa69d5d395a6c74d2e972d2b1a52f49168bcd125a22f4446886d107 : ℕ) >>> (15 * (i % 32))) % (1 <<< 15)
        else
          if i < 864 then
            if i < 800 then
              if i < 768 then
                ((0xd943aeff533e9e5d38ba5af47fe839cf039c9f2f1e54dc9f3932724fe475c85790271a7e317c1b381cef5ddeb7bd1777f6ecadd5bb98772fee3adb97 : ℕ) >>> (15 * (i % 32))) % (1 <<< 15)
              else
                ((0x8209820780ab80958047803f7d537d037ca37c817b357a9f79c979ab79a37993793977cf74fb741b72cb723b71c370ed70876f536ebd6e896d736d616d4f6d39 : ℕ) >>> (16 * (i % 32))) % (1 <<< 16)
            else
              if i < 832 then
                ((0x9b9f9b779a0f99539739959f959b957594c3944593a7908b90238ff98f158ed38e698dcb8ce38c398bdb8b5788ed881986f5857b855d848b8477833f82c782b1 : ℕ) >>> (16 * (i % 32))) % (1 <<< 16)
              else
                ((0xc205bea9bd6bbd35bcffbaafbaa3b93bb855b477b3e1b345b07db047affdaf99aeb9aea7a7c9a793a553a529a2f7a1e3a1c3a1ad9fa39e8f9e279cbf9c499ba7 : ℕ) >>> (16 * (i % 32))) % (1 <<< 16)
          else
            if i < 928 then
              if i < 896 then
                ((0xe747e6c5e33bdc85dac3da09d943d489d459d2a3d259d1ffd1e3d181d103d0a3cf7dce7dcdf7cd1fcc2bca39c91fc8a1c857c81dc7f9c6b9c56fc461c3e9c24b : ℕ) >>> (16 * (i % 32))) % (1 <<< 16)
              else
                ((0x92ccc9116445f21b19069c7c2e3c571e1b8ed3c64be2f2316bf8a62c438e217b0a75834fc1416097b04898222c01e6001efa077c13bdef5ef62f60b7854bc28dd7daea43 : ℕ) >>> (17 * (i % 32))) % (1 <<< 17)
            else
              if i < 960 then
                ((0xac76d5b5ea1474e67a5dbd2a5e92a7479da212d03a680233d0b9dd4cebce74d33a579ba9cd926678f33bb9932cc87e63bb319597b8cbcae5df72deb95f6cacfe550f2763 : ℕ) >>> (17 * (i % 32))) % (1 <<< 17)
              else
                ((0xdaa6ec2e75febadf5d689eacb742db9b97cd1fe66bf30b390a3c743e2f5715ff8a7bc461e1896fd2f7d0bbdecdc3bee1cf708fb738da79ed1c7627db007d7caebae75d13 : ℕ) >>> (17 * (i % 32))) % (1 <<< 17)
    else
      if i < 1504 then
        if i < 1248 then
          if i < 1120 then
            if i < 1056 then
              if i < 1024 then
                ((0x82fc6097b81a560513805e5fe137d74df2057c0ddee097a77de64d7973de2bf7825de07f780c5d95d75125d31174865ca7d7282dc7fb71eddc27770745c14d701e5bf296de7db6af : ℕ) >>> (18 * (i % 32))) % (1 <<< 18)
              else
                ((0x9c99671579c2ee6ec79b24e6777996165e1f96afe5ab396196534594a2e4b8792cce478190ba636ad8cb1e2f5d8a62e260d88e2e1f7187ae61d518720e1ad585666142d840760fdb : ℕ) >>> (18 * (i % 32))) % (1 <<< 18)
            else
              if i < 1088 then
                ((0xc4a3f0341c013efd89bd89eedd1bb2a6ec15b9aa6e5bfb8056d6b5b531ed455b1c66bffdaf5f6bcfdaef66bb55abde6aacfa5db69737a546e9501a52167fa99e79678839d746746d : ℕ) >>> (18 * (i % 32))) % (1 <<< 18)
              else
                ((0xed997afb5ebdb7abdfe891f98e3e5ebf87d3df5a770d5db0f76b99da3b7660bd7c2f5e01d7627590fd5ae74da1d09af40bdd0097350bcce772ecfcaa0f2a67c9b5f2605c743f1403 : ℕ) >>> (18 * (i % 32))) % (1 <<< 18)
          else
            if i < 1184 then
              if i < 1152 then
                ((0x96d772d896590aca6039422721e064026c78d98f0db1d77e379fc6e2f8d9ef163d625a7c492f8822f0b4fe0f40c12f780ab3003ddff6bbeda77d5a2f7b15eecfbdc877b242f24d5e474bbf53 : ℕ) >>> (19 * (i % 32))) % (1 <<< 19)
              else
                ((0xb965b6fa3edd6adb33fb63bb6af56d473da51bb39f766c96c80dd7f7dafe9f5ee0eab67d4cb5a945b524d69d4bd2c4fa2d234254e8448d0651a009b3be3e6a7accb95994e3323f65d45cba15 : ℕ) >>> (19 * (i % 32))) % (1 <<< 19)
            else
              if i < 1216 then
                ((0xee50bd995fb057f5e0beb023d53dfa5baf3f25e6d23ca1af9117f1383d982fb28676470ec7bbd87b3aa0c7528ce6e5dcc3039769f2d47e4a3bc310785057097ee0f47bd6e3797bef1e3dd655 : ℕ) >>> (19 * (i % 32))) % (1 <<< 19)
              else
                ((0xa0ae99fb459e20d9c59b98bd5966cb9665b95b7f9557b9354b8f78b8ee438e9918db158bded8ad678a44b872d785c6f8315582943816798111b7f9a57f7817ea497d3877c6d57b7b57969d790cd781fd : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
        else
          if i < 1376 then
            if i < 1312 then
              if i < 1280 then
                ((0xc54afc5333c4099c3b47c207dc1bafb9c0bb843fb79ebb698db57abb4b5db496db4251b40fdb32f1b28e3b286bb1f79ae5a7ad213ac8f1aa8dfaa6c5a84e7a73efa6925a5949a4531a44b9a2457a0c73 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
              else
                ((0xfd7e7fa2b9f9c41f8d65f84d1f7ea3f7a0ff6163f6023f3e27f3a55f219bf03fbee337ec9dbebeb3ea059e6809e1eefe120bdd1d3d5b99d4249d3295d25add157fd02bfca973c8363c6ca3c6095c5f65 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
            else
              if i < 1344 then
                ((0xa14c6d08cfe8209b401359f213cf80c6762573a3939bfc4cdeef66d3173621d9a518cc84ce5b6ef2d29b939efc74eb6379fb18bf78b5d1c5a2c62caf7163d58757cc3297615f87065f1818c6c02b15fe48efee33 : ℕ) >>> (21 * (i % 32))) % (1 <<< 21)
              else
                ((0xd31e7e8ef9f3f42399bc5cad72e3433f17e77894e5c3d23e1e46f0681f7ad01bd3ccdde72ee5da370b45b4b5dd9456ebf6535f0adaeedcd5e466aa73353fdfa999dd351a69938749531a40ead14ede86f67430a1 : ℕ) >>> (21 * (i % 32))) % (1 <<< 21)
          else
            if i < 1440 then
              if i < 1408 then
                ((0x8d90d6311318ba1ee2d185897dae1dea3872d760fcbd80858dfc04f7d6a1de420d78b6cde19ab780c5ddf4c777c8ddda721766095d86c97520fdcef4d7250e5c588970b0f5be0036d9b8db51536cbfbdafe8b6b35ada8553 : ℕ) >>> (22 * (i % 32))) % (1 <<< 22)
              else
                ((0xa92a36a139da809de9f75fa6e1e693f21a3241e8b569a2c22682f01a0b5468209b9f2ffe762579ce3167302f9c67fe6e9c19a404666435994bc66481b98cade543d793cd264f17590e50641a838fbfb63a0f18de83e36651 : ℕ) >>> (22 * (i % 32))) % (1 <<< 22)
            else
              if i < 1472 then
                ((0xf032e7ae707eb4a97a84b5e87c6fa0ebbe7129793871e0038f7e0bbdf0b4778f71dbae4f6aab3d8c20f544ffd40c574c9d5cf4da73a9f1cb0e9f09c31bfa10ef9b1bbc2f26e6439b8a83edcb81b4b5dec86e7b0eda6be73f : ℕ) >>> (22 * (i % 32))) % (1 <<< 22)
              else
                ((0x9a27ef33300666435cb1453937e5726a9664bddbc7d8a18bfc771791062e61ac4ccfb88b9e30e5aee1a9c2c340118569130a7ade13ad0c272fb83f2f702d69e04d46c078bb7f13aafe1815fa924bddf597b48e2f6122de7a1cbc86a7 : ℕ) >>> (23 * (i % 32))) % (1 <<< 23)
      else
        if i < 1760 then
          if i < 1632 then
            if i < 1568 then
              if i < 1536 then
                ((0xcfd08b9f322f3bd6ee7550bcc563795d01f23f2ae41f8fc7a19b87bc970a109df7641bdb9a3763ee6ea82fdb6147b5c4b76a9f5ed0498d9bcffb25117649df6b9742d67037accfb35549069ae12d3154da1da474126be7407dcd6b39 : ℕ) >>> (23 * (i % 32))) % (1 <<< 23)
              else
                ((0x85d20f85a40784eb43832de180dffd80a0357f13ab7ef4397ee4437e39b57cfd337b7f677b21537a908d759feb74fd377331f571a5d1716c7b71571b7124cb70ae9d7034b76ebc096e67176e30c96ddaaf6d94a76c33c16b432569f15b69b42f : ℕ) >>> (24 * (i % 32))) % (1 <<< 24)
            else
              if i < 1600 then
                ((0xb832c7b76973b65ebbb4f707b0c86faf9cfdaaf593a9c8c1a63f75a45793a2276ba092359ed0719e710d9b37ad9a6c739987eb99651b99360b97680b92ddab8ffe6d8f7f498f7ac18df65b8cb1dd8c5d358c50138b469b8b0f3788c92787f1cd : ℕ) >>> (24 * (i % 32))) % (1 <<< 24)
              else
                ((0x86a70ac2a8e260b7a27053a7f809b9ebf26f25f538c2f2d481787cf5bc062e5df2372edaacf74e4edb9da045caca9ae564ad723f9eb87860dc0c23ede02b36860e2b30432596ee26ca06ff632f0db1096fd86e5eec2deb9615c74aefbdc5738162b8d4df : ℕ) >>> (25 * (i % 32))) % (1 <<< 25)
          else
            if i < 1696 then
              if i < 1664 then
                ((0xb1d44fd8e4a76c666a3630759b06b0bd79af9ea8ee3352d01fa7108cd2f65ee8943274298d19ed071ccca5de5d8c9b2dd39b96ad5acb0e15e5708eb28f9e391385ac897f264053731ef5838e57d1c6fa59e310c3b16942f89f081c4b141e2206ff1032af : ℕ) >>> (25 * (i % 32))) % (1 <<< 25)
              else
                ((0xee1d4df69da4fb1be2bd5de07e92220f475347a23c17d04f7de679edf308fa7983667c7bbf7dfe540ef2114f73eda7a961ebd1acc3e815f873614ff9a41c7c7c34fe37b6ef19dd7b8c35b7c3189be02602efc32fb7b32d1b9d443dbe47bed30ebb684c57 : ℕ) >>> (25 * (i % 32))) % (1 <<< 25)
            else
              if i < 1728 then
                ((0xa21da46874299a14c68e8430efa0e727e7c007199b6da660846596d44164f9f6593957964b006592999ce48c2c79000dfe3838198cbcf4e32e2058b4a17e2d1a6d84de88e12890f83ff09e0a74ff7ec863dfa5dd57e4de4df78e957b40e1de8ec9978861c5e04375 : ℕ) >>> (26 * (i % 32))) % (1 <<< 26)
              else
                ((0xf5d5827d55587f453ca7d1308df204d57c6cb63f08fc47aee7ebe991e3f9d13ffe325c4f881887deebbc7696653d1799bf3d7681c9d0bf71751c5c4c4d1f0b6083c0bef0ee48501b393116cc0cb7b1b47aec15263b038606b4ea75aaf5936a49b29a75631e902d4b : ℕ) >>> (26 * (i % 32))) % (1 <<< 26)
        else
          if i < 1888 then
            if i < 1824 then
              if i < 1792 then
                ((0xa351d4b443b48e87e8b4d096e9d9bce967355d84666db69c9008f191f54d72028ae63be342c7498b38cbcf4f19539e6306ea4c5879b987f01bf0e8162e1bdd9ec354d4585fcef30a774ce10f443c21a12983025a705b52de06f337bfa4bd37e680defb55125ee4980bdad14f : ℕ) >>> (27 * (i % 32))) % (1 <<< 27)
              else
                ((0xf10c38be0380bfb8fc28f68f1f7ebf2da3d54c04799474eef868c9dce6f87b919e1f5ac0c2eabcc7fd4f188b9f0e0972ddc4ce540f67c74c43f8ceebd7174aebe03ba49bccc367789cce6ec0eccda4006db30865f647d596c4402cd84155dabe437b56eeb769f3eebd1ee325 : ℕ) >>> (27 * (i % 32))) % (1 <<< 27)
            else
              if i < 1856 then
                ((0xb673317b4800dbafca741aec5bbbacddec3acbef89ac839e3abad35fab775bbaafb45da8c3527a5b71b7a52d913a0134139dc504d9d99bd79bc22af98df94f919e4c38efd0a18ed15118de27db8b7eec58b670dd871ca0b8556faf85481c384a243d7ea49217d2d7a77aaee637911b17 : ℕ) >>> (28 * (i % 32))) % (1 <<< 28)
              else
                ((0x883ad09c321312e10fdca70862d1183cf463c162980606853c302b20157edd17bbdc94b25ebfb8e2f3d012f7947515bc4b18dde0844a2ed97bcd744782cb9c2b49dc258f72ddf83316efb87ab67521f5af9e91ed570d656434a5db1b88b758d7eb3ac18c0e9605cda5af94218d79a2872bccf94d : ℕ) >>> (29 * (i % 32))) % (1 <<< 29)
          else
            if i < 1952 then
              if i < 1920 then
                ((0xbfb146fddfb2386eecca47733c4d9b8065e1daf34b66c7513e3616138fb003c03d774c13697fc1434b9fe89a39f20bcf820cbe64266032fdf05797b4760cb1ddb2656e4ce32a6ee11947f0d2c9c9ceae4b5cf172537b27925e492c842b7963e6a7ab1e9d06f8b469b4c5150a56228fa4b1120563 : ℕ) >>> (29 * (i % 32))) % (1 <<< 29)
              else
                ((0x866dcb3e17ab295858f01de0adcef580e98e2df68b9657952f06de3897af78ddf23de0844a37755f3edd4e6503751a284dce65ec970ec1c6dbe20f736f1701adb6ec4b56dae87c5aff94ad6be7a47dae9d3d56b6c8ec59bfb9ed66c38ded96ea2a764b3fcd591ec35b62e8fc8d88f850761b78c5d84ebe37 : ℕ) >>> (30 * (i % 32))) % (1 <<< 30)
            else
              if i < 1984 then
                ((0xde74ca97722069fdc12ebef5c15915d3234c57026bf73bdeac376f6b03cfb97600eecef43a1afba3da6b40db39acbd5ebead4bd9baa9c93e69f1a47da497bb2686ef8c997ec69ee5b4eb7d96a1d1ae53d06bd94a94cbe4ffd92b933228de4cc430f92636e4e3c063038d689bc62756c45892a5c0e2395343 : ℕ) >>> (30 * (i % 32))) % (1 <<< 30)
              else
                ((0x983a17f72cd38fa653d874bca71bfeb92636e4f22b3888639c507dc72305c58e350f9f10708d1e1fad258c266042d8474ced3064d7cf60adcef5c14bb77d820b8f8702d60eae056402ac03082877d8b6952faa6f96df4abd74be47d5377be44dbaf543ce75e586b81bae2f62973c47d5ae73a26d5ca883c5b7e504fd : ℕ) >>> (31 * (i % 32))) % (1 <<< 31)
  else
    if i < 3008 then
      if i < 2496 then
        if i < 2240 then
          if i < 2112 then
            if i < 2048 then
              ((0xfcb72ef7f6f445efd5d66c8fa8a3d71f00e80fbd6c13b87ad4ec90f0e1be2fdf3db0e3bdfe98bf75dc43cebb3f6ffd665ae83927244bf1afd674e2bc7a17c4dc70638830785702a09a5dfb2efd7b9d16c43731b7fbee5d803bd9e26023b3366a5363ad5e56aedcd61d5a225cba5ece4c745ec51c673ea52dccbbca65 : ℕ) >>> (31 * (i % 32))) % (1 <<< 31)
            else
              if i < 2080 then
                ((0xcb4f4069c5a8e64fc2f83817be2095e7ba7df2f3b613b95fb4df249daf5c36afa9c31c93a6ac765ba63f8833a6261c27a54f4f3fa5481933a39f20b9a360232fa13d4943a0e65bd3a065792da01b2be99ba6967398650abd921cf5759103d5ff8b4399b189c34c2b88a4937d8326be7b8171a65b8129c185811f365d80c603bd : ℕ) >>> (32 * (i % 32))) % (1 <<< 32)
              else
                ((0x9355eee2c95e7b96e4873d5d72015011f8ed09b0ac6a5ccafe3305e02f168733638988966cc4b302856215c34e71075a13187b2c715c37f36b86166c5be30abe774d7d4f9fedbc1ac02c5de6b700aeb609dc3734054cab981fbe6dc6aa4036dea5655f6f21581ab75ac65c5babad80add21dc776bdb7ed9b571f670da98dcf7ecd3f9d35 : ℕ) >>> (33 * (i % 32))) % (1 <<< 33)
          else
            if i < 2176 then
              if i < 2144 then
                ((0xede8c5bcf6eb441cfb1b4ef13cb40d5b7e4d9140eefd85fe1f6f53c807ada71073d6847952eb3b5ca3f4ac84dab9c2c9823c77e1cdce22d6bf270fb1cfb781924c63bf8d1087df455ddc6f3f442ef6a85c739b31a1ce7d949bb216b3ed6547590eb727abf17ce5d5240826ea08c745f44201adb9c5c9724cdde38f7e625f3fab2bcc3461 : ℕ) >>> (33 * (i % 32))) % (1 <<< 33)
              else
                ((0xd050fbbf739b3c79bcdb633bcf3530eaabcd18045b71302723bc4183c2a70f630ecbbc6484286d02b82efb05d53086c134ff69aae0faf569d5ecacba35f65dc684028aeda0a0f066e6e1f5ee59a5bb58566866d0e3989d60316554a86678ec0ab34e2b53ff998a1ac851627a06c2b83ac4c416071ae91f8171a65b603090e4f7e60c98fdf6f445ed : ℕ) >>> (34 * (i % 32))) % (1 <<< 34)
            else
              if i < 2208 then
                ((0xa6d092acf4c20a629e9497a15dd1b2d7479a1ff1217743a365b3e7a0375f5ce636295999651b0032d429927654cb4a83ca87c1aed93ceeb23724745422e3633cbe9c40d7238b8654255eb0adac99ce00c8592dbe32f693d7c0fd523af4047b4c5dd3d62cbbb75a20e774d758a62e8d42276dcee5b85db88799c5770aa246b2dfba87ea5b99324b4b50e45123 : ℕ) >>> (35 * (i % 32))) % (1 <<< 35)
              else
                ((0xffdf93fb3fdd62ded7e07ce6d2f6d5d1d21ed88b7d4fdabd1b0c7b3fefa61f67a869d5e8942ea53cc26c790f8258e0dfef7fa62f1d94960643b0d357e8f59e111bbe76c5f0cbcdbf8a123957348edf1cd60c0de3874d2c1c62f57aa78970ae72703bf8b81db6575037b5914408368ea77a06cb8457c2d65715defaafe73ea754c91e0969da41e49d3a13f6c1 : ℕ) >>> (35 * (i % 32))) % (1 <<< 35)
        else
          if i < 2368 then
            if i < 2304 then
              if i < 2272 then
                ((0xe33cbd4bfe14a8d639d8080c2c9d807259f5ca82b0067c373bcedbc0e7ce4afb667520e5b0dc19addb01285811a6d092acfa5daba6c9a278c27fba233fb11f9e3ebeca19e0563d519c05b240f9b316698b9b1be4b919a19b438d99c186dfd9551017ab94eec35b594a287fe59436db151942dcfa9993144f69592dc31e9b8cc1780b98ad73523d856ac838184ce88c49 : ℕ) >>> (36 * (i % 32))) % (1 <<< 36)
              else
                ((0xb594380e5d4ff67133ea28b75da74a431e3cfa1562f510d03b0749068048ab16f34914d9b39a19b438dcc542111ee6097e26df29be8186794ab92ae9c907f10336354310cf31a0656a9d8689523e8c33cdce36e1950957ab0c5684afd839b26c62c169d6d4be0a98c871b043285bfd809b51c0abf0d2ae8d5f6bea27b6f25e3c5cb77b82a54bbb8903a24dc96db356ae46f383e1 : ℕ) >>> (37 * (i % 32))) % (1 <<< 37)
            else
              if i < 2336 then
                ((0xb03c0ff54ebf8dfc625af862f519eb8a4537fbaddb2c1ee6b698073cfab1da8533e782ab303396a14c93a657008e70f91017064b641ae6f8678d9e0177162762f90e588612506961d5fb37078654255eae16529eeb9839b26c62dee90c8b3b7a1004064de3b7dbc9178e1f484add11fc6c9369b05c8dada5a7cf47f66f107ce658ef4f2863613338089d822a5b7c15d4c71ddbd6dc083a8f : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x8688fa4dab0ca84abd5e140b363f0c1a5cb29e57fae8d9b8eff36a13f45fd343ca41bf6e7f69657e29c3ead2f7832becedecdba1cb8bd8415491b7b06e785d6eec14f5cfdcd44949f7b992c5bacf723bf71c96e30a127c35bc1a6ea96b7228236856cb332ce9ed915fa1215a19d545bcb428eeb77d66644d8a16cbc0209625904058a83b0cf006c5f60eeedf4c2bc6a9a3f1d6ee600127ac7af31d29 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
          else
            if i < 2432 then
              if i < 2400 then
                ((0xe78de4f7afcb8e3908178f1abf848f126ece039df015c05e7b30b81fd0759bc6e0e1e9af4a12afd16ded83d39a270cf9cf33d55282fe2df9eda6dc4154454e787f6b680ef0f9cb5ca9e1bbd6d4e3c33c01b17f80ed076deef1aa68fc7db1ea3eb43b21296d0ff60781fea9eb9741aaffd59e63048da85ba61e934d5e368ee698aa4f688d06bcb0cd9a01b49c0cf18206216362b7f45013c3b851b027 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0xe097de8279dc6ac8f721db87467babd672715ab5d5be027d59cd903a76c5cb5bf2d5cfc9120655c7b82f2a2dbfb67a0dad67b5c6f1a8dbb4283266c7b420f9da3fac53f2dda3a2bc9962d5a0e9df916b9d50e2776d9ab56f1fd997991b35cb96a1be7283966f276fbf952973a94191b39ea227919d4e38e18acee430e987eed0732b86c0c918b1854fdb35b77bec08eca97af6b525cf77bcbea51d75dac24d2b : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
            else
              if i < 2464 then
                ((0xbff8336cf1dff62b9b676f6dce495af6f37202b57b6f2047c98dad0ed6f6aed1299763675a31632ae3ac53f2dda3d2fe08858a6953e07419340e8701d959ecbd76f15cd8336e1b06684bac4cb333c966124f98a8dc08f0cc182fc136e4f0ea4c6832203187b6f8e5d02f1dcc7035b0c7fe2e93651303143443dc538825fea598bfe9675b04dfc65f81e3efc5683c627775b5b599cbb40548eb05d1ae01997ee2efc75fef : ℕ) >>> (41 * (i % 32))) % (1 <<< 41)
              else
                ((0xec3f6cbb53f8f1abf8489d5cd54254bf4e859ff78dd31629a0d2f0abd37c843bff8336cf1ef71f9a6fdbbda93044e8eec34c2d575b97a0183f6ec97df2326bb0ac242cfbebe821ecea9a407626cdd6684bac4cb397b9df9399657f6e70a2385c5290d8ce0eaf54579b81d49b47b6dfb73fb4b297e649a7b8dddee543f6f776922ed495dc5fa61e3db703535d103dbd623721e76cd1c9c9c75ad9fa941af6aac0e4503d9a5ec8e40b : ℕ) >>> (42 * (i % 32))) % (1 <<< 42)
      else
        if i < 2752 then
          if i < 2624 then
            if i < 2560 then
              if i < 2528 then
                ((0x826256e53bf81fff6e8fdb800bb318c0d7fcb9faa7a77e77affd78d7ddbce9d98f7ba718ab3ef76a3ee46fdb6f3e29f9d83698a042c69b6655323df2164a10164c6361cea6c68bf6013b5ce7755ea0716a4eb58aef9dc51b52b5b5aa77f52849e51f9152121ab998d51c6071ba7d511ad8f0fcb4bcc8d9ae594a07ccb5d39492bf8c68e347a580ddee14750d37babb446e8649f074456faf07254180e17baa1415e634818d3d3f8381ce33b38c22f53f : ℕ) >>> (44 * (i % 32))) % (1 <<< 44)
              else
                ((0xf82601aac55eb1c17746cbe5d52f5dbade52e879da3dd4d9715470dd2fea37e3adc99c92638f1c6035bf85e9c4357cde2a7c28c3ee1a33c0276b9ceebbed703bf8d3bcb12d2e26fbb3ce638a6db6d7927eb17ae2f616869bac199565b8daa6d8df8f41a9a0b8a1089a2b77975541a16a58e50d1a03666ad0899f1d6e590ef9eede6c93639c20ba219239c170b017a99b064f243af940f996ba738d16e17860d87c2e4299db8795ceb32238284453418f : ℕ) >>> (44 * (i % 32))) % (1 <<< 44)
            else
              if i < 2592 then
                ((0x9a87f912d94653b56b5bd3791bfea9fae2e3fd8b24f1758e51cf2d8ed63792b68581f87e6714a1aee0a3f448d26780a6ff3471ddf30997b5d8b79801fd6f24ddfda4de70d371dfc26640d5c3a244e31af6e22a23818bda2dbdb07a4166be103b5ac59174ecb7ca1621294ecdc4d5ec88d7b1cb577083d47e7551f39f4ff8d5213aa1e880d3fe245cf4f745c387a8557d1591cd5e7cb454b66c09d8508ed59d89a1420bfb0b4aa5070e164078140c8edefb60d01fc72325ad : ℕ) >>> (46 * (i % 32))) % (1 <<< 46)
              else
                ((0xb7eb83cb0bd362b2722d72c6a43e07933fecc8ea472be0598670fdb02db1eb32980c355fb58f163669bce488cc4a8b79801fd6f24ef19466ef1ccde1bb8ed2ef4b980db4aed99710a7c26915edaaa8cf8956db31e4889925b5d3ef5a226567b448976ff2caab21ccc39d8b5cdaba7f1b10f13427d9961c4acf953dec2a33de1318d7679cc714daae9adee0ea135c85441d42eab5e56ea010755dd2d3513f6aaac46e1831b54787874865aa74f36059c0d42d4b1ca1a2a7cb25236419 : ℕ) >>> (47 * (i % 32))) % (1 <<< 47)
          else
            if i < 2688 then
              if i < 2656 then
                ((0xca8c4f2fcd2bb7c6694fe7a3b6175f752b3db0ed7dc3d875b05511975185b0159198dd81ad8313830f87a4960d39a34ba427543d10199f4586550f659d3f5224f6c396e5cd174c039525336aff4988f5979ec941888c0eb4298d8728ad0b6d8b8338bd09da017e4c7bd3a5ed7c9e48277c397ba7644cf151797d8287f769795c574d64476faec5c7785f6ee7d87c68c56a269c906da968f8d408776f678a5c68335d647c01e4bc4b634a8d4750d962d736ae9fc761c23d6312275e0876d765a7 : ℕ) >>> (48 * (i % 32))) % (1 <<< 48)
              else
                ((0xdbc348fafcceed2a192fc766f6376a5bf88979b32eaebd19bc75ac9f2bb83e1d416490e31f07dd895cea2369c11e7ed83fb159eefba3d7d6bd8fdabc646b0d48042b93b5626ea729299a98fba39da0dd2550aa7e559e8353ac81a3a33707428d70698d0f3ec99c67c448c65561d2621b04be0315f052d64917293795c574d6447bbea399a17dedd79e871a557ae558116e837170e420be0914b78a1569020d5ba48385a312adcde58949be76be3d36bdf97b5bb4a72c3835a9b2e2a8e1a2d22b2251e00f : ℕ) >>> (49 * (i % 32))) % (1 <<< 49)
            else
              if i < 2720 then
                ((0x863871200daaf09643ca5c4afe0f888cde0c16bf4d14f7b18e77c04cdbc0c5aef6a32e8151aadcc75e9725d80b91a2b2a6a93f6fdbe6903f76ede8e2bc341a55a15647138016b397061ee093d66d5efb2feff2b5b09e119bc456007a5e520f4aba7f657c5e6956c8ae5a3614ea57f94497e64d4430260e6df7a6093920c4eaf4a30452a0f2de8376652063a3d0667a5276222a0a242a15540b3fbf948bf82127ba328d934c3cf361fdc9da089da739a9675333a1b695e25b02741f743090d8cddb5c9a17d439ba48385a312b : ℕ) >>> (51 * (i % 32))) % (1 <<< 51)
              else
                ((0x96952f2b57a919588f2275fcbd953ae45555d59942d5acb2f945914fb1c6bb02f8d24df2c05ec38b9a77395676d8a426cf25bf1f83b0741bf4c6f7ce45c02a555b783506db2d44d751b313ce392f7075d64079ac36f4715e1a0d2b6cae66e9ab1eb66b831b716f0d64f367ef177c163663380032fd610000b9030855df4f02cf1ef75b0bafba959e95a2227f30803157a752822698f54744b09059fd4e5c24c7775394ddcdad0b9cc94cf4951711d594b793022c5781488751567ccc745fe90175b86944ebf2badb61b43cc7e36b7c39 : ℕ) >>> (52 * (i % 32))) % (1 <<< 52)
        else
          if i < 2880 then
            if i < 2816 then
              if i < 2784 then
                ((0xd30d0174ccfc7e8b6e3df242ab73dc0038fd574398fca28a189e5cc11de11e05b5dda52ca0f5c7eedd6ba8a280da76b12ea805828db4444fe610062da0e19d133999e935489443a9eb44f0815b1d18b9fc6b51964cf0c9d9b14126c25e217f15c1a8f5b0877828e95d33832d6ad5274c5bef974d4745415ed8e0190f6da2e571d165ba8836af1eadc2b719afaad2543669ad788fe7015225ebb8d49774d1d35b9cae873d840ad0ddca38ce1254fc1bbd6b9336a32ff6ba6f149504d4724a310fa6f89de9e15c7535550edd1ef2697888782ca9a3 : ℕ) >>> (53 * (i % 32))) % (1 <<< 53)
              else
                ((0xed99009c2e5c67ab021febe032be312fba84780bf6d5f7eca30a2dd6f6d8464c3ea75b2aa86d4195bd1c082913e5ca7067e3f2f61335bc22bc088c422eee7fe51b07babb9ae0ed4b251aed0719aed275c3ac5a6ba8d53076a85051353b4c5a27840ad8e8c5e752b1c2477c419d13d45db05f8e6c53dd9bb94cb94a30eb81f0e8e499aabcfe58d98ff67de831688e329c0c29347458aeb53e7446f8e118dabaee5645825ed22e8996860742bd89b1c3b8116cee1e8befdea01beeb41fad7a22b4d20d1d65e1f27d130ee3d7871176c879775b5d580476d4b3 : ℕ) >>> (54 * (i % 32))) % (1 <<< 54)
            else
              if i < 2848 then
                ((0x9f0e768456c47f9ac42123bfb33f96783cd400b4ef8c6418cee0fccf8b23b14ee12a85873a74ad91b61b85a279d4ea165f84b4756e72030381d0af626c70ed7ab76270eab7e17a4c515f34392b798c36b8b38bf1787da0f112b48b6911324543fe0f67c05192a131d16581b11234af696471709adad9215ecb481aae21fb5ac3854757d2415a59af5425dbd559a2701d868bcb5075e2f245cac54f255f28aeb91b4eda546f63bacf4c871f503937f544dc60358f330d43f9364dbe39f343e035493f1b654343ecd1dd7895425e1e0a080ed93f7545a6460f0b3bae7bdc90e9e1 : ℕ) >>> (56 * (i % 32))) % (1 <<< 56)
              else
                ((0x96ca24b41e95de6592a5e3fad50fd91936330d93240e41e0188caeb4038f6b25c2181ea9e2dfa781cd39a5386d7381c1d4fe75daba486b6d1fe57663566835cb56dd352e10c9c30bb72965e83c4651b5bdb878c34a5b4b59f91075a84b8cd5e9f7566a3692f547857218096c554afa705bdeadc9512ecbd456902ad2d774292e2ca8b461bcc77597d185177e7b5196e1ad41ec2103494d564f224c84495206d3c3ed078895a45cecc6acd06b96ad37c24744d9528fcd608e084ee8cd530144a2d607173cbe5f07ef5ec7c52f47886473bbf14b83efc7da5d8e32a43b6c84c7b2fca43571331444bb : ℕ) >>> (58 * (i % 32))) % (1 <<< 58)
          else
            if i < 2944 then
              if i < 2912 then
                ((0xcc77ad9958c38dbc93f49137d525d5c327f970f8a0f73c129c436fd2c78fb503a8108f9ef6db3cd1cb74ed81b3a86e68d68ca22a99488ce957e36bc58f794ef2b275a938e573cc02036cad865e38b0c50c49f7baa58f9482d95374cceaa4ee377f3723aa370215ffa76d446d9a9b05a1b566a622af80c9514aa9b218678c0914aa555e11c69a0f442686f51403ab3433703f7f93d23b40d20022c90d81d3ea31b8a671a32f3e6a98034d719913d1bda5ec53714b39719995fc93c4f38e5d458befee47356af1281deb785342814e942d1ce7326c6b8dde19fdb31bcf50bdde046b31410163e6327052d15432c4bcdcd5 : ℕ) >>> (60 * (i % 32))) % (1 <<< 60)
              else
                ((0xbe9fbe2f262cd0deee395842f9e3a93b0a0dea265ed26feb91ec78babd28adac7f014ecca3ab1ea9979c46a05d91da42b07f984fa18b673646dfb28c86699b3366a784fa11f66150cb8befa155796d339a799060b9e4bff0c1faa6d10385eadb5aa3c11f1e0a00c5d8cc14d7d7f59a6b380e353f5b8c87b3f845e6d767d6e068116e1ccd859c18028faa573579617f925d6b3dd522703021ae7127543142530ff9a76d499d0d49dbe4db3522ebbab87841185466e10c519efeb34db57b5d6aa122cd30a865c5f7d0aab4b699cd3cc8305cd1d26e20b48a315b40d7eb7213dc3304f8126f4a2f8ebd739a6689aaf6b3bf4cc898aab0a4af11 : ℕ) >>> (62 * (i % 32))) % (1 <<< 62)
            else
              if i < 2976 then
                ((0xc7c4e680c6679789c0f44df0243ee549c007acab849c42fbb3059bda62864433ac23f0f7fbbcd367a82683e8d9efc4359aca14cab13116eb7ec344e48a18b5c17d888097c8ff0e7f702662a40541786f6eb934d16cc3daf76e96de287e32b84f68639f8d680f0669669035a6eb8213c55c9fef6b0b3440735c68d7f1d9afb8e55c61192d730e6e915982cded31432219564fc87437590ccf55dc911d8f55a331549d27b8dc8766df53cf9ec35dea43754ee0f0daf11796df4e36b0871c1c45014c71f4ff2601b329471e68ba30c68493458f55668796bbab3fafe2c29b3c9c073f46f99d629ae98b3cd0177504ccd98d36e0dd9727a880573175532c0918a1e1 : ℕ) >>> (64 * (i % 32))) % (1 <<< 64)
              else
                ((0x9462b092248e02cc64a8f30e320d4248b8b4d000b63eebb0b62a750fab1a1e555f879ffb18bd32bdafdf7955f3f2890491179c0c780cce53b3f5d2f21aa5a493e87773705b422386373bdc63c49c7156324736c25ff55aae1c5ee5a322d34fc927f7d16738e947d4a3e052596dd8896f893d44561d42b99e4431a28d81e2b4d2d704297b5f6c660ae80ca2ea56a28295896304adb4d44d1b87b28599652429ed0e48da022f4866c89418b603f85210173d6f8a62d9f4792f01f5c4be050d142e6e3bc844faed43c3b529b0afc279d0d5666d860f3a4e942bc39f2e6ee7570cfe40113497270b233f120b32022acd444f6a575fe289023e73bdeaf7da8aba5d14dba30149dcf4ac59 : ℕ) >>> (66 * (i % 32))) % (1 <<< 66)
    else
      if i < 3520 then
        if i < 3264 then
          if i < 3136 then
            if i < 3072 then
              if i < 3040 then
                ((0x8d74857bc2d23d9bcc6883fa4bf60725b363423153255d9bc5eb16a38fa8cdc1abce1827c8770c212c8034b5e30bab4920d032c5a3f8b53dcd3678b3ecd6f44296f6234e0d657b35ab3813eae63ae6088ba41bca07d8d3014231ff5e40e126955373cf6676fe0cb47f20460681a84af1a3b1815f9f7bbd35351887fc8f48549169a7e2d4d1ef9d268873391b96e000ebf766e9899825f779a29a104b8a60d3799a2c273a5aa7eb910256949592c3b8ade89487cab895b3452fea88f9ebc49b34f590bc444627a48f1f8982143ee4bf233ae7b87dbf0cdae9094e0fbea3ab10bdc68913a5a743982c72342100fc4c3da7a2b1725e2ba6ac385fda8b23ed5d83f66cc4f4522014fbf77f056de27cd2f6dd7b941be9 : ℕ) >>> (69 * (i % 32))) % (1 <<< 69)
              else
                ((0xd75559ff2e8099235ba354ab71cc318c2df739ad857f5582dffa3dff3bcb1741eb96f09b8dee182f1cada77c76fb52073c064515b0edc1a77451dc657899d3f74f09a1714ab683a3af44b50f1b30fdb73271384b645665b03e355351b9d61cd7faac5a8c7665d4c50b4ed89fb7e7c6758c32db2e65ff37d089463b6fdc0feaba5f0a981facb6259f32e9b82f86f95f5dc8254b000ed836b90d60886409229c6570025fe561ae89f44ad0b80d0b7ee28f019584c4e0fbc7bc176bea06c5908388e227a2d40b10f488cf8ddb10a78579384cdccf43bd4b377ea4202620ece68755f4485af966cb0cef64830743e15d29b9d5c93dd8195d24c833a8463fac397144cb64f32d88cb981fe8d1c9d7f871b54ac16fc4931808aec94f2f2c0f : ℕ) >>> (71 * (i % 32))) % (1 <<< 71)
            else
              if i < 3104 then
                ((0x83a11d9f3842b99e92ddaaa5bc3ec0b7b29e3752ace2006f8303f85dd288943b9d0bba228965e9210d4dbea1c47ad94847a55b0854e35735d055a089605fee4fe56d07ade2ed451c56495a32162142bacb488e549af0cca6557a39d1b5075ad968ee963f6d453a347451fcf0d01391438bc72d10448abd74cf1fba5584bd3a1b0cb3b9d4a91c718e3f0d54eaf7c29a07477a3e8d395bf2eca6f7a5a0dc4de23acb7f78f52644b361b446540bf87f2ed4d4befdd1f06b5d8397334d098976d1667d40ccca3980fba800f793b32adc8200ad11969bfcc9548c685b4f2b7acd30e47481a803daa84d4c07e35d75348f58c992d45215fa9cfbf4fb8c9dbf1e338304472f372094a09dafa688c5ae4732ff9be844a31db7f1b5593104903fcdbefc6bc371b18513276a75 : ℕ) >>> (74 * (i % 32))) % (1 <<< 74)
              else
                ((0xd7044a87a00e953f59fa3175c7bbc392cbacb72ed0f1c4673519fca9e31cca3d5f7581c32bdb8ef242a6e913ccf5074c37d3ac5bc41e6d2b6986ce794c37599e338d23660a046c12a2d3b7a0866cd31d01de256ff364935a22d0ab94dbd65ab4bff109406f7dd3caddfc412429bd9937d8ed7e01aef7da535f8307d53676200cb4ffe3dfe94bab8ba6183d276be2ba6282d8fe882e51794cbb771e634373a4ee7007ab11b79677dfedb3c0c57170ceb0e89db2b2d8eae468aa0f54f64f6100653f420af46ec3297e1ab76e05f7be57f8846f878665849d2ad5beafdba8df5bfbed550753813745ca548baa9828dbd062e8dfa43d51c38278350ee1f216a90f242128ff017b24d520cf2beaf77a4651be9bbca3e551950ac52e519c1d29ccd089510f8a1b6cb8cd2a3f680239 : ℕ) >>> (75 * (i % 32))) % (1 <<< 75)
          else
            if i < 3200 then
              if i < 3168 then
                ((0x8f8a8164408db423230e3797ca5fae465b04da1818b4254e33a4ae983adf4c3be27e72e18f6fd37a788d5b37cd3ffb56dddbb8061188db90656db76dfa6b3ee83e55b15b5d7996752a74a2808f5961c5455bd8e5c0f42f756f5fb1c712bdd277b715997a9dac4dc64b305b5529af198fc352bbe8fb52b399d11d977578849d34c535e2956a042fde14be1277a76dd1f83f914fa61df13f3970c7b7e939a693dcaff4f984db34e235e63198229ad41ed36dc9b0e01d064181b54cc9496fd74ea734e34b308c17482755367ebde4a4056bd4eb0419c1b5726ef28f9546542b14b9499f5792a718f83293d126753989c2ee4f1ac16c8b812bbdbd9a8f44ba721b8174abd7996ea38fc7cf38a99b31dd1c65af1dae2f53ce86f535e59472c454910845d629f991b80eb4a543cd96261046dfa0c2a2c0524444c5 : ℕ) >>> (78 * (i % 32))) % (1 <<< 78)
              else
                ((0x9e3e4c0723722f1599c196adaf001d7f3fb11f01819e4ae73d86db25ca4d7b0603cef3e56b4d189772f9f157299700e43829722f8d981027e984de157084dd04a5e3c220ed7f6ef26bf2272eb73edfc167806f70d3801aa335dd648ef060bf53ddbf3153614ce16575a220d0d20161182e904eaa6cfd7bc95a5f2e95d2a0d804ced95981d05ce3c12b47dfad581005269a1b7da3f235537884ace756db793e1b4cd8a9eec521db14f6f946b2b7495333b16120033e709f349e0502b0a87139bc0d6fea95d12f76e72fccd377afc3d6c1c5db2e4c2360339ef9f17d432ca283c3ac01e293f3c129e91b1839cfcf9facb929ae97bfb08a2345c49d28820b5ab62fd55fb0b926fd08cbbbbe95f58a012698a6bc52ad4085fbc32610f595f41cc291c96b25499e5a0028f1ba640724ceb120ded61edb6f6523f4c6a74b499846ebbd : ℕ) >>> (80 * (i % 32))) % (1 <<< 80)
            else
              if i < 3232 then
                ((0xba6b390393b735a78214f735300ae5c147c9ee8aced6994cfd98ece12d3f50d1717dddf5d76c6b15d139fa1da181ecde33af5b270ae0cc44e816bd53b7e2de604a6283c85078674eaba2e00de804b4895444eb744521931e3998019c212e53d3d64b90d07b1ed63d893c1868ba18b85322f3acb39cd5b6ac1d8585d71567e31b8ad7f36d6b8d6698ec74bad110f788f658527a502a92506f1ce455ba19a4d1be28f9c758caf534cc4ff136aefce47e7e2672dbd9695cd171cb205cc3cb9277836802dacee5973abf75f24773a9a99052cf5c3cc233cade98ff0e54ae783b906be651741ac9a629af14ab50217ef0c924a16d52aa340696a99b1940002874a4af85b66ea304f4a4a016ff80f5d2545a4fb9f6ffe483e1ecd08b31ec70d5284fd995d2f1611858ef040170eead1e2c0802934d0dbed1f91ac51ada5a6ed9a7f01ffe78a132a716cf23f5263b1d : ℕ) >>> (83 * (i % 32))) % (1 <<< 83)
              else
                ((0xd01cd18ca47edf71de55be734d6d0e0a65d9ceab10edb7786696b3fb14c0c4fb641b75f2921329aaf411fa93007df16117a8f2fc8cd32512bc5541dc35c81ece50baec79c28224f99689b26ed124e8b928a3e5a36b8f49076a955757472e137c684740856db24a743c11623aab0f30b0bccca1558f0fb124882b3045ec6d6437dd3ac6f79f74fcf96a01be25fd1a1ef9f46cc8d565e199a376abb42d15dea8eefba7deed281ad0f858215e843cd10474a87c56797aea3a611c5e1193832bd8d73abf75f24773a9a99052b13f84317c16b74fa88535721e69780205566372f4a99ae87aceb184b793e8654694bc048d089a698868e991262f7381659c00fb8d4b02ed2dab84cdfc01abda4a9686b696b4ace192f0d0b4f345022909472e9c627aad242f29943cef7eb133a2e883957c2387a1818599cb6f65a57345c72c8174c3ba412cec12b7c8fdfd6606659c80f3a06a20c3d7 : ℕ) >>> (85 * (i % 32))) % (1 <<< 85)
        else
          if i < 3392 then
            if i < 3328 then
              if i < 3296 then
                ((0x82ddaab9aea19e47c54eb37f3e812d40ae900187f8b77913fb6f99f71f24e25a816ee0b65fa50cfb43a4983d6e81bcce81f295c873e5e36d07a912a36c6d33bdd9f768e9cee28b6fb2dead334565811e86c669bb9aeeaee55fa99fac9c5cccdd9eb2a55f28a2c00aa0c44d65dbc75c904ed6a16680c66c469f5c56942b7ee1cced7ac0454b86cec4fdc11759bf00bd4aa844d7df3f725c0175ed4688c7aa160a4947de4d3d40933ad2e153cdd9c4a3a53cf79aebfc57e5d3370dff3583af946a6d78eecc4aab34f4cfacfaa5a64006ecc331eaea808ea862cfbf9d1730a26aadcaccdf304b46712bb8362a73485adc39615f2945b82bf170eff3501ecf27f94d7f78d233a63f4a2b260521dc44b72ff6443c41250baec79c28224f99689b24b83dfadb9777f256e67124942daa554680d2d5336120a70424632d854ce285b5202d5345758d305298802f1d46aad2daa03fa498521f1d0eb5802a32863c843ef7 : ℕ) >>> (88 * (i % 32))) % (1 <<< 88)
              else
                ((0x979a9c699f62dd725e97d96357cbac900cc4295b4f7938ccff2e2405b43e82648f462d81f8b505f77f02fd48ad7e5fa58b2c5acdec4456c15cbf1261ee4fbfbe0b7a4e16e28b9f092c667d704b3535a66cd8b52b3bdeae6dd8a365811e86c669bb9aeeaee5d8b26f0db4e868316c0bdd35f2b046d7c69d4f08ae0f0d6d7d2d6275c90c8ede695559ee0c62c48d925ced3322d45aa45bc354da7ee85e2ab486853b3f50eb5b2c40157d1126700e57beec7b57f063442e8e396d7fcea37fb1afd0a744e8c834949578e9f533d26c8b412505e5f4e2b1bcf3aef246e07c0e7d20b41d3bfed48e2d1b62fdec751e4e0b39ca22d32633be677dd37ecaa8defd72b948826c8ccb023d0d8cd37735dd5dcb31450ba782b2bc9d7a685c4c2c3d6d8cd27da07d7a3853000d3b715fe45e08b2d034baf1d1dd106aab86e349732c087b4a8af6f72d286d0dc94aeac53fc12b6eff6a019243429d9fa875ad96200abc8f665df1f759d1a45af907 : ℕ) >>> (90 * (i % 32))) % (1 <<< 90)
            else
              if i < 3360 then
                ((0xccdc3f999d2cbc3ea47581b94e043a6c89172c4cf386eeeaca63a79184cd54ef90ddda0b86c7d7a8551fed0169fb1d4dd04415f369d45bb9db5b6ba199e806bdfc8fb82ae9e06d34a3e2f8db0db9d8dd21f1cb7b3bfbfd11662311a43044fc2c4f86fb3f2d0c740345b1b06fe69ddf786ce67a9bf23535457eaaec9e9eccb21f5b63314bb588d977798c477722d17fd689a2d4d723d77bf379bc44d9e4c7a3e42beb6c81f655ba7329462c66bc0b8e25079c2b7d0dd38a98e3f78e503a148dbe4c712e5423ac94e8386b34343df97e962cb16b37b1115b05bc5f8df8a643c5df48aaed3784d213e8ef17d42cfa7a62e9216be3ab457b425c7241db682b6ec9fe36c2f93a31cb3ecc4e5097f1c003222ec3609a036be6b5c8513fe8d12b83d43dca9f58fedabccbed7054274c416236beeefa10ace6fae49031579edef41815071502da5e0f8ce7d4075a9ef93897971e04647738285375ce69f3cf3f29d011111a62bb4e01e95561e4e7e775 : ℕ) >>> (91 * (i % 32))) % (1 <<< 91)
              else
                ((0xca29158c0dfb83be38cbbf6e3fcfaef09b1469c7c5f850f164bbabd72012915a972b7f78b4b12facfacf1520bffb5b880923471b15b9f86694ffdc150152034f0b9e29fcafaed8a5ff2d0b85b0b5a6ee56f5fc89dede91baf3eaa3e04fa2cd1a5da7037da03704a5dcbe1f5c4aa8641c0ac787b7df692248eb3a14f7bd0c079ef3beda4da87cef0a9b5b93b78c309a20bc0b5cd4b375f4bba09d845f8020ac7484d47dd9cc898c03989fce5391acecfe3b9351a8c741375c6c9f67b1cca24ef27eb9cd48d43b18eabe565884687989a9a3d6f5eac89c9b8ddc8a158342acdf84a10fd0797544608d351fb3003b25df352b5f649fa7b73aa6e8c1ae5035161dfd2d7175d582347233488074293f5f933a87ef8aa6d7dd2b47fafc5df8ae5ef6c4b2043a3488f14d430844bc444df5d0aa12cdf81ffd939323431e854acc406b936562582548d3f479ced718cbde86d4e97b9ee622434c2b88dd9faae574f20fd0aa82628a7bbff7a2e6cbf83f7833a417a903ad2d : ℕ) >>> (93 * (i % 32))) % (1 <<< 93)
          else
            if i < 3456 then
              if i < 3424 then
                ((0xc74c06d168c5807c0326f6778e02696a8630089bbb980bb6ea3a611c5e1193832bd8c00dce85740bd860faac3d573adabf9ead44e5a7eaa99311a1f4614fece59bfb150588389fe55a63dbc69734c81d82cc5ec6b57a21f03d7032a7f832ff8b71e54943ef03233c40102f0a37f7d3e1f8a4311f775c060b0f1c8fc9e48c68a639770bd85b1462ff3837ddd68262f6e3616611409733d9da7a376bfb5d6ebc6352af8a92960dd57ff5a8a28e23f3f5cce391a9bba0689c235332bed1b7535356363df32a13bf21ef0b6e9f6c7bd9286abd4d5736dd6d2ecfb942c727c82a2cd2704a2d2b5b7d1eeb82eab5fb67145152c7835e3f581f289fdc6844d666c0a25ab9d0af7325d06db31e6abe8a625c47f5c79f686126464b2177b26451e33e181dfde505c8ae41a6485e78ebc8a403bf887fa088833cee657a53734a5001c7944049bf051f07bc88b96aefd3d27357cb6f2e69ea46d30328f1a6ae3bf65f113ace3dff00694cc4c0cbf60bf117af691fd69980707943af151f49efe9bb : ℕ) >>> (95 * (i % 32))) % (1 <<< 95)
              else
                ((0xb647951df698d1352469a13ad8246c60323f5c843c67cc4668e630bce3b4dcb2101591dbf43cd38e3a14b04ed88dc6da9972100e8e023b2ea0ade4b1ec95c5659077fbaf2b7c25c8be1e1127ab82f1b69e59986c5b0d236d015c243699eed364ab834a100f694e58e6c2196763c155d596943cad92d37df16edfeee057ef2726c177471eafefa236e75530fb086444bc1037a50720fb282021446893283b8cb20c30b7579f4ef71c62adc0aac08feba26fe6486395d2dcf03fcb53f170e71e3a6c6965ae325bf669b29d8cfb93e4af151f246f85d0baf59401cd573a15d02f6183eab0f55ceb69feb3fbc35b4cb6c4ed869d34f7857b25cfe85f574502e51a7314cdd27ae78b36906baebd2020d4cf44578e66b99251868e6121163f7cab4af5f0d55f4225748d4a913f1aafd0bdef9ff68935b17fbe24020e01014f16ff030cd3445e1abdda15e773a5ca9b4a6f6dfd050c82b38cb20c30b7579f4ef71c62a9b39ed8299a4ac731c830c384cb83b2ce42f7dd5d96a5c72664414d76b5c2adfbe8f5c729 : ℕ) >>> (97 * (i % 32))) % (1 <<< 97)
            else
              if i < 3488 then
                ((0x9598aae3e2c7970fcc2f8d7c3230c9b554341d2b0ae5ef4eee0a1d2f39d8d1f5b9e5fd3b57bfb8a5a9466d4c556de8e8d197b0999e792812a02bdec2f096f586a61114ae8e8d9b7a6d77de80fb032e194c6244ccba630bc2ec85689e8efb6d0bacca9f76390bb8d741eaab4870f4d66eb80a40ecdb8f93810a45ab95d398a0584129e1c201602b57b869e5b14920ba1c3b0c4689d6bd4c385369b14d630b34e256ceca32fd457ceaf97da2613ad821775124b2f8fc5ef1b1dc1afc437aae1bde9ddded7610155de82d3adae757314d4ec2c5ebaa05f7e9881dfbb28626994d6091b180c8fd7210f19f3119a81d89362cf6fb51e425eb5394f12fdf2888afef4414a8961a9d2b7d951d44ff21c59ff7f7d39692776bc594a46ad5080c5a6f72203cf43fbb9ee6b2540f4d38ae2ddf212b958ad778bb29a0336ba76134650ad9d2774d33bcb2d19699ad6774f7a8a7a33d9c1d9d433df0996c8c07f452c4776dd92a9a4af0fc2f02785d90ad13d1df6da1759953cd241cd1df6142f7227c11b92985bde850c13ae885c4d645cb : ℕ) >>> (99 * (i % 32))) % (1 <<< 99)
              else
                ((0xfaa6fd91f5158942e13e8e88bf8a0105425ef2c7af108f3a43ed1f3e26d4e9a905960de89c3ec0eb701719b211b601a2eb7beb0dd52150f4a6b0d086e3b1dd8786e0144f23a60da7e57133d4f4857080d1df1d0a6079533d1161c4b98e036c3f4f11b2bfcf82253e9acaf1bb69e1a3a19c0c28d2233514fcb3016313e3bbeb3103883118133819d931fb88db56771a8824c55a17b65bb3dc7a6f696b5b99d6722181bb34ebc8906c3b36aaa27af9a3ac06867c99bf7c4fe216199b3a6f15f986d639c0a1e060a677a5dc537137ffd82cd51779a379dba114b5d9dd108230284c1794595317f068ae594c24ef9bd9281c1abaec2bab2220b814ed916322dfc9aed14258bf54f5f8cacccabf674b8eb1d771cef37ea7c9c95687dc4ad45d1403f78d05f664d072cd6c8f989853785d90ad13d1df6da1759953f738fae5b8e72a20005ba83b816d6b9970a98faefb392e4828b696ae404f392c1d02e08b6b8b66e78c1f26ba51baa900167e75deb7ef781632e08ef44d349f57d400d4b226f169811cde33b4ca2f197c4972072fa13a727f : ℕ) >>> (100 * (i % 32))) % (1 <<< 100)
      else
        if i < 3776 then
          if i < 3648 then
            if i < 3584 then
              if i < 3552 then
                ((0xb8e8d798d4df4ba2fec35094576dd66f659187a43274616520b6d055a6cccb87ea80f816f9345d7f8817da406256e10212335b98ada06b4435da1f599cd5586ff11815d40e1940bc9e0fe090c56132c6d5bcf61333507901b459bf5c5c27111a47a2d402c4bfdb7a4cd6c4539de94a0a76376b62ed2f3b9f0a70e731bd20003a1dd97252e21cb257b131a257037ba2700846db845a54134405e4b71a20b0a167cd34315ac8abb4ece6cb3be2fc355d3d9170153bd636b8cffe0b89066cf2acffb1aad33165e46d9aa9d84349ee6142ae612b29eb0c4e8cf222d4f27efaf564b042cd3812ecdd037ceb0dd52150f4a6b0d086e3b1d9bd18d60f2e58bd7555180c09f36d5888222ef4248f5502c04566d3d455afbe2a752e828ea901cd79149e188de56286e6e29f3d98d123e21b5c52a52f217455df30db55a70d785c50c108ddca6e5f14f3f308a90deaff55d66a9cb68f2eae4f8f1fa663ab43cf696759415c2613800f7a8e24a8d261e771199b81e7fe5b373c2fe4ac6fcdec7f45b19b2ea3a0aec8eb94f19cec6ef5843948df92917fc84c81aa43b20b3474f4f7 : ℕ) >>> (103 * (i % 32))) % (1 <<< 103)
              else
                ((0xaac51891d940c59a113c66fc83d4fa9bad23d882a4c70fe691d8e8ce80752264520e6d33efabc8b2d60848334f36336cbb491410595eff0ca6437d4da359352a7f4c74ddd253e66c316729f160291e2890b673bba5c73d5f310ebf970e1985f325fdf1cdbcf25767b180daae3742dd20fe37b25313ecbf5ae38ed73148f386df68975bde3017bcd0fc97cb5345dc1ac1edd3f2e6ed3afb444ab6a18175b63794d42bf70258b5127246c75b077f55fd2e5441ab286d434d5d7ea50fa3091eed64cfc5789302bf3f995a53fcaca3682d3476b15ad030a98f9b79b6c3eb049e19a85effaea0dcdc80b2bb52fe3ed42f1fe02bbef00f07e97b0542296437767bf85c27dde4357fc434a55d0de5ee531bc1879bc3fb7a4ea349496e2f0d40df4f72d6bd211665d650d071389e1cc115d286a382795d9ca5d3fa90610e2b40507e4039ebbadc882ff9a9059cc9b0dcd63cf719c4a556559cce2cced13757dfb4f56718491b67058cb3eea8b46dceb2f8a004f34ad67b01d22250af46ddcb6419909f1077976355f05733954b9cc5c794cec1c4ce203e1da914f66220efbbf76b26924bdd00ee51 : ℕ) >>> (105 * (i % 32))) % (1 <<< 105)
            else
              if i < 3616 then
                ((0xfd6b8e3b5cc523ce1b7da25d6f7dbd2f26fb56c0d74cd77da835bf4df5703196aca50b4101203627b0154d82e44b22fa124d90d0b5e4aeb7bae31618cf843a5d5677f8a0f67a4839e2bd2452c879bddd8668072e3a3faef3e273c504af4fafc3933912def5e00481ceebc59e77c12e7b7cbe3ac8e44ff270e9ae27819b71fc657bf9e8029bfb9076f0c2d1f4bb6ddc4e301ec15416f3c0950c8d690fcaacbfaaffa0fd28ea8a83acd30f093be9dafacae591e2726ccb0509c2599bf5bfc0ea7593776aad9c31463d00d1cfdc6996cbd74af2360b8f22dbff2ae86662e7719ffe5a62b2781c1474aadc2f9142177ed89cabaa7c449ca0cd2ba204bff61fe2349a7f05de0b955501925d876e47f480d646ff676f48478a6157309594f586274679116a791843832578364b4322a64c552ffe031d2842e15e7f82e88effd6757a245621a1ace6c9e2962a7a13597a2f59b964a86483e397bedd7653a567580fa7db6b7c2889f9a5716ec6a583d3b9c8d7df49a8795b6d923c634adcfe352f055d52568c49a2bc83b9eff1f340601df597b94e450cda10f307b4ebf01d6218870f158ee837dbe9d50baf : ℕ) >>> (106 * (i % 32))) % (1 <<< 106)
              else
                ((0xb9b28408da16512355065cc118fb6724ed321c33f2538f40ba3f43b05a7e812aadccc40c97e478e3fad89895d3a99e1be9b3d228aed7a50691022d86d7589a6e2b3ef699af07049b56686303f2168cce7f99c977a4d70658d30482702b14395dde6ac0c393014a20cca249db8944f7a95cf3d3d23fb2e197537855b3171697775a8608c679f9137d6d9dc3b6f8decf9d725ef9e83757b3d8d629e27a7731403eb81f714d106ad66b5d62faf3a24ae076ec2595d35d12a08279459255bb6e04770eb3310e50ca2ea70f89366617ffbf309677db45025b718360d16515aa32e34cbec29e7dfd95ceb4515f69e7e2b1e982b4fa575bbebd1430489e69990cd3326e9582d3f409556e662064bf23c71f564ba845cfcc9dadf6de22ccc115143f96d3af0038ecee261b9b7750f7b9e01df5fa6b41b753dd87f50c5c85fb5295d7a3c8029868fb4fb4972f90a2402f605a17c2fbd4e2a803bbd4e508a0f3195032094d8bcfd02e17518b31a982170374805cf7e77db5be9996cf795ea147aba6db2bf5a7d3b594d40ec6d4672e49575658955569e0c8bec74261c3a8c4790ab0eba25b5e8f541ee97167f9f8ff24a55296edc7 : ℕ) >>> (108 * (i % 32))) % (1 <<< 108)
          else
            if i < 3712 then
              if i < 3680 then
                ((0x9a2e591ce095124ff1694d18e79e4e14731b696d5d6ad0d0a21bfe98faee97ae6470575f2fc0fb75c0e31011aec40de38abdc25e65d84788819054cd9a93a0d0f3c72e7ce61cd24e531036ac5ac9773bd12fb7e4e2b1a6ca5a147563a6a9710adf273fecc3c3551f02002126623f7b38d3767042e3978749f4e5492de95e25c9ca9c1b496d46047419d758af3b58628f8634ccf8824c1a5d213e2f4a72ea3fa5dfed77e1a76d9cbcba967c88aaf16a0c85addda9cd6b1eb16d8c2ffdf9443952567fb504003335c44ebc4af4b81356f7091339aa74045230130c7b3f58e2506a24341cc24c5bfaf4a175547776817f9627c7a18ff1bf5b94e82fb73404462e922240a0ff39d371630b8177b55ce543855529df4d4138ca40dcf2513b59d5118e7d2037c07b842efe6cd26fef13087438701d61af6c7447ab9723b24fcf4a4eb0f08b766734c46edaf9af3b19b73b8f9f46bf271be4385174e987a48234d1666cfb6f1438f87380c5ad8347c2044271998a315ecdfa77b837f73f6e9a8192de7a87361891756ebf4a1e84c9bfeee44cd62110f8e7c0e63f9320a376cc1318027fe855c87f735a229b5e31cc3f2c6b05b74807f3a8496cd353 : ℕ) >>> (110 * (i % 32))) % (1 <<< 110)
              else
                ((0x805c2cf67fa787c7998514d7a3ed7b21de3bc6e2fbc7e80ac657668f764b9d8621c27369e7a920114b11760897f780a67977ca892656c85374d3c8a6d15e9d9dc6a6862155cb74b860baada1860f78ee20869d1774b3e2e2644512ab1d44cab502e3730b7e6843a09801507b6c4f6caf714befad31791b284e839713f92568c125ebb9913e09f0e16132999f686b2d30f405360b6bdf800f30f961c33a826d30c94d2d33cc9444fd5f4f81a03dead5da93ea9472cb3f529ce1149a21345cf7398fbac5e5526e350e4de3e9f3e126efbd0b0351e0a3d03437aed6ae9087e0c8ad49f62caf7601ebe003e0e384fcff489d0bd03fa62a798f11f6de7e2d45a16a292ecc2314b1ff65afec2b4306401e48d7e98d79247a62a6fb40e0f5f03e660dc1db24267215cb3ca72790cba7f1b4e888db79524b3abd9ec6b14f13d3b98a01f5c0f93a59f171322289558ea2655a817138f1a02356eb1a92e21d1a16401b36b9d57c863a1f0993c20b642e1f32fedb3d5736b7a38c079668b1db320b83d0e94cb17da5fa79f3d5ab317fa1e9b842c73a209d539253b330bba06bc855ee62cb355513dcff305c39e94f3fe89ba5bacda0dd532be5ca23ed4221dc15bf8efe48cb : ℕ) >>> (112 * (i % 32))) % (1 <<< 112)
            else
              if i < 3744 then
                ((0xa853a6d9ff9b65c7a152b4f2392dd33362384afee842a41fd8f5750562f72ca5ff8ddc0fd25fe7f523642f2ce37d33d7740fb8eccb5a6cdbb73c18bb15742024a2bf2b3e72a27b9c9e9b2726e8a9c940e9f99be015bacb3a30a56bfd4d4091f565fffada30f358ce1adcae417af03574c36acc37054131b43bfb150e11ea35b290bf9cf914f23519cec172f04158e86f9a4a2e5f2a5519aea3dcaeec03bd58e0cc7ef07c5a30c35d93d5d7f5fbdc6add6a03b89fcde22ddae25084a310cb9ec02d3cd26a782d6deb82f1382415ffc5fb10e7ea46b5afcda86af796ea2746e29360135a52fc79623524073206db390b7bacc6904e3c1665ff495fc0c64631d587780a7ea50e4f17f3622c76b6aaaaf04d81e24baaeb9675bc5dd47554e7b98a052d7facbd73dda3ddda866683cd4c28a5184c3f24a988d52854596e1a0b704fa6bfc4bae59e93dfd6e2ef2f6d1062fcd01b67f749a660b64b07d02231380734e13ba43cbe5397977254ed859746fba15213bbf809438c64a1fd3adb848868f65ac8c371061be49041948513f45236430ee1bb672742f72ae5d85a15624c2f695b97ef4fe4c5958fdd020bf2d482b7e6c36c3130f8b57680aedc251d87eecf333a1cbf5a53 : ℕ) >>> (113 * (i % 32))) % (1 <<< 113)
              else
                ((0x8510317997723bceff5de551e9b930949b2ff6b62094d41fe90b49c9c5f70965e5354929b929aa1ebe06f9be39ec6b96307af04c6e6c3871c6b74c7354d2d77fbcc44be41c06d9bae322c6cd3e6b00324e90355a821fdaf011a26ba37d58d7c80ac0fc7bbb597d4f66b164ef9a8ca9bd596783667fb2399edc63c935becf346779ecc3f811b3f3eb7de5180dfbbdba1d87989573f13406449543f07a8cbdafe29accf572db286149c9f7a85b35fb1a4a3fe9ab72b740e95ccb5c5ebddd4226b2ce11710e695e3fb2d4d782e71b8f1c927efc8e987367ec5aa4ce5e79c03c1270d2934e2f04b5537ef3f97e3477d64e2fd02fc92a2a6f3f2e993e453421f2a674184d5d40dce63dad6d348a604c91d20e6aa77213e49c8f9ffc157aaa32934ff4d770ae71f238f87c19dc702f3d5a96b783808eeb3beb0bf1d137cf0ed2107331e43c4733a2624dbaeb613a337fa9cc8d9a56c7a4ed96a3129f446201689391fcb0e36d92272744276cb8ceeea92c3353218a6b1c90c4cf56b472d27af621d22017220b06991881eaf5c636c9a293227b7f3352f1c0d988cde129deadd9e2e3e7ba5b2698856af2a27cb0b5e51522274b12181ba4cc4b8f22bf37d63c76b960708aa0bb86a811369879213d8f : ℕ) >>> (115 * (i % 32))) % (1 <<< 115)
        else
          if i < 3904 then
            if i < 3840 then
              if i < 3808 then
                ((0xe96055024675c6c9dfb109710e9b1e3e07d4d8b5e9637b9c6bcb4d5623dd0074e159d2f70cd3183e0b9ccfbce899b2660e42b35418a83beb4337cb1dee045584ad6a3cafb6f1b99bbcac38efa3e7f7a3455f4db109a58bc2bbfb4964ca66fc8308c202a9e03c1a3e0754a22694cd8f33e7a333ef9e0b74cea32babb1e840991ed1a839cb77991bfabb854edbb045b691b39737a272f14b772b0d67fa76b0d378c9283102c9bd9933c2ea4b9a2b3f84a4d97fb5b104a6a0ff485a4e4e38341351c740c958d9d3b0ed792d737ea209d0841d7a50c478c829fb4ef78de3fb3192a6f7b713652ececcab75cca71d119e674340db7de3370ab73997b5dec40028c90a4cad05d36d71068392553badb10c025fafaa9bf6dc652fc7b8583bfdae97560be1cf6859590680a6e0702e964e1a59eff648b96ae3b7e7005614d7d7bc1eaf6269614b7b77aea0919dbae111ba761e6255cfc4d01912550fc1ea32f760babd5126a8b2634a0ff47d208d75b5f063f3d7aad7f0e3fbe795cc59550780d0b299861177d1cf8e32d474f5b3b61930ee5ab7c3dbcf67903d4e6f1464ee37f6296628578511b3f48c099628c64ba15a15297e7433b145ee594bff1bb81fa4bfcfea46c8544caaca6624e1386cc3f3b269ee0b : ℕ) >>> (116 * (i % 32))) % (1 <<< 116)
              else
                ((0xdea69849c5ce9f13e16fb07b706dc77508a8777b0439e43157829c68209ce220dae252ed36a78f6c0d787a27f2c4a77dff8cb83c2a238e7f158ee9c5728401a646ef61349bc4cb51c93f08520f40f67f4bc33c45126d46bd3a45c1d9a686ed605e0765ccae8bb3675eee0bea9f509a0630a6f406fbb795d0eb4f994d047f42c5e7e4783cbe4e0653ba45a32bcc3c30579d065e3922c343a377ded41f8f06dd8e9088df3d8f4bef8bf2c00b1804fe54aefb75893acd5dbacbbe209b5a0878429dcf6aaf01b858a651d3541b1e64ccb712b90ed1b5ac00a9f7d9f2ada9315c470b4886516b882bc0feb29a9fe563cc251b3195acdb3f866bfd6f4add7eecdc12fc0625f33fe6c28ea59f75c66c9f97efa7d450fc98fb7f8aea56d771e2b56123d27f98e40352b6795b2b0451dd29b81f34586f18fa958542d0443073e4c1b8ebab614d98349501c5487d6e940a4c3b58239eece0d35d784abec217119325617b59642b4d4c28b7b615bdf4f7e50a180aa20d2405ccc1a4b269e1df2616dfab9f743bb6bae12bb91bb4d8d9da4c5e085095195162356cba620cdb14333a694146e7b4a865777283d7d880adc404fffd673d82e7d83406d00e4179dc73e0d32085d9bd743471f96f9e006fcee8c0e20cf3ace74a63720801cbd7 : ℕ) >>> (118 * (i % 32))) % (1 <<< 118)
            else
              if i < 3872 then
                ((0x966d4c11ed63bd2909453078e4e797915fd4031aad4ac22039d7fc231c7b80a6dcb2db241922e6cda3c749a94579c78d96ef92a87de87d437c0a07f576523d8b858162287f9c860877e23176101d81106615e81d0e893af1170773be172be23c3f2e08e8b2ef6d07b96b96a7768488fc28ddf45008c41b656b24b694b432c989c5d6f169fdb9676868cdd9f07474383784bbcac488a568049a46498c86d34386bba62f46495fb8c8795f372cebb800742ac289075f5ca3054ea12ab7515312623c9c075ec20c906d641dca5bb47db3f17adb5ebb09fa96f5f06f8ac97fd59ac9e55e3af0bb7fcddfba09fda7f109b9355b233b8d97043ed26b1d531785ba4d537a692ff37ff97c4d7a0d4310ceed4d61343c645c832f532ed7b767e2f54bc6091c42fea0571cd49bdc8eac3d4b00d3a686d93bdbe68242926023094a90f8ba94902c222c86197b7d216749481d8e26f46f3ae5601daf1f941d489d3d2ba55a6984ec8d9f95fadb87484a110bf61d99cd973199d1d2280f456041454d80c44c60f50ba3ef9f9b4431cd820b441557140a40c8a153af42cb2d20585afd4f82a1e727aba1d73e49b6d721caef3723a7e45f399e493cf76690715bff49f45cf64dfb0b3f3aa928288d11ecd06f1902d55577e338b4dceb1a7c4cb02506fdec824f4b : ℕ) >>> (120 * (i % 32))) % (1 <<< 120)
              else
                ((0xfa0bb86c6d78524e7d9e168f5c9d91f9d446ad82e7b81ad817337205b06dfc7fc120de77f3aea5c15cf04937117d55e49d2b09c36caa39863cff39377e0dd7c4387de3c5ba9f9bf943f761aedb77450bca9bcfd4a22e12c9f4357f5f0259b95f5b2163b7208d7e72f79fab6488cd9a506b518d6cd174b569c9c6936965201b95228e0609f889798fd4a40a1ab21780649f37564368642b69cbd75a04ef9f4d222b373b7bc355749bd8fca71dd6ab986b923e00d87d7a33aec3206e8c38d9ff88153553288cf46e9c9284c39423ee7c1a52bf00de719863a2cef973e04dc84e317d49d72f1824710bfa815c73526f723ab0f5918f62dc2e37de349b4cf3747d4379c0afdcbae38d5d63949f285639b73c60499ba458e4edadb2cac365e0a32c6fbcc2ad516ac282013de29c19abf7179d446ad82e7b81ad817337205b06dbc7fc120de77f3aea5c15cf04937115df66f8dbf44d10dc783d953feb5abee26adae7ca7018fdfbca35452ac8b96b7a2d60c9020cc88493daddc706f1b43466ecf83a3a1c1bc25de5624452d7e8330b173415c2e08e09a3a955c46be01a938c795e90b8f8c3908c707775e465bc11f1ea0ccb86fc314db9d23adaee3c56ac247a4ff31c806a56cf256889bbb354443f492d9b9427a8fd76978fdc486f8081bc15f10b14e26273 : ℕ) >>> (121 * (i % 32))) % (1 <<< 121)
          else
            if i < 3968 then
              if i < 3936 then
                ((0x9c6af41b8886f95838fc103716cc0fb92f474bf89e7f27c6c22a4d3393cf1f88ad122de1f4552e88b2e27d1a94aa3887c17fe059805c43c8ff521f96af8f6c6f15581d126983e25ff34348374e7673c4f07a040e7a09daa8e6d0e9be0962fe0ac24a27dc1f0657a5f6ae97a3759a6fab08e3c1d2bae25c3ca484bc0752ee928787bb99017bc142eab73fde1527775a15e94c1cacbe5806bf6e4d81522568c11f22de257399f7838d9b5c348a1a7a33905712d4bd1f307ee71adf4824ac75ef416382bff9bcd0905ca5741044aaae9ffe48a19a560c071867af3fe01b0b4191e6621fdc7fcf1cb24633cd8ae5a648c37fc73fde63fab4a12738aa230ac87dd3d02ce900abaa3d4eb34f58bbf8c8fb43c00ce4a08785619f31aa730589437295a1dedaa8914885b313a5b605838c598afc4d3a34d85bdf30c91d9149642ab335242e9a683977d30a907373d947f302f7d248664280b32e725c3af9b284a897da8e2c71cc0bb2c925fd00da56c4b3fe09c09add51672bdcf82c94001eb7424071c42921a5f296bc9d7c54825c6c75b2e56e5cb0c3286ff1e2247f03e539ea0ccca028e9b25394c9f247cc485bc8b7f2094ae0cb241da1205ac76affde04d3dc496dc4f229c3cc1b5665d599ba405e0ab5e75b216224cf13a655a43c4e6153cfc3fa31ff00d85a0c8f3310fee3fe78e59231 : ℕ) >>> (124 * (i % 32))) % (1 <<< 124)
              else
                ((0xb3fc89d082a92ca16b9717c36aa1c943b38c3b115962a1943e1385cedfc3cb5f7012506d569e9fda392dac8f55dfc9736408809d698ee2c889d3df95182c60c759fbba4d1e84dd0127b861b31756340b5622e3591ed27f33aeaf80c48bd5d5933340dafc1840bef74986be9fdef8e45f3138bb101d233052b7a7fda452a499dd2c9e6cb95dd978726d7a69c754bd3d5f20eb3b33f902386e98ded4212e090f3d1f452891c9062b5940384d5faa6479451d916a8177ad1c19a685c89d618a053b1bc5f32eaa08534fd1f427edd0bdc41d1aeafc69e6271807ca3181bd211763831a722c8db5aedde5d76dc5435e324fa119aeb3d891384431194a29ac6e65b53f18108a05941f24b14c6cd5c84a0eb9931636dbbf361596e198c91a51e38ed8d9153fcd240b2f2f6e10d760405fd6fd83127a7c21a1d1ba8d64a9b2e7f137a31f11e820c1581e7bd22dbfe7df969100ef11ac15c4b7f3bc6cb639c838138813831117ae8ada512f6e13de221164b0675f10e36bcc50fab1d13fde039481e1cbd310d112912c63e5db3fc5bf06325c347f0faf68423a8129a588450d4711c4b1070f563deed34af7bc7dde7dc0dc5756750e6abcd75fc3df2344f80dcfdb252d710ded7e149c1b6c360a615a12e322df850d060eaa46f8f98303eb7b0ed0b9a42b0befe37a847c5ee6fc0350a65afc49d50a6e4852b441026b881b5bf4b2423f29 : ℕ) >>> (128 * (i % 32))) % (1 <<< 128)
            else
              if i < 4000 then
                ((0x8cac4069e2842461f8c892e94bdc16c31e31143ad9953135016812b0f9f593f2dc95d3b40cdfa8bf64c4da08d3ce4ef74df4cf328401b666497afed3a892bed11092d33bec83ffc21b79371a1b70f4c694e077acc2e2eb7224eda0a8b162bea2adec2df672d1d105768d715f36f955ebdaab6f55164966b4d4bec50b29d43b60d38ed168ef3b1a0102e42ccfc3e3a735f174b8b13fad345263be62c159995b27cba3124e4d64f5114299a953ad28a4d38ca1264da1ac20d5c4bedc3eea41f6c79cc6ec8bfe6b10ebad12d104b346b8e07779a1f49d8777b02f7c4a0c602010b5360c50dad043c0e73ed05123d6b1b39c2270f70c784636ea42597dc46f09effffee80eabf59870ec86ae647f1160492f4ebbd4cb35ea6e96a3be0f0d143ce960a3fdfa969d5ad8be478411002270d757385ecd0e3e0134b6c1eb5d9695efc2b6c20f0254e8ee5d456dd3e8b7c50eb107701c87db192e68a496df7af27e26654c1b29d9307a8ddcb750e8d570353c71ccf069c99419bea0e00a03fb223894d9a78f41a2fc14bd63c187c1a769f76fd17856f705a9956cac3b425464c5de11bf6c1556b4137ee20318365735c3527cfff97f6f13f03fc9337b1680cd4ac9a403c2581ae3b3c0f65addfc6ab8a53445c306650d3bf9d303788fc143e6327a35b0b7af830d3b0bac0cafb2331bd234ada60fafabecc84b33f031b58d37dc32231d6e961f39f784e373c0c589d8b4d65da2fbceb5f02edddf2d2f : ℕ) >>> (134 * (i % 32))) % (1 <<< 134)
              else
                ((0x1395b1a4b5ae0d46255fe0a1c5b823bf06fc96444001815f6ddd6162e5dabc4e3f89201c232a51e9800173435fd4d487311a6f0bdfce5b5f7b296db90001c4eb45e0d37262ae94923ad56fa6577d97ba00008b811139493cc54d1acc9aee6299842be95c00008d70369655e06a1a40af1acfc9a949c84438000096133fd652543fba1d0491f91a1927d470700000be9c89b22a58da5fad7e4a70975c574a42a0000160ef58e302f6a5130f03edf38690fe8cb0c00002584cff594950fee8741247e468649f51c1800002f9c7109bc2ff48922cff4fc17d59caae2b00000583bd638c0bda944c3c0fb7ce1a43fa32c200000a5431db57d43180dad011e7b02125853ffc0000139f25a0c2ee3b3c9efa62d19e48af56f48800000a0f1e748467b6920986bf4a9217cf2fa11000000f96f58a325d402055fcd8e0a52404bba16000001b7ecf60272a588f6a4295068ace3d44ef4000003311c4ebe4f176b0e00f8911e9335d4a7b800000628886916891a74b1e35f2f460f5d9e0d100000090d0fc40036e71ad0025cf06bcab6ea8ae000000e79a7305afb2a988414640784bce4677fc000001ce6b79307ddc027581a318aa6c6ff3c8b8000002ae5bd914ebad68d5588cbd36d22d6042f : ℕ) >>> (159 * (i % 32))) % (1 <<< 159)


-- Zero selects trial division. Otherwise the bottom byte gives the
-- Pocklington base, followed by 17-bit fields. Each field encodes an
-- earlier certificate index in 12 bits and a multiplicity in 5 bits.
private def certData (i : ℕ) : ℕ :=
  if i < 2016 then
    if i < 992 then
      if i < 480 then
        if i < 224 then
          if i < 96 then
            if i < 32 then
              0
            else
              if i < 64 then
                0
              else
                0
          else
            if i < 160 then
              if i < 128 then
                0
              else
                0
            else
              if i < 192 then
                0
              else
                0
        else
          if i < 352 then
            if i < 288 then
              if i < 256 then
                0
              else
                0
            else
              if i < 320 then
                0
              else
                0
          else
            if i < 416 then
              if i < 384 then
                0
              else
                0
            else
              if i < 448 then
                0
              else
                0
      else
        if i < 736 then
          if i < 608 then
            if i < 544 then
              if i < 512 then
                0
              else
                0
            else
              if i < 576 then
                ((0x208e04000044e808000089c81000011b2028008202604000041a40900520008180003002020000209c04000046b808000080d01201210100240186002040000417c080000819810000102b02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0x106202000010210280001013032022101902000011cf02000010a1020000200403000010580200001024020000106302000010d8020000107502202840010220121019020000105c0200001021020000108b020000114a020000109a022008100d02600010120520081014024002100a0300001086022006100f02201c1010020000105e020000102e02000011b5022022101702200c1009022008200302 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
          else
            if i < 672 then
              if i < 640 then
                ((0x200c100d02200a50000600004003020000105602200e1009020000102002000011f502201210110200001035020000103b020000102602200c101a02000010710200001025020000107002000011e602000010660200001022020000102503a00010100300001044020000300502200c100d0200001037020000102c0200001117020000102802000010a9020000107202000010300220121014020000107b02 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x20a6040000000040a808000000008c88100000000104c020000405820340400008048800c080000000081b01000020081006030000000020880400008020c0040a00620010802810000202210120200000000e00006000080a84064080002003200081800000001075020000401cc00006000080384020080000000089b0100000000117b020000401c20180400000000408408000200108088100000000105b020000000024020400000000480008000000008bb81000000001023020000000020600400008070403c08000000008fe0100002014101002 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
            else
              if i < 704 then
                ((0x11af0200001022020000200c02000010d102000010cf020000105e020000105302000010cd02200e100d028002200402200e101a020000115b020000103a02200c10070220081009020000108f020000105602000010610200001059026000101c058002101d0b400410110200001081020000104502a000100b0b200c1009020000105a026002100c0200001051020000103d02a0001011072006101602 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x40148002040000493808000081881200e100d02401420120480484034080004000028000102a020000217604000045c40800008dc8100001057024014800016000046d80a0010806810000124002000022de04000040a008000091e81000010f60200002112040000436c0800008540160022003030000401404802900040d004080a81800010680240602036040000430c090050803810000116a02 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
        else
          if i < 864 then
            if i < 800 then
              if i < 768 then
                ((0xa0001015030000119802000012710200001035020000109b022034101f02202e1023022010100902201070000500001025022010400107000011180200001047024004100d0200005001030000111602000012630220081018030000102f02000010b202000010a4020000108a022030300203000010560200001259020000104e02201e101d0200001067020000104b02000010c70220221018020000106f02 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x200e101402200c1017020000104b020000102e0200001051024006101202000011b3020000129302201a100f02202c700005200e101602201a101402000010530200001028020000128a02200a100702000010520200001151022010100a020000102b0200001110020000127f020000127e0220081014020000119f020000127a0200001049026002101f030000127402a0003002030000108a020000103202 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
            else
              if i < 832 then
                ((0x257205800840480c0000820016004102402000021d004000043cc08000082e810000110402000020d004000045540800009580100001092020000213804000040e408000090f012032102902402840060400004aa00800008e4810000107202401880020e8048403009008080f01200a10120200002292048030404808000083381200a100902000022cc0480d8409008000084901200c100c02 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0x23120400004738080000824810000125a020000219c048081000414000090381000010b1020000206a0400004b780800008690120081022020000206a04804040700800008738100001100020000237c04000040dc0900508080100001034020000229e058000408c0c000082781000011ed024030203204000045a40a0030810812008100c02000020e80400004af0080000876010000103102 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
          else
            if i < 928 then
              if i < 896 then
                ((0x118e0200001064020000103a02000010c0020000130202000011f102000012ff020000111c024002102305200e100d02201e101e02000012f9026002102d02000010500200001090024006101c0200001039020000109202000010730220201017020000103b020000107d020000121202a000101b0b000012ef02000010ce02202a400102000011da020000107902000010e102000011d6020000110402 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x1101022012100d0200001186028000101a070000125c0200001042020000133102000010400200001330022014100d028000101313000010ef02000012a4020000117a020000116c020000129a028002101602200a1036022016100c030000104d0200001297020000103c0220102002020000131802000010cc022006102302000010c8020000104f02200c10230200001234020000107d020000110802 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
            else
              if i < 960 then
                ((0x212604000047580900f081c81000010fd02000024f0048028402808000093b012012103403000020b0050008409408000083381204c5001024014201604000041540800009190100001070020000208e04000048b40800009030100001042020000256e04000041180b001080482a018100f020000213804802840b40900a0810812020101f020000208a0400004ce80900e081c810000118b02 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0x20ba040000808840c0080001007080c0100000000117d02000000002556040000000041ec0800010050810010000000010a4020000000026d8040000000042fc08000101408140100000000113b020000000021e80400008070800c080000000084a01000000001298020000000026c40400008048403008000000008ba810000200e10230280204014200c0400008079000414000000008860100004004100b02000100002018060000000046ac08000000008f081000000001059020000000021da04000000004a0c08000000009a78100000000105d02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
    else
      if i < 1504 then
        if i < 1248 then
          if i < 1120 then
            if i < 1056 then
              if i < 1024 then
                ((0x202c1019020000138d022010100b022014101102000011b70200001154022022400103000013160200001261020000128f02000011f0020000131002000011c1020000105b02000010ca02200e1016028000102c1320281016022016400105201c100f02200e1024020000122802000012b402000010c30200001072020000120b020000112b022026400102203a101e020000104502000012ae020000104802 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x4020202c0400004be008000087a8120361022020000275c0400004eb0080000902810000112402000025e00480584084090090807816002101605000025d8040000416c0800009cf810000104c02401c4004048020409008000093e81000012570200002726048070406c0901b080f812016100e0200002116040000452809019081001200e200402000020f2040000493008000082c810000126f02 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
            else
              if i < 1088 then
                ((0x10b8020000106f024006102f03200c101f03000010fb022014100d02000012e50200001292024006101802206e2007022018104b02201610500300001057022046103e022016100c0200001219022018101402200c100902000010d902000011a502000011fb02800210160200001278020000130402000010510200001076022008101102000011e8020000127002000012fa020000116302000010aa02 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x211004000000004e04080000000082f0100000000126d020000800820a6040000000043fc080001012081a810000000010850200004020203a0400008040403408000100a0809010000000013030200004020208804000000004b64080000000087281000000009000030000000021a6040000000048bc0800000000851010000a000100c070000000020c20500408030401c08000000008a301000000001250020000401420700400008030413c08000000009608100000000105c0200008008a002040000803840a408000000009e9810000000012bd02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
          else
            if i < 1184 then
              if i < 1152 then
                ((0x26d2040000426808000083e8100001252020000211c040000421008000089901200c1052020000273004000049280800009ae01000011c6020000257e0400004b880800008bc81400a103a024020201204805840800900b380002800013fe020000263a04000043300b0010824814006101302000022b40400004e14080000839810000108b02402c202604000046fc090050807810000201102 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0x807840b408000119702000049b808000113c020000435808000121102806840c00800010ee0280d840a80800010f20200004cbc0a00e105202000046040800012ba02000045080a034103b020000461808000129f02806040b40a086105f02000047b80800010ec02807841300800010ff02802840a808000119902809840bc08000108b02805040b80a014103b02000043cc0800010f102 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
            else
              if i < 1216 then
                ((0x12a002201e101102000010e502000013b0022016103902000012d3020000133f020000121d02200e103f0260021014020000124702000013a40200001452020000137902a000104d03000010fe0220122003032022102202200e102a02000013d802400870000500001349022016104202000012dd02200a105402201810440200001078022018102602000012e802000012810200003004022026105602 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x6002103a0300001281020000142202000012cb0200001237020000119202000010bc02000011b0022070104a02000012a602000013cd02000013cc02400610220200001249024006101502000012f30200001212020000126a024004103b0220321055024004106602600010710b20261014022014103b0300001184022020102402000012b80280022004030000300403000012a7020000110302000013f002 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
        else
          if i < 1376 then
            if i < 1312 then
              if i < 1280 then
                ((0x40302028040000000042980800000000990010000201a1033020000406820e6040000000042b0080000000084f0100000000114e02000000002172040000803842040800000000a4d010000000010910200014004210404000080d8414808000000008f5010000000011e0020000417c20fc0400000000451008000000008c9010000600220080500000000258a0500710010402808000000009c90100000000137d020000000026720400008050407808000000010080100002008104802000040282020040000808840b008000000009ef0100000000114102 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x400610250a000011bc02c0001021030000126e0200001262020000142702000011bd0200001322020000114902000012bb022088107d02000014c102000014c0020000111d02000010ff020000114c020000129c02201c400102000010f20200001366022072106502000010da0200001121020000129602000011760200001195020000109702000013b70200001315022028200502000010c9022058300302 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
            else
              if i < 1344 then
                ((0x22f0048120416808000085c0100001487020000223e04000044b808000099b01000012c302000021a404000043a80800009908100001261020000242e0481a080180800009f901000010b6024038202c04000043b4080000a3a81000014390200002362058008408409011080b810000147202404080020c000043600800009ed01200c1054020000216204000042bc0800008ee81000010ff02 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0x203c1070020000113d02201210ba02202a101d020000115d0200001231020000120a022016103f02000011df02000010bf02000010d0022012800003000011f70200001343022070104602200c107702000014f40220dc10b6022056103f020000128c02000010dc020000116002202e1023022016100c0200001407020000112f020000140202000013b902208610a002202c101b020000117f02a00010281d : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
          else
            if i < 1440 then
              if i < 1408 then
                ((0x201010d702201010bd020000133302000010f90200001351020000149802000014ce02000011f20200001412020000116502202a200602201a101102000013c20200001268020000143d020000128b020000133c02a0001074070000110d02000013b20200001197022026106d020000111e02000012f202000013670200001138020000142f020000142c020000110702000011aa022018107a03205a104d02 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x1011081f01000000000539c0800000000271204000000001358024004100a1001810000000004690080000000024a60400000000138c02000010360861810000080f20000148040c004201e0400000000153d020000000008980100000000054e4080000000023bc040000000011870200000000087b810000000004d00080000402c219c0400000000122602800010081001098000080e841d008000000002376040000000013340200004001080c810000080e041bc08000180002102060000000013fb02000000000890011008180084038080000000022d80400000000112702 : ℕ) >>> (57 * (i % 32))) % (1 <<< 57)
            else
              if i < 1472 then
                ((0x2532040000803843f008000000009aa0100002086106702000000002486040000805840b00a0101009080681000000007002020000000029ae0400008101400408000000009508100000000121b0200000000233c0400008160414c080000000095101000020261022020000000022d00400000000482c080001008081e8100000000134b0200000000270604000000004b5c08000000008f881000000001229020000000027f204000000004c9c0800000000916010000000012e002000000002a9e040000808840480800010070812810000201c102802 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x114502213ca000030000158c0200001503024006109b02000014d60220121112020000129402000012df0200001395020000145702201e10c1020000137b0200001579022014104f02800010a105000011a9020000129d02203e10a502000014ad020000157802000014ea020000118d0220261063020000132c020000119002000014c602203610e202204a10de02000012b5020000131f02000011ef02 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
      else
        if i < 1760 then
          if i < 1632 then
            if i < 1568 then
              if i < 1536 then
                ((0x557408000132b02000045580800013f50200004a180800014b802000052200a028102e0280f040940800014cb0200004d180a02410d402806180040a01610cc020000547008000121e0200004ec408000148a0200004fbc08000125902000050200a08410d502805842b808000150e0200004d5c08000130902000045480800013c40280a84098080001476020000541808000134a02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x2026102702000012ee02000015cd020000137302000013cf02000012eb02000015c7020000148f02000012ca02201211180220161044020000118c02400c106d0200001288020000114f020000153702201010e70200001418022022102a02000012fc020000153102203e108c02000013a80240062004020000117c020000114e02000011b8022018103702c00010990540061086020000114002000011fd02 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
            else
              if i < 1600 then
                ((0x1196020000133502000012cd02208a10c6022034110e02000015a002000013db02c000105c050000121402222211330220341074020000123b022024101402000011fd020000115f02210c1095022062112d02000012790200001213022062107002000015570200001244020000119b022042102302208a10d602000011d5020000116702201010a902401410e30200001291020000128d02000014b302 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x15d1020000207c10ce020000000011d7020000211e11070200002052102d020000000012ac020000208610db0200000000134802000020ee117c020000000015710200000000156f0200000000123a020000000012c90200002042111e020000000014cc0200002096115d02000020c010d50200000000134102000020ea11720200000000148e0200000000152902c00420121011030000000013ab020000000011cd020000200e10d6020000000014ec020000400410af020000201a3002024014201010180200002074104d020000000014f90200000000145502 : ℕ) >>> (56 * (i % 32))) % (1 <<< 56)
          else
            if i < 1696 then
              if i < 1664 then
                ((0x403c2078040000504009009089501400610c702000023500400004920080000a408120321161024040227a0400004b9008000091c010000153f0200002c660400005530080000a0881000013590240b420d0048188801c080000a130120a810890200002aaa0400004db808000090a0100001628020000280204000047100800008fd01209e110b020000277c04000056900800009b1810000150002 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0x50800a054107102000047e008000150b0200004b0c0a038104c02000048fc080001433020000557008000148d0200004f500a06c11410200004e84080001576028058413c0a02611110200005758080001505020000508c08000133702000048800a01e108102807041ac0a14e10b002000053dc0a0a810ca0200004dc40a12610f402807846800800014fd0200004e5c0800015bf02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
            else
              if i < 1728 then
                ((0x2028104b020000205a2014020000000016740200000000154a02000000001449020000207a106202000022281125020000000014e1020000207610b8020000200c10d60200000000152402000000001213020000000012580200000000140d0200000000134402000000001554020000000014f20200000000151e02000000001664020000000016230200000000156c020000201e116d020000000014370200000000165c020000000015850200002040102e0200000000165a020000204010bb020000201c1196020000202e11160200000000144e02c0042014101505 : ℕ) >>> (56 * (i % 32))) % (1 <<< 56)
              else
                ((0x1443020000400811310200000000133d020000000014dc020000201c1060020000400610b8030000000012840200000000126b020000000013f7020000000013fc020000000013ec0200002036111b020000000013b40200000000123c0200000000120e020000204810630200002012110a0200000000154d0200000000161c02c004201c30020300000000127202000100001119110000221e11bf0200000000136d0200000000127c0240242022101202000020387000030000000015590200000000163902000020261023020000203010ae0200002184116102 : ℕ) >>> (56 * (i % 32))) % (1 <<< 56)
        else
          if i < 1888 then
            if i < 1824 then
              if i < 1792 then
                ((0x14c702000016bf02207210b502000015c802208210460220f8112902000016b902000013240220ee11d8020000154402000014ba020000121c02000016af02205211c20200001459020000162202000013130200001603028002105502000012ad020000151202000013e002203c113302000014c40200001370020000132e020000129b020000143e020000121a0220b811010220548000030000127b02 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
              else
                ((0x16a10220de111c02206a10ea020000130f020000138f02203c200a02206e110f02203811a3020000159e020000159d02211a114b022098106d020000162702209c11fe0200001649020000147002210810f20200001689020000145002000012d5020000143b02000014d5020000148402000014bc026004109802000012d402a002200f020000150d020000158902000014c8020000151d02211e111e02 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
            else
              if i < 1856 then
                ((0x134d02000000001708020000000012e7020000208210e4020000210611d3020000000012f10200000000130c0200002088107f020000000017020200000000147a020000000014ee0200002032102002000000001551020000000015420200000000142b028008202a101b0300004008116b020000000012d0020000000014aa0200008002105f020000000015a8020000000016350200000000146302000021601241020000000016800200000000167e02000000001446020000000016aa020000000015c5020000210011470200002216123a020000000013df02 : ℕ) >>> (56 * (i % 32))) % (1 <<< 56)
              else
                ((0x103008ca01000005b200800002d8c04000013f602000009b4014800049581c43ac21e0040000135a0200000b610108168472808801820dc04202e12500200000a9e01000005868080000259c04201c11530200000b4c81000004ecc080000262e04000013290200000a3e010000059ac080000291204000015f30200000ac1010000058380841f8218a04000015e00200000aab0108438463c080000291804000012da02 : ℕ) >>> (41 * (i % 32))) % (1 <<< 41)
          else
            if i < 1952 then
              if i < 1920 then
                ((0x1533020000202c1088020000209212b4020000000013bb0200000000135f020000210211220200000000167f020000000013c7020000000012db020000000015ad028008a000102803000020a610b40200000000138b020000000014b102000000001532020000000015ed0200000000141f020000220a1184020000000015f7020000000013f0020000216e1134020000000016cd020000207c10500200000000130a020000203e1086020000000015df02000020d0121502000000001345020000000016ac0200004006108e0200000000137c020000000015e302 : ℕ) >>> (56 * (i % 32))) % (1 <<< 56)
              else
                ((0x138e02000015730200001511022286122a02208811e20200001561022078200e02000016fc02000014740200001751020000130802000015e50280021077020000130f02000012ed02000015a302000014a002000014ac02201012690200001596020000174902000015ee0220a01061020000158b020000140c02000013fd02000015b402209811db020000145b02000015c3020000146a020000132302 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
            else
              if i < 1984 then
                ((0x4c4408000156b02846846b00800013d20280b043e00800015490280e045d408000152002835045100800013c50200004f9008000145c0200005c64080001507020000578808000134802000052700800016110200004f9c08000143c028180428c08000167902824044e00800014210200004d4008000153402830846e80800013320281b04360080001364028560449808000159b02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x8050406c207c04000080f849440800000000a358100000000148302000000002f4a04000081204b580800000000a4f010000000014a602000000002dc604000081e847900800000000ab00100000000170502000044b02362040000000057500800000000bce010000203e109202000000002b5e04000000004f180800000000bac0140502030102f02000000002cd004000000004efc08000111c09278100000000170f02000080182198040000000052ac08000000009e0810000600211dc07000000002bf0040000000058000800000000b738100000000149002 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
  else
    if i < 3008 then
      if i < 2496 then
        if i < 2240 then
          if i < 2112 then
            if i < 2048 then
              ((0x205c106e02208810f7024010109d0200001535020000151b02201c1153020000148b020000136b02000013a502201e127002204210ed020000176502c000116e032018134202000017450223ca12ea0220b01109020000146f02204212d2020000149b02209612a902000013d902000017b70220e2132502000015bc020000171c02401010b5020000146d02206a125c022082130d0200001607020000162402 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
            else
              if i < 2080 then
                ((0x422021da04000058c4080000a908120f61159020000270404000050c009019084b01202611b20200002bba0400005454080000a24010000156a0200002eba04000056c8080000bb981208a1356024148243e0400005948080000b7a010000171402804825660485604820080000a1901000016fa024058250e040000571009014097a81000017d202000028f20485d84c2c090d508fc810000149402 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0x42c0235a04000082c843100800000000c048100006004125d020000407c21ac040000000059d8080001043086e0100000000180702000000002c6004000080f044f80800000000b798100000000175f02000000002e160400008128455c08000000009de01000000001779020000488c25040400000000578408000100d0975010000000017fa02000040c4207e04000000005c8408000124f098e8140302030101b02000000002c74040000000051c40800000000bb5010000000015dc02000000002ada040000000052000800000000b7f010000000013cb02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
          else
            if i < 2176 then
              if i < 2144 then
                ((0x44f8234c0400009018497c0800000000ae8010000000016f602000000002eb404000088c84bdc0800000000a8c0140282030106b02000041c8272c0400000000569c0800011d9091b0100002098106702000000002d3a040000000057ec0800012e909a9810000000013b8020000439822da040000816847980800000000bc601000000001477020000403824e40400000000517c0800000000af2010000223a1246020000801827360400000000565408000100e09660100000000173b020000000029520400000000596c0800000000bc301000020f6112c02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x41b0252a0400005568080000a8781000014e40241d42636049d104ef4080000bf7010000176c0240b8260e0400005fec090b5096201000016c30200002d0204000050b4080000ba5012130124b0200002bae0400005a10080000a3f81213e13a00200002daa0400005bf409061092a01000016c70200002c900484c04b04080000b1f81400e11d402000030060485984cb4080000a0f01000017fe02 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
            else
              if i < 2208 then
                ((0x2a820400000000609808000104c09828100002132137e02000000002d6a040000000059c0080001230099e0100000000150902000000002c5c04000083a84c700800000000b39810000000017f102000000002ea6040000000060740800000000aba810000000014bd020000436c25cc04000086a04a780800000000bb8010000000015f0020000499424cc040000000058980800000000b910100000000185e028058800c21c00400000000551c08000103c08658100000000141d02808040542090040000829049080800000000bd30100002332127302 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x204a118902000015aa02000016cc02203e1289020000145402000016f2020000178002223c11c702000015400222fc13a302000016d902000017f6022080111e0200001609020000159402000014ca02000017a1020000152d022074120302600412c0020000144502268e13af02213e132802210011cb020000146502e00013e205000016b10220f2121802000017740221e0119a02000015fc022188137602 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
        else
          if i < 2368 then
            if i < 2304 then
              if i < 2272 then
                ((0xb95010000000005d3c08000000002cae040000000017af020000105309ce81000000000610c08000000002cbe040000000015fd0200001066083f8100000000053340800000000313e040000220613e8020000109109a9010000000005c4c0800000000290404000020a0106f02000000000ab28100000868850b8080000000028a60400000000186c02000000000b3a810000000005a9c08000000002afc040000000015c102000000000b94810000081b8506c08000000002ff20400000000143f02000000000c1c810000000005a540b80004098206a1600006008141c02 : ℕ) >>> (57 * (i % 32))) % (1 <<< 57)
              else
                ((0x226c145d02000014d102000018400220f8113f020000157402a002136a0224b613ee020000187d02000018cc0220701103020000165d020000175902000015a5020000163c02000016eb02000017de022022132b0200001552020000188f02000014a702000014c5022304136f024014122502000017380224921451020000184502000017dd02279413e3020000184f02000014fe02000015b802209c10dd02 : ℕ) >>> (40 * (i % 32))) % (1 <<< 40)
            else
              if i < 2336 then
                ((0x300804000085f045b00800010f70a26810000207c13c90281004090206e04000088104fac08000104008f98100000000154e0200000000312c040000000058600800000000b36810000000015d802000000002a2c04000000005de80800011500901010000000018a6020000000031da040000000052840800000000c758100000000170902000000002a7c0400000000603c0800000000a718100000000168502000000002f5204000000005bd40800000000b9f0100000000182102000000002ad004000085584d940800000000c46010000000017cf02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x460025c2040000643c0904708dd01000014f5024c0028940484884c48080000ac501232811ab02403826bc048ba84f740909a0a590123a0135502411c27d40400005fa0080000c6581000015a20243a8222a048ac85184090550a01810000172802801c27080400005ef8080000b6a01242c130e0200002a4c0481f84468080000c6081000017c1020000297204000055ec0923c095b010000178902 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
          else
            if i < 2432 then
              if i < 2400 then
                ((0x462c273c040000000054680800010580a5a01000000001838020000000031e6040000000060200800000000bc1810000000018050200004500241a040000844850540800000000c4a01000021d2114f02000000002fa804000000005f100800000000aec810000000017bb02000000003248040000000057b00800000000c91010000230a140502000000002d780400000000647c0800000000af50100000000176002000000002e3c04000083b8490c0800000000bd681000000001686020000456c27c20501a1801041a80c00000000beb8100000000182702 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x2b1a040000000055140800000000c500100000000155302000000002db004000084d853c00800010c209338100000000152502000000002c3c040000000062d40800000000bf281000027ae1460020000421c24ea04000000005ec80800000000b730100000000156602000045d026020504f0836041e80800000000bc50100000000162502000000002c2404000089284dd00800000000b17810000000015b702000000002f2e050302800841b80800000000ab9010000000018b902000000002e460400008e284ce00800000000b270100000000168802 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
            else
              if i < 2464 then
                ((0x587408000189202000063f40a20c14f30200005d5808000189e020000617c0a1be145802000065c80800016bd0200006144080001588028af04c680a3ce138002000059dc0800020fa02891849900800018730280984e400a05412240200005d2008000159c0200005ea80a84a144202000058f80800016ef028ce04cf80800016340283084de808000160b0200005b100a33a149d02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x44e02960040000000065740800000000c1f010000000018240200004fe028140400009c5050e00800000000ccf81000023d613b50280c0408c21d404000000005fdc0800000000c788100000000167c02000000002ca2050170829844dc0800000000ae90100000000199102000000002d4c040000816853a00800010180a88010000242012f602000000003130040000000064e00800000000b9701000021f014da0200004d30276c0400008b804c640800010850a36010000000016ba02000000003034040000832850c40800000000af9010000000016c502 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
      else
        if i < 2752 then
          if i < 2624 then
            if i < 2560 then
              if i < 2528 then
                ((0x5c000a0f612af02000062ec0800018750200005d2c08000165402000058800800017360281d854d80800015f602000056b00a6ee137802000062900a40813a9020000661008000184c029cd054500a7a2152e020000588408000171d0200005be008000196d020000614c08000166c02819048b80a31420280200005f3408000194c0281a050580a296125e0200005bc40800018c802 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x4f202a180400005a40094130aaf8100001857020000325c049c8852b80a00c0a72810000166702000031120400005cdc080000ce901000015fe020000309204a1a052bc080000c1d81000016820200002f4e040000637c091ce0ab10124e814730200002b760400006078090480aad810000189c0242682b0c0400005e50080000c0601000019c902000032340400006408080000bbe810000196a02 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
            else
              if i < 2592 then
                ((0x2fbe0400006600080000be4010000189b024ca8286a049d505590090bf08fb01000016ad0200003174049ae85648080000b0d81226a15da0200002e2e04000058d8080000c0c0100001957024f702a60048e305364095010ab381228014e90251042ae005802055a4094170a1b0100001718024bec2b3404a310563c080000bf301000018770200003064048ac0524c080000b7b810000181602 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0xaa1858a40a58e16020200005e140800016460200005cc00800018710200005f2808000185002000068540800018bd02000059280a1b2140602000058b00800016ea02000065b80800018c2028fa04f0c0800016e102000065640800017cc0200005b240a08c15de02000067c808000166a02000062540a8ce14b7028e1848d40800019af0200005dbc0a29212e302000067ac0800016d002 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
          else
            if i < 2688 then
              if i < 2656 then
                ((0x81b0431421fc040000000061280800000000c7b810000208c15f5020000000033fc040000000062940800000000b310100000000198f0200000000341204000000005c400800011480a3c0140ac215a11c802000048cc254604000081b8565c0800012d109fa0100000000169c020000483c2a320400009a7053ec080001260096c01000000001869020000464c2b1c040000959058400800010d40a6d8100004014154b03000000003260050530846848300800012c809f681000000001834020000505028fa040000000068b40800000000cbe8100000000171b02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x5bc0080001a1602a85058dc0a13814c302a5b058c808000196002000061e80800019bf02a95055e808000194a028b98567c08000171502000068cc08000177802948050a80a44215f1028e604a480800017a802000068980aa76165602000069280800019b60200005e580a55414240200005c940a3a2158002837057280a5b814910291f054ac08000178f02000067ec0800016a202 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
            else
              if i < 2720 then
                ((0x60c4080001a5c02000066a00800018af0200005f240800017c002000065dc0a2261307020000694c0a58c13ba02abe0573c0800016fb0200005e6c0800019a902ae98581408000177f0200005bb808000195002000063bc0a25015e802868052d40800018f402000067d008000191c028e00547c08000178b0200005b880a2f614d40200005a94080001806020000650c080001a6502 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x80904158259e04000092a853f00800011f10a2d01000029c415b502000000002f0804000094004bf40800000000d24810000207e16ae02000055602d500400008f4848880800000000b7601000020bc148502000000002ed604000000006a580800000000cfc81000000001a520200004e1829d604000000005b580800010f60b5b010000000018d2020000000034ba04000000005ba40800000000c090100002ac615ef020000000030d004000000005e640800000000b7f810000236814a20200000000325604000000005b6c0800000000b58010000000018dc02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
        else
          if i < 2880 then
            if i < 2816 then
              if i < 2784 then
                ((0x3156040000000068780800013720b0981000028981497020000000033ac04000000005d0c0800000000cf48100000000193f02000000003554040000000064cc0800013260ac8810000000018d0020000000033dc040000000064d80800011c80a210100000000179d0280d041bc26c20400009ad857980800000000c198100000000192f0200000000345e040000000068680800000000d008100000000185902000051a428f6040000000066f008000140f0b040100002b2616140200000000321a04000000005ed80800000000bb38100000000172c02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x94285b94080001a9502000063380800019090200005e38080001a7802000067b00800018e102000067640800018dd0200005e4408000187f02000067880a49a30100200006b500a70e15c902000067680a5e816b302000068e408000184802000065000a80016da02000061f00800017da02000061f808000171f02a1d057080a4d8160602000067fc0a75a162b028b2051f80ac8e166f02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
            else
              if i < 2848 then
                ((0x685c08000182b02a22059040800019fd02a8405940080001a8602000065c00a19e173d0200006b9808000188302000062a808000176e0200005ef00a1701440020000645c0800018ac020000626808000183c020000671008000178d0200005f1c0800018ae028c185ac8080001a1d02a6c05a800a812171a0200005ec00800018d102a7f8560c08000180b02000060b80a31015db02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x8d085dd40800017f802000063d40800018b702000065e80800019f502000065480a47216b80200006ca00800018f802a61056b80a7e614ed0200006b000800018e002000060c0080001841020000669808000193202000065780ab4c15b0020000605c080001a270200006c4c0800017680200006a6408000185a029bf85cbc0a30014bb02000068d408000188602000069300800018d702 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
          else
            if i < 2944 then
              if i < 2912 then
                ((0x30c80400005fc8080000d938100001ad502478c2b740400005f64080000ce281000018f902000030f204000062fc091ec0bad8100001ac40200003346040000659c080000ca9812be8178802000034560400006008080000c728128c81744020000338e0580285294080000c088100001945020000340a0400006328080000c368100001a210200002fd8040000679c080000c32810000195402 : ℕ) >>> (39 * (i % 32))) % (1 <<< 39)
              else
                ((0x349a040000000069a80800000000c6b010000292c170a02000000003074040000bab85e080800014040a690100002992152802000057302e6a04000000006d980800000000db2810000000019ab0285804b08404a040000000063240800000000d3101000027aa1672020000438c2e62040000000063680800000000cba01000024bc171602000056c42f02040000a2f05f4c0800012450bd00100000000189102000000003572040000b0c85d180800012fe0b450100000000199702000000003374040000000061700800000000d65810000000018d502 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
            else
              if i < 2976 then
                ((0x6ab80a412177e0200006d18080001b8e02a4305290080001af402000069f00a9f4165302000065240ac9817a4029fd0583c08000192702000063a00a676169202000063ec080001a8302000062f808000190c0294b85380080001825028ce85ce808000181502000069b80a93e164d02a0d05ec40a3a417870200006b3c0abce179302a2385a7c0800018e702a938596408000194802 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0xa5f85d8c0a57c164202000068f0080001b900200006a5c0800019250200006db80800019410200006d0408000193502000065e4080001939020000636408000198202000066580ac1a1669020000636c08000199502a3405c480800019d30200006cc008000184d02acc85c1c0ab4216ed029eb058300ab8c18010200006a3c0ab3017e902000061880ab0216b402b2c05984080001a0d02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
    else
      if i < 3520 then
        if i < 3264 then
          if i < 3136 then
            if i < 3072 then
              if i < 3040 then
                ((0x67380800018e902a78859940abd216a30200006e4c080001a8702adb05e88080001b6202b2285aec08000196102b2585d98080001ace02000063b8080001a3d02000066280a780141902a6985b3c080001947020000638c080001a8c02aa805e600a34e181302000062b40a54a169302000065a00800019d00200006378080001b1102b0b05f800800019ed0200006d4c080001af502 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x6d440ad3c17f30200006da40800019e102ae585be4080001af302a3705c80080001b7702a2b05fbc08000193702b1e85b70080001ad102000068d0080001b3902000064600a816188d028a685d54080001a5b0293b85a2c0800019260200006be8080001b2f02b0b85d040800019210200006810080001b64028b1061b80800019110200006cd00ae48185b0200006c48080001a4f02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
            else
              if i < 3104 then
                ((0x6f9c0a2b81828020000662c0ac3e182302000069c0080001b0d02000069040ae02174c02bde86064080001a5602000067cc0a8cc187b0200006ec80ae1a17d10200006ec40ac7017b802aaf056cc0acf617ac02b0505c3008000197e0200006da80800019e40200006d68080001b3e02bed86360080001a4e0200006c38080001ab60200006f10080001bf20200006b0c0a9ec174702 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x653c0a6c017d002000069bc0a9a0150402b3305b2c0a56217d602000064a0080001b7d02000066380800019b802913861e00b0c018930200006454080001bbb0200006dac0a45618f60200006cd4080001a0c020000657c0a9be173f0200006a4c0aa46184e02000069200a3fe19030200006dbc0aafa17cb0200006bb4080001b070200006c88080001aa702a2585cc808000196f02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
          else
            if i < 3200 then
              if i < 3168 then
                ((0x6c70080001a73029d306410080001c500200006a24080001b050200006c8c080001b520200006da0080001b3a02000068c0080001ac902bb4860800abd6180d02000069a0080001a32029e7058100afce180e0200006d08080001a9202c25864b4080001b6d02000070880a97c15a90200006df8080001b0f020000691008000199d0200006894080001bbf0200006bfc0b02818e602 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x6a280800019890200006b48080001b400200007034080001b1f02b46861c0080001a5002b4c05b040aa5e17dc02000068e8080001c4b02000066180a60c17a302b8306464080001a9802aff85ffc0800019d80200006f18080001c480200006e64080001a5102000069a40ab0e1916020000702c0a94618560200006cec080001c5202000066d4080001ba0029c405a6c080001c2902 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
            else
              if i < 3232 then
                ((0x93004e9c2a74040000000068380800000000e0a01000000001a64020000513c3252040000bb905fd008000156e0b2181000000001a6c0200000000369e0400000000670c0800015480cb601000000001b380200000000369404000000006ff00800018fe0c8f01000000001a7e020000000037d004000000006b280800000000d5e01000000001bde02000000003424040000000068a00800000000e320100002dd0173902000055182ec804000000006dfc0800014950ba681000000001b71028d104a382d94040000000071c40800015fa0b7201000000001bee02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0xb008634c080001c2e02000070780b052193d020000706c080001a110200006a34080001c950200006bc8080001aec0200006a44080001c7702b87066f8080001b7202a4c85c9c0a9bc165e02bae06558080001c5602000072300ae6818b80200006e58080001c780200006f70080001a900200006c04080001c3b02c5886388080001c3802000067c0080001c8e020000690c0800019f802 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
        else
          if i < 3392 then
            if i < 3328 then
              if i < 3296 then
                ((0x7100080001a2e0200006860080001bda02a14867040b0c2196b02000069980af66199802000071240b08e189902b4885a900affa187202c62066040ae0819b10200006ae0080001c5a02b3e85aa4080001b8d02000069b4080001c590200006fc0080001b2102c7e064800acf419440200007030080001cb9029f2860f4080001c8802c2306404080001c4102a4905d880ab9c175202 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x58a831fe04000000006bf40800015b90b31810000335a19cd0200000000381c040000ad5866680800000000e6281000000001c82020000000039d00531e0a07059800800000000e5d81000000001a63020000000038a604000000006db00800000000e70810000323619fa0200000000353e040000000071280800000000e160100002dba174002000000003704040000000069e40800000000da481000000001cd8020000000038a8040000000070480800000000df50100002d1819310200000000379a040000000071c008000173c0c2a01000000001b0c02 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
            else
              if i < 3360 then
                ((0x692c080001b260200006e2c080001c0702c16865c4080001a3102bca86828080001baa0200006c90080001aa80200006c24080001be902000069c40a62819b00200006e48080001bcf02000073700ac80175402000073ec080001bbc02afc866b00a9f018f202a6786640080001ab402b6705dd8080001bef02b43866300a95018440200007308080001a7f02000071f8080001b3102 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x6de8080001bdf0200007090080001b170200006ac40b07e19a002ae00676c080001b48020000697c080001ca10200006c74080001b2e02ce406778080001c680200006a2c080001cb002b1d8672c0b2101a2a0200006a74080001aaf02000071340ad5618b40200007144080001aad02000068fc080001ab302000070a80b038193c0200007214080001bb402000069d0080001aa502 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
          else
            if i < 3456 then
              if i < 3424 then
                ((0x3926040000b168606c0800000000e570100002c9e186b0200000000377a04000000006e180800000000d9b81000000001cb402000059e03274040000bcd0686c0800000000dd781000000001cc80200000000374c04000000006f400800000000d2b81000031f4192c0200000000385604000000006be40800000000e5281000000001ade0200000000357a053e609f4853980800013940cad01000000001be60200000000380a040000cf8868000800015220bb081000000001b54020000673c33ee04000000006c5408000193e0cb181000000001ce502 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x6fec0b0de1a1402ba805f0c080001bab0200006aac0b3641a2c0200007010080001c7902a778630c080001ac802a4b064140b18e1a550200006b30080001d63020000711c080001ba90200006a8c080001b7602000075700adc01a3e0200006c2c080001c6c02000071c8080001d230200006a700b2c419bb02bcf866cc080001ae00200006a84080001b970200006f38080001bec02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
            else
              if i < 3488 then
                ((0x6f04080001c4c0200006ba4080001c7602000073ac080001c11020000703c080001d8202abb86818080001d290200006b9c080001cd102000071a40adbe1881020000718c080001b7c0200007244080001ba202000075f8080001d430200006ed40ac881942020000705c080001b890200006b88080001d0602cbb067940aef6188002000071bc080001c650200006b400afd6181002 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x72a0080001b060200006bf8080001cd302000071ec080001c900200006b04080001b0002c1506888080001c5b02c6006798080001c2702000071b4080001bfe0200006e20080001b700200006be0080001bd90200006ba00b18c18ea0200007028080001c8b0200006b700ad061a450200007660080001caf0200007114080001bf90200006d300aff819000200006f08080001c2302 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
      else
        if i < 3776 then
          if i < 3648 then
            if i < 3584 then
              if i < 3552 then
                ((0x7554080001bad02c3306a04080001c2d0200006fe00b114195502ba706a98080001d160200006d700b2b61a5402000073a4080001ad90200007040080001ac50200006e7c080001c8d02000073900ace2182c02000076ec080001bf7029c98684c080001c430200006b5c0aa261a7d02b5f06744080001d17020000723c080001adb02000070600ad6e19830200006e900b014190602 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x5db4323a040000000072900800000000e8801000000001cbc020000000039d80400000000721c0800018e40d5901000000001c8402000060d4344004000000006c400800017920cdb81000000001b3c0200000000371404000000006de40800000000dc28154b02afe17c2020000000036ac040000000076d00800018740c6781000000001c1d0200000000372a040000000072800800000000e4301000033981a9a02000000003aec040000000072640800017420d5101000027fe1a60020000000039ac040000c6686af80800000000e5e8100002dae19d402 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
            else
              if i < 3616 then
                ((0x77d80a7a01a0f02ce006a6c0af721a19020000727c080001c130200006d140b110199902000074dc080001c1f0200006d8c080001be50200006d74080001c9a02bf106a00080001d9e02000070f8080001c7c02cc406840080001c0602d4106a78080001dcf0200007650080001c32020000771c080001c3a02cac0666c080001c3902000073d0080001b33029cc8682c080001cd702 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x74b40afea193b02000078b0080001c5e02c0006a10080001bae0200006e68080001b1b0200006c08080001beb0200006ed8080001b0302ac806a900b5281ae302bf68664c0b1781a2402baf0691c080001deb0200006cac080001db902b6f05ee8080001dac02c0f86afc0afd419780200006f60080001bdd02000070c4080001d410200006f6c080001cf90200006d5c080001b9e02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
          else
            if i < 3712 then
              if i < 3680 then
                ((0x3acc040000cea867740800000000d8c01000000001c440200005fc035c2040000c458659808000139c0d5001000000001c0302000000003a80040000000073280800017b40d2301000000001b440200005cac3344040000cd50680c0800000000e3a01000000001bcc02000065a4334a040000000071840800000000de5810000330e19ae02000000003962055170b3705e780800017bf0d35810000334e1a750200005f9035580400000000740c0800000000e6901000000001d520200005f5435e204000000006cb00800000000eec01000000001ba502 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0xd0f869e8080001b8c02d6686c58080001d180200007640080001c9702000079a0080001c5702ce10688c0ac2a1ad802a9c06bec080001bd40200006d64080001cdd0200006f90080001c190200007058080001e2f02000070a0080001bf10200006ca8080001b3602000078d0080001c670200007564080001cf502cda06808080001c3402a1406978080001cd9020000717c0b50a1af602 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
            else
              if i < 3744 then
                ((0x38f4040000000076980800000000de381000000001b7502000000003884040000000070f408000192a0d8a01000000001dd6029ba85a502d3404000000006e000800000000de001000000001e3902000068703634040000c5086b900800017b50c3181000031501934020000000038d60400000000758008000185d0d3d81000000001bc8020000000036c0040000c8a06bdc0800000000ed3810000306e194602000000003774040000cd086b680800000000efc81000035521adf020000642834ec04000000006f240800000000ef201000000001cb602 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x7948080001dd20200007324080001dd30200007494080001bf602ca886650080001c9b0200006d38080001b9d02000077dc080001e660200007054080001bd202b4b06a38080001d1c02000073f40af9c18550200007228080001e5c0200007224080001e530200006f44080001b8102ce306bbc0b0ce1ac20200006d7c080001c9802bb886314080001d4c0200006f8c080001be002 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
        else
          if i < 3904 then
            if i < 3840 then
              if i < 3808 then
                ((0x7174080001ea202bbe06cc8080001bb802bd5869080b11c1a3702000071b8080001d3d020000765c0b16c1a070200006e50080001e050200007af80b5601b080200006e10080001b5b02cbd86bc0080001e4502000072a80ada218ec02cef86900080001b4b02b93065fc080001eb50200007278080001d8c0200007160080001ce202000070bc080001b830200007a74080001c0202 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x7170080001d4902c3b069640b29c1b1e02cee06cb4080001e020200006f58080001e5402bd706594080001cb702000078c0080001c550200007a38080001c3002c5106820080001b8f0200007afc0afc21b4702c8386ba8080001e750200006fb4080001b780200006e70080001c2502c8586ad4080001daf02b6906148080001dfb0200007670080001dc402cc286670080001c0002 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
            else
              if i < 3872 then
                ((0x7574080001c7d02bbb86214080001bd702c2106bb8080001c7302000075a00b0441b200200007204080001cea02cf186bac0b34819f602000076000ae0618a70200006f84080001e7202b47068a40b31a1ac602c4b8648c080001c4e0200007a60080001c3f02c3506b94080001db202a6e86648080001d0a0200006fd0080001de202000074d0080001bd30200006edc080001ed502 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
              else
                ((0x747c080001f2b0200007ca8080001bb00200006dd0080001eb00200007340080001ea702000076280b5761b5802000070dc0ab7c19e002000072e0080001e6902000079c0080001f0c0200007be80b3721a3802c5986448080001c1c0200007af4080001bb902ce5067a8080001e100200006fd4080001f160200007400080001d6d0200007520080001eec0200007024080001bc502 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)
          else
            if i < 3968 then
              if i < 3936 then
                ((0x38fe040000bf1866780800000000dcd81000000001e560200005f1433f8040000cae065d40800000000eef81000000001eb9020000000038c0040000000072b00800000000dd381000000001dda020000000038ea040000bec06c100800000000fa001000000001c0802000000003924040000b9686b580800000000e8f01000031e01ac7020000000039440400000000730c0800000000eed81000035101b2502a8105a3c31a8040000000074140800000000f1081000034b01b190200006208346c040000000072000800018580db38100002caa1b5502 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x375004000000007a8c080001a5a0da681000031521b0a02000000003766040000c4e86d7808000194d0d3b81000031601b9102000000003840040000000074080800019100cb201000000001c2102000000003a74040000000071980800019bd0d9e81000000001bfd020000000037e60400000000713c0800000000fa781000000001c46029f885a5c322604000000006eb00800000000dcc01000000001ba30200005f18368604000000007bc008000182f0cb981000000001e3602000000003802040000b6986d840800000000e6d81000031461b5002 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
            else
              if i < 4000 then
                ((0x3d3604000000006f880800000000e7f81000000001c6202000000003a5c040000000070f00800000000f0401000000001c350200005b0036e6040000000072f80800017900d7e01000031201a6702000000003e6a040000000071a80800000000f8481000032961aba02000000003866040000b9986dec0800000000fbd01000000001bca02000000003ee204000000007cb80800015d50cf781000000001ddd02ac2056f42e220400000000731c0800000000e1b01000000001ecf02000000003c92040000c8706adc0800000000dd081000000001c8302 : ℕ) >>> (55 * (i % 32))) % (1 <<< 55)
              else
                ((0x33d01b2902ceb86cfc080001c260200007e28080001cba0200007378080001fad0200006fe8080001fab02000070680b1081ad3020000728c080001bff020000782c0b4c21a7202cbe06b740b7861bd502c4386e1c0b1641bbe02c1b068ec080001f2c0200007b2c080001e7d02 : ℕ) >>> (38 * (i % 32))) % (1 <<< 38)


private def unpack : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | v, k + 1 => if v = 0 then [] else (v % 4096, (v >>> 12) % 32) :: unpack (v >>> 17) k

private def mapFacs (facs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  facs.map (fun (idx, e) => (getCertVal idx, e))


private def checkCertAt (i : ℕ) : Bool :=
  let p := getCertVal i
  let v := certData i
  if v = 0 then isPrimeTD p
  else
    let a := v % 256
    let facs := unpack (v >>> 8) 12
    let F := facProd (mapFacs facs)
    decide (1 < p ∧ F * ((p - 1) / F) = p - 1 ∧ p ≤ F * F) &&
      (powMod a (p - 1) p == 1) &&
      facs.all (fun (idx, _) =>
        let q := getCertVal idx
        let b := powMod a ((p - 1) / q) p
        decide (idx < i ∧ 1 ≤ b) && (Nat.gcd (b - 1) p == 1))

private def checkCertRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, cnt + 1 => checkCertAt start && checkCertRange (start + 1) cnt

private lemma checkCertRange_sound {start cnt : ℕ} (h : checkCertRange start cnt = true) :
    ∀ j < cnt, checkCertAt (start + j) = true := by
  induction cnt generalizing start with
  | zero => intro j hj; omega
  | succ cnt ih =>
    simp only [checkCertRange, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := ih h.2 j (by omega)
      have heq : start + 1 + j = start + (j + 1) := by omega
      exact Eq.mp (congrArg (fun x => checkCertAt x = true) heq) this

private lemma checkCertRange_mem {start cnt i : ℕ} (h : checkCertRange start cnt = true)
    (hlo : start ≤ i) (hhi : i < start + cnt) : checkCertAt i = true := by
  have h1 := checkCertRange_sound h (i - start) (by omega)
  have heq : start + (i - start) = i := by omega
  exact Eq.mp (congrArg (fun x => checkCertAt x = true) heq) h1

private lemma checkCertRangeOK0 : checkCertRange 0 80 = true := by decide +kernel
private lemma checkCertRangeOK1 : checkCertRange 80 80 = true := by decide +kernel
private lemma checkCertRangeOK2 : checkCertRange 160 80 = true := by decide +kernel
private lemma checkCertRangeOK3 : checkCertRange 240 80 = true := by decide +kernel
private lemma checkCertRangeOK4 : checkCertRange 320 80 = true := by decide +kernel
private lemma checkCertRangeOK5 : checkCertRange 400 80 = true := by decide +kernel
private lemma checkCertRangeOK6 : checkCertRange 480 80 = true := by decide +kernel
private lemma checkCertRangeOK7 : checkCertRange 560 80 = true := by decide +kernel
private lemma checkCertRangeOK8 : checkCertRange 640 80 = true := by decide +kernel
private lemma checkCertRangeOK9 : checkCertRange 720 80 = true := by decide +kernel
private lemma checkCertRangeOK10 : checkCertRange 800 80 = true := by decide +kernel
private lemma checkCertRangeOK11 : checkCertRange 880 80 = true := by decide +kernel
private lemma checkCertRangeOK12 : checkCertRange 960 80 = true := by decide +kernel
private lemma checkCertRangeOK13 : checkCertRange 1040 80 = true := by decide +kernel
private lemma checkCertRangeOK14 : checkCertRange 1120 80 = true := by decide +kernel
private lemma checkCertRangeOK15 : checkCertRange 1200 80 = true := by decide +kernel
private lemma checkCertRangeOK16 : checkCertRange 1280 80 = true := by decide +kernel
private lemma checkCertRangeOK17 : checkCertRange 1360 80 = true := by decide +kernel
private lemma checkCertRangeOK18 : checkCertRange 1440 80 = true := by decide +kernel
private lemma checkCertRangeOK19 : checkCertRange 1520 80 = true := by decide +kernel
private lemma checkCertRangeOK20 : checkCertRange 1600 80 = true := by decide +kernel
private lemma checkCertRangeOK21 : checkCertRange 1680 80 = true := by decide +kernel
private lemma checkCertRangeOK22 : checkCertRange 1760 80 = true := by decide +kernel
private lemma checkCertRangeOK23 : checkCertRange 1840 80 = true := by decide +kernel
private lemma checkCertRangeOK24 : checkCertRange 1920 80 = true := by decide +kernel
private lemma checkCertRangeOK25 : checkCertRange 2000 80 = true := by decide +kernel
private lemma checkCertRangeOK26 : checkCertRange 2080 80 = true := by decide +kernel
private lemma checkCertRangeOK27 : checkCertRange 2160 80 = true := by decide +kernel
private lemma checkCertRangeOK28 : checkCertRange 2240 80 = true := by decide +kernel
private lemma checkCertRangeOK29 : checkCertRange 2320 80 = true := by decide +kernel
private lemma checkCertRangeOK30 : checkCertRange 2400 80 = true := by decide +kernel
private lemma checkCertRangeOK31 : checkCertRange 2480 80 = true := by decide +kernel
private lemma checkCertRangeOK32 : checkCertRange 2560 80 = true := by decide +kernel
private lemma checkCertRangeOK33 : checkCertRange 2640 80 = true := by decide +kernel
private lemma checkCertRangeOK34 : checkCertRange 2720 80 = true := by decide +kernel
private lemma checkCertRangeOK35 : checkCertRange 2800 80 = true := by decide +kernel
private lemma checkCertRangeOK36 : checkCertRange 2880 80 = true := by decide +kernel
private lemma checkCertRangeOK37 : checkCertRange 2960 80 = true := by decide +kernel
private lemma checkCertRangeOK38 : checkCertRange 3040 80 = true := by decide +kernel
private lemma checkCertRangeOK39 : checkCertRange 3120 80 = true := by decide +kernel
private lemma checkCertRangeOK40 : checkCertRange 3200 80 = true := by decide +kernel
private lemma checkCertRangeOK41 : checkCertRange 3280 80 = true := by decide +kernel
private lemma checkCertRangeOK42 : checkCertRange 3360 80 = true := by decide +kernel
private lemma checkCertRangeOK43 : checkCertRange 3440 80 = true := by decide +kernel
private lemma checkCertRangeOK44 : checkCertRange 3520 80 = true := by decide +kernel
private lemma checkCertRangeOK45 : checkCertRange 3600 80 = true := by decide +kernel
private lemma checkCertRangeOK46 : checkCertRange 3680 80 = true := by decide +kernel
private lemma checkCertRangeOK47 : checkCertRange 3760 80 = true := by decide +kernel
private lemma checkCertRangeOK48 : checkCertRange 3840 80 = true := by decide +kernel
private lemma checkCertRangeOK49 : checkCertRange 3920 80 = true := by decide +kernel
private lemma checkCertRangeOK50 : checkCertRange 4000 23 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private lemma checkCertAt_all {i : ℕ} (hi : i < 4023) : checkCertAt i = true := by
  if h0_51 : i < 2000 then
    if h0_25 : i < 960 then
      if h0_12 : i < 480 then
        if h0_6 : i < 240 then
          if h0_3 : i < 80 then
            exact checkCertRange_mem checkCertRangeOK0 (by omega) (by omega)
          else
            if h1_3 : i < 160 then
              exact checkCertRange_mem checkCertRangeOK1 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK2 (by omega) (by omega)
        else
          if h3_6 : i < 320 then
            exact checkCertRange_mem checkCertRangeOK3 (by omega) (by omega)
          else
            if h4_6 : i < 400 then
              exact checkCertRange_mem checkCertRangeOK4 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK5 (by omega) (by omega)
      else
        if h6_12 : i < 720 then
          if h6_9 : i < 560 then
            exact checkCertRange_mem checkCertRangeOK6 (by omega) (by omega)
          else
            if h7_9 : i < 640 then
              exact checkCertRange_mem checkCertRangeOK7 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK8 (by omega) (by omega)
        else
          if h9_12 : i < 800 then
            exact checkCertRange_mem checkCertRangeOK9 (by omega) (by omega)
          else
            if h10_12 : i < 880 then
              exact checkCertRange_mem checkCertRangeOK10 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK11 (by omega) (by omega)
    else
      if h12_25 : i < 1440 then
        if h12_18 : i < 1200 then
          if h12_15 : i < 1040 then
            exact checkCertRange_mem checkCertRangeOK12 (by omega) (by omega)
          else
            if h13_15 : i < 1120 then
              exact checkCertRange_mem checkCertRangeOK13 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK14 (by omega) (by omega)
        else
          if h15_18 : i < 1280 then
            exact checkCertRange_mem checkCertRangeOK15 (by omega) (by omega)
          else
            if h16_18 : i < 1360 then
              exact checkCertRange_mem checkCertRangeOK16 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK17 (by omega) (by omega)
      else
        if h18_25 : i < 1680 then
          if h18_21 : i < 1520 then
            exact checkCertRange_mem checkCertRangeOK18 (by omega) (by omega)
          else
            if h19_21 : i < 1600 then
              exact checkCertRange_mem checkCertRangeOK19 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK20 (by omega) (by omega)
        else
          if h21_25 : i < 1840 then
            if h21_23 : i < 1760 then
              exact checkCertRange_mem checkCertRangeOK21 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK22 (by omega) (by omega)
          else
            if h23_25 : i < 1920 then
              exact checkCertRange_mem checkCertRangeOK23 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK24 (by omega) (by omega)
  else
    if h25_51 : i < 3040 then
      if h25_38 : i < 2480 then
        if h25_31 : i < 2240 then
          if h25_28 : i < 2080 then
            exact checkCertRange_mem checkCertRangeOK25 (by omega) (by omega)
          else
            if h26_28 : i < 2160 then
              exact checkCertRange_mem checkCertRangeOK26 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK27 (by omega) (by omega)
        else
          if h28_31 : i < 2320 then
            exact checkCertRange_mem checkCertRangeOK28 (by omega) (by omega)
          else
            if h29_31 : i < 2400 then
              exact checkCertRange_mem checkCertRangeOK29 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK30 (by omega) (by omega)
      else
        if h31_38 : i < 2720 then
          if h31_34 : i < 2560 then
            exact checkCertRange_mem checkCertRangeOK31 (by omega) (by omega)
          else
            if h32_34 : i < 2640 then
              exact checkCertRange_mem checkCertRangeOK32 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK33 (by omega) (by omega)
        else
          if h34_38 : i < 2880 then
            if h34_36 : i < 2800 then
              exact checkCertRange_mem checkCertRangeOK34 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK35 (by omega) (by omega)
          else
            if h36_38 : i < 2960 then
              exact checkCertRange_mem checkCertRangeOK36 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK37 (by omega) (by omega)
    else
      if h38_51 : i < 3520 then
        if h38_44 : i < 3280 then
          if h38_41 : i < 3120 then
            exact checkCertRange_mem checkCertRangeOK38 (by omega) (by omega)
          else
            if h39_41 : i < 3200 then
              exact checkCertRange_mem checkCertRangeOK39 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK40 (by omega) (by omega)
        else
          if h41_44 : i < 3360 then
            exact checkCertRange_mem checkCertRangeOK41 (by omega) (by omega)
          else
            if h42_44 : i < 3440 then
              exact checkCertRange_mem checkCertRangeOK42 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK43 (by omega) (by omega)
      else
        if h44_51 : i < 3760 then
          if h44_47 : i < 3600 then
            exact checkCertRange_mem checkCertRangeOK44 (by omega) (by omega)
          else
            if h45_47 : i < 3680 then
              exact checkCertRange_mem checkCertRangeOK45 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK46 (by omega) (by omega)
        else
          if h47_51 : i < 3920 then
            if h47_49 : i < 3840 then
              exact checkCertRange_mem checkCertRangeOK47 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK48 (by omega) (by omega)
          else
            if h49_51 : i < 4000 then
              exact checkCertRange_mem checkCertRangeOK49 (by omega) (by omega)
            else
              exact checkCertRange_mem checkCertRangeOK50 (by omega) (by omega)

private lemma cert_prime (i : ℕ) (hi : i < 4023) : (getCertVal i).Prime := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hchk := checkCertAt_all hi
    unfold checkCertAt at hchk
    dsimp only at hchk
    split at hchk
    · exact isPrimeTD_sound hchk
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
      obtain ⟨⟨⟨h1, hF, hsq⟩, ha⟩, hall⟩ := hchk
      apply pocklington_prime h1 hF hsq
      · intro qe hmem
        rw [mapFacs, List.mem_map] at hmem
        obtain ⟨⟨idx, e⟩, hidx_mem, hqe⟩ := hmem
        have hpair := hall (idx, e) hidx_mem
        have hqe1 : qe.1 = getCertVal idx := by
          have := congrArg Prod.fst hqe
          simpa using this.symm
        rw [hqe1]
        exact ih idx hpair.1.1 (by omega)
      · exact ha
      · intro qe hmem
        rw [mapFacs, List.mem_map] at hmem
        obtain ⟨⟨idx, e⟩, hidx_mem, hqe⟩ := hmem
        have hpair := hall (idx, e) hidx_mem
        have hqe1 : qe.1 = getCertVal idx := by
          have := congrArg Prod.fst hqe
          simpa using this.symm
        rw [hqe1]
        exact ⟨hpair.1.2, hpair.2⟩


-- A witness row stores k in eight bits and the certificate number above it.
private def row (i : ℕ) : ℕ :=
  if i < 288 then
    if i < 128 then
      if i < 64 then
        if i < 32 then
          ((0xdc134d2113cf10cd8829cfa0eccb07cd509d441ac9401eb481ce60cd3118e6f6dcab04d5f22d0c13ca704cce09c9c03d2a18d0b14ce70ed0e15d3c1dd2218c9603c9d04cda0dd321ccc109ca906cc60a : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
        else
          ((0xd080acfe09cf608cb501ced07cb201cf208d4b14db72bd8522cc403cad01d1d0ed1b0ed3312ce007cf009cbf03d7d21cb302d0d0eccc05d9227d541acd407de83fd5e1dd1410d8627ccd06ca602cdf09 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
      else
        if i < 96 then
          ((0xcef03d360bdbe22d2809d2609d350be7e55d0406d6413eb265dfa35dbd24d0707d7b18d2b0bd1909d5a13d6b16daa23cf706d7819d3b0fd6a17ccf02cc001d240cd0f0ace305cf307d5815d3f11d0109 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
        else
          ((0xd7f10dad18d8d13d4608d530addc24e894bd0903d7c11cee01d500ad8f15d570cd560ccf802d4a0ad670fe5a44d6f11dee2bd6910d3e0ae9653e2a39e2539d1a06da51cd8417d9d1ad2708e0333d5b10 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
    else
      if i < 192 then
        if i < 160 then
          ((0xd2001d3002d4704e1928e1e29e1c29d9f10ded20da111d1101d2f03da011da813dbc16d2c03d4d06e0f29d3805db516d5107d8b10e4a37dcd1bd1302d1202cfc01d8711d4507da215d730edfc29d1503 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
        else
          ((0xe4327e7b34df319d8e09e4b2ad3901d6204d4f02d4e02f7c90dcb12e1f23d7407e1522e061ff5375e1d24d7a08d9a0cda30edba11dca14d6c07e2e28d9b0ddc514d4203d7509d890cdc314e2929f226b : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
      else
        if i < 224 then
          ((0xdf413d8304e8c2eed941e4120fafdadb009de111fa8c1df114d7103eba3bdb30add510d6e03dae0ad9307de313ee548e7730da90adce0fd7004e9034dcc0fd7905e2d21dc20ed6103d7205e4727dbf0e : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
        else
          if i < 256 then
            ((0xdf50ee7122d8101e3a18d9102e1a14dd40ae8a27d9903d9503dc007e3118de90ed7701e9c2bda405e371ae1315dc809dc609e3d1cde00ef2551e461ee441edef11e6325e4f21e4e21f9095e6426d6501 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
          else
            ((0xf1b3de120df4c4bdde07de708f4d4cdb102de508e4815e3f14dab02db803e6a1ce4d17de609d9601e7820dff0dee335e8f23e2312dd007e040ee000ef5556db604e0a10dd909e571ce1612f776ae1b13 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
  else
    if i < 448 then
      if i < 352 then
        if i < 320 then
          ((0xf0130eb620e0908eb120f333ced828dd703e3b0ee5d13df807f233aec224e931be7919e220cf8568dc902df207ecd28f7558e240de801bf0737e5815e8d1de260edd104e010aea623f7e6af1d3de0e0c : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
        else
          ((0xe8612ed11ee4c0be7f12f523bef426eef25efb29f122de3509edf23e7c13f132eedc23e9716ebb1deee27e6e12e8415e420cf4e3ee1107fa78bf6349e0c07e8b17e500fe1408e280adea04f1c34e8217 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
      else
        if i < 384 then
          ((0xfaa86eb714ee61cf9a63e620af1025e850ee1703e3205f1927fa273ec017e6b0cf1a28f1127df001e0d03e6d0de1804e0703ef322dec01e670de730fed01cefc26f3b33f142adfe03dfd03e4009eeb23 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
        else
          if i < 416 then
            ((0xef619e6506f1e20ed213e2001f4328ee016f4128e880aed314f8246f1f22f492beae10e7a0ae5506f6f39ec714f0d20e3e04e990df0e21ec414ea911e760be2b03f743de2703e6c0aea110ece17e3304 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
          else
            ((0xf9d53e6103ec80def514eaa0af8d46e9507ed40fe5e03ef214e5b03edb11e5903f0318f662ee3801f8e4ae5103ead0ce9f0ae5f04f0019ec30ff3422f3222f0a1be9109e8108edd14e3c02ea40cee115 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
    else
      if i < 512 then
        if i < 480 then
          ((0xeb807f3618fac66f782bee80df7228f5d22f4b1deda0cee20dfb496ea807f6125eb308f5721f6527f6a28f5020eca0bea507f311beed10f2018ebc0aecc0ce6002f883ef4620e7404ef112f803af1718 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
        else
          ((0xf3c14e9201fae61ef70bee709f4a17f842ee8701f3a15ef90cf060ef9c41f581bea003f6d22fb593efe0ef0f10f973df5f1feac05ede0aed609f0810fa04cec107f8936e8302e9e04e9403eff10f2f17 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
      else
        if i < 544 then
          ((0xf240cf9e3cf9630f6819f6017ec903ed704ec603eea06f671af6219f8f31f5916f6b1bf5415fa143f290ff3010f9233f050bf9534f4213f020bf5a18fa347fb168ef80ae9a01eaf03f5618eab03f3e14 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
        else
          if i < 576 then
            ((0xf9128f7d1cf811ff1807f9329f9b30fa63df7b1cf6c15fa43df380cf7618f370cf260af450ef8322f0407f210af942cf470ffa540f3f0efb373f5111ee404f390ef9933f5e15ee905f5c15ec502f8627 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)
          else
            ((0xf2806f4409f6e11f7312f8b1fefd03f7915f6410fb6ccf1505f2707f9829fa944f5b0ef7f1cf8c23f3d0af8720f0b05fb25afb050f9f33f480cf6913f2d09f7015 : ℕ) >>> (20 * (i % 32))) % (1 <<< 20)


private def testRow (i : ℕ) : Bool :=
  let k := row i % 256
  let j := row i >>> 8
  decide (0 < k ∧ k ≤ 218 ∧ j < 4023 ∧ 2 * getP k * getP (i + 603) - 1 = getCertVal j)

private def checkRows : ℕ → Bool
  | 0 => true
  | i + 1 => testRow i && checkRows i

set_option maxRecDepth 4096 in
private lemma allRows : checkRows 602 = true := by decide +kernel

private lemma testRow_of_lt {i m : ℕ} (h : checkRows m = true) (hi : i < m) :
    testRow i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checkRows, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
    · exact he.symm ▸ h.1
    · exact ih h.2 hl

theorem smallIndex (n : ℕ) (lo : 602 < n) (hi : n ≤ 1204) :
    ∃ k, 0 < k ∧ k ≤ 218 ∧ (2 * p k * p n - 1).Prime := by
  have h := testRow_of_lt (i := n - 603) allRows (by omega)
  unfold testRow at h
  dsimp only at h
  rw [decide_eq_true_eq, Nat.sub_add_cancel (show 603 ≤ n by omega)] at h
  obtain ⟨hk, hb, hc, heq⟩ := h
  refine ⟨_, hk, hb, ?_⟩
  rw [p_eq_getP _ (le_trans hb (by decide)), p_eq_getP n hi, heq]
  exact cert_prime _ hc

end PartitionMinus

theorem OMA.solution : OMA.R_oeis_a238393_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨k, hk, hb, hp⟩ := PartitionMinus.smallIndex n lo hi
  exact ⟨k, hk, by omega, hp⟩
