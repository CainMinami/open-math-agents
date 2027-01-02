import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

open OMA.S_arxiv_2607_23004

private def leafG : List (ℕ × ℕ × ℕ) :=
    [(127,73,85),(254,146,170),(508,292,340),(1016,584,680),(2032,1168,1360),
    (2047,1057,1365),(4064,2336,2720),(4094,2114,2730),(5461,4161,4369),(8128,4672,5440),
    (8188,4228,5460)]

private def leafB : List ℕ := 0 :: (List.range 13).flatMap (fun j => (List.range j).map fun i => 2^j + 2^i)

private def leafN : List ℕ :=
    [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,7,14,21,28,42,56,84,112,168,224,273,336,448,
    546,672,896,1092,1344,1792,2184,2688,3584,4368,5376,7168,15,30,60,120,240,480,585,
    960,1170,1920,2340,3840,4680,7680,63,126,252,504,1008,2016,4032,8064,255,510,1020,
    2040,4080,8160,4095,8190]

private def leafF : List ℕ := [31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936]

private def leafM : List ℕ := leafB ++ leafN ++ leafG.flatMap (fun r => [r.1,r.2.1,r.2.2]) ++ leafF ++
    [511,1022,2044,4088,8176,1023,2046,4092,8184,8191]

private def leafEnc (S : Finset ℕ) : ℕ := Finset.equivBitIndices.symm S / 2

private theorem leafEnc_bit (S : Finset ℕ) (i : ℕ) :
    (leafEnc S).testBit i = true ↔ i + 1 ∈ S := by
  rw [leafEnc, Nat.testBit_div_two, ← Nat.mem_bitIndices, ← List.mem_toFinset]
  change i + 1 ∈ Finset.equivBitIndices (Finset.equivBitIndices.symm S) ↔ _
  rw [Equiv.apply_symm_apply]

-- A table is a natural number with one bit for each member of a list.
private def leafTable (xs : List ℕ) : ℕ :=
  xs.foldr (fun x t => (1 <<< x) ||| t) 0

private theorem leafTable_bit (xs : List ℕ) (s : ℕ) :
    (leafTable xs).testBit s = true ↔ s ∈ xs := by
  induction xs with
  | nil => simp [leafTable]
  | cons x xs ih =>
    change ((1 <<< x : ℕ) ||| leafTable xs).testBit s = true ↔ s ∈ x :: xs
    rw [Nat.testBit_or, Bool.or_eq_true_iff, ih, List.mem_cons, Nat.shiftLeft_eq,
      one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := x)]

private def leafAP (a d k : ℕ) : ℕ :=
  leafTable ((List.range k).map fun i => a + i * d - 1)

private theorem leafEnc_ap (a d k : ℕ) (ha : 0 < a) :
    leafEnc ((Finset.range k).image fun i => a + i * d) = leafAP a d k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, leafEnc_bit, leafAP, leafTable_bit, Finset.mem_image, List.mem_map]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), by omega⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, Finset.mem_range.mpr (List.mem_range.mp hi), by omega⟩

private def leafAPCheck (a d n : ℕ) : Bool :=
  if 0 < a ∧ 0 < d ∧ a + n * d ≤ 13 then
    let x := leafAP a d (n + 1)
    (leafTable leafM).testBit x && decide (x ≠ 0)
  else true

private theorem leafAPCert :
    ((List.range 14).all fun a => (List.range 14).all fun d =>
      (List.range 13).all (leafAPCheck a d)) = true := by
  decide +kernel

private theorem leafAP_small (a d n : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hd' : d ≤ 13) (hl : a + n * d ≤ 13) :
    leafAP a d (n + 1) ∈ leafM ∧ leafAP a d (n + 1) ≠ 0 := by
  have hn := Nat.le_mul_of_pos_right n hd
  have h := List.all_eq_true.mp leafAPCert a (List.mem_range.mpr (by omega))
  have h' := List.all_eq_true.mp h d (List.mem_range.mpr (by omega))
  have h'' := List.all_eq_true.mp h' n (List.mem_range.mpr (by omega))
  have hc : 0 < a ∧ 0 < d ∧ a + n * d ≤ 13 := ⟨ha, hd, hl⟩
  rw [leafAPCheck, if_pos hc] at h''
  exact ⟨(leafTable_bit _ _).mp (Bool.and_eq_true_iff.mp h'').1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp h'').2⟩

private theorem leafEnumerated (S : Finset ℕ) (hs : S ⊆ Finset.Icc 1 13) (hp : IsAP S) :
    leafEnc S ∈ leafM ∧ leafEnc S ≠ 0 := by
  obtain ⟨a, d, k, hk, hd, rfl⟩ := hp
  cases k with
  | zero => omega
  | succ n =>
    have bound (i : ℕ) (hi : i < n + 1) : 1 ≤ a + i * d ∧ a + i * d ≤ 13 :=
      Finset.mem_Icc.mp (hs (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
    have ha : 0 < a :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using (bound 0 (Nat.succ_pos n)).1)
    have hl := (bound n (Nat.lt_succ_self n)).2
    rw [leafEnc_ap a d _ ha]
    by_cases h : n = 0
    · subst n
      have he : leafAP a d 1 = leafAP a 1 1 := by simp [leafAP]
      rw [he]
      exact leafAP_small a 1 0 ha (by decide) (by decide) (by simpa using hl)
    · have hnd := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero h)
      exact leafAP_small a d n ha hd (by omega) hl

-- Check meets in short batches. The decomposition itself is checked as a list equality.
private def leafRow (p : ℕ) : Bool :=
  leafM.all fun q => (leafTable leafM).testBit (p &&& q)

private def leafBatch (i : ℕ) : List ℕ := (leafM.drop (16 * i)).take 16

private theorem leafBatches : (List.range 13).flatMap leafBatch = leafM := by
  decide +kernel

private theorem leafBatch0 : (leafBatch 0).all leafRow = true := by decide +kernel
private theorem leafBatch1 : (leafBatch 1).all leafRow = true := by decide +kernel
private theorem leafBatch2 : (leafBatch 2).all leafRow = true := by decide +kernel
private theorem leafBatch3 : (leafBatch 3).all leafRow = true := by decide +kernel
private theorem leafBatch4 : (leafBatch 4).all leafRow = true := by decide +kernel
private theorem leafBatch5 : (leafBatch 5).all leafRow = true := by decide +kernel
private theorem leafBatch6 : (leafBatch 6).all leafRow = true := by decide +kernel
private theorem leafBatch7 : (leafBatch 7).all leafRow = true := by decide +kernel
private theorem leafBatch8 : (leafBatch 8).all leafRow = true := by decide +kernel
private theorem leafBatch9 : (leafBatch 9).all leafRow = true := by decide +kernel
private theorem leafBatch10 : (leafBatch 10).all leafRow = true := by decide +kernel
private theorem leafBatch11 : (leafBatch 11).all leafRow = true := by decide +kernel
private theorem leafBatch12 : (leafBatch 12).all leafRow = true := by decide +kernel

private theorem leafMeet (p : ℕ) (hp : p ∈ leafM) (q : ℕ) (hq : q ∈ leafM) :
    p &&& q ∈ leafM := by
  rw [← leafBatches] at hp
  obtain ⟨i, hi, hp'⟩ := List.mem_flatMap.mp hp
  have rows : (leafBatch i).all leafRow = true := by
    have hi' := List.mem_range.mp hi
    interval_cases i
    · exact leafBatch0
    · exact leafBatch1
    · exact leafBatch2
    · exact leafBatch3
    · exact leafBatch4
    · exact leafBatch5
    · exact leafBatch6
    · exact leafBatch7
    · exact leafBatch8
    · exact leafBatch9
    · exact leafBatch10
    · exact leafBatch11
    · exact leafBatch12
  have hr := List.all_eq_true.mp rows p hp'
  unfold leafRow at hr
  exact (leafTable_bit _ _).mp (List.all_eq_true.mp hr q hq)

-- Bit s of the nth table for q tests containment on the low n coordinates.
-- The upper half repeats the previous table. The lower half is suppressed
-- when q requires the new coordinate.
private def leafCube (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let x := leafCube q n
    (x <<< (2 ^ n)) ||| (if q.testBit n then 0 else x)

private def leafFits (q s n : ℕ) : Prop :=
  ∀ i < n, q.testBit i = true → s.testBit i = true

private theorem leafFits_succ (q s n : ℕ) :
    leafFits q s (n + 1) ↔ leafFits q s n ∧ (q.testBit n = true → s.testBit n = true) := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · rintro ⟨h, hn⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact h i hlt
    · exact hn

private theorem leafCube_bit (q n s : ℕ) :
    (leafCube q n).testBit s = true ↔ s < 2 ^ n ∧ leafFits q s n := by
  induction n generalizing s with
  | zero =>
    rw [leafCube, Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp [leafFits]
  | succ n ih =>
    change (((leafCube q n) <<< (2 ^ n)) |||
      (if q.testBit n then 0 else leafCube q n)).testBit s = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true_iff, Bool.and_eq_true_iff,
      decide_eq_true_eq, leafFits_succ]
    by_cases low : s < 2 ^ n
    · have hs : s < 2 ^ (n + 1) := by rw [pow_succ]; omega
      have hn : ¬s ≥ 2 ^ n := Nat.not_le.mpr low
      have hb := Nat.testBit_lt_two_pow low
      rw [or_iff_right (not_and_of_not_left _ hn), and_iff_right hs, hb]
      cases q.testBit n
      · rw [if_neg (by decide : ¬false = true), ih, and_iff_right low]
        simp
      · simp
    · have ge : 2 ^ n ≤ s := Nat.le_of_not_lt low
      have off : (leafCube q n).testBit s = false :=
        Bool.eq_false_iff.mpr fun h => low ((ih s).mp h).1
      have off' : (if q.testBit n then 0 else leafCube q n).testBit s = false := by
        split
        · exact Nat.zero_testBit s
        · exact off
      rw [off', ih, and_iff_right ge, or_iff_left (by decide : ¬false = true)]
      have bound : s - 2 ^ n < 2 ^ n ↔ s < 2 ^ (n + 1) := by rw [pow_succ]; omega
      rw [bound]
      refine and_congr_right fun hs => ?_
      have hb := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge hs
      rw [and_iff_left (fun _ : q.testBit n = true => hb)]
      have same (i : ℕ) (hi : i < n) : (s - 2 ^ n).testBit i = s.testBit i := by
        have h := Nat.testBit_two_pow_add_gt hi (s - 2 ^ n)
        rw [Nat.add_sub_of_le ge] at h
        exact h.symm
      exact ⟨fun h i hi hq => (same i hi).symm.trans (h i hi hq),
        fun h i hi hq => (same i hi).trans (h i hi hq)⟩

private theorem leafColumn (q s : ℕ) (hq : q < 8192) (hs : s < 8192) :
    (leafCube q 13).testBit s = true ↔ q &&& s = q := by
  rw [leafCube_bit, and_iff_right (show s < 2 ^ 13 from hs)]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Bool.eq_iff_iff, Bool.and_eq_true_iff]
    refine ⟨And.left, fun hi => ⟨hi, h i ?_ hi⟩⟩
    by_contra! hn
    have hle := Nat.ge_two_pow_of_testBit hi
    exact (Nat.not_le_of_lt hq) ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hle)
  · intro h i _ hi
    have he := congrArg (fun x : ℕ => x.testBit i) h
    change (q &&& s).testBit i = q.testBit i at he
    rw [Nat.testBit_and, hi] at he
    exact (Bool.and_eq_true_iff.mp he).2

-- A list of bit planes represents 8192 counters in parallel, low plane first.
private def leafDigit (b : Bool) : ℤ := if b then 1 else 0

private def leafValue (s : ℕ) : List ℕ → ℤ
  | [] => 0
  | x :: xs => leafDigit (x.testBit s) + 2 * leafValue s xs

private def leafUnion : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ||| leafUnion xs

private theorem leafValue_spec (s : ℕ) (xs : List ℕ) :
    0 ≤ leafValue s xs ∧ (leafValue s xs = 0 ↔ (leafUnion xs).testBit s = false) := by
  induction xs with
  | nil => simp [leafValue, leafUnion]
  | cons x xs ih =>
    rw [leafValue, leafUnion, Nat.testBit_or, Bool.or_eq_false_iff, ← ih.2]
    have hn := ih.1
    cases x.testBit s
    · change 0 ≤ (0 : ℤ) + 2 * leafValue s xs ∧
        (0 + 2 * leafValue s xs = 0 ↔ false = false ∧ leafValue s xs = 0)
      rw [and_iff_right (rfl : false = false)]
      omega
    · change 0 ≤ (1 : ℤ) + 2 * leafValue s xs ∧
        (1 + 2 * leafValue s xs = 0 ↔ true = false ∧ leafValue s xs = 0)
      exact ⟨by omega, iff_of_false (by omega) fun h => (by decide : true ≠ false) h.1⟩

private def leafBump (x : ℕ) : List ℕ → List ℕ
  | [] => if x = 0 then [] else [x]
  | y :: ys => (x ^^^ y) :: leafBump (x &&& y) ys

private theorem leafCarry (a b : Bool) :
    leafDigit (a ^^ b) + 2 * leafDigit (a && b) = leafDigit a + leafDigit b := by
  cases a <;> cases b <;> decide

private theorem leafBump_value (s x : ℕ) (ys : List ℕ) :
    leafValue s (leafBump x ys) = leafDigit (x.testBit s) + leafValue s ys := by
  induction ys generalizing x with
  | nil =>
    by_cases h : x = 0
    · subst x
      simp [leafBump, leafValue, leafDigit]
    · simp [leafBump, h, leafValue]
  | cons y ys ih =>
    rw [leafBump, leafValue, ih, Nat.testBit_xor, Nat.testBit_and, leafValue]
    have h := leafCarry (x.testBit s) (y.testBit s)
    omega

private def leafTally (qs init : List ℕ) : List ℕ :=
  qs.foldr (fun q xs => leafBump (leafCube q 13) xs) init

private def leafIndicator (s q : ℕ) : ℤ := if q &&& s = q then 1 else 0

private theorem leafTally_value (s : ℕ) (hs : s < 8192) (qs init : List ℕ)
    (hqs : ∀ q ∈ qs, q < 8192) :
    leafValue s (leafTally qs init) = (qs.map (leafIndicator s)).sum + leafValue s init := by
  induction qs with
  | nil => simp [leafTally]
  | cons q qs ih =>
    have hq := hqs q List.mem_cons_self
    have ht : ∀ t ∈ qs, t < 8192 := fun t h => hqs t (List.mem_cons_of_mem _ h)
    have he : leafDigit ((leafCube q 13).testBit s) = leafIndicator s q := by
      unfold leafDigit leafIndicator
      exact ite_congr (propext (leafColumn q s hq hs)) (fun _ => rfl) (fun _ => rfl)
    change leafValue s (leafBump (leafCube q 13) (leafTally qs init)) = _
    rw [leafBump_value, he, ih ht, List.map_cons, List.sum_cons, add_assoc]

private def leafPos : List ℕ := leafB ++ leafG.map (fun r => r.1)

private def leafNeg : List ℕ := leafN ++ leafG.flatMap (fun r => [r.2.1, r.2.2])

private def leafD (s : ℕ) : ℤ :=
  let a := leafIndicator s
  (leafB.map a).sum + (leafG.map fun r => a r.1 - a r.2.1 - a r.2.2).sum - (leafN.map a).sum

private theorem leafGroups (a : ℕ → ℤ) (gs : List (ℕ × ℕ × ℕ)) :
    (gs.map fun r => a r.1 - a r.2.1 - a r.2.2).sum =
    ((gs.map fun r => r.1).map a).sum -
    ((gs.flatMap fun r => [r.2.1, r.2.2]).map a).sum := by
  induction gs with
  | nil => simp
  | cons r gs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.cons_append,
      List.nil_append, ih]
    omega

private theorem leafRegroup (s : ℕ) :
    leafD s = (leafPos.map (leafIndicator s)).sum - (leafNeg.map (leafIndicator s)).sum := by
  simp only [leafD, leafPos, leafNeg, leafGroups, List.map_append, List.sum_append_int]
  abel

-- Bits 0 through 4 of the proposed nonnegative remainder. Its value and
-- support are independently certified below.
private def leafSlack : List ℕ :=
  [ 0x298e4fe8e68270e6dc81bfedec7d80ee4017d6717f1be97f4518267b8a1be68a40e72971801b167045e7268b751b1987268eb0e819828fe9dc7ebf1d137d7fec13d275b4dfe1b67fb92725b48aeb19814a4723dd46782feaef4273dd13728019854b132246872f192041bcd2138d80e7d321babbdf1eb68389db154475ebe68026828cd2b3241979dc7273d7b9db198d8c2b1547e6727f1c892415bd13728015b0e415bb254d7fef4514eab120bd80e41a4273de701b198a10428cdb8a14197cecdeb68175b8201f462b167120b27f1d79841f1420ee4676dc81bfe475e419798ab7d0171c2eb979df4d8f17b9d4e67b101286724978df1fba18d97d137d7fe14328254d43282abc7ae4e67b7ae4e984e5428cd4d541bcd6d37e4fed1372801cdabe4cdbda4eb3d5ec8d70121c7d8f1d732b1abdb3d8da40bae8267b8a141976b97720e17a4bec2620b143d21c7270ebef127978ec227a4379241a4b8a1be68c20e149781cd28abfb6d8d5bb7aeb1672797bef118abb1cd510b273dd137d7fe9b3d4e677168e43237a172a412f4270e8d681b01db3d7d54ae0bd83d475e419732abd70117f18da4aec7ebc2849db167e4fe7d98bda414c2376d415bd137d7fe6467be3d4d0127a46dfbd7017b62b1677dcd145b18ab413df4ae7d672ec8d7fec2f1d8a4d467b1cdf49d4e67ed0b270eeba48d3d81cdd75492371bfe475ebe6804ae2832b85eebc2a1fb7d67ed0b416822c7415b2ec87d54c892140e7b9dd7fe973dbe5bd4cd825462c7eb0e2e37d7014e5428cd425b14c2f4517d98475ebe68080b14977b37d754c85eeb3d849dd701d29d4efeeda141c29237b154120b4197ab987d01e85b413df49d82abb85ebe9741f1d8977ecdd7ab510b273dd137d7fe640ee401b2ab72a4ae0bbe5bb7aed701b1ab7297e8f11bcdf451d732120b419797c2726881671b326d3728327492416882671b01db3d725b376d415bd137d7fe57abd8a471c24e323851d7fe21c7be9741f17d322b98275baef472687b9dd7feab67b132bdf1d85bfb6d4197e2fb28fe8dc2eb5be7abb13292371bfe475ebe6822044e981dfbb1980b9d28fe8462d7fe776deb0e8b9227f1ae0b8d68edf4be680167d7fe8e9727f1c7aeb198475e419714f18d97e7014e679dc7ebf1d137d7fea2a141c2216d72f151c78d5bedf4419778c81b54b704e4980b51d7cd7b9dd7fef1c2d8a44dfe1b679df4143d2ec8d7fe1b547dcddb978d0e389db154475ebe6802a47d54170e28fefb92143d2138be681bfe273db254be976d37b1ab7b9dd7fe01981bcddb3dbe97c85e72a41dfbd7fed8c2be5b7e6728fe5efbd732475ebe6802fe720ed46714685e374e67b751d7fe145bd7678ec27dfec86deb0eedf4be680ec2eb68e7ab7dfe6dfb28fe8b92be682898b1febd0e1468045e72682ec82801,
    0x2e403b982d2fcb6806ff8a67280746683d630088e16342e8783328774c63e88027fbce17700ab388dda49b8022aae6ef92df9af12c4faa015507cfffd937d7fe209ff7636f51ec88b04da7633f5119102d3d0d30228d7d012d6df7cf739d0000cc0b7f32941cf2f06b04df0035fcd0016f928aaad0506ae970408001c8018116d12f33aaf99203e86908919af3bf1910eaad7f54077dad00b0b26a508c62ffff8304fca02df482fed255a8ffd800d001a0a4610c3da0d5894afb33338f5f3f7e2eafc08f2da58200bbd2257872aa080fe215c0f038f491116f5ad0f162ab3f7ecc5f330090616a81690b1c0f3083c11eefa09911c1211996b05fb37e4f5ebe68e19d8267dd9d4ecc7bae648888ae57efc89daa00f69db9009f9dc4fe739d0000dca06eff2f54593027cc1b00cac42f0f1292d5aa2990d5a14051b1118f5f3f7e0a1df232ddf14d0da155d4309f91080187395d4d88085d5e2d18c0a1da0a81162ea17eb2109ca5a583ec4c05b46d8f1ecd122ba5d5052596b05591564f5ebe68956fce77097aa2cdb45f6bf4725e0801458575007cc555011eaae30362ab3f7eeea0b1ff2d50d5a187c4f3c14b838f1efe5e99898501d494b413f3364f5ebe680e8d81cfc505a2a1a35a140f9a4b8f1eca05810580509556ee0bc31ecb3cbe682eafb6a11141259688830d1ea3969e680501195645361468315eb6685e68e880285433982f0b03a879009988c50fa9803da7c050f25000ab4f4d2b01f3bfd7fe07f9bda04b397d54373403f13bfbd700a1f466cc92f07ec1b400cc89c8018116d350d4189054d75483fe3f30448c28ff12e03e0ecf0fc0c1029270f18d553f7e238333005c3cc003878c4e55bccd817eaf50498191634196b05591564f5ebe68970bf7aad2a002fb8700e75077aed700e0af3ed43a508a3344f014f18d553f7e07c4fdb31fe4750135fb00fe3481c01621e446331aa36b36b413f3364f5ebe687baf1c0b6f9ece01b3f0ebf16091817ea05f3cf13ad99136ee5131e665d6be68231bb3011c63493683130c7ea19696682361593601361668315eb6685e68e8800e543110d050b310738ccc01bb11d7fe3d7095fe761d5df01eaa4ce960a18116dce44efe1e74a20f4862b38904cd3f7e1150e68132af6b1e3c9159964f5ebe6871f0c00d30bcf2f0836e4c05ac6d3f7e3af57af17d0e61861aa5419665d6be68d361b6a15c9d851e0f6d4d56ad5abe6815516996152e166819d616685e68e8802e54cc54d2a155fe7c7ee7fc60a98116eaae6e0388512b7e5ca1439665d6be68dc8346cc1aa32b7e4fcdf2924396be68d961e7363bbe3c687d9672685e68e8802eaec1feeebe811682a10d1ee196be68e1aa411ebbc49668d9b65668f6c8e880229ea6160136966890965a68d6e8e8800626166846c8e8802268a88008000000,
    0x8669686c9b66a165269491e966ec116c6459669c5ba6b9699a5961e964a6996f296588199962569709249699e6961961b961c693669c396bc915996475ebe6806d99ee57699966919969ee596698779c6f99659c43669963649619665d66996d59696a41d6a6499569249696395b99676241cc3e699837e6669e996a9961668d949696932249569549643799a298779f33696c2344939691924d639164b69962992a5693662eb9782c3a5964669b996f6327965c9c9161e56696996e996966808c9566936c91469e664631964c3699604d95699cc37e9968993b9668b3c96682a696969e6898316ab69b5969916566809c9e19609361ee8199616685668e8800626eb1e19266b965638d26916c7c1960cd93c693b26d2961629529765d669962a36786936626d59525a496956ad6996e424e9c3cdd916365669e996e9969668f326645b19c66996f6694259e9166996bb026996b3cc9668c9d3a936133c166808c968dbe615c9362985a5961d7a166809dbc336193636e8199616685668e88066b6a71ecdb3cb96e269299d6497699609c9696933369696e8c3a9968b3c9668f7c91696c99916362dad5656a9161668f7971e1eb636e8e81d9656685668e880f736e9960936cb360993bd96137c1668f336e996b3cc1668f73c5668fcc0e880f7361736197636e8d5165a68f6e8e880f6361e68f6c8e880e668e880a88000000a629686c9966a96ab69b49653666896c6c15639c49969965669699665d6be682d6be569566b693dad6da6966996be96f66278a5e4999756e269a51ea9961668d9994279e69d413dd668695952e56996143968970936a956e4db9966e996966809e96969aa95a9962de5a796155a16680999a116197656e8199616685668e88022965296e4c96b962d6952c661c7be9606c968bdcc99e396a299bd66e9969668d2ad5a96e98d969650965a689d165668098da79613367c681d9656685668e880a636b5968917a7961999566689161668f966956633ee1668f766668876e8e880f696169615765e68d6965a68f6e8e880f6765e68f6c8e880e668e880a8800000086296861966da86a9e5a596e996be6839b9e9973b269666e8c3a57e89361668d58da797e89dcb966587161ead5a9668199907163b367c6815165ee85668e88006c6a99639ca9b662987a596057a9668c3c69366c6c876e8133656e876e8e8802676173655ea1668da7a5a68faa0e880e6667ee8e6c8e880eee8e880a880000008625ac21b3696685597526a893e1668f3378796b3663c68553656e876e8e8802a16585a13363c689a5aa8e856e8e8802e76f868ccc8c080aae8a880a880000008c85668f7c81668d7365a68f6e8e88006cc56684c08e8802ec8a8800800000008e8f868f6c8e8802ae8a0802800000008c8e880080000000880000000000000,
    0x88e8e8fec87c68577e5e6817785668f776177ef6cc7ce811361768177c7ee8f7175f161117367e55175e7e177e76e813171f7e377efce815165ee85668e880f7ee177677ee177e11171776177e166ef7ce176ef7c87ee8377e76e876e87ee8d5171737157f77ee57175e7e76eaeee877371ffcf7eefc80777efee8fee8e8802e7e7e7e3337167e5517566e133e166ef3371757377e3e7e1137576e177c7ee8fe17fa7e3777fce8d756fae8577eeee8f7377e7afefee8e0577e7ee8fee8e880fffe577e37fe177ef777766e77fc7ee8f7ee57eeffc8fee8feecee88fcc0e880ff7e7e7ef7fefce8fe7eeae8eee8a880fefefee8fec8e000eee8e880a880000008c8fc68eec87ce8573f577e17f856e8ffee3f7eccc8ece8173e57e876e87ee8ff377f7e37777e6e575f5e7e57fa7ee8f737fefcfeeee8c8577efee8fee8e8800cc8776cee087ee8f77e576efee87ee84ccc7ee84c00e880feecfec8ecc0e880fffe7fecf7eafec8fefafae8ea80e880feecfcc8eec8c800eee8e880a880000008c8f868feccfce8f77e7eea77e87ee8fefe7e7eccc8e8e8fffcfee8fcc0e88008fee8e8feeee8c8fafaa8a8fee8e88008e8e0e048c80000eae8a880a880000008c8fee8fec8fcc8feeceae8ec80e8800cc8fee84c00e88008c0a8800000000008c8e8c8ee88c8002ae8a0800800000008c8e0800800000008800000000000000088e8e8fee87ce8fe7eeae856787ee8f7f6576ef7ee7ee8577e7ee876e8e880fa7efa7e577e7e6afa7af8e87ee8e8e8f7777ffaf7eee8a8f77efae0fee8e8802eee576ef7ea566ad77f7e6e57fa7ee8e7ce7fe8fec8fea8f7ecee88fee8e880fefe7e7effeafee8fafaf8e8eaa0e880feeefee8ee88a800eee8e880a880000008e8a8e8f7fe7ce8fa7ea8a876f8e8e8f7fe7feaffeefce8f7eeea88fee8e88028faa0e8fefae8e8aae8a080eae8a880fefaf8e8ecc88080eae8a880a880000008c8eae8fee8f8e8eeeea888fee8e8800e88ea88cc00e880088888008800000008e8e8e8ea88a08028e8a080080000000888a0800800000008800000000000000088e8e8ee88ece8fefafae8fee8e880cecefee8ccc8e888fffcfa80fec8e8802afaf8e8ffeafce8baf8e8e0faa0e880eeeef8e8ccc88080eae8a000a88000000808fee8ce00ec88fef8fae8fa80e8800c08ec8808008800ecc8a800880000000888e8c8aa00e8802080a08000000000088880000800000000000000000000000088a0a8ecc8e880aae8a880fec0e8800cc8f8e84c88c080aac8a8008800000000e8a0a0ecc8c08020a00000a8000000008800800000000000000000000000000000a8800800e88028c8a080080000000800a8800000000000000000000000000000008008000000000000000000000000000000000000000000000000000000,
    0x8080a880a080e880a8800888e88008008000eec8e880e880800008e8a0e8eee8c880aae8a080e8808800ece8e080c8800000eae8a000a88000000800e8888800e880eee8e888e880e8800800e88008008000c8808800880080002ae8e8c8ea808800a8e8a0808800000088c8e00008000000888000000000000000808080ccc8e880aae8a880ecc0e8800cc8e8a8c880c080eec8a880e880800000e80080c888000028a80000a880000008c8808000000000a8808000000000000000a880c800e88008888880880080000800a80000000000000000000000000000808080080000000080000000000000000000000000000000000000000000000000008000008000a8c0a880e800a8000000c08000000000e8c0a8008800800000c88080c8888080a8a0a080a800800008c8000000000000a88000000000000000008880000080000880a880000080000000800000000000000000000000000000008000080000000000000000000000000000000000000000000000000000000000008000000000088080008800800000008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000800000a88080000808a88008008000a88080008800000000800080a88080800080000080000000088880000800000008800000000000000000a8800800a88028808080a8008000080080000000000008000000000000000000808000000000000000000000000000000000000000000000000000000000000000000800800000800000880000000800800000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ]

private theorem leafBalance : leafTally leafPos [] = leafTally leafNeg leafSlack := by
  decide +kernel

private theorem leafSupport :
    leafUnion leafSlack = (((1 <<< 8192) - 1) ^^^ leafTable leafM) ||| 1 := by
  decide +kernel

private theorem leafComplement (a b : Bool) :
    ((true ^^ a) || b) = false ↔ a = true ∧ ¬b = true := by
  cases a <;> cases b <;> decide

private theorem leafZeros (n s : ℕ) (hs : s < n) :
    ((((1 <<< n : ℕ) - 1) ^^^ leafTable leafM) ||| 1).testBit s = false ↔ s ∈ leafM ∧ s ≠ 0 := by
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, decide_eq_true hs, leafComplement, leafTable_bit,
    Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem leafPositiveBounds : ∀ q ∈ leafPos, q < 8192 := by
  have h : (leafPos.all fun q => decide (q < 8192)) = true := by decide +kernel
  exact fun q hq => of_decide_eq_true (List.all_eq_true.mp h q hq)

private theorem leafNegativeBounds : ∀ q ∈ leafNeg, q < 8192 := by
  have h : (leafNeg.all fun q => decide (q < 8192)) = true := by decide +kernel
  exact fun q hq => of_decide_eq_true (List.all_eq_true.mp h q hq)

private theorem leafDiagonal (s : ℕ) (hs : s < 8192) :
    0 ≤ leafD s ∧ (leafD s = 0 ↔ s ∈ leafM ∧ s ≠ 0) := by
  have h := congrArg (leafValue s) leafBalance
  rw [leafTally_value s hs _ _ leafPositiveBounds, leafValue, add_zero,
    leafTally_value s hs _ _ leafNegativeBounds] at h
  have he : leafD s = leafValue s leafSlack := by
    rw [leafRegroup, h, add_comm, add_sub_cancel_right]
  rw [he]
  have hv := leafValue_spec s leafSlack
  rw [leafSupport, leafZeros 8192 s hs] at hv
  exact hv

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1.H1 := by
  exact ⟨leafEnumerated, leafMeet, leafDiagonal⟩
