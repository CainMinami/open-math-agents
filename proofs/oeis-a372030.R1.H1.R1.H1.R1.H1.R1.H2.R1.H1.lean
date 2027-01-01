import OMAReductions.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a372030.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a372030.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @damred


open OMA.S_oeis_a372030

-- Verify both admissibility and minimality before using a proposed even term.
private def valid (l : List ℕ) (k m : ℕ) : Bool :=
  let t := m + l.getD k 0
  decide (0 < m) && !(l.contains m) && decide (0 < t) &&
    !(l.contains t) && (t != m)

private theorem choose_eq (l : List ℕ) (k m : ℕ) (yes : valid l k m = true)
    (no : (List.range m).all (fun i => !(valid l k i)) = true) :
    choose l (k+1) = m := by
  let S : Set ℕ := {i | 0 < i ∧ i ∉ l ∧ 0 < op i (l.getD k 0) ∧
    op i (l.getD k 0) ∉ l ∧ op i (l.getD k 0) ≠ i}
  have iffValid (i : ℕ) : valid l k i = true ↔ i ∈ S := by
    simp [valid, S, op, and_assoc]
  change sInf S = m
  have hm := (iffValid m).mp yes
  apply Nat.le_antisymm (Nat.sInf_le hm)
  apply Nat.le_of_not_gt
  intro lt
  have h := List.all_eq_true.mp no _ (List.mem_range.mpr lt)
  rw [(iffValid _).mpr (Nat.sInf_mem ⟨m, hm⟩)] at h
  contradiction

-- Twelve bits per term, starting at index zero for a(1).
private def val (i : ℕ) := ((0x38625b41b25938125445c25537c25340d25237725048124e37224d40124c36f24b4462493672453f924636524445b2433612413ec24035b23d42c23c35723a3e023835423946023734f2353d523234923141422e34422d3cc22c33e22842822733f22a3c022433a2263fd22233221f3b522132b21e42321b32621a3aa2193212163e321431b21239b2103192113f820f31520e39320c31020b3cd20a3092063872053062043f120030320237a1ff2fb1fc3b31f92f91fb3741f82f41f73c81f52ef1f636b1f32e91ef39e1ee2e41ed35c1eb2e01ea3bc1e72dc1e83521e52d71e43881e22d31e13451dc2d11e03951d92cc1de33c1d82c71da3701d72bc1d23311d12bb1d038e1ce2b41cc3231cb2b01ca3551c92aa1c63181c52a71c43621be2a11c130f1bf29c1bd33d1b92951b83011b72921b63531b228a1b42f71b12881af3251ae2821ad2ee1ab2811aa3381a927b1a72e21a52741a230e19f26f19e2d619d26b19b3271972651982ca19626619a2f319525a1932c119225818e2fd18d24f18a2b51892511882db1862471852a61832421812f117f23f18029d17e23b17d2c617a23617928e1752301762cd17422b17327d16c22516e2ad16b22016a27a16821c1672c516621716526d16321316229616120d15d26215c20915b29e15a2031572561561fe15427c1521fa15124a14f1f414e28c14b1f214d23e1491ec1482631471e31402341451df13f26413c1dd13e22313a1d613b2481381d413721d1361cd1332571311c81322151301c712e22f12b1c212d2071291bb1272331251b51241fd1221b31212181201ac11e1f011d1a811b22911a1a31181e61171a011620111519c1141db11319410d20810c19110b1cf10918b1081e91071871051c31031821021f110117b0ff1ba0fe17c0fd1d30f91780fa1b00f71710f61d50f416d0f31a60f21690f11bc0ee1640ed1990ea1600eb1c00e81580e618c0e41530e31a40e01500df1840dd14a0dc1a10d61460d91770d51430d718f0d413d0d216f0d11390d01900cd1340cc15e0c712f0ca1700c512c0c91550c21230c11720bf11f0be14c0bd1190ba1590b81110b71420b61120b515f0b210a0b11350b01060ae1440ac1000aa12a0a90fb0a61410a50f50a411c0a30ef0a012809f0e909b11009d0e709a1260960e50991040950de09410e0910db0920f808e0d308d10f08b0cf08a0ec0880c80870fc0860c60830e20820c00800f007c0bc07f0da07e0b907b0e107a0b40780ce0770af0750d80720a80700c40710a706e0cb06d0a206c0bb06b09e0690c30680970650ab0630930620b306108f05f0a105a08c05d0ad05908505809805608105509c05107904f08904e07304d09004c06f04a07d04906a04608404506404107604306004007403d05c03e06703c05703a06603805303905e03605003505b03204803105203004702f05402d04202c04b02a03b02604402503402403f02303302003701e02b01d02e01a02801b02901702201802701602101501f01001c01301900e01400d01200a01100c00f00900b007008005006004003002001 : ℕ) >>> (12*i)) % 4096
private def pick (k : ℕ) := val (2*k+1)
private def seen : ℕ → ℕ
  | 0 => 2^1
  | k+1 => seen k ||| 2^(pick k) ||| 2^(pick k + val k)

private def excluded (k : ℕ) := seen k ||| (seen k >>> val k) ||| 2^0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem minimal : (List.range 374).all (fun k =>
    decide (0 < pick k ∧ 0 < val k ∧ (seen k).testBit (pick k) = false ∧
      (seen k).testBit (pick k + val k) = false ∧
      excluded k % 2^(pick k) = 2^(pick k)-1 ∧
      val (2*k+2) = pick k + val k)) = true := by
  decide +kernel

private theorem agrees (k : ℕ) (h : k ≤ 374) :
    (terms k).length = 2*k+1 ∧
    (∀ i, i < 2*k+1 → (terms k).getD i 0 = val i) ∧
    ∀ i, (seen k).testBit i = true ↔ i ∈ terms k := by
  induction k with
  | zero =>
    rw [terms]
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      decide +kernel
    · intro i
      rw [seen, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton, eq_comm]
  | succ k ih =>
    obtain ⟨len, get, bits⟩ := ih (by omega)
    have e := List.all_eq_true.mp minimal k (List.mem_range.mpr h)
    simp only [decide_eq_true_eq] at e
    obtain ⟨pos, pv, free, partner, block, next⟩ := e
    have g := get k (by omega)
    have yes : valid (terms k) k (pick k) = true := by
      have ha : pick k ∉ terms k := by rw [← bits, free]; decide
      have hb : pick k + val k ∉ terms k := by rw [← bits, partner]; decide
      unfold valid
      rw [g]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        bne_iff_ne, ← Bool.not_eq_true, List.contains_iff_mem]
      exact ⟨⟨⟨⟨pos, ha⟩, by omega⟩, hb⟩, by omega⟩
    have no : (List.range (pick k)).all (fun i => !(valid (terms k) k i)) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      have lt := List.mem_range.mp hi
      have eq := congrArg (fun x : ℕ => x.testBit i) block
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, lt,
        decide_true, Bool.true_and, excluded, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_shiftRight, bits, Nat.testBit_two_pow, decide_eq_true_eq] at eq
      unfold valid
      rw [g]
      rcases eq with (ha | hb) | hc
      · simp [ha]
      · rw [Nat.add_comm] at hb
        simp [hb]
      · subst i; simp
    rw [terms, choose_eq _ _ _ yes no, g]
    refine ⟨by simp [len]; omega, ?_, ?_⟩
    · intro i hi
      rw [List.getD_eq_getElem?_getD]
      by_cases small : i < (terms k).length
      · rw [List.getElem?_append_left small]
        exact get i (by omega)
      rw [List.getElem?_append_right (by omega), len]
      have : i = 2*k+1 ∨ i = 2*k+2 := by omega
      rcases this with rfl | rfl
      · rw [Nat.sub_self]; rfl
      · rw [show 2*k+2-(2*k+1) = 1 by omega, next]; rfl
    · intro i
      rw [seen]
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq, bits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      simp only [op, or_assoc, eq_comm]

private def indexOf (v : ℕ) := ([125, 107, 188, 192, 196, 103, 194, 129, 198, 200, 115, 133, 202, 204, 206, 208, 137, 141, 210, 212, 123, 214, 111, 216, 145, 218, 220, 222, 119, 149, 224, 226, 228, 230, 153, 232, 131, 157, 234, 236, 238, 161, 240, 242, 127, 139, 246, 165, 250, 169, 244, 248, 135, 252, 254, 147, 173, 256, 258, 260, 177, 262, 266, 270, 264, 143, 268, 155, 181, 272, 274, 185, 276, 278, 151, 163, 280, 282, 189, 284, 193, 286, 197, 290, 288, 171, 292, 294, 201, 159, 296, 298, 300, 302, 205, 304, 306, 179, 310, 308, 209, 167, 312, 314, 316, 213, 318, 320, 322, 187, 324, 217, 326, 328, 330, 221, 332, 334, 336, 183, 175, 195, 229, 225, 338, 340, 342, 344, 346, 348, 233, 350, 352, 203, 354, 356, 237, 358, 360, 362, 241, 364, 366, 191, 368, 199, 370, 211, 374, 245] : List ℕ).getD (v-151) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem occurs : (List.range' 151 150).all (fun v =>
    let n := indexOf v
    decide (0 < n ∧ n ≤ 374 ∧ val (n-1) = v)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro v lo hi _ _ missing
  have hv : v ∈ List.range' 151 150 :=
    List.mem_range'.mpr ⟨v-151, by omega, by omega⟩
  have e := List.all_eq_true.mp occurs v hv
  simp only [decide_eq_true_eq] at e
  apply False.elim
  apply missing (indexOf v) e.1
  rw [a, (agrees _ e.2.1).2.1 _ (by omega)]
  exact e.2.2
