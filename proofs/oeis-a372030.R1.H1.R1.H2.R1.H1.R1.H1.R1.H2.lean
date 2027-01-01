import OMAReductions.R_oeis_a372030_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a372030.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a372030.R1.H1.R1.H2.R1.H1.R1.H1.R1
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
private def val (i : ℕ) := ((0x1c81322151301c712e22f12b1c212d2071291bb1272331251b51241fd1221b31212181201ac11e1f011d1a811b22911a1a31181e61171a011620111519c1141db11319410d20810c19110b1cf10918b1081e91071871051c31031821021f110117b0ff1ba0fe17c0fd1d30f91780fa1b00f71710f61d50f416d0f31a60f21690f11bc0ee1640ed1990ea1600eb1c00e81580e618c0e41530e31a40e01500df1840dd14a0dc1a10d61460d91770d51430d718f0d413d0d216f0d11390d01900cd1340cc15e0c712f0ca1700c512c0c91550c21230c11720bf11f0be14c0bd1190ba1590b81110b71420b61120b515f0b210a0b11350b01060ae1440ac1000aa12a0a90fb0a61410a50f50a411c0a30ef0a012809f0e909b11009d0e709a1260960e50991040950de09410e0910db0920f808e0d308d10f08b0cf08a0ec0880c80870fc0860c60830e20820c00800f007c0bc07f0da07e0b907b0e107a0b40780ce0770af0750d80720a80700c40710a706e0cb06d0a206c0bb06b09e0690c30680970650ab0630930620b306108f05f0a105a08c05d0ad05908505809805608105509c05107904f08904e07304d09004c06f04a07d04906a04608404506404107604306004007403d05c03e06703c05703a06603805303905e03605003505b03204803105203004702f05402d04202c04b02a03b02604402503402403f02303302003701e02b01d02e01a02801b02901702201802701602101501f01001c01301900e01400d01200a01100c00f00900b007008005006004003002001 : ℕ) >>> (12*i)) % 4096
private def pick (k : ℕ) := val (2*k+1)
private def seen : ℕ → ℕ
  | 0 => 2^1
  | k+1 => seen k ||| 2^(pick k) ||| 2^(pick k + val k)

private def excluded (k : ℕ) := seen k ||| (seen k >>> val k) ||| 2^0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem minimal : (List.range 190).all (fun k =>
    decide (0 < pick k ∧ 0 < val k ∧ (seen k).testBit (pick k) = false ∧
      (seen k).testBit (pick k + val k) = false ∧
      excluded k % 2^(pick k) = 2^(pick k)-1 ∧
      val (2*k+2) = pick k + val k)) = true := by
  decide +kernel

private theorem agrees (k : ℕ) (h : k ≤ 190) :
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

private def indexOf (v : ℕ) := ([94, 96, 98, 100, 65, 102, 59, 69, 55, 104, 106, 73, 108, 110, 114, 63, 77, 112, 67, 116, 81, 118, 120, 122, 85, 124, 71, 75, 126, 128, 89, 130, 132, 134, 136, 93, 140, 138, 142, 97, 79, 144, 83, 146, 148, 101, 150, 152, 158, 91, 154, 156, 160, 105, 162, 164, 87, 109, 166, 168, 170, 99, 172, 174, 113, 176, 178, 117, 95, 182, 180, 121, 184, 186, 190] : List ℕ).getD (v-76) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem occurs : (List.range' 76 75).all (fun v =>
    let n := indexOf v
    decide (0 < n ∧ n ≤ 190 ∧ val (n-1) = v)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro v lo hi _ missing
  have hv : v ∈ List.range' 76 75 :=
    List.mem_range'.mpr ⟨v-76, by omega, by omega⟩
  have e := List.all_eq_true.mp occurs v hv
  simp only [decide_eq_true_eq] at e
  apply False.elim
  apply missing (indexOf v) e.1
  rw [a, (agrees _ e.2.1).2.1 _ (by omega)]
  exact e.2.2
