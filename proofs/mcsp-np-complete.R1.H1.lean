import OMAReductions.R_mcsp_np_complete_R1
import Mathlib

open OMA.S_mcsp_np_complete

private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

private theorem bitsVal_bits (n : ℕ) : bitsVal (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero =>
    have hb0 : Nat.bits 0 = [] := rfl
    simp [hb0, bitsVal]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      have hb0 : Nat.bits 0 = [] := rfl
      simp [hb0, bitsVal]
    · have hb : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun h0 => h ⟨h0, rfl⟩
          simpa [Nat.bit_false] using Nat.bits_append_bit n false (fun h0 => absurd h0 hn)
        · simp [Nat.bit_true, Nat.bits_append_bit n true]
      rw [hb, bitsVal, ih]
      cases b <;> simp [Nat.bit] <;> omega

private theorem bits_inj {m n : ℕ} (h : Nat.bits m = Nat.bits n) : m = n := by
  have := congrArg bitsVal h
  simpa [bitsVal_bits] using this

private theorem flatMap_digit_append_false_inj :
    ∀ (xs ys : List Bool) (r₁ r₂ : List Bool),
      xs.flatMap digit ++ false :: r₁ = ys.flatMap digit ++ false :: r₂ →
      xs = ys ∧ r₁ = r₂
  | [], [], r₁, r₂, h => by simpa [digit] using h
  | [], y :: ys, r₁, r₂, h => by simp [digit] at h
  | x :: xs, [], r₁, r₂, h => by simp [digit] at h
  | x :: xs, y :: ys, r₁, r₂, h => by
    simp only [List.flatMap_cons, digit, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at h
    rcases h with ⟨rfl, hrest⟩
    obtain ⟨hxs, hr⟩ := flatMap_digit_append_false_inj xs ys r₁ r₂ hrest
    exact ⟨congrArg (x :: ·) hxs, hr⟩

private theorem encodeLiteral_append_inj {l₁ l₂ : Literal} {r₁ r₂ : List Bool}
    (h : encodeLiteral l₁ ++ r₁ = encodeLiteral l₂ ++ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  cases l₁ with | mk i₁ b₁ =>
  cases l₂ with | mk i₂ b₂ =>
  simp only [encodeLiteral, digit, List.append_assoc, List.cons_append, List.nil_append,
    List.cons.injEq, true_and] at h
  rcases h with ⟨rfl, hrest⟩
  obtain ⟨hbits, htail⟩ := flatMap_digit_append_false_inj (Nat.bits i₁) (Nat.bits i₂)
    (false :: r₁) (false :: r₂) hrest
  simp only [List.cons.injEq, true_and] at htail
  exact ⟨by rw [bits_inj hbits], htail⟩

private theorem encodeClause_append_inj :
    ∀ (c₁ c₂ : List Literal) (r₁ r₂ : List Bool),
      c₁.flatMap encodeLiteral ++ false :: true :: r₁ =
        c₂.flatMap encodeLiteral ++ false :: true :: r₂ →
      c₁ = c₂ ∧ r₁ = r₂
  | [], [], r₁, r₂, h => by simpa using h
  | [], l :: ls, r₁, r₂, h => by
    cases l
    simp [encodeLiteral, digit] at h
  | l :: ls, [], r₁, r₂, h => by
    cases l
    simp [encodeLiteral, digit] at h
  | l₁ :: ls₁, l₂ :: ls₂, r₁, r₂, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hl, hrest⟩ := encodeLiteral_append_inj h
    obtain ⟨hls, hr⟩ := encodeClause_append_inj ls₁ ls₂ r₁ r₂ hrest
    exact ⟨by rw [hl, hls], hr⟩

private theorem encodeCNF_inj :
    ∀ (φ₁ φ₂ : CNF), encodeCNF φ₁ = encodeCNF φ₂ → φ₁ = φ₂
  | [], [], _ => rfl
  | [], c :: cs, h => by
    simp only [encodeCNF, List.flatMap_nil, List.flatMap_cons, encodeClause] at h
    cases c with
    | nil => simp at h
    | cons l ls =>
      cases l
      simp [encodeLiteral, digit] at h
  | c :: cs, [], h => by
    simp only [encodeCNF, List.flatMap_nil, List.flatMap_cons, encodeClause] at h
    cases c with
    | nil => simp at h
    | cons l ls =>
      cases l
      simp [encodeLiteral, digit] at h
  | c₁ :: cs₁, c₂ :: cs₂, h => by
    simp only [encodeCNF, List.flatMap_cons, encodeClause, List.append_assoc,
      List.cons_append, List.nil_append] at h
    obtain ⟨hc, hrest⟩ := encodeClause_append_inj c₁ c₂ (encodeCNF cs₁) (encodeCNF cs₂) h
    have hcs := encodeCNF_inj cs₁ cs₂ hrest
    rw [hc, hcs]

private theorem encodeMCSP_inj (T₁ : List Bool) (s₁ : ℕ) (T₂ : List Bool) (s₂ : ℕ)
    (h : encodeMCSP T₁ s₁ = encodeMCSP T₂ s₂) : T₁ = T₂ ∧ s₁ = s₂ := by
  simp only [encodeMCSP, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hT, htail⟩ := flatMap_digit_append_false_inj T₁ T₂ (false :: Nat.bits s₁) (false :: Nat.bits s₂) h
  simp only [List.cons.injEq, true_and] at htail
  exact ⟨hT, bits_inj htail⟩

private abbrev GateCode (n s : ℕ) : Type :=
  Fin 3 × Fin (n + 2 + s) × Fin (n + 2 + s)

private abbrev CircuitCode (n s : ℕ) : Type :=
  Fin (s + 1) × (Fin s → GateCode n s) × Fin (n + 2 + s)

private def decodeGate {n s : ℕ} (gc : GateCode n s) : Gate :=
  match gc.1.val with
  | 0 => .and gc.2.1.val gc.2.2.val
  | 1 => .or gc.2.1.val gc.2.2.val
  | _ => .not gc.2.1.val

private def decodeCircuit {n s : ℕ} (code : CircuitCode n s) : Circuit :=
  ⟨(List.finRange s).take code.1.val |>.map (fun i => decodeGate (code.2.1 i)), code.2.2.val⟩

private theorem encode_gate_exists {n s : ℕ} (g : Gate)
    (hw : ∀ w ∈ g.wires, w < n + 2 + s) :
    ∃ gc : GateCode n s, decodeGate gc = g := by
  cases g with
  | and i j =>
    exact ⟨(0, ⟨i, hw i (by simp [Gate.wires])⟩, ⟨j, hw j (by simp [Gate.wires])⟩), rfl⟩
  | or i j =>
    exact ⟨(1, ⟨i, hw i (by simp [Gate.wires])⟩, ⟨j, hw j (by simp [Gate.wires])⟩), rfl⟩
  | not i =>
    exact ⟨(2, ⟨i, hw i (by simp [Gate.wires])⟩, ⟨0, by omega⟩), rfl⟩

private theorem exists_code_of_valid {n s : ℕ} (C : Circuit)
    (hv : C.Valid n) (hlen : C.gates.length ≤ s) :
    ∃ code : CircuitCode n s, decodeCircuit code = C := by
  have hfn : ∀ i : Fin s, ∃ gc : GateCode n s,
      ∀ h : i.val < C.gates.length, decodeGate gc = C.gates[i.val] := by
    intro i
    by_cases h : i.val < C.gates.length
    · have hw : ∀ w ∈ C.gates[i.val].wires, w < n + 2 + s := fun w hw' =>
        lt_of_lt_of_le (hv.1 ⟨i.val, h⟩ w hw') (by omega)
      obtain ⟨gc, hgc⟩ := encode_gate_exists C.gates[i.val] hw
      exact ⟨gc, fun _ => hgc⟩
    · exact ⟨(0, ⟨0, by omega⟩, ⟨0, by omega⟩), fun h' => absurd h' h⟩
  choose fn hfn using hfn
  have hout : C.out < n + 2 + s := lt_of_lt_of_le hv.2 (by omega)
  refine ⟨(⟨C.gates.length, by omega⟩, fn, ⟨C.out, hout⟩), ?_⟩
  cases C with
  | mk gates out =>
    simp only at hlen
    simp only [decodeCircuit, Circuit.mk.injEq, and_true]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_finRange]; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
      exact hfn ⟨i, lt_of_lt_of_le h2 hlen⟩ h2

private theorem linear_le_two_pow (m : ℕ) (hm : 8 ≤ m) :
    4 * m + 5 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]; omega

private theorem card_circuitCode_lt (n s : ℕ) (hn : 32 ≤ n) (hs : s ≤ 2 ^ (n / 4)) :
    Fintype.card (CircuitCode n s) < 2 ^ (2 ^ n) := by
  set m := n / 4 with hm_def
  have hm : 8 ≤ m := by omega
  have h4m : 4 * m ≤ n := by omega
  have hn_le : n ≤ 4 * m + 3 := by omega
  have hlin : 4 * m + 5 ≤ 2 ^ m := linear_le_two_pow m hm
  have hs_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  have h2 : n + 2 + 2 ^ m ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  have hgate : 3 * (n + 2 + 2 ^ m) ^ 2 ≤ 2 ^ (2 * m + 4) := by
    calc
      3 * (n + 2 + 2 ^ m) ^ 2 ≤ 4 * (2 ^ (m + 1)) ^ 2 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h2 2)
      _ = 2 ^ 2 * 2 ^ (2 * m + 2) := by rw [← pow_mul]; ring_nf
      _ = 2 ^ (2 * m + 4) := by rw [← pow_add]; ring_nf
  have hmono : Fintype.card (CircuitCode n s) ≤ Fintype.card (CircuitCode n (2 ^ m)) := by
    simp only [CircuitCode, GateCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have hbase : 3 * ((n + 2 + s) * (n + 2 + s)) ≤ 3 * ((n + 2 + 2 ^ m) * (n + 2 + 2 ^ m)) := by
      gcongr
    have hpow : (3 * ((n + 2 + s) * (n + 2 + s))) ^ s ≤
        (3 * ((n + 2 + 2 ^ m) * (n + 2 + 2 ^ m))) ^ 2 ^ m :=
      (Nat.pow_le_pow_left hbase s).trans (Nat.pow_le_pow_right (by positivity) hs)
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul hpow (by omega))
  have hcard : Fintype.card (CircuitCode n (2 ^ m)) ≤
      2 ^ ((2 * m + 4) * 2 ^ m + (2 * m + 2)) := by
    simp only [CircuitCode, GateCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    calc
      (2 ^ m + 1) * ((3 * ((n + 2 + 2 ^ m) * (n + 2 + 2 ^ m))) ^ 2 ^ m * (n + 2 + 2 ^ m))
        = (3 * (n + 2 + 2 ^ m) ^ 2) ^ 2 ^ m * ((2 ^ m + 1) * (n + 2 + 2 ^ m)) := by ring
      _ ≤ (2 ^ (2 * m + 4)) ^ 2 ^ m * (2 ^ (m + 1) * 2 ^ (m + 1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hgate _) (Nat.mul_le_mul h1 h2)
      _ = 2 ^ ((2 * m + 4) * 2 ^ m + (2 * m + 2)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have hexp : (2 * m + 4) * 2 ^ m + (2 * m + 2) < 2 ^ (4 * m) := by
    have hsplit : 2 ^ (4 * m) = 2 ^ (3 * m) * 2 ^ m := by rw [← pow_add]; ring_nf
    rw [hsplit]
    have h2m_lt : 2 * m + 6 < 2 ^ (3 * m) := by
      calc
        2 * m + 6 < 4 * m + 5 := by omega
        _ ≤ 2 ^ m := hlin
        _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      (2 * m + 4) * 2 ^ m + (2 * m + 2) ≤ (2 * m + 4) * 2 ^ m + 2 ^ m := by omega
      _ = (2 * m + 5) * 2 ^ m := by ring
      _ < 2 ^ (3 * m) * 2 ^ m := Nat.mul_lt_mul_of_pos_right (by omega) hs_pos
  calc
    Fintype.card (CircuitCode n s) ≤ Fintype.card (CircuitCode n (2 ^ m)) := hmono
    _ ≤ 2 ^ ((2 * m + 4) * 2 ^ m + (2 * m + 2)) := hcard
    _ < 2 ^ (2 ^ (4 * m)) := Nat.pow_lt_pow_right (by decide) hexp
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h4m)

private theorem exists_hard_table (s : ℕ) :
    ∃ n : ℕ, ∃ T : List Bool, T.length = 2 ^ n ∧ ¬ MCSP (encodeMCSP T s) := by
  let m := s + 8
  let n := 4 * m
  have hn : 32 ≤ n := by omega
  have hs : s ≤ 2 ^ (n / 4) := by
    have hdiv : n / 4 = m := by omega
    rw [hdiv]
    exact (by omega : s ≤ m).trans (Nat.lt_two_pow_self (n := m)).le
  let evalCode : CircuitCode n s → (Fin (2 ^ n) → Bool) :=
    fun code a => (decodeCircuit code).eval (inputOf n a.val)
  have hlt : (Finset.univ.image evalCode).card < (Finset.univ : Finset (Fin (2 ^ n) → Bool)).card := by
    calc
      (Finset.univ.image evalCode).card ≤ (Finset.univ : Finset (CircuitCode n s)).card :=
        Finset.card_image_le
      _ = Fintype.card (CircuitCode n s) := Finset.card_univ
      _ < 2 ^ (2 ^ n) := card_circuitCode_lt n s hn hs
      _ = Fintype.card (Fin (2 ^ n) → Bool) := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ = (Finset.univ : Finset (Fin (2 ^ n) → Bool)).card := Finset.card_univ.symm
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨n, List.ofFn f, by simp, ?_⟩
  rintro ⟨n', T', s', hlen', henc, C, hv, hsz, hcomp⟩
  obtain ⟨hT, hs_eq⟩ := encodeMCSP_inj (List.ofFn f) s T' s' henc
  subst hs_eq
  subst hT
  have hn_eq : n' = n := by
    have hpow : 2 ^ n' = 2 ^ n := by simpa using hlen'.symm
    exact Nat.pow_right_injective (by decide) hpow
  subst hn_eq
  obtain ⟨code, hcode⟩ := exists_code_of_valid C hv hsz
  apply hf
  refine Finset.mem_image.mpr ⟨code, Finset.mem_univ _, ?_⟩
  funext a
  change (decodeCircuit code).eval (inputOf n a.val) = f a
  rw [hcode]
  have := hcomp a
  simpa [List.getD_eq_getElem?_getD, a.isLt] using this

theorem OMA.solution : OMA.R_mcsp_np_complete_R1.H1 :=
  ⟨encodeCNF_inj, encodeMCSP_inj, exists_hard_table⟩
