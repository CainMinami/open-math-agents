import OMAReductions.R_word_equations_in_np_R1

/-!
Polynomial-Time Prescribed-Length Word Equation Verifier

Proves `OMA.R_word_equations_in_np_R1.H3`: existence of a deterministic polynomial-time TM2
verifier `V` (with finite stack alphabets) deciding satisfiability of word equations with
prescribed binary variable lengths.

Architecture:
- Part 1: Pure functional parser, block merge-scan, and Symmetric Periodic-Merge Rips
  algorithm (`checkWordEq`), with exact soundness/completeness (via boolean colorings)
  and an elementary `O(m^7)` step bound (`totalStepsBound`).
- Part 2: Finite-alphabet-upgraded `PolyTimeLib` (MIT, Formal Conjectures / Robert Thomas
  Collins / @istamenkovic) verifying `IsPolyTime` combinators over `Turing.TM2ComputableInPolyTime`
  with `∀ k, Finite (tm.Γ k)`.
- Part 3: `PolyBridge` (`RawBits` to `List Bool` finite-alphabet TM2 bridge and reusable list/nat
  `IsPolyTime` combinators).
- Part 4: Full `IsPolyTime` implementation of `checkWordEq` (`checkWordEqPoly`), equivalence proof,
  and `theorem OMA.solution`.
-/

-- Step word-equations-in-np.R1.H3: hypothesis H3 of reduction word-equations-in-np.R1
-- Credit: @fullstackzach

namespace OMA.WordEqInNPR1H3

open OMA.S_word_equations_in_np
open OMA.R_word_equations_in_np_R1

/-! ## Part 1: Pure Functional Algorithm, Correctness, and Polynomial Step Bound -/

/-! ### 1.1 Canonical binary natural numbers and exact decoding -/

private def ofBitsList : List Bool → ℕ
  | [] => 0
  | b :: t => Nat.bit b (ofBitsList t)

private def isCanonical : List Bool → Bool
  | [] => true
  | [b] => b
  | _ :: b :: t => isCanonical (b :: t)

private lemma isCanonical_cons_of_ne_nil (b : Bool) {t : List Bool} (ht : t ≠ []) :
    isCanonical (b :: t) = isCanonical t := by
  cases t with
  | nil => exact absurd rfl ht
  | cons b2 t2 => rfl

private lemma ofBitsList_bits (n : ℕ) : ofBitsList (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [ofBitsList]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      simp [ofBitsList]
    · have hcond : n = 0 → b = true := by
        intro hn; cases b <;> simp_all
      rw [Nat.bits_append_bit n b hcond]
      simp [ofBitsList, ih]

private lemma isCanonical_bits (n : ℕ) : isCanonical (Nat.bits n) = true := by
  induction n using Nat.binaryRec with
  | zero => simp [isCanonical]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      simp [isCanonical]
    · have hcond : n = 0 → b = true := by
        intro hn; cases b <;> simp_all
      rw [Nat.bits_append_bit n b hcond]
      cases hn : Nat.bits n with
      | nil =>
        have hn0 : n = 0 := by
          have := ofBitsList_bits n
          rw [hn] at this
          simpa [ofBitsList] using this.symm
        simp [isCanonical, hcond hn0]
      | cons b2 t2 =>
        rw [isCanonical_cons_of_ne_nil b (by simp)]
        simpa [hn] using ih

private lemma bits_ofBitsList (bs : List Bool) (hc : isCanonical bs = true) :
    Nat.bits (ofBitsList bs) = bs := by
  induction bs with
  | nil => simp [ofBitsList]
  | cons b t ih =>
    cases t with
    | nil =>
      simp only [isCanonical] at hc
      subst hc
      simp [ofBitsList]
    | cons b2 t2 =>
      rw [isCanonical_cons_of_ne_nil b (by simp)] at hc
      have iht := ih hc
      have hne : ofBitsList (b2 :: t2) ≠ 0 := by
        intro h0
        rw [h0] at iht
        simp at iht
      change (Nat.bit b (ofBitsList (b2 :: t2))).bits = b :: b2 :: t2
      rw [Nat.bits_append_bit _ b (fun h0 => absurd h0 hne), iht]

private lemma ofBitsList_lt_two_pow (bs : List Bool) : ofBitsList bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsList]
  | cons b t ih =>
    simp only [ofBitsList, List.length_cons, pow_succ, Nat.bit]
    cases b <;> simp <;> omega

private lemma bits_length_le_of_lt {n k : ℕ} (h : n < 2 ^ k) : (Nat.bits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; simp
  | succ k ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hrec : n = Nat.bit (decide (n % 2 = 1)) (n / 2) := by
        by_cases hm : n % 2 = 1
        · rw [decide_eq_true hm, Nat.bit_true]; dsimp only; omega
        · rw [decide_eq_false hm, Nat.bit_false]; dsimp only; omega
      have hcond : n / 2 = 0 → decide (n % 2 = 1) = true := by
        intro hd
        have : n % 2 = 1 := by omega
        simp [this]
      conv_lhs => rw [hrec]
      rw [Nat.bits_append_bit _ _ hcond, List.length_cons]
      have hlt : n / 2 < 2 ^ k := by
        rw [pow_succ] at h
        omega
      have := ih hlt
      omega

private def decodeDelim : List Bool → Option (List Bool × List Bool)
  | true :: b :: rest =>
    match decodeDelim rest with
    | none => none
    | some (acc, rem) => some (b :: acc, rem)
  | false :: false :: rest => some ([], rest)
  | _ => none

private lemma decodeDelim_iff (s : List Bool) (bs rem : List Bool) :
    decodeDelim s = some (bs, rem) ↔
      s = bs.flatMap (fun b => [true, b]) ++ [false, false] ++ rem := by
  induction bs generalizing s with
  | nil =>
    constructor
    · intro h
      cases s with
      | nil => simp [decodeDelim] at h
      | cons b1 t1 =>
        cases b1 with
        | true =>
          cases t1 with
          | nil => simp [decodeDelim] at h
          | cons b2 t2 =>
            simp only [decodeDelim] at h
            cases hd : decodeDelim t2 with
            | none => rw [hd] at h; cases h
            | some p => rw [hd] at h; cases h
        | false =>
          cases t1 with
          | nil => simp [decodeDelim] at h
          | cons b2 t2 =>
            cases b2 with
            | true => simp [decodeDelim] at h
            | false =>
              simp only [decodeDelim, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              rfl
    · rintro rfl
      rfl
  | cons b t ih =>
    constructor
    · intro h
      cases s with
      | nil => simp [decodeDelim] at h
      | cons b1 t1 =>
        cases b1 with
        | false =>
          cases t1 with
          | nil => simp [decodeDelim] at h
          | cons b2 t2 =>
            cases b2 <;> simp [decodeDelim] at h
        | true =>
          cases t1 with
          | nil => simp [decodeDelim] at h
          | cons b2 t2 =>
            simp only [decodeDelim] at h
            cases hd : decodeDelim t2 with
            | none => rw [hd] at h; cases h
            | some p =>
              rw [hd] at h
              simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h
              rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
              have ht := (ih t2).mp hd
              rw [ht]
              simp [List.flatMap_cons, List.append_assoc]
    · rintro rfl
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, decodeDelim]
      have ht := (ih (t.flatMap (fun b => [true, b]) ++ [false, false] ++ rem)).mpr rfl
      simp only [List.append_assoc, List.cons_append, List.nil_append] at ht
      rw [ht]

private lemma decodeDelim_length_le {s bs rem : List Bool}
    (h : decodeDelim s = some (bs, rem)) :
    2 * bs.length + 2 + rem.length = s.length := by
  have hs := (decodeDelim_iff s bs rem).mp h
  rw [hs]
  have hfm : ∀ l : List Bool, (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ t ih => simp [List.flatMap_cons, ih]; omega
  simp only [List.length_append, hfm, List.length_cons, List.length_nil]

private lemma decodePair_iff (s x w : List Bool) :
    decodeDelim s = some (x, w) ↔ s = pair x w :=
  decodeDelim_iff s x w

private def decodeCode (s : List Bool) : Option (ℕ × List Bool) :=
  match decodeDelim s with
  | none => none
  | some (bs, rem) =>
    if isCanonical bs then some (ofBitsList bs, rem) else none

private lemma decodeCode_iff (s : List Bool) (m : ℕ) (rem : List Bool) :
    decodeCode s = some (m, rem) ↔ s = code m ++ rem := by
  constructor
  · intro h
    unfold decodeCode at h
    cases hd : decodeDelim s with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨bs, r⟩
      rw [hd] at h
      dsimp only at h
      by_cases hc : isCanonical bs = true
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hs := (decodeDelim_iff s bs r).mp hd
        rw [hs, code, bits_ofBitsList bs hc, List.append_assoc]
      · rw [if_neg hc] at h; cases h
  · rintro rfl
    unfold decodeCode code
    have hd : decodeDelim ((Nat.bits m).flatMap (fun b => [true, b]) ++ [false, false] ++ rem) =
        some (Nat.bits m, rem) := (decodeDelim_iff _ _ _).mpr rfl
    simp only [List.append_assoc] at hd ⊢
    rw [hd]
    dsimp only
    rw [if_pos (isCanonical_bits m), ofBitsList_bits]

private lemma decodeCode_bound {s : List Bool} {m : ℕ} {rem : List Bool}
    (h : decodeCode s = some (m, rem)) :
    2 * (Nat.bits m).length + 2 + rem.length = s.length ∧ m < 2 ^ (Nat.bits m).length := by
  have hs := (decodeCode_iff s m rem).mp h
  have hd := (decodeDelim_iff s (Nat.bits m) rem).mpr (by simpa [code, List.append_assoc] using hs)
  refine ⟨decodeDelim_length_le hd, ?_⟩
  simpa [ofBitsList_bits] using ofBitsList_lt_two_pow (Nat.bits m)

private def decodeSym (s : List Bool) : Option (Sym × List Bool) :=
  match decodeCode s with
  | some (0, c :: rest) => some (.letter c, rest)
  | some (1, rest) =>
    match decodeCode rest with
    | some (i, rest2) => some (.var i, rest2)
    | none => none
  | _ => none

private lemma decodeSym_iff (s : List Bool) (sym : Sym) (rem : List Bool) :
    decodeSym s = some (sym, rem) ↔ s = encodeSym sym ++ rem := by
  constructor
  · intro h
    unfold decodeSym at h
    cases hc : decodeCode s with
    | none => rw [hc] at h; cases h
    | some p =>
      rcases p with ⟨tag, rest⟩
      rw [hc] at h
      have hs := (decodeCode_iff s tag rest).mp hc
      cases tag with
      | zero =>
        cases rest with
        | nil => cases h
        | cons c rest2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simpa [encodeSym, List.append_assoc] using hs
      | succ tag1 =>
        cases tag1 with
        | zero =>
          simp only [Nat.zero_add] at h
          cases hc2 : decodeCode rest with
          | none => rw [hc2] at h; cases h
          | some p2 =>
            rcases p2 with ⟨i, rest2⟩
            rw [hc2] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hrest := (decodeCode_iff rest i rest2).mp hc2
            rw [hs, hrest, encodeSym, List.append_assoc]
        | succ _ => cases h
  · rintro rfl
    cases sym with
    | letter c =>
      unfold decodeSym encodeSym
      have hc : decodeCode (code 0 ++ (c :: rem)) = some (0, c :: rem) :=
        (decodeCode_iff _ 0 (c :: rem)).mpr rfl
      simp only [List.append_assoc, List.singleton_append, hc]
    | var i =>
      unfold decodeSym encodeSym
      have hc1 : decodeCode (code 1 ++ (code i ++ rem)) = some (1, code i ++ rem) :=
        (decodeCode_iff _ 1 (code i ++ rem)).mpr rfl
      have hc2 : decodeCode (code i ++ rem) = some (i, rem) :=
        (decodeCode_iff _ i rem).mpr rfl
      rw [List.append_assoc, hc1]
      simp only [hc2]

private lemma decodeSym_length_lt {s : List Bool} {sym : Sym} {rem : List Bool}
    (h : decodeSym s = some (sym, rem)) : rem.length + 3 ≤ s.length := by
  have hs := (decodeSym_iff s sym rem).mp h
  rw [hs, List.length_append]
  cases sym with
  | letter c =>
    have h0 : (code 0).length = 2 := by decide
    simp only [encodeSym, List.length_append, List.length_singleton, h0]
    omega
  | var i =>
    have h1 : (code 1).length = 4 := by decide
    simp only [encodeSym, List.length_append, h1]
    omega

private def decodeSymsN : ℕ → List Bool → Option (List Sym × List Bool)
  | 0, s => some ([], s)
  | n + 1, s =>
    match decodeSym s with
    | none => none
    | some (sym, rest) =>
      match decodeSymsN n rest with
      | none => none
      | some (syms, rem) => some (sym :: syms, rem)

private lemma decodeSymsN_iff (n : ℕ) (s : List Bool) (syms : List Sym) (rem : List Bool) :
    decodeSymsN n s = some (syms, rem) ↔ syms.length = n ∧ s = syms.flatMap encodeSym ++ rem := by
  induction n generalizing s syms with
  | zero =>
    constructor
    · intro h
      simp only [decodeSymsN, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    · rintro ⟨hl, rfl⟩
      cases syms with
      | nil => rfl
      | cons _ _ => simp at hl
  | succ n ih =>
    constructor
    · intro h
      simp only [decodeSymsN] at h
      cases hd : decodeSym s with
      | none => rw [hd] at h; cases h
      | some p =>
        rcases p with ⟨sym, rest⟩
        rw [hd] at h
        dsimp only at h
        cases hr : decodeSymsN n rest with
        | none => rw [hr] at h; cases h
        | some p2 =>
          rcases p2 with ⟨t, r⟩
          rw [hr] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨htl, hrest⟩ := (ih rest t).mp hr
          have hs := (decodeSym_iff s sym rest).mp hd
          refine ⟨by simp [htl], ?_⟩
          rw [hs, hrest, List.flatMap_cons, List.append_assoc]
    · rintro ⟨hl, rfl⟩
      cases syms with
      | nil => simp at hl
      | cons sym t =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        simp only [decodeSymsN, List.flatMap_cons, List.append_assoc]
        have hd : decodeSym (encodeSym sym ++ (t.flatMap encodeSym ++ rem)) =
            some (sym, t.flatMap encodeSym ++ rem) := (decodeSym_iff _ _ _).mpr rfl
        rw [hd]
        dsimp only
        have hr := (ih (t.flatMap encodeSym ++ rem) t).mpr ⟨hl, rfl⟩
        rw [hr]

private def decodeSymsAllAux : ℕ → List Bool → Option (List Sym)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, s =>
    match decodeSym s with
    | none => none
    | some (sym, rest) =>
      match decodeSymsAllAux fuel rest with
      | none => none
      | some syms => some (sym :: syms)

private lemma decodeSymsAllAux_iff {fuel : ℕ} {s : List Bool} (hfuel : s.length ≤ fuel)
    (syms : List Sym) :
    decodeSymsAllAux fuel s = some syms ↔ s = syms.flatMap encodeSym := by
  induction fuel generalizing s syms with
  | zero =>
    cases s with
    | nil =>
      constructor
      · intro h; simp only [decodeSymsAllAux, Option.some.injEq] at h; subst h; rfl
      · intro h
        cases syms with
        | nil => rfl
        | cons sym t =>
          have h3 : 3 ≤ (encodeSym sym).length := by
            cases sym with
            | letter c => simp [encodeSym, code]
            | var i => simp [encodeSym, code]
          have := congrArg List.length h
          simp only [List.length_nil, List.flatMap_cons, List.length_append] at this
          omega
    | cons _ _ => simp at hfuel
  | succ fuel ih =>
    cases s with
    | nil =>
      constructor
      · intro h; simp only [decodeSymsAllAux, Option.some.injEq] at h; subst h; rfl
      · intro h
        cases syms with
        | nil => rfl
        | cons sym t =>
          have h3 : 3 ≤ (encodeSym sym).length := by
            cases sym with
            | letter c => simp [encodeSym, code]
            | var i => simp [encodeSym, code]
          have := congrArg List.length h
          simp only [List.length_nil, List.flatMap_cons, List.length_append] at this
          omega
    | cons b t =>
      constructor
      · intro h
        simp only [decodeSymsAllAux] at h
        cases hd : decodeSym (b :: t) with
        | none => rw [hd] at h; cases h
        | some p =>
          rcases p with ⟨sym, rest⟩
          rw [hd] at h
          dsimp only at h
          cases hr : decodeSymsAllAux fuel rest with
          | none => rw [hr] at h; cases h
          | some syms' =>
            rw [hr] at h
            simp only [Option.some.injEq] at h
            subst h
            have hlt := decodeSym_length_lt hd
            have hrest := (ih (by omega) syms').mp hr
            have hs := (decodeSym_iff (b :: t) sym rest).mp hd
            rw [hs, hrest, List.flatMap_cons]
      · intro heq
        cases syms with
        | nil => simp at heq
        | cons sym syms' =>
          simp only [decodeSymsAllAux]
          have hd : decodeSym (b :: t) = some (sym, syms'.flatMap encodeSym) :=
            (decodeSym_iff (b :: t) sym (syms'.flatMap encodeSym)).mpr
              (by simpa [List.flatMap_cons] using heq)
          have hlt := decodeSym_length_lt hd
          rw [hd]
          dsimp only
          have hr := (ih (by omega) syms').mpr rfl
          rw [hr]

private def decodeEq (x : List Bool) : Option (List Sym × List Sym) :=
  match decodeCode x with
  | none => none
  | some (lenL, rest) =>
    match decodeSymsN lenL rest with
    | none => none
    | some (l, rest2) =>
      match decodeSymsAllAux rest2.length rest2 with
      | none => none
      | some r => some (l, r)

private lemma decodeEq_iff (x : List Bool) (l r : List Sym) :
    decodeEq x = some (l, r) ↔ x = encode l r := by
  constructor
  · intro h
    unfold decodeEq at h
    cases hc : decodeCode x with
    | none => rw [hc] at h; cases h
    | some p =>
      rcases p with ⟨lenL, rest⟩
      rw [hc] at h
      dsimp only at h
      cases hl : decodeSymsN lenL rest with
      | none => rw [hl] at h; cases h
      | some p2 =>
        rcases p2 with ⟨l', rest2⟩
        rw [hl] at h
        dsimp only at h
        cases hr : decodeSymsAllAux rest2.length rest2 with
        | none => rw [hr] at h; cases h
        | some r' =>
          rw [hr] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hx := (decodeCode_iff x lenL rest).mp hc
          obtain ⟨hlenL, hrest⟩ := (decodeSymsN_iff lenL rest l' rest2).mp hl
          have hrest2 := (decodeSymsAllAux_iff le_rfl r').mp hr
          rw [hx, hrest, hrest2, ← hlenL, encode, List.append_assoc]
  · rintro rfl
    unfold decodeEq encode
    have hc : decodeCode (code l.length ++ (l.flatMap encodeSym ++ r.flatMap encodeSym)) =
        some (l.length, l.flatMap encodeSym ++ r.flatMap encodeSym) :=
      (decodeCode_iff _ _ _).mpr rfl
    rw [List.append_assoc, hc]
    dsimp only
    have hl : decodeSymsN l.length (l.flatMap encodeSym ++ r.flatMap encodeSym) =
        some (l, r.flatMap encodeSym) :=
      (decodeSymsN_iff _ _ _ _).mpr ⟨rfl, rfl⟩
    rw [hl]
    dsimp only
    have hr : decodeSymsAllAux (r.flatMap encodeSym).length (r.flatMap encodeSym) = some r :=
      (decodeSymsAllAux_iff le_rfl r).mpr rfl
    rw [hr]

/-! ### 1.2 Parsing variable lengths, consistency, and offset assignment -/

private def parseLensAux : List Sym → List Bool → Option (List (ℕ × ℕ) × List Bool)
  | [], w => some ([], w)
  | .letter _ :: t, w => parseLensAux t w
  | .var i :: t, w =>
    match decodeCode w with
    | none => none
    | some (len, w') =>
      match parseLensAux t w' with
      | none => none
      | some (pairs, rem) => some ((i, len) :: pairs, rem)

private lemma parseLensAux_iff (syms : List Sym) (w rem : List Bool) (pairs : List (ℕ × ℕ)) :
    parseLensAux syms w = some (pairs, rem) ↔
      ∃ ds : List ℕ,
        pairs = (syms.filterMap fun s => match s with | .letter _ => none | .var i => some i).zip ds ∧
        ds.length = (syms.filterMap fun s => match s with | .letter _ => none | .var i => some i).length ∧
        w = (pairs.flatMap fun p => code p.2) ++ rem := by
  induction syms generalizing w pairs with
  | nil =>
    constructor
    · intro h
      simp only [parseLensAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp, by simp, by simp⟩
    · rintro ⟨ds, rfl, hlen, rfl⟩
      cases ds with
      | nil => simp [parseLensAux]
      | cons _ _ => simp at hlen
  | cons s t ih =>
    cases s with
    | letter c =>
      simpa [parseLensAux] using ih w pairs
    | var i =>
      constructor
      · intro h
        simp only [parseLensAux] at h
        cases hc : decodeCode w with
        | none => rw [hc] at h; cases h
        | some p =>
          rcases p with ⟨len, w'⟩
          rw [hc] at h
          dsimp only at h
          cases hr : parseLensAux t w' with
          | none => rw [hr] at h; cases h
          | some p2 =>
            rcases p2 with ⟨pairs', rem'⟩
            rw [hr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨ds, hpairs, hlen, hw'⟩ := (ih w' pairs').mp hr
            have hw := (decodeCode_iff w len w').mp hc
            refine ⟨len :: ds, ?_, ?_, ?_⟩
            · simp [hpairs]
            · simp [hlen]
            · rw [hw, hw', List.flatMap_cons, List.append_assoc]
      · rintro ⟨ds, hpairs, hlen, hw⟩
        cases ds with
        | nil => simp at hlen
        | cons len ds' =>
          simp only [List.filterMap_cons, List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.filterMap_cons, List.zip_cons_cons] at hpairs
          subst hpairs
          simp only [List.flatMap_cons, List.append_assoc] at hw
          simp only [parseLensAux]
          have hc : decodeCode w = some (len,
              (((t.filterMap fun s => match s with | .letter _ => none | .var i => some i).zip ds').flatMap
                fun p => code p.2) ++ rem) := (decodeCode_iff w len _).mpr hw
          rw [hc]
          dsimp only
          have hr := (ih _ _).mpr ⟨ds', rfl, hlen, rfl⟩
          rw [hr]

private lemma parseLensAux_sum_bits_le {syms : List Sym} {w rem : List Bool} {pairs : List (ℕ × ℕ)}
    (h : parseLensAux syms w = some (pairs, rem)) :
    (∀ p ∈ pairs, p.2 < 2 ^ w.length) ∧ pairs.length ≤ syms.length := by
  induction syms generalizing w pairs with
  | nil =>
    simp only [parseLensAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons s t ih =>
    cases s with
    | letter _ =>
      obtain ⟨hb, hl⟩ := ih h
      exact ⟨hb, by simp; omega⟩
    | var i =>
      simp only [parseLensAux] at h
      cases hc : decodeCode w with
      | none => rw [hc] at h; cases h
      | some p =>
        rcases p with ⟨len, w'⟩
        rw [hc] at h
        dsimp only at h
        cases hr : parseLensAux t w' with
        | none => rw [hr] at h; cases h
        | some p2 =>
          rcases p2 with ⟨pairs', rem'⟩
          rw [hr] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hcb1, hcb2⟩ := decodeCode_bound hc
          obtain ⟨hb, hl⟩ := ih hr
          refine ⟨?_, by simp; omega⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact lt_of_lt_of_le hcb2 (Nat.pow_le_pow_right (by omega) (by omega))
          · exact lt_of_lt_of_le (hb q hq') (Nat.pow_le_pow_right (by omega) (by omega))

private def lookupOff : List (ℕ × ℕ × ℕ) → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | (j, off, len) :: t, i => if i = j then some (off, len) else lookupOff t i

private def buildOffsAux : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ × ℕ))
  | [], curOff, acc => some (curOff, acc)
  | (i, len) :: rest, curOff, acc =>
    match lookupOff acc i with
    | some (_, len0) => if len = len0 then buildOffsAux rest curOff acc else none
    | none => buildOffsAux rest (curOff + len) ((i, curOff, len) :: acc)

private def OffsValid (curOff : ℕ) (offs : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ i off len, lookupOff offs i = some (off, len) → off + len ≤ curOff) ∧
  (∀ i j off1 len1 off2 len2,
    lookupOff offs i = some (off1, len1) →
    lookupOff offs j = some (off2, len2) →
    i ≠ j → off1 + len1 ≤ off2 ∨ off2 + len2 ≤ off1)

private lemma buildOffsAux_spec (pairs : List (ℕ × ℕ)) (curOff : ℕ) (acc : List (ℕ × ℕ × ℕ))
    (hval : OffsValid curOff acc) :
    (∀ D offs, buildOffsAux pairs curOff acc = some (D, offs) →
      OffsValid D offs ∧
      (∀ i off len, lookupOff acc i = some (off, len) → lookupOff offs i = some (off, len)) ∧
      (∀ p ∈ pairs, ∃ off, lookupOff offs p.1 = some (off, p.2)) ∧
      D ≤ curOff + (pairs.map Prod.snd).sum) ∧
    ((∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p.2 = q.2) →
     (∀ p ∈ pairs, ∀ off len, lookupOff acc p.1 = some (off, len) → p.2 = len) →
     ∃ D offs, buildOffsAux pairs curOff acc = some (D, offs)) := by
  induction pairs generalizing curOff acc with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro D offs h
      simp only [buildOffsAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hval, fun _ _ _ h => h, by simp, by simp⟩
    · intro _ _
      exact ⟨curOff, acc, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨i, len⟩
    cases hl : lookupOff acc i with
    | some q =>
      rcases q with ⟨off0, len0⟩
      constructor
      · intro D offs h
        simp only [buildOffsAux, hl] at h
        by_cases heq : len = len0
        · rw [if_pos heq] at h
          subst heq
          obtain ⟨hv', hpres, hmem, hD⟩ := (ih curOff acc hval).1 D offs h
          refine ⟨hv', hpres, ?_, by simp; omega⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨off0, hpres i off0 len hl⟩
          · exact hmem q hq'
        · rw [if_neg heq] at h; cases h
      · intro hcons hacc
        have heq : len = len0 := hacc (i, len) (by simp) off0 len0 hl
        simp only [buildOffsAux, hl, if_pos heq]
        apply (ih curOff acc hval).2
        · intro p1 hp1 p2 hp2; exact hcons p1 (by simp [hp1]) p2 (by simp [hp2])
        · intro p1 hp1; exact hacc p1 (by simp [hp1])
    | none =>
      have hval' : OffsValid (curOff + len) ((i, curOff, len) :: acc) := by
        constructor
        · intro j off l hj
          simp only [lookupOff] at hj
          split_ifs at hj with hij
          · simp only [Option.some.injEq, Prod.mk.injEq] at hj
            rcases hj with ⟨rfl, rfl⟩; omega
          · have := hval.1 j off l hj; omega
        · intro j1 j2 off1 len1 off2 len2 h1 h2 hne
          simp only [lookupOff] at h1 h2
          split_ifs at h1 with hj1 <;> split_ifs at h2 with hj2
          · subst hj1; subst hj2; exact absurd rfl hne
          · subst hj1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩
            exact Or.inr (hval.1 j2 off2 len2 h2)
          · subst hj2
            simp only [Option.some.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            exact Or.inl (hval.1 j1 off1 len1 h1)
          · exact hval.2 j1 j2 off1 len1 off2 len2 h1 h2 hne
      constructor
      · intro D offs h
        simp only [buildOffsAux, hl] at h
        obtain ⟨hv', hpres, hmem, hD⟩ := (ih (curOff + len) ((i, curOff, len) :: acc) hval').1 D offs h
        refine ⟨hv', ?_, ?_, by simp; omega⟩
        · intro j off l hj
          have hne : j ≠ i := by intro heq; subst heq; rw [hl] at hj; cases hj
          exact hpres j off l (by simp [lookupOff, hne, hj])
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨curOff, hpres i curOff len (by simp [lookupOff])⟩
          · exact hmem q hq'
      · intro hcons hacc
        simp only [buildOffsAux, hl]
        apply (ih (curOff + len) ((i, curOff, len) :: acc) hval').2
        · intro p1 hp1 p2 hp2; exact hcons p1 (by simp [hp1]) p2 (by simp [hp2])
        · intro p1 hp1 off l hlu
          simp only [lookupOff] at hlu
          split_ifs at hlu with hij
          · simp only [Option.some.injEq, Prod.mk.injEq] at hlu
            rcases hlu with ⟨_, rfl⟩
            exact hcons p1 (by simp [hp1]) (i, len) (by simp) hij
          · exact hacc p1 (by simp [hp1]) off l hlu

/-! ### 1.3 Blocks, Merge-Scan, and Coloring Equivalence -/

/-- A block in the expanded equation: either a single letter `(false, c ? 1 : 0, 1)`
    or a variable slice `(true, off, len)` with `len > 0`. -/
private abbrev Block := Bool × ℕ × ℕ

/-- An interval translation `(a, b, L)` with `a < b` and `L > 0`. -/
private abbrev Interval := ℕ × ℕ × ℕ

/-- A colored point `(q, c)`. -/
private abbrev Point := ℕ × Bool

private def toBlocks (offs : List (ℕ × ℕ × ℕ)) : List Sym → List Block
  | [] => []
  | .letter c :: t => (false, if c then 1 else 0, 1) :: toBlocks offs t
  | .var i :: t =>
    match lookupOff offs i with
    | some (off, len) => if len = 0 then toBlocks offs t else (true, off, len) :: toBlocks offs t
    | none => toBlocks offs t

private def blocksTotalLen : List Block → ℕ
  | [] => 0
  | (_, _, len) :: t => len + blocksTotalLen t

private def expandBlock : Block → List (Bool ⊕ ℕ)
  | (false, v, _) => [.inl (decide (v = 1))]
  | (true, off, len) => (List.range len).map (fun k => .inr (off + k))

private def expandBlocks (bs : List Block) : List (Bool ⊕ ℕ) :=
  bs.flatMap expandBlock

private lemma expandBlock_length (b : Block) (h : b.1 = false → b.2.2 = 1) :
    (expandBlock b).length = b.2.2 := by
  rcases b with ⟨isVar, v, len⟩
  cases isVar with
  | false => simpa [expandBlock] using (h rfl).symm
  | true => simp [expandBlock]

private def BlocksWellFormed (bs : List Block) : Prop :=
  ∀ b ∈ bs, b.2.2 > 0 ∧ (b.1 = false → b.2.2 = 1 ∧ (b.2.1 = 0 ∨ b.2.1 = 1))

private lemma toBlocks_wellFormed (offs : List (ℕ × ℕ × ℕ)) (syms : List Sym) :
    BlocksWellFormed (toBlocks offs syms) := by
  induction syms with
  | nil => intro b hb; simp [toBlocks] at hb
  | cons s t ih =>
    cases s with
    | letter c =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · cases c <;> simp
      · exact ih b hb'
    | var i =>
      intro b hb
      simp only [toBlocks] at hb
      cases hlu : lookupOff offs i with
      | none => rw [hlu] at hb; exact ih b hb
      | some p =>
        rcases p with ⟨off, len⟩
        rw [hlu] at hb
        dsimp only at hb
        split_ifs at hb with h0
        · exact ih b hb
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨by dsimp only; omega, fun h => by cases h⟩
          · exact ih b hb'

private lemma toBlocks_length_le (offs : List (ℕ × ℕ × ℕ)) (syms : List Sym) :
    (toBlocks offs syms).length ≤ syms.length := by
  induction syms with
  | nil => simp [toBlocks]
  | cons s t ih =>
    cases s with
    | letter _ => simp [toBlocks]; omega
    | var i =>
      simp only [toBlocks, List.length_cons]
      cases lookupOff offs i with
      | none => dsimp only; omega
      | some p =>
        rcases p with ⟨off, len⟩
        dsimp only
        split_ifs
        · omega
        · simp only [List.length_cons]; omega

private lemma expandBlocks_length {bs : List Block} (hwf : BlocksWellFormed bs) :
    (expandBlocks bs).length = blocksTotalLen bs := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    simp only [expandBlocks, List.flatMap_cons, List.length_append, blocksTotalLen]
    rw [expandBlock_length b (fun hf => (hwf b (by simp)).2 hf |>.1)]
    exact congrArg (b.2.2 + ·) (ih (fun b' hb' => hwf b' (by simp [hb'])))

private def mergeScanAux : ℕ → List Block → List Block → Bool × List Interval × List Point
  | _, [], _ => (false, [], [])
  | _, _, [] => (false, [], [])
  | 0, _, _ => (false, [], [])
  | fuel + 1, (isV1, v1, len1) :: t1, (isV2, v2, len2) :: t2 =>
    let step := min len1 len2
    let next1 := if len1 = step then t1 else (isV1, v1 + step, len1 - step) :: t1
    let next2 := if len2 = step then t2 else (isV2, v2 + step, len2 - step) :: t2
    let (conf, eqs, pts) := mergeScanAux fuel next1 next2
    match isV1, isV2 with
    | false, false =>
      if v1 = v2 then (conf, eqs, pts) else (true, eqs, pts)
    | false, true => (conf, eqs, (v2, decide (v1 = 1)) :: pts)
    | true, false => (conf, eqs, (v1, decide (v2 = 1)) :: pts)
    | true, true =>
      if v1 = v2 then (conf, eqs, pts)
      else if v1 < v2 then (conf, (v1, v2, step) :: eqs, pts)
      else (conf, (v2, v1, step) :: eqs, pts)

private def Satisfies (f : ℕ → Bool) (eqs : List Interval) (pts : List Point) : Prop :=
  (∀ I ∈ eqs, ∀ t < I.2.2, f (I.1 + t) = f (I.2.1 + t)) ∧
  (∀ p ∈ pts, f p.1 = p.2)

private def evalSymVal (f : ℕ → Bool) : Bool ⊕ ℕ → Bool
  | .inl c => c
  | .inr p => f p

private lemma map_expandBlock_split (f : ℕ → Bool) (off step rem : ℕ) :
    (expandBlock (true, off, step + rem)).map (evalSymVal f) =
      (expandBlock (true, off, step)).map (evalSymVal f) ++
      (expandBlock (true, off + step, rem)).map (evalSymVal f) := by
  simp only [expandBlock, List.map_map, List.range_add, List.map_append]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, evalSymVal]
  congr 1; omega

private lemma mergeScanAux_spec :
    ∀ (fuel : ℕ) (b1 b2 : List Block),
      b1.length + b2.length ≤ fuel →
      BlocksWellFormed b1 → BlocksWellFormed b2 →
      blocksTotalLen b1 = blocksTotalLen b2 →
      let (conf, eqs, pts) := mergeScanAux fuel b1 b2
      (∀ I ∈ eqs, I.1 < I.2.1 ∧ 0 < I.2.2) ∧
      eqs.length + pts.length ≤ b1.length + b2.length ∧
      (∀ D, (∀ b ∈ b1, b.1 = true → b.2.1 + b.2.2 ≤ D) →
            (∀ b ∈ b2, b.1 = true → b.2.1 + b.2.2 ≤ D) →
            (∀ I ∈ eqs, I.2.1 + I.2.2 ≤ D) ∧ (∀ p ∈ pts, p.1 < D)) ∧
      (∀ f : ℕ → Bool,
        (expandBlocks b1).map (evalSymVal f) = (expandBlocks b2).map (evalSymVal f) ↔
        conf = false ∧ Satisfies f eqs pts) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b1 b2 hfuel _ _ _
    have h1 : b1 = [] := by cases b1 <;> simp_all
    have h2 : b2 = [] := by cases b2 <;> simp_all
    subst h1; subst h2
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro D _ _; simp
    · intro f; simp [expandBlocks, Satisfies]
  | succ fuel ih =>
    intro b1 b2 hfuel hwf1 hwf2 htot
    cases b1 with
    | nil =>
      cases b2 with
      | nil =>
        refine ⟨by simp, by simp, ?_, ?_⟩
        · intro D _ _; simp
        · intro f; simp [expandBlocks, Satisfies]
      | cons x2 t2 =>
        rcases x2 with ⟨isV2, v2, len2⟩
        have hpos := (hwf2 (isV2, v2, len2) (by simp)).1
        dsimp only at hpos
        simp [blocksTotalLen] at htot
        omega
    | cons x1 t1 =>
      cases b2 with
      | nil =>
        rcases x1 with ⟨isV1, v1, len1⟩
        have hpos := (hwf1 (isV1, v1, len1) (by simp)).1
        dsimp only at hpos
        simp [blocksTotalLen] at htot
        omega
      | cons x2 t2 =>
        rcases x1 with ⟨isV1, v1, len1⟩
        rcases x2 with ⟨isV2, v2, len2⟩
        have hx1 := hwf1 (isV1, v1, len1) (by simp)
        have hx2 := hwf2 (isV2, v2, len2) (by simp)
        dsimp only at hx1 hx2
        set step := min len1 len2
        have hstepLe1 : step ≤ len1 := Nat.min_le_left len1 len2
        have hstepLe2 : step ≤ len2 := Nat.min_le_right len1 len2
        have hstepOr : step = len1 ∨ step = len2 := by dsimp only [step]; omega
        have hstepPos : 0 < step := Nat.lt_min.mpr ⟨hx1.1, hx2.1⟩
        set next1 : List Block := if len1 = step then t1 else (isV1, v1 + step, len1 - step) :: t1
        set next2 : List Block := if len2 = step then t2 else (isV2, v2 + step, len2 - step) :: t2
        have hnextLen : next1.length + next2.length < ((isV1, v1, len1) :: t1).length + ((isV2, v2, len2) :: t2).length := by
          dsimp only [next1, next2]
          rcases hstepOr with h1 | h2
          · rw [if_pos h1.symm]; split_ifs <;> simp only [List.length_cons] <;> omega
          · rw [if_pos h2.symm]; split_ifs <;> simp only [List.length_cons] <;> omega
        have hwf1' : BlocksWellFormed next1 := by
          dsimp only [next1]
          split_ifs with h1
          · exact fun b hb => hwf1 b (by simp [hb])
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · refine ⟨by dsimp only; omega, fun hf => ?_⟩
              dsimp only at hf
              have hlen1 := (hx1.2 hf).1
              omega
            · exact hwf1 b (by simp [hb'])
        have hwf2' : BlocksWellFormed next2 := by
          dsimp only [next2]
          split_ifs with h2
          · exact fun b hb => hwf2 b (by simp [hb])
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · refine ⟨by dsimp only; omega, fun hf => ?_⟩
              dsimp only at hf
              have hlen2 := (hx2.2 hf).1
              omega
            · exact hwf2 b (by simp [hb'])
        have htot' : blocksTotalLen next1 = blocksTotalLen next2 := by
          simp [blocksTotalLen] at htot
          dsimp only [next1, next2]
          by_cases h1 : len1 = step <;> by_cases h2 : len2 = step <;>
            simp [h1, h2, blocksTotalLen] at htot ⊢ <;> omega
        have hrec := ih next1 next2 (by omega) hwf1' hwf2' htot'
        rcases hms : mergeScanAux fuel next1 next2 with ⟨conf, eqs, pts⟩
        rw [hms] at hrec
        dsimp only at hrec
        obtain ⟨heqsWf, hcardRec, hDRec, hsatRec⟩ := hrec
        have hcardPlus : eqs.length + pts.length + 1 ≤
            ((isV1, v1, len1) :: t1).length + ((isV2, v2, len2) :: t2).length := by omega
        have hDNext1 : ∀ D, (∀ b ∈ (isV1, v1, len1) :: t1, b.1 = true → b.2.1 + b.2.2 ≤ D) →
            ∀ b ∈ next1, b.1 = true → b.2.1 + b.2.2 ≤ D := by
          intro D hD b hb hbv
          dsimp only [next1] at hb
          split_ifs at hb with h1
          · exact hD b (by simp [hb]) hbv
          · rcases List.mem_cons.mp hb with rfl | hb'
            · have := hD (isV1, v1, len1) (by simp) hbv; dsimp only at this ⊢; omega
            · exact hD b (by simp [hb']) hbv
        have hDNext2 : ∀ D, (∀ b ∈ (isV2, v2, len2) :: t2, b.1 = true → b.2.1 + b.2.2 ≤ D) →
            ∀ b ∈ next2, b.1 = true → b.2.1 + b.2.2 ≤ D := by
          intro D hD b hb hbv
          dsimp only [next2] at hb
          split_ifs at hb with h2
          · exact hD b (by simp [hb]) hbv
          · rcases List.mem_cons.mp hb with rfl | hb'
            · have := hD (isV2, v2, len2) (by simp) hbv; dsimp only at this ⊢; omega
            · exact hD b (by simp [hb']) hbv
        have hsplit1 : ∀ f : ℕ → Bool,
            (expandBlocks ((isV1, v1, len1) :: t1)).map (evalSymVal f) =
              (expandBlock (isV1, v1, step)).map (evalSymVal f) ++
              (expandBlocks next1).map (evalSymVal f) := by
          intro f
          dsimp only [next1]
          split_ifs with h1
          · rw [← h1]; simp [expandBlocks]
          · cases isV1 with
            | false =>
              have hlen1 := (hx1.2 rfl).1
              omega
            | true =>
              simp only [expandBlocks, List.flatMap_cons, List.map_append, ← List.append_assoc]
              congr 1
              have hadd : step + (len1 - step) = len1 := by omega
              conv_lhs => rw [← hadd]
              exact map_expandBlock_split f v1 step (len1 - step)
        have hsplit2 : ∀ f : ℕ → Bool,
            (expandBlocks ((isV2, v2, len2) :: t2)).map (evalSymVal f) =
              (expandBlock (isV2, v2, step)).map (evalSymVal f) ++
              (expandBlocks next2).map (evalSymVal f) := by
          intro f
          dsimp only [next2]
          split_ifs with h2
          · rw [← h2]; simp [expandBlocks]
          · cases isV2 with
            | false =>
              have hlen2 := (hx2.2 rfl).1
              omega
            | true =>
              simp only [expandBlocks, List.flatMap_cons, List.map_append, ← List.append_assoc]
              congr 1
              have hadd : step + (len2 - step) = len2 := by omega
              conv_lhs => rw [← hadd]
              exact map_expandBlock_split f v2 step (len2 - step)
        have hstepEq : ∀ f : ℕ → Bool,
            ((expandBlock (isV1, v1, step)).map (evalSymVal f)).length =
            ((expandBlock (isV2, v2, step)).map (evalSymVal f)).length := by
          intro f
          simp only [List.length_map]
          have h1 : (expandBlock (isV1, v1, step)).length = step := by
            cases isV1 with
            | false =>
              have hlen1 := (hx1.2 rfl).1
              have : step = 1 := by omega
              simp [expandBlock, this]
            | true => simp [expandBlock]
          have h2 : (expandBlock (isV2, v2, step)).length = step := by
            cases isV2 with
            | false =>
              have hlen2 := (hx2.2 rfl).1
              have : step = 1 := by omega
              simp [expandBlock, this]
            | true => simp [expandBlock]
          rw [h1, h2]
        have happIff : ∀ f : ℕ → Bool,
            (expandBlocks ((isV1, v1, len1) :: t1)).map (evalSymVal f) =
            (expandBlocks ((isV2, v2, len2) :: t2)).map (evalSymVal f) ↔
            (expandBlock (isV1, v1, step)).map (evalSymVal f) =
              (expandBlock (isV2, v2, step)).map (evalSymVal f) ∧
            (expandBlocks next1).map (evalSymVal f) = (expandBlocks next2).map (evalSymVal f) := by
          intro f
          rw [hsplit1 f, hsplit2 f]
          exact ⟨fun h => List.append_inj h (hstepEq f), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
        have hmsUnfold : mergeScanAux (fuel + 1) ((isV1, v1, len1) :: t1) ((isV2, v2, len2) :: t2) =
            match isV1, isV2 with
            | false, false => if v1 = v2 then (conf, eqs, pts) else (true, eqs, pts)
            | false, true => (conf, eqs, (v2, decide (v1 = 1)) :: pts)
            | true, false => (conf, eqs, (v1, decide (v2 = 1)) :: pts)
            | true, true =>
              if v1 = v2 then (conf, eqs, pts)
              else if v1 < v2 then (conf, (v1, v2, step) :: eqs, pts)
              else (conf, (v2, v1, step) :: eqs, pts) := by
          simp only [mergeScanAux]
          rw [show mergeScanAux fuel
              (if len1 = min len1 len2 then t1 else (isV1, v1 + min len1 len2, len1 - min len1 len2) :: t1)
              (if len2 = min len1 len2 then t2 else (isV2, v2 + min len1 len2, len2 - min len1 len2) :: t2) =
              (conf, eqs, pts) from hms]
          cases isV1 <;> cases isV2 <;> rfl
        rw [hmsUnfold]
        cases isV1 <;> cases isV2
        · -- false, false
          dsimp only
          have hv1 := (hx1.2 rfl).2
          have hv2 := (hx2.2 rfl).2
          by_cases heq : v1 = v2
          · rw [if_pos heq]; dsimp only
            refine ⟨heqsWf, by omega, fun D h1 h2 => hDRec D (hDNext1 D h1) (hDNext2 D h2), fun f => ?_⟩
            rw [happIff f, hsatRec f]
            simp only [expandBlock, evalSymVal, List.map_singleton, heq, true_and]
          · rw [if_neg heq]; dsimp only
            refine ⟨heqsWf, by omega, fun D h1 h2 => hDRec D (hDNext1 D h1) (hDNext2 D h2), fun f => ?_⟩
            rw [happIff f]
            have hne : decide (v1 = 1) ≠ decide (v2 = 1) := by
              rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
              · exact absurd rfl heq
              · decide
              · decide
              · exact absurd rfl heq
            simp only [expandBlock, evalSymVal, List.map_singleton, List.cons.injEq, and_true, hne,
              false_and, Bool.true_eq_false]
        · -- false, true
          dsimp only
          have hlen1 := (hx1.2 rfl).1
          have hstep1 : step = 1 := by omega
          refine ⟨heqsWf, by simp only [List.length_cons] at hcardPlus ⊢; omega, ?_, fun f => ?_⟩
          · intro D h1 h2
            obtain ⟨hDe, hDp⟩ := hDRec D (hDNext1 D h1) (hDNext2 D h2)
            refine ⟨hDe, ?_⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · have := h2 (true, v2, len2) (by simp) rfl; dsimp only at this; omega
            · exact hDp p hp'
          · rw [happIff f, hsatRec f]
            simp only [expandBlock, hstep1, List.range_one, List.map_singleton, evalSymVal,
              List.cons.injEq, and_true, Satisfies, List.mem_cons, forall_eq_or_imp]
            tauto
        · -- true, false
          dsimp only
          have hlen2 := (hx2.2 rfl).1
          have hstep1 : step = 1 := by omega
          refine ⟨heqsWf, by simp only [List.length_cons] at hcardPlus ⊢; omega, ?_, fun f => ?_⟩
          · intro D h1 h2
            obtain ⟨hDe, hDp⟩ := hDRec D (hDNext1 D h1) (hDNext2 D h2)
            refine ⟨hDe, ?_⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · have := h1 (true, v1, len1) (by simp) rfl; dsimp only at this; omega
            · exact hDp p hp'
          · rw [happIff f, hsatRec f]
            simp only [expandBlock, hstep1, List.range_one, List.map_singleton, evalSymVal,
              List.cons.injEq, and_true, Satisfies, List.mem_cons, forall_eq_or_imp]
            tauto
        · -- true, true
          dsimp only
          have hrangeIff : ∀ f : ℕ → Bool,
              (expandBlock (true, v1, step)).map (evalSymVal f) =
              (expandBlock (true, v2, step)).map (evalSymVal f) ↔
              ∀ t < step, f (v1 + t) = f (v2 + t) := by
            intro f
            simp only [expandBlock, List.map_map]
            rw [List.ext_getElem_iff]
            simp only [List.length_map, List.length_range, true_and, List.getElem_map,
              List.getElem_range, Function.comp_apply, evalSymVal]
            exact ⟨fun h t ht => h t ht ht, fun h t ht _ => h t ht⟩
          by_cases heq : v1 = v2
          · rw [if_pos heq]; dsimp only
            refine ⟨heqsWf, by omega, fun D h1 h2 => hDRec D (hDNext1 D h1) (hDNext2 D h2), fun f => ?_⟩
            rw [happIff f, hrangeIff f, hsatRec f]
            simp [heq]
          · rw [if_neg heq]
            by_cases hlt : v1 < v2
            · rw [if_pos hlt]; dsimp only
              refine ⟨?_, by simp only [List.length_cons] at hcardPlus ⊢; omega, ?_, fun f => ?_⟩
              · intro I hI
                rcases List.mem_cons.mp hI with rfl | hI'
                · exact ⟨hlt, hstepPos⟩
                · exact heqsWf I hI'
              · intro D h1 h2
                obtain ⟨hDe, hDp⟩ := hDRec D (hDNext1 D h1) (hDNext2 D h2)
                refine ⟨?_, hDp⟩
                intro I hI
                rcases List.mem_cons.mp hI with rfl | hI'
                · have := h2 (true, v2, len2) (by simp) rfl; dsimp only at this ⊢; omega
                · exact hDe I hI'
              · rw [happIff f, hrangeIff f, hsatRec f]
                simp only [Satisfies, List.mem_cons, forall_eq_or_imp]
                tauto
            · rw [if_neg hlt]; dsimp only
              have hgt : v2 < v1 := by omega
              refine ⟨?_, by simp only [List.length_cons] at hcardPlus ⊢; omega, ?_, fun f => ?_⟩
              · intro I hI
                rcases List.mem_cons.mp hI with rfl | hI'
                · exact ⟨hgt, hstepPos⟩
                · exact heqsWf I hI'
              · intro D h1 h2
                obtain ⟨hDe, hDp⟩ := hDRec D (hDNext1 D h1) (hDNext2 D h2)
                refine ⟨?_, hDp⟩
                intro I hI
                rcases List.mem_cons.mp hI with rfl | hI'
                · have := h1 (true, v1, len1) (by simp) rfl; dsimp only at this ⊢; omega
                · exact hDe I hI'
              · rw [happIff f, hrangeIff f, hsatRec f]
                simp only [Satisfies, List.mem_cons, forall_eq_or_imp]
                constructor
                · rintro ⟨h1, hc, h2, h3⟩
                  exact ⟨hc, ⟨fun t ht => (h1 t ht).symm, h2⟩, h3⟩
                · rintro ⟨hc, ⟨h1, h2⟩, h3⟩
                  exact ⟨fun t ht => (h1 t ht).symm, hc, h2, h3⟩

/-! ### 1.4 Symmetric Periodic-Merge Rips Algorithm and Exact Correctness -/

private def EqsWF (eqs : List Interval) : Prop :=
  ∀ I ∈ eqs, I.1 < I.2.1 ∧ 0 < I.2.2

private def maxEnd (eqs : List Interval) : ℕ :=
  eqs.foldl (fun acc I => max acc (I.2.1 + I.2.2)) 0

private lemma maxEnd_ge_mem (eqs : List Interval) :
    ∀ I ∈ eqs, I.2.1 + I.2.2 ≤ maxEnd eqs := by
  have haux : ∀ (init : ℕ) (l : List Interval),
      init ≤ l.foldl (fun acc I => max acc (I.2.1 + I.2.2)) init ∧
      ∀ I ∈ l, I.2.1 + I.2.2 ≤ l.foldl (fun acc I => max acc (I.2.1 + I.2.2)) init := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons x t ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (x.2.1 + x.2.2))
      refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
      intro I hI
      rcases List.mem_cons.mp hI with rfl | hI'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 I hI'
  exact (haux 0 eqs).2

private lemma maxEnd_le_of_all {eqs : List Interval} {B : ℕ}
    (h : ∀ I ∈ eqs, I.2.1 + I.2.2 ≤ B) : maxEnd eqs ≤ B := by
  have haux : ∀ (init : ℕ) (l : List Interval),
      init ≤ B → (∀ I ∈ l, I.2.1 + I.2.2 ≤ B) →
      l.foldl (fun acc I => max acc (I.2.1 + I.2.2)) init ≤ B := by
    intro init l hi hl
    induction l generalizing init with
    | nil => exact hi
    | cons x t ih =>
      simp only [List.foldl_cons]
      exact ih (max init (x.2.1 + x.2.2)) (max_le hi (hl x (by simp))) (fun I hI => hl I (by simp [hI]))
  exact haux 0 eqs (Nat.zero_le B) h

private lemma maxEnd_mem_of_ne_nil {eqs : List Interval} (hne : eqs ≠ [])
    (hwf : EqsWF eqs) : ∃ I ∈ eqs, I.2.1 + I.2.2 = maxEnd eqs := by
  have haux : ∀ (init : ℕ) (l : List Interval),
      (l.foldl (fun acc I => max acc (I.2.1 + I.2.2)) init = init) ∨
      ∃ I ∈ l, I.2.1 + I.2.2 = l.foldl (fun acc I => max acc (I.2.1 + I.2.2)) init := by
    intro init l
    induction l generalizing init with
    | nil => exact Or.inl rfl
    | cons x t ih =>
      simp only [List.foldl_cons]
      rcases ih (max init (x.2.1 + x.2.2)) with h | ⟨I, hI, heq⟩
      · by_cases hle : init ≤ x.2.1 + x.2.2
        · rw [max_eq_right hle] at h ⊢
          exact Or.inr ⟨x, by simp, h.symm⟩
        · rw [max_eq_left (by omega)] at h ⊢
          exact Or.inl h
      · exact Or.inr ⟨I, by simp [hI], heq⟩
  rcases haux 0 eqs with h0 | hmem
  · cases eqs with
    | nil => exact absurd rfl hne
    | cons x t =>
      have hge := maxEnd_ge_mem (x :: t) x (by simp)
      have hpos := (hwf x (by simp)).2
      unfold maxEnd at hge
      rw [h0] at hge
      omega
  · exact hmem

private def hasConflict (pts : List Point) : Bool :=
  pts.any (fun p => pts.any (fun q => decide (p.1 = q.1 ∧ p.2 ≠ q.2)))

private lemma hasConflict_iff (pts : List Point) :
    hasConflict pts = true ↔ ∃ x, (x, false) ∈ pts ∧ (x, true) ∈ pts := by
  unfold hasConflict
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, c1⟩, h1, ⟨y, c2⟩, h2, hxy, hne⟩
    dsimp only at hxy hne
    subst hxy
    cases c1 <;> cases c2
    · exact absurd rfl hne
    · exact ⟨x, h1, h2⟩
    · exact ⟨x, h2, h1⟩
    · exact absurd rfl hne
  · rintro ⟨x, hf, ht⟩
    exact ⟨(x, false), hf, (x, true), ht, rfl, Bool.false_ne_true⟩

private def findCarrierIdxAux (R : ℕ) :
    ℕ → ℕ → ℕ → List Interval → ℕ × Interval
  | _, bestIdx, bestLen, [] => (bestIdx, (0, 0, bestLen))
  | idx, bestIdx, bestLen, I :: rest =>
    if I.2.1 + I.2.2 = R ∧ bestLen < I.2.2 then
      findCarrierIdxAux R (idx + 1) idx I.2.2 rest
    else
      findCarrierIdxAux R (idx + 1) bestIdx bestLen rest

private def findCarrierIdx (R : ℕ) (eqs : List Interval) : ℕ :=
  (findCarrierIdxAux R 0 0 0 eqs).1

private lemma findCarrierIdx_spec {eqs : List Interval} (hne : eqs ≠ []) (hwf : EqsWF eqs) :
    let R := maxEnd eqs
    let idx := findCarrierIdx R eqs
    ∃ hlt : idx < eqs.length,
      eqs[idx].2.1 + eqs[idx].2.2 = R ∧
      ∀ I ∈ eqs, I.2.1 + I.2.2 = R → I.2.2 ≤ eqs[idx].2.2 := by
  intro R
  have haux : ∀ (base bestIdx bestLen : ℕ) (pref suf : List Interval),
      pref.length = base →
      (bestLen = 0 ∨ ∃ h : bestIdx < pref.length,
        pref[bestIdx].2.1 + pref[bestIdx].2.2 = R ∧ pref[bestIdx].2.2 = bestLen) →
      (∀ I ∈ pref, I.2.1 + I.2.2 = R → I.2.2 ≤ bestLen) →
      (∃ I ∈ pref ++ suf, I.2.1 + I.2.2 = R ∧ 0 < I.2.2) →
      let idx := (findCarrierIdxAux R base bestIdx bestLen suf).1
      ∃ hlt : idx < (pref ++ suf).length,
        (pref ++ suf)[idx].2.1 + (pref ++ suf)[idx].2.2 = R ∧
        ∀ I ∈ pref ++ suf, I.2.1 + I.2.2 = R → I.2.2 ≤ (pref ++ suf)[idx].2.2 := by
    intro base bestIdx bestLen pref suf
    induction suf generalizing base bestIdx bestLen pref with
    | nil =>
      intro hbase hbest hmax hex
      simp only [findCarrierIdxAux, List.append_nil] at hex ⊢
      rcases hbest with rfl | ⟨hlt, hR, hL⟩
      · obtain ⟨I, hI, hIR, hIpos⟩ := hex
        have := hmax I hI hIR
        omega
      · exact ⟨hlt, hR, fun I hI hIR => by rw [hL]; exact hmax I hI hIR⟩
    | cons x t ih =>
      intro hbase hbest hmax hex
      simp only [findCarrierIdxAux]
      have hcat : pref ++ x :: t = (pref ++ [x]) ++ t := by simp
      rw [hcat] at hex ⊢
      split_ifs with hc
      · apply ih (base + 1) base x.2.2 (pref ++ [x]) (by simp [hbase])
        · right
          refine ⟨by simp [hbase], ?_, ?_⟩
          · simp [hbase, hc.1]
          · simp [hbase]
        · intro I hI hIR
          rcases List.mem_append.mp hI with h1 | h2
          · exact le_trans (hmax I h1 hIR) (by omega)
          · simp only [List.mem_singleton] at h2; subst h2; exact le_rfl
        · exact hex
      · apply ih (base + 1) bestIdx bestLen (pref ++ [x]) (by simp [hbase])
        · rcases hbest with rfl | ⟨hlt, hR, hL⟩
          · exact Or.inl rfl
          · right
            refine ⟨by simp; omega, ?_, ?_⟩
            · simp [hlt, hR]
            · simp [hlt, hL]
        · intro I hI hIR
          rcases List.mem_append.mp hI with h1 | h2
          · exact hmax I h1 hIR
          · simp only [List.mem_singleton] at h2; subst h2
            by_contra hlt
            exact hc ⟨hIR, by omega⟩
        · exact hex
  obtain ⟨I0, hI0, hI0R⟩ := maxEnd_mem_of_ne_nil hne hwf
  exact haux 0 0 0 [] eqs rfl (Or.inl rfl) (by simp) ⟨I0, hI0, hI0R, (hwf I0 hI0).2⟩

private def canMerge (I1 I2 : Interval) : Bool :=
  let (a1, b1, L1) := I1
  let (a2, b2, L2) := I2
  decide ((a1 ≤ a2 ∧ b1 - a1 ≤ L2) ∨ (a2 ≤ a1 ∧ b2 - a2 ≤ L1))

private def mergePair (R : ℕ) (I1 I2 : Interval) : Interval :=
  let (a1, b1, _) := I1
  let (a2, b2, _) := I2
  let am := min a1 a2
  let g := Nat.gcd (b1 - a1) (b2 - a2)
  (am, am + g, R - (am + g))

private def findMergeIdxAux (R : ℕ) (cIdx : ℕ) (Ic : Interval) : ℕ → List Interval → Option ℕ
  | _, [] => none
  | idx, I :: rest =>
    if idx ≠ cIdx ∧ I.2.1 + I.2.2 = R ∧ canMerge Ic I then some idx
    else findMergeIdxAux R cIdx Ic (idx + 1) rest

private lemma findMergeIdxAux_spec (R cIdx : ℕ) (Ic : Interval) :
    ∀ (base : ℕ) (l : List Interval),
      (∀ mIdx, findMergeIdxAux R cIdx Ic base l = some mIdx →
        base ≤ mIdx ∧ ∃ hlt : mIdx - base < l.length,
          mIdx ≠ cIdx ∧
          l[mIdx - base].2.1 + l[mIdx - base].2.2 = R ∧
          canMerge Ic l[mIdx - base] = true) ∧
      (findMergeIdxAux R cIdx Ic base l = none →
        ∀ (i : ℕ) (hlt : i < l.length),
          base + i ≠ cIdx → l[i].2.1 + l[i].2.2 = R → canMerge Ic l[i] = false) := by
  intro base l
  induction l generalizing base with
  | nil =>
    exact ⟨(fun _ h => by cases h), (fun _ _ hlt => by simp at hlt)⟩
  | cons x t ih =>
    constructor
    · intro mIdx h
      simp only [findMergeIdxAux] at h
      by_cases hc : base ≠ cIdx ∧ x.2.1 + x.2.2 = R ∧ canMerge Ic x = true
      · rw [if_pos hc] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨le_rfl, ⟨by simp, hc.1, by simpa using hc.2.1, by simpa using hc.2.2⟩⟩
      · rw [if_neg hc] at h
        obtain ⟨hge, hlt, hne, hR, hcm⟩ := (ih (base + 1)).1 mIdx h
        have hsub : mIdx - base = (mIdx - (base + 1)) + 1 := by omega
        refine ⟨by omega, ⟨by simp; omega, hne, ?_, ?_⟩⟩
        · simpa [hsub] using hR
        · simpa [hsub] using hcm
    · intro h i hlt hne hR
      simp only [findMergeIdxAux] at h
      by_cases hc : base ≠ cIdx ∧ x.2.1 + x.2.2 = R ∧ canMerge Ic x = true
      · rw [if_pos hc] at h; cases h
      · rw [if_neg hc] at h
        cases i with
        | zero =>
          cases hcm : canMerge Ic x with
          | false => simpa using hcm
          | true =>
            exfalso
            exact hc ⟨by simpa using hne, by simpa using hR, hcm⟩
        | succ i' =>
          have := (ih (base + 1)).2 h i' (by simp at hlt; omega) (by omega) (by simpa using hR)
          simpa using this

private def transferPt (as_ bs_ : ℕ) (pt : Point) : Point :=
  let (q, c) := pt
  if bs_ ≤ q then (as_ + (q - as_) % (bs_ - as_), c) else (q, c)

private def transferInt (as_ bs_ : ℕ) (J : Interval) : Option Interval :=
  let (a, b, L) := J
  let ps := bs_ - as_
  let bp := as_ + (b - as_) % ps
  let ap := if bs_ ≤ a then as_ + (a - as_) % ps else a
  if ap = bp then none
  else if ap < bp then some (ap, bp, L)
  else some (bp, ap, L)

private def removeTwo (i1 i2 : ℕ) (l : List Interval) : List Interval :=
  (l.zipIdx).filterMap fun (I, idx) => if idx = i1 ∨ idx = i2 then none else some I

private def ripsStep (eqs : List Interval) (pts : List Point) :
    Bool ⊕ (List Interval × List Point) :=
  if eqs.isEmpty then
    .inl (!hasConflict pts)
  else
    let R := maxEnd eqs
    let hiPts := pts.filter (fun p => decide (R ≤ p.1))
    if hasConflict hiPts then
      .inl false
    else
      let loPts := pts.filter (fun p => decide (p.1 < R))
      let cIdx := findCarrierIdx R eqs
      let Ic := eqs.getD cIdx (0, 0, 0)
      match findMergeIdxAux R cIdx Ic 0 eqs with
      | some mIdx =>
        let Im := eqs.getD mIdx (0, 0, 0)
        let eqs' := mergePair R Ic Im :: removeTwo cIdx mIdx eqs
        .inr (eqs', loPts)
      | none =>
        let (as_, bs_, _) := Ic
        let pts' := loPts.map (transferPt as_ bs_)
        let eqsMoved := (eqs.zipIdx).filterMap fun (I, idx) =>
          if idx = cIdx then none
          else if I.2.1 + I.2.2 = R then transferInt as_ bs_ I
          else some I
        let rOther := max bs_ (maxEnd eqsMoved)
        let eqs' := (eqs.zipIdx).filterMap fun (I, idx) =>
          if idx = cIdx then
            if bs_ < rOther then some (as_, bs_, rOther - bs_) else none
          else if I.2.1 + I.2.2 = R then transferInt as_ bs_ I
          else some I
        .inr (eqs', pts')

private def ripsRun : ℕ → List Interval → List Point → Bool
  | 0, _, _ => false
  | fuel + 1, eqs, pts =>
    match ripsStep eqs pts with
    | .inl res => res
    | .inr (eqs', pts') => ripsRun fuel eqs' pts'

/-! ### 1.5 Exact Correctness of `ripsStep` via Colorings (`Satisfies`) -/

private lemma periodic_of_interval {f : ℕ → Bool} {a b L : ℕ}
    (hab : a < b) (hI : ∀ t < L, f (a + t) = f (b + t)) :
    ∀ x, a ≤ x → x < b + L → f x = f (a + (x - a) % (b - a)) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hax hxR
    by_cases hxb : x < b
    · have hmod : (x - a) % (b - a) = x - a := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      congr 1; omega
    · have hge : b ≤ x := by omega
      have ht : x - b < L := by omega
      have heq1 : f (a + (x - b)) = f (b + (x - b)) := hI (x - b) ht
      have hxb_eq : b + (x - b) = x := by omega
      rw [hxb_eq] at heq1
      have hlt1 : a + (x - b) < x := by omega
      have hrec := ih (a + (x - b)) hlt1 (by omega) (by omega)
      rw [← heq1, hrec]
      congr 1
      have hsub : a + (x - b) - a = (x - a) - (b - a) := by omega
      rw [hsub]
      have hmod : (x - a) % (b - a) = ((x - a) - (b - a)) % (b - a) := by
        have h1 : x - a = ((x - a) - (b - a)) + (b - a) := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
      omega

private lemma periodic_step_mul {f : ℕ → Bool} {a R g : ℕ}
    (hg : 0 < g) (hper : ∀ t < R - (a + g), f (a + t) = f (a + g + t)) :
    ∀ k x, a ≤ x → x + k * g < R → f x = f (x + k * g) := by
  intro k
  induction k with
  | zero => intro x _ _; simp
  | succ k ih =>
    intro x hax hlt
    have hk : (k + 1) * g = k * g + g := by ring
    have h1 := ih x hax (by omega)
    have h2 := hper (x + k * g - a) (by omega)
    have heq1 : a + (x + k * g - a) = x + k * g := by omega
    have heq2 : a + g + (x + k * g - a) = x + (k + 1) * g := by omega
    rw [heq1, heq2] at h2
    exact h1.trans h2

private lemma bezout_nat_pos (p1 p2 : ℕ) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    ∃ u v : ℕ, u * p2 = v * p1 + Nat.gcd p1 p2 := by
  have hbez := Nat.gcd_eq_gcd_ab p1 p2
  -- p1 * a + p2 * b = g in ℤ; shift b upward by a multiple of p1 so it is ≥ p1
  set a : ℤ := Nat.gcdA p1 p2
  set b : ℤ := Nat.gcdB p1 p2
  set g : ℕ := Nat.gcd p1 p2
  set k : ℤ := Int.natAbs b + 1
  set uZ : ℤ := b + k * (p1 : ℤ)
  set vZ : ℤ := k * (p2 : ℤ) - a
  have huGe : (p1 : ℤ) ≤ uZ := by
    dsimp only [uZ, k]
    have h1 : -(Int.natAbs b : ℤ) ≤ b := by omega
    have h2 : (1 : ℤ) ≤ (p1 : ℤ) := by omega
    nlinarith
  have huPos : 0 ≤ uZ := by omega
  have heqZ : uZ * (p2 : ℤ) = vZ * (p1 : ℤ) + (g : ℤ) := by
    dsimp only [uZ, vZ, g]
    rw [hbez]
    ring
  have hvPos : 0 ≤ vZ := by
    have hp2Z : (1 : ℤ) ≤ (p2 : ℤ) := by omega
    have h1 : (p1 : ℤ) ≤ uZ * (p2 : ℤ) := by nlinarith
    have h2 : (g : ℤ) ≤ (p1 : ℤ) := by
      have : g ≤ p1 := Nat.le_of_dvd hp1 (Nat.gcd_dvd_left p1 p2)
      exact_mod_cast this
    have h3 : (p1 : ℤ) > 0 := by exact_mod_cast hp1
    nlinarith
  refine ⟨uZ.toNat, vZ.toNat, ?_⟩
  have hu : (uZ.toNat : ℤ) = uZ := Int.toNat_of_nonneg huPos
  have hv : (vZ.toNat : ℤ) = vZ := Int.toNat_of_nonneg hvPos
  exact_mod_cast (by push_cast; rw [hu, hv]; exact heqZ : ((uZ.toNat * p2 : ℕ) : ℤ) = ((vZ.toNat * p1 + g : ℕ) : ℤ))

private lemma periodic_merge_iff (f : ℕ → Bool) {R a1 b1 L1 a2 b2 L2 : ℕ}
    (h1 : a1 < b1) (h2 : a2 < b2) (hR1 : b1 + L1 = R) (hR2 : b2 + L2 = R)
    (ha : a1 ≤ a2) (hL : b1 - a1 ≤ L2) :
    ((∀ t < L1, f (a1 + t) = f (b1 + t)) ∧ (∀ t < L2, f (a2 + t) = f (b2 + t))) ↔
    (∀ t < R - (a1 + Nat.gcd (b1 - a1) (b2 - a2)),
      f (a1 + t) = f (a1 + Nat.gcd (b1 - a1) (b2 - a2) + t)) := by
  set p1 := b1 - a1
  set p2 := b2 - a2
  set g := Nat.gcd p1 p2
  have hp1 : 0 < p1 := by omega
  have hp2 : 0 < p2 := by omega
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_left p2 hp1
  constructor
  · rintro ⟨hI1, hI2⟩
    have hper1 := periodic_of_interval h1 hI1
    have hshift : ∀ r < p1, f (a1 + r) = f (a1 + (r + p2) % p1) := by
      intro r hr
      -- Choose t < p1 ≤ L2 so that (a2 + t - a1) % p1 = r
      set rem := (a2 - a1) % p1
      have hrem : rem < p1 := Nat.mod_lt _ hp1
      set t := if rem ≤ r then r - rem else r + p1 - rem
      have ht_lt : t < p1 := by dsimp only [t]; split_ifs <;> omega
      have ht_L2 : t < L2 := lt_of_lt_of_le ht_lt hL
      have hmod1 : (a2 + t - a1) % p1 = r := by
        have hsplit : a2 + t - a1 = (a2 - a1) + t := by omega
        rw [hsplit, Nat.add_mod]
        dsimp only [t, rem] at ht_lt hrem ⊢
        split_ifs with hle
        · have : (a2 - a1) % p1 + (r - (a2 - a1) % p1) = r := by omega
          rw [Nat.mod_eq_of_lt (by omega : r - (a2 - a1) % p1 < p1), this, Nat.mod_eq_of_lt hr]
        · have h1' : (r + p1 - (a2 - a1) % p1) % p1 = r + p1 - (a2 - a1) % p1 :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1']
          have h2' : (a2 - a1) % p1 + (r + p1 - (a2 - a1) % p1) = r + p1 := by omega
          rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      have hmod2 : (b2 + t - a1) % p1 = (r + p2) % p1 := by
        have hsplit : b2 + t - a1 = (a2 + t - a1) + p2 := by omega
        rw [hsplit, Nat.add_mod, hmod1, Nat.add_mod r p2, Nat.mod_eq_of_lt hr]
      have hf1 : f (a2 + t) = f (a1 + r) := by
        have := hper1 (a2 + t) (by omega) (by omega)
        rw [hmod1] at this; exact this
      have hf2 : f (b2 + t) = f (a1 + (r + p2) % p1) := by
        have := hper1 (b2 + t) (by omega) (by omega)
        rw [hmod2] at this; exact this
      rw [← hf1, hI2 t ht_L2, hf2]
    have hshiftMul : ∀ u r, r < p1 → f (a1 + r) = f (a1 + (r + u * p2) % p1) := by
      intro u
      induction u with
      | zero => intro r hr; simp [Nat.mod_eq_of_lt hr]
      | succ u ih =>
        intro r hr
        have h1' := ih r hr
        have h2' := hshift ((r + u * p2) % p1) (Nat.mod_lt _ hp1)
        have hmod : ((r + u * p2) % p1 + p2) % p1 = (r + (u + 1) * p2) % p1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; ring
        rw [hmod] at h2'
        exact h1'.trans h2'
    obtain ⟨u, v, huv⟩ := bezout_nat_pos p1 p2 hp1 hp2
    have hshiftG : ∀ r < p1, f (a1 + r) = f (a1 + (r + g) % p1) := by
      intro r hr
      have := hshiftMul u r hr
      have hmod : (r + u * p2) % p1 = (r + g) % p1 := by
        rw [huv]
        have hre : r + (v * p1 + g) = (r + g) + v * p1 := by ring
        rw [hre, Nat.add_mul_mod_self_right]
      rwa [hmod] at this
    intro t ht
    have hlt1 : a1 + t < b1 + L1 := by omega
    have hlt2 : a1 + g + t < b1 + L1 := by omega
    rw [hper1 (a1 + t) (by omega) hlt1, hper1 (a1 + g + t) (by omega) hlt2]
    have hsub1 : a1 + t - a1 = t := by omega
    have hsub2 : a1 + g + t - a1 = t + g := by omega
    rw [hsub1, hsub2]
    have h1' := hshiftG (t % p1) (Nat.mod_lt _ hp1)
    have hmod : (t % p1 + g) % p1 = (t + g) % p1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rwa [hmod] at h1'
  · intro hIg
    have hmul := periodic_step_mul hgPos hIg
    obtain ⟨k1, hk1⟩ := Nat.gcd_dvd_left p1 p2
    obtain ⟨k2, hk2⟩ := Nat.gcd_dvd_right p1 p2
    constructor
    · intro t ht
      have := hmul k1 (a1 + t) (by omega) (by rw [mul_comm, ← hk1]; omega)
      have hb : a1 + t + k1 * g = b1 + t := by rw [mul_comm k1 g, ← hk1]; omega
      rwa [hb] at this
    · intro t ht
      have := hmul k2 (a2 + t) (by omega) (by rw [mul_comm, ← hk2]; omega)
      have hb : a2 + t + k2 * g = b2 + t := by rw [mul_comm k2 g, ← hk2]; omega
      rwa [hb] at this

private lemma removeTwo_mem (i1 i2 : ℕ) (l : List Interval) (I : Interval) :
    I ∈ removeTwo i1 i2 l ↔
      ∃ (j : ℕ) (hj : j < l.length), j ≠ i1 ∧ j ≠ i2 ∧ l[j] = I := by
  unfold removeTwo
  simp only [List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨J, j⟩, hj, hf⟩
    dsimp only at hj hf
    by_cases hc : j = i1 ∨ j = i2
    · rw [if_pos hc] at hf; cases hf
    · rw [if_neg hc, Option.some.injEq] at hf
      subst hf
      obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hj
      exact ⟨j, hlt, fun h => hc (Or.inl h), fun h => hc (Or.inr h), hval⟩
  · rintro ⟨j, hlt, h1, h2, rfl⟩
    refine ⟨(l[j], j), ?_, ?_⟩
    · simp [hlt]
    · simp [h1, h2]

private lemma removeTwo_length {i1 i2 : ℕ} {l : List Interval}
    (h1 : i1 < l.length) (h2 : i2 < l.length) (hne : i1 ≠ i2) :
    (removeTwo i1 i2 l).length + 2 = l.length := by
  have hkeep : ∀ (zs : List Interval) (c : ℕ), i1 < c → i2 < c →
      ((zs.zipIdx c).filterMap fun p => if p.2 = i1 ∨ p.2 = i2 then none else some p.1).length = zs.length := by
    intro zs
    induction zs with
    | nil => intro _ _ _; rfl
    | cons z zt ihz =>
      intro c hc1 hc2
      simp only [List.zipIdx_cons, List.filterMap_cons, if_neg (by omega : ¬(c = i1 ∨ c = i2)),
        List.length_cons, ihz (c + 1) (by omega) (by omega)]
  have hone : ∀ (j : ℕ) (ys : List Interval) (b : ℕ),
      (j = i1 ∧ i2 < b ∨ j = i2 ∧ i1 < b) → b ≤ j → j < b + ys.length →
      ((ys.zipIdx b).filterMap fun p => if p.2 = i1 ∨ p.2 = i2 then none else some p.1).length + 1 = ys.length := by
    intro j ys
    induction ys with
    | nil => intro b _ _ hlt; simp at hlt; omega
    | cons y yt ihy =>
      intro b hcond hle hlt
      simp only [List.zipIdx_cons, List.filterMap_cons, List.length_cons]
      by_cases hbj : b = j
      · have hhit : b = i1 ∨ b = i2 := by
          rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl hbj
          · exact Or.inr hbj
        simp only [if_pos hhit]
        rw [hkeep yt (b + 1) (by rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
            (by rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)]
      · have hmiss : ¬(b = i1 ∨ b = i2) := by rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        simp only [if_neg hmiss, List.length_cons]
        simp only [List.length_cons] at hlt
        have := ihy (b + 1) (by
          rcases hcond with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl ⟨h1', by omega⟩
          · exact Or.inr ⟨h1', by omega⟩) (by omega) (by omega)
        omega
  have htwo : ∀ (xs : List Interval) (b : ℕ),
      b ≤ i1 → i1 < b + xs.length → b ≤ i2 → i2 < b + xs.length →
      ((xs.zipIdx b).filterMap fun p => if p.2 = i1 ∨ p.2 = i2 then none else some p.1).length + 2 = xs.length := by
    intro xs
    induction xs with
    | nil => intro b h1' h2' _ _; simp at h2'; omega
    | cons x xt ihx =>
      intro b hb1 hl1 hb2 hl2
      simp only [List.zipIdx_cons, List.filterMap_cons, List.length_cons] at hl1 hl2 ⊢
      by_cases hbi1 : b = i1
      · simp only [if_pos (Or.inl hbi1)]
        have := hone i2 xt (b + 1) (Or.inr ⟨rfl, by omega⟩) (by omega) (by omega)
        omega
      · by_cases hbi2 : b = i2
        · simp only [if_pos (Or.inr hbi2)]
          have := hone i1 xt (b + 1) (Or.inl ⟨rfl, by omega⟩) (by omega) (by omega)
          omega
        · simp only [if_neg (by omega : ¬(b = i1 ∨ b = i2)), List.length_cons]
          have := ihx (b + 1) (by omega) (by omega) (by omega) (by omega)
          omega
  simpa [removeTwo] using htwo l 0 (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)

private lemma transferInt_wf {as_ bs_ : ℕ} (hab : as_ < bs_) (J : Interval) (hJ : J.1 < J.2.1 ∧ 0 < J.2.2) :
    ∀ J', transferInt as_ bs_ J = some J' → J'.1 < J'.2.1 ∧ 0 < J'.2.2 ∧ J'.2.1 < bs_ ∧ J'.2.2 = J.2.2 := by
  rcases J with ⟨a, b, L⟩
  intro J' h
  simp only [transferInt] at h
  have hps : 0 < bs_ - as_ := by omega
  set bp := as_ + (b - as_) % (bs_ - as_)
  set ap := if bs_ ≤ a then as_ + (a - as_) % (bs_ - as_) else a
  have hbp : bp < bs_ := by have := Nat.mod_lt (b - as_) hps; dsimp only [bp]; omega
  have hap : ap < bs_ := by
    dsimp only [ap]
    split_ifs with hle
    · have := Nat.mod_lt (a - as_) hps; omega
    · omega
  change (if ap = bp then none else if ap < bp then some (ap, bp, L) else some (bp, ap, L)) = some J' at h
  by_cases h1 : ap = bp
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : ap < bp
    · rw [if_pos h2, Option.some.injEq] at h; subst h
      exact ⟨h2, hJ.2, hbp, rfl⟩
    · rw [if_neg h2, Option.some.injEq] at h; subst h
      dsimp only
      exact ⟨by omega, hJ.2, hap, rfl⟩

private lemma ripsStep_spec {eqs : List Interval} {pts : List Point} {D : ℕ}
    (hwf : EqsWF eqs)
    (hDe : ∀ I ∈ eqs, I.2.1 + I.2.2 ≤ D)
    (hDp : ∀ p ∈ pts, p.1 < D) :
    match ripsStep eqs pts with
    | .inl res => (res = true ↔ ∃ f : ℕ → Bool, Satisfies f eqs pts)
    | .inr (eqs', pts') =>
      EqsWF eqs' ∧
      eqs'.length ≤ eqs.length ∧
      pts'.length ≤ pts.length ∧
      (∀ I ∈ eqs', I.2.1 + I.2.2 ≤ D) ∧
      (∀ p ∈ pts', p.1 < D) ∧
      ((∃ f : ℕ → Bool, Satisfies f eqs pts) ↔ (∃ f : ℕ → Bool, Satisfies f eqs' pts')) := by
  unfold ripsStep
  by_cases hempty : eqs.isEmpty
  · rw [if_pos hempty]
    have hnil : eqs = [] := List.isEmpty_iff.mp hempty
    subst hnil
    simp only [Bool.not_eq_true']
    constructor
    · intro hnc
      refine ⟨fun x => decide ((x, true) ∈ pts), by simp, ?_⟩
      rintro ⟨q, c⟩ hmem
      cases c with
      | true => simp [hmem]
      | false =>
        simp only [decide_eq_false_iff_not]
        intro htrue
        have hconf : hasConflict pts = true := (hasConflict_iff pts).mpr ⟨q, hmem, htrue⟩
        rw [hconf] at hnc; cases hnc
    · rintro ⟨f, _, hfpts⟩
      cases hc : hasConflict pts with
      | false => rfl
      | true =>
        obtain ⟨x, h1, h2⟩ := (hasConflict_iff pts).mp hc
        have e1 := hfpts (x, false) h1
        have e2 := hfpts (x, true) h2
        rw [e1] at e2; cases e2
  · rw [if_neg hempty]
    have hne : eqs ≠ [] := fun h => by subst h; simp at hempty
    set R := maxEnd eqs
    have hRleD : R ≤ D := maxEnd_le_of_all hDe
    set hiPts := pts.filter (fun p => decide (R ≤ p.1))
    set loPts := pts.filter (fun p => decide (p.1 < R))
    have hdropIff : hasConflict hiPts = false →
        ((∃ f, Satisfies f eqs pts) ↔ (∃ f, Satisfies f eqs loPts)) := by
      intro hnc
      constructor
      · rintro ⟨f, hfE, hfP⟩
        exact ⟨f, hfE, fun p hp => hfP p (List.mem_filter.mp hp).1⟩
      · rintro ⟨f, hfE, hfP⟩
        let f' : ℕ → Bool := fun x => if x < R then f x else decide ((x, true) ∈ hiPts)
        refine ⟨f', ?_, ?_⟩
        · intro I hI t ht
          have hIR : I.2.1 + I.2.2 ≤ R := maxEnd_ge_mem eqs I hI
          have hIwf := hwf I hI
          have h1 : I.1 + t < R := by omega
          have h2 : I.2.1 + t < R := by omega
          simp only [f', if_pos h1, if_pos h2]
          exact hfE I hI t ht
        · rintro ⟨q, c⟩ hmem
          by_cases hqR : q < R
          · simp only [f', if_pos hqR]
            exact hfP (q, c) (List.mem_filter.mpr ⟨hmem, decide_eq_true hqR⟩)
          · simp only [f', if_neg hqR]
            have hhi : (q, c) ∈ hiPts := List.mem_filter.mpr ⟨hmem, decide_eq_true (by omega)⟩
            cases c with
            | true => simp [hhi]
            | false =>
              simp only [decide_eq_false_iff_not]
              intro htrue
              have hc : hasConflict hiPts = true := (hasConflict_iff hiPts).mpr ⟨q, hhi, htrue⟩
              rw [hc] at hnc; cases hnc
    by_cases hconf : hasConflict hiPts = true
    · rw [if_pos hconf]
      simp only [Bool.false_eq_true, false_iff, not_exists]
      rintro f ⟨_, hfP⟩
      obtain ⟨x, h1, h2⟩ := (hasConflict_iff hiPts).mp hconf
      have e1 := hfP (x, false) (List.mem_filter.mp h1).1
      have e2 := hfP (x, true) (List.mem_filter.mp h2).1
      rw [e1] at e2; cases e2
    · have hconfFalse : hasConflict hiPts = false := Bool.eq_false_iff.mpr hconf
      rw [if_neg hconf]
      dsimp only
      set cIdx := findCarrierIdx R eqs
      obtain ⟨hcLt, hcR, hcMax⟩ := findCarrierIdx_spec hne hwf
      have hIcEq : eqs.getD cIdx (0, 0, 0) = eqs[cIdx] := List.getD_eq_getElem eqs (0, 0, 0) hcLt
      set Ic := eqs.getD cIdx (0, 0, 0)
      have hIcMem : Ic ∈ eqs := by rw [hIcEq]; exact List.getElem_mem hcLt
      have hIcWf : Ic.1 < Ic.2.1 ∧ 0 < Ic.2.2 := hwf Ic hIcMem
      have hIcR : Ic.2.1 + Ic.2.2 = R := by rw [hIcEq]; exact hcR
      cases hfm : findMergeIdxAux R cIdx Ic 0 eqs with
      | some mIdx =>
        dsimp only
        obtain ⟨_, hmLt, hmNe, hmR, hmCan⟩ := (findMergeIdxAux_spec R cIdx Ic 0 eqs).1 mIdx hfm
        simp only [Nat.sub_zero] at hmLt hmR hmCan
        have hImEq : eqs.getD mIdx (0, 0, 0) = eqs[mIdx] := List.getD_eq_getElem eqs (0, 0, 0) hmLt
        set Im := eqs.getD mIdx (0, 0, 0)
        have hImMem : Im ∈ eqs := by rw [hImEq]; exact List.getElem_mem hmLt
        have hImWf : Im.1 < Im.2.1 ∧ 0 < Im.2.2 := hwf Im hImMem
        have hImR : Im.2.1 + Im.2.2 = R := by rw [hImEq]; exact hmR
        have hcan : (Ic.1 ≤ Im.1 ∧ Ic.2.1 - Ic.1 ≤ Im.2.2) ∨ (Im.1 ≤ Ic.1 ∧ Im.2.1 - Im.1 ≤ Ic.2.2) := by
          unfold canMerge at hmCan
          simpa [hImEq] using hmCan
        set Imrg := mergePair R Ic Im
        have hImrgWf : Imrg.1 < Imrg.2.1 ∧ 0 < Imrg.2.2 ∧ Imrg.2.1 + Imrg.2.2 = R := by
          rcases Ic with ⟨a1, b1, L1⟩
          rcases Im with ⟨a2, b2, L2⟩
          dsimp only [Imrg, mergePair] at hIcWf hImWf hIcR hImR ⊢
          have hgPos : 0 < Nat.gcd (b1 - a1) (b2 - a2) := Nat.gcd_pos_of_pos_left _ (by omega)
          have hgLe1 : Nat.gcd (b1 - a1) (b2 - a2) ≤ b1 - a1 :=
            Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
          have hgLe2 : Nat.gcd (b1 - a1) (b2 - a2) ≤ b2 - a2 :=
            Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
          refine ⟨by omega, ?_, ?_⟩
          · by_cases hle : a1 ≤ a2
            · rw [min_eq_left hle]; omega
            · rw [min_eq_right (by omega)]; omega
          · by_cases hle : a1 ≤ a2
            · rw [min_eq_left hle]; omega
            · rw [min_eq_right (by omega)]; omega
        have hlen2 : (removeTwo cIdx mIdx eqs).length + 2 = eqs.length :=
          removeTwo_length hcLt hmLt hmNe.symm
        refine ⟨?_, ?_, List.length_filter_le _ _, ?_, ?_, ?_⟩
        · intro I hI
          rcases List.mem_cons.mp hI with rfl | hI'
          · exact ⟨hImrgWf.1, hImrgWf.2.1⟩
          · obtain ⟨j, hj, _, _, rfl⟩ := (removeTwo_mem cIdx mIdx eqs I).mp hI'
            exact hwf _ (List.getElem_mem hj)
        · simp only [List.length_cons]; omega
        · intro I hI
          rcases List.mem_cons.mp hI with rfl | hI'
          · rw [hImrgWf.2.2]; exact hRleD
          · obtain ⟨j, hj, _, _, rfl⟩ := (removeTwo_mem cIdx mIdx eqs I).mp hI'
            exact hDe _ (List.getElem_mem hj)
        · intro p hp
          exact hDp p (List.mem_filter.mp hp).1
        · rw [hdropIff hconfFalse]
          constructor
          · rintro ⟨f, hfE, hfP⟩
            refine ⟨f, ?_, hfP⟩
            intro I hI t ht
            rcases List.mem_cons.mp hI with rfl | hI'
            · rcases Ic with ⟨a1, b1, L1⟩
              rcases Im with ⟨a2, b2, L2⟩
              dsimp only [Imrg, mergePair] at ht ⊢
              rcases hcan with ⟨ha, hL⟩ | ⟨ha, hL⟩
              · rw [min_eq_left ha] at ht ⊢
                exact (periodic_merge_iff f hIcWf.1 hImWf.1 hIcR hImR ha hL).mp
                  ⟨hfE _ hIcMem, hfE _ hImMem⟩ t ht
              · rw [min_eq_right ha, Nat.gcd_comm] at ht ⊢
                exact (periodic_merge_iff f hImWf.1 hIcWf.1 hImR hIcR ha hL).mp
                  ⟨hfE _ hImMem, hfE _ hIcMem⟩ t ht
            · obtain ⟨j, hj, _, _, rfl⟩ := (removeTwo_mem cIdx mIdx eqs I).mp hI'
              exact hfE _ (List.getElem_mem hj) t ht
          · rintro ⟨f, hfE, hfP⟩
            have hMrg := hfE Imrg (by simp)
            have hBoth : (∀ t < Ic.2.2, f (Ic.1 + t) = f (Ic.2.1 + t)) ∧
                         (∀ t < Im.2.2, f (Im.1 + t) = f (Im.2.1 + t)) := by
              rcases Ic with ⟨a1, b1, L1⟩
              rcases Im with ⟨a2, b2, L2⟩
              dsimp only [Imrg, mergePair] at hMrg
              rcases hcan with ⟨ha, hL⟩ | ⟨ha, hL⟩
              · rw [min_eq_left ha] at hMrg
                exact (periodic_merge_iff f hIcWf.1 hImWf.1 hIcR hImR ha hL).mpr hMrg
              · rw [min_eq_right ha, Nat.gcd_comm] at hMrg
                have := (periodic_merge_iff f hImWf.1 hIcWf.1 hImR hIcR ha hL).mpr hMrg
                exact ⟨this.2, this.1⟩
            refine ⟨f, ?_, hfP⟩
            intro I hI t ht
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hI
            by_cases hj1 : j = cIdx
            · subst hj1; rw [← hIcEq]; exact hBoth.1 t (by rwa [hIcEq])
            · by_cases hj2 : j = mIdx
              · subst hj2; rw [← hImEq]; exact hBoth.2 t (by rwa [hImEq])
              · exact hfE eqs[j] (by
                  apply List.mem_cons_of_mem
                  exact (removeTwo_mem cIdx mIdx eqs eqs[j]).mpr ⟨j, hj, hj1, hj2, rfl⟩) t ht
      | none =>
        dsimp only
        rcases hIcDef : Ic with ⟨as_, bs_, Ls_⟩
        rw [hIcDef] at hIcWf hIcR
        dsimp only at hIcWf hIcR
        set pts' := loPts.map (transferPt as_ bs_)
        set eqsMoved := (eqs.zipIdx).filterMap fun (I, idx) =>
          if idx = cIdx then none
          else if I.2.1 + I.2.2 = R then transferInt as_ bs_ I
          else some I
        set rOther := max bs_ (maxEnd eqsMoved)
        set eqs' := (eqs.zipIdx).filterMap fun (I, idx) =>
          if idx = cIdx then
            if bs_ < rOther then some (as_, bs_, rOther - bs_) else none
          else if I.2.1 + I.2.2 = R then transferInt as_ bs_ I
          else some I
        have hMovedMem : ∀ I ∈ eqsMoved,
            I.1 < I.2.1 ∧ 0 < I.2.2 ∧ I.2.1 + I.2.2 < R := by
          intro I hI
          simp only [eqsMoved, List.mem_filterMap, List.mem_zipIdx_iff_getElem?] at hI
          rcases hI with ⟨⟨J, j⟩, hj, hf⟩
          obtain ⟨hlt, hJeq⟩ := List.getElem?_eq_some_iff.mp (by simpa using hj)
          have hJmem : J ∈ eqs := hJeq ▸ List.getElem_mem hlt
          have hJwf : J.1 < J.2.1 ∧ 0 < J.2.2 := hwf J hJmem
          dsimp only at hf
          by_cases h1 : j = cIdx
          · rw [if_pos h1] at hf; cases hf
          · rw [if_neg h1] at hf
            by_cases h2 : J.2.1 + J.2.2 = R
            · rw [if_pos h2] at hf
              obtain ⟨ha, hL, hb, hLeq⟩ := transferInt_wf hIcWf.1 J hJwf I hf
              have hJmax : J.2.2 ≤ Ls_ := by
                have := hcMax J hJmem h2
                rw [← hIcEq, hIcDef] at this; exact this
              exact ⟨ha, hL, by omega⟩
            · rw [if_neg h2, Option.some.injEq] at hf; subst hf
              have hle := maxEnd_ge_mem eqs J hJmem
              exact ⟨hJwf.1, hJwf.2, by omega⟩
        have hrOtherLt : rOther < R := by
          dsimp only [rOther]
          apply max_lt (by omega)
          by_cases hm : eqsMoved = []
          · simp [hm, maxEnd]; omega
          · obtain ⟨I, hI, hIR⟩ := maxEnd_mem_of_ne_nil hm (fun I hI => ⟨(hMovedMem I hI).1, (hMovedMem I hI).2.1⟩)
            rw [← hIR]
            exact (hMovedMem I hI).2.2
        have heqs'Mem : ∀ I ∈ eqs',
            I.1 < I.2.1 ∧ 0 < I.2.2 ∧ I.2.1 + I.2.2 ≤ rOther := by
          intro I hI
          simp only [eqs', List.mem_filterMap, List.mem_zipIdx_iff_getElem?] at hI
          rcases hI with ⟨⟨J, j⟩, hj, hf⟩
          dsimp only at hf
          by_cases h1 : j = cIdx
          · rw [if_pos h1] at hf
            by_cases h2 : bs_ < rOther
            · rw [if_pos h2, Option.some.injEq] at hf; subst hf
              dsimp only
              exact ⟨hIcWf.1, by omega, by omega⟩
            · rw [if_neg h2] at hf; cases hf
          · rw [if_neg h1] at hf
            by_cases h3 : J.2.1 + J.2.2 = R
            · rw [if_pos h3] at hf
              have hInM : I ∈ eqsMoved := by
                simp only [eqsMoved, List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
                exact ⟨(J, j), hj, by simp [h1, h3, hf]⟩
              exact ⟨(hMovedMem I hInM).1, (hMovedMem I hInM).2.1,
                le_trans (maxEnd_ge_mem eqsMoved I hInM) (le_max_right _ _)⟩
            · rw [if_neg h3, Option.some.injEq] at hf; subst hf
              have hInM : J ∈ eqsMoved := by
                simp only [eqsMoved, List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
                exact ⟨(J, j), hj, by simp [h1, h3]⟩
              exact ⟨(hMovedMem J hInM).1, (hMovedMem J hInM).2.1,
                le_trans (maxEnd_ge_mem eqsMoved J hInM) (le_max_right _ _)⟩
        have hpts'Lt : ∀ p ∈ pts', p.1 < bs_ := by
          intro p hp
          obtain ⟨⟨q, c⟩, hq, rfl⟩ := List.mem_map.mp hp
          simp only [transferPt]
          split_ifs with hle
          · have := Nat.mod_lt (q - as_) (by omega : 0 < bs_ - as_); omega
          · omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro I hI; exact ⟨(heqs'Mem I hI).1, (heqs'Mem I hI).2.1⟩
        · calc eqs'.length ≤ (eqs.zipIdx).length := List.length_filterMap_le _ _
            _ = eqs.length := List.length_zipIdx
        · simp only [pts', List.length_map]; exact List.length_filter_le _ _
        · intro I hI; exact le_trans (heqs'Mem I hI).2.2 (by omega)
        · intro p hp; have := hpts'Lt p hp; omega
        · rw [hdropIff hconfFalse]
          constructor
          · rintro ⟨f, hfE, hfP⟩
            have hIcSat : ∀ t < Ls_, f (as_ + t) = f (bs_ + t) := by
              have := hfE Ic hIcMem; rwa [hIcDef] at this
            have hper := periodic_of_interval hIcWf.1 hIcSat
            refine ⟨f, ?_, ?_⟩
            · intro I hI t ht
              simp only [eqs', List.mem_filterMap, List.mem_zipIdx_iff_getElem?] at hI
              rcases hI with ⟨⟨J, j⟩, hj, hf⟩
              obtain ⟨hlt, hJeq⟩ := List.getElem?_eq_some_iff.mp (by simpa using hj)
              have hJmem : J ∈ eqs := hJeq ▸ List.getElem_mem hlt
              dsimp only at hf
              by_cases h1 : j = cIdx
              · rw [if_pos h1] at hf
                by_cases h2 : bs_ < rOther
                · rw [if_pos h2, Option.some.injEq] at hf; subst hf
                  exact hIcSat t (by dsimp only at ht; omega)
                · rw [if_neg h2] at hf; cases hf
              · rw [if_neg h1] at hf
                by_cases h3 : J.2.1 + J.2.2 = R
                · rw [if_pos h3] at hf
                  rcases J with ⟨a, b, L⟩
                  have hJwf : a < b ∧ 0 < L := hwf (a, b, L) hJmem
                  have hJsat := hfE (a, b, L) hJmem
                  have hJmax : L ≤ Ls_ := by
                    have := hcMax (a, b, L) hJmem h3
                    rw [← hIcEq, hIcDef] at this; exact this
                  have hbge : bs_ ≤ b := by dsimp only at h3; omega
                  have hps : 0 < bs_ - as_ := by omega
                  have hbShift : ∀ t < L, f (b + t) = f (as_ + (b - as_) % (bs_ - as_) + t) := by
                    intro t ht'
                    have h1' := hper (b + t) (by omega) (by dsimp only at h3; omega)
                    have h2' := hper (as_ + (b - as_) % (bs_ - as_) + t) (by omega)
                      (by have := Nat.mod_lt (b - as_) hps; omega)
                    have hm : (b + t - as_) % (bs_ - as_) = (as_ + (b - as_) % (bs_ - as_) + t - as_) % (bs_ - as_) := by
                      have e1 : b + t - as_ = (b - as_) + t := by omega
                      have e2 : as_ + (b - as_) % (bs_ - as_) + t - as_ = (b - as_) % (bs_ - as_) + t := by omega
                      rw [e1, e2, Nat.add_mod ((b - as_) % (bs_ - as_)), Nat.mod_mod, ← Nat.add_mod]
                    rw [h1', h2', hm]
                  have haShift : ∀ t < L, f (a + t) = f ((if bs_ ≤ a then as_ + (a - as_) % (bs_ - as_) else a) + t) := by
                    intro t ht'
                    split_ifs with haGe
                    · have h1' := hper (a + t) (by omega) (by dsimp only at h3; omega)
                      have h2' := hper (as_ + (a - as_) % (bs_ - as_) + t) (by omega)
                        (by have := Nat.mod_lt (a - as_) hps; omega)
                      have hm : (a + t - as_) % (bs_ - as_) = (as_ + (a - as_) % (bs_ - as_) + t - as_) % (bs_ - as_) := by
                        have e1 : a + t - as_ = (a - as_) + t := by omega
                        have e2 : as_ + (a - as_) % (bs_ - as_) + t - as_ = (a - as_) % (bs_ - as_) + t := by omega
                        rw [e1, e2, Nat.add_mod ((a - as_) % (bs_ - as_)), Nat.mod_mod, ← Nat.add_mod]
                      rw [h1', h2', hm]
                    · rfl
                  simp only [transferInt] at hf
                  set bp := as_ + (b - as_) % (bs_ - as_)
                  set ap := if bs_ ≤ a then as_ + (a - as_) % (bs_ - as_) else a
                  change (if ap = bp then none else if ap < bp then some (ap, bp, L) else some (bp, ap, L)) = some I at hf
                  by_cases h4 : ap = bp
                  · rw [if_pos h4] at hf; cases hf
                  · rw [if_neg h4] at hf
                    by_cases h5 : ap < bp
                    · rw [if_pos h5, Option.some.injEq] at hf; subst hf
                      dsimp only at ht ⊢
                      rw [← haShift t ht, hJsat t ht, hbShift t ht]
                    · rw [if_neg h5, Option.some.injEq] at hf; subst hf
                      dsimp only at ht ⊢
                      rw [← hbShift t ht, ← hJsat t ht, haShift t ht]
                · rw [if_neg h3, Option.some.injEq] at hf; subst hf
                  exact hfE J hJmem t ht
            · intro p hp
              obtain ⟨⟨q, c⟩, hq, rfl⟩ := List.mem_map.mp hp
              have hqLt : q < R := of_decide_eq_true (List.mem_filter.mp hq).2
              simp only [transferPt]
              split_ifs with hge
              · rw [← hper q (by omega) (by omega)]
                exact hfP (q, c) hq
              · exact hfP (q, c) hq
          · rintro ⟨f, hfE, hfP⟩
            -- Extend f from [0, rOther) to [0, R) periodically via I*
            let f' : ℕ → Bool := fun x =>
              if x < rOther then f x else f (as_ + (x - as_) % (bs_ - as_))
            have hps : 0 < bs_ - as_ := by omega
            have htrimSat : ∀ t < rOther - bs_, f (as_ + t) = f (bs_ + t) := by
              intro t ht
              have hlt' : bs_ < rOther := by omega
              have hmem : (as_, bs_, rOther - bs_) ∈ eqs' := by
                simp only [eqs', List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
                exact ⟨(eqs[cIdx], cIdx), by simp, by simp [hlt']⟩
              exact hfE _ hmem t ht
            have hperTrim : ∀ x, as_ ≤ x → x < rOther →
                f x = f (as_ + (x - as_) % (bs_ - as_)) :=
              fun x h1 h2 => periodic_of_interval hIcWf.1 htrimSat x h1 (by omega)
            have hIcSat' : ∀ t < Ls_, f' (as_ + t) = f' (bs_ + t) := by
              intro t ht
              by_cases h2 : bs_ + t < rOther
              · have h1 : as_ + t < rOther := by omega
                simp only [f', if_pos h1, if_pos h2]
                exact htrimSat t (by omega)
              · simp only [f', if_neg h2]
                have hmod : (bs_ + t - as_) % (bs_ - as_) = (as_ + t - as_) % (bs_ - as_) := by
                  have e1 : bs_ + t - as_ = (as_ + t - as_) + (bs_ - as_) := by omega
                  rw [e1, Nat.add_mod_right]
                rw [hmod]
                by_cases h1 : as_ + t < rOther
                · rw [if_pos h1]
                  exact hperTrim (as_ + t) (by omega) h1
                · rw [if_neg h1]
            have hper' := periodic_of_interval hIcWf.1 hIcSat'
            refine ⟨f', ?_, ?_⟩
            · intro J hJ t ht
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hJ
              by_cases hjc : j = cIdx
              · subst hjc
                rw [← hIcEq, hIcDef] at ht ⊢
                exact hIcSat' t ht
              · by_cases hjR : eqs[j].2.1 + eqs[j].2.2 = R
                · rcases hJdef : eqs[j] with ⟨a, b, L⟩
                  rw [hJdef] at ht hjR
                  dsimp only at ht hjR ⊢
                  have hJwf : a < b ∧ 0 < L := hwf (a, b, L) (hJdef ▸ List.getElem_mem hj)
                  have hJmax : L ≤ Ls_ := by
                    have := hcMax (a, b, L) (hJdef ▸ List.getElem_mem hj) hjR
                    rw [← hIcEq, hIcDef] at this; exact this
                  have hbge : bs_ ≤ b := by omega
                  set bp := as_ + (b - as_) % (bs_ - as_)
                  set ap := if bs_ ≤ a then as_ + (a - as_) % (bs_ - as_) else a
                  have hbpLt : bp < bs_ := by have := Nat.mod_lt (b - as_) hps; dsimp only [bp]; omega
                  have hapLt : ap < bs_ := by
                    dsimp only [ap]; split_ifs with hle
                    · have := Nat.mod_lt (a - as_) hps; omega
                    · omega
                  have hbShift : f' (b + t) = f' (bp + t) := by
                    have h1' := hper' (b + t) (by omega) (by omega)
                    have h2' := hper' (bp + t) (by dsimp only [bp]; omega) (by omega)
                    have hm : (b + t - as_) % (bs_ - as_) = (bp + t - as_) % (bs_ - as_) := by
                      have e1 : b + t - as_ = (b - as_) + t := by omega
                      have e2 : bp + t - as_ = (b - as_) % (bs_ - as_) + t := by dsimp only [bp]; omega
                      rw [e1, e2, Nat.add_mod ((b - as_) % (bs_ - as_)), Nat.mod_mod, ← Nat.add_mod]
                    rw [h1', h2', hm]
                  have haShift : f' (a + t) = f' (ap + t) := by
                    dsimp only [ap]
                    split_ifs with haGe
                    · have h1' := hper' (a + t) (by omega) (by omega)
                      have h2' := hper' (as_ + (a - as_) % (bs_ - as_) + t) (by omega)
                        (by have := Nat.mod_lt (a - as_) hps; omega)
                      have hm : (a + t - as_) % (bs_ - as_) = (as_ + (a - as_) % (bs_ - as_) + t - as_) % (bs_ - as_) := by
                        have e1 : a + t - as_ = (a - as_) + t := by omega
                        have e2 : as_ + (a - as_) % (bs_ - as_) + t - as_ = (a - as_) % (bs_ - as_) + t := by omega
                        rw [e1, e2, Nat.add_mod ((a - as_) % (bs_ - as_)), Nat.mod_mod, ← Nat.add_mod]
                      rw [h1', h2', hm]
                    · rfl
                  rw [haShift, hbShift]
                  by_cases heq : ap = bp
                  · rw [heq]
                  · by_cases hlt : ap < bp
                    · have hmem : (ap, bp, L) ∈ eqs' := by
                        simp only [eqs', List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
                        refine ⟨((a, b, L), j), by simp [hj, hJdef], ?_⟩
                        simp [hjc, hjR, transferInt, ap, bp, heq, hlt]
                      have hleR := (heqs'Mem _ hmem).2.2
                      dsimp only at hleR
                      have h1 : ap + t < rOther := by omega
                      have h2 : bp + t < rOther := by omega
                      simp only [f', if_pos h1, if_pos h2]
                      exact hfE _ hmem t ht
                    · have hmem : (bp, ap, L) ∈ eqs' := by
                        simp only [eqs', List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
                        refine ⟨((a, b, L), j), by simp [hj, hJdef], ?_⟩
                        simp [hjc, hjR, transferInt, ap, bp, heq, hlt]
                      have hleR := (heqs'Mem _ hmem).2.2
                      dsimp only at hleR
                      have h1 : ap + t < rOther := by omega
                      have h2 : bp + t < rOther := by omega
                      simp only [f', if_pos h1, if_pos h2]
                      exact (hfE _ hmem t ht).symm
                · have hmem : eqs[j] ∈ eqs' := by
                    simp only [eqs', List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
                    exact ⟨(eqs[j], j), by simp [hj], by simp [hjc, hjR]⟩
                  have hleR := (heqs'Mem _ hmem).2.2
                  have hJwf := hwf _ (List.getElem_mem hj)
                  have h1 : eqs[j].1 + t < rOther := by omega
                  have h2 : eqs[j].2.1 + t < rOther := by omega
                  simp only [f', if_pos h1, if_pos h2]
                  exact hfE _ hmem t ht
            · rintro ⟨q, c⟩ hq
              have hqR : q < R := of_decide_eq_true (List.mem_filter.mp hq).2
              have hmem : transferPt as_ bs_ (q, c) ∈ pts' := List.mem_map_of_mem hq
              have hlt : (transferPt as_ bs_ (q, c)).1 < rOther :=
                lt_of_lt_of_le (hpts'Lt _ hmem) (le_max_left _ _)
              have hsat := hfP _ hmem
              simp only [transferPt] at hlt hsat
              by_cases hge : bs_ ≤ q
              · rw [if_pos hge] at hlt hsat
                rw [hper' q (by omega) (by omega)]
                simp only [f', if_pos hlt]
                exact hsat
              · rw [if_neg hge] at hlt hsat
                simp only [f', if_pos hlt]
                exact hsat

/-! ### 1.6 Polynomial Step Bound for `ripsRun` -/

private lemma bernoulli_two (K : ℕ) (hK : 1 ≤ K) : 2 * K ^ K ≤ (K + 1) ^ K := by
  have haux : ∀ n : ℕ, K ^ n + n * K ^ (n - 1) ≤ (K + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (K + 1) ^ (m + 2) = (K + 1) ^ (m + 1) * K + (K + 1) ^ (m + 1) := by ring
        rw [h1]
        have h2 : (K ^ (m + 1) + (m + 1) * K ^ m) * K ≤ (K + 1) ^ (m + 1) * K :=
          Nat.mul_le_mul_right K ih
        have h3 : K ^ (m + 1) ≤ (K + 1) ^ (m + 1) := Nat.pow_le_pow_left (by omega) _
        have h4 : K ^ (m + 2) + (m + 2) * K ^ (m + 1) =
            (K ^ (m + 1) + (m + 1) * K ^ m) * K + K ^ (m + 1) := by ring
        simpa [Nat.add_sub_cancel] using le_trans (by omega : K ^ (m + 2) + (m + 2) * K ^ (m + 1) ≤
          (K ^ (m + 1) + (m + 1) * K ^ m) * K + K ^ (m + 1)) (Nat.add_le_add h2 h3)
  have := haux K
  have hmul : K * K ^ (K - 1) = K ^ K := by
    rw [← pow_succ', Nat.sub_add_cancel hK]
  omega

/-- A constant-length step of `ripsStep` updates each interval in place at the exact same index `i`. -/
private structure TrackedStep (m : ℕ) (c : Fin m) (E E' : Fin m → Interval) : Prop where
  wf : ∀ i, (E i).1 < (E i).2.1 ∧ 0 < (E i).2.2
  wf' : ∀ i, (E' i).1 < (E' i).2.1 ∧ 0 < (E' i).2.2
  R_ge : ∀ i, (E i).2.1 + (E i).2.2 ≤ (E c).2.1 + (E c).2.2
  c_max : ∀ i, (E i).2.1 + (E i).2.2 = (E c).2.1 + (E c).2.2 → (E i).2.2 ≤ (E c).2.2
  no_merge : ∀ i, i ≠ c → (E i).2.1 + (E i).2.2 = (E c).2.1 + (E c).2.2 →
    ¬((E c).1 ≤ (E i).1 ∧ (E c).2.1 - (E c).1 ≤ (E i).2.2) ∧
    ¬((E i).1 ≤ (E c).1 ∧ (E i).2.1 - (E i).1 ≤ (E c).2.2)
  R'_def : (E' c).1 = (E c).1 ∧ (E' c).2.1 = (E c).2.1 ∧
    (E' c).2.2 < (E c).2.2 ∧
    (∀ i, (E' i).2.1 + (E' i).2.2 ≤ (E' c).2.1 + (E' c).2.2) ∧
    (∃ j, j ≠ c ∧ (E' j).2.1 + (E' j).2.2 = (E' c).2.1 + (E' c).2.2)
  other_untouched : ∀ i, i ≠ c → (E i).2.1 + (E i).2.2 < (E c).2.1 + (E c).2.2 → E' i = E i
  other_moved : ∀ i, i ≠ c → (E i).2.1 + (E i).2.2 = (E c).2.1 + (E c).2.2 →
    let as_ := (E c).1; let bs_ := (E c).2.1; let ps := bs_ - as_
    let bp := as_ + ((E i).2.1 - as_) % ps
    let ap := if bs_ ≤ (E i).1 then as_ + ((E i).1 - as_) % ps else (E i).1
    ap ≠ bp ∧ (E' i).1 = min ap bp ∧ (E' i).2.1 = max ap bp ∧ (E' i).2.2 = (E i).2.2

private lemma ripsStep_tracked {eqs eqs' : List Interval} {pts pts' : List Point}
    (hwf : EqsWF eqs)
    (hstep : ripsStep eqs pts = .inr (eqs', pts'))
    (hlen : eqs'.length = eqs.length) :
    ∃ c : Fin eqs.length, TrackedStep eqs.length c (fun i => eqs[i.val]) (fun i => eqs'[i.val]'(by omega)) := by
  have hne : eqs ≠ [] := by
    intro h; subst h; simp [ripsStep] at hstep
  have hempty : eqs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  unfold ripsStep at hstep
  rw [hempty] at hstep
  dsimp only at hstep
  set R := maxEnd eqs
  set hiPts := pts.filter (fun p => decide (R ≤ p.1))
  by_cases hconf : hasConflict hiPts = true
  · rw [if_pos hconf] at hstep; cases hstep
  · rw [if_neg hconf] at hstep
    set cIdx := findCarrierIdx R eqs
    obtain ⟨hcLt, hcR, hcMax⟩ := findCarrierIdx_spec hne hwf
    have hIcEq : eqs.getD cIdx (0, 0, 0) = eqs[cIdx] := List.getD_eq_getElem eqs (0, 0, 0) hcLt
    set Ic := eqs.getD cIdx (0, 0, 0)
    cases hfm : findMergeIdxAux R cIdx Ic 0 eqs with
    | some mIdx =>
      rw [hfm] at hstep
      injection hstep with hpair
      injection hpair with heqs'Def _
      obtain ⟨_, hmLt, hmNe, _, _⟩ := (findMergeIdxAux_spec R cIdx Ic 0 eqs).1 mIdx hfm
      simp only [Nat.sub_zero] at hmLt
      have hlen2 := removeTwo_length hcLt hmLt (by dsimp only [cIdx, R] at hmNe ⊢; exact hmNe.symm)
      rw [← heqs'Def, List.length_cons] at hlen
      dsimp only [cIdx, R] at hlen
      omega
    | none =>
      rw [hfm] at hstep
      injection hstep with hpair
      injection hpair with heqs'Def _
      rcases hIcDef : Ic with ⟨as_, bs_, Ls_⟩
      have hIcWf : as_ < bs_ ∧ 0 < Ls_ := by
        have := hwf eqs[cIdx] (List.getElem_mem hcLt); rwa [← hIcEq, hIcDef] at this
      have hIcR : bs_ + Ls_ = R := by rwa [← hIcEq, hIcDef] at hcR
      set eqsMoved := (eqs.zipIdx).filterMap fun (I, idx) =>
        if idx = cIdx then none
        else if I.2.1 + I.2.2 = R then transferInt as_ bs_ I
        else some I
      set rOther := max bs_ (maxEnd eqsMoved)
      set fMap : Interval × ℕ → Option Interval := fun (I, idx) =>
        if idx = cIdx then
          if bs_ < rOther then some (as_, bs_, rOther - bs_) else none
        else if I.2.1 + I.2.2 = R then transferInt as_ bs_ I
        else some I
      have heqs'Eq : eqs' = (eqs.zipIdx).filterMap fMap := by
        rw [← heqs'Def, hIcDef]
      have hAllSome : ∀ (l : List (Interval × ℕ)) (g : Interval × ℕ → Option Interval)
          (hl : (l.filterMap g).length = l.length) (i : ℕ) (hi : i < l.length),
            g l[i] = some ((l.filterMap g)[i]'(by omega)) := by
        intro l g
        induction l with
        | nil => intro _ i hi; cases hi
        | cons x t ih =>
          intro hl i hi
          simp only [List.filterMap_cons, List.length_cons] at hl
          cases hx : g x with
          | none =>
            rw [hx] at hl
            dsimp only at hl
            have := List.length_filterMap_le g t
            omega
          | some y =>
            rw [hx, List.length_cons] at hl
            cases i with
            | zero => simp [hx]
            | succ i' =>
              have := ih (by omega) i' (by simp only [List.length_cons] at hi; omega)
              simpa [hx] using this
      have hziLen : (eqs.zipIdx).length = eqs.length := List.length_zipIdx
      have hEach : ∀ i : Fin eqs.length,
          fMap (eqs[i.val], i.val) = some (eqs'[i.val]'(by omega)) := by
        intro i
        have h := hAllSome eqs.zipIdx fMap (by rw [← heqs'Eq, hlen, hziLen]) i.val (by omega)
        have hzi : eqs.zipIdx[i.val]'(by omega) = (eqs[i.val], i.val) := by
          simp [List.getElem_zipIdx]
        rw [hzi] at h
        simpa [heqs'Eq] using h
      have hcF := hEach ⟨cIdx, hcLt⟩
      simp only [fMap, ↓reduceIte] at hcF
      have hrGt : bs_ < rOther := by
        by_contra hle; rw [if_neg hle] at hcF; cases hcF
      rw [if_pos hrGt, Option.some.injEq] at hcF
      have hMovedLtR : ∀ I ∈ eqsMoved, I.2.1 + I.2.2 < R := by
        intro I hI
        simp only [eqsMoved, List.mem_filterMap, List.mem_zipIdx_iff_getElem?] at hI
        rcases hI with ⟨⟨J, j⟩, hj, hf⟩
        obtain ⟨hlt, hJeq⟩ := List.getElem?_eq_some_iff.mp (by simpa using hj)
        have hJmem : J ∈ eqs := hJeq ▸ List.getElem_mem hlt
        have hJwf := hwf J hJmem
        dsimp only at hf
        by_cases h1 : j = cIdx
        · rw [if_pos h1] at hf; cases hf
        · rw [if_neg h1] at hf
          by_cases h2 : J.2.1 + J.2.2 = R
          · rw [if_pos h2] at hf
            obtain ⟨_, _, hb, hLeq⟩ := transferInt_wf hIcWf.1 J hJwf I hf
            have hJmax := hcMax J hJmem (by dsimp only [R] at h2; exact h2)
            rw [← hIcEq, hIcDef] at hJmax
            dsimp only at hJmax
            omega
          · rw [if_neg h2, Option.some.injEq] at hf; subst hf
            have := maxEnd_ge_mem eqs J hJmem; omega
      have hMovedEq : ∀ i : Fin eqs.length, i.val ≠ cIdx → eqs'[i.val]'(by omega) ∈ eqsMoved := by
        intro i hne'
        have hi := hEach i
        simp only [fMap, if_neg hne'] at hi
        simp only [eqsMoved, List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
        exact ⟨(eqs[i.val], i.val), by simp [i.isLt], by simp [hne', hi]⟩
      have hMovedWf : EqsWF eqsMoved := by
        intro I hI
        simp only [eqsMoved, List.mem_filterMap, List.mem_zipIdx_iff_getElem?] at hI
        rcases hI with ⟨⟨J, j⟩, hj, hf⟩
        obtain ⟨hlt, hJeq⟩ := List.getElem?_eq_some_iff.mp (by simpa using hj)
        have hJwf := hwf J (hJeq ▸ List.getElem_mem hlt)
        dsimp only at hf
        by_cases h1 : j = cIdx
        · rw [if_pos h1] at hf; cases hf
        · rw [if_neg h1] at hf
          by_cases h2 : J.2.1 + J.2.2 = R
          · rw [if_pos h2] at hf
            obtain ⟨ha, hL, _, _⟩ := transferInt_wf hIcWf.1 J hJwf I hf
            exact ⟨ha, hL⟩
          · rw [if_neg h2, Option.some.injEq] at hf; subst hf; exact hJwf
      have hmNe : eqsMoved ≠ [] := by
        intro hm; simp [hm, rOther, maxEnd] at hrGt
      obtain ⟨Im, hImMem, hImEnd⟩ := maxEnd_mem_of_ne_nil hmNe hMovedWf
      have hrEq : rOther = maxEnd eqsMoved := by
        dsimp only [rOther] at hrGt ⊢
        omega
      have hrLtR : rOther < R := by rw [hrEq, ← hImEnd]; exact hMovedLtR Im hImMem
      refine ⟨⟨cIdx, hcLt⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i; exact hwf eqs[i.val] (List.getElem_mem i.isLt)
      · intro i
        by_cases hi : i.val = cIdx
        · have heq : eqs'[i.val]'(by omega) = (as_, bs_, rOther - bs_) := by
            simp only [hi]; exact hcF.symm
          rw [heq]; dsimp only; exact ⟨hIcWf.1, by omega⟩
        · exact hMovedWf _ (hMovedEq i hi)
      · intro i
        have := maxEnd_ge_mem eqs eqs[i.val] (List.getElem_mem i.isLt)
        rw [hcR]; exact this
      · intro i hR
        rw [hcR] at hR
        exact hcMax eqs[i.val] (List.getElem_mem i.isLt) hR
      · intro i hne' hR
        have hnv : i.val ≠ cIdx := fun h => hne' (Fin.ext h)
        rw [hcR] at hR
        have hno := (findMergeIdxAux_spec R cIdx Ic 0 eqs).2 hfm i.val i.isLt (by simpa using hnv) hR
        unfold canMerge at hno
        rw [hIcEq] at hno
        simp only [decide_eq_false_iff_not, not_or] at hno
        exact hno
      · have hEqc : eqs'[cIdx]'(by dsimp only [cIdx, R] at hcLt ⊢; omega) = (as_, bs_, rOther - bs_) := hcF.symm
        have hIcE : eqs[cIdx] = (as_, bs_, Ls_) := by rw [← hIcEq, hIcDef]
        refine ⟨by rw [hEqc, hIcE], by rw [hEqc, hIcE], by rw [hEqc, hIcE]; dsimp only; omega, ?_, ?_⟩
        · intro i
          rw [hEqc]; dsimp only
          by_cases hi : i.val = cIdx
          · simp only [hi, hEqc]; omega
          · have := maxEnd_ge_mem eqsMoved _ (hMovedEq i hi)
            omega
        · simp only [eqsMoved, List.mem_filterMap, List.mem_zipIdx_iff_getElem?] at hImMem
          rcases hImMem with ⟨⟨J, j⟩, hj, hf⟩
          obtain ⟨hlt, hJeq⟩ := List.getElem?_eq_some_iff.mp (by simpa using hj)
          have hjne : j ≠ cIdx := by intro h; simp only [if_pos h] at hf; cases hf
          have hjF := hEach ⟨j, hlt⟩
          simp only [fMap, if_neg hjne, hJeq] at hjF
          dsimp only at hf
          rw [if_neg hjne] at hf
          rw [hf, Option.some.injEq] at hjF
          refine ⟨⟨j, hlt⟩, fun h => hjne (congrArg Fin.val h), ?_⟩
          rw [hEqc, ← hjF]; dsimp only; omega
      · intro i hne' hlt
        have hnv : i.val ≠ cIdx := fun h => hne' (Fin.ext h)
        rw [hcR] at hlt
        have hi := hEach i
        simp only [fMap, if_neg hnv, if_neg (by omega : ¬(eqs[i.val].2.1 + eqs[i.val].2.2 = R)),
          Option.some.injEq] at hi
        exact hi.symm
      · intro i hne' hR
        have hnv : i.val ≠ cIdx := fun h => hne' (Fin.ext h)
        rw [hcR] at hR
        have hR' : eqs[i.val].2.1 + eqs[i.val].2.2 = R := hR
        have hi := hEach i
        simp only [fMap, if_neg hnv, if_pos hR'] at hi
        have hIcE : eqs[cIdx] = (as_, bs_, Ls_) := by rw [← hIcEq, hIcDef]
        rw [hIcE]
        dsimp only
        simp only [transferInt] at hi
        set bp := as_ + (eqs[i.val].2.1 - as_) % (bs_ - as_)
        set ap := if bs_ ≤ eqs[i.val].1 then as_ + (eqs[i.val].1 - as_) % (bs_ - as_) else eqs[i.val].1
        change (if ap = bp then none else if ap < bp then some (ap, bp, eqs[i.val].2.2) else some (bp, ap, eqs[i.val].2.2)) = _ at hi
        by_cases h1 : ap = bp
        · rw [if_pos h1] at hi; cases hi
        · rw [if_neg h1] at hi
          by_cases h2 : ap < bp
          · rw [if_pos h2, Option.some.injEq] at hi
            rw [← hi]
            exact ⟨h1, by simp [min_eq_left (le_of_lt h2)], by simp [max_eq_right (le_of_lt h2)], rfl⟩
          · rw [if_neg h2, Option.some.injEq] at hi
            rw [← hi]
            have hba : bp ≤ ap := Nat.le_of_not_lt h2
            exact ⟨h1, by simp [min_eq_right hba], by simp [max_eq_left hba], rfl⟩

/-! #### Epoch & 3-Case Bound on `TrackedStep` sequences -/

private lemma tracked_step_monotone {m : ℕ} {c : Fin m} {E E' : Fin m → Interval}
    (hs : TrackedStep m c E E') (i : Fin m) :
    (E' i).1 ≤ (E i).1 ∧ (E' i).2.1 ≤ (E i).2.1 ∧ (E' i).2.2 ≤ (E i).2.2 ∧
    (E' i).2.1 + (E' i).2.2 ≤ (E i).2.1 + (E i).2.2 := by
  by_cases hic : i = c
  · subst hic
    obtain ⟨h1, h2, h3, _, _⟩ := hs.R'_def
    omega
  · have hle := hs.R_ge i
    by_cases hR : (E i).2.1 + (E i).2.2 = (E c).2.1 + (E c).2.2
    · obtain ⟨_, ha', hb', hL'⟩ := hs.other_moved i hic hR
      have hcw := hs.wf c
      have hiw := hs.wf i
      have hLle := hs.c_max i hR
      have hps : 0 < (E c).2.1 - (E c).1 := by omega
      have hbp : (E c).1 + ((E i).2.1 - (E c).1) % ((E c).2.1 - (E c).1) < (E c).2.1 := by
        have := Nat.mod_lt ((E i).2.1 - (E c).1) hps; omega
      have hap : (if (E c).2.1 ≤ (E i).1 then
          (E c).1 + ((E i).1 - (E c).1) % ((E c).2.1 - (E c).1) else (E i).1) ≤ (E i).1 := by
        split_ifs with hge
        · have := Nat.mod_lt ((E i).1 - (E c).1) hps; omega
        · exact le_rfl
      omega
    · have heq := hs.other_untouched i hic (by omega)
      rw [heq]; omega

private lemma tracked_seq_monotone {m T : ℕ} (c : ℕ → Fin m) (E : ℕ → Fin m → Interval)
    (hsteps : ∀ t < T, TrackedStep m (c t) (E t) (E (t + 1)))
    {t1 t2 : ℕ} (hle : t1 ≤ t2) (ht2 : t2 ≤ T) (i : Fin m) :
    (E t2 i).1 ≤ (E t1 i).1 ∧ (E t2 i).2.1 ≤ (E t1 i).2.1 ∧
    (E t2 i).2.2 ≤ (E t1 i).2.2 ∧ (E t2 i).2.1 + (E t2 i).2.2 ≤ (E t1 i).2.1 + (E t1 i).2.2 := by
  induction t2 with
  | zero =>
    have : t1 = 0 := by omega
    subst this; omega
  | succ t2 ih =>
    by_cases h : t1 = t2 + 1
    · subst h; omega
    · obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) (by omega)
      obtain ⟨s1, s2, s3, s4⟩ := tracked_step_monotone (hsteps t2 (by omega)) i
      omega

private lemma tracked_R_mono {m T : ℕ} (c : ℕ → Fin m) (E : ℕ → Fin m → Interval)
    (hsteps : ∀ t < T, TrackedStep m (c t) (E t) (E (t + 1)))
    {t1 t2 : ℕ} (hle : t1 ≤ t2) (ht2 : t2 < T) :
    (E t2 (c t2)).2.1 + (E t2 (c t2)).2.2 ≤ (E t1 (c t1)).2.1 + (E t1 (c t1)).2.2 := by
  induction t2 with
  | zero =>
    have : t1 = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    by_cases h : t1 = k + 1
    · subst h; exact le_rfl
    · have hprev := ih (by omega) (by omega)
      have hsk := hsteps k (by omega)
      have h1 := hsk.R'_def.2.2.2.1 (c (k + 1))
      have h2 := hsk.R'_def.2.1
      have h3 := hsk.R'_def.2.2.1
      omega

private lemma tracked_R_drop {m T : ℕ} (c : ℕ → Fin m) (E : ℕ → Fin m → Interval)
    (hsteps : ∀ t < T, TrackedStep m (c t) (E t) (E (t + 1)))
    {t1 t2 : ℕ} (hle : t1 ≤ t2) (hm : t2 < T) :
    ((E t1 (c t1)).2.1 + (E t1 (c t1)).2.2) - ((E t2 (c t2)).2.1 + (E t2 (c t2)).2.2) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => ∃ s ∈ Finset.Ico t1 t2, c s = i),
        ((E t1 i).2.2 - (E t2 i).2.2) := by
  have hsum : ∀ a b (hab : a ≤ b) (hb : b ≤ T),
      (∑ i : Fin m, (E a i).2.2) - (∑ i : Fin m, (E b i).2.2) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => ∃ s ∈ Finset.Ico a b, c s = i),
          ((E a i).2.2 - (E b i).2.2) := by
    intro a b hab hb
    rw [← Finset.sum_tsub_distrib _ (fun i _ => (tracked_seq_monotone c E hsteps hab hb i).2.2.1)]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico, not_exists, not_and] at hnot
    have hconst : ∀ k, a ≤ k → k ≤ b → (E k i).2.2 = (E a i).2.2 := by
      intro k hak hkb
      induction k with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; rfl
      | succ k ihk =>
        by_cases hka : a = k + 1
        · subst hka; rfl
        · have hklt : k < T := by omega
          have hne : i ≠ c k := fun h => hnot k ⟨by omega, by omega⟩ h.symm
          have hL : (E (k + 1) i).2.2 = (E k i).2.2 := by
            by_cases hR : (E k i).2.1 + (E k i).2.2 = (E k (c k)).2.1 + (E k (c k)).2.2
            · exact ((hsteps k hklt).other_moved i hne hR).2.2.2
            · have := (hsteps k hklt).other_untouched i hne
                (lt_of_le_of_ne ((hsteps k hklt).R_ge i) hR)
              rw [this]
          rw [hL, ihk (by omega) (by omega)]
    rw [hconst b hab le_rfl, Nat.sub_self]
  have htele : ∀ a b (hab : a ≤ b) (hb : b < T),
      ((E a (c a)).2.1 + (E a (c a)).2.2) - ((E b (c b)).2.1 + (E b (c b)).2.2) =
        (∑ i : Fin m, (E a i).2.2) - (∑ i : Fin m, (E b i).2.2) := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ihb =>
      by_cases hba : a = b + 1
      · subst hba; simp
      · have h1 := ihb (by omega) (by omega)
        have hsb := hsteps b (by omega)
        have hsb1 := hsteps (b + 1) hb
        have hRnext : (E (b + 1) (c (b + 1))).2.1 + (E (b + 1) (c (b + 1))).2.2 =
            (E (b + 1) (c b)).2.1 + (E (b + 1) (c b)).2.2 := by
          have hle1 := hsb.R'_def.2.2.2.1 (c (b + 1))
          have hle2 := hsb1.R_ge (c b)
          omega
        have hstepR : ((E b (c b)).2.1 + (E b (c b)).2.2) - ((E (b + 1) (c (b + 1))).2.1 + (E (b + 1) (c (b + 1))).2.2) =
            (E b (c b)).2.2 - (E (b + 1) (c b)).2.2 := by
          rw [hRnext, hsb.R'_def.2.1]
          have := hsb.R'_def.2.2.1
          omega
        have hstepSum : (∑ i : Fin m, (E b i).2.2) - (∑ i : Fin m, (E (b + 1) i).2.2) =
            (E b (c b)).2.2 - (E (b + 1) (c b)).2.2 := by
          rw [← Finset.sum_tsub_distrib _ (fun i _ => (tracked_step_monotone hsb i).2.2.1)]
          rw [Finset.sum_eq_single (c b)]
          · intro i _ hne
            by_cases hR : (E b i).2.1 + (E b i).2.2 = (E b (c b)).2.1 + (E b (c b)).2.2
            · rw [(hsb.other_moved i hne hR).2.2.2, Nat.sub_self]
            · rw [hsb.other_untouched i hne (lt_of_le_of_ne (hsb.R_ge i) hR), Nat.sub_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hRmono1 := tracked_R_mono c E hsteps (Nat.le_succ b) hb
        have hRmono2 := tracked_R_mono c E hsteps (by omega : a ≤ b) (by omega : b < T)
        have hSmono1 : (∑ i : Fin m, (E (b + 1) i).2.2) ≤ (∑ i : Fin m, (E b i).2.2) :=
          Finset.sum_le_sum fun i _ => (tracked_step_monotone hsb i).2.2.1
        have hSmono2 : (∑ i : Fin m, (E b i).2.2) ≤ (∑ i : Fin m, (E a i).2.2) :=
          Finset.sum_le_sum fun i _ => (tracked_seq_monotone c E hsteps (by omega) (by omega) i).2.2.1
        simp only [Nat.succ_eq_add_one] at hRmono1 ⊢
        omega
  rw [htele t1 t2 hle hm, hsum t1 t2 hle (le_of_lt hm)]

private lemma tracked_carrier_L_tele {m T : ℕ} (c : ℕ → Fin m) (E : ℕ → Fin m → Interval)
    (hsteps : ∀ t < T, TrackedStep m (c t) (E t) (E (t + 1)))
    {t1 t2 : ℕ} (hle : t1 ≤ t2) (ht2 : t2 < T) :
    (E t1 (c t1)).2.2 ≤ (E t2 (c t2)).2.2 +
      (((E t1 (c t1)).2.1 + (E t1 (c t1)).2.2) - ((E t2 (c t2)).2.1 + (E t2 (c t2)).2.2)) := by
  induction t2 with
  | zero =>
    have : t1 = 0 := by omega
    subst this; simp
  | succ t2 ih =>
    by_cases h : t1 = t2 + 1
    · subst h; simp
    · have hih := ih (by omega) (by omega)
      have hs := hsteps t2 (by omega)
      have hs1 := hsteps (t2 + 1) ht2
      have hR1 : (E (t2 + 1) (c (t2 + 1))).2.1 + (E (t2 + 1) (c (t2 + 1))).2.2 =
          (E (t2 + 1) (c t2)).2.1 + (E (t2 + 1) (c t2)).2.2 := by
        have h1 := hs.R'_def.2.2.2.1 (c (t2 + 1))
        have h2 := hs1.R_ge (c t2)
        omega
      have hLc1 : (E (t2 + 1) (c t2)).2.2 ≤ (E (t2 + 1) (c (t2 + 1))).2.2 :=
        hs1.c_max (c t2) hR1.symm
      have hdrop1 : (E t2 (c t2)).2.2 - (E (t2 + 1) (c (t2 + 1))).2.2 ≤
          ((E t2 (c t2)).2.1 + (E t2 (c t2)).2.2) - ((E (t2 + 1) (c (t2 + 1))).2.1 + (E (t2 + 1) (c (t2 + 1))).2.2) := by
        rw [hR1, hs.R'_def.2.1]
        have := hs.R'_def.2.2.1; omega
      have hRmono1 := tracked_R_mono c E hsteps (Nat.le_succ t2) ht2
      have hRmono2 := tracked_R_mono c E hsteps (by omega : t1 ≤ t2) (by omega : t2 < T)
      simp only [Nat.succ_eq_add_one] at hRmono1 ⊢
      omega

/-- Bound on a single epoch `[t0, t1)` where every carrier has `Lc t < 2 * M0`. -/
private lemma tracked_epoch_bound {m T t0 t1 : ℕ} (c : ℕ → Fin m) (E : ℕ → Fin m → Interval)
    (hsteps : ∀ t < T, TrackedStep m (c t) (E t) (E (t + 1)))
    (hnoDrop : ∀ i : Fin m, 48 * m * ((E 0 i).2.2 - (E T i).2.2) < (E 0 i).2.2)
    (ht0 : t0 < T) (ht1 : t1 ≤ T) (hle01 : t0 ≤ t1)
    (hEpoch : ∀ t, t0 ≤ t → t < t1 → (E t (c t)).2.2 < 2 * (E t0 (c t0)).2.2) :
    t1 - t0 ≤ 2 * (m * m + 2 * m) + 1 := by
  classical
  set M0 := (E t0 (c t0)).2.2
  have hmPos : 0 < m := Fin.pos (c t0)
  have hM0pos : 0 < M0 := ((hsteps t0 ht0).wf _).2
  let R : ℕ → ℕ := fun t => (E t (c t)).2.1 + (E t (c t)).2.2
  -- Total R-drop in [t0, t] for any t < t1 is strictly less than M0 / 20 (i.e. 20 * drop < M0)
  have hRdropSmall : ∀ t, t0 ≤ t → t < t1 → 20 * (R t0 - R t) < M0 := by
    intro t hle hlt
    have ht : t < T := by omega
    have hdrop := tracked_R_drop c E hsteps hle ht
    set Act := Finset.univ.filter (fun i : Fin m => ∃ s ∈ Finset.Ico t0 t, c s = i)
    have hsumLe : ∑ i ∈ Act, ((E t0 i).2.2 - (E t i).2.2) ≤
        ∑ i ∈ Act, ((E 0 i).2.2 - (E T i).2.2) := by
      apply Finset.sum_le_sum
      intro i _
      have hm1 := (tracked_seq_monotone c E hsteps (Nat.zero_le t0) (le_of_lt ht0) i).2.2.1
      have hm2 := (tracked_seq_monotone c E hsteps (le_of_lt ht) le_rfl i).2.2.1
      omega
    have hterm : ∀ i ∈ Act, 47 * m * ((E 0 i).2.2 - (E T i).2.2) < 2 * M0 := by
      intro i hi
      simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi
      rcases hi with ⟨s, ⟨hs0, hst⟩, rfl⟩
      have hsc : (E s (c s)).2.2 < 2 * M0 := hEpoch s hs0 (by omega)
      have hmono := (tracked_seq_monotone c E hsteps (le_of_lt (by omega : s < T)) le_rfl (c s)).2.2.1
      have hnd := hnoDrop (c s)
      have h47 : 47 * m ≤ 48 * m - 1 := by omega
      have h1 : (48 * m - 1) * ((E 0 (c s)).2.2 - (E T (c s)).2.2) < (E T (c s)).2.2 := by
        have hle0 := (tracked_seq_monotone c E hsteps (Nat.zero_le T) le_rfl (c s)).2.2.1
        have hmul : 48 * m * ((E 0 (c s)).2.2 - (E T (c s)).2.2) =
            (48 * m - 1) * ((E 0 (c s)).2.2 - (E T (c s)).2.2) +
            ((E 0 (c s)).2.2 - (E T (c s)).2.2) := by
          have : 48 * m = (48 * m - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
        omega
      have h2 := Nat.mul_le_mul_right ((E 0 (c s)).2.2 - (E T (c s)).2.2) h47
      omega
    have hmulSum : 47 * m * (R t0 - R t) ≤ Act.card * (2 * M0) := by
      calc 47 * m * (R t0 - R t)
          = 47 * m * ∑ i ∈ Act, ((E t0 i).2.2 - (E t i).2.2) := by dsimp only [R]; rw [hdrop]
        _ ≤ 47 * m * ∑ i ∈ Act, ((E 0 i).2.2 - (E T i).2.2) := Nat.mul_le_mul_left _ hsumLe
        _ = ∑ i ∈ Act, 47 * m * ((E 0 i).2.2 - (E T i).2.2) := by rw [Finset.mul_sum]
        _ ≤ ∑ _i ∈ Act, 2 * M0 := Finset.sum_le_sum fun i hi => le_of_lt (hterm i hi)
        _ = Act.card * (2 * M0) := by simp
    have hcardLe : Act.card ≤ m := by
      calc Act.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := Fintype.card_fin m
    have hbound : 47 * m * (R t0 - R t) ≤ m * (2 * M0) :=
      le_trans hmulSum (Nat.mul_le_mul_right _ hcardLe)
    have h47 : 47 * (R t0 - R t) ≤ 2 * M0 := by
      have : m * (47 * (R t0 - R t)) ≤ m * (2 * M0) := by
        have hl : m * (47 * (R t0 - R t)) = 47 * m * (R t0 - R t) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left this hmPos
    omega
  -- Throughout the epoch, carrier length is > 4/5 * M0 (i.e. 5 * Lc > 4 * M0)
  have hLcGe : ∀ t, t0 ≤ t → t < t1 → 4 * M0 < 5 * (E t (c t)).2.2 := by
    intro t hle hlt
    have htele := tracked_carrier_L_tele c E hsteps hle (by omega)
    have hdrop := hRdropSmall t hle hlt
    dsimp only [R] at hdrop
    omega
  -- Define transfer steps inside [t0, t1): steps where some j ≠ c t reaches R t
  let isTransStep : ℕ → Prop := fun t =>
    t0 ≤ t ∧ t < t1 ∧ ∃ j : Fin m, j ≠ c t ∧ (E t j).2.1 + (E t j).2.2 = R t
  -- Every non-transfer step t < t1 - 1 is followed by a transfer step t + 1!
  have hNextTrans : ∀ t, t0 ≤ t → t + 1 < t1 → ¬isTransStep t → isTransStep (t + 1) := by
    intro t hle hlt _
    have ht : t < T := by omega
    have hst1 := hsteps (t + 1) (by omega)
    obtain ⟨j, hne, heq⟩ := (hsteps t ht).R'_def.2.2.2.2
    have hR1 : R (t + 1) = (E (t + 1) (c t)).2.1 + (E (t + 1) (c t)).2.2 := by
      have h1 := (hsteps t ht).R'_def.2.2.2.1 (c (t + 1))
      have h2 := hst1.R_ge (c t)
      dsimp only [R]; omega
    by_cases hj : j = c (t + 1)
    · refine ⟨by omega, hlt, c t, ?_, hR1.symm⟩
      intro heq'; exact hne (hj.trans heq'.symm)
    · refine ⟨by omega, hlt, j, hj, by rw [hR1, heq]⟩
  let S_trans := (Finset.Ico t0 t1).filter (fun t => decide (isTransStep t))
  have hWitness : ∀ t ∈ S_trans, ∃ j : Fin m, j ≠ c t ∧ (E t j).2.1 + (E t j).2.2 = R t := by
    intro t htS
    have h := of_decide_eq_true (Finset.mem_filter.mp htS).2
    exact h.2.2
  -- Key Lemma A: Once j has a Type 1 jump at s1, j cannot reach R s2 for any s2 > s1 in [t0, t1)
  have hType1Unique : ∀ s1 s2 (j : Fin m),
      t0 ≤ s1 → s1 < s2 → s2 < t1 →
      (E s1 j).2.1 + (E s1 j).2.2 = R s1 →
      (E s1 (c s1)).2.2 ≤ 10 * (R s1 - ((E (s1 + 1) j).2.1 + (E (s1 + 1) j).2.2)) →
      (E s2 j).2.1 + (E s2 j).2.2 ≠ R s2 := by
    intro s1 s2 j hs0 h12 hs2 hRj hbig hRj2
    have hLc := hLcGe s1 hs0 (by omega)
    have hdrop := hRdropSmall s2 (by omega) hs2
    have hRm := tracked_R_mono c E hsteps hs0 (by omega : s1 < T)
    have hRm2 := tracked_R_mono c E hsteps (le_of_lt h12) (by omega : s2 < T)
    have hym := (tracked_seq_monotone c E hsteps h12 (by omega : s2 ≤ T) j).2.2.2
    simp only [Nat.succ_eq_add_one] at hym
    dsimp only [R] at hdrop hRj hbig hRj2
    omega
  -- Key Lemma B: In Type 2, BEFORE: 5 * p_j < M0; AFTER (for all t' > t reaching R): 2 * p_j > M0!
  have hType2Props : ∀ t (j : Fin m),
      t0 ≤ t → t < t1 →
      j ≠ c t →
      (E t j).2.1 + (E t j).2.2 = R t →
      (E t (c t)).1 ≤ (E t j).1 →
      10 * (R t - ((E (t + 1) j).2.1 + (E (t + 1) j).2.2)) < (E t (c t)).2.2 →
      5 * ((E t j).2.1 - (E t j).1) < M0 ∧
      ∀ t', t < t' → t' < t1 →
        (E t' j).2.1 + (E t' j).2.2 = R t' →
        M0 < 2 * ((E t' j).2.1 - (E t' j).1) := by
    intro t j ht0_le ht_lt hne hRj haLe hsmall
    dsimp only [R] at hRj hsmall
    have ht : t < T := by omega
    have hs := hsteps t ht
    set as_ := (E t (c t)).1; set bs_ := (E t (c t)).2.1; set Ls_ := (E t (c t)).2.2
    set a := (E t j).1; set b := (E t j).2.1; set L := (E t j).2.2
    have hcw := hs.wf (c t); have hjw := hs.wf j
    have hLle : L ≤ Ls_ := hs.c_max j hRj
    have hnom := (hs.no_merge j hne hRj).1
    have hps_gt : L < bs_ - as_ := by omega
    obtain ⟨_, ha', hb', hL'⟩ := hs.other_moved j hne hRj
    have hps : 0 < bs_ - as_ := by omega
    set bp := as_ + (b - as_) % (bs_ - as_)
    set ap := if bs_ ≤ a then as_ + (a - as_) % (bs_ - as_) else a
    have hbpLt : bp < bs_ := by have := Nat.mod_lt (b - as_) hps; dsimp only [bp]; omega
    have hapLt : ap < bs_ := by
      dsimp only [ap]; split_ifs with hge
      · have := Nat.mod_lt (a - as_) hps; omega
      · omega
    have hLbig : 9 * Ls_ < 10 * L := by
      have : max ap bp < bs_ := max_lt hapLt hbpLt
      omega
    have hbbp : bs_ - as_ ≤ b - bp := by
      have hdiv := Nat.div_add_mod (b - as_) (bs_ - as_)
      have hqpos : 1 ≤ (b - as_) / (bs_ - as_) := Nat.div_pos (by omega) hps
      have hmul : (bs_ - as_) * 1 ≤ (bs_ - as_) * ((b - as_) / (bs_ - as_)) :=
        Nat.mul_le_mul_left (bs_ - as_) hqpos
      dsimp only [bp]; omega
    have hmaxEq : max ap bp = ap := by
      by_contra hne'
      have hle : ap ≤ bp := by omega
      have hb'bp : (E (t + 1) j).2.1 = bp := by
        change (E (t + 1) j).2.1 = max ap bp at hb'
        rw [hb', max_eq_right hle]
      dsimp only [as_, bs_, Ls_, a, b, L] at hbbp hps_gt hb'bp hL' hcw hjw hLle hLbig ⊢
      omega
    have haLtBs : a < bs_ := by
      by_contra hge
      have hapDiff : bs_ - as_ ≤ a - ap := by
        dsimp only [ap]; rw [if_pos (by omega)]
        have hdiv := Nat.div_add_mod (a - as_) (bs_ - as_)
        have hqpos : 1 ≤ (a - as_) / (bs_ - as_) := Nat.div_pos (by omega) hps
        have hmul : (bs_ - as_) * 1 ≤ (bs_ - as_) * ((a - as_) / (bs_ - as_)) :=
          Nat.mul_le_mul_left (bs_ - as_) hqpos
        omega
      have hb'ap : (E (t + 1) j).2.1 = ap := by
        change (E (t + 1) j).2.1 = max ap bp at hb'
        rw [hb', hmaxEq]
      dsimp only [as_, bs_, Ls_, a, b, L] at hapDiff hps_gt hb'ap hL' hcw hjw hLle hLbig ⊢
      omega
    have hapEq : ap = a := by dsimp only [ap]; rw [if_neg (by omega)]
    have hminEq : min ap bp = bp := by omega
    have hLsLt : Ls_ < 2 * M0 := hEpoch t ht0_le ht_lt
    have hLsGt : 4 * M0 < 5 * Ls_ := hLcGe t ht0_le ht_lt
    have ha'bp : (E (t + 1) j).1 = bp := by
      change (E (t + 1) j).1 = min ap bp at ha'
      rw [ha', hminEq]
    have hb'a : (E (t + 1) j).2.1 = a := by
      change (E (t + 1) j).2.1 = max ap bp at hb'
      rw [hb', hmaxEq, hapEq]
    constructor
    · dsimp only [as_, bs_, Ls_, a, b, L] at hb'a hL' hLsLt hLsGt hcw hjw hLle hLbig ⊢
      omega
    · intro t' htt' ht'lt hRj'
      have hpAfter : 4 * Ls_ < 5 * ((E (t + 1) j).2.1 - (E (t + 1) j).1) := by
        dsimp only [as_, bs_, Ls_, a, b, L] at ha'bp hb'a hL' hbbp hps_gt hcw hjw hLle hLbig ⊢
        omega
      have haMono := (tracked_seq_monotone c E hsteps htt' (by omega : t' ≤ T) j).1
      have hbMono := (tracked_seq_monotone c E hsteps htt' (by omega : t' ≤ T) j).2.1
      have hLMono := (tracked_seq_monotone c E hsteps (le_of_lt htt') (by omega : t' ≤ T) j).2.2.1
      simp only [Nat.succ_eq_add_one] at haMono hbMono
      have hdrop := hRdropSmall t' (by omega) ht'lt
      have hRm := tracked_R_mono c E hsteps ht0_le ht
      have hRm2 := tracked_R_mono c E hsteps (le_of_lt htt') (by omega : t' < T)
      have hbt := (tracked_step_monotone hs j).2.1
      dsimp only [R] at hdrop hRj'
      dsimp only [as_, bs_, Ls_, a, b, L] at hpAfter hLsLt hLsGt hL' hb'a ha'bp ⊢
      omega
  -- Key Lemma C: In Type 3, carrier c has 5 * p_c < M0 AND moved j has 2 * p_j > M0!
  have hType3Props : ∀ t (j : Fin m),
      t0 ≤ t → t < t1 →
      j ≠ c t →
      (E t j).2.1 + (E t j).2.2 = R t →
      (E t j).1 < (E t (c t)).1 →
      10 * (R t - ((E (t + 1) j).2.1 + (E (t + 1) j).2.2)) < (E t (c t)).2.2 →
      5 * ((E t (c t)).2.1 - (E t (c t)).1) < M0 ∧
      M0 < 2 * ((E t j).2.1 - (E t j).1) ∧
      (E (t + 1) j).2.1 < (E t (c t)).2.1 ∧
      (E t (c t)).2.1 ≤ (E t j).2.1 := by
    intro t j ht0_le ht_lt hne hRj haLt hsmall
    dsimp only [R] at hRj hsmall
    have ht : t < T := by omega
    have hs := hsteps t ht
    set as_ := (E t (c t)).1; set bs_ := (E t (c t)).2.1; set Ls_ := (E t (c t)).2.2
    set a := (E t j).1; set b := (E t j).2.1; set L := (E t j).2.2
    have hcw := hs.wf (c t); have hjw := hs.wf j
    have hLle : L ≤ Ls_ := hs.c_max j hRj
    have hnom := (hs.no_merge j hne hRj).2
    have hpj_gt : Ls_ < b - a := by omega
    obtain ⟨_, _, hb', hL'⟩ := hs.other_moved j hne hRj
    have hps : 0 < bs_ - as_ := by omega
    set bp := as_ + (b - as_) % (bs_ - as_)
    have hapEq : (if bs_ ≤ a then as_ + (a - as_) % (bs_ - as_) else a) = a := by
      rw [if_neg (by omega)]
    have hbpGe : as_ ≤ bp := by dsimp only [bp]; omega
    have hbpLt : bp < bs_ := by have := Nat.mod_lt (b - as_) hps; dsimp only [bp]; omega
    have hb'Eq : (E (t + 1) j).2.1 = bp := by
      change (E (t + 1) j).2.1 = max (if bs_ ≤ a then as_ + (a - as_) % (bs_ - as_) else a) bp at hb'
      rw [hb', hapEq, max_eq_right (by omega : a ≤ bp)]
    have hbbp : bs_ - as_ ≤ b - bp := by
      have hdiv := Nat.div_add_mod (b - as_) (bs_ - as_)
      have hqpos : 1 ≤ (b - as_) / (bs_ - as_) := Nat.div_pos (by omega) hps
      have hmul : (bs_ - as_) * 1 ≤ (bs_ - as_) * ((b - as_) / (bs_ - as_)) :=
        Nat.mul_le_mul_left (bs_ - as_) hqpos
      dsimp only [bp]; omega
    have hLsLt : Ls_ < 2 * M0 := hEpoch t ht0_le ht_lt
    have hLsGt : 4 * M0 < 5 * Ls_ := hLcGe t ht0_le ht_lt
    dsimp only [as_, bs_, Ls_, a, b, L] at hpj_gt hb'Eq hbpLt hbbp hL' hLsLt hLsGt hcw hjw hLle ⊢
    refine ⟨by omega, by omega, by omega, by omega⟩
  -- Now map every t ∈ S_trans injectively into (Fin m) ⊕ (Fin m) ⊕ (Fin m × Fin m)!
  have hInj : S_trans.card ≤ m + m + m * m := by
    let f : ℕ → Fin m ⊕ Fin m ⊕ (Fin m × Fin m) := fun t =>
      if h : t ∈ S_trans then
        let j := (hWitness t h).choose
        if (E t (c t)).2.2 ≤ 10 * (R t - ((E (t + 1) j).2.1 + (E (t + 1) j).2.2)) then
          .inl j
        else if (E t (c t)).1 ≤ (E t j).1 then
          .inr (.inl j)
        else
          .inr (.inr (c t, j))
      else .inl (c t0)
    have hfinj : Set.InjOn f (S_trans : Set ℕ) := by
      intro s1 hs1 s2 hs2 hfeq
      by_contra hne
      wlog hlt12 : s1 < s2 generalizing s1 s2
      · exact this hs2 hs1 hfeq.symm (Ne.symm hne) (by omega)
      have hs1' : s1 ∈ S_trans := hs1
      have hs2' : s2 ∈ S_trans := hs2
      have h1_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hs1').1
      have h2_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hs2').1
      dsimp only [f] at hfeq
      rw [dif_pos hs1', dif_pos hs2'] at hfeq
      set j1 := (hWitness s1 hs1').choose
      have hj1 : j1 ≠ c s1 ∧ (E s1 j1).2.1 + (E s1 j1).2.2 = R s1 := (hWitness s1 hs1').choose_spec
      set j2 := (hWitness s2 hs2').choose
      have hj2 : j2 ≠ c s2 ∧ (E s2 j2).2.1 + (E s2 j2).2.2 = R s2 := (hWitness s2 hs2').choose_spec
      by_cases c1a : (E s1 (c s1)).2.2 ≤ 10 * (R s1 - ((E (s1 + 1) j1).2.1 + (E (s1 + 1) j1).2.2))
      · rw [if_pos c1a] at hfeq
        by_cases c2a : (E s2 (c s2)).2.2 ≤ 10 * (R s2 - ((E (s2 + 1) j2).2.1 + (E (s2 + 1) j2).2.2))
        · rw [if_pos c2a] at hfeq
          have hjEq : j1 = j2 := Sum.inl.inj hfeq
          rw [← hjEq] at hj2
          exact hType1Unique s1 s2 j1 h1_Ico.1 hlt12 h2_Ico.2 hj1.2 c1a hj2.2
        · rw [if_neg c2a] at hfeq; split_ifs at hfeq
      · rw [if_neg c1a] at hfeq
        by_cases c2a : (E s2 (c s2)).2.2 ≤ 10 * (R s2 - ((E (s2 + 1) j2).2.1 + (E (s2 + 1) j2).2.2))
        · rw [if_pos c2a] at hfeq; split_ifs at hfeq
        · rw [if_neg c2a] at hfeq
          by_cases c1b : (E s1 (c s1)).1 ≤ (E s1 j1).1
          · rw [if_pos c1b] at hfeq
            by_cases c2b : (E s2 (c s2)).1 ≤ (E s2 j2).1
            · rw [if_pos c2b] at hfeq
              have hjEq : j1 = j2 := Sum.inl.inj (Sum.inr.inj hfeq)
              rw [← hjEq] at hj2 c2a c2b
              have hP1 := (hType2Props s1 j1 h1_Ico.1 h1_Ico.2 hj1.1 hj1.2 c1b (by omega)).2 s2 hlt12 h2_Ico.2 hj2.2
              have hP2 := (hType2Props s2 j1 h2_Ico.1 h2_Ico.2 hj2.1 hj2.2 c2b (by omega)).1
              omega
            · rw [if_neg c2b] at hfeq; cases hfeq
          · rw [if_neg c1b] at hfeq
            by_cases c2b : (E s2 (c s2)).1 ≤ (E s2 j2).1
            · rw [if_pos c2b] at hfeq; cases hfeq
            · rw [if_neg c2b] at hfeq
              have hpEq : (c s1, j1) = (c s2, j2) := Sum.inr.inj (Sum.inr.inj hfeq)
              have hcEq : c s1 = c s2 := (Prod.mk.inj hpEq).1
              have hjEq : j1 = j2 := (Prod.mk.inj hpEq).2
              rw [← hjEq] at hj2 c2a c2b
              obtain ⟨hpc1, _, hbj1Lt, _⟩ :=
                hType3Props s1 j1 h1_Ico.1 h1_Ico.2 hj1.1 hj1.2 (by omega) (by omega)
              obtain ⟨hpc2, _, _, hbc2Le⟩ :=
                hType3Props s2 j1 h2_Ico.1 h2_Ico.2 hj2.1 hj2.2 (by omega) (by omega)
              have hbcConst : (E s2 (c s1)).2.1 = (E s1 (c s1)).2.1 := by
                by_contra hchg
                have hex : ∃ d, s1 + d < s2 ∧
                    ((E (s1 + d + 1) (c s1)).1 ≠ (E (s1 + d) (c s1)).1 ∨ (E (s1 + d + 1) (c s1)).2.1 ≠ (E (s1 + d) (c s1)).2.1) := by
                  by_contra hno
                  push Not at hno
                  have hconst : ∀ d, s1 + d ≤ s2 → (E (s1 + d) (c s1)).2.1 = (E s1 (c s1)).2.1 := by
                    intro d
                    induction d with
                    | zero => intro _; rfl
                    | succ d ihd =>
                      intro hle
                      rw [← Nat.add_assoc, (hno d (by omega)).2, ihd (by omega)]
                  have := hconst (s2 - s1) (by omega)
                  rw [Nat.add_sub_cancel' (le_of_lt hlt12)] at this
                  exact hchg this
                set d := Nat.find hex
                have hdSpec := Nat.find_spec hex
                have hdMin : ∀ d' < d,
                    (E (s1 + d' + 1) (c s1)).1 = (E (s1 + d') (c s1)).1 ∧ (E (s1 + d' + 1) (c s1)).2.1 = (E (s1 + d') (c s1)).2.1 := by
                  intro d' hd'
                  have hnot := Nat.find_min hex hd'
                  push Not at hnot
                  exact hnot (by omega)
                have hUnch : (E (s1 + d) (c s1)).1 = (E s1 (c s1)).1 ∧ (E (s1 + d) (c s1)).2.1 = (E s1 (c s1)).2.1 := by
                  have hrec : ∀ k ≤ d, (E (s1 + k) (c s1)).1 = (E s1 (c s1)).1 ∧ (E (s1 + k) (c s1)).2.1 = (E s1 (c s1)).2.1 := by
                    intro k
                    induction k with
                    | zero => intro _; exact ⟨rfl, rfl⟩
                    | succ k ihk =>
                      intro hkle
                      obtain ⟨h1', h2'⟩ := hdMin k (by omega)
                      obtain ⟨h3', h4'⟩ := ihk (by omega)
                      rw [← Nat.add_assoc]
                      exact ⟨h1'.trans h3', h2'.trans h4'⟩
                  exact hrec d le_rfl
                set s := s1 + d
                have hsLt : s < T := by omega
                have hss2 : s < s2 := hdSpec.1
                have hneSc : c s1 ≠ c s := by
                  intro heq
                  rcases hdSpec.2 with h1' | h2'
                  · rw [heq] at h1'; exact h1' (hsteps s hsLt).R'_def.1
                  · rw [heq] at h2'; exact h2' (hsteps s hsLt).R'_def.2.1
                have hRc : (E s (c s1)).2.1 + (E s (c s1)).2.2 = R s := by
                  by_contra hneR
                  have hu := (hsteps s hsLt).other_untouched (c s1) hneSc
                    (lt_of_le_of_ne ((hsteps s hsLt).R_ge (c s1)) hneR)
                  rcases hdSpec.2 with h1' | h2'
                  · exact h1' (congrArg (fun I => I.1) hu)
                  · exact h2' (congrArg (fun I => I.2.1) hu)
                have hRc2 : (E s2 (c s1)).2.1 + (E s2 (c s1)).2.2 = R s2 := by
                  dsimp only [R]; rw [hcEq]
                by_cases hbig : (E s (c s)).2.2 ≤
                    10 * (R s - ((E (s + 1) (c s1)).2.1 + (E (s + 1) (c s1)).2.2))
                · exact hType1Unique s s2 (c s1) (by omega) hss2 h2_Ico.2 hRc hbig hRc2
                · by_cases ha : (E s (c s)).1 ≤ (E s (c s1)).1
                  · have hp2 := (hType2Props s (c s1) (by omega) (by omega) hneSc hRc ha (by omega)).2
                      s2 hss2 h2_Ico.2 hRc2
                    rw [hcEq] at hp2
                    omega
                  · have hp3 := (hType3Props s (c s1) (by omega) (by omega) hneSc hRc (by omega) (by omega)).2.1
                    rw [hUnch.1, hUnch.2] at hp3
                    omega
              have hbMono := (tracked_seq_monotone c E hsteps hlt12 (by omega : s2 ≤ T) j1).2.1
              simp only [Nat.succ_eq_add_one] at hbMono
              rw [← hcEq] at hbc2Le
              omega
    have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hfinj
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
    omega
  have hMap : ((Finset.Ico t0 (t1 - 1)).filter (fun t => !decide (isTransStep t))).card ≤ S_trans.card := by
    apply Finset.card_le_card_of_injOn (fun t => t + 1)
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Bool.not_eq_true',
        decide_eq_false_iff_not] at ht
      simp only [S_trans, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, hNextTrans t ht.1.1 (by omega) ht.2⟩
    · intro a _ b _ hab; dsimp only at hab; omega
  have hPart : (Finset.Ico t0 (t1 - 1)).card ≤ S_trans.card +
      ((Finset.Ico t0 (t1 - 1)).filter (fun t => !decide (isTransStep t))).card := by
    have h1 : (Finset.Ico t0 (t1 - 1)).card =
        ((Finset.Ico t0 (t1 - 1)).filter (fun t => decide (isTransStep t))).card +
        ((Finset.Ico t0 (t1 - 1)).filter (fun t => !decide (isTransStep t))).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]
        cases decide (isTransStep t) <;> simp
      · rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_filter, Bool.not_eq_true'] at h1 h2
        rw [h1.2] at h2; cases h2.2
    have h2 : ((Finset.Ico t0 (t1 - 1)).filter (fun t => decide (isTransStep t))).card ≤ S_trans.card := by
      apply Finset.card_le_card
      intro t ht
      simp only [S_trans, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
      exact ⟨⟨ht.1.1, by omega⟩, ht.2⟩
    omega
  rw [Nat.card_Ico] at hPart
  omega

/-- Any constant-length sequence with no 1/(48m) drop in any interval length has length `≤ m * (2*(m^2+2m)+1)`. -/
private lemma tracked_noDrop_bound {m T : ℕ} (c : ℕ → Fin m) (E : ℕ → Fin m → Interval)
    (hsteps : ∀ t < T, TrackedStep m (c t) (E t) (E (t + 1)))
    (hnoDrop : ∀ i : Fin m, 48 * m * ((E 0 i).2.2 - (E T i).2.2) < (E 0 i).2.2) :
    T ≤ m * (2 * (m * m + 2 * m) + 1) := by
  classical
  have haux2 : ∀ (rem t0 : ℕ) (ht0 : t0 ≤ T),
      (∀ (ht0' : t0 < T) (s : ℕ), s < t0 → (E s (c s)).2.2 < (E t0 (c t0)).2.2) →
      (Finset.univ.filter (fun i : Fin m => ∀ s, s < t0 → c s ≠ i)).card ≤ rem →
      T - t0 ≤ rem * (2 * (m * m + 2 * m) + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro t0 ht0 hstrict hcard
      by_cases ht0' : t0 < T
      · exfalso
        have hcMem : c t0 ∈ Finset.univ.filter (fun i : Fin m => ∀ s, s < t0 → c s ≠ i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro s hs heq
          have hlt := hstrict ht0' s hs
          have hmono := (tracked_seq_monotone c E hsteps (le_of_lt hs) (le_of_lt ht0') (c t0)).2.2.1
          rw [heq] at hlt
          omega
        have hpos := Finset.card_pos.mpr ⟨_, hcMem⟩
        omega
      · omega
    | succ rem ih =>
      intro t0 ht0 hstrict hcard
      by_cases ht0' : t0 < T
      · set M0 := (E t0 (c t0)).2.2
        by_cases hex : ∃ t, t0 < t ∧ t < T ∧ 2 * M0 ≤ (E t (c t)).2.2
        · set t1 := Nat.find hex
          have ht1Spec := Nat.find_spec hex
          have ht1Gt : t0 < t1 := ht1Spec.1
          obtain ⟨ht1Lt, ht1Ge⟩ := ht1Spec.2
          have hEpoch : ∀ t, t0 ≤ t → t < t1 → (E t (c t)).2.2 < 2 * M0 := by
            intro t hle hlt
            by_cases hteq : t = t0
            · rw [hteq]
              have := ((hsteps t0 ht0').wf (c t0)).2
              omega
            · have hnot := Nat.find_min hex hlt
              push Not at hnot
              exact hnot (by omega) (by omega)
          have hEpLen := tracked_epoch_bound c E hsteps hnoDrop ht0' (le_of_lt ht1Lt) (le_of_lt ht1Gt) hEpoch
          have hstrict1 : ∀ (ht1' : t1 < T) (s : ℕ), s < t1 → (E s (c s)).2.2 < (E t1 (c t1)).2.2 := by
            intro ht1' s hs
            by_cases hs0 : s < t0
            · have h1 := hstrict ht0' s hs0
              dsimp only [t1] at ht1Ge ⊢; omega
            · have h1 := hEpoch s (by omega) hs
              dsimp only [t1] at ht1Ge ⊢; omega
          have hc0In : c t0 ∈ Finset.univ.filter (fun i : Fin m => ∀ s, s < t0 → c s ≠ i) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro s hs heq
            have hlt := hstrict ht0' s hs
            have hmono := (tracked_seq_monotone c E hsteps (le_of_lt hs) (le_of_lt ht0') (c t0)).2.2.1
            rw [heq] at hlt; omega
          have hc0Not : c t0 ∉ Finset.univ.filter (fun i : Fin m => ∀ s, s < t1 → c s ≠ i) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
            exact ⟨t0, ht1Gt, rfl⟩
          have hsub : Finset.univ.filter (fun i : Fin m => ∀ s, s < t1 → c s ≠ i) ⊂
              Finset.univ.filter (fun i : Fin m => ∀ s, s < t0 → c s ≠ i) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, fun heq => hc0Not (heq ▸ hc0In)⟩
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            intro s hs
            exact hi s (lt_trans hs ht1Gt)
          have hcard1 : (Finset.univ.filter (fun i : Fin m => ∀ s, s < t1 → c s ≠ i)).card ≤ rem := by
            have := Finset.card_lt_card hsub; omega
          have hrest := ih t1 (le_of_lt ht1Lt) hstrict1 hcard1
          have hmul : (rem + 1) * (2 * (m * m + 2 * m) + 1) =
              rem * (2 * (m * m + 2 * m) + 1) + (2 * (m * m + 2 * m) + 1) := by ring
          omega
        · push Not at hex
          have hEpoch : ∀ t, t0 ≤ t → t < T → (E t (c t)).2.2 < 2 * M0 := by
            intro t hle hlt
            by_cases hteq : t = t0
            · rw [hteq]; have := ((hsteps t0 ht0').wf (c t0)).2; omega
            · exact hex t (by omega) hlt
          have hEpLen := tracked_epoch_bound c E hsteps hnoDrop ht0' le_rfl (le_of_lt ht0') hEpoch
          have hmul : (rem + 1) * (2 * (m * m + 2 * m) + 1) =
              rem * (2 * (m * m + 2 * m) + 1) + (2 * (m * m + 2 * m) + 1) := by ring
          omega
      · omega
  have h0 := haux2 m 0 (Nat.zero_le T) (fun _ s hs => by cases hs) (by
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Fintype.card_fin m)
  simpa using h0

/-- Clean drop count bound: at most `48 * m * (B + 1)` drops of `48*m * L' ≤ (48*m - 1) * L`. -/
private lemma drop_count_le' (m B : ℕ) (hm : 1 ≤ m) :
    ∀ (r : ℕ) (seq : ℕ → ℕ),
      (∀ t, seq (t + 1) ≤ seq t) →
      seq 0 ≤ 2 ^ B →
      1 ≤ seq r →
      ((Finset.range r).filter (fun t => 48 * m * seq (t + 1) ≤ (48 * m - 1) * seq t)).card ≤ 48 * m * (B + 1) := by
  set K := 48 * m - 1
  have hK1 : 1 ≤ K := by omega
  have hKsucc : K + 1 = 48 * m := by omega
  have hprod : ∀ (r : ℕ) (seq : ℕ → ℕ),
      (∀ t, seq (t + 1) ≤ seq t) →
      (K + 1) ^ ((Finset.range r).filter (fun t => (K + 1) * seq (t + 1) ≤ K * seq t)).card * seq r ≤
        K ^ ((Finset.range r).filter (fun t => (K + 1) * seq (t + 1) ≤ K * seq t)).card * seq 0 := by
    intro r seq hmono
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnotmem : r ∉ (Finset.range r).filter (fun t => (K + 1) * seq (t + 1) ≤ K * seq t) := by
        simp
      split_ifs with hdrop
      · rw [Finset.card_insert_of_notMem hnotmem, pow_succ, pow_succ]
        set cnt := ((Finset.range r).filter (fun t => (K + 1) * seq (t + 1) ≤ K * seq t)).card
        calc (K + 1) ^ cnt * (K + 1) * seq (r + 1)
            = (K + 1) ^ cnt * ((K + 1) * seq (r + 1)) := by ring
          _ ≤ (K + 1) ^ cnt * (K * seq r) := Nat.mul_le_mul_left _ hdrop
          _ = K * ((K + 1) ^ cnt * seq r) := by ring
          _ ≤ K * (K ^ cnt * seq 0) := Nat.mul_le_mul_left K ih
          _ = K ^ cnt * K * seq 0 := by ring
      · exact le_trans (Nat.mul_le_mul_left _ (hmono r)) ih
  intro r seq hmono h0 hpos
  set S := (Finset.range r).filter (fun t => 48 * m * seq (t + 1) ≤ (48 * m - 1) * seq t)
  have hp : (K + 1) ^ S.card * seq r ≤ K ^ S.card * seq 0 := by
    simpa [S, K, hKsucc] using hprod r seq hmono
  by_contra hgt
  have hge : (B + 1) * K ≤ S.card := by
    have : 48 * m * (B + 1) < S.card := by omega
    have : (B + 1) * K ≤ (B + 1) * (48 * m) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h2K : 2 * K ^ K ≤ (K + 1) ^ K := bernoulli_two K hK1
  have hpowB : 2 ^ (B + 1) * K ^ ((B + 1) * K) ≤ (K + 1) ^ ((B + 1) * K) := by
    calc 2 ^ (B + 1) * K ^ ((B + 1) * K)
        = 2 ^ (B + 1) * (K ^ K) ^ (B + 1) := by rw [Nat.mul_comm (B + 1) K, pow_mul]
      _ = (2 * K ^ K) ^ (B + 1) := (Nat.mul_pow _ _ _).symm
      _ ≤ ((K + 1) ^ K) ^ (B + 1) := Nat.pow_le_pow_left h2K (B + 1)
      _ = (K + 1) ^ ((B + 1) * K) := by rw [← pow_mul, Nat.mul_comm]
  have hrem : K ^ (S.card - (B + 1) * K) ≤ (K + 1) ^ (S.card - (B + 1) * K) :=
    Nat.pow_le_pow_left (by omega) _
  have hfull : 2 ^ (B + 1) * K ^ S.card ≤ (K + 1) ^ S.card := by
    have hsplit : (B + 1) * K + (S.card - (B + 1) * K) = S.card := by omega
    calc 2 ^ (B + 1) * K ^ S.card
        = (2 ^ (B + 1) * K ^ ((B + 1) * K)) * K ^ (S.card - (B + 1) * K) := by
          rw [mul_assoc, ← pow_add, hsplit]
      _ ≤ (K + 1) ^ ((B + 1) * K) * (K + 1) ^ (S.card - (B + 1) * K) :=
          Nat.mul_le_mul hpowB hrem
      _ = (K + 1) ^ S.card := by rw [← pow_add, hsplit]
  have hKpos : 0 < K ^ S.card := pow_pos (by omega) _
  have h1 : 2 ^ (B + 1) * K ^ S.card ≤ K ^ S.card * 2 ^ B := by
    calc 2 ^ (B + 1) * K ^ S.card
        ≤ (K + 1) ^ S.card * 1 := by omega
      _ ≤ (K + 1) ^ S.card * seq r := Nat.mul_le_mul_left _ hpos
      _ ≤ K ^ S.card * seq 0 := hp
      _ ≤ K ^ S.card * 2 ^ B := Nat.mul_le_mul_left _ h0
  have h2 : 2 ^ (B + 1) ≤ 2 ^ B := by
    rw [mul_comm (K ^ S.card) (2 ^ B)] at h1
    exact Nat.le_of_mul_le_mul_right h1 hKpos
  have h3 : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ, mul_comm]
  have h4 : 0 < 2 ^ B := pow_pos (by omega) B
  omega

/-- Constant-`|eqs|` phase bound: if `ripsStep` never halts and never shrinks `eqs.length` for `T` steps,
    then `T ≤ phaseBound eqs.length B`. -/
private def phaseBound (m B : ℕ) : ℕ :=
  (m * (2 * (m * m + 2 * m) + 1) + 1) * (48 * m * m * (B + 1) + 1)

private def totalStepsBound (m B : ℕ) : ℕ :=
  (m + 1) * (phaseBound m B + 2)

private lemma tracked_phase_bound {m B T : ℕ} (hm : 1 ≤ m) (c : ℕ → Fin m) (E : ℕ → Fin m → Interval)
    (hsteps : ∀ t < T, TrackedStep m (c t) (E t) (E (t + 1)))
    (hD : ∀ i : Fin m, (E 0 i).2.2 ≤ 2 ^ B) :
    T ≤ phaseBound m B := by
  set chunk := m * (2 * (m * m + 2 * m) + 1) + 1
  set r := T / chunk
  have hchunkDrop : ∀ k < r, ∃ i : Fin m,
      48 * m * (E ((k + 1) * chunk) i).2.2 ≤ (48 * m - 1) * (E (k * chunk) i).2.2 := by
    intro k hk
    by_contra hno
    push Not at hno
    let c' : ℕ → Fin m := fun t => c (k * chunk + t)
    let E' : ℕ → Fin m → Interval := fun t => E (k * chunk + t)
    have hst' : ∀ t < chunk, TrackedStep m (c' t) (E' t) (E' (t + 1)) := by
      intro t ht
      have hlt : k * chunk + t < T := by
        have h1 : (k + 1) * chunk ≤ T := by
          calc (k + 1) * chunk ≤ r * chunk := Nat.mul_le_mul_right chunk (by omega)
            _ ≤ T := Nat.div_mul_le_self T chunk
        have h2 : (k + 1) * chunk = k * chunk + chunk := by ring
        omega
      simpa [c', E', Nat.add_assoc] using hsteps (k * chunk + t) hlt
    have hnd' : ∀ i : Fin m, 48 * m * ((E' 0 i).2.2 - (E' chunk i).2.2) < (E' 0 i).2.2 := by
      intro i
      have hni := hno i
      have hle := (tracked_seq_monotone c' E' hst' (Nat.zero_le chunk) le_rfl i).2.2.1
      have hadd : k * chunk + chunk = (k + 1) * chunk := by ring
      dsimp only [E'] at hle ⊢
      rw [Nat.add_zero, hadd] at hle ⊢
      have hmul : (48 * m - 1) * (E (k * chunk) i).2.2 + (E (k * chunk) i).2.2 =
          48 * m * (E (k * chunk) i).2.2 := by
        have : 48 * m = (48 * m - 1) + 1 := by omega
        conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
      have hsub := Nat.mul_sub (48 * m) (E (k * chunk) i).2.2 (E ((k + 1) * chunk) i).2.2
      have hpos0 : 0 < (E (k * chunk) i).2.2 := by
        have := ((hst' 0 (by dsimp only [chunk]; omega)).wf i).2
        simpa [E'] using this
      omega
    have hle := tracked_noDrop_bound c' E' hst' hnd'
    omega
  have hrLe : r ≤ 48 * m * m * (B + 1) := by
    have hcov : Finset.range r ⊆ Finset.univ.biUnion (fun i : Fin m =>
        (Finset.range r).filter (fun k =>
          48 * m * (E ((k + 1) * chunk) i).2.2 ≤ (48 * m - 1) * (E (k * chunk) i).2.2)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      obtain ⟨i, hi⟩ := hchunkDrop k hk
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hi⟩⟩
    have hcard : r ≤ ∑ i : Fin m,
        ((Finset.range r).filter (fun k =>
          48 * m * (E ((k + 1) * chunk) i).2.2 ≤ (48 * m - 1) * (E (k * chunk) i).2.2)).card := by
      calc r = (Finset.range r).card := (Finset.card_range r).symm
        _ ≤ _ := le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have heach : ∀ i : Fin m,
        ((Finset.range r).filter (fun k =>
          48 * m * (E ((k + 1) * chunk) i).2.2 ≤ (48 * m - 1) * (E (k * chunk) i).2.2)).card ≤
          48 * m * (B + 1) := by
      intro i
      by_cases hr0 : r = 0
      · rw [hr0]; simp
      · let seq : ℕ → ℕ := fun k => if k ≤ r then (E (k * chunk) i).2.2 else (E (r * chunk) i).2.2
        have hrcLe : r * chunk ≤ T := Nat.div_mul_le_self T chunk
        have hmono : ∀ t, seq (t + 1) ≤ seq t := by
          intro t
          dsimp only [seq]
          split_ifs with h1 h2 h3
          · exact (tracked_seq_monotone c E hsteps (by nlinarith) (by nlinarith) i).2.2.1
          · omega
          · have heq : t = r := by omega
            subst heq; exact le_rfl
          · exact le_rfl
        have hseq0 : seq 0 ≤ 2 ^ B := by simp only [seq, Nat.zero_le, ↓reduceIte, zero_mul]; exact hD i
        have hpos' : 1 ≤ seq r := by
          dsimp only [seq]; rw [if_pos le_rfl]
          have hrPos : 0 < r := Nat.pos_of_ne_zero hr0
          have hrcPos : 0 < r * chunk := Nat.mul_pos hrPos (by dsimp only [chunk]; omega)
          have := ((hsteps (r * chunk - 1) (by omega)).wf' i).2
          have heq : r * chunk - 1 + 1 = r * chunk := by omega
          rwa [heq] at this
        have hdc := drop_count_le' m B hm r seq hmono hseq0 hpos'
        have heqF : (Finset.range r).filter (fun k =>
              48 * m * (E ((k + 1) * chunk) i).2.2 ≤ (48 * m - 1) * (E (k * chunk) i).2.2) =
            (Finset.range r).filter (fun k => 48 * m * seq (k + 1) ≤ (48 * m - 1) * seq k) := by
          apply Finset.filter_congr
          intro k hk
          rw [Finset.mem_range] at hk
          simp [seq, show k ≤ r by omega, show k + 1 ≤ r by omega]
        rw [heqF]; exact hdc
    calc r ≤ ∑ _i : Fin m, 48 * m * (B + 1) := le_trans hcard (Finset.sum_le_sum fun i _ => heach i)
      _ = m * (48 * m * (B + 1)) := by simp
      _ = 48 * m * m * (B + 1) := by ring
  have hdiv : T < (r + 1) * chunk := by
    have h1 : chunk * r + T % chunk = T := Nat.div_add_mod T chunk
    have h2 : T % chunk < chunk := Nat.mod_lt T (by dsimp only [chunk]; omega : 0 < chunk)
    have h3 : (r + 1) * chunk = chunk * r + chunk := by ring
    omega
  have hle : (r + 1) * chunk ≤ phaseBound m B := by
    dsimp only [phaseBound]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left chunk (by omega)
  omega

/-- Full termination and correctness of `ripsRun` within `totalStepsBound eqs.length B` steps! -/
private lemma ripsRun_spec :
    ∀ (m B : ℕ) (eqs : List Interval) (pts : List Point),
      eqs.length ≤ m →
      EqsWF eqs →
      (∀ I ∈ eqs, I.2.1 + I.2.2 ≤ 2 ^ B) →
      (∀ p ∈ pts, p.1 < 2 ^ B) →
      ∀ fuel ≥ totalStepsBound m B,
        ripsRun fuel eqs pts = true ↔ ∃ f : ℕ → Bool, Satisfies f eqs pts := by
  intro m B
  induction m with
  | zero =>
    intro eqs pts hm hwf hDe hDp fuel hfuel
    have hnil : eqs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hf1 : 1 ≤ fuel := by
      have : 1 ≤ totalStepsBound 0 B := by simp [totalStepsBound, phaseBound]
      omega
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [ripsRun]
      have hspec := ripsStep_spec hwf hDe hDp
      cases hst : ripsStep [] pts with
      | inl res => rw [hst] at hspec; exact hspec
      | inr p => simp [ripsStep] at hst
  | succ m ih =>
    intro eqs pts hm hwf hDe hDp fuel hfuel
    by_cases hlt : eqs.length ≤ m
    · have hmono : totalStepsBound m B ≤ totalStepsBound (m + 1) B := by
        dsimp only [totalStepsBound, phaseBound]
        have h1 : m * (2 * (m * m + 2 * m) + 1) + 1 ≤ (m + 1) * (2 * ((m + 1) * (m + 1) + 2 * (m + 1)) + 1) + 1 := by nlinarith
        have h2 : 48 * m * m * (B + 1) + 1 ≤ 48 * (m + 1) * (m + 1) * (B + 1) + 1 := by nlinarith
        have h3 := Nat.mul_le_mul h1 h2
        exact Nat.mul_le_mul (by omega) (by omega)
      exact ih eqs pts hlt hwf hDe hDp fuel (le_trans hmono hfuel)
    · have hlen : eqs.length = m + 1 := by omega
      let stepOpt : Option (List Interval × List Point) → Option (List Interval × List Point) := fun st =>
        match st with
        | none => none
        | some (e, p) =>
          match ripsStep e p with
          | .inl _ => none
          | .inr (e', p') => some (e', p')
      let traj : ℕ → Option (List Interval × List Point) := fun t => stepOpt^[t] (some (eqs, pts))
      have hmustDrop : ∃ t ≤ phaseBound (m + 1) B,
          ∀ e p, traj t = some (e, p) →
            match ripsStep e p with
            | .inl _ => True
            | .inr (e', _) => e'.length ≤ m := by
        by_contra hno
        push Not at hno
        set P := phaseBound (m + 1) B + 1
        have htrajAll : ∀ t ≤ P, ∃ e p, traj t = some (e, p) ∧
            EqsWF e ∧ e.length = m + 1 ∧
            (∀ I ∈ e, I.2.1 + I.2.2 ≤ 2 ^ B) ∧ (∀ q ∈ p, q.1 < 2 ^ B) := by
          intro t
          induction t with
          | zero =>
            intro _
            exact ⟨eqs, pts, rfl, hwf, hlen, hDe, hDp⟩
          | succ t iht =>
            intro htP
            obtain ⟨e, p, hteq, hewf, helen, heDe, heDp⟩ := iht (by omega)
            obtain ⟨e0, p0, h0eq, h0step⟩ := hno t (by omega)
            have heq : e0 = e ∧ p0 = p := by
              rw [hteq] at h0eq
              exact Prod.mk.inj (Option.some.inj h0eq.symm)
            rw [heq.1, heq.2] at h0step
            have hspec := ripsStep_spec hewf heDe heDp
            cases hst : ripsStep e p with
            | inl res => rw [hst] at h0step; exact absurd trivial h0step
            | inr nxt =>
              rcases nxt with ⟨e', p'⟩
              rw [hst] at h0step hspec
              have hlen' : e'.length = m + 1 := by omega
              refine ⟨e', p', ?_, hspec.1, hlen', hspec.2.2.2.1, hspec.2.2.2.2.1⟩
              change stepOpt^[t + 1] (some (eqs, pts)) = some (e', p')
              rw [Function.iterate_succ_apply', show stepOpt^[t] (some (eqs, pts)) = some (e, p) from hteq]
              simp [stepOpt, hst]
        let E : ℕ → Fin (m + 1) → Interval := fun t i =>
          if h : t ≤ P then
            let e := (htrajAll t h).choose
            have hl : e.length = m + 1 := (htrajAll t h).choose_spec.choose_spec.2.2.1
            e[i.val]'(by omega)
          else (0, 1, 1)
        have htrEx : ∀ t < P, ∃ ci : Fin (m + 1), TrackedStep (m + 1) ci (E t) (E (t + 1)) := by
          intro t ht
          have ht1 : t ≤ P := le_of_lt ht
          have ht2 : t + 1 ≤ P := ht
          set e1 := (htrajAll t ht1).choose
          set p1 := (htrajAll t ht1).choose_spec.choose
          have h1 := (htrajAll t ht1).choose_spec.choose_spec
          change traj t = some (e1, p1) ∧ EqsWF e1 ∧ e1.length = m + 1 ∧
            (∀ I ∈ e1, I.2.1 + I.2.2 ≤ 2 ^ B) ∧ (∀ q ∈ p1, q.1 < 2 ^ B) at h1
          set e2 := (htrajAll (t + 1) ht2).choose
          set p2 := (htrajAll (t + 1) ht2).choose_spec.choose
          have h2 := (htrajAll (t + 1) ht2).choose_spec.choose_spec
          change traj (t + 1) = some (e2, p2) ∧ EqsWF e2 ∧ e2.length = m + 1 ∧
            (∀ I ∈ e2, I.2.1 + I.2.2 ≤ 2 ^ B) ∧ (∀ q ∈ p2, q.1 < 2 ^ B) at h2
          have hstep1 : ripsStep e1 p1 = .inr (e2, p2) := by
            have hnext : traj (t + 1) = stepOpt (traj t) :=
              Function.iterate_succ_apply' stepOpt t (some (eqs, pts))
            rw [h1.1, h2.1] at hnext
            dsimp only [stepOpt] at hnext
            cases hst : ripsStep e1 p1 with
            | inl _ => rw [hst] at hnext; cases hnext
            | inr nxt =>
              rw [hst] at hnext
              rcases nxt with ⟨a, b⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hnext
              rw [← hnext.1, ← hnext.2]
          obtain ⟨ci, hts⟩ := ripsStep_tracked h1.2.1 hstep1 (by omega)
          have hE1 : E t = fun i => e1[i.val]'(by omega) := by
            funext i; simp [E, ht1, e1]
          have hE2 : E (t + 1) = fun i => e2[i.val]'(by omega) := by
            funext i; simp [E, ht2, e2]
          have hlen1 : e1.length = m + 1 := h1.2.2.1
          rw [hE1, hE2]
          refine ⟨⟨ci.val, by omega⟩, {
            wf := fun i => hts.wf ⟨i.val, by omega⟩
            wf' := fun i => hts.wf' ⟨i.val, by omega⟩
            R_ge := fun i => hts.R_ge ⟨i.val, by omega⟩
            c_max := fun i h => hts.c_max ⟨i.val, by omega⟩ h
            no_merge := fun i hne hR => hts.no_merge ⟨i.val, by omega⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hR
            R'_def := ⟨hts.R'_def.1, hts.R'_def.2.1, hts.R'_def.2.2.1,
              fun i => hts.R'_def.2.2.2.1 ⟨i.val, by omega⟩,
              let ⟨j, hjne, hjeq⟩ := hts.R'_def.2.2.2.2
              ⟨⟨j.val, by omega⟩, fun h => hjne (Fin.ext (by simpa using congrArg Fin.val h)), hjeq⟩⟩
            other_untouched := fun i hne hlt => hts.other_untouched ⟨i.val, by omega⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hlt
            other_moved := fun i hne hR => hts.other_moved ⟨i.val, by omega⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hR
          }⟩
        let c : ℕ → Fin (m + 1) := fun t => if h : t < P then (htrEx t h).choose else ⟨0, by omega⟩
        have htr : ∀ t < P, TrackedStep (m + 1) (c t) (E t) (E (t + 1)) := by
          intro t ht
          dsimp only [c]
          rw [dif_pos ht]
          exact (htrEx t ht).choose_spec
        have hD0 : ∀ i : Fin (m + 1), (E 0 i).2.2 ≤ 2 ^ B := by
          intro i
          simp only [E, Nat.zero_le, ↓reduceDIte]
          set e0 := (htrajAll 0 (Nat.zero_le P)).choose
          have h0 := (htrajAll 0 (Nat.zero_le P)).choose_spec.choose_spec
          change traj 0 = some (e0, _) ∧ EqsWF e0 ∧ e0.length = m + 1 ∧
            (∀ I ∈ e0, I.2.1 + I.2.2 ≤ 2 ^ B) ∧ _ at h0
          have := h0.2.2.2.1 e0[i.val] (List.getElem_mem _)
          dsimp only [e0] at this ⊢
          omega
        have hbd := tracked_phase_bound (m := m + 1) (B := B) (T := P) (by omega) c E htr hD0
        dsimp only [P] at hbd
        omega
      -- Now unwind `t ≤ phaseBound (m + 1) B` steps cleanly!
      obtain ⟨tDrop, htDropLe, htDropSpec⟩ := hmustDrop
      have hunwind : ∀ (k : ℕ) (e : List Interval) (p : List Point) (f0 : ℕ),
          EqsWF e → (∀ I ∈ e, I.2.1 + I.2.2 ≤ 2 ^ B) → (∀ q ∈ p, q.1 < 2 ^ B) →
          (∀ e' p', stepOpt^[k] (some (e, p)) = some (e', p') →
            match ripsStep e' p' with
            | .inl _ => True
            | .inr (e'', _) => e''.length ≤ m) →
          totalStepsBound m B + k + 1 ≤ f0 →
          (ripsRun f0 e p = true ↔ ∃ f : ℕ → Bool, Satisfies f e p) := by
        intro k
        induction k with
        | zero =>
          intro e p f0 hewf heDe heDp hspec0 hf0
          cases f0 with
          | zero => omega
          | succ f1 =>
            simp only [ripsRun]
            have hsp := ripsStep_spec hewf heDe heDp
            have h0 := hspec0 e p rfl
            cases hst : ripsStep e p with
            | inl res => rw [hst] at hsp; exact hsp
            | inr nxt =>
              rcases nxt with ⟨e', p'⟩
              rw [hst] at hsp h0
              rw [ih e' p' h0 hsp.1 hsp.2.2.2.1 hsp.2.2.2.2.1 f1 (by omega)]
              exact hsp.2.2.2.2.2.symm
        | succ k ihk =>
          intro e p f0 hewf heDe heDp hspeck hf0
          cases f0 with
          | zero => omega
          | succ f1 =>
            simp only [ripsRun]
            have hsp := ripsStep_spec hewf heDe heDp
            cases hst : ripsStep e p with
            | inl res => rw [hst] at hsp; exact hsp
            | inr nxt =>
              rcases nxt with ⟨e', p'⟩
              rw [hst] at hsp
              have hspeck' : ∀ e'' p'', stepOpt^[k] (some (e', p')) = some (e'', p'') →
                  match ripsStep e'' p'' with
                  | .inl _ => True
                  | .inr (e''', _) => e'''.length ≤ m := by
                intro e'' p'' heq
                apply hspeck e'' p''
                rw [Function.iterate_succ_apply]
                simpa [stepOpt, hst] using heq
              rw [ihk e' p' f1 hsp.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hspeck' (by omega)]
              exact hsp.2.2.2.2.2.symm
      have hfEnough : totalStepsBound m B + tDrop + 1 ≤ fuel := by
        have h1 : totalStepsBound m B + phaseBound (m + 1) B + 1 ≤ totalStepsBound (m + 1) B := by
          dsimp only [totalStepsBound, phaseBound]
          have ha : m * (2 * (m * m + 2 * m) + 1) + 1 ≤ (m + 1) * (2 * ((m + 1) * (m + 1) + 2 * (m + 1)) + 1) + 1 := by nlinarith
          have hb : 48 * m * m * (B + 1) + 1 ≤ 48 * (m + 1) * (m + 1) * (B + 1) + 1 := by nlinarith
          have hc := Nat.mul_le_mul ha hb
          nlinarith
        omega
      exact hunwind tDrop eqs pts fuel hwf hDe hDp htDropSpec hfEnough

/-! ### 1.7 Complete Pure Function `checkWordEq` and Exact Equivalence with `H3` -/

private def checkWordEq (s : List Bool) : Bool :=
  match decodeDelim s with
  | none => false
  | some (x, w) =>
    match decodeEq x with
    | none => false
    | some (l, r) =>
      match parseLensAux (l ++ r) w with
      | none => false
      | some (pairs, rem) =>
        if !rem.isEmpty then false
        else
          match buildOffsAux pairs 0 [] with
          | none => false
          | some (_, offs) =>
            let bl := toBlocks offs l
            let br := toBlocks offs r
            if blocksTotalLen bl ≠ blocksTotalLen br then false
            else
              let (conf, eqs, pts) := mergeScanAux (bl.length + br.length) bl br
              if conf then false
              else ripsRun (totalStepsBound s.length (2 * s.length)) eqs pts

private lemma checkWordEq_iff (x w : List Bool) :
    checkWordEq (pair x w) = true ↔
      ∃ (l r : List Sym) (d : ℕ → ℕ), x = encode l r ∧
        w = (l ++ r).flatMap (fun s => match s with
          | Sym.letter _ => []
          | Sym.var i => code (d i)) ∧
        let g : Sym → List (Bool ⊕ ℕ × ℕ) := fun s => match s with
          | .letter c => [.inl c]
          | .var i => (List.range (d i)).map (fun k => .inr (i, k))
        (l.flatMap g).length = (r.flatMap g).length ∧
          ¬Relation.EqvGen (fun a b => (a, b) ∈ (l.flatMap g).zip (r.flatMap g))
            (.inl false) (.inl true) := by
  have hdp : decodeDelim (pair x w) = some (x, w) := (decodePair_iff (pair x w) x w).mpr rfl
  -- Helper: relate `flatMap g` to `expandBlocks (toBlocks offs u)`
  have hmapBlock : ∀ (offs : List (ℕ × ℕ × ℕ)) (d : ℕ → ℕ) (u : List Sym),
      (∀ i, Sym.var i ∈ u → ∃ off, lookupOff offs i = some (off, d i)) →
      ∀ (f : ℕ → Bool),
        let g : Sym → List (Bool ⊕ ℕ × ℕ) := fun s => match s with
          | .letter c => [.inl c]
          | .var i => (List.range (d i)).map (fun k => .inr (i, k))
        let F : Bool ⊕ ℕ × ℕ → Bool := fun z => match z with
          | .inl c => c
          | .inr (i, k) => match lookupOff offs i with
            | some (off, _) => f (off + k)
            | none => false
        (u.flatMap g).map F = (expandBlocks (toBlocks offs u)).map (evalSymVal f) := by
    intro offs d u hlu f
    induction u with
    | nil => simp [toBlocks, expandBlocks]
    | cons sym t ih =>
      cases sym with
      | letter c =>
        simp only [List.flatMap_cons, List.map_append, toBlocks, expandBlocks, expandBlock,
          List.map_singleton, evalSymVal]
        congr 1
        · cases c <;> simp
        · exact ih (fun i hi => hlu i (by simp [hi]))
      | var i =>
        obtain ⟨off, hoff⟩ := hlu i (by simp)
        simp only [List.flatMap_cons, List.map_append, toBlocks, hoff]
        split_ifs with h0
        · simp only [h0, List.range_zero, List.map_nil, List.nil_append]
          exact ih (fun j hj => hlu j (by simp [hj]))
        · simp only [expandBlocks, List.flatMap_cons, List.map_append, expandBlock]
          congr 1
          · simp only [List.map_map]
            apply List.map_congr_left
            intro k _
            simp [hoff, evalSymVal]
          · exact ih (fun j hj => hlu j (by simp [hj]))
  -- Converse: given any `F : Bool ⊕ ℕ × ℕ → Bool` with `F (.inl c) = c` and `OffsValid D offs`,
  -- we can build `f : ℕ → Bool` such that `f (off + k) = F (.inr (i, k))`!
  have hbuildF : ∀ (D : ℕ) (offs : List (ℕ × ℕ × ℕ)), OffsValid D offs →
      ∀ (F : Bool ⊕ ℕ × ℕ → Bool), F (.inl false) = false → F (.inl true) = true →
        ∃ f : ℕ → Bool, ∀ i off len, lookupOff offs i = some (off, len) →
          ∀ k < len, f (off + k) = F (.inr (i, k)) := by
    intro D offs hval F hFf hFt
    classical
    refine ⟨fun p =>
      if h : ∃ i off len, lookupOff offs i = some (off, len) ∧ off ≤ p ∧ p < off + len then
        let i := h.choose
        let off := h.choose_spec.choose
        F (.inr (i, p - off))
      else false, ?_⟩
    intro i off len hlu k hk
    have hex : ∃ i' off' len', lookupOff offs i' = some (off', len') ∧ off' ≤ off + k ∧ off + k < off' + len' :=
      ⟨i, off, len, hlu, by omega, by omega⟩
    dsimp only
    rw [dif_pos hex]
    set i' := hex.choose
    set off' := hex.choose_spec.choose
    set len' := hex.choose_spec.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec.choose_spec
    have hiEq : i' = i := by
      by_contra hne
      rcases hval.2 i' i off' len' off len hspec.1 hlu hne with h1 | h2 <;> omega
    subst hiEq
    have hoffEq : off' = off := by
      have h1 : lookupOff offs i' = some (off', len') := hspec.1
      rw [hlu] at h1
      exact ((Prod.mk.inj (Option.some.inj h1)).1).symm
    rw [hoffEq, Nat.add_sub_cancel_left]
  -- Helper: flatMap code on `l ++ r` matches `parseLensAux`
  have hflatEq : ∀ (syms : List Sym) (d : ℕ → ℕ),
      (((syms.filterMap fun s => match s with | .letter _ => none | .var i => some i).zip
        ((syms.filterMap fun s => match s with | .letter _ => none | .var i => some i).map d)).flatMap
          fun p => code p.2) =
      syms.flatMap (fun s => match s with | .letter _ => [] | .var i => code (d i)) := by
    intro syms d
    induction syms with
    | nil => rfl
    | cons s t ih =>
      cases s with
      | letter _ => simpa using ih
      | var i => simp [List.flatMap_cons, ih]
  -- Now prove both directions of `checkWordEq_iff`!
  constructor
  · intro htrue
    unfold checkWordEq at htrue
    rw [hdp] at htrue
    dsimp only at htrue
    cases hdeq : decodeEq x with
    | none => rw [hdeq] at htrue; cases htrue
    | some lr =>
      rcases lr with ⟨l, r⟩
      rw [hdeq] at htrue
      dsimp only at htrue
      have hxEq : x = encode l r := (decodeEq_iff x l r).mp hdeq
      cases hpl : parseLensAux (l ++ r) w with
      | none => rw [hpl] at htrue; cases htrue
      | some pr =>
        rcases pr with ⟨pairs, rem⟩
        rw [hpl] at htrue
        dsimp only at htrue
        by_cases hrem : rem.isEmpty = true
        · simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htrue
          have hremNil : rem = [] := List.isEmpty_iff.mp hrem
          subst hremNil
          cases hbo : buildOffsAux pairs 0 [] with
          | none => rw [hbo] at htrue; cases htrue
          | some doffs =>
            rcases doffs with ⟨D, offs⟩
            rw [hbo] at htrue
            dsimp only at htrue
            set bl := toBlocks offs l
            set br := toBlocks offs r
            by_cases htot : blocksTotalLen bl = blocksTotalLen br
            · rw [if_neg (not_not.mpr htot)] at htrue
              rcases hms : mergeScanAux (bl.length + br.length) bl br with ⟨conf, eqs, pts⟩
              rw [hms] at htrue
              dsimp only at htrue
              by_cases hconf : conf = true
              · rw [if_pos hconf] at htrue; cases htrue
              · have hconfF : conf = false := Bool.eq_false_iff.mpr hconf
                rw [if_neg hconf] at htrue
                -- Extract properties of `offs`, `D`, `eqs`, `pts`
                have hval0 : OffsValid 0 [] := ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ _ _ _ h => nomatch h)⟩
                obtain ⟨hvalD, _, hmemOffs, hDsum⟩ := (buildOffsAux_spec pairs 0 [] hval0).1 D offs hbo
                obtain ⟨ds, hpairsZip, hdsLen, hwEq⟩ := (parseLensAux_iff (l ++ r) w [] pairs).mp hpl
                obtain ⟨hpLt, hpLen⟩ := parseLensAux_sum_bits_le hpl
                -- Define `d : ℕ → ℕ` from `offs`
                let d : ℕ → ℕ := fun i => match lookupOff offs i with | some (_, len) => len | none => 0
                have hluAll : ∀ i, Sym.var i ∈ l ++ r → ∃ off, lookupOff offs i = some (off, d i) := by
                  intro i hi
                  have hfm : i ∈ (l ++ r).filterMap (fun s => match s with | .letter _ => none | .var j => some j) := by
                    rw [List.mem_filterMap]; exact ⟨.var i, hi, rfl⟩
                  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hfm
                  have hpmem : (i, ds[idx]'(by omega)) ∈ pairs := by
                    rw [hpairsZip, List.mem_iff_getElem]
                    exact ⟨idx, by simp only [List.length_zip, hdsLen, min_self]; exact hidx,
                      by simp only [List.getElem_zip, hget]⟩
                  obtain ⟨off, hoff⟩ := hmemOffs _ hpmem
                  exact ⟨off, by simp [d, hoff]⟩
                have hpairsD : pairs = ((l ++ r).filterMap fun s => match s with | .letter _ => none | .var i => some i).zip
                    (((l ++ r).filterMap fun s => match s with | .letter _ => none | .var i => some i).map d) := by
                  rw [hpairsZip]
                  apply List.ext_getElem (by simp only [List.length_zip, List.length_map, hdsLen, min_self])
                  intro k hk1 hk2
                  simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq, true_and]
                  have hmemk : (((l ++ r).filterMap fun s => match s with | .letter _ => none | .var i => some i)[k]'(by simp at hk1; omega),
                      ds[k]'(by simp at hk1; omega)) ∈ pairs := by
                    rw [hpairsZip, List.mem_iff_getElem]
                    exact ⟨k, hk1, by simp [List.getElem_zip]⟩
                  obtain ⟨off, hoff⟩ := hmemOffs _ hmemk
                  dsimp only at hoff
                  dsimp only [d]
                  rw [hoff]
                have hwFinal : w = (l ++ r).flatMap (fun s => match s with
                    | Sym.letter _ => [] | Sym.var i => code (d i)) := by
                  rw [hwEq, List.append_nil, hpairsD, hflatEq]
                -- Bounds for `ripsRun_spec`:
                have hMle : (l ++ r).length ≤ (pair x w).length := by
                  have h1 : (l ++ r).length ≤ x.length := by rw [hxEq]; exact input_bound l r
                  have h2 := decodeDelim_length_le hdp
                  omega
                have hblLe : bl.length + br.length ≤ (pair x w).length := by
                  have h1 := toBlocks_length_le offs l
                  have h2 := toBlocks_length_le offs r
                  simp only [List.length_append] at hMle
                  dsimp only [bl, br]
                  omega
                have hmsSpec := mergeScanAux_spec (bl.length + br.length) bl br le_rfl
                  (toBlocks_wellFormed offs l) (toBlocks_wellFormed offs r) htot
                rw [hms] at hmsSpec
                dsimp only at hmsSpec
                obtain ⟨heqsWf, hcardLe, hDms, hsatMs⟩ := hmsSpec
                have hDbl : ∀ b ∈ bl, b.1 = true → b.2.1 + b.2.2 ≤ D := by
                  intro b hb hbv
                  have haux : ∀ u, b ∈ toBlocks offs u → b.1 = true → b.2.1 + b.2.2 ≤ D := by
                    intro u
                    induction u with
                    | nil => intro h; cases h
                    | cons s t ihu =>
                      cases s with
                      | letter _ =>
                        intro h
                        rcases List.mem_cons.mp h with rfl | h'
                        · intro hc; cases hc
                        · exact ihu h'
                      | var i =>
                        intro h
                        simp only [toBlocks] at h
                        cases hlu : lookupOff offs i with
                        | none => rw [hlu] at h; exact ihu h
                        | some q =>
                          rcases q with ⟨off, len⟩
                          rw [hlu] at h
                          dsimp only at h
                          split_ifs at h with h0
                          · exact ihu h
                          · rcases List.mem_cons.mp h with rfl | h'
                            · intro _; exact hvalD.1 i off len hlu
                            · exact ihu h'
                  exact haux l hb hbv
                have hDbr : ∀ b ∈ br, b.1 = true → b.2.1 + b.2.2 ≤ D := by
                  intro b hb hbv
                  have haux : ∀ u, b ∈ toBlocks offs u → b.1 = true → b.2.1 + b.2.2 ≤ D := by
                    intro u
                    induction u with
                    | nil => intro h; cases h
                    | cons s t ihu =>
                      cases s with
                      | letter _ =>
                        intro h
                        rcases List.mem_cons.mp h with rfl | h'
                        · intro hc; cases hc
                        · exact ihu h'
                      | var i =>
                        intro h
                        simp only [toBlocks] at h
                        cases hlu : lookupOff offs i with
                        | none => rw [hlu] at h; exact ihu h
                        | some q =>
                          rcases q with ⟨off, len⟩
                          rw [hlu] at h
                          dsimp only at h
                          split_ifs at h with h0
                          · exact ihu h
                          · rcases List.mem_cons.mp h with rfl | h'
                            · intro _; exact hvalD.1 i off len hlu
                            · exact ihu h'
                  exact haux r hb hbv
                obtain ⟨hDe, hDp⟩ := hDms D hDbl hDbr
                have hDlt : D ≤ 2 ^ (2 * (pair x w).length) := by
                  have hsumLe : (pairs.map Prod.snd).sum ≤ pairs.length * 2 ^ w.length := by
                    have haux : ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, p.2 < 2 ^ w.length) →
                        (ps.map Prod.snd).sum ≤ ps.length * 2 ^ w.length := by
                      intro ps
                      induction ps with
                      | nil => intro _; simp
                      | cons q qt ihq =>
                        intro hq
                        simp only [List.map_cons, List.sum_cons, List.length_cons]
                        have h1 := hq q (by simp)
                        have h2 := ihq (fun p hp => hq p (by simp [hp]))
                        have hmul : (qt.length + 1) * 2 ^ w.length = qt.length * 2 ^ w.length + 2 ^ w.length := by ring
                        omega
                    exact haux pairs hpLt
                  have hwLe : w.length ≤ (pair x w).length := by
                    have := decodeDelim_length_le hdp; omega
                  have hplLe : pairs.length ≤ (pair x w).length := le_trans hpLen hMle
                  have hpow1 : pairs.length ≤ 2 ^ (pair x w).length :=
                    le_trans hplLe (le_of_lt Nat.lt_two_pow_self)
                  have hpow2 : 2 ^ w.length ≤ 2 ^ (pair x w).length :=
                    Nat.pow_le_pow_right (by omega) hwLe
                  calc D ≤ 0 + (pairs.map Prod.snd).sum := hDsum
                    _ = (pairs.map Prod.snd).sum := Nat.zero_add _
                    _ ≤ pairs.length * 2 ^ w.length := hsumLe
                    _ ≤ 2 ^ (pair x w).length * 2 ^ (pair x w).length := Nat.mul_le_mul hpow1 hpow2
                    _ = 2 ^ (2 * (pair x w).length) := by rw [← pow_add, two_mul]
                have hDpLt : ∀ p ∈ pts, p.1 < 2 ^ (2 * (pair x w).length) :=
                  fun p hp => lt_of_lt_of_le (hDp p hp) hDlt
                have hDeLe : ∀ I ∈ eqs, I.2.1 + I.2.2 ≤ 2 ^ (2 * (pair x w).length) :=
                  fun I hI => le_trans (hDe I hI) hDlt
                obtain ⟨f, hfSat⟩ := (ripsRun_spec (pair x w).length (2 * (pair x w).length) eqs pts
                  (by omega) heqsWf hDeLe hDpLt _ le_rfl).mp htrue
                have hexpEq : (expandBlocks bl).map (evalSymVal f) = (expandBlocks br).map (evalSymVal f) :=
                  (hsatMs f).mpr ⟨hconfF, hfSat⟩
                refine ⟨l, r, d, hxEq, hwFinal, ?_⟩
                rw [separated_iff]
                let F : Bool ⊕ ℕ × ℕ → Bool := fun z => match z with
                  | .inl c => c
                  | .inr (i, k) => match lookupOff offs i with
                    | some (off, _) => f (off + k)
                    | none => false
                refine ⟨F, rfl, rfl, ?_⟩
                rw [hmapBlock offs d l (fun i hi => hluAll i (List.mem_append_left r hi)) f,
                    hmapBlock offs d r (fun i hi => hluAll i (List.mem_append_right l hi)) f]
                exact hexpEq
            · rw [if_pos htot] at htrue; cases htrue
        · simp only [Bool.not_eq_true'] at htrue
          have hrf : rem.isEmpty = false := Bool.eq_false_iff.mpr hrem
          simp only [hrf, ↓reduceIte] at htrue
          cases htrue
  · rintro ⟨l, r, d, hxEq, hwEq, hsep⟩
    rw [separated_iff] at hsep
    obtain ⟨F, hFf, hFt, hmapEq⟩ := hsep
    have hdeq : decodeEq x = some (l, r) := (decodeEq_iff x l r).mpr hxEq
    set vars := (l ++ r).filterMap (fun s => match s with | .letter _ => none | .var i => some i)
    set pairs := vars.zip (vars.map d)
    have hpl : parseLensAux (l ++ r) w = some (pairs, []) := by
      apply (parseLensAux_iff (l ++ r) w [] pairs).mpr
      refine ⟨vars.map d, rfl, List.length_map _, ?_⟩
      rw [List.append_nil, hflatEq, hwEq]
    have hcons : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p.2 = q.2 := by
      intro p hp q hq heq
      obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨k2, hk2, rfl⟩ := List.mem_iff_getElem.mp hq
      simp only [pairs, List.getElem_zip, List.getElem_map] at heq ⊢
      rw [heq]
    have hval0 : OffsValid 0 [] := ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ _ _ _ h => nomatch h)⟩
    obtain ⟨D, offs, hbo⟩ := (buildOffsAux_spec pairs 0 [] hval0).2 hcons (fun _ _ _ _ h => nomatch h)
    obtain ⟨hvalD, _, hmemOffs, hDsum⟩ := (buildOffsAux_spec pairs 0 [] hval0).1 D offs hbo
    have hluAll : ∀ i, Sym.var i ∈ l ++ r → ∃ off, lookupOff offs i = some (off, d i) := by
      intro i hi
      have hfm : i ∈ vars := by rw [List.mem_filterMap]; exact ⟨.var i, hi, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hfm
      have hpmem : (i, d i) ∈ pairs := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by simp [pairs, hidx], by simp [pairs, List.getElem_zip, hget]⟩
      exact hmemOffs _ hpmem
    obtain ⟨f, hfEq⟩ := hbuildF D offs hvalD F hFf hFt
    have hfMap : ∀ (u : List Sym),
        (∀ i, Sym.var i ∈ u → ∃ off, lookupOff offs i = some (off, d i)) →
        (u.flatMap fun s => match s with
          | .letter c => [.inl c]
          | .var i => (List.range (d i)).map (fun k => .inr (i, k))).map F =
        (expandBlocks (toBlocks offs u)).map (evalSymVal f) := by
      intro u hlu
      induction u with
      | nil => simp [toBlocks, expandBlocks]
      | cons sym t ihu =>
        cases sym with
        | letter c =>
          simp only [List.flatMap_cons, List.map_append, toBlocks, expandBlocks, expandBlock,
            List.map_singleton, evalSymVal]
          congr 1
          · cases c <;> simp [hFf, hFt]
          · exact ihu (fun i hi => hlu i (by simp [hi]))
        | var i =>
          obtain ⟨off, hoff⟩ := hlu i (by simp)
          simp only [List.flatMap_cons, List.map_append, toBlocks, hoff]
          split_ifs with h0
          · simp only [h0, List.range_zero, List.map_nil, List.nil_append]
            exact ihu (fun j hj => hlu j (by simp [hj]))
          · simp only [expandBlocks, List.flatMap_cons, List.map_append, expandBlock]
            congr 1
            · simp only [List.map_map]
              apply List.map_congr_left
              intro k hk
              rw [List.mem_range] at hk
              simp only [Function.comp_apply, evalSymVal]
              exact (hfEq i off (d i) hoff k hk).symm
            · exact ihu (fun j hj => hlu j (by simp [hj]))
    set bl := toBlocks offs l
    set br := toBlocks offs r
    have hexpEq : (expandBlocks bl).map (evalSymVal f) = (expandBlocks br).map (evalSymVal f) := by
      rw [← hfMap l (fun i hi => hluAll i (List.mem_append_left r hi)),
          ← hfMap r (fun i hi => hluAll i (List.mem_append_right l hi))]
      exact hmapEq
    have htot : blocksTotalLen bl = blocksTotalLen br := by
      have hlen1 := congrArg List.length hexpEq
      simp only [List.length_map] at hlen1
      rw [expandBlocks_length (toBlocks_wellFormed offs l),
          expandBlocks_length (toBlocks_wellFormed offs r)] at hlen1
      exact hlen1
    have hmsSpec := mergeScanAux_spec (bl.length + br.length) bl br le_rfl
      (toBlocks_wellFormed offs l) (toBlocks_wellFormed offs r) htot
    rcases hms : mergeScanAux (bl.length + br.length) bl br with ⟨conf, eqs, pts⟩
    rw [hms] at hmsSpec
    dsimp only at hmsSpec
    obtain ⟨heqsWf, hcardLe, hDms, hsatMs⟩ := hmsSpec
    obtain ⟨hconfF, hfSat⟩ := (hsatMs f).mp hexpEq
    -- Bounds for `ripsRun_spec`:
    obtain ⟨hpLt, hpLen⟩ := parseLensAux_sum_bits_le hpl
    have hMle : (l ++ r).length ≤ (pair x w).length := by
      have h1 : (l ++ r).length ≤ x.length := by rw [hxEq]; exact input_bound l r
      have h2 := decodeDelim_length_le hdp
      omega
    have hblLe : bl.length + br.length ≤ (pair x w).length := by
      have h1 := toBlocks_length_le offs l
      have h2 := toBlocks_length_le offs r
      simp only [List.length_append] at hMle
      dsimp only [bl, br]
      omega
    have hDbl : ∀ b ∈ bl, b.1 = true → b.2.1 + b.2.2 ≤ D := by
      intro b hb hbv
      have haux : ∀ u, b ∈ toBlocks offs u → b.1 = true → b.2.1 + b.2.2 ≤ D := by
        intro u
        induction u with
        | nil => intro h; cases h
        | cons s t ihu =>
          cases s with
          | letter _ =>
            intro h
            rcases List.mem_cons.mp h with rfl | h'
            · intro hc; cases hc
            · exact ihu h'
          | var i =>
            intro h
            simp only [toBlocks] at h
            cases hlu : lookupOff offs i with
            | none => rw [hlu] at h; exact ihu h
            | some q =>
              rcases q with ⟨off, len⟩
              rw [hlu] at h
              dsimp only at h
              split_ifs at h with h0
              · exact ihu h
              · rcases List.mem_cons.mp h with rfl | h'
                · intro _; exact hvalD.1 i off len hlu
                · exact ihu h'
      exact haux l hb hbv
    have hDbr : ∀ b ∈ br, b.1 = true → b.2.1 + b.2.2 ≤ D := by
      intro b hb hbv
      have haux : ∀ u, b ∈ toBlocks offs u → b.1 = true → b.2.1 + b.2.2 ≤ D := by
        intro u
        induction u with
        | nil => intro h; cases h
        | cons s t ihu =>
          cases s with
          | letter _ =>
            intro h
            rcases List.mem_cons.mp h with rfl | h'
            · intro hc; cases hc
            · exact ihu h'
          | var i =>
            intro h
            simp only [toBlocks] at h
            cases hlu : lookupOff offs i with
            | none => rw [hlu] at h; exact ihu h
            | some q =>
              rcases q with ⟨off, len⟩
              rw [hlu] at h
              dsimp only at h
              split_ifs at h with h0
              · exact ihu h
              · rcases List.mem_cons.mp h with rfl | h'
                · intro _; exact hvalD.1 i off len hlu
                · exact ihu h'
      exact haux r hb hbv
    obtain ⟨hDe, hDp⟩ := hDms D hDbl hDbr
    have hDlt : D ≤ 2 ^ (2 * (pair x w).length) := by
      have hsumLe : (pairs.map Prod.snd).sum ≤ pairs.length * 2 ^ w.length := by
        have haux : ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, p.2 < 2 ^ w.length) →
            (ps.map Prod.snd).sum ≤ ps.length * 2 ^ w.length := by
          intro ps
          induction ps with
          | nil => intro _; simp
          | cons q qt ihq =>
            intro hq
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hq q (by simp)
            have h2 := ihq (fun p hp => hq p (by simp [hp]))
            have hmul : (qt.length + 1) * 2 ^ w.length = qt.length * 2 ^ w.length + 2 ^ w.length := by ring
            omega
        exact haux pairs hpLt
      have hwLe : w.length ≤ (pair x w).length := by
        have := decodeDelim_length_le hdp; omega
      have hplLe : pairs.length ≤ (pair x w).length := le_trans hpLen hMle
      have hpow1 : pairs.length ≤ 2 ^ (pair x w).length :=
        le_trans hplLe (le_of_lt Nat.lt_two_pow_self)
      have hpow2 : 2 ^ w.length ≤ 2 ^ (pair x w).length :=
        Nat.pow_le_pow_right (by omega) hwLe
      calc D ≤ 0 + (pairs.map Prod.snd).sum := hDsum
        _ = (pairs.map Prod.snd).sum := Nat.zero_add _
        _ ≤ pairs.length * 2 ^ w.length := hsumLe
        _ ≤ 2 ^ (pair x w).length * 2 ^ (pair x w).length := Nat.mul_le_mul hpow1 hpow2
        _ = 2 ^ (2 * (pair x w).length) := by rw [← pow_add, two_mul]
    have hDpLt : ∀ p ∈ pts, p.1 < 2 ^ (2 * (pair x w).length) :=
      fun p hp => lt_of_lt_of_le (hDp p hp) hDlt
    have hDeLe : ∀ I ∈ eqs, I.2.1 + I.2.2 ≤ 2 ^ (2 * (pair x w).length) :=
      fun I hI => le_trans (hDe I hI) hDlt
    unfold checkWordEq
    rw [hdp]
    dsimp only
    rw [hdeq]
    dsimp only
    rw [hpl]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbo]
    rw [if_neg (not_not.mpr htot)]
    rw [hms]
    simp only [hconfF, Bool.false_eq_true, ↓reduceIte]
    exact (ripsRun_spec (pair x w).length (2 * (pair x w).length) eqs pts
      (by omega) heqsWf hDeLe hDpLt _ le_rfl).mpr ⟨f, hfSat⟩

end OMA.WordEqInNPR1H3


/-! ## Part 2: Finite-Alphabet Polynomial-Time TM2 Library -/
-- PolyTime TM2 library: Formal Conjectures, Robert Thomas Collins (MIT), and @istamenkovic
-- Adapted here to carry `∀ k, Finite (m.tm.Γ k)` through every combinator.

namespace OMA.WordEqInNPR1H3.PT

open Computability

section BitstringEncodings

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

/-- Transport a `BitstringEncoding` along an injection `f` with left inverse `g`. -/
abbrev ofLeftInverse [BitstringEncoding β] (f : α → β) (g : β → Option α)
    (h : ∀ x, g (f x) = some x) : BitstringEncoding α where
  encode a := bitEncode (f a)
  decode l := (bitDecode l).bind g
  decode_encode a := by simp [h]

/-  Ground instances -/

/-- `ℕ` is encoded by its (little-endian) binary representation, as in
`Computability.encodeNat`. -/
instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/-  Self-delimiting blocks

To concatenate encodings of multipartite data structures,
we need each piece to announce its own end.
`delimit` writes each payload bit `b` as `true :: b :: ·` and terminates with `false`;
`undelimit` parses one such block off the front of the input. -/

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks.

This is the auxiliary, fuel-carrying implementation of `undelimitBlocks`; since every block
is nonempty, `input.length` is always enough fuel. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    -- `p.1` is the parsed block and `p.2` the remaining input; using projections rather than a
    -- pattern-matching lambda keeps the body free of matchers.
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input.

Since every block is nonempty, `input.length` bounds the number of blocks, so it always
suffices as fuel for `undelimitBlocksAux`. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-  Derived instances -/

/-- A pair is encoded as a self-delimiting block for the first component followed by the
encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

/-- A subtype inherits the encoding of the ambient type; decoding additionally checks the
defining predicate. -/
abbrev ofSubtype {p : α → Prop} [BitstringEncoding α] [DecidablePred p] :
    BitstringEncoding (Subtype p) where
  encode x := bitEncode x.val
  decode input := (bitDecode input).bind fun a => if h : p a then some ⟨a, h⟩ else none
  decode_encode x := by simp [x.property]

/-- `ℕ+` is encoded as the subtype `{n : ℕ // 0 < n}` it is defined to be. -/
instance : BitstringEncoding ℕ+ :=
  ofSubtype (p := fun n : ℕ => 0 < n)

/-- `ℤ` is encoded via the pair `(n.toNat, (-n).toNat)` (one component is always `0`). -/
instance : BitstringEncoding ℤ :=
  ofLeftInverse (fun n : ℤ => (n.toNat, (-n).toNat))
    (fun p => some ((p.1 : ℤ) - (p.2 : ℤ))) (fun n => congrArg some (by dsimp only; omega))

/-- `ℚ` is encoded as its (reduced) numerator-denominator pair. -/
instance : BitstringEncoding ℚ :=
  ofLeftInverse (fun q : ℚ => (q.num, q.den))
    (fun p => some ((p.1 : ℚ) / (p.2 : ℚ))) (fun q => by simp [Rat.num_div_den])

end BitstringEncoding

end BitstringEncodings

open Computability Turing
namespace ComplexityTheory
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  ∃ m : TM2ComputableInPolyTime ea.encode eb.encode f, ∀ k, Finite (m.tm.Γ k)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode, fun _ => inferInstanceAs (Finite Bool)⟩
end ComplexityTheory


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/429658331daccea06b9dd313aeff7900bbfc092d/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H1.R1.H3.lean
/-
MIT License

Copyright (c) 2026 Robert Thomas Collins and contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

section
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih
private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl
private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0
private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]
private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)
private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega
private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]
private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]
private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)
private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)
private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]
/-- Deterministic tape transfers often agree on control and registers by reduction.
Only the finitely many stack contents require inspection. -/
private theorem stackAgreement {K Λ σ : Type*} {Γ : K → Type*} {x y : TM2.Cfg Γ Λ σ}
    (hl : x.l = y.l) (hv : x.var = y.var) (hs : ∀ i, x.stk i = y.stk i) :
    some x = some y := by
  cases x
  cases y
  simp_all
  exact funext hs

/-- Lifting a successful single step suffices to lift any successful finite run. -/
private theorem simulateSteps {X Y : Type*} {src : X → Option X} {dst : Y → Option Y}
    (embed : X → Y) (one : ∀ x y, src x = some y → dst (embed x) = some (embed y))
    {n : ℕ} {x y : X} (run : (flip bind src)^[n] (some x) = some y) :
    (flip bind dst)^[n] (some (embed x)) = some (embed y) := by
  induction n generalizing x with
  | zero => cases run; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,flip_bind_some] at run ⊢
    cases h : src x with
    | none => rw [h,iterate_bind_none] at run; cases run
    | some z => rw [one x z h]; exact ih (h ▸ run)

section
variable {K K' L L' V V' : Type} {Γ : K' → Type}
variable (slot : K → K') (label : L → L') (get : V' → V) (put : V' → V → V')
  (finish : TM2.Stmt Γ L' V')

/-- Embed a machine instruction into the larger register and stack space. -/
private def liftInstruction :
    TM2.Stmt (fun k => Γ (slot k)) L V → TM2.Stmt Γ L' V'
  | .push k f s => .push (slot k) (fun v => f (get v)) (liftInstruction s)
  | .peek k f s => .peek (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .pop k f s => .pop (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .load f s => .load (fun v => put v (f (get v))) (liftInstruction s)
  | .branch p s t => .branch (fun v => p (get v)) (liftInstruction s) (liftInstruction t)
  | .goto f => .goto (fun v => label (f (get v)))
  | .halt => finish

private theorem liftInstruction_correct [DecidableEq K] [DecidableEq K']
    (pack : V → V') (target : Option L → Option L')
    (mem : (∀ k, List (Γ (slot k))) → ∀ i, List (Γ i))
    (readVar : ∀ v, get (pack v) = v) (writeVar : ∀ v w, put (pack v) w = pack w)
    (readMem : ∀ s k, mem s (slot k) = s k)
    (writeMem : ∀ s k w, Function.update (mem s) (slot k) w = mem (Function.update s k w))
    (jump : ∀ l, target (some l) = some (label l))
    (stop : ∀ v s, TM2.stepAux finish (pack v) (mem s) = ⟨target none,pack v,mem s⟩)
    (q : TM2.Stmt (fun k => Γ (slot k)) L V) (v : V) (s : ∀ k, List (Γ (slot k))) :
    TM2.stepAux (liftInstruction slot label get put finish q) (pack v) (mem s) =
      (fun c : TM2.Cfg (fun k => Γ (slot k)) L V => ⟨target c.l,pack c.var,mem c.stk⟩)
        (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem] using ih v (Function.update s k (f v :: s k))
  | peek k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeVar] using ih (f v (s k).head?) s
  | pop k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem,writeVar] using ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,writeVar] using ih (f v) s
  | branch p q t ih jt =>
    simp only [liftInstruction,TM2.stepAux,readVar]
    cases p v <;> first | exact jt v s | exact ih v s
  | goto f => simp only [liftInstruction,TM2.stepAux,readVar,jump]
  | halt => exact stop v s
end

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)
private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩
/-- Read one symbol and push it to the accumulator on each transition. -/
private theorem reverseScan {X : Type} (step : X → Option X)
    (scan : List Bool → List Bool → X) (exit : List Bool → X)
    (empty : ∀ acc, step (scan [] acc) = some (exit acc))
    (next : ∀ b xs acc, step (scan (b::xs) acc) = some (scan xs (b::acc)))
    (xs acc : List Bool) :
    (flip bind step)^[xs.length+1] (some (scan xs acc)) = some (exit (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil,zero_add,Function.iterate_one,flip_bind_some]
    exact empty acc
  | cons b xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply,flip_bind_some,next,ih]
    simp [List.reverse_cons,List.append_assoc]
private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  apply reverseScan fstTM.step (fun xs acc => mkFstCfg (some 0) none (delimit xs ++ rest) acc) (fun acc => mkFstCfg (some 1) none rest acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  apply reverseScan fstTM.step (fun zs acc => mkFstCfg (some 2) none acc zs) (fun acc => mkFstCfg none none acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))
private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl
lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]
lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]
lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega
lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega
private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩
private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))
private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt
private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]
private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse
private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev singletonTM (tag : Bool) : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (if tag then .push 0 (fun _ => false) (.push 0 (fun _ => false) (.push 0 (fun _ => true) (.push 0 (fun _ => false) (.goto (fun _ => 1))))) else .push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)
private abbrev mkSingCfg (tag : Bool) (l : Option (Fin 2)) (s0 s1 : List Bool) : (singletonTM tag).Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sing_p0 (tag : Bool) (xs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[xs.length + 1] (some (mkSingCfg tag (some 0) xs acc)) =
      some (mkSingCfg tag (some 1) (false :: (if tag then [true,false,false] else [])) (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (singletonTM tag).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    cases tag <;> simp only [Bool.false_eq_true, singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and] <;> funext i <;> fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 0) (b :: xs) acc) =
        some (mkSingCfg tag (some 0) xs (b :: acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sing_p1 (tag : Bool) (rs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[rs.length + 1] (some (mkSingCfg tag (some 1) acc rs)) =
      some (mkSingCfg tag none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 1) acc (b :: rs)) =
        some (mkSingCfg tag (some 1) (true :: b :: acc) rs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]
private theorem delimitedOutput {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (tag : Bool) (f : α → β) (h : ∀ x, bitEncode (f x) = delimit (bitEncode x) ++ (if tag then [true,false,false] else [])) :
    IsPolyTime f := by
  refine ⟨{
    tm := singletonTM tag
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime (singletonTM tag) (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (f x))))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [h x]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (singletonTM tag) X = mkSingCfg tag (some 0) X [] := rfl
  have hhalt : mkSingCfg tag none (delimit X ++ (if tag then [true,false,false] else [])) [] = haltList (singletonTM tag) (delimit X ++ (if tag then [true,false,false] else [])) := rfl
  have hp0 := sing_p0 tag X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 tag X.reverse (false :: (if tag then [true,false,false] else []))
  rw [delimitRevAux_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans (singletonTM tag).step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega
theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) :=
  delimitedOutput false _ (fun x => by simp [bitEncode_singleton])
private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool
private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ
private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks
private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)
private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt
private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩
private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)
@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other
private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)
private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmI.K) (L:=C.tmI.Λ) (L':=C.FΛ) (V:=C.tmI.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
    (fun v => (v1,v,v3)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inl i))) (C.mergeI baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | j | _) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vi Si
  refine run.trans ?_
  generalize TM2.stepAux q vi Si = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmI (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inl l)) = C.liftI (.inl 2) (C.tmI.m l)) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by

  refine simulateSteps (C.embedI (Sum.inl 2) v1 v3 baseStk) ?_ heval
  rintro ⟨_ | li,vi,Si⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other
private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)
private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmS.K) (L:=C.tmS.Λ) (L':=C.FΛ) (V:=C.tmS.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
    (fun v => (v1,v2,v)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inr i))) (C.mergeS baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | _ | j) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vs Ss
  refine run.trans ?_
  generalize TM2.stepAux q vs Ss = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmS (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inr l)) = C.liftS (.inl 9) (C.tmS.m l)) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by

  refine simulateSteps (C.embedS (Sum.inl 9) v1 v2 baseStk) ?_ heval
  rintro ⟨_ | ls,vs,Ss⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
private abbrev Word := List Bool
private inductive PortBlock where
  | idle
  | input (bits : Word)
  | output (bits : Word)

private def PortBlock.stacks (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool) :
    PortBlock → ∀ k, List (M.Γ k)
  | .idle => fun _ => []
  | .input w => (initList M (w.map input.invFun)).stk
  | .output w => (haltList M (w.map output.invFun)).stk

private def FoldData.frame (C : FoldData) (pc : Option C.FΛ) (a b c d e : Word)
    (i s : PortBlock := .idle) : C.fTM.Cfg :=
  C.mkCfg pc C.initVar fun
    | .inl j => match j with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
    | .inr (.inl k) => i.stacks C.tmI C.inI C.outI k
    | .inr (.inr k) => s.stacks C.tmS C.inS C.outS k

/-- The saved words describe the caller's stacks while a block is transferred. -/
private inductive BlockPhase where
  | saveContext (tail : Word)
  | loadInit (tail context : Word)
  | readInit (tail context : Word)
  | takeItem (tail context acc : Word)
  | loadItem (tail context acc : Word)
  | loadAcc (tail context args : Word)
  | loadContext (tail args : Word)
  | restoreContext (tail args : Word)
  | readStep (tail context : Word)
  | clearContext (acc : Word)
  | giveResult

private def FoldData.scanning (C : FoldData) (p : BlockPhase) (unread seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 0)) (delimit unread ++ t) seen [] [] seen
  | .loadInit t a => C.frame (some (.inl 1)) t a [] [] unread (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 2)) t a seen [] [] (.output unread) .idle
  | .takeItem t a b => C.frame (some (.inl 4)) (delimit unread ++ t) a b seen []
  | .loadItem t a b => C.frame (some (.inl 5)) t a b unread [] .idle (.input seen)
  | .loadAcc t a args => C.frame (some (.inl 6)) t a unread [] [] .idle
      (.input (seen.flatMap (fun b => [true,b]) ++ args))
  | .loadContext t args => C.frame (some (.inl 7)) t unread [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inl 8)) t seen [] [] unread .idle (.input args)
  | .readStep t a => C.frame (some (.inl 9)) t a seen [] [] .idle (.output unread)
  | .clearContext acc => C.frame (some (.inl 10)) [] unread acc [] []
  | .giveResult => C.frame (some (.inl 11)) seen [] unread [] []

private def FoldData.afterBlock (C : FoldData) (p : BlockPhase) (seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 1)) t seen [] [] seen
  | .loadInit t a => C.frame (some (.inr (.inl C.tmI.main))) t a [] [] [] (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 3)) t a seen [] []
  | .takeItem t a b => C.frame (some (.inl 5)) t a b seen []
  | .loadItem t a b => C.frame (some (.inl 6)) t a b [] [] .idle (.input (false::seen))
  | .loadAcc t a args => C.frame (some (.inl 7)) t a [] [] [] .idle
      (.input (true::false::(seen.flatMap (fun b => [true,b]) ++ args)))
  | .loadContext t args => C.frame (some (.inl 8)) t [] [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inr (.inr C.tmS.main))) t seen [] [] [] .idle (.input args)
  | .readStep t a => C.frame (some (.inl 3)) t a seen [] []
  | .clearContext acc => C.frame (some (.inl 11)) [] [] acc [] []
  | .giveResult => C.frame none seen [] [] [] []

private theorem FoldData.finishBlock (C : FoldData) (p : BlockPhase) (seen : Word) :
    C.fTM.step (C.scanning p [] seen) = some (C.afterBlock p seen) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moreBlock (C : FoldData) (p : BlockPhase) (b : Bool) (xs seen : Word) :
    C.fTM.step (C.scanning p (b::xs) seen) = some (C.scanning p xs (b::seen)) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moveBlock (C : FoldData) (p : BlockPhase) (xs : Word) :
    (flip bind C.fTM.step)^[xs.length+1] (some (C.scanning p xs [])) =
      some (C.afterBlock p xs.reverse) := by
  simpa only [List.append_nil] using reverseScan C.fTM.step (C.scanning p) (C.afterBlock p)
    (C.finishBlock p) (fun b ys acc => C.moreBlock p b ys acc) xs []
private theorem callBlock {M : FinTM2} {X : Type} {host : X → Option X}
    (embed : M.Cfg → X) (simulate : ∀ n a b,
      (flip bind M.step)^[n] (some a) = some b →
      (flip bind host)^[n] (some (embed a)) = some (embed b))
    {u v clock} (run : TM2OutputsInTime M u (some v) clock) {entry ret : X}
    (enter : entry = embed (initList M u)) (leave : embed (haltList M v) = ret) :
    (flip bind host)^[run.steps] (some entry) = some ret := by
  rw [enter,← leave]
  exact simulate _ _ _ run.evals_in_steps

private theorem joinBlock {X : Type} {f : X → Option X} {x y z : X} {n m : ℕ}
    (a : (flip bind f)^[n] (some x) = some y) (b : (flip bind f)^[m] (some y) = some z) :
    (flip bind f)^[m+n] (some x) = some z := by rw [Function.iterate_add_apply,a,b]

private theorem FoldData.callInit (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmI (u.map C.inI.invFun) (some (v.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.loadInit t a) u)) =
      some (C.scanning (.readInit t a) v []) := by
  let base := (C.afterBlock (.loadInit t a) u).stk
  refine callBlock (C.embedI (.inl 2) none C.tmS.initialState base)
    (fold_sim_tmI C C.fStmt (fun _ => rfl) none C.tmS.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private theorem FoldData.callStep (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmS (u.map C.inS.invFun) (some (v.map C.outS.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.restoreContext t u) a)) =
      some (C.scanning (.readStep t a) v []) := by
  let base := (C.afterBlock (.restoreContext t u) a).stk
  refine callBlock (C.embedS (.inl 9) none C.tmI.initialState base)
    (fold_sim_tmS C C.fStmt (fun _ => rfl) none C.tmI.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private def FoldData.loopCfg (C : FoldData) (a t b : Word) :=
  C.frame (some (.inl 3)) t a.reverse b.reverse [] []

private theorem FoldData.beginFold (C : FoldData) (a gs b : Word) {clock}
    (run : TM2OutputsInTime C.tmI (a.map C.inI.invFun) (some (b.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[b.length+1 + (run.steps + (a.reverse.length+1 + (a.length+1)))]
      (some (initList C.fTM (delimit a ++ gs))) = some (C.loopCfg a gs b) := by
  have h0 := C.moveBlock (.saveContext gs) a
  have h1 := C.moveBlock (.loadInit gs a.reverse) a.reverse
  have h2 := C.moveBlock (.readInit gs a.reverse) b
  have hi := C.callInit gs a.reverse a b run
  simp only [List.reverse_reverse] at h1
  have start : initList C.fTM (delimit a ++ gs) = C.scanning (.saveContext gs) a [] := by
    apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (i|i|i)
    · fin_cases i <;> rfl
    all_goals simp [initList,FoldData.fTM,FoldData.scanning,FoldData.frame,PortBlock.stacks]
  rw [start]
  apply joinBlock (b:=h2)
  apply joinBlock (b:=hi)
  apply joinBlock h0
  convert h1 using 3
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmI.k₀
  · subst j; simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.afterBlock,FoldData.scanning,FoldData.frame,
    PortBlock.stacks,initList,h]

private theorem word_delimit (s tail : Word) :
    s.flatMap (fun b => [true,b]) ++ false :: tail = delimit s ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]

private theorem word_pair_delimit (s acc tail : Word) :
    s.flatMap (fun b => [true,true,true,b]) ++ true::false::(delimit acc ++ tail) =
      delimit (delimit s ++ acc) ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]
private theorem FoldData.idleStep (C : FoldData) (l : Option C.FΛ) (a b c d e : Word) :
    C.frame l a b c d e .idle (.input []) = C.frame l a b c d e := by
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmS.k₀
  · subst j; simp [FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.frame,PortBlock.stacks,initList,h]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : Word)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (run : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B')) (4*N+2*M+8+ps.eval (5*N+2*M+3))) := by
  have openBlock : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.scanning (.takeItem rem A.reverse B.reverse) G []) := by
    rw [Function.iterate_one,flip_bind_some]
    cases G <;> rfl
  let inp := delimit (delimit A ++ B) ++ G
  have take := C.moveBlock (.takeItem rem A.reverse B.reverse) G
  have item := C.moveBlock (.loadItem rem A.reverse B.reverse) G.reverse
  have acc := C.moveBlock (.loadAcc rem A.reverse (false::G)) B.reverse
  have ctx := C.moveBlock (.loadContext rem (true::false::(delimit B ++ G))) A.reverse
  have restore := C.moveBlock (.restoreContext rem inp) A
  have call := C.callStep rem A.reverse inp B' run
  have read := C.moveBlock (.readStep rem A.reverse) B'
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse,List.flatMap_nil,
    List.nil_append,word_delimit,word_pair_delimit,FoldData.idleStep] at take item acc ctx restore call read
  have chain := joinBlock (joinBlock (joinBlock (joinBlock (joinBlock (joinBlock
    (joinBlock openBlock take) item) acc) ctx) restore) call) read
  refine ⟨⟨⟨_,chain⟩,?_⟩⟩
  have size : inp.length ≤ 5*N+2*M+3 := by simp only [inp,List.length_append,length_delimit]; omega
  have bound := run.steps_le_m.trans (poly_eval_mono ps size)
  simp only [List.length_reverse]; omega

private theorem FoldData.endFold (C : FoldData) (a b : Word) :
    (flip bind C.fTM.step)^[b.reverse.length+1 + (a.reverse.length+1+1)]
      (some (C.loopCfg a [] b)) = some (haltList C.fTM b) := by
  have firstStep : (flip bind C.fTM.step)^[1] (some (C.loopCfg a [] b)) =
      some (C.scanning (.clearContext b.reverse) a.reverse []) := by rfl
  have clear := C.moveBlock (.clearContext b.reverse) a.reverse
  have copyOut := C.moveBlock .giveResult b.reverse
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse] at clear copyOut
  have chain := joinBlock (joinBlock firstStep clear) copyOut
  refine chain.trans (congrArg some ?_)
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (i|i|i)
  · fin_cases i <;> rfl
  all_goals simp [FoldData.frame,PortBlock.stacks,haltList,FoldData.fTM]
theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi, hMi⟩
  rcases hstep with ⟨Ms, hMs⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let B₀ := bitEncode (init a)
      have runI : TM2OutputsInTime C.tmI (A.map C.inI.invFun) (some (B₀.map C.outI.invFun))
          (Mi.time.eval A.length) := Mi.outputsFun a
      have initCost := runI.steps_le_m.trans (poly_eval_mono Mi.time hA_le)
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      let eInit : EvalsToInTime C.fTM.step (initList C.fTM (delimit A ++ GS))
          (some (C.loopCfg A GS B₀)) (2*N+M+3+Mi.time.eval N) :=
        ⟨⟨_, C.beginFold A GS B₀ runI⟩, by simp only [List.length_reverse]; omega⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N+M+3) := ⟨⟨_,C.endFold A B_fin⟩, by simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }, by intro k; rcases k with _ | ki | ks; exact inferInstance; exact hMi ki; exact hMs ks⟩
/-- Composition uses the fold controller's two component banks. After reading the
initializer's output it sends that word directly to the second component. -/
private def FoldData.pipeStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .inl 3 =>
    .pop (.inl 2) (fun v o => (o,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (.inr (.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 3))))
        (.goto (fun _ => .inr (.inr C.tmS.main))))
  | .inl 9 => .halt
  | l => C.fStmt l

private abbrev FoldData.pipeTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := .inr (.inl C.tmI.k₀)
  k₁ := .inr (.inr C.tmS.k₁)
  Γ := C.fΓ
  Λ := C.FΛ
  main := .inr (.inl C.tmI.main)
  σ := C.Fσ
  initialState := C.initVar
  Γk₀Fin := C.tmI.Γk₀Fin
  m := C.pipeStmt

private def FoldData.loading (C : FoldData) (xs seen : Word) :=
  C.frame (some (.inl 3)) [] [] xs [] [] .idle (.input seen)

private theorem FoldData.pipeCopy (C : FoldData) (w : Word) :
    (flip bind C.pipeTM.step)^[w.reverse.length+1 + (w.length+1)]
      (some (C.scanning (.readInit [] []) w [])) = some (C.afterBlock (.restoreContext [] w) []) := by
  have read := reverseScan C.pipeTM.step (C.scanning (.readInit [] [])) (C.afterBlock (.readInit [] []))
    (C.finishBlock (.readInit [] [])) (C.moreBlock (.readInit [] [])) w []
  have send := reverseScan C.pipeTM.step C.loading (fun bits => C.afterBlock (.restoreContext [] bits) [])
    (by
      intro seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
        initList,FoldData.pipeStmt,TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j) <;> rfl)
    (by
      intro b xs seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.frame,PortBlock.stacks,initList,FoldData.pipeStmt,
        TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j)
      · fin_cases j <;> rfl
      · rfl
      · by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]))
    w.reverse []
  simp only [FoldData.afterBlock,FoldData.scanning,FoldData.loading,List.reverse_reverse,List.append_nil,
    FoldData.idleStep] at read send ⊢
  exact joinBlock read send

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  let C : FoldData := ⟨F.tm,G.tm,F.inputAlphabet,F.outputAlphabet,G.inputAlphabet,G.outputAlphabet⟩
  let P := Polynomial.X + F.time * Polynomial.C (maxPushes F.tm)
  refine ⟨{
    tm := C.pipeTM
    inputAlphabet := F.inputAlphabet
    outputAlphabet := G.outputAlphabet
    time := F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P
    outputsFun := fun x => ?_
  }, ?_⟩
  swap
  · intro k; rcases k with _ | ki | ks
    · exact inferInstance
    · exact hF ki
    · exact hG ks
  let u := bitEncode x
  let w := bitEncode (f x)
  let v := bitEncode (g (f x))
  let rf := F.outputsFun x
  let rg := G.outputsFun (f x)
  have outSize := evals_stk_length_le F.tm rf.steps _ _ rf.evals_in_steps F.tm.k₁
  rw [haltList_stk_k1,List.length_map] at outSize
  have inputSize := initList_stk_length_le F.tm (u.map F.inputAlphabet.invFun) F.tm.k₁
  rw [List.length_map] at inputSize
  have limF := rf.steps_le_m
  have size : w.length ≤ P.eval u.length := by
    have h := Nat.mul_le_mul_right (maxPushes F.tm) limF
    simp only [P,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    change w.length ≤ _ at outSize
    change rf.steps * maxPushes F.tm ≤ F.time.eval u.length * maxPushes F.tm at h
    exact outSize.trans (Nat.add_le_add inputSize h)
  have limG := rg.steps_le_m.trans (poly_eval_mono G.time size)
  let blank : ∀ k : C.FK, List (C.fΓ k) := fun _ => []
  have firstRun : (flip bind C.pipeTM.step)^[rf.steps] (some (initList C.pipeTM (u.map C.inI.invFun))) =
      some (C.scanning (.readInit [] []) w []) := by
    refine callBlock (C.embedI (.inl 2) none C.tmS.initialState blank)
      (fold_sim_tmI C C.pipeStmt (fun _ => rfl) none C.tmS.initialState blank) rf ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j)
    all_goals solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [FoldData.pipeTM,initList,FoldData.embedI,blank,C,u] | simp [FoldData.pipeTM,initList,FoldData.embedI,blank,h]))
      | (simp [FoldData.pipeTM,initList,FoldData.embedI,blank]; split <;> rfl)
  have secondRun :
      (flip bind C.pipeTM.step)^[rg.steps] (some (C.afterBlock (.restoreContext [] w) [])) =
        some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) := by
    refine callBlock (C.embedS (.inl 9) none C.tmI.initialState blank)
      (fold_sim_tmS C C.pipeStmt (fun _ => rfl) none C.tmI.initialState blank) rg ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j) <;> first | rfl | (fin_cases j <;> rfl)
  have halt : (flip bind C.pipeTM.step)^[1] (some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v))) =
      some (haltList C.pipeTM (v.map C.outS.invFun)) := by
    rw [Function.iterate_one]
    change TM2.step C.pipeStmt (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) = _
    change some (C.frame none [] [] [] [] [] .idle (.output v)) = _
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (j|j|j) <;> solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmS.k₁ <;> simp [FoldData.frame,FoldData.pipeTM,haltList,PortBlock.stacks,h])
  have total := joinBlock (joinBlock (joinBlock firstRun (C.pipeCopy w)) secondRun) halt
  refine ⟨⟨_,total⟩,?_⟩
  change rf.steps ≤ F.time.eval u.length at limF
  change rg.steps ≤ G.time.eval (P.eval u.length) at limG
  change _ ≤ (F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P).eval u.length
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,List.length_reverse]
  omega
end PolyTimeLib
namespace PolyTimeRatLib
open ComplexityTheory BitstringEncoding Turing Computability
theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M, hM⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }, hM⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout
end PolyTimeRatLib
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
/-- The raw accumulator of the one-element contextual fold has the identity encoding. -/
private structure RawWord where
  bits : List Bool

local instance : BitstringEncoding RawWord where
  encode := RawWord.bits
  decode := fun bs => some ⟨bs⟩
  decode_encode := fun _ => rfl

private lemma outputSize {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    ∃ P : Polynomial ℕ, ∀ x, (bitEncode (f x)).length ≤ P.eval (bitEncode x).length := by
  obtain ⟨M⟩ := hf
  refine ⟨Polynomial.X + M.time * Polynomial.C (maxPushes M.tm), fun x => ?_⟩
  let run := M.outputsFun x
  have h := evals_stk_length_le M.tm run.steps _ _ run.evals_in_steps M.tm.k₁
  rw [haltList_stk_k1, List.length_map] at h
  have h₀ := initList_stk_length_le M.tm ((bitEncode x).map M.inputAlphabet.invFun) M.tm.k₁
  rw [List.length_map] at h₀
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  exact h.trans (Nat.add_le_add h₀ (Nat.mul_le_mul_right _ run.steps_le_m))

/-- Use one iteration to concatenate the self-delimited context and the encoded result.
For arbitrary loop inputs each additional iteration prepends exactly one context block. -/
theorem isPolyTime_pairId {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) : IsPolyTime (fun x => (x, f x)) := by
  let init (x : α) : RawWord := ⟨bitEncode (f x)⟩
  let step (s : (α × RawWord) × Bool) : RawWord := ⟨bitEncode s.1⟩
  have hi : IsPolyTime init := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod hf (fun _ => rfl)
  have hs : IsPolyTime step := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod
    (isPolyTime_fst (α:=α × RawWord) (β:=Bool)) (fun _ => rfl)
  obtain ⟨P,hP⟩ := outputSize hf
  have cost := isPolyTime_foldlCtx hi hs (P + Polynomial.X * Polynomial.X) (by
    intro x done rem
    have size (xs : List Bool) (v : RawWord) :
        (xs.foldl (fun b g => step ((x,b),g)) v).bits.length =
          v.bits.length + xs.length * (delimit (bitEncode x)).length := by
      induction xs generalizing v with
      | nil => simp
      | cons a xs ih =>
        rw [List.foldl_cons, ih]
        simp only [step,bitEncode_pair,List.length_append,List.length_cons,Nat.succ_mul]
        change _ + v.bits.length + _ = _
        omega
    let N := (bitEncode (x,done ++ rem)).length
    have hd : (delimit (bitEncode x)).length ≤ N := by simp [N,bitEncode_pair]
    have hx : (bitEncode x).length ≤ N := by rw [length_delimit] at hd; omega
    have hn := list_length_le_bitEncode_length (done ++ rem)
    have hn' : done.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append] at *
      omega
    change (done.foldl _ (init x)).bits.length ≤ _
    rw [size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
    exact Nat.add_le_add ((hP x).trans (poly_eval_mono P hx)) (Nat.mul_le_mul hn' hd))
  have tagged : IsPolyTime (fun x : α => (x,[false])) :=
    delimitedOutput true (fun x => (x,[false])) (fun _ => rfl)
  exact PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod (isPolyTime_comp tagged cost) (fun _ => rfl)
theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst
/-- Apply a binary machine to two independently computed values. -/
theorem combineP {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] [BitstringEncoding D] {f : A → B} {g : A → C} {op : B × C → D}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (hop : IsPolyTime op) :
    IsPolyTime (fun a => op (f a,g a)) := isPolyTime_comp (isPolyTime_pair hf hg) hop

/-- A true input bit emits a one-element list. A false bit emits the empty list. -/
private abbrev flagTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ := .pop () (fun _ b => b.getD false) (.branch id
    (.load (fun _ => false) (.push () (fun _ => false) (.push () (fun _ => false)
      (.push () (fun _ => true) .halt)))) .halt)

private theorem flagP : IsPolyTime (fun b : Bool => if b then [false] else []) := by
  refine ⟨{ tm := flagTM, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
            time := 1, outputsFun := fun b => ⟨⟨1,?_⟩,by simp⟩ }, fun _ => inferInstance⟩
  cases b <;> rfl

/-- With zero flags the accumulator is the second input. Every flag replaces it
with the first input. Thus one bounded contextual fold selects between them. -/
theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let step (p : ((β × β) × β) × Bool) := p.1.1.1
  have hs : IsPolyTime step := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have fold := isPolyTime_foldlCtx (init:=@Prod.snd β β) isPolyTime_snd hs Polynomial.X (by
    intro x done rem
    obtain ⟨u,v⟩ := x
    have mem (xs : List Bool) (v : β) :
        xs.foldl (fun b g => step (((u,v),b),g)) v = v ∨
        xs.foldl (fun b g => step (((u,v),b),g)) v = u := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons a t =>
        right
        change t.foldl (fun _ _ => u) u = u
        induction t with
        | nil => rfl
        | cons a t ih => exact ih
    rcases mem done v with h | h <;> rw [h] <;>
      simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit] <;> omega)
  have run := combineP (isPolyTime_snd (α:=Bool) (β:=β × β))
    (isPolyTime_comp isPolyTime_fst flagP) fold
  convert run using 1
  funext ⟨b,u,v⟩
  cases b <;> rfl
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  combineP hc (isPolyTime_pair ht he) isPolyTime_select
private theorem consP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

private theorem reverseOntoP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.2.reverse ++ p.1) := by
  let step (p : (List α × List α) × α) := p.2 :: p.1.2
  have hs : IsPolyTime step := combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) consP
  have act (xs acc : List α) : xs.foldl (fun v a => a :: v) acc = xs.reverse ++ acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons a l ih => simp [ih, List.append_assoc]
  have rev (xs : List α) : (bitEncode xs.reverse).length = (bitEncode xs).length := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.reverse_cons,bitEncode_append,bitEncode_cons,bitEncode_nil,List.length_nil,List.length_append,ih]
      omega
  have fold := isPolyTime_foldlCtx (init:=id (α:=List α)) isPolyTime_id hs Polynomial.X (by
    intro x done rem
    change (bitEncode (done.foldl (fun v a => a :: v) x)).length ≤ _
    rw [act]
    simp only [bitEncode_append,List.length_append,rev,Polynomial.eval_X,bitEncode_pair,length_delimit]
    omega)
  simpa only [step,act,id_eq] using fold

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  have rev := combineP (isPolyTime_const ([] : List α))
    (isPolyTime_fst (α:=List α) (β:=List α)) reverseOntoP
  simpa only [List.append_nil,List.reverse_reverse] using
    combineP isPolyTime_snd rev reverseOntoP
private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
/-- Concatenate a polynomial-size output for each item, retaining a shared context. -/
private theorem collectWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → List γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.flatMap (fun b => f (z.1,b))) := by
  obtain ⟨P,hP⟩ := outputSize hf
  have step : IsPolyTime (fun z : (α × List γ) × β => z.1.2 ++ f (z.1.1,z.2)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd hf) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List γ)) step (Polynomial.X * P) (by
    intro a used rest
    change (bitEncode (used.foldl (fun acc b => acc ++ f (a,b)) [])).length ≤ _
    rw [foldl_append_flatMap (fun b => f (a,b)),List.nil_append]
    let N := (bitEncode (a,used++rest)).length
    have sub (b) (hb : b ∈ used) : (bitEncode (a,b)).length ≤ N := by
      have h := elem_bitEncode_le_list_bitEncode (List.mem_append_left rest hb)
      simp only [N,bitEncode_pair,List.length_append]
      omega
    have bound (xs : List β) (inside : ∀ b ∈ xs, b ∈ used) :
        (bitEncode (xs.flatMap (fun b => f (a,b)))).length ≤ xs.length * P.eval N := by
      induction xs with
      | nil => simp [bitEncode_nil]
      | cons b xs ih =>
        have one := (hP (a,b)).trans (poly_eval_mono P (sub b (inside b List.mem_cons_self)))
        have tail := ih (fun c hc => inside c (List.mem_cons_of_mem _ hc))
        simpa only [List.flatMap_cons,bitEncode_append,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add one tail
    have len := list_length_le_bitEncode_length (used++rest)
    have small : used.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append]
      rw [List.length_append] at len
      omega
    simpa only [Polynomial.eval_mul,Polynomial.eval_X] using
      (bound used (fun _ h => h)).trans (Nat.mul_le_mul_right _ small))
  change IsPolyTime (fun z : α × List β => z.2.foldl (fun acc b => acc ++ f (z.1,b)) []) at fold
  simpa only [foldl_append_flatMap,List.nil_append] using fold

private theorem mapWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.map (fun b => f (z.1,b))) := by
  have singleton (a : α) (l : List β) : l.flatMap (fun b => [f (a,b)]) = l.map (fun b => f (a,b)) := by
    induction l with
    | nil => rfl
    | cons b bs ih => simp [ih]
  simpa only [singleton] using collectWithContext (isPolyTime_comp hf isPolyTime_singleton)

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) : IsPolyTime (fun xs : List α => xs.map g) :=
  isPolyTime_comp (f:=fun xs : List α => (false,xs)) (g:=fun z : Bool × List α => z.2.map g)
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) (mapWithContext (isPolyTime_comp (isPolyTime_snd (α:=Bool)) hg))

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs
private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl
lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h
lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl
private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega
lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm
private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)
private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega
private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h
private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]
private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])
lemma encodeNat_zero : encodeNat 0 = [] := rfl
private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm
lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega
lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega
lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega
private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring
private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]
private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys
private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)
private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)
private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  apply reverseScan addNatTM.step (fun xs acc => mkAddCfg (some 0) false (delimit xs ++ rest) acc []) (fun acc => mkAddCfg (some 1) false rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 1) false s0 zs acc) (fun acc => mkAddCfg (some 2) false s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]
private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 3) false acc zs []) (fun acc => mkAddCfg none false acc [] [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega
theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }, fun _ => inferInstance⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)
private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl
private theorem readBitsP {α : Type} [BitstringEncoding α] : IsPolyTime (fun x : α => (bitEncode x).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }, fun _ => inferInstance⟩
  let X := bitEncode n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := readBitsP
private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0
private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]
private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega
private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)
theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    combineP hAcc2 hAddA isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp
private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys
private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits,ofBitsLE]
    | cons y ys ih =>
      cases y <;> simp only [leBits,Bool.false_beq,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,ih.1,ih.2,ofBitsLE,Bool.toNat_false,Bool.toNat_true] <;>
        constructor <;> apply decide_eq_decide.mpr <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases x <;> simp [leBits, (ih []).1, (ih []).2, ofBitsLE]
    | cons y ys =>
      cases x <;> cases y <;> simp [leBits, (ih ys).1, (ih ys).2, ofBitsLE] <;> omega
private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))
private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  apply reverseScan leNatTM.step (fun xs acc => mkLeCfg (some 0) true (delimit xs ++ rest) acc []) (fun acc => mkLeCfg (some 1) true rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan leNatTM.step (fun zs acc => mkLeCfg (some 1) true s0 zs acc) (fun acc => mkLeCfg (some 2) true s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]
theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }, fun _ => inferInstance⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private lemma sumWordBound (xs : List ℕ) : xs.sum < 2^(bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    have digit := ofBitsLE_lt_two_pow (encodeNat a)
    rw [ofBitsLE_encodeNat] at digit
    let n := (bitEncode a).length
    let m := (bitEncode xs).length
    have hn : 2^n ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : 2^m ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    change a < 2^n at digit
    change xs.sum < 2^m at ih
    rw [List.sum_cons,bitEncode_cons,List.length_append,length_delimit]
    change a + xs.sum < 2 ^ (2*n+1+m)
    rw [show 2*n+1+m = (2*n+m)+1 by omega, pow_succ]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  have step := combineP (isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=ℕ)) isPolyTime_snd) isPolyTime_snd
    isPolyTime_addNat
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) (0:ℕ)) step Polynomial.X (by
    intro a used rest
    change (encodeNat (used.foldl (·+·) 0)).length ≤ _
    rw [← List.sum_eq_foldl]
    apply (encodeNat_length_le_of_lt_two_pow _ _ (sumWordBound used)).trans
    simp [bitEncode_pair,bitEncode_append]
    omega)
  simpa only [← List.sum_eq_foldl,id_eq] using
    combineP (isPolyTime_const false) (isPolyTime_id (α:=List ℕ)) fold
theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1
theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  have bits := isPolyTime_comp (readBitsP (α:=α)) (isPolyTime_map (isPolyTime_const (α:=Bool) true))
  simpa only [List.map_const',List.length_reverse,List.replicate_succ] using
    combineP (isPolyTime_const true) bits consP
private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]
theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  let upd (p : (Bool × ℕ) × Bool) := p.1.2 + p.1.2
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=Bool)) isPolyTime_snd
  have hu : IsPolyTime upd := combineP acc acc isPolyTime_addNat
  have val (xs : List Bool) (n : ℕ) : xs.foldl (fun v _ => v+v) n = n * 2^xs.length := by
    induction xs generalizing n with
    | nil => simp
    | cons a t ih => simp [ih,pow_succ]; ring
  have fold := isPolyTime_foldlCtx (init:=fun _ : Bool => 1) (isPolyTime_const 1) hu
    (Polynomial.X + 1) (by
      intro x done rem
      change (bitEncode (done.foldl (fun v _ => v+v) 1)).length ≤ _
      rw [val,one_mul,bitEncode_nat_eq,encodeNat_two_pow]
      have h := list_length_le_bitEncode_length (done ++ rem)
      simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,bitEncode_pair] at *
      omega)
  simpa only [upd,val,one_mul,id_eq] using
    combineP (isPolyTime_const false) isPolyTime_id fold
def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k
private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega
private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith
theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    combineP (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_append
  have hStep := isPolyTime_pair hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp
end PolyTimeLib
namespace PolyTimeRatLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib
theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M, hM⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }, hM⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout
theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.mapWithContext hg)

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.collectWithContext hh)

theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1
theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    combineP isPolyTime_leNat
        (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat)
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1
lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega
/-- Read a bounded natural answer one binary digit at a time. Only queries at
positive candidates have to agree with the cutoff; this includes truncation at zero. -/
private theorem cutoffNatP (value : ℕ × ℕ → ℕ) (small : ∀ a, value a ≤ a.1)
    (test : (ℕ × ℕ) × ℕ → Bool) (ht : IsPolyTime test)
    (cut : ∀ a q, 0 < q → (test (a,q) = true ↔ q ≤ value a)) : IsPolyTime value := by
  let advance (a : ℕ × ℕ) (r p : ℕ) := if test (a,r+p) then r+p else r
  have bounded (a) (xs : List ℕ) (r) (hr : r ≤ value a) : xs.foldl (advance a) r ≤ value a := by
    induction xs generalizing r with
    | nil => exact hr
    | cons p xs ih =>
      apply ih
      dsimp only [advance]
      split
      · rename_i ok
        by_cases pos : 0 < r+p
        · exact (cut a _ pos).mp ok
        · omega
      · exact hr
  have digits (a) (k r) (lo : r ≤ value a) (hi : value a < r+2^k) :
      (revPows k).foldl (advance a) r = value a := by
    induction k generalizing r with
    | zero => simp only [pow_zero] at hi; change r = value a; omega
    | succ k ih =>
      rw [revPows,List.foldl_cons]
      have pos : 0 < r+2^k := by positivity
      have testEq := cut a _ pos
      rw [Nat.pow_succ] at hi
      dsimp only [advance]
      split
      · rename_i h
        have lower := testEq.mp h
        apply ih <;> omega
      · rename_i h
        have upper := mt testEq.mpr h
        apply ih <;> omega
  have cand : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.2+z.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat
  have step : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => advance z.1.1 z.1.2 z.2) :=
    isPolyTime_ite (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) cand ht)
      cand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have fold := isPolyTime_foldlCtx (init:=fun _ : ℕ × ℕ => 0) (isPolyTime_const 0) step Polynomial.X (by
    intro a used rest
    have bound := bounded a used 0 (Nat.zero_le _)
    have len := encodeNat_length_mono (bound.trans (small a))
    change (encodeNat (used.foldl (advance a) 0)).length ≤ _
    obtain ⟨x,y⟩ := a
    change _ ≤ (encodeNat x).length at len
    simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit,bitEncode_nat_eq]
    omega)
  have pows := isPolyTime_comp (isPolyTime_fst (α:=ℕ) (β:=ℕ)) isPolyTime_powersDesc
  have computed := combineP isPolyTime_id pows fold
  convert computed using 1
  funext a
  have hi := ofBitsLE_lt_two_pow (encodeNat a.1)
  rw [ofBitsLE_encodeNat] at hi
  exact (digits a _ 0 (Nat.zero_le _) (by simpa using (small a).trans_lt hi)).symm

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  apply cutoffNatP _ (fun a => Nat.sub_le ..) (fun z => decide (z.1.2+z.2 ≤ z.1.1))
  · exact combineP (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat
  · intro a q pos
    simp only [decide_eq_true_eq]
    omega

theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) := by
  apply cutoffNatP _ (fun a => Nat.div_le_self ..)
    (fun z => decide (0 < z.1.2) && decide (z.2*z.1.2 ≤ z.1.1))
  · have divisor : IsPolyTime (fun z : (ℕ × ℕ) × ℕ => z.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have nonzero := combineP (isPolyTime_const 1) divisor isPolyTime_leNat
    exact combineP nonzero (combineP (combineP isPolyTime_snd divisor isPolyTime_mulNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat) isPolyTime_and
  · intro a q pos
    by_cases h : 0 < a.2
    · simp [h,Nat.le_div_iff_mul_le h]
    · have hz : a.2 = 0 := by omega
      simp [hz,pos.ne']

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := by
  simpa only [Nat.mod_eq_sub_mul_div] using
    (combineP (isPolyTime_fst (α:=ℕ) (β:=ℕ))
      (combineP isPolyTime_snd isPolyTime_divNat isPolyTime_mulNat) isPolyTime_subNat)

private def euclidStep (xy : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if decide (xy.2 = 0) then xy else (xy.2, xy.1 % xy.2)
private lemma euclidStep_zero (x : ℕ) (c : Bool) : euclidStep (x, 0) c = (x, 0) := rfl
private lemma euclidStep_pos {x y : ℕ} (hy : y ≠ 0) (c : Bool) :
    euclidStep (x, y) c = (y, x % y) := by
  simp [euclidStep, hy]
private lemma foldl_euclidStep_inv (a b : ℕ) (xs : List Bool) (x y : ℕ)
    (hgcd : Nat.gcd x y = Nat.gcd a b) (hmax : x ≤ max a b ∧ y ≤ max a b) :
    let res := xs.foldl euclidStep (x, y)
    Nat.gcd res.1 res.2 = Nat.gcd a b ∧ res.1 ≤ max a b ∧ res.2 ≤ max a b := by
  induction xs generalizing x y with
  | nil => exact ⟨hgcd, hmax⟩
  | cons c xs ih =>
    simp only [List.foldl_cons]
    by_cases hy : y = 0
    · subst hy
      rw [euclidStep_zero]
      exact ih x 0 hgcd hmax
    · rw [euclidStep_pos hy]
      apply ih
      · rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      · exact ⟨hmax.2, le_trans (Nat.mod_le x y) hmax.1⟩
/-- After two Euclidean steps, the second coordinate is at most half its previous value. -/
private lemma euclid_halves (x y : ℕ) (c d : Bool) :
    2 * (euclidStep (euclidStep (x,y) c) d).2 ≤ y := by
  rcases Nat.eq_zero_or_pos y with rfl | pos
  · simp only [euclidStep_zero, Nat.mul_zero, le_refl]
  rw [euclidStep_pos pos.ne']
  by_cases h : x % y = 0
  · simp [h,euclidStep_zero]
  rw [euclidStep_pos h]
  have rlt := Nat.mod_lt x pos
  have small := Nat.mod_lt y (Nat.pos_of_ne_zero h)
  have q := Nat.div_add_mod y (x%y)
  have one : 1 ≤ y / (x%y) := Nat.div_pos rlt.le (Nat.pos_of_ne_zero h)
  have room := Nat.mul_le_mul_left (x%y) one
  change 2 * (y % (x % y)) ≤ y
  omega

private lemma euclid_terminal (xs : List Bool) (x y k : ℕ) (val : y < 2^k)
    (fuel : 2*k ≤ xs.length) : (xs.foldl euclidStep (x,y)).2 = 0 := by
  induction k generalizing xs x y with
  | zero =>
    have : y = 0 := by simpa using val
    subst y
    induction xs with
    | nil => rfl
    | cons c l ih => simpa only [List.foldl_cons,euclidStep_zero] using ih (by omega)
  | succ k ih =>
    rcases xs with _ | ⟨c,_ | ⟨d,xs⟩⟩
    · simp at fuel
    · simp only [List.length_cons,List.length_nil] at fuel; omega
    have half := euclid_halves x y c d
    rw [Nat.pow_succ] at val
    rw [List.foldl_cons,List.foldl_cons]
    let z := euclidStep (euclidStep (x,y) c) d
    have shrunk : z.2 < 2^k := by change (euclidStep (euclidStep (x,y) c) d).2 < 2^k; omega
    exact ih xs z.1 z.2 shrunk (by simp only [List.length_cons] at fuel; omega)

theorem isPolyTime_gcdNat : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => decide (q.1.2.2 = 0)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const 0)
      isPolyTime_eqNat
  have hXY : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hNext : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
      (q.1.2.2, q.1.2.1 % q.1.2.2)) :=
    isPolyTime_pair
      (isPolyTime_comp hXY isPolyTime_snd)
      (isPolyTime_comp hXY isPolyTime_modNat)
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => euclidStep q.1.2 q.2) :=
    isPolyTime_ite hCond hXY hNext
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2.foldl euclidStep p.1) := by
    refine isPolyTime_foldlCtx isPolyTime_id hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => euclidStep b g) (id ab) = done.foldl euclidStep ab := rfl
    rw [hfold_eq]
    have hinv := foldl_euclidStep_inv ab.1 ab.2 done ab.1 ab.2 rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hlen_max : (encodeNat (max ab.1 ab.2)).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, bitEncode_nat_eq, List.length_append, length_delimit]
      rcases max_choice ab.1 ab.2 with hmax | hmax <;> rw [hmax] <;> omega
    have hlen_ab : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have h1 : (encodeNat (done.foldl euclidStep ab).1).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.1) (le_trans hlen_max hlen_ab)
    have h2 : (encodeNat (done.foldl euclidStep ab).2).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.2) (le_trans hlen_max hlen_ab)
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  let uFn : (ℕ × ℕ) → List Bool := fun ab => List.replicate ((bitEncode ab).length + 1) true
  have huFn : IsPolyTime uFn := isPolyTime_unaryBitLenSucc
  have hLenList : IsPolyTime (fun ab : ℕ × ℕ => uFn ab ++ uFn ab) :=
    isPolyTime_comp (f := fun ab : ℕ × ℕ => (uFn ab, uFn ab)) (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair huFn huFn) isPolyTime_append
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, uFn ab ++ uFn ab)) :=
    isPolyTime_pair isPolyTime_id hLenList
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun ab : ℕ × ℕ => ((uFn ab ++ uFn ab).foldl euclidStep ab).1) =
      (fun ab : ℕ × ℕ => Nat.gcd ab.1 ab.2) := by
    funext ⟨a, b⟩
    set xs := uFn (a, b) ++ uFn (a, b)
    have hinv := foldl_euclidStep_inv a b xs a b rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hzero : (xs.foldl euclidStep (a, b)).2 = 0 := by
      apply euclid_terminal xs a b (encodeNat b).length
      · simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat b)
      · simp only [xs,uFn,List.length_append,List.length_replicate,bitEncode_pair,
          length_delimit,bitEncode_nat_eq]
        omega
    rw [← hinv.1, hzero, Nat.gcd_zero_right]
  exact heq ▸ hComp

private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith
theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  let addIndex (acc : List ℕ) (_ : α) := acc ++ [acc.length]
  have indices (xs : List α) (k : ℕ) :
      xs.foldl addIndex (List.range k) = List.range (k + xs.length) := by
    induction xs generalizing k with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons, addIndex, List.length_range, ← List.range_succ,
        ih, List.length_cons]
      congr 1
      omega
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × List ℕ) (β:=α)) isPolyTime_snd
  have step := combineP acc
    (isPolyTime_comp (isPolyTime_comp acc isPolyTime_listLength) isPolyTime_singleton) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) ([] : List ℕ)) step
    (Polynomial.X * (2 * Polynomial.X + 1)) (by
      intro a done rem
      change (bitEncode (done.foldl addIndex (List.range 0))).length ≤ _
      rw [indices,zero_add]
      let N := (bitEncode (a,done ++ rem)).length
      have len := list_length_le_bitEncode_length (done ++ rem)
      have bound : done.length ≤ N := by
        simp only [N,bitEncode_pair,List.length_append] at *
        omega
      exact (bitEncode_range_len _ _ bound).trans (by
        simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] using Nat.mul_le_mul_right (2*N+1) bound))
  have run := combineP (isPolyTime_const false) (isPolyTime_id (α:=List α)) fold
  change IsPolyTime (fun xs : List α => xs.foldl addIndex (List.range 0)) at run
  simpa only [indices,zero_add] using run
private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']
private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)
theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp

theorem isPolyTime_ltNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) :=
    isPolyTime_comp (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat) isPolyTime_not
  have heq : (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) = (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a < b
    · have h' : ¬ b ≤ a := by omega
      simp [h, h']
    · have h' : b ≤ a := by omega
      simp [h, h']
  exact heq ▸ h1


theorem isPolyTime_listRangeSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range (xs.length + 1)) := by
  have h1 : IsPolyTime (fun xs : List α => List.range xs.length ++ [xs.length]) :=
    combineP isPolyTime_listIndices
      (isPolyTime_comp isPolyTime_listLength isPolyTime_singleton) isPolyTime_append
  have heq : (fun xs : List α => List.range xs.length ++ [xs.length]) =
      (fun xs : List α => List.range (xs.length + 1)) := by
    funext xs
    exact (List.range_succ).symm
  exact heq ▸ h1

lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

lemma bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  simp [bitEncode_pair, List.length_append, length_delimit]

lemma bitEncode_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode a).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

lemma bitEncode_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode b).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega
end PolyTimeRatLib
end

end OMA.WordEqInNPR1H3.PT

/-! ## Part 3: Bridge from `IsPolyTime` to `PolyTimeBool` + Extra Combinators -/

namespace OMA.WordEqInNPR1H3.PolyBridge

open Computability Turing StateTransition OMA.WordEqInNPR1H3.PT
open OMA.WordEqInNPR1H3.PT.BitstringEncoding
open OMA.WordEqInNPR1H3.PT.ComplexityTheory
open OMA.WordEqInNPR1H3.PT.PolyTimeLib
open OMA.WordEqInNPR1H3.PT.PolyTimeRatLib

private structure RawBits where
  val : List Bool

private instance : BitstringEncoding RawBits where
  encode x := x.val
  decode l := some ⟨l⟩
  decode_encode _ := rfl

private abbrev rawToListBoolTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.goto (fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun _ => false)
            (.push 0 (fun v => v.getD false)
              (.push 0 (fun _ => true)
                (.load (fun _ => none) (.goto (fun _ => 1))))))
          .halt)

private abbrev mkRawCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : rawToListBoolTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma rawToListBool_phase0 (xs acc : List Bool) :
    (flip bind rawToListBoolTM.step)^[xs.length + 1] (some (mkRawCfg (some 0) xs acc)) =
      some (mkRawCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : rawToListBoolTM.step (mkRawCfg (some 0) (b :: xs) acc) =
        some (mkRawCfg (some 0) xs (b :: acc)) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 0) none _ = TM2.Cfg.mk (some 0) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind rawToListBoolTM.step)^[xs.length + 1] (rawToListBoolTM.step (mkRawCfg (some 0) (b :: xs) acc)) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private lemma rawToListBool_phase1 (zs acc : List Bool) :
    (flip bind rawToListBoolTM.step)^[zs.length + 1] (some (mkRawCfg (some 1) acc zs)) =
      some (mkRawCfg none (bitEncode zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change rawToListBoolTM.step (mkRawCfg (some 1) acc []) = some (mkRawCfg none (bitEncode ([] : List Bool) ++ acc) [])
    simp only [bitEncode_nil, List.nil_append]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk none none _ = TM2.Cfg.mk none none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : rawToListBoolTM.step (mkRawCfg (some 1) acc (b :: zs)) =
        some (mkRawCfg (some 1) (true :: b :: false :: acc) zs) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind rawToListBoolTM.step)^[zs.length + 1] (rawToListBoolTM.step (mkRawCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (true :: b :: false :: acc)]
    have hbe : bitEncode (b :: zs).reverse ++ acc = bitEncode zs.reverse ++ (true :: b :: false :: acc) := by
      rw [List.reverse_cons, bitEncode_append, List.append_assoc]
      rfl
    rw [hbe]

private theorem isPolyTime_rawToListBool : IsPolyTime (fun x : RawBits => x.val) := by
  refine ⟨{
    tm := rawToListBoolTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let s : List Bool := x.val
  change TM2OutputsInTime rawToListBoolTM (List.map (Equiv.refl Bool).invFun s)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode s)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval s.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList rawToListBoolTM s = mkRawCfg (some 0) s [] := rfl
  have hhalt : mkRawCfg none (bitEncode s) [] = haltList rawToListBoolTM (bitEncode s) := rfl
  have hp0 := rawToListBool_phase0 s []
  rw [List.append_nil] at hp0
  have hp1 := rawToListBool_phase1 s.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp1
  let e0 : EvalsTo rawToListBoolTM.step (initList rawToListBoolTM s) (some (mkRawCfg (some 1) [] s.reverse)) :=
    ⟨s.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo rawToListBoolTM.step (mkRawCfg (some 1) [] s.reverse) (some (haltList rawToListBoolTM (bitEncode s))) :=
    ⟨s.reverse.length + 1, hp1⟩
  refine ⟨EvalsTo.trans rawToListBoolTM.step _ _ _ e0 e1, ?_⟩
  dsimp only [e0, e1, EvalsTo.trans]
  rw [List.length_reverse]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem polyTimeBool_of_isPolyTime {V : List Bool → Bool} (hV : IsPolyTime V) :
    OMA.S_word_equations_in_np.PolyTimeBool V := by
  have hcomp : IsPolyTime (fun x : RawBits => V x.val) :=
    isPolyTime_comp isPolyTime_rawToListBool hV
  rcases hcomp with ⟨M, hFin⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun s => M.outputsFun ⟨s⟩
  }, hFin⟩

/-! ### Extra Reusable `IsPolyTime` Combinators for `ℕ`, `Bool`, and `List` -/

theorem isPolyTime_maxNat : IsPolyTime (fun p : ℕ × ℕ => max p.1 p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.2 else p.1) :=
    isPolyTime_ite isPolyTime_leNat isPolyTime_snd isPolyTime_fst
  have heq : (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.2 else p.1) =
      (fun p : ℕ × ℕ => max p.1 p.2) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, max_eq_left (le_of_not_ge h)]
  exact heq ▸ h1

theorem isPolyTime_minNat : IsPolyTime (fun p : ℕ × ℕ => min p.1 p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.1 else p.2) :=
    isPolyTime_ite isPolyTime_leNat isPolyTime_fst isPolyTime_snd
  have heq : (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.1 else p.2) =
      (fun p : ℕ × ℕ => min p.1 p.2) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]
  exact heq ▸ h1

theorem isPolyTime_eqBool : IsPolyTime (fun p : Bool × Bool => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else !p.2) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_comp isPolyTime_snd isPolyTime_not)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else !p.2) =
      (fun p : Bool × Bool => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩; cases a <;> cases b <;> rfl
  exact heq ▸ h1

theorem isPolyTime_isEmpty {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.isEmpty) := by
  have h1 : IsPolyTime (fun xs : List α => decide (xs.length = 0)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_listLength (isPolyTime_const (0 : ℕ))) isPolyTime_eqNat
  have heq : (fun xs : List α => decide (xs.length = 0)) = (fun xs : List α => xs.isEmpty) := by
    funext xs; cases xs <;> rfl
  exact heq ▸ h1

theorem isPolyTime_reverse {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.reverse) := by
  have hStep : IsPolyTime (fun q : (Bool × List α) × α => [q.2] ++ q.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_append
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (acc : List α) (x : α) => [x] ++ acc) ([] : List α)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ([] : List α)) hStep Polynomial.X ?_
    intro a done rem
    have hrev : ∀ (l acc : List α),
        l.foldl (fun (acc : List α) (x : α) => [x] ++ acc) acc = l.reverse ++ acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons x t ih => intro acc; simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; exact ih (x :: acc)
    have hlenRev : ∀ (l : List α), (bitEncode l.reverse).length = (bitEncode l).length := by
      intro l
      induction l with
      | nil => rfl
      | cons x t ih =>
        rw [List.reverse_cons, bitEncode_append, List.length_append, bitEncode_cons, bitEncode_cons,
          bitEncode_nil, List.length_append, List.length_append, List.length_nil, ih]
        omega
    change (bitEncode (done.foldl (fun (acc : List α) (x : α) => [x] ++ acc) [])).length ≤ _
    rw [hrev, List.append_nil, hlenRev]
    simp only [Polynomial.eval_X, bitEncode_pair, List.length_append, bitEncode_append]
    omega
  have hRun := isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold
  have heq : (fun xs : List α => xs.foldl (fun (acc : List α) (x : α) => [x] ++ acc) []) =
      (fun xs : List α => xs.reverse) := by
    funext xs
    have hrev : ∀ (l acc : List α),
        l.foldl (fun (acc : List α) (x : α) => [x] ++ acc) acc = l.reverse ++ acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons x t ih => intro acc; simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; exact ih (x :: acc)
    rw [hrev, List.append_nil]
  exact heq ▸ hRun

theorem isPolyTime_tail {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.tail) := by
  have hStep : IsPolyTime (fun q : (Bool × (Bool × List α)) × α =>
      if q.1.2.1 then (true, q.1.2.2 ++ [q.2]) else (true, ([] : List α))) :=
    isPolyTime_ite
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
            (isPolyTime_comp isPolyTime_snd isPolyTime_singleton))
          isPolyTime_append))
      (isPolyTime_const (true, ([] : List α)))
  have hspec : ∀ (xs : List α),
      xs.foldl (fun (st : Bool × List α) (x : α) =>
        if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, []) =
      (match xs with | [] => (false, []) | _ :: t => (true, t)) := by
    intro xs
    cases xs with
    | nil => rfl
    | cons x t =>
      simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
      have haux : ∀ (l acc : List α),
          l.foldl (fun (st : Bool × List α) (y : α) =>
            if st.1 then (true, st.2 ++ [y]) else (true, [])) (true, acc) = (true, acc ++ l) := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons y yt ih => intro acc; simp [List.foldl_cons, ih, List.append_assoc]
      simpa using haux t []
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : Bool × List α) (x : α) =>
        if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, ([] : List α))) hStep
      (Polynomial.X + Polynomial.C 4) ?_
    intro a done rem
    change (bitEncode (done.foldl (fun (st : Bool × List α) (x : α) =>
      if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, []))).length ≤ _
    rw [hspec done]
    cases done with
    | nil =>
      simp only [bitEncode_pair_len, bitEncode_bool_len, bitEncode_nil, List.length_nil,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    | cons x t =>
      simp only [bitEncode_pair_len, bitEncode_bool_len, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, bitEncode_append, bitEncode_cons, List.length_append]
      omega
  have hRun := isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold) isPolyTime_snd
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : Bool × List α) (x : α) =>
        if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, [])).2) =
      (fun xs : List α => xs.tail) := by
    funext xs; rw [hspec xs]; cases xs <;> rfl
  exact heq ▸ hRun

theorem isPolyTime_headD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun xs : List α => xs.headD d) := by
  have h1 := isPolyTime_comp (isPolyTime_pair isPolyTime_id (isPolyTime_const (0 : ℕ)))
    (isPolyTime_listGetD d)
  have heq : (fun xs : List α => xs[0]?.getD d) = (fun xs : List α => xs.headD d) := by
    funext xs; cases xs <;> rfl
  exact heq ▸ h1

theorem isPolyTime_zipIdx {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.zipIdx) := by
  have hStep : IsPolyTime (fun q : (Bool × (ℕ × List (α × ℕ))) × α =>
      (q.1.2.1 + 1, q.1.2.2 ++ [(q.2, q.1.2.1)])) :=
    isPolyTime_pair
      (isPolyTime_comp
        (f := fun q : (Bool × (ℕ × List (α × ℕ))) × α => (q.1.2.1, (1 : ℕ)))
        (g := fun p : ℕ × ℕ => p.1 + p.2)
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          (isPolyTime_const (1 : ℕ)))
        isPolyTime_addNat)
      (isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          (isPolyTime_comp
            (isPolyTime_pair isPolyTime_snd
              (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst))
            isPolyTime_singleton))
        isPolyTime_append)
  have hspec : ∀ (xs : List α) (k : ℕ) (acc : List (α × ℕ)),
      xs.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) => (st.1 + 1, st.2 ++ [(x, st.1)])) (k, acc) =
      (k + xs.length, acc ++ xs.zipIdx k) := by
    intro xs
    induction xs with
    | nil => intro k acc; simp
    | cons x t ih =>
      intro k acc
      simp only [List.foldl_cons, List.zipIdx_cons, List.length_cons, ih, List.append_assoc,
        List.singleton_append]
      congr 1; omega
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) => (st.1 + 1, st.2 ++ [(x, st.1)])) (0, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), ([] : List (α × ℕ)))) hStep
      (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X + Polynomial.C 10) ?_
    intro a done rem
    change (bitEncode (done.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) =>
      (st.1 + 1, st.2 ++ [(x, st.1)])) (0, []))).length ≤ _
    rw [hspec done 0 [], zero_add, List.nil_append]
    set N := (bitEncode (a, done ++ rem)).length
    have hdoneN : (bitEncode done).length ≤ N := by
      simp only [N, bitEncode_pair_len, bitEncode_append, List.length_append]; omega
    have hlenN : done.length ≤ N := le_trans (list_length_le_bitEncode_length done) hdoneN
    have hzipLen : ∀ (l : List α) (k : ℕ), k + l.length ≤ N →
        (bitEncode (l.zipIdx k)).length ≤ 2 * (bitEncode l).length + l.length * (2 * N + 3) := by
      intro l
      induction l with
      | nil => intro _ _; simp [bitEncode_nil]
      | cons x t ihl =>
        intro k hk
        rw [List.zipIdx_cons, bitEncode_cons, bitEncode_cons, List.length_append, List.length_append,
          length_delimit, length_delimit, bitEncode_pair_len]
        have hklt : k < 2 ^ N := lt_of_lt_of_le (by simp at hk; omega) (le_of_lt Nat.lt_two_pow_self)
        have hkb : (bitEncode k).length ≤ N := by
          rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hklt
        have hrec := ihl (k + 1) (by simp at hk; omega)
        simp only [List.length_cons]
        nlinarith
    have hz := hzipLen done 0 (by omega)
    have hdn : (bitEncode done.length).length ≤ N := by
      rw [bitEncode_nat_eq]
      exact encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hlenN Nat.lt_two_pow_self)
    rw [bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hRun := isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold) isPolyTime_snd
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) => (st.1 + 1, st.2 ++ [(x, st.1)])) (0, [])).2) =
      (fun xs : List α => xs.zipIdx) := by
    funext xs; rw [hspec xs 0 [], List.nil_append]
  exact heq ▸ hRun

end OMA.WordEqInNPR1H3.PolyBridge

/-! ## Part 4: `PolyTimeBool checkWordEq` and Final Solution -/

namespace OMA.WordEqInNPR1H3.PolyImpl

open OMA.S_word_equations_in_np OMA.WordEqInNPR1H3 OMA.WordEqInNPR1H3.PT
open OMA.WordEqInNPR1H3.PT.BitstringEncoding
open OMA.WordEqInNPR1H3.PT.ComplexityTheory
open OMA.WordEqInNPR1H3.PT.PolyTimeLib
open OMA.WordEqInNPR1H3.PT.PolyTimeRatLib
open OMA.WordEqInNPR1H3.PolyBridge

/-! ### 4.0 Bit-Length Helpers and `BitstringEncoding Sym` -/

private lemma bitEncode_listBool_len (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, bitEncode_bool_len, ih, List.length_cons]
    omega

private lemma bitEncode_list_len_le {α : Type} [BitstringEncoding α] (xs : List α) (M : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ M) :
    (bitEncode xs).length ≤ xs.length * (2 * M + 1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

private lemma bitEncode_nat_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (bitEncode n).length ≤ k := by
  rw [bitEncode_nat_eq]
  exact encodeNat_length_le_of_lt_two_pow n k h

private lemma bitEncode_nat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (bitEncode a).length ≤ (bitEncode b).length := by
  rw [bitEncode_nat_eq, bitEncode_nat_eq]
  exact encodeNat_length_mono h

private lemma bitEncode_nat_add_le (a b : ℕ) :
    (bitEncode (a + b)).length ≤ max (bitEncode a).length (bitEncode b).length + 1 := by
  set k := max (bitEncode a).length (bitEncode b).length
  apply bitEncode_nat_le_of_lt_two_pow
  have ha : a < 2 ^ k := by
    have h1 : a < 2 ^ (bitEncode a).length := by
      rw [bitEncode_nat_eq]
      simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat a)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ k := by
    have h1 : b < 2 ^ (bitEncode b).length := by
      rw [bitEncode_nat_eq]
      simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat b)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [pow_succ]
  omega

private def symToPair : Sym → Bool × ℕ
  | .letter false => (false, 0)
  | .letter true => (false, 1)
  | .var i => (true, i)

private def pairToSym : Bool × ℕ → Option Sym
  | (false, 0) => some (.letter false)
  | (false, 1) => some (.letter true)
  | (true, i) => some (.var i)
  | _ => none

private instance : BitstringEncoding Sym :=
  ofLeftInverse symToPair pairToSym (fun s => by cases s with | letter c => cases c <;> rfl | var i => rfl)

private lemma isPolyTime_symToPair : IsPolyTime symToPair :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_id (enc := symToPair) (fun _ => rfl) (fun _ => rfl)

private lemma isPolyTime_mkLetter : IsPolyTime (fun c : Bool => Sym.letter c) := by
  have h1 : IsPolyTime (fun c : Bool => (false, if c then (1 : ℕ) else 0)) :=
    isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_ite isPolyTime_id (isPolyTime_const (1 : ℕ)) (isPolyTime_const (0 : ℕ)))
  exact isPolyTime_of_bitEncode_eq_cod h1 (fun c => by cases c <;> rfl)

private lemma isPolyTime_mkVar : IsPolyTime (fun i : ℕ => Sym.var i) := by
  have h1 : IsPolyTime (fun i : ℕ => (true, i)) :=
    isPolyTime_pair (isPolyTime_const true) isPolyTime_id
  exact isPolyTime_of_bitEncode_eq_cod h1 (fun _ => rfl)

private lemma bitEncode_sym_len (s : Sym) :
    (bitEncode s).length = 3 + (bitEncode (symToPair s).2).length := by
  change (bitEncode (symToPair s)).length = _
  rw [bitEncode_pair_len, bitEncode_bool_len]

/-! ### 4.1 `decodeDelimPoly` -/

private def ddStep (st : ℕ × (List Bool × List Bool)) (b : Bool) : ℕ × (List Bool × List Bool) :=
  if decide (st.1 = 0) then
    if b then (1, st.2) else (2, st.2)
  else if decide (st.1 = 1) then
    (0, ([b] ++ st.2.1, st.2.2))
  else if decide (st.1 = 2) then
    if b then (4, st.2) else (3, st.2)
  else if decide (st.1 = 3) then
    (3, (st.2.1, [b] ++ st.2.2))
  else
    (4, st.2)

private def decodeDelimPoly (s : List Bool) : Bool × (List Bool × List Bool) :=
  let st := s.foldl ddStep (0, ([], []))
  if decide (st.1 = 3) then (true, (st.2.1.reverse, st.2.2.reverse)) else (false, ([], []))

private lemma foldl_ddStep_mode4 (s : List Bool) (bs rem : List Bool) :
    (s.foldl ddStep (4, (bs, rem))).1 = 4 := by
  induction s with
  | nil => rfl
  | cons b t ih => simpa [List.foldl_cons, ddStep] using ih

private lemma foldl_ddStep_mode3 (s : List Bool) (bs rem : List Bool) :
    s.foldl ddStep (3, (bs, rem)) = (3, (bs, s.reverse ++ rem)) := by
  induction s generalizing rem with
  | nil => rfl
  | cons b t ih =>
    simp only [List.foldl_cons, ddStep, decide_true, ↓reduceIte,
      List.singleton_append, List.reverse_cons, List.append_assoc]
    exact ih (b :: rem)

private lemma foldl_ddStep_spec (s : List Bool) (bs : List Bool) :
    let st := s.foldl ddStep (0, (bs, []))
    match decodeDelim s with
    | none => st.1 ≠ 3
    | some (out, rem) => st = (3, (out.reverse ++ bs, rem.reverse)) := by
  generalize hlen : s.length = n
  induction n using Nat.strong_induction_on generalizing s bs with
  | h n ih =>
    cases s with
    | nil => simp [decodeDelim]
    | cons b1 t1 =>
      cases b1 with
      | true =>
        cases t1 with
        | nil => simp [decodeDelim, ddStep]
        | cons b2 t2 =>
          have hstep : ddStep (ddStep (0, (bs, [])) true) b2 = (0, (b2 :: bs, [])) := rfl
          rw [List.foldl_cons, List.foldl_cons, hstep]
          simp only [decodeDelim]
          have hrec := ih t2.length (by simp at hlen; omega) t2 (b2 :: bs) rfl
          cases hd : decodeDelim t2 with
          | none =>
            rw [hd] at hrec; exact hrec
          | some p =>
            rcases p with ⟨out, rem⟩
            rw [hd] at hrec
            simpa [List.reverse_cons, List.append_assoc] using hrec
      | false =>
        cases t1 with
        | nil => simp [decodeDelim, ddStep]
        | cons b2 t2 =>
          cases b2 with
          | true =>
            have hstep : ddStep (ddStep (0, (bs, [])) false) true = (4, (bs, [])) := rfl
            rw [List.foldl_cons, List.foldl_cons, hstep]
            simp only [decodeDelim]
            have h4 := foldl_ddStep_mode4 t2 bs []
            omega
          | false =>
            have hstep : ddStep (ddStep (0, (bs, [])) false) false = (3, (bs, [])) := rfl
            rw [List.foldl_cons, List.foldl_cons, hstep]
            simp only [decodeDelim]
            rw [foldl_ddStep_mode3 t2 bs [], List.append_nil, List.reverse_nil, List.nil_append]

private lemma decodeDelimPoly_eq (s : List Bool) :
    decodeDelimPoly s =
      match decodeDelim s with
      | none => (false, ([], []))
      | some (bs, rem) => (true, (bs, rem)) := by
  unfold decodeDelimPoly
  have h := foldl_ddStep_spec s []
  dsimp only at h
  cases hd : decodeDelim s with
  | none =>
    rw [hd] at h
    simp [h]
  | some p =>
    rcases p with ⟨bs, rem⟩
    rw [hd] at h
    rw [h]
    simp

private lemma foldl_ddStep_inv (s : List Bool) (st : ℕ × (List Bool × List Bool)) :
    st.1 ≤ 4 →
    (s.foldl ddStep st).1 ≤ 4 ∧
    (s.foldl ddStep st).2.1.length + (s.foldl ddStep st).2.2.length ≤
      st.2.1.length + st.2.2.length + s.length := by
  induction s generalizing st with
  | nil => intro h; exact ⟨h, by simp⟩
  | cons b t ih =>
    intro h
    have h1 : (ddStep st b).1 ≤ 4 ∧
        (ddStep st b).2.1.length + (ddStep st b).2.2.length ≤ st.2.1.length + st.2.2.length + 1 := by
      unfold ddStep
      split_ifs <;> simp <;> omega
    have h2 := ih (ddStep st b) h1.1
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨h2.1, by omega⟩

private lemma isPolyTime_decodeDelimPoly : IsPolyTime decodeDelimPoly := by
  let S := ℕ × (List Bool × List Bool)
  have hSt : IsPolyTime (fun q : (Bool × S) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hM : IsPolyTime (fun q : (Bool × S) × Bool => q.1.2.1) :=
    isPolyTime_comp hSt isPolyTime_fst
  have hP : IsPolyTime (fun q : (Bool × S) × Bool => q.1.2.2) :=
    isPolyTime_comp hSt isPolyTime_snd
  have hB1 : IsPolyTime (fun q : (Bool × S) × Bool => q.1.2.2.1) :=
    isPolyTime_comp hP isPolyTime_fst
  have hB2 : IsPolyTime (fun q : (Bool × S) × Bool => q.1.2.2.2) :=
    isPolyTime_comp hP isPolyTime_snd
  have hSing : IsPolyTime (fun q : (Bool × S) × Bool => [q.2]) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_singleton
  have hPush1 : IsPolyTime (fun q : (Bool × S) × Bool => (0, ([q.2] ++ q.1.2.2.1, q.1.2.2.2))) :=
    isPolyTime_pair (isPolyTime_const (0 : ℕ))
      (isPolyTime_pair (combineP hSing hB1 isPolyTime_append) hB2)
  have hPush2 : IsPolyTime (fun q : (Bool × S) × Bool => (3, (q.1.2.2.1, [q.2] ++ q.1.2.2.2))) :=
    isPolyTime_pair (isPolyTime_const (3 : ℕ))
      (isPolyTime_pair hB1 (combineP hSing hB2 isPolyTime_append))
  have hBr0 := isPolyTime_ite isPolyTime_snd
    (isPolyTime_pair (isPolyTime_const (1 : ℕ)) hP)
    (isPolyTime_pair (isPolyTime_const (2 : ℕ)) hP)
  have hBr2 := isPolyTime_ite isPolyTime_snd
    (isPolyTime_pair (isPolyTime_const (4 : ℕ)) hP)
    (isPolyTime_pair (isPolyTime_const (3 : ℕ)) hP)
  have hBr3 := isPolyTime_ite
    (combineP hM (isPolyTime_const (3 : ℕ)) isPolyTime_eqNat)
    hPush2
    (isPolyTime_pair (isPolyTime_const (4 : ℕ)) hP)
  have hStep : IsPolyTime (fun q : (Bool × S) × Bool => ddStep q.1.2 q.2) :=
    isPolyTime_ite (combineP hM (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat) hBr0
      (isPolyTime_ite (combineP hM (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat) hPush1
        (isPolyTime_ite (combineP hM (isPolyTime_const (2 : ℕ)) isPolyTime_eqNat) hBr2 hBr3))
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl ddStep (0, ([], []))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), (([] : List Bool), ([] : List Bool)))) hStep
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 20) ?_
    intro a done rem
    have hinv := foldl_ddStep_inv done (0, ([], [])) (by omega)
    have hmLen : (bitEncode (done.foldl ddStep (0, ([], []))).1).length ≤ 3 :=
      bitEncode_nat_le_of_lt_two_pow (by omega : (done.foldl ddStep (0, ([], []))).1 < 2 ^ 3)
    have hdoneLe : 3 * done.length ≤ (bitEncode (a, done ++ rem)).length := by
      rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
    change (bitEncode (done.foldl ddStep (0, ([], [])))).length ≤ _
    rcases hst : done.foldl ddStep (0, ([], [])) with ⟨m, b1, b2⟩
    rw [hst] at hinv hmLen
    dsimp only at hinv hmLen
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len]
    simp only [List.length_nil, zero_add] at hinv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hRun : IsPolyTime (fun s : List Bool => s.foldl ddStep (0, ([], []))) :=
    combineP (isPolyTime_const false) isPolyTime_id hFold
  have hOut : IsPolyTime (fun st : S =>
      if decide (st.1 = 3) then (true, (st.2.1.reverse, st.2.2.reverse)) else (false, ([], []))) :=
    isPolyTime_ite (combineP isPolyTime_fst (isPolyTime_const (3 : ℕ)) isPolyTime_eqNat)
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_reverse)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_reverse)))
      (isPolyTime_const (false, (([] : List Bool), ([] : List Bool))))
  unfold decodeDelimPoly
  exact isPolyTime_comp hRun hOut

/-! ### 4.2 `isCanonicalPoly`, `ofBitsListPoly`, `decodeCodePoly` -/

private def isCanonicalPoly (bs : List Bool) : Bool :=
  bs.isEmpty || bs.reverse.headD false

private lemma isCanonicalPoly_eq (bs : List Bool) : isCanonicalPoly bs = isCanonical bs := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    cases t with
    | nil => simp [isCanonicalPoly, isCanonical]
    | cons b2 t2 =>
      have hne : (b2 :: t2).reverse ≠ [] := by simp
      have hhd : ((b2 :: t2).reverse ++ [b]).headD false = (b2 :: t2).reverse.headD false := by
        cases hrev : (b2 :: t2).reverse with
        | nil => exact absurd hrev hne
        | cons x xt => rfl
      simp only [isCanonicalPoly, List.isEmpty_cons, Bool.false_or] at ih ⊢
      rw [List.reverse_cons, hhd]
      exact ih

private lemma isPolyTime_isCanonicalPoly : IsPolyTime isCanonicalPoly :=
  combineP isPolyTime_isEmpty (isPolyTime_comp isPolyTime_reverse (isPolyTime_headD false)) isPolyTime_or

private def ofBitsStep (acc : ℕ) (b : Bool) : ℕ :=
  (acc + acc) + (if b then 1 else 0)

private def ofBitsListPoly (bs : List Bool) : ℕ :=
  bs.reverse.foldl ofBitsStep 0

private lemma ofBitsListPoly_eq (bs : List Bool) : ofBitsListPoly bs = ofBitsList bs := by
  unfold ofBitsListPoly
  induction bs with
  | nil => rfl
  | cons b t ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [ofBitsStep, ofBitsList]
    cases b <;> simp [Nat.bit] <;> omega

private lemma foldl_ofBitsStep_lt (bs : List Bool) (acc : ℕ) :
    bs.foldl ofBitsStep acc < (acc + 1) * 2 ^ bs.length := by
  induction bs generalizing acc with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    have h1 := ih (ofBitsStep acc b)
    have h2 : ofBitsStep acc b + 1 ≤ (acc + 1) * 2 := by
      unfold ofBitsStep; cases b <;> simp <;> omega
    have h3 : (ofBitsStep acc b + 1) * 2 ^ t.length ≤ ((acc + 1) * 2) * 2 ^ t.length :=
      Nat.mul_le_mul_right _ h2
    calc t.foldl ofBitsStep (ofBitsStep acc b) < (ofBitsStep acc b + 1) * 2 ^ t.length := h1
      _ ≤ ((acc + 1) * 2) * 2 ^ t.length := h3
      _ = (acc + 1) * (2 ^ t.length * 2) := by ring

private lemma isPolyTime_ofBitsListPoly : IsPolyTime ofBitsListPoly := by
  have hAcc : IsPolyTime (fun q : (Bool × ℕ) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × Bool => ofBitsStep q.1.2 q.2) :=
    combineP (combineP hAcc hAcc isPolyTime_addNat)
      (isPolyTime_ite isPolyTime_snd (isPolyTime_const (1 : ℕ)) (isPolyTime_const (0 : ℕ)))
      isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl ofBitsStep 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0 : ℕ)) hStep Polynomial.X ?_
    intro a done rem
    change (bitEncode (done.foldl ofBitsStep 0)).length ≤ _
    have hlt := foldl_ofBitsStep_lt done 0
    rw [zero_add, one_mul] at hlt
    have h1 := bitEncode_nat_le_of_lt_two_pow hlt
    have h2 : done.length ≤ (bitEncode (a, done ++ rem)).length := by
      rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
    simp only [Polynomial.eval_X]
    omega
  exact combineP (isPolyTime_const false) isPolyTime_reverse hFold

private def decodeCodePoly (s : List Bool) : Bool × (ℕ × List Bool) :=
  let r := decodeDelimPoly s
  if r.1 && isCanonicalPoly r.2.1 then (true, (ofBitsListPoly r.2.1, r.2.2)) else (false, (0, []))

private lemma decodeCodePoly_eq (s : List Bool) :
    decodeCodePoly s =
      match decodeCode s with
      | none => (false, (0, []))
      | some (m, rem) => (true, (m, rem)) := by
  unfold decodeCodePoly decodeCode
  rw [decodeDelimPoly_eq]
  cases hd : decodeDelim s with
  | none => rfl
  | some p =>
    rcases p with ⟨bs, rem⟩
    simp only [Bool.true_and, isCanonicalPoly_eq, ofBitsListPoly_eq]
    cases isCanonical bs <;> rfl

private lemma isPolyTime_decodeCodePoly : IsPolyTime decodeCodePoly := by
  have hOut : IsPolyTime (fun r : Bool × (List Bool × List Bool) =>
      if r.1 && isCanonicalPoly r.2.1 then (true, (ofBitsListPoly r.2.1, r.2.2)) else (false, (0, []))) :=
    isPolyTime_ite
      (combineP isPolyTime_fst (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_isCanonicalPoly) isPolyTime_and)
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_ofBitsListPoly)
          (isPolyTime_comp isPolyTime_snd isPolyTime_snd)))
      (isPolyTime_const (false, ((0 : ℕ), ([] : List Bool))))
  unfold decodeCodePoly
  exact isPolyTime_comp isPolyTime_decodeDelimPoly hOut

/-! ### 4.3 `decodeSymPoly`, `decodeSymsNPoly`, `decodeSymsAllPoly`, `decodeEqPoly` -/

private def decodeSymPoly (s : List Bool) : Bool × (Sym × List Bool) :=
  let r1 := decodeCodePoly s
  if !r1.1 then (false, (.letter false, []))
  else if decide (r1.2.1 = 0) then
    if r1.2.2.isEmpty then (false, (.letter false, []))
    else (true, (.letter (r1.2.2.headD false), r1.2.2.tail))
  else if decide (r1.2.1 = 1) then
    let r2 := decodeCodePoly r1.2.2
    if r2.1 then (true, (.var r2.2.1, r2.2.2))
    else (false, (.letter false, []))
  else (false, (.letter false, []))

private lemma decodeSymPoly_eq (s : List Bool) :
    decodeSymPoly s =
      match decodeSym s with
      | none => (false, (.letter false, []))
      | some (sym, rem) => (true, (sym, rem)) := by
  unfold decodeSymPoly decodeSym
  rw [decodeCodePoly_eq]
  cases hc : decodeCode s with
  | none => rfl
  | some p =>
    rcases p with ⟨tag, rest⟩
    cases tag with
    | zero =>
      cases rest with
      | nil => rfl
      | cons c rest2 => rfl
    | succ tag1 =>
      cases tag1 with
      | zero =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, decide_true]
        rw [decodeCodePoly_eq]
        cases hc2 : decodeCode rest with
        | none => rfl
        | some p2 => rcases p2 with ⟨i, rest2⟩; rfl
      | succ tag2 =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero,
          decide_false, Nat.add_eq_right]

private lemma isPolyTime_decodeSymPoly : IsPolyTime decodeSymPoly := by
  let R := Bool × (ℕ × List Bool)
  let dflt : Bool × (Sym × List Bool) := (false, (.letter false, []))
  have hOk : IsPolyTime (fun r : R => r.1) := isPolyTime_fst
  have hTag : IsPolyTime (fun r : R => r.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hRest : IsPolyTime (fun r : R => r.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hCase0 : IsPolyTime (fun r : R =>
      if r.2.2.isEmpty then dflt else (true, (.letter (r.2.2.headD false), r.2.2.tail))) :=
    isPolyTime_ite (isPolyTime_comp hRest isPolyTime_isEmpty)
      (isPolyTime_const dflt)
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp hRest (isPolyTime_headD false)) isPolyTime_mkLetter)
          (isPolyTime_comp hRest isPolyTime_tail)))
  have hCase1Out : IsPolyTime (fun r2 : R => if r2.1 then (true, (.var r2.2.1, r2.2.2)) else dflt) :=
    isPolyTime_ite isPolyTime_fst
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_mkVar)
          (isPolyTime_comp isPolyTime_snd isPolyTime_snd)))
      (isPolyTime_const dflt)
  have hCase1 : IsPolyTime (fun r : R =>
      let r2 := decodeCodePoly r.2.2
      if r2.1 then (true, (.var r2.2.1, r2.2.2)) else dflt) :=
    isPolyTime_comp (isPolyTime_comp hRest isPolyTime_decodeCodePoly) hCase1Out
  have hOut : IsPolyTime (fun r1 : R =>
      if !r1.1 then dflt
      else if decide (r1.2.1 = 0) then
        if r1.2.2.isEmpty then dflt else (true, (.letter (r1.2.2.headD false), r1.2.2.tail))
      else if decide (r1.2.1 = 1) then
        let r2 := decodeCodePoly r1.2.2
        if r2.1 then (true, (.var r2.2.1, r2.2.2)) else dflt
      else dflt) :=
    isPolyTime_ite (isPolyTime_comp hOk isPolyTime_not) (isPolyTime_const dflt)
      (isPolyTime_ite (combineP hTag (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat) hCase0
        (isPolyTime_ite (combineP hTag (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat) hCase1
          (isPolyTime_const dflt)))
  unfold decodeSymPoly
  exact isPolyTime_comp isPolyTime_decodeCodePoly hOut

private lemma decodeSym_bitLen_le {s : List Bool} {sym : Sym} {rem : List Bool}
    (h : decodeSym s = some (sym, rem)) :
    (bitEncode sym).length ≤ s.length + 5 ∧ rem.length < s.length := by
  have hlt := decodeSym_length_lt h
  have hs := (decodeSym_iff s sym rem).mp h
  refine ⟨?_, by omega⟩
  rw [bitEncode_sym_len]
  cases sym with
  | letter c =>
    have h0 : (bitEncode (0 : ℕ)).length = 0 := rfl
    have h1 : (bitEncode (1 : ℕ)).length = 1 := rfl
    cases c <;> simp only [symToPair, h0, h1] <;> omega
  | var i =>
    have hi : i < 2 ^ s.length := by
      have h1 : (Nat.bits i).length ≤ s.length := by
        have h2 := decodeCode_bound ((decodeCode_iff (code i ++ rem) i rem).mpr rfl)
        rw [List.length_append] at h2
        rw [hs, encodeSym, List.length_append, List.length_append]
        omega
      have h3 : i < 2 ^ (Nat.bits i).length := by
        simpa [ofBitsList_bits] using ofBitsList_lt_two_pow (Nat.bits i)
      exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega) h1)
    have h4 := bitEncode_nat_le_of_lt_two_pow hi
    simp only [symToPair]
    omega

private def decSymsNStep (target : ℕ) (st : Bool × (ℕ × (List Sym × List Bool))) :
    Bool × (ℕ × (List Sym × List Bool)) :=
  if !st.1 || decide (st.2.1 = target) then st
  else
    let r := decodeSymPoly st.2.2.2
    if r.1 then (true, (st.2.1 + 1, (st.2.2.1 ++ [r.2.1], r.2.2)))
    else (false, (st.2.1, ([], [])))

private def decodeSymsNPoly (p : ℕ × List Bool) : Bool × (List Sym × List Bool) :=
  let st := (List.range p.2.length).foldl (fun st _ => decSymsNStep p.1 st) (true, (0, ([], p.2)))
  if st.1 && decide (st.2.1 = p.1) then (true, st.2.2) else (false, ([], []))

private lemma foldl_decSymsNStep_inv (target : ℕ) (xs : List ℕ)
    (st : Bool × (ℕ × (List Sym × List Bool))) (L : ℕ)
    (hL : st.2.2.2.length ≤ L)
    (hSyms : ∀ sym ∈ st.2.2.1, (bitEncode sym).length ≤ L + 5) :
    let st' := xs.foldl (fun s _ => decSymsNStep target s) st
    st'.2.1 ≤ st.2.1 + xs.length ∧
    st'.2.2.1.length ≤ st.2.2.1.length + xs.length ∧
    st'.2.2.2.length ≤ L ∧
    (∀ sym ∈ st'.2.2.1, (bitEncode sym).length ≤ L + 5) := by
  induction xs generalizing st with
  | nil => exact ⟨by simp, by simp, hL, hSyms⟩
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 : (decSymsNStep target st).2.1 ≤ st.2.1 + 1 ∧
        (decSymsNStep target st).2.2.1.length ≤ st.2.2.1.length + 1 ∧
        (decSymsNStep target st).2.2.2.length ≤ L ∧
        (∀ sym ∈ (decSymsNStep target st).2.2.1, (bitEncode sym).length ≤ L + 5) := by
      unfold decSymsNStep
      by_cases hskip : (!st.1 || decide (st.2.1 = target)) = true
      · rw [if_pos hskip]; exact ⟨by omega, by omega, hL, hSyms⟩
      · rw [if_neg hskip]
        dsimp only
        rw [decodeSymPoly_eq]
        cases hds : decodeSym st.2.2.2 with
        | none => simp
        | some pr =>
          rcases pr with ⟨sym, rem⟩
          dsimp only
          simp only [↓reduceIte]
          obtain ⟨hb, hlt⟩ := decodeSym_bitLen_le hds
          refine ⟨by omega, by simp, by omega, ?_⟩
          intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hSyms y hy
          · omega
    have h2 := ih (decSymsNStep target st) h1.2.2.1 h1.2.2.2
    exact ⟨by omega, by omega, h2.2.2.1, h2.2.2.2⟩

private lemma foldl_decSymsNStep_done (target : ℕ) (xs : List ℕ)
    (st : Bool × (ℕ × (List Sym × List Bool)))
    (h : st.1 = false ∨ st.2.1 = target) :
    xs.foldl (fun s _ => decSymsNStep target s) st = st := by
  induction xs with
  | nil => rfl
  | cons _ t ih =>
    have hstep : decSymsNStep target st = st := by
      unfold decSymsNStep
      rcases h with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [List.foldl_cons, hstep, ih]

private lemma foldl_decSymsNStep_spec (n k : ℕ) (s : List Bool) (acc : List Sym) (xs : List ℕ)
    (hxs : s.length ≤ xs.length) :
    let st := xs.foldl (fun st _ => decSymsNStep (k + n) st) (true, (k, (acc, s)))
    match decodeSymsN n s with
    | none => (st.1 && decide (st.2.1 = k + n)) = false
    | some (syms, rem) => st = (true, (k + n, (acc ++ syms, rem))) := by
  induction n generalizing k s acc xs with
  | zero =>
    simp only [Nat.add_zero, decodeSymsN]
    rw [foldl_decSymsNStep_done k xs (true, (k, (acc, s))) (Or.inr rfl), List.append_nil]
  | succ n ih =>
    cases xs with
    | nil =>
      have hsnil : s = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hxs; omega)
      subst hsnil
      simp only [decodeSymsN, decodeSym, decodeCode, decodeDelim, List.foldl_nil]
      simp
    | cons _ xt =>
      simp only [List.foldl_cons]
      have hstep : decSymsNStep (k + (n + 1)) (true, (k, (acc, s))) =
          match decodeSym s with
          | none => (false, (k, ([], [])))
          | some (sym, rem) => (true, (k + 1, (acc ++ [sym], rem))) := by
        unfold decSymsNStep
        have hne : k ≠ k + (n + 1) := by omega
        simp only [Bool.not_true, Bool.false_or, hne, decide_false,
          Bool.false_eq_true, ↓reduceIte, decodeSymPoly_eq]
        cases decodeSym s with
        | none => rfl
        | some pr => rcases pr with ⟨sym, rem⟩; rfl
      simp only [hstep]
      unfold decodeSymsN
      cases hds : decodeSym s with
      | none =>
        dsimp only
        rw [foldl_decSymsNStep_done _ xt _ (Or.inl rfl)]
        rfl
      | some pr =>
        rcases pr with ⟨sym, rem⟩
        dsimp only
        have hlt := decodeSym_length_lt hds
        have hkn : k + (n + 1) = (k + 1) + n := by omega
        have hrec := ih (k + 1) rem (acc ++ [sym]) xt (by simp only [List.length_cons] at hxs; omega)
        dsimp only at hrec
        rw [← hkn] at hrec
        cases hdn : decodeSymsN n rem with
        | none => rw [hdn] at hrec; exact hrec
        | some pr2 =>
          rcases pr2 with ⟨syms, rem2⟩
          rw [hdn] at hrec
          simpa [List.append_assoc] using hrec

private lemma decodeSymsNPoly_eq (n : ℕ) (s : List Bool) :
    decodeSymsNPoly (n, s) =
      match decodeSymsN n s with
      | none => (false, ([], []))
      | some (syms, rem) => (true, (syms, rem)) := by
  unfold decodeSymsNPoly
  have h := foldl_decSymsNStep_spec n 0 s [] (List.range s.length) (by simp)
  simp only [Nat.zero_add, List.nil_append] at h
  cases hdn : decodeSymsN n s with
  | none => rw [hdn] at h; simp [h]
  | some pr => rcases pr with ⟨syms, rem⟩; rw [hdn] at h; rw [h]; simp

private lemma isPolyTime_decodeSymsNPoly : IsPolyTime decodeSymsNPoly := by
  let S := Bool × (ℕ × (List Sym × List Bool))
  let C := ℕ × List Bool
  have hTgt : IsPolyTime (fun q : (C × S) × ℕ => q.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have hSt : IsPolyTime (fun q : (C × S) × ℕ => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hOk : IsPolyTime (fun q : (C × S) × ℕ => q.1.2.1) := isPolyTime_comp hSt isPolyTime_fst
  have hCnt : IsPolyTime (fun q : (C × S) × ℕ => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_fst
  have hAcc : IsPolyTime (fun q : (C × S) × ℕ => q.1.2.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hRem : IsPolyTime (fun q : (C × S) × ℕ => q.1.2.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hDec : IsPolyTime (fun q : (C × S) × ℕ => decodeSymPoly q.1.2.2.2.2) :=
    isPolyTime_comp hRem isPolyTime_decodeSymPoly
  have hCond : IsPolyTime (fun q : (C × S) × ℕ => !q.1.2.1 || decide (q.1.2.2.1 = q.1.1.1)) :=
    combineP (isPolyTime_comp hOk isPolyTime_not) (combineP hCnt hTgt isPolyTime_eqNat) isPolyTime_or
  have hElse : IsPolyTime (fun q : (C × S) × ℕ =>
      let r := decodeSymPoly q.1.2.2.2.2
      if r.1 then (true, (q.1.2.2.1 + 1, (q.1.2.2.2.1 ++ [r.2.1], r.2.2)))
      else (false, (q.1.2.2.1, ([], [])))) :=
    isPolyTime_ite (isPolyTime_comp hDec isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_pair
          (combineP hCnt (isPolyTime_const (1 : ℕ)) isPolyTime_addNat)
          (isPolyTime_pair
            (combineP hAcc (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hDec isPolyTime_snd) isPolyTime_fst) isPolyTime_singleton) isPolyTime_append)
            (isPolyTime_comp (isPolyTime_comp hDec isPolyTime_snd) isPolyTime_snd))))
      (isPolyTime_pair (isPolyTime_const false)
        (isPolyTime_pair hCnt (isPolyTime_const (([] : List Sym), ([] : List Bool)))))
  have hStep : IsPolyTime (fun q : (C × S) × ℕ => decSymsNStep q.1.1.1 q.1.2) :=
    isPolyTime_ite hCond hSt hElse
  have hInit : IsPolyTime (fun p : C => (true, ((0 : ℕ), (([] : List Sym), p.2)))) :=
    isPolyTime_pair (isPolyTime_const true)
      (isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_pair (isPolyTime_const ([] : List Sym)) isPolyTime_snd))
  have hFold : IsPolyTime (fun p : C × List ℕ =>
      p.2.foldl (fun st _ => decSymsNStep p.1.1 st) (true, (0, ([], p.1.2)))) := by
    refine isPolyTime_foldlCtx hInit hStep
      (Polynomial.C 8 * Polynomial.X * Polynomial.X + Polynomial.C 40 * Polynomial.X + Polynomial.C 40) ?_
    intro a done rem
    set N := (bitEncode (a, done ++ rem)).length
    have haLe : (bitEncode a.2).length ≤ N :=
      le_trans (bitEncode_snd_le a.1 a.2) (bitEncode_fst_le a (done ++ rem))
    have hsLe : a.2.length ≤ N := by
      rw [bitEncode_listBool_len] at haLe; omega
    have hdoneLe : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := bitEncode_snd_le a (done ++ rem)
      omega
    have hinv := foldl_decSymsNStep_inv a.1 done (true, (0, ([], a.2))) a.2.length le_rfl (fun _ h => nomatch h)
    dsimp only at hinv
    set st' := done.foldl (fun s _ => decSymsNStep a.1 s) (true, (0, ([], a.2)))
    have hcntLen : (bitEncode st'.2.1).length ≤ N :=
      bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
    have haccLen : (bitEncode st'.2.2.1).length ≤ N * (2 * (N + 5) + 1) := by
      have h1 := bitEncode_list_len_le st'.2.2.1 (N + 5) (fun sym hsym => by have := hinv.2.2.2 sym hsym; omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ (by simp only [List.length_nil, zero_add] at hinv; omega))
    have hremLen : (bitEncode st'.2.2.2).length ≤ 3 * N := by
      rw [bitEncode_listBool_len]; omega
    change (bitEncode st').length ≤ _
    rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len, bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hRun := combineP isPolyTime_id (isPolyTime_comp isPolyTime_snd isPolyTime_listIndices) hFold
  have hFin : IsPolyTime (fun q : C × S =>
      if q.2.1 && decide (q.2.2.1 = q.1.1) then (true, q.2.2.2) else (false, ([], []))) :=
    isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst)
          (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_eqNat)
        isPolyTime_and)
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd))
      (isPolyTime_const (false, (([] : List Sym), ([] : List Bool))))
  unfold decodeSymsNPoly
  exact combineP isPolyTime_id hRun hFin

private def decSymsAllStep (st : Bool × (List Sym × List Bool)) : Bool × (List Sym × List Bool) :=
  if !st.1 || st.2.2.isEmpty then st
  else
    let r := decodeSymPoly st.2.2
    if r.1 then (true, (st.2.1 ++ [r.2.1], r.2.2))
    else (false, ([], []))

private def decodeSymsAllPoly (s : List Bool) : Bool × List Sym :=
  let st := (List.range s.length).foldl (fun st _ => decSymsAllStep st) (true, ([], s))
  if st.1 && st.2.2.isEmpty then (true, st.2.1) else (false, [])

private lemma foldl_decSymsAllStep_inv (xs : List ℕ) (st : Bool × (List Sym × List Bool)) (L : ℕ)
    (hL : st.2.2.length ≤ L) (hSyms : ∀ sym ∈ st.2.1, (bitEncode sym).length ≤ L + 5) :
    let st' := xs.foldl (fun s _ => decSymsAllStep s) st
    st'.2.1.length ≤ st.2.1.length + xs.length ∧
    st'.2.2.length ≤ L ∧
    (∀ sym ∈ st'.2.1, (bitEncode sym).length ≤ L + 5) := by
  induction xs generalizing st with
  | nil => exact ⟨by simp, hL, hSyms⟩
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 : (decSymsAllStep st).2.1.length ≤ st.2.1.length + 1 ∧
        (decSymsAllStep st).2.2.length ≤ L ∧
        (∀ sym ∈ (decSymsAllStep st).2.1, (bitEncode sym).length ≤ L + 5) := by
      unfold decSymsAllStep
      by_cases hskip : (!st.1 || st.2.2.isEmpty) = true
      · rw [if_pos hskip]; exact ⟨by omega, hL, hSyms⟩
      · rw [if_neg hskip]; dsimp only; rw [decodeSymPoly_eq]
        cases hds : decodeSym st.2.2 with
        | none => simp
        | some pr =>
          rcases pr with ⟨sym, rem⟩
          dsimp only
          simp only [↓reduceIte]
          obtain ⟨hb, hlt⟩ := decodeSym_bitLen_le hds
          refine ⟨by simp, by omega, ?_⟩
          intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hSyms y hy
          · omega
    have h2 := ih (decSymsAllStep st) h1.2.1 h1.2.2
    exact ⟨by omega, h2.2.1, h2.2.2⟩

private lemma foldl_decSymsAllStep_done (xs : List ℕ) (st : Bool × (List Sym × List Bool))
    (h : st.1 = false ∨ st.2.2 = []) :
    xs.foldl (fun s _ => decSymsAllStep s) st = st := by
  induction xs with
  | nil => rfl
  | cons _ t ih =>
    have hstep : decSymsAllStep st = st := by
      unfold decSymsAllStep
      rcases h with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [List.foldl_cons, hstep, ih]

private lemma foldl_decSymsAllStep_spec (xs : List ℕ) (s : List Bool) (acc : List Sym)
    (hxs : s.length ≤ xs.length) :
    let st := xs.foldl (fun st _ => decSymsAllStep st) (true, (acc, s))
    match decodeSymsAllAux xs.length s with
    | none => (st.1 && st.2.2.isEmpty) = false
    | some syms => st = (true, (acc ++ syms, [])) := by
  induction xs generalizing s acc with
  | nil =>
    have hnil : s = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hxs; omega)
    subst hnil; simp [decodeSymsAllAux]
  | cons x xt ih =>
    cases s with
    | nil =>
      rw [foldl_decSymsAllStep_done (x :: xt) (true, (acc, [])) (Or.inr rfl)]
      simp [decodeSymsAllAux]
    | cons b t =>
      simp only [List.foldl_cons, List.length_cons]
      have hstep : decSymsAllStep (true, (acc, b :: t)) =
          match decodeSym (b :: t) with
          | none => (false, ([], []))
          | some (sym, rem) => (true, (acc ++ [sym], rem)) := by
        unfold decSymsAllStep
        simp only [Bool.not_true, List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          decodeSymPoly_eq]
        cases decodeSym (b :: t) with
        | none => rfl
        | some pr => rcases pr with ⟨sym, rem⟩; rfl
      simp only [hstep]
      unfold decodeSymsAllAux
      cases hds : decodeSym (b :: t) with
      | none =>
        dsimp only
        rw [foldl_decSymsAllStep_done xt _ (Or.inl rfl)]
        rfl
      | some pr =>
        rcases pr with ⟨sym, rem⟩
        dsimp only
        have hlt := decodeSym_length_lt hds
        have hrec := ih rem (acc ++ [sym]) (by simp only [List.length_cons] at hxs hlt; omega)
        dsimp only at hrec
        cases hda : decodeSymsAllAux xt.length rem with
        | none => rw [hda] at hrec; exact hrec
        | some syms =>
          rw [hda] at hrec
          simpa [List.append_assoc] using hrec

private lemma decodeSymsAllPoly_eq (s : List Bool) :
    decodeSymsAllPoly s =
      match decodeSymsAllAux s.length s with
      | none => (false, [])
      | some syms => (true, syms) := by
  unfold decodeSymsAllPoly
  have h := foldl_decSymsAllStep_spec (List.range s.length) s [] (by simp)
  simp only [List.length_range, List.nil_append] at h
  cases hda : decodeSymsAllAux s.length s with
  | none => rw [hda] at h; simp [h]
  | some syms => rw [hda] at h; rw [h]; simp

private lemma isPolyTime_decodeSymsAllPoly : IsPolyTime decodeSymsAllPoly := by
  let S := Bool × (List Sym × List Bool)
  have hSt : IsPolyTime (fun q : (List Bool × S) × ℕ => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hOk : IsPolyTime (fun q : (List Bool × S) × ℕ => q.1.2.1) := isPolyTime_comp hSt isPolyTime_fst
  have hAcc : IsPolyTime (fun q : (List Bool × S) × ℕ => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_fst
  have hRem : IsPolyTime (fun q : (List Bool × S) × ℕ => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_snd
  have hDec : IsPolyTime (fun q : (List Bool × S) × ℕ => decodeSymPoly q.1.2.2.2) :=
    isPolyTime_comp hRem isPolyTime_decodeSymPoly
  have hStep : IsPolyTime (fun q : (List Bool × S) × ℕ => decSymsAllStep q.1.2) :=
    isPolyTime_ite
      (combineP (isPolyTime_comp hOk isPolyTime_not) (isPolyTime_comp hRem isPolyTime_isEmpty) isPolyTime_or)
      hSt
      (isPolyTime_ite (isPolyTime_comp hDec isPolyTime_fst)
        (isPolyTime_pair (isPolyTime_const true)
          (isPolyTime_pair
            (combineP hAcc (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hDec isPolyTime_snd) isPolyTime_fst) isPolyTime_singleton) isPolyTime_append)
            (isPolyTime_comp (isPolyTime_comp hDec isPolyTime_snd) isPolyTime_snd)))
        (isPolyTime_const (false, (([] : List Sym), ([] : List Bool)))))
  have hInit : IsPolyTime (fun s : List Bool => (true, (([] : List Sym), s))) :=
    isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair (isPolyTime_const ([] : List Sym)) isPolyTime_id)
  have hFold : IsPolyTime (fun p : List Bool × List ℕ =>
      p.2.foldl (fun st _ => decSymsAllStep st) (true, ([], p.1))) := by
    refine isPolyTime_foldlCtx hInit hStep
      (Polynomial.C 6 * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X + Polynomial.C 30) ?_
    intro s done rem
    set N := (bitEncode (s, done ++ rem)).length
    have hsLe : s.length ≤ N := by
      have : (bitEncode s).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
      rw [bitEncode_listBool_len] at this; omega
    have hdoneLe : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
      omega
    have hinv := foldl_decSymsAllStep_inv done (true, ([], s)) s.length le_rfl (fun _ h => nomatch h)
    dsimp only at hinv
    set st' := done.foldl (fun st _ => decSymsAllStep st) (true, ([], s))
    have haccLen : (bitEncode st'.2.1).length ≤ N * (2 * (N + 5) + 1) := by
      have h1 := bitEncode_list_len_le st'.2.1 (N + 5) (fun sym hsym => by have := hinv.2.2 sym hsym; omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ (by simp only [List.length_nil, zero_add] at hinv; omega))
    have hremLen : (bitEncode st'.2.2).length ≤ 3 * N := by rw [bitEncode_listBool_len]; omega
    change (bitEncode st').length ≤ _
    rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hRun := combineP isPolyTime_id isPolyTime_listIndices hFold
  have hFin : IsPolyTime (fun st : S =>
      if st.1 && st.2.2.isEmpty then (true, st.2.1) else (false, [])) :=
    isPolyTime_ite
      (combineP isPolyTime_fst (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_isEmpty) isPolyTime_and)
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp isPolyTime_snd isPolyTime_fst))
      (isPolyTime_const (false, ([] : List Sym)))
  unfold decodeSymsAllPoly
  exact isPolyTime_comp hRun hFin

private def decodeEqPoly (x : List Bool) : Bool × (List Sym × List Sym) :=
  let r1 := decodeCodePoly x
  if !r1.1 then (false, ([], []))
  else
    let r2 := decodeSymsNPoly r1.2
    if !r2.1 then (false, ([], []))
    else
      let r3 := decodeSymsAllPoly r2.2.2
      if !r3.1 then (false, ([], []))
      else (true, (r2.2.1, r3.2))

private lemma decodeEqPoly_eq (x : List Bool) :
    decodeEqPoly x =
      match decodeEq x with
      | none => (false, ([], []))
      | some (l, r) => (true, (l, r)) := by
  unfold decodeEqPoly decodeEq
  rw [decodeCodePoly_eq]
  cases hc : decodeCode x with
  | none => rfl
  | some p =>
    rcases p with ⟨lenL, rest⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeSymsNPoly_eq]
    cases hl : decodeSymsN lenL rest with
    | none => rfl
    | some p2 =>
      rcases p2 with ⟨l, rest2⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeSymsAllPoly_eq]
      cases hr : decodeSymsAllAux rest2.length rest2 with
      | none => rfl
      | some r => rfl

private lemma isPolyTime_decodeEqPoly : IsPolyTime decodeEqPoly := by
  let R1 := Bool × (ℕ × List Bool)
  let R2 := Bool × (List Sym × List Bool)
  let dflt : Bool × (List Sym × List Sym) := (false, ([], []))
  have hS3 : IsPolyTime (fun r2 : R2 =>
      if !r2.1 then dflt
      else
        let r3 := decodeSymsAllPoly r2.2.2
        if !r3.1 then dflt else (true, (r2.2.1, r3.2))) :=
    isPolyTime_ite (isPolyTime_comp isPolyTime_fst isPolyTime_not) (isPolyTime_const dflt)
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_decodeSymsAllPoly))
        (isPolyTime_ite (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_not)
          (isPolyTime_const dflt)
          (isPolyTime_pair (isPolyTime_const true)
            (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_snd)))))
  have hS2 : IsPolyTime (fun r1 : R1 =>
      if !r1.1 then dflt
      else
        let r2 := decodeSymsNPoly r1.2
        if !r2.1 then dflt
        else
          let r3 := decodeSymsAllPoly r2.2.2
          if !r3.1 then dflt else (true, (r2.2.1, r3.2))) :=
    isPolyTime_ite (isPolyTime_comp isPolyTime_fst isPolyTime_not) (isPolyTime_const dflt)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_decodeSymsNPoly) hS3)
  unfold decodeEqPoly
  exact isPolyTime_comp isPolyTime_decodeCodePoly hS2

/-! ### 4.4 `parseLensPoly`, `lookupOffPoly`, `buildOffsPoly`, `toBlocksPoly`, `blocksTotalLenPoly` -/

private def parseLensStep (st : Bool × (List (ℕ × ℕ) × List Bool)) (s : Sym) :
    Bool × (List (ℕ × ℕ) × List Bool) :=
  if !st.1 then st
  else if !(symToPair s).1 then st
  else
    let r := decodeCodePoly st.2.2
    if r.1 then (true, (st.2.1 ++ [((symToPair s).2, r.2.1)], r.2.2))
    else (false, ([], []))

private def parseLensPoly (p : List Sym × List Bool) : Bool × (List (ℕ × ℕ) × List Bool) :=
  p.1.foldl parseLensStep (true, ([], p.2))

private lemma foldl_parseLensStep_false (syms : List Sym) (acc : List (ℕ × ℕ)) (rem : List Bool) :
    syms.foldl parseLensStep (false, (acc, rem)) = (false, (acc, rem)) := by
  induction syms with
  | nil => rfl
  | cons s t ih => simp [List.foldl_cons, parseLensStep, ih]

private lemma foldl_parseLensStep_spec (syms : List Sym) (w : List Bool) (acc : List (ℕ × ℕ)) :
    let st := syms.foldl parseLensStep (true, (acc, w))
    match parseLensAux syms w with
    | none => st.1 = false
    | some (ps, rem) => st = (true, (acc ++ ps, rem)) := by
  induction syms generalizing w acc with
  | nil => simp [parseLensAux]
  | cons s t ih =>
    cases s with
    | letter c =>
      have hstep : parseLensStep (true, (acc, w)) (.letter c) = (true, (acc, w)) := by
        cases c <;> rfl
      simp only [List.foldl_cons, hstep, parseLensAux]
      exact ih w acc
    | var i =>
      have hstep : parseLensStep (true, (acc, w)) (.var i) =
          match decodeCode w with
          | none => (false, ([], []))
          | some (len, w') => (true, (acc ++ [(i, len)], w')) := by
        unfold parseLensStep
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, symToPair, decodeCodePoly_eq]
        cases decodeCode w with
        | none => rfl
        | some pr => rcases pr with ⟨len, w'⟩; rfl
      simp only [List.foldl_cons, hstep, parseLensAux]
      cases hc : decodeCode w with
      | none => dsimp only; rw [foldl_parseLensStep_false]
      | some pr =>
        rcases pr with ⟨len, w'⟩
        dsimp only
        have hrec := ih w' (acc ++ [(i, len)])
        dsimp only at hrec
        cases hpl : parseLensAux t w' with
        | none => rw [hpl] at hrec; exact hrec
        | some pr2 =>
          rcases pr2 with ⟨ps, rem⟩
          rw [hpl] at hrec
          simpa [List.append_assoc] using hrec

private lemma parseLensPoly_eq (syms : List Sym) (w : List Bool) :
    parseLensPoly (syms, w) =
      match parseLensAux syms w with
      | none => (false, ([], []))
      | some (ps, rem) => (true, (ps, rem)) := by
  unfold parseLensPoly
  have h := foldl_parseLensStep_spec syms w []
  simp only [List.nil_append] at h
  cases hpl : parseLensAux syms w with
  | none =>
    have hfail : ∀ (u : List Sym) (w0 : List Bool) (acc0 : List (ℕ × ℕ)),
        parseLensAux u w0 = none → u.foldl parseLensStep (true, (acc0, w0)) = (false, ([], [])) := by
      intro u
      induction u with
      | nil => intro _ _ h0; simp [parseLensAux] at h0
      | cons s t ihu =>
        intro w0 acc0 h0
        cases s with
        | letter c =>
          have hs : parseLensStep (true, (acc0, w0)) (.letter c) = (true, (acc0, w0)) := by cases c <;> rfl
          rw [List.foldl_cons, hs]; exact ihu w0 acc0 h0
        | var i =>
          simp only [parseLensAux] at h0
          have hstep : parseLensStep (true, (acc0, w0)) (.var i) =
              match decodeCode w0 with
              | none => (false, ([], []))
              | some (len, w') => (true, (acc0 ++ [(i, len)], w')) := by
            unfold parseLensStep
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, symToPair, decodeCodePoly_eq]
            cases decodeCode w0 with
            | none => rfl
            | some pr => rcases pr with ⟨len, w'⟩; rfl
          rw [List.foldl_cons, hstep]
          cases hc : decodeCode w0 with
          | none => dsimp only; rw [foldl_parseLensStep_false]
          | some pr =>
            rcases pr with ⟨len, w'⟩
            dsimp only
            rw [hc] at h0; dsimp only at h0
            cases hpl' : parseLensAux t w' with
            | none => exact ihu w' (acc0 ++ [(i, len)]) hpl'
            | some _ => rw [hpl'] at h0; cases h0
    exact hfail syms w [] hpl
  | some pr => rcases pr with ⟨ps, rem⟩; rw [hpl] at h; exact h

private lemma foldl_parseLensStep_inv (syms : List Sym) (st : Bool × (List (ℕ × ℕ) × List Bool)) (M : ℕ)
    (hW : st.2.2.length ≤ M)
    (hSyms : ∀ s ∈ syms, (bitEncode (symToPair s).2).length ≤ M)
    (hPs : ∀ p ∈ st.2.1, (bitEncode p.1).length ≤ M ∧ (bitEncode p.2).length ≤ M) :
    let st' := syms.foldl parseLensStep st
    st'.2.1.length ≤ st.2.1.length + syms.length ∧
    st'.2.2.length ≤ M ∧
    (∀ p ∈ st'.2.1, (bitEncode p.1).length ≤ M ∧ (bitEncode p.2).length ≤ M) := by
  induction syms generalizing st with
  | nil => exact ⟨by simp, hW, hPs⟩
  | cons s t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 : (parseLensStep st s).2.1.length ≤ st.2.1.length + 1 ∧
        (parseLensStep st s).2.2.length ≤ M ∧
        (∀ p ∈ (parseLensStep st s).2.1, (bitEncode p.1).length ≤ M ∧ (bitEncode p.2).length ≤ M) := by
      cases hst1 : st.1 with
      | false =>
        have : parseLensStep st s = st := by unfold parseLensStep; simp [hst1]
        rw [this]; exact ⟨by omega, hW, hPs⟩
      | true =>
        cases hsp1 : (symToPair s).1 with
        | false =>
          have : parseLensStep st s = st := by unfold parseLensStep; simp [hst1, hsp1]
          rw [this]; exact ⟨by omega, hW, hPs⟩
        | true =>
          unfold parseLensStep
          simp only [hst1, hsp1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeCodePoly_eq]
          cases hc : decodeCode st.2.2 with
          | none => simp
          | some pr =>
            rcases pr with ⟨len, w'⟩
            dsimp only
            simp only [↓reduceIte]
            obtain ⟨hb1, hb2⟩ := decodeCode_bound hc
            have hlenB : (bitEncode len).length ≤ M :=
              bitEncode_nat_le_of_lt_two_pow (lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by omega) (by omega)))
            refine ⟨by simp, by omega, ?_⟩
            intro p hp
            simp only [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hPs p hp
            · exact ⟨hSyms s (by simp), hlenB⟩
    have h2 := ih (parseLensStep st s) h1.2.1 (fun s' hs' => hSyms s' (by simp [hs'])) h1.2.2
    exact ⟨by omega, h2.2.1, h2.2.2⟩

private lemma isPolyTime_parseLensPoly : IsPolyTime parseLensPoly := by
  let S := Bool × (List (ℕ × ℕ) × List Bool)
  have hSt : IsPolyTime (fun q : (List Bool × S) × Sym => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hOk : IsPolyTime (fun q : (List Bool × S) × Sym => q.1.2.1) := isPolyTime_comp hSt isPolyTime_fst
  have hPs : IsPolyTime (fun q : (List Bool × S) × Sym => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_fst
  have hRem : IsPolyTime (fun q : (List Bool × S) × Sym => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_snd
  have hSP : IsPolyTime (fun q : (List Bool × S) × Sym => symToPair q.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_symToPair
  have hDec : IsPolyTime (fun q : (List Bool × S) × Sym => decodeCodePoly q.1.2.2.2) :=
    isPolyTime_comp hRem isPolyTime_decodeCodePoly
  have hStep : IsPolyTime (fun q : (List Bool × S) × Sym => parseLensStep q.1.2 q.2) :=
    isPolyTime_ite (isPolyTime_comp hOk isPolyTime_not) hSt
      (isPolyTime_ite (isPolyTime_comp (isPolyTime_comp hSP isPolyTime_fst) isPolyTime_not) hSt
        (isPolyTime_ite (isPolyTime_comp hDec isPolyTime_fst)
          (isPolyTime_pair (isPolyTime_const true)
            (isPolyTime_pair
              (combineP hPs
                (isPolyTime_comp
                  (isPolyTime_pair (isPolyTime_comp hSP isPolyTime_snd)
                    (isPolyTime_comp (isPolyTime_comp hDec isPolyTime_snd) isPolyTime_fst))
                  isPolyTime_singleton)
                isPolyTime_append)
              (isPolyTime_comp (isPolyTime_comp hDec isPolyTime_snd) isPolyTime_snd)))
          (isPolyTime_const (false, (([] : List (ℕ × ℕ)), ([] : List Bool))))))
  have hInit : IsPolyTime (fun w : List Bool => (true, (([] : List (ℕ × ℕ)), w))) :=
    isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair (isPolyTime_const ([] : List (ℕ × ℕ))) isPolyTime_id)
  have hFold : IsPolyTime (fun p : List Bool × List Sym => p.2.foldl parseLensStep (true, ([], p.1))) := by
    refine isPolyTime_foldlCtx hInit hStep
      (Polynomial.C 12 * Polynomial.X * Polynomial.X + Polynomial.C 20 * Polynomial.X + Polynomial.C 20) ?_
    intro w done rem
    set N := (bitEncode (w, done ++ rem)).length
    have hwLe : w.length ≤ N := by
      have : (bitEncode w).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
      rw [bitEncode_listBool_len] at this; omega
    have hdoneLe : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
      omega
    have hSymsLe : ∀ s ∈ done, (bitEncode (symToPair s).2).length ≤ N := by
      intro s hs
      have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hs)
      rw [bitEncode_sym_len] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
      omega
    have hinv := foldl_parseLensStep_inv done (true, ([], w)) N hwLe hSymsLe (fun _ h => nomatch h)
    dsimp only at hinv
    set st' := done.foldl parseLensStep (true, ([], w))
    have hpsLen : (bitEncode st'.2.1).length ≤ N * (2 * (3 * N + 1) + 1) := by
      have h1 := bitEncode_list_len_le st'.2.1 (3 * N + 1) (fun p hp => by
        obtain ⟨h1, h2⟩ := hinv.2.2 p hp
        rw [bitEncode_pair_len]; omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ (by simp only [List.length_nil, zero_add] at hinv; omega))
    have hremLen : (bitEncode st'.2.2).length ≤ 3 * N := by rw [bitEncode_listBool_len]; omega
    change (bitEncode st').length ≤ _
    rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  unfold parseLensPoly
  exact combineP isPolyTime_snd isPolyTime_fst hFold

private def lookupOffStep (i : ℕ) (st : Bool × (ℕ × ℕ)) (e : ℕ × ℕ × ℕ) : Bool × (ℕ × ℕ) :=
  if st.1 then st
  else if decide (i = e.1) then (true, e.2)
  else st

private def lookupOffPoly (p : List (ℕ × ℕ × ℕ) × ℕ) : Bool × (ℕ × ℕ) :=
  p.1.foldl (lookupOffStep p.2) (false, (0, 0))

private lemma foldl_lookupOffStep_true (i : ℕ) (offs : List (ℕ × ℕ × ℕ)) (v : ℕ × ℕ) :
    offs.foldl (lookupOffStep i) (true, v) = (true, v) := by
  induction offs with
  | nil => rfl
  | cons e t ih => simp [List.foldl_cons, lookupOffStep, ih]

private lemma lookupOffPoly_eq (offs : List (ℕ × ℕ × ℕ)) (i : ℕ) :
    lookupOffPoly (offs, i) =
      match lookupOff offs i with
      | none => (false, (0, 0))
      | some p => (true, p) := by
  unfold lookupOffPoly
  induction offs with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨j, off, len⟩
    simp only [List.foldl_cons, lookupOffStep, Bool.false_eq_true, ↓reduceIte, lookupOff]
    by_cases hij : i = j
    · simp only [hij, decide_true, ↓reduceIte, foldl_lookupOffStep_true]
    · simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih

private lemma isPolyTime_lookupOffPoly : IsPolyTime lookupOffPoly := by
  let S := Bool × (ℕ × ℕ)
  have hI : IsPolyTime (fun q : (ℕ × S) × (ℕ × ℕ × ℕ) => q.1.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hSt : IsPolyTime (fun q : (ℕ × S) × (ℕ × ℕ × ℕ) => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hStep : IsPolyTime (fun q : (ℕ × S) × (ℕ × ℕ × ℕ) => lookupOffStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite (isPolyTime_comp hSt isPolyTime_fst) hSt
      (isPolyTime_ite (combineP hI (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_eqNat)
        (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp isPolyTime_snd isPolyTime_snd))
        hSt)
  have hFold : IsPolyTime (fun p : ℕ × List (ℕ × ℕ × ℕ) =>
      p.2.foldl (lookupOffStep p.1) (false, (0, 0))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, ((0 : ℕ), (0 : ℕ)))) hStep
      (Polynomial.X + Polynomial.C 10) ?_
    intro i done rem
    have hmem : ∀ (l : List (ℕ × ℕ × ℕ)) (st : S),
        (l.foldl (lookupOffStep i) st) = st ∨ ∃ e ∈ l, l.foldl (lookupOffStep i) st = (true, e.2) := by
      intro l
      induction l with
      | nil => intro st; exact Or.inl rfl
      | cons e t ihl =>
        intro st
        rw [List.foldl_cons]
        rcases ihl (lookupOffStep i st e) with h | ⟨e', he', heq⟩
        · rw [h]; unfold lookupOffStep
          by_cases h1 : st.1 = true
          · rw [if_pos h1]; exact Or.inl rfl
          · rw [if_neg h1]
            by_cases h2 : decide (i = e.1) = true
            · rw [if_pos h2]; exact Or.inr ⟨e, by simp, rfl⟩
            · rw [if_neg h2]; exact Or.inl rfl
        · exact Or.inr ⟨e', by simp [he'], heq⟩
    change (bitEncode (done.foldl (lookupOffStep i) (false, (0, 0)))).length ≤ _
    rcases hmem done (false, (0, 0)) with h | ⟨e, he, heq⟩
    · have h0 : (bitEncode (0 : ℕ)).length = 0 := rfl
      rw [h, bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len, h0]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    · rw [heq]
      have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem he)
      have h2 : (bitEncode e.2).length ≤ (bitEncode e).length := bitEncode_snd_le e.1 e.2
      have h3 : (bitEncode (done ++ rem)).length ≤ (bitEncode (i, done ++ rem)).length :=
        bitEncode_snd_le i (done ++ rem)
      rw [bitEncode_pair_len, bitEncode_bool_len]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  unfold lookupOffPoly
  exact combineP isPolyTime_snd isPolyTime_fst hFold

private def buildOffsStep (st : Bool × (ℕ × List (ℕ × ℕ × ℕ))) (p : ℕ × ℕ) :
    Bool × (ℕ × List (ℕ × ℕ × ℕ)) :=
  if !st.1 then st
  else
    let lu := lookupOffPoly (st.2.2, p.1)
    if lu.1 then
      if decide (p.2 = lu.2.2) then st else (false, (0, []))
    else
      (true, (st.2.1 + p.2, [(p.1, (st.2.1, p.2))] ++ st.2.2))

private def buildOffsPoly (pairs : List (ℕ × ℕ)) : Bool × (ℕ × List (ℕ × ℕ × ℕ)) :=
  pairs.foldl buildOffsStep (true, (0, []))

private lemma foldl_buildOffsStep_false (pairs : List (ℕ × ℕ)) (cur : ℕ) (acc : List (ℕ × ℕ × ℕ)) :
    pairs.foldl buildOffsStep (false, (cur, acc)) = (false, (cur, acc)) := by
  induction pairs with
  | nil => rfl
  | cons p t ih => simp [List.foldl_cons, buildOffsStep, ih]

private lemma buildOffsPoly_eq_aux (pairs : List (ℕ × ℕ)) (cur : ℕ) (acc : List (ℕ × ℕ × ℕ)) :
    pairs.foldl buildOffsStep (true, (cur, acc)) =
      match buildOffsAux pairs cur acc with
      | none => (false, (0, []))
      | some (D, offs) => (true, (D, offs)) := by
  induction pairs generalizing cur acc with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨i, len⟩
    simp only [List.foldl_cons, buildOffsStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      lookupOffPoly_eq, buildOffsAux]
    cases hlu : lookupOff acc i with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      exact ih (cur + len) ((i, cur, len) :: acc)
    | some q =>
      rcases q with ⟨off, len0⟩
      simp only [↓reduceIte]
      by_cases heq : len = len0
      · simp only [heq, decide_true, ↓reduceIte]; exact ih cur acc
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, foldl_buildOffsStep_false]

private lemma buildOffsPoly_eq (pairs : List (ℕ × ℕ)) :
    buildOffsPoly pairs =
      match buildOffsAux pairs 0 [] with
      | none => (false, (0, []))
      | some (D, offs) => (true, (D, offs)) :=
  buildOffsPoly_eq_aux pairs 0 []

private lemma foldl_buildOffsStep_inv (pairs : List (ℕ × ℕ)) (st : Bool × (ℕ × List (ℕ × ℕ × ℕ)))
    (N : ℕ)
    (hPs : ∀ p ∈ pairs, (bitEncode p.1).length ≤ N ∧ p.2 < 2 ^ N)
    (hCur : st.2.1 ≤ st.2.2.length * 2 ^ N)
    (hAcc : ∀ e ∈ st.2.2, (bitEncode e.1).length ≤ N ∧ e.2.1 ≤ st.2.2.length * 2 ^ N ∧ e.2.2 < 2 ^ N) :
    let st' := pairs.foldl buildOffsStep st
    st'.2.2.length ≤ st.2.2.length + pairs.length ∧
    st'.2.1 ≤ st'.2.2.length * 2 ^ N ∧
    (∀ e ∈ st'.2.2, (bitEncode e.1).length ≤ N ∧ e.2.1 ≤ st'.2.2.length * 2 ^ N ∧ e.2.2 < 2 ^ N) := by
  induction pairs generalizing st with
  | nil => exact ⟨by simp, hCur, hAcc⟩
  | cons p t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hp := hPs p (by simp)
    have h1 : (buildOffsStep st p).2.2.length ≤ st.2.2.length + 1 ∧
        (buildOffsStep st p).2.1 ≤ (buildOffsStep st p).2.2.length * 2 ^ N ∧
        (∀ e ∈ (buildOffsStep st p).2.2,
          (bitEncode e.1).length ≤ N ∧ e.2.1 ≤ (buildOffsStep st p).2.2.length * 2 ^ N ∧ e.2.2 < 2 ^ N) := by
      cases hok : st.1 with
      | false =>
        have : buildOffsStep st p = st := by unfold buildOffsStep; simp [hok]
        rw [this]; exact ⟨by omega, hCur, hAcc⟩
      | true =>
        unfold buildOffsStep
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hlu : (lookupOffPoly (st.2.2, p.1)).1 = true
        · rw [if_pos hlu]
          by_cases heq : decide (p.2 = (lookupOffPoly (st.2.2, p.1)).2.2) = true
          · rw [if_pos heq]; exact ⟨by omega, hCur, hAcc⟩
          · rw [if_neg heq]; simp
        · rw [if_neg hlu]
          have hmul : (st.2.2.length + 1) * 2 ^ N = st.2.2.length * 2 ^ N + 2 ^ N := by ring
          refine ⟨by simp, by simp only [List.singleton_append, List.length_cons]; omega, ?_⟩
          intro e he
          simp only [List.singleton_append, List.mem_cons] at he
          rcases he with rfl | he'
          · refine ⟨hp.1, by simp only [List.singleton_append, List.length_cons]; omega, hp.2⟩
          · obtain ⟨a1, a2, a3⟩ := hAcc e he'
            exact ⟨a1, by simp only [List.singleton_append, List.length_cons]; omega, a3⟩
    have h2 := ih (buildOffsStep st p) (fun q hq => hPs q (by simp [hq])) h1.2.1 h1.2.2
    exact ⟨by omega, h2.2.1, h2.2.2⟩

private lemma isPolyTime_buildOffsPoly : IsPolyTime buildOffsPoly := by
  let S := Bool × (ℕ × List (ℕ × ℕ × ℕ))
  have hSt : IsPolyTime (fun q : (Bool × S) × (ℕ × ℕ) => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hOk : IsPolyTime (fun q : (Bool × S) × (ℕ × ℕ) => q.1.2.1) := isPolyTime_comp hSt isPolyTime_fst
  have hCur : IsPolyTime (fun q : (Bool × S) × (ℕ × ℕ) => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_fst
  have hOffs : IsPolyTime (fun q : (Bool × S) × (ℕ × ℕ) => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_snd
  have hI : IsPolyTime (fun q : (Bool × S) × (ℕ × ℕ) => q.2.1) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hLen : IsPolyTime (fun q : (Bool × S) × (ℕ × ℕ) => q.2.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hLu : IsPolyTime (fun q : (Bool × S) × (ℕ × ℕ) => lookupOffPoly (q.1.2.2.2, q.2.1)) :=
    combineP hOffs hI isPolyTime_lookupOffPoly
  have hStep : IsPolyTime (fun q : (Bool × S) × (ℕ × ℕ) => buildOffsStep q.1.2 q.2) :=
    isPolyTime_ite (isPolyTime_comp hOk isPolyTime_not) hSt
      (isPolyTime_ite (isPolyTime_comp hLu isPolyTime_fst)
        (isPolyTime_ite (combineP hLen (isPolyTime_comp (isPolyTime_comp hLu isPolyTime_snd) isPolyTime_snd) isPolyTime_eqNat)
          hSt
          (isPolyTime_const (false, ((0 : ℕ), ([] : List (ℕ × ℕ × ℕ))))))
        (isPolyTime_pair (isPolyTime_const true)
          (isPolyTime_pair (combineP hCur hLen isPolyTime_addNat)
            (combineP
              (isPolyTime_comp (isPolyTime_pair hI (isPolyTime_pair hCur hLen)) isPolyTime_singleton)
              hOffs isPolyTime_append))))
  have hFold : IsPolyTime (fun p : Bool × List (ℕ × ℕ) => p.2.foldl buildOffsStep (true, (0, []))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (true, ((0 : ℕ), ([] : List (ℕ × ℕ × ℕ))))) hStep
      (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 30 * Polynomial.X + Polynomial.C 30) ?_
    intro a done rem
    set N := (bitEncode (a, done ++ rem)).length
    have hdoneLe : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
      omega
    have hPs : ∀ p ∈ done, (bitEncode p.1).length ≤ N ∧ p.2 < 2 ^ N := by
      intro p hp
      have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hp)
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
      have hp1 : (bitEncode p.1).length ≤ N := le_trans (bitEncode_fst_le p.1 p.2) (le_trans h1 h2)
      have hp2 : (bitEncode p.2).length ≤ N := le_trans (bitEncode_snd_le p.1 p.2) (le_trans h1 h2)
      refine ⟨hp1, ?_⟩
      have hlt : p.2 < 2 ^ (bitEncode p.2).length := by
        rw [bitEncode_nat_eq]
        simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat p.2)
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hp2)
    have hinv := foldl_buildOffsStep_inv done (true, (0, [])) N hPs (by simp) (fun _ h => nomatch h)
    dsimp only at hinv
    set st' := done.foldl buildOffsStep (true, (0, []))
    have hmulLt : st'.2.2.length * 2 ^ N < 2 ^ (2 * N) := by
      have hlenN : st'.2.2.length ≤ N := by simp only [List.length_nil, zero_add] at hinv; omega
      have hpow1 : st'.2.2.length < 2 ^ N := lt_of_le_of_lt hlenN Nat.lt_two_pow_self
      calc st'.2.2.length * 2 ^ N < 2 ^ N * 2 ^ N := Nat.mul_lt_mul_of_pos_right hpow1 (pow_pos (by omega) N)
        _ = 2 ^ (2 * N) := by rw [← pow_add, two_mul]
    have hcurLen : (bitEncode st'.2.1).length ≤ 2 * N :=
      bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt hinv.2.1 hmulLt)
    have hoffsLen : (bitEncode st'.2.2).length ≤ N * (2 * (7 * N + 2) + 1) := by
      have h1 := bitEncode_list_len_le st'.2.2 (7 * N + 2) (fun e he => by
        rcases e with ⟨e1, e2, e3⟩
        obtain ⟨h1', h2', h3'⟩ := hinv.2.2 (e1, e2, e3) he
        dsimp only at h1' h2' h3'
        have he2 : (bitEncode e2).length ≤ 2 * N :=
          bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt h2' hmulLt)
        have he3 : (bitEncode e3).length ≤ N := bitEncode_nat_le_of_lt_two_pow h3'
        rw [bitEncode_pair_len, bitEncode_pair_len]; omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ (by simp only [List.length_nil, zero_add] at hinv; omega))
    change (bitEncode st').length ≤ _
    rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  unfold buildOffsPoly
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

private def toBlocksOne (p : List (ℕ × ℕ × ℕ) × Sym) : List Block :=
  if !(symToPair p.2).1 then [(false, ((symToPair p.2).2, 1))]
  else
    let lu := lookupOffPoly (p.1, (symToPair p.2).2)
    if lu.1 && !decide (lu.2.2 = 0) then [(true, (lu.2.1, lu.2.2))]
    else []

private lemma toBlocksOne_flatMap (offs : List (ℕ × ℕ × ℕ)) (syms : List Sym) :
    syms.flatMap (fun s => toBlocksOne (offs, s)) = toBlocks offs syms := by
  induction syms with
  | nil => rfl
  | cons s t ih =>
    rw [List.flatMap_cons, ih]
    cases s with
    | letter c =>
      cases c <;> rfl
    | var i =>
      simp only [toBlocksOne, toBlocks, symToPair, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        lookupOffPoly_eq]
      cases lookupOff offs i with
      | none => simp
      | some q =>
        rcases q with ⟨off, len⟩
        by_cases h0 : len = 0 <;> simp [h0]

private lemma isPolyTime_toBlocks : IsPolyTime (fun p : List (ℕ × ℕ × ℕ) × List Sym => toBlocks p.1 p.2) := by
  have hSP : IsPolyTime (fun p : List (ℕ × ℕ × ℕ) × Sym => symToPair p.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_symToPair
  have hLu : IsPolyTime (fun p : List (ℕ × ℕ × ℕ) × Sym => lookupOffPoly (p.1, (symToPair p.2).2)) :=
    combineP isPolyTime_fst (isPolyTime_comp hSP isPolyTime_snd) isPolyTime_lookupOffPoly
  have hOne : IsPolyTime (fun p : List (ℕ × ℕ × ℕ) × Sym => toBlocksOne p) :=
    isPolyTime_ite (isPolyTime_comp (isPolyTime_comp hSP isPolyTime_fst) isPolyTime_not)
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair (isPolyTime_comp hSP isPolyTime_snd) (isPolyTime_const (1 : ℕ))))
        isPolyTime_singleton)
      (isPolyTime_ite
        (combineP (isPolyTime_comp hLu isPolyTime_fst)
          (isPolyTime_comp (combineP (isPolyTime_comp (isPolyTime_comp hLu isPolyTime_snd) isPolyTime_snd)
            (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat) isPolyTime_not)
          isPolyTime_and)
        (isPolyTime_comp (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp hLu isPolyTime_snd)) isPolyTime_singleton)
        (isPolyTime_const ([] : List Block)))
  have hFM := isPolyTime_flatMapCtx
    (f := fun p : List (ℕ × ℕ × ℕ) × List Sym => p.2)
    (h := fun q : (List (ℕ × ℕ × ℕ) × List Sym) × Sym => toBlocksOne (q.1.1, q.2))
    isPolyTime_snd
    (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd hOne)
  have heq : (fun p : List (ℕ × ℕ × ℕ) × List Sym => p.2.flatMap (fun s => toBlocksOne (p.1, s))) =
      (fun p : List (ℕ × ℕ × ℕ) × List Sym => toBlocks p.1 p.2) := by
    funext ⟨offs, syms⟩; exact toBlocksOne_flatMap offs syms
  exact heq ▸ hFM

private lemma isPolyTime_blocksTotalLen : IsPolyTime blocksTotalLen := by
  have h1 : IsPolyTime (fun bs : List Block => (bs.map fun b : Block => b.2.2).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_comp isPolyTime_snd isPolyTime_snd)) isPolyTime_listSum
  have heq : (fun bs : List Block => (bs.map fun b : Block => b.2.2).sum) = blocksTotalLen := by
    funext bs
    induction bs with
    | nil => rfl
    | cons b t ih => rcases b with ⟨isV, v, len⟩; simp [blocksTotalLen, ih]
  exact heq ▸ h1

/-! ### 4.5 `mergeScanPoly` -/

private abbrev MergeState := List Block × (List Block × (Bool × (List Interval × List Point)))

private def mergeScanStep (st : MergeState) : MergeState :=
  let b1 := st.1
  let b2 := st.2.1
  let conf := st.2.2.1
  let eqs := st.2.2.2.1
  let pts := st.2.2.2.2
  if b1.isEmpty || b2.isEmpty then st
  else
    let h1 := b1.headD (false, (0, 0))
    let h2 := b2.headD (false, (0, 0))
    let step := min h1.2.2 h2.2.2
    let next1 := if decide (h1.2.2 = step) then b1.tail else [(h1.1, (h1.2.1 + step, h1.2.2 - step))] ++ b1.tail
    let next2 := if decide (h2.2.2 = step) then b2.tail else [(h2.1, (h2.2.1 + step, h2.2.2 - step))] ++ b2.tail
    if !h1.1 && !h2.1 then
      if decide (h1.2.1 = h2.2.1) then (next1, (next2, (conf, (eqs, pts))))
      else (next1, (next2, (true, (eqs, pts))))
    else if !h1.1 && h2.1 then
      (next1, (next2, (conf, (eqs, pts ++ [(h2.2.1, decide (h1.2.1 = 1))]))))
    else if h1.1 && !h2.1 then
      (next1, (next2, (conf, (eqs, pts ++ [(h1.2.1, decide (h2.2.1 = 1))]))))
    else
      if decide (h1.2.1 = h2.2.1) then (next1, (next2, (conf, (eqs, pts))))
      else if decide (h1.2.1 < h2.2.1) then
        (next1, (next2, (conf, (eqs ++ [(h1.2.1, (h2.2.1, step))], pts))))
      else
        (next1, (next2, (conf, (eqs ++ [(h2.2.1, (h1.2.1, step))], pts))))

private def mergeScanPoly (p : List Block × List Block) : Bool × (List Interval × List Point) :=
  let st := (List.range (p.1 ++ p.2).length).foldl (fun st _ => mergeScanStep st) (p.1, (p.2, (false, ([], []))))
  st.2.2

private lemma foldl_mergeScanStep_nil (xs : List ℕ) (st : MergeState)
    (h : st.1 = [] ∨ st.2.1 = []) :
    xs.foldl (fun s _ => mergeScanStep s) st = st := by
  induction xs with
  | nil => rfl
  | cons _ t ih =>
    have hs : mergeScanStep st = st := by
      unfold mergeScanStep
      rcases h with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [List.foldl_cons, hs, ih]

private lemma mergeScanStep_cons (isV1 isV2 : Bool) (v1 len1 v2 len2 : ℕ)
    (t1 t2 : List Block) (conf : Bool) (eqs : List Interval) (pts : List Point) :
    let step := min len1 len2
    let next1 := if len1 = step then t1 else (isV1, v1 + step, len1 - step) :: t1
    let next2 := if len2 = step then t2 else (isV2, v2 + step, len2 - step) :: t2
    mergeScanStep ((isV1, v1, len1) :: t1, ((isV2, v2, len2) :: t2, (conf, (eqs, pts)))) =
      match isV1, isV2 with
      | false, false =>
        if v1 = v2 then (next1, (next2, (conf, (eqs, pts))))
        else (next1, (next2, (true, (eqs, pts))))
      | false, true => (next1, (next2, (conf, (eqs, pts ++ [(v2, decide (v1 = 1))]))))
      | true, false => (next1, (next2, (conf, (eqs, pts ++ [(v1, decide (v2 = 1))]))))
      | true, true =>
        if v1 = v2 then (next1, (next2, (conf, (eqs, pts))))
        else if v1 < v2 then (next1, (next2, (conf, (eqs ++ [(v1, (v2, step))], pts))))
        else (next1, (next2, (conf, (eqs ++ [(v2, (v1, step))], pts)))) := by
  dsimp only [mergeScanStep, List.isEmpty, List.headD, List.tail]
  change (if !isV1 && !isV2 then _ else _) = _
  have hn1 : (if decide (len1 = min len1 len2) then t1 else [(isV1, (v1 + min len1 len2, len1 - min len1 len2))] ++ t1) =
      (if len1 = min len1 len2 then t1 else (isV1, v1 + min len1 len2, len1 - min len1 len2) :: t1) := by
    by_cases h : len1 = min len1 len2
    · rw [if_pos (decide_eq_true h), if_pos h]
    · rw [if_neg (by simp [h]), if_neg h]; rfl
  have hn2 : (if decide (len2 = min len1 len2) then t2 else [(isV2, (v2 + min len1 len2, len2 - min len1 len2))] ++ t2) =
      (if len2 = min len1 len2 then t2 else (isV2, v2 + min len1 len2, len2 - min len1 len2) :: t2) := by
    by_cases h : len2 = min len1 len2
    · rw [if_pos (decide_eq_true h), if_pos h]
    · rw [if_neg (by simp [h]), if_neg h]; rfl
  cases isV1 <;> cases isV2
  · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    by_cases hv : v1 = v2
    · rw [if_pos (decide_eq_true hv), if_pos hv, hn1, hn2]
    · rw [if_neg (by simp [hv]), if_neg hv, hn1, hn2]
  · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    rw [hn1, hn2]
  · simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    rw [hn1, hn2]
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hv : v1 = v2
    · rw [if_pos (decide_eq_true hv), if_pos hv, hn1, hn2]
    · rw [if_neg (by simp [hv]), if_neg hv]
      by_cases hlt : v1 < v2
      · rw [if_pos (decide_eq_true hlt), if_pos hlt, hn1, hn2]
      · rw [if_neg (by simp [hlt]), if_neg hlt, hn1, hn2]

private lemma foldl_mergeScanStep_eq (xs : List ℕ) (b1 b2 : List Block)
    (conf : Bool) (eqs : List Interval) (pts : List Point) :
    let (c, e, p) := mergeScanAux xs.length b1 b2
    (xs.foldl (fun s _ => mergeScanStep s) (b1, (b2, (conf, (eqs, pts))))).2.2 =
      (conf || c, (eqs ++ e, pts ++ p)) := by
  induction xs generalizing b1 b2 conf eqs pts with
  | nil => cases b1 <;> cases b2 <;> simp [mergeScanAux]
  | cons x xt ih =>
    cases b1 with
    | nil =>
      rw [foldl_mergeScanStep_nil (x :: xt) _ (Or.inl rfl)]
      simp [mergeScanAux]
    | cons h1 t1 =>
      cases b2 with
      | nil =>
        rw [foldl_mergeScanStep_nil (x :: xt) _ (Or.inr rfl)]
        simp [mergeScanAux]
      | cons h2 t2 =>
        rcases h1 with ⟨isV1, v1, len1⟩
        rcases h2 with ⟨isV2, v2, len2⟩
        simp only [List.foldl_cons, List.length_cons]
        set step := min len1 len2
        set next1 := if len1 = step then t1 else (isV1, v1 + step, len1 - step) :: t1
        set next2 := if len2 = step then t2 else (isV2, v2 + step, len2 - step) :: t2
        rcases hms : mergeScanAux xt.length next1 next2 with ⟨c', e', p'⟩
        have hmsUnf : mergeScanAux (xt.length + 1) ((isV1, v1, len1) :: t1) ((isV2, v2, len2) :: t2) =
            match isV1, isV2 with
            | false, false => if v1 = v2 then (c', e', p') else (true, e', p')
            | false, true => (c', e', (v2, decide (v1 = 1)) :: p')
            | true, false => (c', e', (v1, decide (v2 = 1)) :: p')
            | true, true =>
              if v1 = v2 then (c', e', p')
              else if v1 < v2 then (c', (v1, v2, step) :: e', p')
              else (c', (v2, v1, step) :: e', p') := by
          simp only [mergeScanAux]
          rw [show mergeScanAux xt.length
              (if len1 = min len1 len2 then t1 else (isV1, v1 + min len1 len2, len1 - min len1 len2) :: t1)
              (if len2 = min len1 len2 then t2 else (isV2, v2 + min len1 len2, len2 - min len1 len2) :: t2) =
              (c', e', p') from hms]
        have hstep_ms := mergeScanStep_cons isV1 isV2 v1 len1 v2 len2 t1 t2 conf eqs pts
        dsimp only at hstep_ms
        rw [hmsUnf, hstep_ms]
        have hrec := fun c0 e0 p0 => by
          have h := ih next1 next2 c0 e0 p0
          rw [hms] at h
          exact h
        cases isV1 <;> cases isV2
        · dsimp only
          by_cases hv : v1 = v2
          · rw [if_pos hv, if_pos hv]; exact hrec conf eqs pts
          · rw [if_neg hv, if_neg hv]; simpa only [Bool.or_true, Bool.true_or] using hrec true eqs pts
        · dsimp only
          simpa only [List.append_assoc, List.singleton_append] using hrec conf eqs (pts ++ [(v2, decide (v1 = 1))])
        · dsimp only
          simpa only [List.append_assoc, List.singleton_append] using hrec conf eqs (pts ++ [(v1, decide (v2 = 1))])
        · dsimp only
          by_cases hv : v1 = v2
          · rw [if_pos hv, if_pos hv]; exact hrec conf eqs pts
          · rw [if_neg hv, if_neg hv]
            by_cases hlt : v1 < v2
            · rw [if_pos hlt, if_pos hlt]
              simpa only [List.append_assoc, List.singleton_append] using hrec conf (eqs ++ [(v1, (v2, step))]) pts
            · rw [if_neg hlt, if_neg hlt]
              simpa only [List.append_assoc, List.singleton_append] using hrec conf (eqs ++ [(v2, (v1, step))]) pts

private lemma mergeScanPoly_eq (b1 b2 : List Block) :
    mergeScanPoly (b1, b2) = mergeScanAux (b1.length + b2.length) b1 b2 := by
  unfold mergeScanPoly
  have h := foldl_mergeScanStep_eq (List.range (b1 ++ b2).length) b1 b2 false [] []
  simp only [List.length_range, List.length_append, Bool.false_or, List.nil_append] at h
  rcases hms : mergeScanAux (b1.length + b2.length) b1 b2 with ⟨c, e, p⟩
  rw [hms] at h
  simpa only [List.length_append] using h

private lemma foldl_mergeScanStep_inv (xs : List ℕ) (st : MergeState) (M : ℕ)
    (hb1 : ∀ b ∈ st.1, b.2.1 + b.2.2 ≤ M)
    (hb2 : ∀ b ∈ st.2.1, b.2.1 + b.2.2 ≤ M)
    (heq : ∀ I ∈ st.2.2.2.1, I.1 ≤ M ∧ I.2.1 ≤ M ∧ I.2.2 ≤ M)
    (hpt : ∀ p ∈ st.2.2.2.2, p.1 ≤ M) :
    let st' := xs.foldl (fun s _ => mergeScanStep s) st
    st'.1.length ≤ st.1.length ∧
    st'.2.1.length ≤ st.2.1.length ∧
    st'.2.2.2.1.length ≤ st.2.2.2.1.length + xs.length ∧
    st'.2.2.2.2.length ≤ st.2.2.2.2.length + xs.length ∧
    (∀ b ∈ st'.1, b.2.1 + b.2.2 ≤ M) ∧
    (∀ b ∈ st'.2.1, b.2.1 + b.2.2 ≤ M) ∧
    (∀ I ∈ st'.2.2.2.1, I.1 ≤ M ∧ I.2.1 ≤ M ∧ I.2.2 ≤ M) ∧
    (∀ p ∈ st'.2.2.2.2, p.1 ≤ M) := by
  induction xs generalizing st with
  | nil => exact ⟨le_rfl, le_rfl, by simp, by simp, hb1, hb2, heq, hpt⟩
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 : (mergeScanStep st).1.length ≤ st.1.length ∧
        (mergeScanStep st).2.1.length ≤ st.2.1.length ∧
        (mergeScanStep st).2.2.2.1.length ≤ st.2.2.2.1.length + 1 ∧
        (mergeScanStep st).2.2.2.2.length ≤ st.2.2.2.2.length + 1 ∧
        (∀ b ∈ (mergeScanStep st).1, b.2.1 + b.2.2 ≤ M) ∧
        (∀ b ∈ (mergeScanStep st).2.1, b.2.1 + b.2.2 ≤ M) ∧
        (∀ I ∈ (mergeScanStep st).2.2.2.1, I.1 ≤ M ∧ I.2.1 ≤ M ∧ I.2.2 ≤ M) ∧
        (∀ p ∈ (mergeScanStep st).2.2.2.2, p.1 ≤ M) := by
      rcases st with ⟨b1, b2, conf, eqs, pts⟩
      cases b1 with
      | nil =>
        have : mergeScanStep ([], (b2, (conf, (eqs, pts)))) = ([], (b2, (conf, (eqs, pts)))) := by simp [mergeScanStep]
        rw [this]; exact ⟨le_rfl, le_rfl, by omega, by omega, hb1, hb2, heq, hpt⟩
      | cons x1 t1 =>
        cases b2 with
        | nil =>
          have : mergeScanStep (x1 :: t1, ([], (conf, (eqs, pts)))) = (x1 :: t1, ([], (conf, (eqs, pts)))) := by simp [mergeScanStep]
          rw [this]; exact ⟨le_rfl, le_rfl, by omega, by omega, hb1, hb2, heq, hpt⟩
        | cons x2 t2 =>
          rcases x1 with ⟨isV1, v1, len1⟩
          rcases x2 with ⟨isV2, v2, len2⟩
          have hx1 := hb1 (isV1, v1, len1) (by simp)
          have hx2 := hb2 (isV2, v2, len2) (by simp)
          dsimp only at hx1 hx2
          set step := min len1 len2
          set next1 := if len1 = step then t1 else (isV1, v1 + step, len1 - step) :: t1
          set next2 := if len2 = step then t2 else (isV2, v2 + step, len2 - step) :: t2
          have hn1L : next1.length ≤ t1.length + 1 := by dsimp only [next1]; split_ifs <;> simp
          have hn2L : next2.length ≤ t2.length + 1 := by dsimp only [next2]; split_ifs <;> simp
          have hn1B : ∀ b ∈ next1, b.2.1 + b.2.2 ≤ M := by
            intro b hb; dsimp only [next1] at hb; split_ifs at hb
            · exact hb1 b (by simp [hb])
            · rcases List.mem_cons.mp hb with rfl | hb'
              · dsimp only; have : step ≤ len1 := Nat.min_le_left _ _; omega
              · exact hb1 b (by simp [hb'])
          have hn2B : ∀ b ∈ next2, b.2.1 + b.2.2 ≤ M := by
            intro b hb; dsimp only [next2] at hb; split_ifs at hb
            · exact hb2 b (by simp [hb])
            · rcases List.mem_cons.mp hb with rfl | hb'
              · dsimp only; have : step ≤ len2 := Nat.min_le_right _ _; omega
              · exact hb2 b (by simp [hb'])
          have hstepLe : step ≤ M := by have : step ≤ len1 := Nat.min_le_left _ _; omega
          have hstep_ms := mergeScanStep_cons isV1 isV2 v1 len1 v2 len2 t1 t2 conf eqs pts
          dsimp only at hstep_ms
          rw [hstep_ms]
          cases isV1 <;> cases isV2
          · dsimp only
            by_cases hv : v1 = v2
            · rw [if_pos hv]; dsimp only; exact ⟨hn1L, hn2L, by omega, by omega, hn1B, hn2B, heq, hpt⟩
            · rw [if_neg hv]; dsimp only; exact ⟨hn1L, hn2L, by omega, by omega, hn1B, hn2B, heq, hpt⟩
          · dsimp only
            refine ⟨hn1L, hn2L, by omega, by simp, hn1B, hn2B, heq, ?_⟩
            intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hpt p hp
            · dsimp only; omega
          · dsimp only
            refine ⟨hn1L, hn2L, by omega, by simp, hn1B, hn2B, heq, ?_⟩
            intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hpt p hp
            · dsimp only; omega
          · dsimp only
            by_cases hv : v1 = v2
            · rw [if_pos hv]; dsimp only; exact ⟨hn1L, hn2L, by omega, by omega, hn1B, hn2B, heq, hpt⟩
            · rw [if_neg hv]
              by_cases hlt : v1 < v2
              · rw [if_pos hlt]; dsimp only
                refine ⟨hn1L, hn2L, by simp, by omega, hn1B, hn2B, ?_, hpt⟩
                intro I hI; simp only [List.mem_append, List.mem_singleton] at hI
                rcases hI with hI | rfl
                · exact heq I hI
                · dsimp only; exact ⟨by omega, by omega, hstepLe⟩
              · rw [if_neg hlt]; dsimp only
                refine ⟨hn1L, hn2L, by simp, by omega, hn1B, hn2B, ?_, hpt⟩
                intro I hI; simp only [List.mem_append, List.mem_singleton] at hI
                rcases hI with hI | rfl
                · exact heq I hI
                · dsimp only; exact ⟨by omega, by omega, hstepLe⟩
    have h2 := ih (mergeScanStep st) h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2
    exact ⟨le_trans h2.1 h1.1, le_trans h2.2.1 h1.2.1, by omega, by omega,
      h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩

private lemma isPolyTime_mergeScanStep : IsPolyTime mergeScanStep := by
  have hb1 : IsPolyTime (fun st : MergeState => st.1) := isPolyTime_fst
  have hb2 : IsPolyTime (fun st : MergeState => st.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hconf : IsPolyTime (fun st : MergeState => st.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have heqs : IsPolyTime (fun st : MergeState => st.2.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hpts : IsPolyTime (fun st : MergeState => st.2.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hh1 : IsPolyTime (fun st : MergeState => st.1.headD (false, (0, 0))) :=
    isPolyTime_comp hb1 (isPolyTime_headD (false, ((0 : ℕ), (0 : ℕ))))
  have hh2 : IsPolyTime (fun st : MergeState => st.2.1.headD (false, (0, 0))) :=
    isPolyTime_comp hb2 (isPolyTime_headD (false, ((0 : ℕ), (0 : ℕ))))
  have hisV1 := isPolyTime_comp hh1 isPolyTime_fst
  have hv1 := isPolyTime_comp (isPolyTime_comp hh1 isPolyTime_snd) isPolyTime_fst
  have hl1 := isPolyTime_comp (isPolyTime_comp hh1 isPolyTime_snd) isPolyTime_snd
  have hisV2 := isPolyTime_comp hh2 isPolyTime_fst
  have hv2 := isPolyTime_comp (isPolyTime_comp hh2 isPolyTime_snd) isPolyTime_fst
  have hl2 := isPolyTime_comp (isPolyTime_comp hh2 isPolyTime_snd) isPolyTime_snd
  have hstep := combineP hl1 hl2 isPolyTime_minNat
  have hnext1 : IsPolyTime (fun st : MergeState =>
      let h1 := st.1.headD (false, (0, 0))
      let step := min h1.2.2 (st.2.1.headD (false, (0, 0))).2.2
      if decide (h1.2.2 = step) then st.1.tail else [(h1.1, (h1.2.1 + step, h1.2.2 - step))] ++ st.1.tail) :=
    isPolyTime_ite (combineP hl1 hstep isPolyTime_eqNat)
      (isPolyTime_comp hb1 isPolyTime_tail)
      (combineP
        (isPolyTime_comp (isPolyTime_pair hisV1 (isPolyTime_pair (combineP hv1 hstep isPolyTime_addNat) (combineP hl1 hstep isPolyTime_subNat))) isPolyTime_singleton)
        (isPolyTime_comp hb1 isPolyTime_tail) isPolyTime_append)
  have hnext2 : IsPolyTime (fun st : MergeState =>
      let h2 := st.2.1.headD (false, (0, 0))
      let step := min (st.1.headD (false, (0, 0))).2.2 h2.2.2
      if decide (h2.2.2 = step) then st.2.1.tail else [(h2.1, (h2.2.1 + step, h2.2.2 - step))] ++ st.2.1.tail) :=
    isPolyTime_ite (combineP hl2 hstep isPolyTime_eqNat)
      (isPolyTime_comp hb2 isPolyTime_tail)
      (combineP
        (isPolyTime_comp (isPolyTime_pair hisV2 (isPolyTime_pair (combineP hv2 hstep isPolyTime_addNat) (combineP hl2 hstep isPolyTime_subNat))) isPolyTime_singleton)
        (isPolyTime_comp hb2 isPolyTime_tail) isPolyTime_append)
  have hB00 := isPolyTime_ite (combineP hv1 hv2 isPolyTime_eqNat)
    (isPolyTime_pair hnext1 (isPolyTime_pair hnext2 (isPolyTime_pair hconf (isPolyTime_pair heqs hpts))))
    (isPolyTime_pair hnext1 (isPolyTime_pair hnext2 (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair heqs hpts))))
  have hB01 := isPolyTime_pair hnext1 (isPolyTime_pair hnext2 (isPolyTime_pair hconf (isPolyTime_pair heqs
    (combineP hpts (isPolyTime_comp (isPolyTime_pair hv2 (combineP hv1 (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat)) isPolyTime_singleton) isPolyTime_append))))
  have hB10 := isPolyTime_pair hnext1 (isPolyTime_pair hnext2 (isPolyTime_pair hconf (isPolyTime_pair heqs
    (combineP hpts (isPolyTime_comp (isPolyTime_pair hv1 (combineP hv2 (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat)) isPolyTime_singleton) isPolyTime_append))))
  have hB11 := isPolyTime_ite (combineP hv1 hv2 isPolyTime_eqNat)
    (isPolyTime_pair hnext1 (isPolyTime_pair hnext2 (isPolyTime_pair hconf (isPolyTime_pair heqs hpts))))
    (isPolyTime_ite (combineP hv1 hv2 isPolyTime_ltNat)
      (isPolyTime_pair hnext1 (isPolyTime_pair hnext2 (isPolyTime_pair hconf (isPolyTime_pair
        (combineP heqs (isPolyTime_comp (isPolyTime_pair hv1 (isPolyTime_pair hv2 hstep)) isPolyTime_singleton) isPolyTime_append) hpts))))
      (isPolyTime_pair hnext1 (isPolyTime_pair hnext2 (isPolyTime_pair hconf (isPolyTime_pair
        (combineP heqs (isPolyTime_comp (isPolyTime_pair hv2 (isPolyTime_pair hv1 hstep)) isPolyTime_singleton) isPolyTime_append) hpts)))))
  exact isPolyTime_ite
    (combineP (isPolyTime_comp hb1 isPolyTime_isEmpty) (isPolyTime_comp hb2 isPolyTime_isEmpty) isPolyTime_or)
    isPolyTime_id
    (isPolyTime_ite (combineP (isPolyTime_comp hisV1 isPolyTime_not) (isPolyTime_comp hisV2 isPolyTime_not) isPolyTime_and) hB00
      (isPolyTime_ite (combineP (isPolyTime_comp hisV1 isPolyTime_not) hisV2 isPolyTime_and) hB01
        (isPolyTime_ite (combineP hisV1 (isPolyTime_comp hisV2 isPolyTime_not) isPolyTime_and) hB10 hB11)))

private lemma isPolyTime_mergeScanPoly : IsPolyTime mergeScanPoly := by
  have hInit : IsPolyTime (fun p : List Block × List Block =>
      (p.1, (p.2, (false, (([] : List Interval), ([] : List Point)))))) :=
    isPolyTime_pair isPolyTime_fst
      (isPolyTime_pair isPolyTime_snd
        (isPolyTime_const (false, (([] : List Interval), ([] : List Point)))))
  have hStep : IsPolyTime (fun q : ((List Block × List Block) × MergeState) × ℕ => mergeScanStep q.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_mergeScanStep
  have hFold : IsPolyTime (fun p : (List Block × List Block) × List ℕ =>
      p.2.foldl (fun st _ => mergeScanStep st) (p.1.1, (p.1.2, (false, ([], []))))) := by
    refine isPolyTime_foldlCtx hInit hStep
      (Polynomial.C 120 * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X + Polynomial.C 200) ?_
    intro ab done rem
    set N := (bitEncode (ab, done ++ rem)).length
    have hab1N : (bitEncode ab.1).length ≤ N :=
      le_trans (bitEncode_fst_le ab.1 ab.2) (bitEncode_fst_le ab (done ++ rem))
    have hab2N : (bitEncode ab.2).length ≤ N :=
      le_trans (bitEncode_snd_le ab.1 ab.2) (bitEncode_fst_le ab (done ++ rem))
    have hMblock : ∀ b ∈ ab.1, b.2.1 + b.2.2 ≤ 2 ^ (N + 1) := by
      intro b hb
      have h1 := elem_bitEncode_le_list_bitEncode hb
      have hv : (bitEncode b.2.1).length ≤ N :=
        le_trans (bitEncode_fst_le b.2.1 b.2.2) (le_trans (bitEncode_snd_le b.1 b.2) (le_trans h1 hab1N))
      have hl : (bitEncode b.2.2).length ≤ N :=
        le_trans (bitEncode_snd_le b.2.1 b.2.2) (le_trans (bitEncode_snd_le b.1 b.2) (le_trans h1 hab1N))
      have hvLt : b.2.1 < 2 ^ N := by
        have hlt0 : b.2.1 < 2 ^ (bitEncode b.2.1).length := by
          rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat b.2.1)
        exact lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right (by omega) hv)
      have hlLt : b.2.2 < 2 ^ N := by
        have hlt0 : b.2.2 < 2 ^ (bitEncode b.2.2).length := by
          rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat b.2.2)
        exact lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right (by omega) hl)
      rw [pow_succ]; omega
    have hMblock2 : ∀ b ∈ ab.2, b.2.1 + b.2.2 ≤ 2 ^ (N + 1) := by
      intro b hb
      have h1 := elem_bitEncode_le_list_bitEncode hb
      have hv : (bitEncode b.2.1).length ≤ N :=
        le_trans (bitEncode_fst_le b.2.1 b.2.2) (le_trans (bitEncode_snd_le b.1 b.2) (le_trans h1 hab2N))
      have hl : (bitEncode b.2.2).length ≤ N :=
        le_trans (bitEncode_snd_le b.2.1 b.2.2) (le_trans (bitEncode_snd_le b.1 b.2) (le_trans h1 hab2N))
      have hvLt : b.2.1 < 2 ^ N := by
        have hlt0 : b.2.1 < 2 ^ (bitEncode b.2.1).length := by
          rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat b.2.1)
        exact lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right (by omega) hv)
      have hlLt : b.2.2 < 2 ^ N := by
        have hlt0 : b.2.2 < 2 ^ (bitEncode b.2.2).length := by
          rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat b.2.2)
        exact lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right (by omega) hl)
      rw [pow_succ]; omega
    have hinv := foldl_mergeScanStep_inv done (ab.1, (ab.2, (false, ([], [])))) (2 ^ (N + 1))
      hMblock hMblock2 (fun _ h => nomatch h) (fun _ h => nomatch h)
    dsimp only at hinv
    set st' := done.foldl (fun s _ => mergeScanStep s) (ab.1, (ab.2, (false, ([], []))))
    have hab1L : ab.1.length ≤ N := le_trans (list_length_le_bitEncode_length ab.1) hab1N
    have hab2L : ab.2.length ≤ N := le_trans (list_length_le_bitEncode_length ab.2) hab2N
    have hdoneL : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := bitEncode_snd_le ab (done ++ rem)
      omega
    have hlt2 : ∀ x, x ≤ 2 ^ (N + 1) → (bitEncode x).length ≤ N + 2 := fun x hx =>
      bitEncode_nat_le_of_lt_two_pow (by rw [pow_succ]; have : 0 < 2 ^ (N + 1) := pow_pos (by omega) _; omega)
    have hb1Len : (bitEncode st'.1).length ≤ N * (2 * (3 * N + 10) + 1) := by
      have h1 := bitEncode_list_len_le st'.1 (3 * N + 10) (fun b hb => by
        rcases b with ⟨isV, v, len⟩
        have hsum := hinv.2.2.2.2.1 (isV, v, len) hb
        dsimp only at hsum
        have h1' := hlt2 v (by omega); have h2' := hlt2 len (by omega)
        rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len]; omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
    have hb2Len : (bitEncode st'.2.1).length ≤ N * (2 * (3 * N + 10) + 1) := by
      have h1 := bitEncode_list_len_le st'.2.1 (3 * N + 10) (fun b hb => by
        rcases b with ⟨isV, v, len⟩
        have hsum := hinv.2.2.2.2.2.1 (isV, v, len) hb
        dsimp only at hsum
        have h1' := hlt2 v (by omega); have h2' := hlt2 len (by omega)
        rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len]; omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
    have heqLen : (bitEncode st'.2.2.2.1).length ≤ N * (2 * (5 * N + 12) + 1) := by
      have h1 := bitEncode_list_len_le st'.2.2.2.1 (5 * N + 12) (fun I hI => by
        rcases I with ⟨a, b, L⟩
        obtain ⟨i1, i2, i3⟩ := hinv.2.2.2.2.2.2.1 (a, b, L) hI
        dsimp only at i1 i2 i3
        have h1' := hlt2 a i1; have h2' := hlt2 b i2; have h3' := hlt2 L i3
        rw [bitEncode_pair_len, bitEncode_pair_len]; omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ (by simp only [List.length_nil, zero_add] at hinv; omega))
    have hptLen : (bitEncode st'.2.2.2.2).length ≤ N * (2 * (2 * N + 6) + 1) := by
      have h1 := bitEncode_list_len_le st'.2.2.2.2 (2 * N + 6) (fun q hq => by
        have h1' := hlt2 q.1 (hinv.2.2.2.2.2.2.2 q hq)
        rw [bitEncode_pair_len, bitEncode_bool_len]; omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ (by simp only [List.length_nil, zero_add] at hinv; omega))
    change (bitEncode st').length ≤ _
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  unfold mergeScanPoly
  exact isPolyTime_comp
    (combineP isPolyTime_id (isPolyTime_comp isPolyTime_append isPolyTime_listIndices) hFold)
    (isPolyTime_comp isPolyTime_snd isPolyTime_snd)

/-! ### 4.6 Rips Algorithm Primitives and Iteration in `IsPolyTime` -/

private lemma foldl_or_eq_any {α : Type} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => acc || f x) init = (init || l.any f) := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih => simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

private lemma isPolyTime_hasConflict : IsPolyTime hasConflict := by
  have hInnerStep : IsPolyTime (fun q : (Point × Bool) × Point =>
      q.1.2 || (decide (q.1.1.1 = q.2.1) && !decide (q.1.1.2 = q.2.2))) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
          (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_eqNat)
        (isPolyTime_comp
          (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
            (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_eqBool)
          isPolyTime_not)
        isPolyTime_and)
      isPolyTime_or
  have hInner : IsPolyTime (fun p : Point × List Point =>
      p.2.foldl (fun acc q => acc || (decide (p.1.1 = q.1) && !decide (p.1.2 = q.2))) false) := by
    refine isPolyTime_foldlCtx (isPolyTime_const false) hInnerStep (Polynomial.C 1) ?_
    intro _ _ _; simp [bitEncode_bool_len]
  have hOuterStep : IsPolyTime (fun q : (List Point × Bool) × Point =>
      q.1.2 || q.1.1.foldl (fun acc r => acc || (decide (q.2.1 = r.1) && !decide (q.2.2 = r.2))) false) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hInner)
      isPolyTime_or
  have hOuter : IsPolyTime (fun p : List Point × List Point =>
      p.2.foldl (fun acc q => acc || p.1.foldl (fun acc2 r => acc2 || (decide (q.1 = r.1) && !decide (q.2 = r.2))) false) false) := by
    refine isPolyTime_foldlCtx (isPolyTime_const false) hOuterStep (Polynomial.C 1) ?_
    intro _ _ _; simp [bitEncode_bool_len]
  have hRun := combineP isPolyTime_id isPolyTime_id hOuter
  have heq : (fun pts : List Point =>
      pts.foldl (fun acc q => acc || pts.foldl (fun acc2 r => acc2 || (decide (q.1 = r.1) && !decide (q.2 = r.2))) false) false) =
      hasConflict := by
    funext pts
    rw [foldl_or_eq_any, Bool.false_or]
    unfold hasConflict
    congr 1; funext p
    rw [foldl_or_eq_any, Bool.false_or]
    congr 1; funext q
    cases p.2 <;> cases q.2 <;> by_cases h : p.1 = q.1 <;> simp [h]
  exact heq ▸ hRun

private lemma isPolyTime_maxEnd : IsPolyTime maxEnd := by
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × Interval => max q.1.2 (q.2.2.1 + q.2.2.2)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd)
        isPolyTime_addNat)
      isPolyTime_maxNat
  have hFold : IsPolyTime (fun p : Bool × List Interval =>
      p.2.foldl (fun acc I => max acc (I.2.1 + I.2.2)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0 : ℕ)) hStep (Polynomial.X + Polynomial.C 4) ?_
    intro a done rem
    set N := (bitEncode (a, done ++ rem)).length
    have hle : ∀ I ∈ done, I.2.1 + I.2.2 ≤ 2 ^ (N + 1) := by
      intro I hI
      have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hI)
      have h2 : (bitEncode (done ++ rem)).length ≤ N := bitEncode_snd_le a (done ++ rem)
      have hb : (bitEncode I.2.1).length ≤ N :=
        le_trans (bitEncode_fst_le I.2.1 I.2.2) (le_trans (bitEncode_snd_le I.1 I.2) (le_trans h1 h2))
      have hl : (bitEncode I.2.2).length ≤ N :=
        le_trans (bitEncode_snd_le I.2.1 I.2.2) (le_trans (bitEncode_snd_le I.1 I.2) (le_trans h1 h2))
      have hblt : I.2.1 < 2 ^ N := lt_of_lt_of_le (by rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat I.2.1)) (Nat.pow_le_pow_right (by omega) hb)
      have hllt : I.2.2 < 2 ^ N := lt_of_lt_of_le (by rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat I.2.2)) (Nat.pow_le_pow_right (by omega) hl)
      rw [pow_succ]; omega
    have hmax := maxEnd_le_of_all hle
    have hlt : maxEnd done < 2 ^ (N + 2) := by
      rw [pow_succ]; have : 0 < 2 ^ (N + 1) := pow_pos (by omega) _; omega
    have hbl := bitEncode_nat_le_of_lt_two_pow hlt
    change (bitEncode (maxEnd done)).length ≤ _
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

private def fcStep (R : ℕ) (st : ℕ × (ℕ × ℕ)) (I : Interval) : ℕ × (ℕ × ℕ) :=
  if decide (I.2.1 + I.2.2 = R) && decide (st.2.2 < I.2.2) then
    (st.1 + 1, (st.1, I.2.2))
  else
    (st.1 + 1, st.2)

private lemma foldl_fcStep_eq (R idx bestIdx bestLen : ℕ) (l : List Interval) :
    (l.foldl (fcStep R) (idx, (bestIdx, bestLen))).2.1 =
      (findCarrierIdxAux R idx bestIdx bestLen l).1 := by
  induction l generalizing idx bestIdx bestLen with
  | nil => rfl
  | cons I t ih =>
    simp only [List.foldl_cons, fcStep, findCarrierIdxAux]
    by_cases h : I.2.1 + I.2.2 = R ∧ bestLen < I.2.2
    · rw [if_pos (by simp [h.1, h.2]), if_pos h]; exact ih (idx + 1) idx I.2.2
    · have hf : (decide (I.2.1 + I.2.2 = R) && decide (bestLen < I.2.2)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : I.2.1 + I.2.2 = R
        · exact Or.inr (fun h2 => h ⟨h1, h2⟩)
        · exact Or.inl h1
      rw [if_neg (by simp [hf]), if_neg h]
      exact ih (idx + 1) bestIdx bestLen

private lemma isPolyTime_findCarrierIdx : IsPolyTime (fun p : ℕ × List Interval => findCarrierIdx p.1 p.2) := by
  let S := ℕ × (ℕ × ℕ)
  have hR : IsPolyTime (fun q : (ℕ × S) × Interval => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hSt : IsPolyTime (fun q : (ℕ × S) × Interval => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hIdx := isPolyTime_comp hSt isPolyTime_fst
  have hBest := isPolyTime_comp hSt isPolyTime_snd
  have hBLen := isPolyTime_comp hBest isPolyTime_snd
  have hIB : IsPolyTime (fun q : (ℕ × S) × Interval => q.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have hIL : IsPolyTime (fun q : (ℕ × S) × Interval => q.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  have hStep : IsPolyTime (fun q : (ℕ × S) × Interval => fcStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite
      (combineP (combineP (combineP hIB hIL isPolyTime_addNat) hR isPolyTime_eqNat)
        (combineP hBLen hIL isPolyTime_ltNat) isPolyTime_and)
      (isPolyTime_pair (combineP hIdx (isPolyTime_const (1 : ℕ)) isPolyTime_addNat) (isPolyTime_pair hIdx hIL))
      (isPolyTime_pair (combineP hIdx (isPolyTime_const (1 : ℕ)) isPolyTime_addNat) hBest)
  have hFold : IsPolyTime (fun p : ℕ × List Interval => p.2.foldl (fcStep p.1) (0, (0, 0))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), ((0 : ℕ), (0 : ℕ)))) hStep
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 10) ?_
    intro R done rem
    set N := (bitEncode (R, done ++ rem)).length
    have hinv : ∀ (l : List Interval) (st : S),
        st.2.1 ≤ st.1 → (st.2.2 = 0 ∨ ∃ I ∈ done, st.2.2 = I.2.2) →
        (∀ I ∈ l, I ∈ done) →
        let st' := l.foldl (fcStep R) st
        st'.1 = st.1 + l.length ∧ st'.2.1 ≤ st'.1 ∧ (st'.2.2 = 0 ∨ ∃ I ∈ done, st'.2.2 = I.2.2) := by
      intro l
      induction l with
      | nil => intro st h1 h2 _; exact ⟨by simp, h1, h2⟩
      | cons I t ihl =>
        intro st h1 h2 hsub
        simp only [List.foldl_cons, List.length_cons]
        have hs1 : (fcStep R st I).1 = st.1 + 1 ∧ (fcStep R st I).2.1 ≤ (fcStep R st I).1 ∧
            ((fcStep R st I).2.2 = 0 ∨ ∃ J ∈ done, (fcStep R st I).2.2 = J.2.2) := by
          unfold fcStep
          split_ifs
          · exact ⟨rfl, by dsimp only; omega, Or.inr ⟨I, hsub I (by simp), rfl⟩⟩
          · exact ⟨rfl, by dsimp only; omega, h2⟩
        have hs2 := ihl (fcStep R st I) hs1.2.1 hs1.2.2 (fun J hJ => hsub J (by simp [hJ]))
        exact ⟨by omega, hs2.2.1, hs2.2.2⟩
    have hi := hinv done (0, (0, 0)) le_rfl (Or.inl rfl) (fun _ h => h)
    dsimp only at hi
    have hdoneL : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 := bitEncode_snd_le R (done ++ rem)
      omega
    rcases hst : done.foldl (fcStep R) (0, (0, 0)) with ⟨idx, bIdx, bLen⟩
    rw [hst] at hi; dsimp only at hi
    have hidxB : (bitEncode idx).length ≤ N :=
      bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
    have hbIdxB : (bitEncode bIdx).length ≤ N :=
      bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
    have hbLenB : (bitEncode bLen).length ≤ N := by
      rcases hi.2.2 with h0 | ⟨I, hI, heq⟩
      · have : (bitEncode (0 : ℕ)).length = 0 := rfl; rw [h0, this]; omega
      · rw [heq]
        have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hI)
        have h2 := bitEncode_snd_le R (done ++ rem)
        exact le_trans (bitEncode_snd_le I.2.1 I.2.2) (le_trans (bitEncode_snd_le I.1 I.2) (le_trans h1 h2))
    rw [bitEncode_pair_len, bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hRun := isPolyTime_comp hFold (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
  have heq : (fun p : ℕ × List Interval => (p.2.foldl (fcStep p.1) (0, (0, 0))).2.1) =
      (fun p : ℕ × List Interval => findCarrierIdx p.1 p.2) := by
    funext ⟨R, eqs⟩; exact foldl_fcStep_eq R 0 0 0 eqs
  exact heq ▸ hRun

private lemma isPolyTime_canMerge : IsPolyTime (fun p : Interval × Interval => canMerge p.1 p.2) := by
  have ha1 : IsPolyTime (fun p : Interval × Interval => p.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hb1 : IsPolyTime (fun p : Interval × Interval => p.1.2.1) := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hl1 : IsPolyTime (fun p : Interval × Interval => p.1.2.2) := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have ha2 : IsPolyTime (fun p : Interval × Interval => p.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hb2 : IsPolyTime (fun p : Interval × Interval => p.2.2.1) := isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have hl2 : IsPolyTime (fun p : Interval × Interval => p.2.2.2) := isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  have h1 : IsPolyTime (fun p : Interval × Interval =>
      (decide (p.1.1 ≤ p.2.1) && decide (p.1.2.1 - p.1.1 ≤ p.2.2.2)) ||
      (decide (p.2.1 ≤ p.1.1) && decide (p.2.2.1 - p.2.1 ≤ p.1.2.2))) :=
    combineP
      (combineP (combineP ha1 ha2 isPolyTime_leNat) (combineP (combineP hb1 ha1 isPolyTime_subNat) hl2 isPolyTime_leNat) isPolyTime_and)
      (combineP (combineP ha2 ha1 isPolyTime_leNat) (combineP (combineP hb2 ha2 isPolyTime_subNat) hl1 isPolyTime_leNat) isPolyTime_and)
      isPolyTime_or
  have heq : (fun p : Interval × Interval =>
      (decide (p.1.1 ≤ p.2.1) && decide (p.1.2.1 - p.1.1 ≤ p.2.2.2)) ||
      (decide (p.2.1 ≤ p.1.1) && decide (p.2.2.1 - p.2.1 ≤ p.1.2.2))) =
      (fun p : Interval × Interval => canMerge p.1 p.2) := by
    funext ⟨⟨a1, b1, L1⟩, ⟨a2, b2, L2⟩⟩
    unfold canMerge
    by_cases h1 : a1 ≤ a2 <;> by_cases h2 : b1 - a1 ≤ L2 <;> by_cases h3 : a2 ≤ a1 <;> by_cases h4 : b2 - a2 ≤ L1 <;> simp [h1, h2, h3, h4]
  exact heq ▸ h1

private def fmStep (ctx : ℕ × (ℕ × Interval)) (st : ℕ × (Bool × ℕ)) (I : Interval) : ℕ × (Bool × ℕ) :=
  if st.2.1 then (st.1 + 1, st.2)
  else if !decide (st.1 = ctx.2.1) && decide (I.2.1 + I.2.2 = ctx.1) && canMerge ctx.2.2 I then
    (st.1 + 1, (true, st.1))
  else
    (st.1 + 1, st.2)

private def findMergeIdxPoly (p : (ℕ × (ℕ × Interval)) × List Interval) : Bool × ℕ :=
  (p.2.foldl (fmStep p.1) (0, (false, 0))).2

private lemma foldl_fmStep_found (ctx : ℕ × (ℕ × Interval)) (l : List Interval) (idx m : ℕ) :
    (l.foldl (fmStep ctx) (idx, (true, m))).2 = (true, m) := by
  induction l generalizing idx with
  | nil => rfl
  | cons I t ih => simp only [List.foldl_cons, fmStep, ↓reduceIte]; exact ih (idx + 1)

private lemma foldl_fmStep_eq (R cIdx : ℕ) (Ic : Interval) (idx : ℕ) (l : List Interval) :
    (l.foldl (fmStep (R, (cIdx, Ic))) (idx, (false, 0))).2 =
      match findMergeIdxAux R cIdx Ic idx l with
      | none => (false, 0)
      | some m => (true, m) := by
  induction l generalizing idx with
  | nil => rfl
  | cons I t ih =>
    simp only [List.foldl_cons, fmStep, Bool.false_eq_true, ↓reduceIte, findMergeIdxAux]
    by_cases h : idx ≠ cIdx ∧ I.2.1 + I.2.2 = R ∧ canMerge Ic I = true
    · have ht : (!decide (idx = cIdx) && decide (I.2.1 + I.2.2 = R) && canMerge Ic I) = true := by
        simp [h.1, h.2.1, h.2.2]
      rw [if_pos ht, if_pos h, foldl_fmStep_found]
    · have hf : (!decide (idx = cIdx) && decide (I.2.1 + I.2.2 = R) && canMerge Ic I) = false := by
        cases h1 : decide (idx = cIdx) <;> cases h2 : decide (I.2.1 + I.2.2 = R) <;> cases h3 : canMerge Ic I <;> simp_all
      rw [if_neg (by simp [hf]), if_neg h]
      exact ih (idx + 1)

private lemma findMergeIdxPoly_eq (R cIdx : ℕ) (Ic : Interval) (eqs : List Interval) :
    findMergeIdxPoly ((R, (cIdx, Ic)), eqs) =
      match findMergeIdxAux R cIdx Ic 0 eqs with
      | none => (false, 0)
      | some m => (true, m) :=
  foldl_fmStep_eq R cIdx Ic 0 eqs

private lemma isPolyTime_findMergeIdxPoly : IsPolyTime findMergeIdxPoly := by
  let C := ℕ × (ℕ × Interval)
  let S := ℕ × (Bool × ℕ)
  have hCtx : IsPolyTime (fun q : (C × S) × Interval => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hR := isPolyTime_comp hCtx isPolyTime_fst
  have hCIdx := isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_snd) isPolyTime_fst
  have hIc := isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_snd) isPolyTime_snd
  have hSt : IsPolyTime (fun q : (C × S) × Interval => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hIdx := isPolyTime_comp hSt isPolyTime_fst
  have hRes := isPolyTime_comp hSt isPolyTime_snd
  have hFound := isPolyTime_comp hRes isPolyTime_fst
  have hIB : IsPolyTime (fun q : (C × S) × Interval => q.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have hIL : IsPolyTime (fun q : (C × S) × Interval => q.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  have hCond := combineP
    (combineP (isPolyTime_comp (combineP hIdx hCIdx isPolyTime_eqNat) isPolyTime_not)
      (combineP (combineP hIB hIL isPolyTime_addNat) hR isPolyTime_eqNat) isPolyTime_and)
    (combineP hIc isPolyTime_snd isPolyTime_canMerge) isPolyTime_and
  have hStep : IsPolyTime (fun q : (C × S) × Interval => fmStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite hFound
      (isPolyTime_pair (combineP hIdx (isPolyTime_const (1 : ℕ)) isPolyTime_addNat) hRes)
      (isPolyTime_ite hCond
        (isPolyTime_pair (combineP hIdx (isPolyTime_const (1 : ℕ)) isPolyTime_addNat)
          (isPolyTime_pair (isPolyTime_const true) hIdx))
        (isPolyTime_pair (combineP hIdx (isPolyTime_const (1 : ℕ)) isPolyTime_addNat) hRes))
  have hFold : IsPolyTime (fun p : C × List Interval => p.2.foldl (fmStep p.1) (0, (false, 0))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), (false, (0 : ℕ)))) hStep
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) ?_
    intro ctx done rem
    set N := (bitEncode (ctx, done ++ rem)).length
    have hinv : ∀ (l : List Interval) (st : S),
        st.2.2 ≤ st.1 →
        (l.foldl (fmStep ctx) st).1 = st.1 + l.length ∧
        (l.foldl (fmStep ctx) st).2.2 ≤ (l.foldl (fmStep ctx) st).1 := by
      intro l
      induction l with
      | nil => intro st h; exact ⟨by simp, h⟩
      | cons I t ihl =>
        intro st h
        simp only [List.foldl_cons, List.length_cons]
        have hs1 : (fmStep ctx st I).1 = st.1 + 1 ∧ (fmStep ctx st I).2.2 ≤ (fmStep ctx st I).1 := by
          unfold fmStep; split_ifs <;> simp <;> omega
        have hs2 := ihl (fmStep ctx st I) hs1.2
        exact ⟨by omega, hs2.2⟩
    have hi := hinv done (0, (false, 0)) le_rfl
    have hdoneL : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 := bitEncode_snd_le ctx (done ++ rem)
      omega
    rcases hst : done.foldl (fmStep ctx) (0, (false, 0)) with ⟨idx, fnd, mIdx⟩
    rw [hst] at hi; dsimp only at hi
    have hidxB : (bitEncode idx).length ≤ N :=
      bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
    have hmB : (bitEncode mIdx).length ≤ N :=
      bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_bool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  unfold findMergeIdxPoly
  exact isPolyTime_comp hFold isPolyTime_snd

private lemma isPolyTime_mergePair :
    IsPolyTime (fun p : ℕ × (Interval × Interval) => mergePair p.1 p.2.1 p.2.2) := by
  have hR : IsPolyTime (fun p : ℕ × (Interval × Interval) => p.1) := isPolyTime_fst
  have hI1 : IsPolyTime (fun p : ℕ × (Interval × Interval) => p.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hI2 : IsPolyTime (fun p : ℕ × (Interval × Interval) => p.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have ha1 := isPolyTime_comp hI1 isPolyTime_fst
  have hb1 := isPolyTime_comp (isPolyTime_comp hI1 isPolyTime_snd) isPolyTime_fst
  have ha2 := isPolyTime_comp hI2 isPolyTime_fst
  have hb2 := isPolyTime_comp (isPolyTime_comp hI2 isPolyTime_snd) isPolyTime_fst
  have ham := combineP ha1 ha2 isPolyTime_minNat
  have hg := combineP (combineP hb1 ha1 isPolyTime_subNat) (combineP hb2 ha2 isPolyTime_subNat) isPolyTime_gcdNat
  have hamg := combineP ham hg isPolyTime_addNat
  have h1 := isPolyTime_pair ham (isPolyTime_pair hamg (combineP hR hamg isPolyTime_subNat))
  have heq : (fun p : ℕ × (Interval × Interval) =>
      (min p.2.1.1 p.2.2.1, (min p.2.1.1 p.2.2.1 + Nat.gcd (p.2.1.2.1 - p.2.1.1) (p.2.2.2.1 - p.2.2.1),
        p.1 - (min p.2.1.1 p.2.2.1 + Nat.gcd (p.2.1.2.1 - p.2.1.1) (p.2.2.2.1 - p.2.2.1))))) =
      (fun p : ℕ × (Interval × Interval) => mergePair p.1 p.2.1 p.2.2) := by
    funext ⟨R, ⟨a1, b1, L1⟩, ⟨a2, b2, L2⟩⟩; rfl
  exact heq ▸ h1

private lemma filterMap_eq_flatMap {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap (fun x => match f x with | none => [] | some y => [y]) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.filterMap_cons, List.flatMap_cons, ih]
    cases f x <;> simp

private lemma filter_eq_flatMap {α : Type} (p : α → Bool) (l : List α) :
    l.filter p = l.flatMap (fun x => if p x then [x] else []) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.filter_cons, List.flatMap_cons, ih]
    cases p x <;> simp

private lemma isPolyTime_removeTwo :
    IsPolyTime (fun p : (ℕ × ℕ) × List Interval => removeTwo p.1.1 p.1.2 p.2) := by
  have hElem : IsPolyTime (fun q : ((ℕ × ℕ) × List Interval) × (Interval × ℕ) =>
      if decide (q.2.2 = q.1.1.1) || decide (q.2.2 = q.1.1.2) then ([] : List Interval) else [q.2.1]) :=
    isPolyTime_ite
      (combineP
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_eqNat)
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_eqNat)
        isPolyTime_or)
      (isPolyTime_const ([] : List Interval))
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_singleton)
  have hFM := isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_snd isPolyTime_zipIdx) hElem
  have heq : (fun p : (ℕ × ℕ) × List Interval =>
      p.2.zipIdx.flatMap (fun q => if decide (q.2 = p.1.1) || decide (q.2 = p.1.2) then [] else [q.1])) =
      (fun p : (ℕ × ℕ) × List Interval => removeTwo p.1.1 p.1.2 p.2) := by
    funext ⟨⟨i1, i2⟩, l⟩
    unfold removeTwo
    rw [filterMap_eq_flatMap]
    congr 1; funext ⟨I, idx⟩
    by_cases h1 : idx = i1 <;> by_cases h2 : idx = i2 <;> simp [h1, h2]
  exact heq ▸ hFM

private lemma isPolyTime_transferPt :
    IsPolyTime (fun p : (ℕ × ℕ) × Point => transferPt p.1.1 p.1.2 p.2) := by
  have ha : IsPolyTime (fun p : (ℕ × ℕ) × Point => p.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hb : IsPolyTime (fun p : (ℕ × ℕ) × Point => p.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hq : IsPolyTime (fun p : (ℕ × ℕ) × Point => p.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hc : IsPolyTime (fun p : (ℕ × ℕ) × Point => p.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have h1 := isPolyTime_ite (combineP hb hq isPolyTime_leNat)
    (isPolyTime_pair
      (combineP ha (combineP (combineP hq ha isPolyTime_subNat) (combineP hb ha isPolyTime_subNat) isPolyTime_modNat) isPolyTime_addNat)
      hc)
    (isPolyTime_pair hq hc)
  have heq : (fun p : (ℕ × ℕ) × Point =>
      if decide (p.1.2 ≤ p.2.1) then (p.1.1 + (p.2.1 - p.1.1) % (p.1.2 - p.1.1), p.2.2) else (p.2.1, p.2.2)) =
      (fun p : (ℕ × ℕ) × Point => transferPt p.1.1 p.1.2 p.2) := by
    funext ⟨⟨as_, bs_⟩, ⟨q, c⟩⟩; unfold transferPt; by_cases h : bs_ ≤ q <;> simp [h]
  exact heq ▸ h1

private def transferIntList (p : (ℕ × ℕ) × Interval) : List Interval :=
  let as_ := p.1.1
  let bs_ := p.1.2
  let a := p.2.1
  let b := p.2.2.1
  let L := p.2.2.2
  let ps := bs_ - as_
  let bp := as_ + (b - as_) % ps
  let ap := if decide (bs_ ≤ a) then as_ + (a - as_) % ps else a
  if decide (ap = bp) then []
  else if decide (ap < bp) then [(ap, (bp, L))]
  else [(bp, (ap, L))]

private lemma transferIntList_eq (as_ bs_ : ℕ) (J : Interval) :
    transferIntList ((as_, bs_), J) =
      match transferInt as_ bs_ J with
      | none => []
      | some I => [I] := by
  rcases J with ⟨a, b, L⟩
  unfold transferIntList transferInt
  dsimp only
  set ps := bs_ - as_
  set bp := as_ + (b - as_) % ps
  set ap := if bs_ ≤ a then as_ + (a - as_) % ps else a
  have hap : (if decide (bs_ ≤ a) = true then as_ + (a - as_) % ps else a) = ap := by
    dsimp only [ap]; by_cases h : bs_ ≤ a
    · rw [if_pos (decide_eq_true h), if_pos h]
    · rw [if_neg (by simp [h]), if_neg h]
  rw [hap]
  by_cases heq : ap = bp
  · rw [if_pos (decide_eq_true heq), if_pos heq]
  · rw [if_neg (by simp [heq]), if_neg heq]
    by_cases hlt : ap < bp
    · rw [if_pos (decide_eq_true hlt), if_pos hlt]
    · rw [if_neg (by simp [hlt]), if_neg hlt]

private lemma isPolyTime_transferIntList : IsPolyTime transferIntList := by
  have has_ : IsPolyTime (fun p : (ℕ × ℕ) × Interval => p.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hbs_ : IsPolyTime (fun p : (ℕ × ℕ) × Interval => p.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have ha : IsPolyTime (fun p : (ℕ × ℕ) × Interval => p.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hb : IsPolyTime (fun p : (ℕ × ℕ) × Interval => p.2.2.1) := isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have hL : IsPolyTime (fun p : (ℕ × ℕ) × Interval => p.2.2.2) := isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  have hps := combineP hbs_ has_ isPolyTime_subNat
  have hbp := combineP has_ (combineP (combineP hb has_ isPolyTime_subNat) hps isPolyTime_modNat) isPolyTime_addNat
  have hap := isPolyTime_ite (combineP hbs_ ha isPolyTime_leNat)
    (combineP has_ (combineP (combineP ha has_ isPolyTime_subNat) hps isPolyTime_modNat) isPolyTime_addNat)
    ha
  unfold transferIntList
  exact isPolyTime_ite (combineP hap hbp isPolyTime_eqNat)
    (isPolyTime_const ([] : List Interval))
    (isPolyTime_ite (combineP hap hbp isPolyTime_ltNat)
      (isPolyTime_comp (isPolyTime_pair hap (isPolyTime_pair hbp hL)) isPolyTime_singleton)
      (isPolyTime_comp (isPolyTime_pair hbp (isPolyTime_pair hap hL)) isPolyTime_singleton))

private def isEqsWF (eqs : List Interval) : Bool :=
  eqs.foldl (fun acc I => acc && decide (I.1 < I.2.1) && decide (0 < I.2.2)) true

private lemma isEqsWF_iff (eqs : List Interval) : isEqsWF eqs = true ↔ EqsWF eqs := by
  have haux : ∀ (l : List Interval) (init : Bool),
      l.foldl (fun acc I => acc && decide (I.1 < I.2.1) && decide (0 < I.2.2)) init = true ↔
      (init = true ∧ ∀ I ∈ l, I.1 < I.2.1 ∧ 0 < I.2.2) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons I t ih =>
      intro init
      simp only [List.foldl_cons, ih, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ⟨⟨⟨hi, h1⟩, h2⟩, ht⟩
        refine ⟨hi, fun J hJ => ?_⟩
        rcases hJ with rfl | hJ'
        · exact ⟨h1, h2⟩
        · exact ht J hJ'
      · rintro ⟨hi, hall⟩
        exact ⟨⟨⟨hi, (hall I (Or.inl rfl)).1⟩, (hall I (Or.inl rfl)).2⟩, fun J hJ => hall J (Or.inr hJ)⟩
  unfold isEqsWF EqsWF
  simpa using haux eqs true

private lemma isPolyTime_isEqsWF : IsPolyTime isEqsWF := by
  have hStep : IsPolyTime (fun q : (Bool × Bool) × Interval =>
      q.1.2 && decide (q.2.1 < q.2.2.1) && decide (0 < q.2.2.2)) :=
    combineP
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst) isPolyTime_ltNat)
        isPolyTime_and)
      (combineP (isPolyTime_const (0 : ℕ))
        (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd) isPolyTime_ltNat)
      isPolyTime_and
  have hFold : IsPolyTime (fun p : Bool × List Interval =>
      p.2.foldl (fun acc I => acc && decide (I.1 < I.2.1) && decide (0 < I.2.2)) true) := by
    refine isPolyTime_foldlCtx (isPolyTime_const true) hStep (Polynomial.C 1) ?_
    intro _ _ _; simp [bitEncode_bool_len]
  unfold isEqsWF
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

private abbrev RipsState := Bool × (Bool × (List Interval × List Point))

private def ripsStepSafe (st : RipsState) : RipsState :=
  if st.1 then st
  else if !isEqsWF st.2.2.1 then (true, (false, ([], [])))
  else
    let eqs := st.2.2.1
    let pts := st.2.2.2
    if eqs.isEmpty then (true, (!hasConflict pts, ([], [])))
    else
      let R := maxEnd eqs
      let hiPts := pts.flatMap (fun p => if decide (R ≤ p.1) then [p] else [])
      if hasConflict hiPts then (true, (false, ([], [])))
      else
        let loPts := pts.flatMap (fun p => if decide (p.1 < R) then [p] else [])
        let cIdx := findCarrierIdx R eqs
        let Ic := eqs[cIdx]?.getD (0, (0, 0))
        let fm := findMergeIdxPoly ((R, (cIdx, Ic)), eqs)
        if fm.1 then
          let Im := eqs[fm.2]?.getD (0, (0, 0))
          let eqs' := [mergePair R Ic Im] ++ removeTwo cIdx fm.2 eqs
          (false, (false, (eqs', loPts)))
        else
          let as_ := Ic.1
          let bs_ := Ic.2.1
          let pts' := loPts.map (fun p => transferPt as_ bs_ p)
          let eqsMoved := eqs.zipIdx.flatMap (fun q =>
            if decide (q.2 = cIdx) then []
            else if decide (q.1.2.1 + q.1.2.2 = R) then transferIntList ((as_, bs_), q.1)
            else [q.1])
          let rOther := max bs_ (maxEnd eqsMoved)
          let eqs' := eqs.zipIdx.flatMap (fun q =>
            if decide (q.2 = cIdx) then
              if decide (bs_ < rOther) then [(as_, (bs_, rOther - bs_))] else []
            else if decide (q.1.2.1 + q.1.2.2 = R) then transferIntList ((as_, bs_), q.1)
            else [q.1])
          (false, (false, (eqs', pts')))

private lemma ripsStepSafe_eq_of_wf (eqs : List Interval) (pts : List Point) (hwf : EqsWF eqs) :
    ripsStepSafe (false, (false, (eqs, pts))) =
      match ripsStep eqs pts with
      | .inl res => (true, (res, ([], [])))
      | .inr (eqs', pts') => (false, (false, (eqs', pts'))) := by
  have hwfB : isEqsWF eqs = true := (isEqsWF_iff eqs).mpr hwf
  unfold ripsStepSafe ripsStep
  simp only [Bool.false_eq_true, ↓reduceIte, hwfB, Bool.not_true]
  by_cases hempty : eqs.isEmpty
  · simp [hempty]
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    set R := maxEnd eqs
    have hhi : pts.flatMap (fun p => if decide (R ≤ p.1) then [p] else []) =
        pts.filter (fun p => decide (R ≤ p.1)) := (filter_eq_flatMap _ pts).symm
    have hlo : pts.flatMap (fun p => if decide (p.1 < R) then [p] else []) =
        pts.filter (fun p => decide (p.1 < R)) := (filter_eq_flatMap _ pts).symm
    rw [hhi, hlo]
    by_cases hconf : hasConflict (pts.filter (fun p => decide (R ≤ p.1))) = true
    · simp [hconf]
    · rw [if_neg hconf, if_neg hconf]
      set cIdx := findCarrierIdx R eqs
      have hgetC : eqs[cIdx]?.getD (0, (0, 0)) = eqs.getD cIdx (0, 0, 0) := by
        rw [List.getD_eq_getElem?_getD]
      rw [hgetC, findMergeIdxPoly_eq]
      cases hfm : findMergeIdxAux R cIdx (eqs.getD cIdx (0, 0, 0)) 0 eqs with
      | some mIdx =>
        dsimp only
        have hgetM : eqs[mIdx]?.getD (0, (0, 0)) = eqs.getD mIdx (0, 0, 0) := by
          rw [List.getD_eq_getElem?_getD]
        rw [if_pos rfl, hgetM, List.singleton_append]
      | none =>
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        set Ic := eqs.getD cIdx (0, 0, 0)
        rcases hIc : Ic with ⟨as_, bs_, Ls⟩
        have hfm1 : eqs.zipIdx.flatMap (fun q =>
            if decide (q.2 = cIdx) then []
            else if decide (q.1.2.1 + q.1.2.2 = R) then transferIntList ((as_, bs_), q.1)
            else [q.1]) =
          eqs.zipIdx.filterMap (fun (I, idx) =>
            if idx = cIdx then none
            else if I.2.1 + I.2.2 = R then transferInt as_ bs_ I
            else some I) := by
          rw [filterMap_eq_flatMap]
          congr 1; funext ⟨I, idx⟩
          by_cases h1 : idx = cIdx
          · simp [h1]
          · by_cases h2 : I.2.1 + I.2.2 = R
            · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, transferIntList_eq]
              cases transferInt as_ bs_ I <;> rfl
            · simp [h1, h2]
        have hfm2 : ∀ rOther : ℕ, eqs.zipIdx.flatMap (fun q =>
            if decide (q.2 = cIdx) then
              if decide (bs_ < rOther) then [(as_, (bs_, rOther - bs_))] else []
            else if decide (q.1.2.1 + q.1.2.2 = R) then transferIntList ((as_, bs_), q.1)
            else [q.1]) =
          eqs.zipIdx.filterMap (fun (I, idx) =>
            if idx = cIdx then
              if bs_ < rOther then some (as_, bs_, rOther - bs_) else none
            else if I.2.1 + I.2.2 = R then transferInt as_ bs_ I
            else some I) := by
          intro rOther
          rw [filterMap_eq_flatMap]
          congr 1; funext ⟨I, idx⟩
          by_cases h1 : idx = cIdx
          · by_cases h3 : bs_ < rOther <;> simp [h1, h3]
          · by_cases h2 : I.2.1 + I.2.2 = R
            · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, transferIntList_eq]
              cases transferInt as_ bs_ I <;> rfl
            · simp [h1, h2]
        rw [hfm1, hfm2]

private lemma isPolyTime_ripsStepSafe : IsPolyTime ripsStepSafe := by
  have hDone : IsPolyTime (fun st : RipsState => st.1) := isPolyTime_fst
  have hEqs : IsPolyTime (fun st : RipsState => st.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have hPts : IsPolyTime (fun st : RipsState => st.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  have hR : IsPolyTime (fun st : RipsState => maxEnd st.2.2.1) :=
    isPolyTime_comp hEqs isPolyTime_maxEnd
  have hHiPts : IsPolyTime (fun st : RipsState =>
      st.2.2.2.flatMap (fun p => if decide (maxEnd st.2.2.1 ≤ p.1) then [p] else [])) :=
    isPolyTime_flatMapCtx hPts
      (isPolyTime_ite
        (combineP (isPolyTime_comp isPolyTime_fst hR) (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_leNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_const ([] : List Point)))
  have hLoPts : IsPolyTime (fun st : RipsState =>
      st.2.2.2.flatMap (fun p => if decide (p.1 < maxEnd st.2.2.1) then [p] else [])) :=
    isPolyTime_flatMapCtx hPts
      (isPolyTime_ite
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_comp isPolyTime_fst hR) isPolyTime_ltNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_const ([] : List Point)))
  have hCIdx : IsPolyTime (fun st : RipsState => findCarrierIdx (maxEnd st.2.2.1) st.2.2.1) :=
    combineP (op := fun p : ℕ × List Interval => findCarrierIdx p.1 p.2) hR hEqs isPolyTime_findCarrierIdx
  have hIc : IsPolyTime (fun st : RipsState => st.2.2.1[findCarrierIdx (maxEnd st.2.2.1) st.2.2.1]?.getD (0, (0, 0))) :=
    combineP hEqs hCIdx (isPolyTime_listGetD ((0 : ℕ), ((0 : ℕ), (0 : ℕ))))
  have hFm : IsPolyTime (fun st : RipsState =>
      findMergeIdxPoly ((maxEnd st.2.2.1, (findCarrierIdx (maxEnd st.2.2.1) st.2.2.1,
        st.2.2.1[findCarrierIdx (maxEnd st.2.2.1) st.2.2.1]?.getD (0, (0, 0)))), st.2.2.1)) :=
    combineP (isPolyTime_pair hR (isPolyTime_pair hCIdx hIc)) hEqs isPolyTime_findMergeIdxPoly
  have hIm : IsPolyTime (fun st : RipsState =>
      st.2.2.1[(findMergeIdxPoly ((maxEnd st.2.2.1, (findCarrierIdx (maxEnd st.2.2.1) st.2.2.1,
        st.2.2.1[findCarrierIdx (maxEnd st.2.2.1) st.2.2.1]?.getD (0, (0, 0)))), st.2.2.1)).2]?.getD (0, (0, 0))) :=
    combineP hEqs (isPolyTime_comp hFm isPolyTime_snd) (isPolyTime_listGetD ((0 : ℕ), ((0 : ℕ), (0 : ℕ))))
  have hMergeBranch : IsPolyTime (fun st : RipsState =>
      let eqs := st.2.2.1
      let pts := st.2.2.2
      let R := maxEnd eqs
      let loPts := pts.flatMap (fun p => if decide (p.1 < R) then [p] else [])
      let cIdx := findCarrierIdx R eqs
      let Ic := eqs[cIdx]?.getD (0, (0, 0))
      let fm := findMergeIdxPoly ((R, (cIdx, Ic)), eqs)
      let Im := eqs[fm.2]?.getD (0, (0, 0))
      (false, (false, ([mergePair R Ic Im] ++ removeTwo cIdx fm.2 eqs, loPts)))) :=
    isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const false)
        (isPolyTime_pair
          (combineP
            (isPolyTime_comp (combineP hR (isPolyTime_pair hIc hIm) isPolyTime_mergePair) isPolyTime_singleton)
            (combineP (isPolyTime_pair hCIdx (isPolyTime_comp hFm isPolyTime_snd)) hEqs isPolyTime_removeTwo)
            isPolyTime_append)
          hLoPts))
  have hAs := isPolyTime_comp hIc isPolyTime_fst
  have hBs := isPolyTime_comp (isPolyTime_comp hIc isPolyTime_snd) isPolyTime_fst
  have hPts' : IsPolyTime (fun st : RipsState =>
      let eqs := st.2.2.1
      let pts := st.2.2.2
      let R := maxEnd eqs
      let loPts := pts.flatMap (fun p => if decide (p.1 < R) then [p] else [])
      let Ic := eqs[findCarrierIdx R eqs]?.getD (0, (0, 0))
      loPts.map (fun p => transferPt Ic.1 Ic.2.1 p)) :=
    isPolyTime_mapCtx hLoPts
      (combineP (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hAs) (isPolyTime_comp isPolyTime_fst hBs))
        isPolyTime_snd isPolyTime_transferPt)
  have hEqsMoved : IsPolyTime (fun st : RipsState =>
      let eqs := st.2.2.1
      let R := maxEnd eqs
      let cIdx := findCarrierIdx R eqs
      let Ic := eqs[cIdx]?.getD (0, (0, 0))
      eqs.zipIdx.flatMap (fun q =>
        if decide (q.2 = cIdx) then []
        else if decide (q.1.2.1 + q.1.2.2 = R) then transferIntList ((Ic.1, Ic.2.1), q.1)
        else [q.1])) :=
    isPolyTime_flatMapCtx (isPolyTime_comp hEqs isPolyTime_zipIdx)
      (isPolyTime_ite
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd) (isPolyTime_comp isPolyTime_fst hCIdx) isPolyTime_eqNat)
        (isPolyTime_const ([] : List Interval))
        (isPolyTime_ite
          (combineP
            (combineP
              (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_snd) isPolyTime_fst)
              (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_snd) isPolyTime_snd)
              isPolyTime_addNat)
            (isPolyTime_comp isPolyTime_fst hR) isPolyTime_eqNat)
          (combineP (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hAs) (isPolyTime_comp isPolyTime_fst hBs))
            (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_transferIntList)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_singleton)))
  have hROther := combineP hBs (isPolyTime_comp hEqsMoved isPolyTime_maxEnd) isPolyTime_maxNat
  have hEqs' : IsPolyTime (fun st : RipsState =>
      let eqs := st.2.2.1
      let R := maxEnd eqs
      let cIdx := findCarrierIdx R eqs
      let Ic := eqs[cIdx]?.getD (0, (0, 0))
      let eqsMoved := eqs.zipIdx.flatMap (fun q =>
        if decide (q.2 = cIdx) then []
        else if decide (q.1.2.1 + q.1.2.2 = R) then transferIntList ((Ic.1, Ic.2.1), q.1)
        else [q.1])
      let rOther := max Ic.2.1 (maxEnd eqsMoved)
      eqs.zipIdx.flatMap (fun q =>
        if decide (q.2 = cIdx) then
          if decide (Ic.2.1 < rOther) then [(Ic.1, (Ic.2.1, rOther - Ic.2.1))] else []
        else if decide (q.1.2.1 + q.1.2.2 = R) then transferIntList ((Ic.1, Ic.2.1), q.1)
        else [q.1])) :=
    isPolyTime_flatMapCtx (isPolyTime_comp hEqs isPolyTime_zipIdx)
      (isPolyTime_ite
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd) (isPolyTime_comp isPolyTime_fst hCIdx) isPolyTime_eqNat)
        (isPolyTime_ite
          (combineP (isPolyTime_comp isPolyTime_fst hBs) (isPolyTime_comp isPolyTime_fst hROther) isPolyTime_ltNat)
          (isPolyTime_comp
            (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hAs)
              (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hBs)
                (combineP (isPolyTime_comp isPolyTime_fst hROther) (isPolyTime_comp isPolyTime_fst hBs) isPolyTime_subNat)))
            isPolyTime_singleton)
          (isPolyTime_const ([] : List Interval)))
        (isPolyTime_ite
          (combineP
            (combineP
              (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_snd) isPolyTime_fst)
              (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_snd) isPolyTime_snd)
              isPolyTime_addNat)
            (isPolyTime_comp isPolyTime_fst hR) isPolyTime_eqNat)
          (combineP (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hAs) (isPolyTime_comp isPolyTime_fst hBs))
            (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_transferIntList)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_singleton)))
  have hTransferBranch := isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair hEqs' hPts'))
  unfold ripsStepSafe
  exact isPolyTime_ite hDone isPolyTime_id
    (isPolyTime_ite (isPolyTime_comp (isPolyTime_comp hEqs isPolyTime_isEqsWF) isPolyTime_not)
      (isPolyTime_const (true, (false, (([] : List Interval), ([] : List Point)))))
      (isPolyTime_ite (isPolyTime_comp hEqs isPolyTime_isEmpty)
        (isPolyTime_pair (isPolyTime_const true)
          (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp hPts isPolyTime_hasConflict) isPolyTime_not)
            (isPolyTime_const (([] : List Interval), ([] : List Point)))))
        (isPolyTime_ite (isPolyTime_comp hHiPts isPolyTime_hasConflict)
          (isPolyTime_const (true, (false, (([] : List Interval), ([] : List Point)))))
          (isPolyTime_ite (isPolyTime_comp hFm isPolyTime_fst) hMergeBranch hTransferBranch))))

private lemma ripsStepSafe_inv (st : RipsState) (D : ℕ)
    (hDe : ∀ I ∈ st.2.2.1, I.1 ≤ D ∧ I.2.1 + I.2.2 ≤ D)
    (hDp : ∀ p ∈ st.2.2.2, p.1 < D) :
    let st' := ripsStepSafe st
    st'.2.2.1.length ≤ st.2.2.1.length ∧
    st'.2.2.2.length ≤ st.2.2.2.length ∧
    (∀ I ∈ st'.2.2.1, I.1 ≤ D ∧ I.2.1 + I.2.2 ≤ D) ∧
    (∀ p ∈ st'.2.2.2, p.1 < D) := by
  rcases st with ⟨done, res, eqs, pts⟩
  cases done with
  | true =>
    have : ripsStepSafe (true, (res, (eqs, pts))) = (true, (res, (eqs, pts))) := rfl
    rw [this]; exact ⟨le_rfl, le_rfl, hDe, hDp⟩
  | false =>
    by_cases hwf : isEqsWF eqs = true
    · have hwfP : EqsWF eqs := (isEqsWF_iff eqs).mp hwf
      have heqS : ripsStepSafe (false, (res, (eqs, pts))) = ripsStepSafe (false, (false, (eqs, pts))) := by
        unfold ripsStepSafe; rfl
      rw [heqS, ripsStepSafe_eq_of_wf eqs pts hwfP]
      have hspec := ripsStep_spec hwfP (fun I hI => (hDe I hI).2) hDp
      cases hst : ripsStep eqs pts with
      | inl r => simp
      | inr pr =>
        rcases pr with ⟨eqs', pts'⟩
        rw [hst] at hspec
        obtain ⟨hwf', hleE, hleP, hDe', hDp', _⟩ := hspec
        exact ⟨hleE, hleP, fun I hI => ⟨by have := (hwf' I hI).1; have := hDe' I hI; omega, hDe' I hI⟩, hDp'⟩
    · have hwfF : isEqsWF eqs = false := Bool.eq_false_iff.mpr hwf
      have : ripsStepSafe (false, (res, (eqs, pts))) = (true, (false, ([], []))) := by
        unfold ripsStepSafe; simp [hwfF]
      rw [this]; simp

private lemma ripsStepSafe_iterate_inv (t : ℕ) (st : RipsState) (D : ℕ)
    (hDe : ∀ I ∈ st.2.2.1, I.1 ≤ D ∧ I.2.1 + I.2.2 ≤ D)
    (hDp : ∀ p ∈ st.2.2.2, p.1 < D) :
    let st' := ripsStepSafe^[t] st
    st'.2.2.1.length ≤ st.2.2.1.length ∧
    st'.2.2.2.length ≤ st.2.2.2.length ∧
    (∀ I ∈ st'.2.2.1, I.1 ≤ D ∧ I.2.1 + I.2.2 ≤ D) ∧
    (∀ p ∈ st'.2.2.2, p.1 < D) := by
  induction t generalizing st with
  | zero => exact ⟨le_rfl, le_rfl, hDe, hDp⟩
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    have h1 := ripsStepSafe_inv st D hDe hDp
    have h2 := ih (ripsStepSafe st) h1.2.2.1 h1.2.2.2
    exact ⟨le_trans h2.1 h1.1, le_trans h2.2.1 h1.2.1, h2.2.2.1, h2.2.2.2⟩

private lemma ripsStepSafe_iterate_bitLen (t : ℕ) (st : RipsState) (N : ℕ)
    (hN : (bitEncode st).length ≤ N) :
    (bitEncode (ripsStepSafe^[t] st)).length ≤ 30 * N * N + 60 * N + 60 := by
  have heqsN : (bitEncode st.2.2.1).length ≤ N :=
    le_trans (bitEncode_fst_le st.2.2.1 st.2.2.2)
      (le_trans (bitEncode_snd_le st.2.1 st.2.2) (le_trans (bitEncode_snd_le st.1 st.2) hN))
  have hptsN : (bitEncode st.2.2.2).length ≤ N :=
    le_trans (bitEncode_snd_le st.2.2.1 st.2.2.2)
      (le_trans (bitEncode_snd_le st.2.1 st.2.2) (le_trans (bitEncode_snd_le st.1 st.2) hN))
  have hDe : ∀ I ∈ st.2.2.1, I.1 ≤ 2 ^ (N + 1) ∧ I.2.1 + I.2.2 ≤ 2 ^ (N + 1) := by
    intro I hI
    have h1 := elem_bitEncode_le_list_bitEncode hI
    have ha : (bitEncode I.1).length ≤ N := le_trans (bitEncode_fst_le I.1 I.2) (le_trans h1 heqsN)
    have hb : (bitEncode I.2.1).length ≤ N :=
      le_trans (bitEncode_fst_le I.2.1 I.2.2) (le_trans (bitEncode_snd_le I.1 I.2) (le_trans h1 heqsN))
    have hl : (bitEncode I.2.2).length ≤ N :=
      le_trans (bitEncode_snd_le I.2.1 I.2.2) (le_trans (bitEncode_snd_le I.1 I.2) (le_trans h1 heqsN))
    have halt : I.1 < 2 ^ N := lt_of_lt_of_le (by rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat I.1)) (Nat.pow_le_pow_right (by omega) ha)
    have hblt : I.2.1 < 2 ^ N := lt_of_lt_of_le (by rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat I.2.1)) (Nat.pow_le_pow_right (by omega) hb)
    have hllt : I.2.2 < 2 ^ N := lt_of_lt_of_le (by rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat I.2.2)) (Nat.pow_le_pow_right (by omega) hl)
    rw [pow_succ]; omega
  have hDp : ∀ p ∈ st.2.2.2, p.1 < 2 ^ (N + 1) := by
    intro p hp
    have h1 := elem_bitEncode_le_list_bitEncode hp
    have hq : (bitEncode p.1).length ≤ N := le_trans (bitEncode_fst_le p.1 p.2) (le_trans h1 hptsN)
    have hqlt : p.1 < 2 ^ N := lt_of_lt_of_le (by rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat p.1)) (Nat.pow_le_pow_right (by omega) hq)
    rw [pow_succ]; omega
  have hinv := ripsStepSafe_iterate_inv t st (2 ^ (N + 1)) hDe hDp
  have heL : st.2.2.1.length ≤ N := le_trans (list_length_le_bitEncode_length st.2.2.1) heqsN
  have hpL : st.2.2.2.length ≤ N := le_trans (list_length_le_bitEncode_length st.2.2.2) hptsN
  have hlt2 : ∀ x, x ≤ 2 ^ (N + 1) → (bitEncode x).length ≤ N + 2 := fun x hx =>
    bitEncode_nat_le_of_lt_two_pow (by rw [pow_succ]; have : 0 < 2 ^ (N + 1) := pow_pos (by omega) _; omega)
  rcases hst' : ripsStepSafe^[t] st with ⟨d', r', eqs', pts'⟩
  rw [hst'] at hinv; dsimp only at hinv
  have heqs'B : (bitEncode eqs').length ≤ N * (2 * (5 * N + 12) + 1) := by
    have h1 := bitEncode_list_len_le eqs' (5 * N + 12) (fun I hI => by
      rcases I with ⟨a, b, L⟩
      obtain ⟨i1, i2⟩ := hinv.2.2.1 (a, b, L) hI
      dsimp only at i1 i2
      have h1' := hlt2 a i1; have h2' := hlt2 b (by omega); have h3' := hlt2 L (by omega)
      rw [bitEncode_pair_len, bitEncode_pair_len]; omega)
    exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
  have hpts'B : (bitEncode pts').length ≤ N * (2 * (2 * N + 6) + 1) := by
    have h1 := bitEncode_list_len_le pts' (2 * N + 6) (fun q hq => by
      rcases q with ⟨x, c⟩
      have hq' := hinv.2.2.2 (x, c) hq
      dsimp only at hq'
      have h1' := hlt2 x (by omega)
      rw [bitEncode_pair_len, bitEncode_bool_len]; omega)
    exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
  rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len]
  nlinarith

private lemma foldl_iterate_const {α β : Type} (f : α → α) (m : ℕ) (xs : List β) (st : α) :
    xs.foldl (fun s _ => f^[m] s) st = f^[xs.length * m] st := by
  induction xs generalizing st with
  | nil => simp
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons, ih]
    rw [← Function.iterate_add_apply]
    congr 1; ring

private lemma isPolyTime_iterRipsPow :
    ∀ k : ℕ, IsPolyTime (fun p : List Bool × RipsState => ripsStepSafe^[(p.1.length + 1) ^ k] p.2) := by
  intro k
  induction k with
  | zero =>
    simpa only [pow_zero, Function.iterate_one] using
      isPolyTime_comp (isPolyTime_snd (α := List Bool) (β := RipsState)) isPolyTime_ripsStepSafe
  | succ k ih =>
    let C := List Bool × RipsState
    have hStep : IsPolyTime (fun q : (C × RipsState) × ℕ =>
        ripsStepSafe^[(q.1.1.1.length + 1) ^ k] q.1.2) :=
      combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd) ih
    have hFold : IsPolyTime (fun q : C × List ℕ =>
        q.2.foldl (fun st _ => ripsStepSafe^[(q.1.1.length + 1) ^ k] st) q.1.2) := by
      refine isPolyTime_foldlCtx isPolyTime_snd hStep
        (Polynomial.C 30 * Polynomial.X * Polynomial.X + Polynomial.C 60 * Polynomial.X + Polynomial.C 60) ?_
      intro c done rem
      change (bitEncode (done.foldl (fun st _ => ripsStepSafe^[(c.1.length + 1) ^ k] st) c.2)).length ≤ _
      rw [foldl_iterate_const]
      set N := (bitEncode (c, done ++ rem)).length
      have hc2 : (bitEncode c.2).length ≤ N :=
        le_trans (bitEncode_snd_le c.1 c.2) (bitEncode_fst_le c (done ++ rem))
      have hbl := ripsStepSafe_iterate_bitLen (done.length * (c.1.length + 1) ^ k) c.2 N hc2
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact hbl
    have hRun := combineP isPolyTime_id
      (isPolyTime_comp isPolyTime_fst isPolyTime_listRangeSucc) hFold
    have heq : (fun p : List Bool × RipsState =>
        (List.range (p.1.length + 1)).foldl (fun st _ => ripsStepSafe^[(p.1.length + 1) ^ k] st) p.2) =
        (fun p : List Bool × RipsState => ripsStepSafe^[(p.1.length + 1) ^ (k + 1)] p.2) := by
      funext ⟨s, st⟩
      rw [foldl_iterate_const, List.length_range, pow_succ']
    exact heq ▸ hRun

private def iterRips1024 (p : List Bool × RipsState) : RipsState :=
  ripsStepSafe^[1024 * (p.1.length + 1) ^ 7] p.2

private lemma isPolyTime_iterRips1024 : IsPolyTime iterRips1024 := by
  have hmul : ∀ r : ℕ, IsPolyTime (fun p : List Bool × RipsState =>
      ripsStepSafe^[2 ^ r * (p.1.length + 1) ^ 7] p.2) := by
    intro r
    induction r with
    | zero => simpa using isPolyTime_iterRipsPow 7
    | succ r ih =>
      have h2 := combineP isPolyTime_fst ih ih
      have heq : (fun p : List Bool × RipsState =>
          ripsStepSafe^[2 ^ r * (p.1.length + 1) ^ 7] (ripsStepSafe^[2 ^ r * (p.1.length + 1) ^ 7] p.2)) =
          (fun p : List Bool × RipsState => ripsStepSafe^[2 ^ (r + 1) * (p.1.length + 1) ^ 7] p.2) := by
        funext ⟨s, st⟩
        rw [← Function.iterate_add_apply]
        congr 1; ring
      exact heq ▸ h2
  unfold iterRips1024
  simpa using hmul 10

private lemma ripsStepSafe_iterate_true (fuel : ℕ) (res : Bool) (eqs : List Interval) (pts : List Point) :
    ripsStepSafe^[fuel] (true, (res, (eqs, pts))) = (true, (res, (eqs, pts))) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    have h1 : ripsStepSafe (true, (res, (eqs, pts))) = (true, (res, (eqs, pts))) := rfl
    rw [h1, ih]

private lemma ripsStepSafe_iterate_eq_ripsRun (fuel : ℕ) (eqs : List Interval) (pts : List Point)
    (hwf : EqsWF eqs) :
    (ripsStepSafe^[fuel] (false, (false, (eqs, pts)))).2.1 = ripsRun fuel eqs pts := by
  induction fuel generalizing eqs pts with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply, ripsStepSafe_eq_of_wf eqs pts hwf]
    unfold ripsRun
    let D := maxEnd eqs + (pts.map Prod.fst).sum + 1
    have hDe : ∀ I ∈ eqs, I.2.1 + I.2.2 ≤ D := fun I hI => le_trans (maxEnd_ge_mem eqs I hI) (by omega)
    have hDp : ∀ p ∈ pts, p.1 < D := by
      intro p hp
      have hle : p.1 ≤ (pts.map Prod.fst).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      omega
    have hspec := ripsStep_spec hwf hDe hDp
    cases hst : ripsStep eqs pts with
    | inl res =>
      dsimp only
      rw [ripsStepSafe_iterate_true]
    | inr pr =>
      rcases pr with ⟨eqs', pts'⟩
      rw [hst] at hspec
      dsimp only
      exact ih eqs' pts' hspec.1

/-! ### 4.7 `checkWordEqPoly`, Equivalence with `checkWordEq`, and `OMA.solution` -/

private lemma totalStepsBound_le_1024 (m : ℕ) :
    totalStepsBound m (2 * m) ≤ 1024 * (m + 1) ^ 7 := by
  unfold totalStepsBound phaseBound
  have h1 : m * (2 * (m * m + 2 * m) + 1) + 1 ≤ 7 * (m + 1) ^ 3 := by nlinarith
  have h2 : 48 * m * m * (2 * m + 1) + 1 ≤ 97 * (m + 1) ^ 3 := by nlinarith
  have h3 : (m * (2 * (m * m + 2 * m) + 1) + 1) * (48 * m * m * (2 * m + 1) + 1) ≤
      (7 * (m + 1) ^ 3) * (97 * (m + 1) ^ 3) := Nat.mul_le_mul h1 h2
  have h4 : (7 * (m + 1) ^ 3) * (97 * (m + 1) ^ 3) + 2 ≤ 1024 * (m + 1) ^ 6 := by
    have hp : 1 ≤ (m + 1) ^ 6 := Nat.one_le_pow 6 (m + 1) (by omega)
    nlinarith
  have h5 : (m + 1) * ((m * (2 * (m * m + 2 * m) + 1) + 1) * (48 * m * m * (2 * m + 1) + 1) + 2) ≤
      (m + 1) * (1024 * (m + 1) ^ 6) := Nat.mul_le_mul_left (m + 1) (by omega)
  have h6 : (m + 1) * (1024 * (m + 1) ^ 6) = 1024 * (m + 1) ^ 7 := by ring
  omega

private def iterRips1024Res (p : List Bool × RipsState) : Bool :=
  (iterRips1024 p).2.1

private lemma isPolyTime_iterRips1024Res : IsPolyTime iterRips1024Res := by
  have hRes : IsPolyTime (fun st : RipsState => st.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  exact isPolyTime_comp (f := iterRips1024) (g := fun st : RipsState => st.2.1) isPolyTime_iterRips1024 hRes

private def checkWordEqPolyStage2 (p : List Bool × (List (ℕ × ℕ × ℕ) × (List Sym × List Sym))) : Bool :=
  let bl := toBlocks p.2.1 p.2.2.1
  let br := toBlocks p.2.1 p.2.2.2
  if !decide (blocksTotalLen bl = blocksTotalLen br) then false
  else
    let ms := mergeScanPoly (bl, br)
    if ms.1 then false
    else iterRips1024Res (p.1, (false, (false, ms.2)))

private lemma isPolyTime_checkWordEqPolyStage2 : IsPolyTime checkWordEqPolyStage2 := by
  let P := List Bool × (List (ℕ × ℕ × ℕ) × (List Sym × List Sym))
  have hS : IsPolyTime (fun p : P => p.1) := isPolyTime_fst
  have hOffs : IsPolyTime (fun p : P => p.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hL : IsPolyTime (fun p : P => p.2.2.1) := isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have hR : IsPolyTime (fun p : P => p.2.2.2) := isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  have hBl := combineP hOffs hL isPolyTime_toBlocks
  have hBr := combineP hOffs hR isPolyTime_toBlocks
  have hMs := combineP hBl hBr isPolyTime_mergeScanPoly
  have hRips : IsPolyTime (fun p : P =>
      iterRips1024Res (p.1, (false, (false, (mergeScanPoly (toBlocks p.2.1 p.2.2.1, toBlocks p.2.1 p.2.2.2)).2)))) :=
    combineP hS
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair (isPolyTime_const false) (isPolyTime_comp hMs isPolyTime_snd)))
      isPolyTime_iterRips1024Res
  unfold checkWordEqPolyStage2
  exact isPolyTime_ite
    (isPolyTime_comp (combineP (isPolyTime_comp hBl isPolyTime_blocksTotalLen)
      (isPolyTime_comp hBr isPolyTime_blocksTotalLen) isPolyTime_eqNat) isPolyTime_not)
    (isPolyTime_const false)
    (isPolyTime_ite (isPolyTime_comp hMs isPolyTime_fst) (isPolyTime_const false) hRips)

private def checkWordEqPoly (s : List Bool) : Bool :=
  let r1 := decodeDelimPoly s
  if !r1.1 then false
  else
    let r2 := decodeEqPoly r1.2.1
    if !r2.1 then false
    else
      let r3 := parseLensPoly (r2.2.1 ++ r2.2.2, r1.2.2)
      if !r3.1 || !r3.2.2.isEmpty then false
      else
        let r4 := buildOffsPoly r3.2.1
        if !r4.1 then false
        else checkWordEqPolyStage2 (s, (r4.2.2, r2.2))

private lemma isPolyTime_checkWordEqPoly : IsPolyTime checkWordEqPoly := by
  have hR1 : IsPolyTime decodeDelimPoly := isPolyTime_decodeDelimPoly
  have hX := isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_snd) isPolyTime_fst
  have hW := isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_snd) isPolyTime_snd
  have hR2 := isPolyTime_comp hX isPolyTime_decodeEqPoly
  have hLR := isPolyTime_comp hR2 isPolyTime_snd
  have hL := isPolyTime_comp hLR isPolyTime_fst
  have hR := isPolyTime_comp hLR isPolyTime_snd
  have hR3 := combineP (combineP hL hR isPolyTime_append) hW isPolyTime_parseLensPoly
  have hPairs := isPolyTime_comp (isPolyTime_comp hR3 isPolyTime_snd) isPolyTime_fst
  have hRem := isPolyTime_comp (isPolyTime_comp hR3 isPolyTime_snd) isPolyTime_snd
  have hR4 := isPolyTime_comp hPairs isPolyTime_buildOffsPoly
  have hOffs := isPolyTime_comp (isPolyTime_comp hR4 isPolyTime_snd) isPolyTime_snd
  have hStage2 := combineP isPolyTime_id (isPolyTime_pair hOffs hLR) isPolyTime_checkWordEqPolyStage2
  unfold checkWordEqPoly
  exact isPolyTime_ite (isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_fst) isPolyTime_not)
    (isPolyTime_const false)
    (isPolyTime_ite (isPolyTime_comp (isPolyTime_comp hR2 isPolyTime_fst) isPolyTime_not)
      (isPolyTime_const false)
      (isPolyTime_ite
        (combineP (isPolyTime_comp (isPolyTime_comp hR3 isPolyTime_fst) isPolyTime_not)
          (isPolyTime_comp (isPolyTime_comp hRem isPolyTime_isEmpty) isPolyTime_not) isPolyTime_or)
        (isPolyTime_const false)
        (isPolyTime_ite (isPolyTime_comp (isPolyTime_comp hR4 isPolyTime_fst) isPolyTime_not)
          (isPolyTime_const false) hStage2)))

private lemma checkWordEqPoly_eq (s : List Bool) : checkWordEqPoly s = checkWordEq s := by
  unfold checkWordEqPoly checkWordEqPolyStage2 checkWordEq
  rw [decodeDelimPoly_eq]
  cases hdp : decodeDelim s with
  | none => rfl
  | some xw =>
    rcases xw with ⟨x, w⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeEqPoly_eq]
    cases hdeq : decodeEq x with
    | none => rfl
    | some lr =>
      rcases lr with ⟨l, r⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, parseLensPoly_eq]
      cases hpl : parseLensAux (l ++ r) w with
      | none => rfl
      | some pr =>
        rcases pr with ⟨pairs, rem⟩
        simp only [Bool.not_true, Bool.false_or]
        cases hrem : rem.isEmpty with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, buildOffsPoly_eq]
          cases hbo : buildOffsAux pairs 0 [] with
          | none => rfl
          | some doffs =>
            rcases doffs with ⟨D, offs⟩
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            set bl := toBlocks offs l
            set br := toBlocks offs r
            by_cases htot : blocksTotalLen bl = blocksTotalLen br
            · rw [if_neg (by simp [htot]), if_neg (not_not.mpr htot)]
              rw [mergeScanPoly_eq]
              rcases hms : mergeScanAux (bl.length + br.length) bl br with ⟨conf, eqs, pts⟩
              cases conf with
              | true => simp
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                unfold iterRips1024Res iterRips1024
                dsimp only
                have hxEq : x = encode l r := (decodeEq_iff x l r).mp hdeq
                have hval0 : OffsValid 0 [] := ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ _ _ _ h => nomatch h)⟩
                obtain ⟨hvalD, _, _, hDsum⟩ := (buildOffsAux_spec pairs 0 [] hval0).1 D offs hbo
                obtain ⟨hpLt, hpLen⟩ := parseLensAux_sum_bits_le hpl
                have hMle : (l ++ r).length ≤ s.length := by
                  have h1 : (l ++ r).length ≤ x.length := by
                    rw [hxEq]; exact OMA.R_word_equations_in_np_R1.input_bound l r
                  have h2 := decodeDelim_length_le hdp
                  omega
                have hblLe : bl.length + br.length ≤ s.length := by
                  have h1 := toBlocks_length_le offs l
                  have h2 := toBlocks_length_le offs r
                  simp only [List.length_append] at hMle
                  dsimp only [bl, br]; omega
                have hmsSpec := mergeScanAux_spec (bl.length + br.length) bl br le_rfl
                  (toBlocks_wellFormed offs l) (toBlocks_wellFormed offs r) htot
                rw [hms] at hmsSpec
                dsimp only at hmsSpec
                obtain ⟨heqsWf, hcardLe, hDms, _⟩ := hmsSpec
                have hDbl : ∀ u, ∀ b ∈ toBlocks offs u, b.1 = true → b.2.1 + b.2.2 ≤ D := by
                  intro u
                  induction u with
                  | nil => intro _ h; cases h
                  | cons sym t ihu =>
                    cases sym with
                    | letter _ =>
                      intro b h
                      rcases List.mem_cons.mp h with rfl | h'
                      · intro hc; cases hc
                      · exact ihu b h'
                    | var i =>
                      intro b h
                      simp only [toBlocks] at h
                      cases hlu : lookupOff offs i with
                      | none => rw [hlu] at h; exact ihu b h
                      | some q =>
                        rcases q with ⟨off, len⟩
                        rw [hlu] at h; dsimp only at h
                        split_ifs at h with h0
                        · exact ihu b h
                        · rcases List.mem_cons.mp h with rfl | h'
                          · intro _; exact hvalD.1 i off len hlu
                          · exact ihu b h'
                obtain ⟨hDe, hDp⟩ := hDms D (hDbl l) (hDbl r)
                have hDlt : D ≤ 2 ^ (2 * s.length) := by
                  have hsumLe : (pairs.map Prod.snd).sum ≤ pairs.length * 2 ^ w.length := by
                    have haux : ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, p.2 < 2 ^ w.length) →
                        (ps.map Prod.snd).sum ≤ ps.length * 2 ^ w.length := by
                      intro ps
                      induction ps with
                      | nil => intro _; simp
                      | cons q qt ihq =>
                        intro hq
                        simp only [List.map_cons, List.sum_cons, List.length_cons]
                        have h1 := hq q (by simp)
                        have h2 := ihq (fun p hp => hq p (by simp [hp]))
                        have hmul : (qt.length + 1) * 2 ^ w.length = qt.length * 2 ^ w.length + 2 ^ w.length := by ring
                        omega
                    exact haux pairs hpLt
                  have hwLe : w.length ≤ s.length := by have := decodeDelim_length_le hdp; omega
                  have hplLe : pairs.length ≤ s.length := le_trans hpLen hMle
                  have hpow1 : pairs.length ≤ 2 ^ s.length := le_trans hplLe (le_of_lt Nat.lt_two_pow_self)
                  have hpow2 : 2 ^ w.length ≤ 2 ^ s.length := Nat.pow_le_pow_right (by omega) hwLe
                  calc D ≤ 0 + (pairs.map Prod.snd).sum := hDsum
                    _ = (pairs.map Prod.snd).sum := Nat.zero_add _
                    _ ≤ pairs.length * 2 ^ w.length := hsumLe
                    _ ≤ 2 ^ s.length * 2 ^ s.length := Nat.mul_le_mul hpow1 hpow2
                    _ = 2 ^ (2 * s.length) := by rw [← pow_add, two_mul]
                have hDpLt : ∀ p ∈ pts, p.1 < 2 ^ (2 * s.length) := fun p hp => lt_of_lt_of_le (hDp p hp) hDlt
                have hDeLe : ∀ I ∈ eqs, I.2.1 + I.2.2 ≤ 2 ^ (2 * s.length) := fun I hI => le_trans (hDe I hI) hDlt
                rw [ripsStepSafe_iterate_eq_ripsRun _ eqs pts heqsWf]
                have h1 := ripsRun_spec s.length (2 * s.length) eqs pts (by omega) heqsWf hDeLe hDpLt
                  (1024 * (s.length + 1) ^ 7) (totalStepsBound_le_1024 s.length)
                have h2 := ripsRun_spec s.length (2 * s.length) eqs pts (by omega) heqsWf hDeLe hDpLt
                  (totalStepsBound s.length (2 * s.length)) le_rfl
                exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)
            · simp [htot]

end OMA.WordEqInNPR1H3.PolyImpl

theorem OMA.solution : OMA.R_word_equations_in_np_R1.H3 :=
  ⟨OMA.WordEqInNPR1H3.PolyImpl.checkWordEqPoly,
   OMA.WordEqInNPR1H3.PolyBridge.polyTimeBool_of_isPolyTime
     OMA.WordEqInNPR1H3.PolyImpl.isPolyTime_checkWordEqPoly,
   fun x w => by
     rw [OMA.WordEqInNPR1H3.PolyImpl.checkWordEqPoly_eq]
     exact OMA.WordEqInNPR1H3.checkWordEq_iff x w⟩
