import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1

/-!
Proof of ComplexityTheory.NP_ne_coNP.R1.H2.R1.H2.R1.H1:
Existence of an inhabited coNP-complete language under polynomial-time many-one reductions.

We define a universal multi-stack binary machine (UMach), compile any FinTM2 into a UMach
program in pure Lean with constant-factor step overhead, implement a single fixed polynomial-time
FinTM2 universal verifier U_TM, and construct the polynomial-time many-one reduction f_TM for
every language M in coNP.
-/

-- Step ComplexityTheory.NP_ne_coNP.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction ComplexityTheory.NP_ne_coNP.R1.H2.R1.H2.R1
-- Credit: @fullstackzach

namespace OMA.NPneCoNPR1H2R1H2R1H1

open ComplexityTheory BitstringEncoding Turing Turing.TM2 Turing.TM2.Stmt StateTransition

/- Section 1: Universal Multi-Stack Binary Machine (UMach) and Encoding -/

private inductive UInstr where
  | halt (accept : Bool)
  | jmp (next : ℕ)
  | push (k : ℕ) (b : Bool) (next : ℕ)
  | pop (k : ℕ) (nextNone nextFalse nextTrue : ℕ)
  deriving DecidableEq

private def stepUMach (prog : List UInstr) (pc : ℕ) (stks : List (List Bool)) :
    Sum Bool (ℕ × List (List Bool)) :=
  match prog[pc]? with
  | none => Sum.inl false
  | some (.halt acc) => Sum.inl acc
  | some (.jmp nxt) => Sum.inr (nxt, stks)
  | some (.push k b nxt) =>
    if hk : k < stks.length then
      Sum.inr (nxt, stks.set k (b :: stks[k]))
    else
      Sum.inl false
  | some (.pop k n0 n1 n2) =>
    if hk : k < stks.length then
      match stks[k] with
      | [] => Sum.inr (n0, stks)
      | false :: rest => Sum.inr (n1, stks.set k rest)
      | true :: rest => Sum.inr (n2, stks.set k rest)
    else
      Sum.inl false

private def runUMach (prog : List UInstr) : ℕ → ℕ → List (List Bool) → Bool
  | 0, _, _ => false
  | t + 1, pc, stks =>
    match stepUMach prog pc stks with
    | Sum.inl acc => acc
    | Sum.inr (pc', stks') => runUMach prog t pc' stks'

private lemma runUMach_step_inr {prog : List UInstr} {t pc pc' : ℕ}
    {stks stks' : List (List Bool)}
    (hstep : stepUMach prog pc stks = Sum.inr (pc', stks')) :
    runUMach prog (t + 1) pc stks = runUMach prog t pc' stks' := by
  simp [runUMach, hstep]

private lemma runUMach_step_inl {prog : List UInstr} {t pc : ℕ}
    {stks : List (List Bool)} {acc : Bool}
    (hstep : stepUMach prog pc stks = Sum.inl acc) :
    runUMach prog (t + 1) pc stks = acc := by
  simp [runUMach, hstep]

private def unary (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

private def encodeInstr : UInstr → List Bool
  | .halt b => [false, false, b]
  | .jmp nxt => [false, true] ++ unary nxt
  | .push k b nxt => [true, false, b] ++ unary k ++ unary nxt
  | .pop k n0 n1 n2 => [true, true] ++ unary k ++ unary n0 ++ unary n1 ++ unary n2

private def encodeProg : List UInstr → List Bool
  | [] => [false]
  | ins :: rest => true :: encodeInstr ins ++ encodeProg rest

private def encodeY (numStacks : ℕ) (prog : List UInstr) (x : List Bool) (m t : ℕ) : List Bool :=
  unary numStacks ++ encodeProg prog ++ delimit x ++ unary m ++ List.replicate t true

private def parseUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

private lemma parseUnary_unary (n : ℕ) (rest : List Bool) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary, List.replicate_succ, List.cons_append]
    change (parseUnary (unary n ++ rest)).map (fun p => (p.1 + 1, p.2)) = some (n + 1, rest)
    rw [ih]
    rfl

private lemma parseUnary_eq_some_iff {l rest : List Bool} {n : ℕ} :
    parseUnary l = some (n, rest) ↔ l = unary n ++ rest := by
  constructor
  · intro h
    induction l generalizing n with
    | nil => simp [parseUnary] at h
    | cons b t ih =>
      cases b with
      | false =>
        simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      | true =>
        simp only [parseUnary, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨n', rest'⟩, h1, h2⟩
        simp only [Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        rw [ih h1]
        rfl
  · rintro rfl
    exact parseUnary_unary n rest

private def parseInstr : List Bool → Option (UInstr × List Bool)
  | false :: false :: b :: rest => some (.halt b, rest)
  | false :: true :: rest =>
    (parseUnary rest).map fun p => (.jmp p.1, p.2)
  | true :: false :: b :: rest =>
    (parseUnary rest).bind fun p1 =>
      (parseUnary p1.2).map fun p2 => (.push p1.1 b p2.1, p2.2)
  | true :: true :: rest =>
    (parseUnary rest).bind fun p1 =>
      (parseUnary p1.2).bind fun p2 =>
        (parseUnary p2.2).bind fun p3 =>
          (parseUnary p3.2).map fun p4 => (.pop p1.1 p2.1 p3.1 p4.1, p4.2)
  | _ => none

private lemma parseInstr_encodeInstr (ins : UInstr) (rest : List Bool) :
    parseInstr (encodeInstr ins ++ rest) = some (ins, rest) := by
  cases ins with
  | halt b => rfl
  | jmp nxt =>
    simp only [encodeInstr, List.cons_append, List.nil_append, parseInstr, parseUnary_unary]
    rfl
  | push k b nxt =>
    simp only [encodeInstr, List.append_assoc, List.cons_append, List.nil_append, parseInstr,
      parseUnary_unary, Option.bind_some]
    rfl
  | pop k n0 n1 n2 =>
    simp only [encodeInstr, List.append_assoc, List.cons_append, List.nil_append, parseInstr,
      parseUnary_unary, Option.bind_some]
    rfl

private lemma parseInstr_eq_some_imp {l rest : List Bool} {ins : UInstr}
    (h : parseInstr l = some (ins, rest)) :
    l = encodeInstr ins ++ rest := by
  cases l with
  | nil => simp [parseInstr] at h
  | cons b0 t0 =>
    cases t0 with
    | nil => cases b0 <;> simp [parseInstr] at h
    | cons b1 t1 =>
      cases b0 <;> cases b1
      · cases t1 with
        | nil => simp [parseInstr] at h
        | cons b t2 =>
          simp only [parseInstr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
      · simp only [parseInstr, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨n, r⟩, h1, h2⟩
        simp only [Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        rw [parseUnary_eq_some_iff.mp h1]
        rfl
      · cases t1 with
        | nil => simp [parseInstr] at h
        | cons b t2 =>
          simp only [parseInstr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨k, r1⟩, h1, ⟨nxt, r2⟩, h2, h3⟩
          simp only [Prod.mk.injEq] at h3
          rcases h3 with ⟨rfl, rfl⟩
          dsimp only at h2
          rw [parseUnary_eq_some_iff.mp h1, parseUnary_eq_some_iff.mp h2]
          simp [encodeInstr, List.append_assoc]
      · simp only [parseInstr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨k, r1⟩, h1, ⟨n0, r2⟩, h2, ⟨n1, r3⟩, h3, ⟨n2, r4⟩, h4, h5⟩
        simp only [Prod.mk.injEq] at h5
        rcases h5 with ⟨rfl, rfl⟩
        dsimp only at h2 h3 h4
        rw [parseUnary_eq_some_iff.mp h1, parseUnary_eq_some_iff.mp h2,
          parseUnary_eq_some_iff.mp h3, parseUnary_eq_some_iff.mp h4]
        simp [encodeInstr, List.append_assoc]

private lemma encodeInstr_nonempty (ins : UInstr) : 0 < (encodeInstr ins).length := by
  cases ins <;> simp [encodeInstr, unary]

private def parseProgAux : ℕ → List Bool → Option (List UInstr × List Bool)
  | _, [] => none
  | _, false :: rest => some ([], rest)
  | 0, true :: _ => none
  | fuel + 1, true :: rest =>
    (parseInstr rest).bind fun p =>
      (parseProgAux fuel p.2).map fun q => (p.1 :: q.1, q.2)

private def parseProg (l : List Bool) : Option (List UInstr × List Bool) :=
  parseProgAux l.length l

private lemma parseProgAux_encodeProg (prog : List UInstr) (rest : List Bool)
    (fuel : ℕ) (hfuel : prog.length ≤ fuel) :
    parseProgAux fuel (encodeProg prog ++ rest) = some (prog, rest) := by
  induction prog generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons ins tail ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      simp only [encodeProg, List.cons_append, List.append_assoc, parseProgAux]
      rw [parseInstr_encodeInstr]
      simp only [Option.bind_some]
      rw [ih fuel' (by simp at hfuel; omega)]
      rfl

private lemma prog_length_le_encodeProg (prog : List UInstr) :
    prog.length ≤ (encodeProg prog).length := by
  induction prog with
  | nil => simp [encodeProg]
  | cons ins tail ih =>
    simp only [encodeProg, List.length_cons, List.length_append]
    omega

private lemma parseProg_encodeProg (prog : List UInstr) (rest : List Bool) :
    parseProg (encodeProg prog ++ rest) = some (prog, rest) := by
  unfold parseProg
  apply parseProgAux_encodeProg
  have h1 := prog_length_le_encodeProg prog
  simp only [List.length_append]
  omega

private lemma parseProgAux_eq_some_imp : ∀ {fuel : ℕ} {l rest : List Bool} {prog : List UInstr},
    parseProgAux fuel l = some (prog, rest) → l = encodeProg prog ++ rest
  | _, [], _, _, h => by simp [parseProgAux] at h
  | _, false :: t, _, _, h => by
    simp only [parseProgAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | 0, true :: _, _, _, h => by simp [parseProgAux] at h
  | fuel + 1, true :: t, _, _, h => by
    simp only [parseProgAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨ins, r1⟩, h1, ⟨tail, r2⟩, h2, h3⟩
    simp only [Prod.mk.injEq] at h3
    rcases h3 with ⟨rfl, rfl⟩
    dsimp only at h2
    rw [parseInstr_eq_some_imp h1, parseProgAux_eq_some_imp h2]
    simp [encodeProg, List.append_assoc]

private lemma parseProg_eq_some_iff {l rest : List Bool} {prog : List UInstr} :
    parseProg l = some (prog, rest) ↔ l = encodeProg prog ++ rest :=
  ⟨parseProgAux_eq_some_imp, fun h => h ▸ parseProg_encodeProg prog rest⟩

private lemma undelimit_eq_some_iff : ∀ {l x rest : List Bool},
    undelimit l = some (x, rest) ↔ l = delimit x ++ rest
  | [], x, rest => by
    constructor
    · intro h; simp [undelimit] at h
    · intro h; cases x <;> simp [delimit] at h
  | false :: t, x, rest => by
    constructor
    · intro h
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · intro h
      cases x with
      | nil => simp only [delimit, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h; subst h; rfl
      | cons _ _ => simp [delimit] at h
  | true :: [], x, rest => by
    constructor
    · intro h; simp [undelimit] at h
    · intro h; cases x <;> simp [delimit] at h
  | true :: b' :: t', x, rest => by
    constructor
    · intro h
      simp only [undelimit, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨x', r'⟩, h1, h2⟩
      simp only [Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      rw [undelimit_eq_some_iff.mp h1]
      rfl
    · intro h
      rw [h]
      exact undelimit_delimit x rest

private def parseY (y : List Bool) : Option (ℕ × List UInstr × List Bool × ℕ × List Bool) :=
  (parseUnary y).bind fun p1 =>
    (parseProg p1.2).bind fun p2 =>
      (undelimit p2.2).bind fun p3 =>
        (parseUnary p3.2).map fun p4 =>
          (p1.1, p2.1, p3.1, p4.1, p4.2)

private lemma parseY_encodeY (numStacks : ℕ) (prog : List UInstr) (x : List Bool) (m t : ℕ) :
    parseY (encodeY numStacks prog x m t) =
      some (numStacks, prog, x, m, List.replicate t true) := by
  simp only [encodeY, parseY, List.append_assoc, parseUnary_unary, Option.bind_some,
    parseProg_encodeProg, undelimit_delimit, Option.map_some]

private lemma parseY_eq_some_imp {y x budget : List Bool} {numStacks m : ℕ} {prog : List UInstr}
    (h : parseY y = some (numStacks, prog, x, m, budget)) :
    y = unary numStacks ++ encodeProg prog ++ delimit x ++ unary m ++ budget := by
  simp only [parseY, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨ns, r1⟩, h1, ⟨pr, r2⟩, h2, ⟨xv, r3⟩, h3, ⟨mv, r4⟩, h4, h5⟩
  simp only [Prod.mk.injEq] at h5
  rcases h5 with ⟨rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at h2 h3 h4
  rw [parseUnary_eq_some_iff.mp h1, parseProg_eq_some_iff.mp h2,
    undelimit_eq_some_iff.mp h3, parseUnary_eq_some_iff.mp h4]
  simp [List.append_assoc]

private lemma m_le_length_encodeY (numStacks : ℕ) (prog : List UInstr) (x : List Bool) (m t : ℕ) :
    m ≤ (encodeY numStacks prog x m t).length := by
  simp only [encodeY, unary, List.length_append, List.length_replicate, List.length_singleton]
  omega

private def evalU (inp : List Bool × List Bool) : Bool :=
  match parseY inp.1 with
  | none => false
  | some (numStacks, prog, x, m, budget) =>
    if inp.2.length ≤ m then
      runUMach prog budget.length 0 (bitEncode (x, inp.2) :: List.replicate numStacks [])
    else
      false

private lemma evalU_nil (w : List Bool) : evalU ([], w) = false := rfl

/- Section 2: Compiling any FinTM2 to UMach -/

section Compiler

local instance (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin

variable {R : List Bool × List Bool → Bool}
variable (c : TM2ComputableInPolyTime (bitEncode (α := List Bool × List Bool)) (bitEncode (α := Bool)) R)

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: rest => b.toNat + 2 * bitsToNat rest

private def natToBits (w n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin w => n.testBit i.val)

private lemma natToBits_length (w n : ℕ) : (natToBits w n).length = w := by
  simp [natToBits]

private lemma bitsToNat_natToBits (w n : ℕ) (hn : n < 2 ^ w) :
    bitsToNat (natToBits w n) = n := by
  induction w generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n = 0 := by omega
    subst this
    rfl
  | succ w ih =>
    unfold natToBits
    rw [List.ofFn_succ]
    simp only [bitsToNat, Fin.val_zero, Fin.val_succ]
    have hshift : (fun i : Fin w => n.testBit (i.val + 1)) =
        (fun i : Fin w => (n / 2).testBit i.val) := by
      funext i
      rw [Nat.testBit_div_two]
    rw [hshift]
    have hrec : bitsToNat (natToBits w (n / 2)) = n / 2 :=
      ih (n / 2) (by rw [pow_succ] at hn; omega)
    rw [show List.ofFn (fun i : Fin w => (n / 2).testBit i.val) = natToBits w (n / 2) from rfl,
      hrec]
    have hbit : (n.testBit 0).toNat = n % 2 := by
      rw [Nat.testBit_zero]
      cases h : (n % 2 == 1) <;> simp_all
    omega

private noncomputable def cKList : List c.tm.K :=
  letI : DecidableEq c.tm.K := c.tm.kDecidableEq
  letI : Fintype c.tm.K := c.tm.kFin
  c.tm.k₀ :: (Finset.univ.erase c.tm.k₀).toList

private lemma cKList_nodup : (cKList c).Nodup := by
  simp only [cKList, List.nodup_cons, Finset.mem_toList, Finset.notMem_erase,
    not_false_eq_true, true_and]
  exact Finset.nodup_toList _

private lemma mem_cKList (k : c.tm.K) : k ∈ cKList c := by
  by_cases h : k = c.tm.k₀
  · subst h; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩))

private noncomputable def cKIdx (k : c.tm.K) : ℕ :=
  (cKList c).idxOf k

private lemma cKIdx_k0 : cKIdx c c.tm.k₀ = 0 := by
  simp [cKIdx, cKList]

private lemma cKIdx_lt (k : c.tm.K) : cKIdx c k < (cKList c).length := by
  exact List.idxOf_lt_length_iff.mpr (mem_cKList c k)

private lemma cKList_getElem_cKIdx (k : c.tm.K) :
    (cKList c)[cKIdx c k]'(cKIdx_lt c k) = k := by
  exact List.getElem_idxOf (cKIdx_lt c k)

private noncomputable def cNumExtra : ℕ := (cKList c).length - 1

private lemma cKList_length_eq : (cKList c).length = cNumExtra c + 1 := by
  simp [cNumExtra, cKList]

private noncomputable def stmtPushes (k : c.tm.K) :
    TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → List (c.tm.Γ k)
  | .push k' f q =>
    letI : DecidableEq c.tm.K := c.tm.kDecidableEq
    letI : Fintype c.tm.σ := c.tm.σFin
    (if h : k' = k then (Finset.univ.toList).map (fun s => h ▸ f s) else []) ++ stmtPushes k q
  | .peek _ _ q => stmtPushes k q
  | .pop _ _ q => stmtPushes k q
  | .load _ q => stmtPushes k q
  | .branch _ q₁ q₂ => stmtPushes k q₁ ++ stmtPushes k q₂
  | .goto _ => []
  | .halt => []

private noncomputable def cDict (k : c.tm.K) : List (c.tm.Γ k) :=
  letI : DecidableEq c.tm.K := c.tm.kDecidableEq
  letI : Fintype c.tm.Λ := c.tm.ΛFin
  (if h : k = c.tm.k₁ then
    [h ▸ c.outputAlphabet.invFun false, h ▸ c.outputAlphabet.invFun true]
  else []) ++
  (Finset.univ.toList).flatMap (fun l => stmtPushes c k (c.tm.m l))

private noncomputable def cWidth (k : c.tm.K) : ℕ :=
  letI : DecidableEq c.tm.K := c.tm.kDecidableEq
  if k = c.tm.k₀ then 1 else max 1 (Nat.clog 2 ((cDict c k).length + 1))

private lemma cWidth_pos (k : c.tm.K) : 1 ≤ cWidth c k := by
  unfold cWidth
  split_ifs <;> omega

private lemma cDict_lt_two_pow (k : c.tm.K) (hk : k ≠ c.tm.k₀) :
    (cDict c k).length < 2 ^ cWidth c k := by
  simp only [cWidth, hk, ↓reduceIte]
  have h1 : (cDict c k).length + 1 ≤ 2 ^ Nat.clog 2 ((cDict c k).length + 1) :=
    Nat.le_pow_clog (by omega) _
  have h2 : 2 ^ Nat.clog 2 ((cDict c k).length + 1) ≤
      2 ^ max 1 (Nat.clog 2 ((cDict c k).length + 1)) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  omega

private noncomputable def cEncSym (k : c.tm.K) (a : c.tm.Γ k) : List Bool :=
  letI : DecidableEq c.tm.K := c.tm.kDecidableEq
  letI := Classical.decEq (c.tm.Γ k)
  if h : k = c.tm.k₀ then
    [c.inputAlphabet (h ▸ a)]
  else
    natToBits (cWidth c k) ((cDict c k).idxOf a)

private noncomputable def cDecSym (k : c.tm.K) (bs : List Bool) : Option (c.tm.Γ k) :=
  letI : DecidableEq c.tm.K := c.tm.kDecidableEq
  if h : k = c.tm.k₀ then
    match bs with
    | [b] => some (h ▸ c.inputAlphabet.invFun b)
    | _ => none
  else
    (cDict c k)[bitsToNat bs]?

private lemma cEncSym_length (k : c.tm.K) (a : c.tm.Γ k) :
    (cEncSym c k a).length = cWidth c k := by
  unfold cEncSym cWidth
  split_ifs <;> simp [natToBits_length]

private lemma cDecSym_cEncSym (k : c.tm.K) (a : c.tm.Γ k)
    (ha : k = c.tm.k₀ ∨ a ∈ cDict c k) :
    cDecSym c k (cEncSym c k a) = some a := by
  let _ := Classical.decEq (c.tm.Γ k)
  unfold cDecSym cEncSym
  by_cases h : k = c.tm.k₀
  · subst h
    simp
  · simp only [h, ↓reduceDIte]
    have hmem : a ∈ cDict c k := ha.resolve_left h
    have hidx : (cDict c k).idxOf a < (cDict c k).length := List.idxOf_lt_length_iff.mpr hmem
    have hlt : (cDict c k).idxOf a < 2 ^ cWidth c k := lt_trans hidx (cDict_lt_two_pow c k h)
    rw [bitsToNat_natToBits (cWidth c k) ((cDict c k).idxOf a) hlt,
      List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]

private noncomputable def cEncStk (k : c.tm.K) (s : List (c.tm.Γ k)) : List Bool :=
  (s.map (cEncSym c k)).flatten

private noncomputable def cEncStks (S : ∀ k : c.tm.K, List (c.tm.Γ k)) : List (List Bool) :=
  (cKList c).map (fun k => cEncStk c k (S k))

private lemma cEncStks_length (S : ∀ k : c.tm.K, List (c.tm.Γ k)) :
    (cEncStks c S).length = (cKList c).length := by
  simp [cEncStks]

private lemma cEncStks_getElem (S : ∀ k : c.tm.K, List (c.tm.Γ k)) (k : c.tm.K) :
    (cEncStks c S)[cKIdx c k]'(by rw [cEncStks_length]; exact cKIdx_lt c k) =
      cEncStk c k (S k) := by
  simp only [cEncStks, List.getElem_map]
  have h := cKList_getElem_cKIdx c k
  generalize (cKList c)[cKIdx c k]'(cKIdx_lt c k) = k' at h ⊢
  subst h; rfl

private lemma cEncStks_update (S : ∀ k : c.tm.K, List (c.tm.Γ k)) (k : c.tm.K)
    (v : List (c.tm.Γ k)) :
    cEncStks c (Function.update S k v) =
      (cEncStks c S).set (cKIdx c k) (cEncStk c k v) := by
  apply List.ext_getElem
  · simp [cEncStks]
  · intro i hi1 hi2
    simp only [cEncStks, List.getElem_map, List.getElem_set]
    by_cases h : cKIdx c k = i
    · subst h
      simp only [↓reduceIte]
      have hk' := cKList_getElem_cKIdx c k
      generalize (cKList c)[cKIdx c k]'(cKIdx_lt c k) = k' at hk' ⊢
      subst hk'
      simp
    · simp only [h, ↓reduceIte]
      have hi' : i < (cKList c).length := by simpa [cEncStks] using hi1
      have hne : (cKList c)[i]'hi' ≠ k := by
        intro heq
        apply h
        have hnodup := cKList_nodup c
        exact (List.Nodup.getElem_inj_iff hnodup).mp
          (by rw [cKList_getElem_cKIdx]; exact heq.symm)
      simp [Function.update_of_ne hne]

private def ValidStks (S : ∀ k : c.tm.K, List (c.tm.Γ k)) : Prop :=
  ∀ k : c.tm.K, k ≠ c.tm.k₀ → ∀ a ∈ S k, a ∈ cDict c k

private lemma cEncStks_init (inp : List Bool) :
    cEncStks c (initList c.tm (List.map c.inputAlphabet.invFun inp)).stk =
      inp :: List.replicate (cNumExtra c) [] := by
  have h0 : cEncStk c c.tm.k₀ ((initList c.tm (List.map c.inputAlphabet.invFun inp)).stk c.tm.k₀) =
      inp := by
    have hstk0 : (initList c.tm (List.map c.inputAlphabet.invFun inp)).stk c.tm.k₀ =
        List.map c.inputAlphabet.invFun inp := by simp [initList]
    rw [hstk0]
    clear hstk0
    simp only [cEncStk]
    induction inp with
    | nil => rfl
    | cons b t ih =>
      simp only [List.map_cons, List.flatten_cons, cEncSym, ↓reduceDIte, List.cons_append,
        List.nil_append, List.cons.injEq]
      exact ⟨c.inputAlphabet.right_inv b, ih⟩
  simp only [cEncStks, cKList, List.map_cons, h0, cNumExtra, List.length_cons, Nat.add_sub_cancel]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_replicate]
    have hmem : (Finset.univ.erase c.tm.k₀).toList[i]'(by simpa using hi1) ∈
        Finset.univ.erase c.tm.k₀ :=
      Finset.mem_toList.mp (List.getElem_mem _)
    have hne : (Finset.univ.erase c.tm.k₀).toList[i]'(by simpa using hi1) ≠ c.tm.k₀ :=
      (Finset.mem_erase.mp hmem).1
    simp [initList, hne, cEncStk]

private lemma validStks_init (inp : List Bool) :
    ValidStks c (initList c.tm (List.map c.inputAlphabet.invFun inp)).stk := by
  intro k hk a ha
  simp [initList, hk] at ha

/- Append-only UMach code builder -/

private abbrev CodeM (α : Type) := List UInstr → α × List UInstr

private def emit (base : ℕ) (ins : UInstr) : CodeM ℕ := fun acc =>
  (base + acc.length, acc ++ [ins])

private def compilePushBits (base k : ℕ) : List Bool → ℕ → CodeM ℕ
  | [], nxt => fun acc => (nxt, acc)
  | b :: rest, nxt => fun acc =>
    let (pcB, acc1) := emit base (.push k b nxt) acc
    compilePushBits base k rest pcB acc1

private def compilePopTree (base k : ℕ) (onEmpty : ℕ) (onBits : List Bool → CodeM ℕ) :
    ℕ → List Bool → CodeM ℕ
  | 0, revBits => onBits revBits.reverse
  | r + 1, revBits => fun acc =>
    let (pcF, acc1) := compilePopTree base k onEmpty onBits r (false :: revBits) acc
    let (pcT, acc2) := compilePopTree base k onEmpty onBits r (true :: revBits) acc1
    emit base (.pop k onEmpty pcF pcT) acc2

private noncomputable def compileHalt (base : ℕ) : CodeM ℕ := fun acc =>
  let (pcErr, acc1) := emit base (.halt false) acc
  compilePopTree base (cKIdx c c.tm.k₁) pcErr
    (fun bs acc' =>
      match cDecSym c c.tm.k₁ bs with
      | some a => emit base (.halt (c.outputAlphabet a)) acc'
      | none => (pcErr, acc'))
    (cWidth c c.tm.k₁) [] acc1

private noncomputable def cEntries : List (c.tm.Λ × c.tm.σ) :=
  letI := Classical.decEq c.tm.Λ
  letI := Classical.decEq c.tm.σ
  letI : Fintype c.tm.Λ := c.tm.ΛFin
  letI : Fintype c.tm.σ := c.tm.σFin
  (c.tm.main, c.tm.initialState) ::
    ((Finset.univ : Finset (c.tm.Λ × c.tm.σ)).erase (c.tm.main, c.tm.initialState)).toList

private noncomputable def cEntryPC (l : c.tm.Λ) (s : c.tm.σ) : ℕ :=
  letI := Classical.decEq c.tm.Λ
  letI := Classical.decEq c.tm.σ
  (cEntries c).idxOf (l, s)

private lemma cEntryPC_main : cEntryPC c c.tm.main c.tm.initialState = 0 := by
  let _ := Classical.decEq c.tm.Λ
  let _ := Classical.decEq c.tm.σ
  simp [cEntryPC, cEntries]

private lemma mem_cEntries (l : c.tm.Λ) (s : c.tm.σ) : (l, s) ∈ cEntries c := by
  let _ := Classical.decEq c.tm.Λ
  let _ := Classical.decEq c.tm.σ
  by_cases h : (l, s) = (c.tm.main, c.tm.initialState)
  · rw [h]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩))

private lemma cEntryPC_lt (l : c.tm.Λ) (s : c.tm.σ) : cEntryPC c l s < (cEntries c).length := by
  let _ := Classical.decEq c.tm.Λ
  let _ := Classical.decEq c.tm.σ
  exact List.idxOf_lt_length_iff.mpr (mem_cEntries c l s)

private lemma cEntries_nodup : (cEntries c).Nodup := by
  let _ := Classical.decEq c.tm.Λ
  let _ := Classical.decEq c.tm.σ
  simp only [cEntries, List.nodup_cons, Finset.mem_toList, Finset.notMem_erase,
    not_false_eq_true, true_and]
  exact Finset.nodup_toList _

private noncomputable def compileStmt (base : ℕ) :
    TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → c.tm.σ → CodeM ℕ
  | .halt, _ => compileHalt c base
  | .goto f, s => emit base (.jmp (cEntryPC c (f s) s))
  | .load f q, s => compileStmt base q (f s)
  | .branch f q₁ q₂, s => if f s then compileStmt base q₁ s else compileStmt base q₂ s
  | .push k f q, s => fun acc =>
    let (pcQ, acc1) := compileStmt base q s acc
    compilePushBits base (cKIdx c k) (cEncSym c k (f s)) pcQ acc1
  | .pop k f q, s => fun acc =>
    let (pcNone, acc1) := compileStmt base q (f s none) acc
    compilePopTree base (cKIdx c k) pcNone
      (fun bs acc' =>
        match cDecSym c k bs with
        | some a => compileStmt base q (f s (some a)) acc'
        | none => (pcNone, acc'))
      (cWidth c k) [] acc1
  | .peek k f q, s => fun acc =>
    let (pcNone, acc1) := compileStmt base q (f s none) acc
    compilePopTree base (cKIdx c k) pcNone
      (fun bs acc' =>
        match cDecSym c k bs with
        | some a =>
          let (pcQ, acc'') := compileStmt base q (f s (some a)) acc'
          compilePushBits base (cKIdx c k) (cEncSym c k a) pcQ acc''
        | none => (pcNone, acc'))
      (cWidth c k) [] acc1

private noncomputable def compileEntries (base : ℕ) :
    List (c.tm.Λ × c.tm.σ) → List UInstr → List ℕ × List UInstr
  | [], body => ([], body)
  | (l, s) :: rest, body =>
    let (pc, body1) := compileStmt c base (c.tm.m l) s body
    let (pcs, body2) := compileEntries base rest body1
    (pc :: pcs, body2)

private noncomputable def compiledProg : List UInstr :=
  let base := (cEntries c).length
  let (pcs, body) := compileEntries c base (cEntries c) []
  pcs.map UInstr.jmp ++ body

/- Prefix preservation & simulation proofs for CodeM -/

private def CodeAt (prog : List UInstr) (base : ℕ) (acc : List UInstr) : Prop :=
  ∀ i (hi : i < acc.length), prog[base + i]? = some acc[i]

private lemma codeAt_mono {prog : List UInstr} {base : ℕ} {acc1 acc2 : List UInstr}
    (hpref : acc1 <+: acc2) (h2 : CodeAt prog base acc2) : CodeAt prog base acc1 := by
  rcases hpref with ⟨tail, rfl⟩
  intro i hi
  have hi' : i < (acc1 ++ tail).length := by simp; omega
  have := h2 i hi'
  rw [List.getElem_append_left hi] at this
  exact this

private lemma emit_prefix (base : ℕ) (ins : UInstr) (acc : List UInstr) :
    acc <+: (emit base ins acc).2 := ⟨[ins], rfl⟩

private lemma emit_codeAt {prog : List UInstr} {base : ℕ} {ins : UInstr} {acc : List UInstr}
    (h : CodeAt prog base (emit base ins acc).2) :
    prog[(emit base ins acc).1]? = some ins := by
  have hi : acc.length < (acc ++ [ins]).length := by simp
  have hget := h acc.length hi
  simpa [emit] using hget

private lemma compilePushBits_prefix (base k : ℕ) (bs : List Bool) (nxt : ℕ) (acc : List UInstr) :
    acc <+: (compilePushBits base k bs nxt acc).2 := by
  induction bs generalizing nxt acc with
  | nil => exact List.prefix_refl _
  | cons b rest ih =>
    simp only [compilePushBits]
    exact (emit_prefix _ _ _).trans (ih _ _)

private lemma compilePopTree_prefix (base k onEmpty : ℕ) (onBits : List Bool → CodeM ℕ)
    (hon : ∀ bs a, a <+: (onBits bs a).2) (r : ℕ) (revBits : List Bool) (acc : List UInstr) :
    acc <+: (compilePopTree base k onEmpty onBits r revBits acc).2 := by
  induction r generalizing revBits acc with
  | zero => exact hon _ acc
  | succ r ih =>
    simp only [compilePopTree]
    exact (ih _ acc).trans ((ih _ _).trans (emit_prefix _ _ _))

private lemma compileHalt_prefix (base : ℕ) (acc : List UInstr) :
    acc <+: (compileHalt c base acc).2 := by
  simp only [compileHalt]
  refine (emit_prefix _ _ _).trans (compilePopTree_prefix _ _ _ _ ?_ _ _ _)
  intro bs a
  cases cDecSym c c.tm.k₁ bs with
  | none => exact List.prefix_refl _
  | some _ => exact emit_prefix _ _ _

private lemma compileStmt_prefix (base : ℕ) (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ)
    (s : c.tm.σ) (acc : List UInstr) :
    acc <+: (compileStmt c base q s acc).2 := by
  induction q generalizing s acc with
  | halt => exact compileHalt_prefix c base acc
  | goto f => exact emit_prefix _ _ _
  | load f q ih => exact ih (f s) acc
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [compileStmt]
    split_ifs
    · exact ih₁ s acc
    · exact ih₂ s acc
  | push k f q ih =>
    simp only [compileStmt]
    exact (ih s acc).trans (compilePushBits_prefix _ _ _ _ _)
  | pop k f q ih =>
    simp only [compileStmt]
    refine (ih (f s none) acc).trans (compilePopTree_prefix _ _ _ _ ?_ _ _ _)
    intro bs a
    cases cDecSym c k bs with
    | none => exact List.prefix_refl _
    | some v => exact ih (f s (some v)) a
  | peek k f q ih =>
    simp only [compileStmt]
    refine (ih (f s none) acc).trans (compilePopTree_prefix _ _ _ _ ?_ _ _ _)
    intro bs a
    cases cDecSym c k bs with
    | none => exact List.prefix_refl _
    | some v => exact (ih (f s (some v)) a).trans (compilePushBits_prefix _ _ _ _ _)

private lemma compileEntries_prefix (base : ℕ) (es : List (c.tm.Λ × c.tm.σ)) (acc : List UInstr) :
    acc <+: (compileEntries c base es acc).2 := by
  induction es generalizing acc with
  | nil => exact List.prefix_refl _
  | cons e rest ih =>
    simp only [compileEntries]
    exact (compileStmt_prefix c base _ _ acc).trans (ih _)

private lemma compileEntries_length (base : ℕ) (es : List (c.tm.Λ × c.tm.σ)) (acc : List UInstr) :
    (compileEntries c base es acc).1.length = es.length := by
  induction es generalizing acc with
  | nil => rfl
  | cons e rest ih => simp [compileEntries, ih]

/- Multi-step execution helper for UMach -/

private inductive UReaches (prog : List UInstr) :
    ℕ → List (List Bool) → ℕ → ℕ → List (List Bool) → Prop
  | refl (pc : ℕ) (stks : List (List Bool)) : UReaches prog pc stks 0 pc stks
  | step {pc pc' pc'' n : ℕ} {stks stks' stks'' : List (List Bool)} :
    stepUMach prog pc stks = Sum.inr (pc', stks') →
    UReaches prog pc' stks' n pc'' stks'' →
    UReaches prog pc stks (n + 1) pc'' stks''

private lemma uReaches_trans {prog : List UInstr} {pc1 pc2 pc3 n1 n2 : ℕ}
    {s1 s2 s3 : List (List Bool)}
    (h1 : UReaches prog pc1 s1 n1 pc2 s2) (h2 : UReaches prog pc2 s2 n2 pc3 s3) :
    UReaches prog pc1 s1 (n1 + n2) pc3 s3 := by
  induction h1 with
  | refl => simpa using h2
  | @step pc pc' pc'' m _ _ _ hs _ ih =>
    rw [show m + 1 + n2 = (m + n2) + 1 by omega]
    exact UReaches.step hs (ih h2)

private lemma runUMach_of_uReaches {prog : List UInstr} {pc1 pc2 n t : ℕ}
    {s1 s2 : List (List Bool)}
    (hr : UReaches prog pc1 s1 n pc2 s2) (ht : n ≤ t) :
    runUMach prog t pc1 s1 = runUMach prog (t - n) pc2 s2 := by
  induction hr generalizing t with
  | refl => simp
  | step hs _ ih =>
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [runUMach_step_inr hs, ih (by omega)]
    congr 1; omega

private lemma compilePushBits_reaches {prog : List UInstr} {base k : ℕ}
    (bs : List Bool) (nxt : ℕ) (acc : List UInstr)
    (hcode : CodeAt prog base (compilePushBits base k bs nxt acc).2)
    (stks : List (List Bool)) (hk : k < stks.length) :
    UReaches prog (compilePushBits base k bs nxt acc).1 stks bs.length
      nxt (stks.set k (bs ++ stks[k])) := by
  induction bs generalizing nxt acc stks with
  | nil =>
    simp only [compilePushBits, List.nil_append, List.length_nil]
    have hset : stks.set k stks[k] = stks := List.set_getElem_self hk
    rw [hset]
    exact UReaches.refl _ _
  | cons b rest ih =>
    simp only [compilePushBits] at hcode ⊢
    set pcB := (emit base (.push k b nxt) acc).1
    set acc1 := (emit base (.push k b nxt) acc).2
    have hcode1 : CodeAt prog base acc1 :=
      codeAt_mono (compilePushBits_prefix base k rest pcB acc1) hcode
    have hcode_em : prog[pcB]? = some (.push k b nxt) := emit_codeAt hcode1
    have hrec := ih pcB acc1 hcode stks hk
    have hk' : k < (stks.set k (rest ++ stks[k])).length := by simp [hk]
    have hstep : stepUMach prog pcB (stks.set k (rest ++ stks[k])) =
        Sum.inr (nxt, (stks.set k (rest ++ stks[k])).set k
          (b :: (stks.set k (rest ++ stks[k]))[k]'hk')) := by
      simp [stepUMach, hcode_em, hk]
    have hset_eq : (stks.set k (rest ++ stks[k])).set k
        (b :: (stks.set k (rest ++ stks[k]))[k]'hk') =
        stks.set k ((b :: rest) ++ stks[k]) := by
      rw [List.getElem_set_self hk', List.set_set]
      rfl
    rw [hset_eq] at hstep
    have h1 : UReaches prog pcB (stks.set k (rest ++ stks[k])) 1
        nxt (stks.set k ((b :: rest) ++ stks[k])) :=
      UReaches.step hstep (UReaches.refl _ _)
    have htot := uReaches_trans hrec h1
    simpa [List.length_cons] using htot

private lemma compilePopTree_reaches_empty {prog : List UInstr} {base k onEmpty : ℕ}
    (onBits : List Bool → CodeM ℕ)
    (r : ℕ) (revBits : List Bool) (acc : List UInstr)
    (hcode : CodeAt prog base (compilePopTree base k onEmpty onBits (r + 1) revBits acc).2)
    (stks : List (List Bool)) (hk : k < stks.length) (hempty : stks[k] = []) :
    UReaches prog (compilePopTree base k onEmpty onBits (r + 1) revBits acc).1 stks 1
      onEmpty stks := by
  simp only [compilePopTree] at hcode ⊢
  have hcode_em := emit_codeAt hcode
  have hstep : stepUMach prog
      (emit base (.pop k onEmpty
        (compilePopTree base k onEmpty onBits r (false :: revBits) acc).1
        (compilePopTree base k onEmpty onBits r (true :: revBits)
          (compilePopTree base k onEmpty onBits r (false :: revBits) acc).2).1)
        (compilePopTree base k onEmpty onBits r (true :: revBits)
          (compilePopTree base k onEmpty onBits r (false :: revBits) acc).2).2).1 stks =
      Sum.inr (onEmpty, stks) := by
    simp [stepUMach, hcode_em, hk, hempty]
  exact UReaches.step hstep (UReaches.refl _ _)

private lemma compilePopTree_reaches_bits {prog : List UInstr} {base k onEmpty : ℕ}
    (onBits : List Bool → CodeM ℕ) (hon : ∀ bs a, a <+: (onBits bs a).2)
    (r : ℕ) (revBits : List Bool) (acc : List UInstr)
    (hcode : CodeAt prog base (compilePopTree base k onEmpty onBits r revBits acc).2)
    (bs tail : List Bool) (hbs : bs.length = r)
    (stks : List (List Bool)) (hk : k < stks.length) (hstk : stks[k] = bs ++ tail) :
    ∃ accMid : List UInstr, acc <+: accMid ∧
      CodeAt prog base (onBits (revBits.reverse ++ bs) accMid).2 ∧
      UReaches prog (compilePopTree base k onEmpty onBits r revBits acc).1 stks r
        (onBits (revBits.reverse ++ bs) accMid).1 (stks.set k tail) := by
  induction r generalizing revBits acc bs stks with
  | zero =>
    cases bs with
    | nil =>
      simp only [compilePopTree, List.append_nil] at hcode ⊢
      have hset : stks.set k tail = stks := by
        rw [← List.nil_append tail, ← hstk]
        exact List.set_getElem_self hk
      rw [hset]
      exact ⟨acc, List.prefix_refl _, hcode, UReaches.refl _ _⟩
    | cons _ _ => simp at hbs
  | succ r ih =>
    cases bs with
    | nil => simp at hbs
    | cons b rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hbs
      simp only [compilePopTree] at hcode ⊢
      set resF := compilePopTree base k onEmpty onBits r (false :: revBits) acc
      set resT := compilePopTree base k onEmpty onBits r (true :: revBits) resF.2
      have hcode_em := emit_codeAt hcode
      have hcodeT : CodeAt prog base resT.2 := codeAt_mono (emit_prefix _ _ _) hcode
      have hcodeF : CodeAt prog base resF.2 :=
        codeAt_mono (compilePopTree_prefix base k onEmpty onBits hon r (true :: revBits) resF.2) hcodeT
      have hk' : k < (stks.set k (rest ++ tail)).length := by simp [hk]
      have hstk' : (stks.set k (rest ++ tail))[k]'hk' = rest ++ tail :=
        List.getElem_set_self hk'
      cases b with
      | false =>
        have hstep : stepUMach prog (emit base (.pop k onEmpty resF.1 resT.1) resT.2).1 stks =
            Sum.inr (resF.1, stks.set k (rest ++ tail)) := by
          simp [stepUMach, hcode_em, hk, hstk]
        obtain ⟨accMid, hpref, hcodeMid, hreach⟩ :=
          ih (false :: revBits) acc hcodeF rest hbs (stks.set k (rest ++ tail)) hk' hstk'
        have hrev : (false :: revBits).reverse ++ rest = revBits.reverse ++ (false :: rest) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrev] at hcodeMid hreach
        rw [List.set_set] at hreach
        exact ⟨accMid, hpref, hcodeMid, UReaches.step hstep hreach⟩
      | true =>
        have hstep : stepUMach prog (emit base (.pop k onEmpty resF.1 resT.1) resT.2).1 stks =
            Sum.inr (resT.1, stks.set k (rest ++ tail)) := by
          simp [stepUMach, hcode_em, hk, hstk]
        obtain ⟨accMid, hpref, hcodeMid, hreach⟩ :=
          ih (true :: revBits) resF.2 hcodeT rest hbs (stks.set k (rest ++ tail)) hk' hstk'
        have hrev : (true :: revBits).reverse ++ rest = revBits.reverse ++ (true :: rest) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrev] at hcodeMid hreach
        rw [List.set_set] at hreach
        have hpref0 : acc <+: resF.2 :=
          compilePopTree_prefix base k onEmpty onBits hon r (false :: revBits) acc
        exact ⟨accMid, hpref0.trans hpref, hcodeMid, UReaches.step hstep hreach⟩

private noncomputable def stmtCost : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → ℕ
  | .halt => cWidth c c.tm.k₁ + 2
  | .goto _ => 1
  | .load _ q => stmtCost q
  | .branch _ q₁ q₂ => max (stmtCost q₁) (stmtCost q₂)
  | .push k _ q => cWidth c k + stmtCost q
  | .pop k _ q => cWidth c k + stmtCost q
  | .peek k _ q => 2 * cWidth c k + stmtCost q

private lemma validStks_push_of_sub {S : ∀ k : c.tm.K, List (c.tm.Γ k)}
    (hV : ValidStks c S) (k : c.tm.K) (a : c.tm.Γ k)
    (ha : k = c.tm.k₀ ∨ a ∈ cDict c k) :
    ValidStks c (Function.update S k (a :: S k)) := by
  intro k' hk' x hx
  by_cases hkk' : k' = k
  · subst hkk'
    simp only [Function.update_self, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha.resolve_left hk'
    · exact hV k' hk' x hx
  · simp only [Function.update_of_ne hkk'] at hx
    exact hV k' hk' x hx

private lemma validStks_tail {S : ∀ k : c.tm.K, List (c.tm.Γ k)}
    (hV : ValidStks c S) (k : c.tm.K) :
    ValidStks c (Function.update S k (S k).tail) := by
  intro k' hk' x hx
  by_cases hkk' : k' = k
  · subst hkk'
    simp only [Function.update_self] at hx
    exact hV k' hk' x (List.mem_of_mem_tail hx)
  · simp only [Function.update_of_ne hkk'] at hx
    exact hV k' hk' x hx

private lemma compileStmt_sim {prog : List UInstr} {base : ℕ}
    (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ)
    (hpush : ∀ k, ∀ a ∈ stmtPushes c k q, a ∈ cDict c k)
    (s : c.tm.σ) (acc : List UInstr)
    (hcode : CodeAt prog base (compileStmt c base q s acc).2)
    (S : ∀ k : c.tm.K, List (c.tm.Γ k)) (hV : ValidStks c S) :
    ValidStks c (TM2.stepAux q s S).stk ∧
    match (TM2.stepAux q s S).l with
    | some l' =>
      ∃ steps ≤ stmtCost c q,
        UReaches prog (compileStmt c base q s acc).1 (cEncStks c S) steps
          (cEntryPC c l' (TM2.stepAux q s S).var) (cEncStks c (TM2.stepAux q s S).stk)
    | none =>
      ∀ outB : Bool, (TM2.stepAux q s S).stk c.tm.k₁ = [c.outputAlphabet.invFun outB] →
        ∀ t : ℕ, stmtCost c q ≤ t →
          runUMach prog t (compileStmt c base q s acc).1 (cEncStks c S) = outB := by
  induction q generalizing s acc S with
  | halt =>
    refine ⟨hV, ?_⟩
    intro outB hout t ht
    simp only [TM2.stepAux] at hout
    simp only [compileStmt, compileHalt] at hcode ⊢
    set acc1 := (emit base (.halt false) acc).2
    set pcErr := (emit base (.halt false) acc).1
    have hon : ∀ bs a, a <+:
        (match cDecSym c c.tm.k₁ bs with
         | some a_1 => emit base (.halt (c.outputAlphabet a_1)) a
         | none => (pcErr, a)).2 := by
      intro bs a
      cases cDecSym c c.tm.k₁ bs
      · exact List.prefix_refl _
      · exact emit_prefix _ _ _
    have hk1 : cKIdx c c.tm.k₁ < (cEncStks c S).length := by
      rw [cEncStks_length]; exact cKIdx_lt c c.tm.k₁
    have hstk1 : (cEncStks c S)[cKIdx c c.tm.k₁]'hk1 =
        cEncSym c c.tm.k₁ (c.outputAlphabet.invFun outB) ++ [] := by
      rw [cEncStks_getElem, hout]
      simp [cEncStk]
    obtain ⟨accMid, _, hcodeMid, hreach⟩ := compilePopTree_reaches_bits
      (fun bs a => match cDecSym c c.tm.k₁ bs with
        | some a_1 => emit base (.halt (c.outputAlphabet a_1)) a
        | none => (pcErr, a))
      hon (cWidth c c.tm.k₁) [] acc1 hcode
      (cEncSym c c.tm.k₁ (c.outputAlphabet.invFun outB)) []
      (cEncSym_length c c.tm.k₁ _) (cEncStks c S) hk1 hstk1
    have hmem_out : c.tm.k₁ = c.tm.k₀ ∨ c.outputAlphabet.invFun outB ∈ cDict c c.tm.k₁ := by
      right
      simp only [cDict, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left
      cases outB <;> simp
    have hdec : cDecSym c c.tm.k₁ (cEncSym c c.tm.k₁ (c.outputAlphabet.invFun outB)) =
        some (c.outputAlphabet.invFun outB) :=
      cDecSym_cEncSym c c.tm.k₁ _ hmem_out
    simp only [List.reverse_nil, List.nil_append, hdec] at hcodeMid hreach
    have hhalt_code := emit_codeAt hcodeMid
    have hcost : cWidth c c.tm.k₁ + 1 ≤ t := by simp only [stmtCost] at ht; omega
    rw [runUMach_of_uReaches hreach (by omega)]
    obtain ⟨t', ht'⟩ : ∃ t', t - cWidth c c.tm.k₁ = t' + 1 := ⟨t - cWidth c c.tm.k₁ - 1, by omega⟩
    rw [ht']
    apply runUMach_step_inl
    simp only [stepUMach, hhalt_code]
    exact congrArg Sum.inl (c.outputAlphabet.right_inv outB)
  | goto f =>
    refine ⟨hV, ?_⟩
    simp only [TM2.stepAux, compileStmt] at hcode ⊢
    have hcode_em := emit_codeAt hcode
    refine ⟨1, by simp [stmtCost], UReaches.step ?_ (UReaches.refl _ _)⟩
    simp [stepUMach, hcode_em]
  | load f q ih =>
    simpa [TM2.stepAux, compileStmt, stmtCost] using ih hpush (f s) acc hcode S hV
  | branch f q₁ q₂ ih₁ ih₂ =>
    have hp1 : ∀ k, ∀ a ∈ stmtPushes c k q₁, a ∈ cDict c k :=
      fun k a ha => hpush k a (List.mem_append_left _ ha)
    have hp2 : ∀ k, ∀ a ∈ stmtPushes c k q₂, a ∈ cDict c k :=
      fun k a ha => hpush k a (List.mem_append_right _ ha)
    simp only [TM2.stepAux, compileStmt] at hcode ⊢
    cases hfv : f s with
    | true =>
      simp only [hfv, ↓reduceIte, cond_true] at hcode ⊢
      have hres := ih₁ hp1 s acc hcode S hV
      refine ⟨hres.1, ?_⟩
      cases hrl : (TM2.stepAux q₁ s S).l with
      | some l' =>
        rw [hrl] at hres
        obtain ⟨steps, hle, hreach⟩ := hres.2
        exact ⟨steps, le_trans hle (le_max_left _ _), hreach⟩
      | none =>
        rw [hrl] at hres
        intro outB hout t ht
        exact hres.2 outB hout t (le_trans (le_max_left _ _) ht)
    | false =>
      simp only [hfv, Bool.false_eq_true, ↓reduceIte, cond_false] at hcode ⊢
      have hres := ih₂ hp2 s acc hcode S hV
      refine ⟨hres.1, ?_⟩
      cases hrl : (TM2.stepAux q₂ s S).l with
      | some l' =>
        rw [hrl] at hres
        obtain ⟨steps, hle, hreach⟩ := hres.2
        exact ⟨steps, le_trans hle (le_max_right _ _), hreach⟩
      | none =>
        rw [hrl] at hres
        intro outB hout t ht
        exact hres.2 outB hout t (le_trans (le_max_right _ _) ht)
  | push k f q ih =>
    have hpq : ∀ k', ∀ a ∈ stmtPushes c k' q, a ∈ cDict c k' :=
      fun k' a ha => hpush k' a (List.mem_append_right _ ha)
    have hfs_in : k = c.tm.k₀ ∨ f s ∈ cDict c k := by
      right
      apply hpush k
      simp only [stmtPushes, ↓reduceDIte, List.mem_append, List.mem_map]
      left
      exact ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), rfl⟩
    have hV' := validStks_push_of_sub c hV k (f s) hfs_in
    simp only [TM2.stepAux, compileStmt] at hcode ⊢
    set resQ := compileStmt c base q s acc
    have hcodeQ : CodeAt prog base resQ.2 :=
      codeAt_mono (compilePushBits_prefix base (cKIdx c k) (cEncSym c k (f s)) resQ.1 resQ.2) hcode
    have hk : cKIdx c k < (cEncStks c S).length := by
      rw [cEncStks_length]; exact cKIdx_lt c k
    have hreachPush := compilePushBits_reaches (cEncSym c k (f s)) resQ.1 resQ.2 hcode
      (cEncStks c S) hk
    rw [cEncSym_length, cEncStks_getElem] at hreachPush
    have hupd : (cEncStks c S).set (cKIdx c k) (cEncSym c k (f s) ++ cEncStk c k (S k)) =
        cEncStks c (Function.update S k (f s :: S k)) := by
      rw [cEncStks_update]
      simp [cEncStk]
    rw [hupd] at hreachPush
    have hres := ih hpq s acc hcodeQ (Function.update S k (f s :: S k)) hV'
    refine ⟨hres.1, ?_⟩
    cases hrl : (TM2.stepAux q s (Function.update S k (f s :: S k))).l with
    | some l' =>
      rw [hrl] at hres
      obtain ⟨steps, hle, hreachQ⟩ := hres.2
      exact ⟨cWidth c k + steps, by simp only [stmtCost]; omega,
        uReaches_trans hreachPush hreachQ⟩
    | none =>
      rw [hrl] at hres
      intro outB hout t ht
      rw [runUMach_of_uReaches hreachPush (by simp only [stmtCost] at ht; omega)]
      exact hres.2 outB hout (t - cWidth c k) (by simp only [stmtCost] at ht; omega)
  | pop k f q ih =>
    simp only [TM2.stepAux, compileStmt] at hcode ⊢
    set resNone := compileStmt c base q (f s none) acc
    set onBits : List Bool → CodeM ℕ := fun bs acc' =>
      match cDecSym c k bs with
      | some a => compileStmt c base q (f s (some a)) acc'
      | none => (resNone.1, acc')
    have hon : ∀ bs a, a <+: (onBits bs a).2 := by
      intro bs a
      dsimp only [onBits]
      cases cDecSym c k bs
      · exact List.prefix_refl _
      · exact compileStmt_prefix c base q _ a
    have hcodeNone : CodeAt prog base resNone.2 :=
      codeAt_mono (compilePopTree_prefix base (cKIdx c k) resNone.1 onBits hon (cWidth c k) [] resNone.2) hcode
    have hk : cKIdx c k < (cEncStks c S).length := by
      rw [cEncStks_length]; exact cKIdx_lt c k
    have hV' := validStks_tail c hV k
    cases hSk : S k with
    | nil =>
      have hupd_eq : Function.update S k ([] : List (c.tm.Γ k)).tail = S := by
        funext k'
        by_cases hkk' : k' = k
        · subst hkk'; simp [hSk]
        · simp [Function.update_of_ne hkk']
      simp only [List.head?_nil, hupd_eq]
      have hempty : (cEncStks c S)[cKIdx c k]'hk = [] := by
        rw [cEncStks_getElem, hSk]; rfl
      obtain ⟨w', hw'⟩ : ∃ w', cWidth c k = w' + 1 := ⟨cWidth c k - 1, by have := cWidth_pos c k; omega⟩
      rw [hw'] at hcode ⊢
      have hreachEmpty := compilePopTree_reaches_empty onBits w' [] resNone.2 hcode
        (cEncStks c S) hk hempty
      have hres := ih hpush (f s none) acc hcodeNone S hV
      refine ⟨hres.1, ?_⟩
      cases hrl : (TM2.stepAux q (f s none) S).l with
      | some l' =>
        rw [hrl] at hres
        obtain ⟨steps, hle, hreachQ⟩ := hres.2
        exact ⟨1 + steps, by simp only [stmtCost]; omega,
          uReaches_trans hreachEmpty hreachQ⟩
      | none =>
        rw [hrl] at hres
        intro outB hout t ht
        rw [runUMach_of_uReaches hreachEmpty (by simp only [stmtCost] at ht; omega)]
        exact hres.2 outB hout (t - 1) (by simp only [stmtCost] at ht; omega)
    | cons a tail =>
      simp only [List.head?_cons, List.tail_cons]
      have hstk : (cEncStks c S)[cKIdx c k]'hk = cEncSym c k a ++ cEncStk c k tail := by
        rw [cEncStks_getElem, hSk]; simp [cEncStk]
      obtain ⟨accMid, _, hcodeMid, hreachPop⟩ :=
        compilePopTree_reaches_bits onBits hon (cWidth c k) [] resNone.2 hcode
          (cEncSym c k a) (cEncStk c k tail) (cEncSym_length c k a) (cEncStks c S) hk hstk
      have ha_valid : k = c.tm.k₀ ∨ a ∈ cDict c k := by
        by_cases hk0 : k = c.tm.k₀
        · left; exact hk0
        · right; exact hV k hk0 a (by rw [hSk]; exact List.mem_cons_self)
      have hdec : cDecSym c k (cEncSym c k a) = some a := cDecSym_cEncSym c k a ha_valid
      simp only [List.reverse_nil, List.nil_append, onBits, hdec] at hcodeMid hreachPop
      have hupd : (cEncStks c S).set (cKIdx c k) (cEncStk c k tail) =
          cEncStks c (Function.update S k tail) := (cEncStks_update c S k tail).symm
      rw [hupd] at hreachPop
      have hVtail : ValidStks c (Function.update S k tail) := by
        simpa [hSk] using hV'
      have hres := ih hpush (f s (some a)) accMid hcodeMid (Function.update S k tail) hVtail
      refine ⟨hres.1, ?_⟩
      cases hrl : (TM2.stepAux q (f s (some a)) (Function.update S k tail)).l with
      | some l' =>
        rw [hrl] at hres
        obtain ⟨steps, hle, hreachQ⟩ := hres.2
        exact ⟨cWidth c k + steps, by simp only [stmtCost]; omega,
          uReaches_trans hreachPop hreachQ⟩
      | none =>
        rw [hrl] at hres
        intro outB hout t ht
        rw [runUMach_of_uReaches hreachPop (by simp only [stmtCost] at ht; omega)]
        exact hres.2 outB hout (t - cWidth c k) (by simp only [stmtCost] at ht; omega)
  | peek k f q ih =>
    simp only [TM2.stepAux, compileStmt] at hcode ⊢
    set resNone := compileStmt c base q (f s none) acc
    set onBits : List Bool → CodeM ℕ := fun bs acc' =>
      match cDecSym c k bs with
      | some a =>
        let (pcQ, acc'') := compileStmt c base q (f s (some a)) acc'
        compilePushBits base (cKIdx c k) (cEncSym c k a) pcQ acc''
      | none => (resNone.1, acc')
    have hon : ∀ bs a, a <+: (onBits bs a).2 := by
      intro bs a
      dsimp only [onBits]
      cases cDecSym c k bs
      · exact List.prefix_refl _
      · exact (compileStmt_prefix c base q _ a).trans (compilePushBits_prefix _ _ _ _ _)
    have hcodeNone : CodeAt prog base resNone.2 :=
      codeAt_mono (compilePopTree_prefix base (cKIdx c k) resNone.1 onBits hon (cWidth c k) [] resNone.2) hcode
    have hk : cKIdx c k < (cEncStks c S).length := by
      rw [cEncStks_length]; exact cKIdx_lt c k
    cases hSk : S k with
    | nil =>
      simp only [List.head?_nil]
      have hempty : (cEncStks c S)[cKIdx c k]'hk = [] := by
        rw [cEncStks_getElem, hSk]; rfl
      obtain ⟨w', hw'⟩ : ∃ w', cWidth c k = w' + 1 := ⟨cWidth c k - 1, by have := cWidth_pos c k; omega⟩
      rw [hw'] at hcode ⊢
      have hreachEmpty := compilePopTree_reaches_empty onBits w' [] resNone.2 hcode
        (cEncStks c S) hk hempty
      have hres := ih hpush (f s none) acc hcodeNone S hV
      refine ⟨hres.1, ?_⟩
      cases hrl : (TM2.stepAux q (f s none) S).l with
      | some l' =>
        rw [hrl] at hres
        obtain ⟨steps, hle, hreachQ⟩ := hres.2
        exact ⟨1 + steps, by simp only [stmtCost]; omega,
          uReaches_trans hreachEmpty hreachQ⟩
      | none =>
        rw [hrl] at hres
        intro outB hout t ht
        rw [runUMach_of_uReaches hreachEmpty (by simp only [stmtCost] at ht; omega)]
        exact hres.2 outB hout (t - 1) (by simp only [stmtCost] at ht; omega)
    | cons a tail =>
      simp only [List.head?_cons]
      have hstk : (cEncStks c S)[cKIdx c k]'hk = cEncSym c k a ++ cEncStk c k tail := by
        rw [cEncStks_getElem, hSk]; simp [cEncStk]
      obtain ⟨accMid, _, hcodeMid, hreachPop⟩ :=
        compilePopTree_reaches_bits onBits hon (cWidth c k) [] resNone.2 hcode
          (cEncSym c k a) (cEncStk c k tail) (cEncSym_length c k a) (cEncStks c S) hk hstk
      have ha_valid : k = c.tm.k₀ ∨ a ∈ cDict c k := by
        by_cases hk0 : k = c.tm.k₀
        · left; exact hk0
        · right; exact hV k hk0 a (by rw [hSk]; exact List.mem_cons_self)
      have hdec : cDecSym c k (cEncSym c k a) = some a := cDecSym_cEncSym c k a ha_valid
      simp only [List.reverse_nil, List.nil_append, onBits, hdec] at hcodeMid hreachPop
      set resQ := compileStmt c base q (f s (some a)) accMid
      have hcodeQ : CodeAt prog base resQ.2 :=
        codeAt_mono (compilePushBits_prefix base (cKIdx c k) (cEncSym c k a) resQ.1 resQ.2) hcodeMid
      have hk' : cKIdx c k < ((cEncStks c S).set (cKIdx c k) (cEncStk c k tail)).length := by
        simp [hk]
      have hreachPush := compilePushBits_reaches (cEncSym c k a) resQ.1 resQ.2 hcodeMid
        ((cEncStks c S).set (cKIdx c k) (cEncStk c k tail)) hk'
      rw [cEncSym_length, List.getElem_set_self hk', List.set_set] at hreachPush
      have hrestore : (cEncStks c S).set (cKIdx c k) (cEncSym c k a ++ cEncStk c k tail) =
          cEncStks c S := by
        rw [← hstk]
        exact List.set_getElem_self hk
      rw [hrestore] at hreachPush
      have hreachBoth := uReaches_trans hreachPop hreachPush
      have hres := ih hpush (f s (some a)) accMid hcodeQ S hV
      refine ⟨hres.1, ?_⟩
      cases hrl : (TM2.stepAux q (f s (some a)) S).l with
      | some l' =>
        rw [hrl] at hres
        obtain ⟨steps, hle, hreachQ⟩ := hres.2
        exact ⟨cWidth c k + cWidth c k + steps, by simp only [stmtCost]; omega,
          uReaches_trans hreachBoth hreachQ⟩
      | none =>
        rw [hrl] at hres
        intro outB hout t ht
        rw [runUMach_of_uReaches hreachBoth (by simp only [stmtCost] at ht; omega)]
        exact hres.2 outB hout (t - (cWidth c k + cWidth c k))
          (by simp only [stmtCost] at ht; omega)

private lemma compileEntries_getElem {prog : List UInstr} {base : ℕ}
    (es : List (c.tm.Λ × c.tm.σ)) (acc : List UInstr)
    (hcode : CodeAt prog base (compileEntries c base es acc).2)
    (i : ℕ) (hi : i < es.length) :
    ∃ acc0 : List UInstr,
      (compileEntries c base es acc).1[i]'(by rw [compileEntries_length]; exact hi) =
        (compileStmt c base (c.tm.m (es[i]'hi).1) (es[i]'hi).2 acc0).1 ∧
      CodeAt prog base (compileStmt c base (c.tm.m (es[i]'hi).1) (es[i]'hi).2 acc0).2 := by
  induction es generalizing acc i with
  | nil => simp at hi
  | cons e rest ih =>
    cases i with
    | zero =>
      simp only [compileEntries, List.getElem_cons_zero] at hcode ⊢
      refine ⟨acc, rfl, ?_⟩
      exact codeAt_mono
        (compileEntries_prefix c base rest (compileStmt c base (c.tm.m e.1) e.2 acc).2) hcode
    | succ i' =>
      simp only [compileEntries, List.getElem_cons_succ] at hcode ⊢
      exact ih (compileStmt c base (c.tm.m e.1) e.2 acc).2 hcode i' (by simpa using hi)

private noncomputable def cStepCost : ℕ :=
  letI : Fintype c.tm.Λ := c.tm.ΛFin
  1 + ((Finset.univ : Finset c.tm.Λ).sup (fun l => stmtCost c (c.tm.m l)))

private lemma compileTM_entry_sim (l : c.tm.Λ) (s : c.tm.σ)
    (S : ∀ k : c.tm.K, List (c.tm.Γ k)) (hV : ValidStks c S) :
    ValidStks c (TM2.stepAux (c.tm.m l) s S).stk ∧
    match (TM2.stepAux (c.tm.m l) s S).l with
    | some l' =>
      ∃ steps ≤ cStepCost c,
        UReaches (compiledProg c) (cEntryPC c l s) (cEncStks c S) steps
          (cEntryPC c l' (TM2.stepAux (c.tm.m l) s S).var) (cEncStks c (TM2.stepAux (c.tm.m l) s S).stk)
    | none =>
      ∀ outB : Bool, (TM2.stepAux (c.tm.m l) s S).stk c.tm.k₁ = [c.outputAlphabet.invFun outB] →
        ∀ t : ℕ, cStepCost c ≤ t →
          runUMach (compiledProg c) t (cEntryPC c l s) (cEncStks c S) = outB := by
  let _ := Classical.decEq c.tm.Λ
  let _ := Classical.decEq c.tm.σ
  set base := (cEntries c).length
  set resE := compileEntries c base (cEntries c) []
  have hcodeBody : CodeAt (compiledProg c) base resE.2 := by
    intro i hi
    unfold compiledProg
    change (resE.1.map UInstr.jmp ++ resE.2)[base + i]? = some resE.2[i]
    have hlen : (resE.1.map UInstr.jmp).length = base := by
      simp [resE, compileEntries_length, base]
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi]
  have hi : cEntryPC c l s < (cEntries c).length := cEntryPC_lt c l s
  obtain ⟨acc0, hpcEq, hcodeStmt⟩ := compileEntries_getElem c (cEntries c) [] hcodeBody
    (cEntryPC c l s) hi
  have hentry : (cEntries c)[cEntryPC c l s]'hi = (l, s) := List.getElem_idxOf hi
  rw [hentry] at hpcEq hcodeStmt
  have hcodeJmp : (compiledProg c)[cEntryPC c l s]? =
      some (.jmp (compileStmt c base (c.tm.m l) s acc0).1) := by
    unfold compiledProg
    change (resE.1.map UInstr.jmp ++ resE.2)[cEntryPC c l s]? = _
    have hlen : (resE.1.map UInstr.jmp).length = base := by
      simp [resE, compileEntries_length, base]
    rw [List.getElem?_append_left (by omega), List.getElem?_map,
      List.getElem?_eq_getElem (by rw [compileEntries_length]; exact hi), Option.map_some, hpcEq]
  have hstepJmp : stepUMach (compiledProg c) (cEntryPC c l s) (cEncStks c S) =
      Sum.inr ((compileStmt c base (c.tm.m l) s acc0).1, cEncStks c S) := by
    simp [stepUMach, hcodeJmp]
  have hpush : ∀ k, ∀ a ∈ stmtPushes c k (c.tm.m l), a ∈ cDict c k := by
    intro k a ha
    simp only [cDict, List.mem_append, List.mem_flatMap]
    right
    exact ⟨l, Finset.mem_toList.mpr (Finset.mem_univ l), ha⟩
  have hsim := compileStmt_sim c (c.tm.m l) hpush s acc0 hcodeStmt S hV
  have hle_sup : stmtCost c (c.tm.m l) ≤
      (Finset.univ : Finset c.tm.Λ).sup (fun l' => stmtCost c (c.tm.m l')) :=
    Finset.le_sup (f := fun l' => stmtCost c (c.tm.m l')) (Finset.mem_univ l)
  refine ⟨hsim.1, ?_⟩
  cases hrl : (TM2.stepAux (c.tm.m l) s S).l with
  | some l' =>
    rw [hrl] at hsim
    obtain ⟨steps, hle, hreach⟩ := hsim.2
    refine ⟨steps + 1, ?_, UReaches.step hstepJmp hreach⟩
    simp only [cStepCost]; omega
  | none =>
    rw [hrl] at hsim
    intro outB hout t ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by simp only [cStepCost] at ht; omega⟩
    rw [runUMach_step_inr hstepJmp]
    exact hsim.2 outB hout t' (by simp only [cStepCost] at ht; omega)

private lemma compileTM_evals (n : ℕ) (cfg : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ) (outB : Bool)
    (hV : ValidStks c cfg.stk)
    (heval : (flip bind c.tm.step)^[n] (some cfg) =
      some (haltList c.tm [c.outputAlphabet.invFun outB])) :
    ∀ l s, cfg.l = some l → cfg.var = s →
      ∀ t : ℕ, cStepCost c * n ≤ t →
        runUMach (compiledProg c) t (cEntryPC c l s) (cEncStks c cfg.stk) = outB := by
  induction n generalizing cfg with
  | zero =>
    intro l s hl _ _ _
    have hcfg : cfg = haltList c.tm [c.outputAlphabet.invFun outB] := Option.some.inj heval
    have : cfg.l = none := by rw [hcfg]; rfl
    rw [hl] at this
    cases this
  | succ n ih =>
    intro l s hl hs t ht
    rw [Function.iterate_succ_apply] at heval
    have hstep_cfg : flip bind c.tm.step (some cfg) =
        some (TM2.stepAux (c.tm.m l) s cfg.stk) := by
      cases cfg with
      | mk cl cv cstk =>
        simp only at hl hs
        subst hl; subst hs
        rfl
    rw [hstep_cfg] at heval
    have hsim := compileTM_entry_sim c l s cfg.stk hV
    cases hrl : (TM2.stepAux (c.tm.m l) s cfg.stk).l with
    | none =>
      have hhalt_eq : TM2.stepAux (c.tm.m l) s cfg.stk =
          haltList c.tm [c.outputAlphabet.invFun outB] := by
        cases n with
        | zero =>
          exact Option.some.inj heval
        | succ n' =>
          change (flip bind c.tm.step)^[n'] (flip bind c.tm.step (some (TM2.stepAux (c.tm.m l) s cfg.stk))) =
            some (haltList c.tm [c.outputAlphabet.invFun outB]) at heval
          have hnone : flip bind c.tm.step (some (TM2.stepAux (c.tm.m l) s cfg.stk)) = none := by
            cases hcfg' : TM2.stepAux (c.tm.m l) s cfg.stk with
            | mk l' v' stk' =>
              rw [hcfg'] at hrl
              simp only at hrl
              subst hrl
              rfl
          rw [hnone] at heval
          have hiter_none : ∀ k, (flip bind c.tm.step)^[k] none = none := by
            intro k; induction k with
            | zero => rfl
            | succ k ihk =>
              rw [Function.iterate_succ_apply]
              exact ihk
          rw [hiter_none] at heval
          cases heval
      rw [hrl] at hsim
      have hout : (TM2.stepAux (c.tm.m l) s cfg.stk).stk c.tm.k₁ =
          [c.outputAlphabet.invFun outB] := by
        rw [hhalt_eq]
        simp [haltList]
      have hcost : cStepCost c ≤ t := by
        have : cStepCost c * 1 ≤ cStepCost c * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      exact hsim.2 outB hout t hcost
    | some l' =>
      rw [hrl] at hsim
      obtain ⟨steps, hle, hreach⟩ := hsim.2
      rw [runUMach_of_uReaches hreach (by
        have : cStepCost c * 1 ≤ cStepCost c * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        omega)]
      exact ih (TM2.stepAux (c.tm.m l) s cfg.stk) hsim.1 heval l' _ hrl rfl (t - steps)
        (by rw [Nat.mul_succ] at ht; omega)

private theorem compileTM_correct (inp : List Bool × List Bool) (t : ℕ)
    (ht : cStepCost c * c.time.eval (bitEncode inp).length ≤ t) :
    runUMach (compiledProg c) t 0
      (bitEncode inp :: List.replicate (cNumExtra c) []) = R inp := by
  have hout := c.outputsFun inp
  have heval := hout.evals_in_steps
  simp only [Option.map_some, bitEncode, BitstringEncoding.toEncoding, List.map_cons, List.map_nil] at heval
  have hle : cStepCost c * hout.steps ≤ t :=
    le_trans (Nat.mul_le_mul_left _ hout.steps_le_m) ht
  have hsim := compileTM_evals c hout.steps
    (initList c.tm (List.map c.inputAlphabet.invFun (bitEncode inp))) (R inp)
    (validStks_init c (bitEncode inp)) heval c.tm.main c.tm.initialState rfl rfl t hle
  rw [cEntryPC_main, cEncStks_init] at hsim
  exact hsim

end Compiler

/- Section 3: Universal Polynomial-Time FinTM2 Verifier (U_TM) for evalU -/

section UniversalTM

private def evals_step {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def evals_weaken {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m n : ℕ}
    (h : EvalsToInTime f a b m) (hle : m ≤ n) : EvalsToInTime f a b n :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def evals_chain {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evals_weaken (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

private lemma bitEncode_pair_def (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

private lemma bitEncode_list_len (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]; omega

private lemma bitEncode_pair_len (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  simp [bitEncode_pair_def, length_delimit, bitEncode_list_len]; omega

private inductive UK where
  | io | y | w | prog | progTmp | pc | pcTmp | mem | memTmp | xRev | m
  deriving DecidableEq

private def uKToFin : UK → Fin 11
  | .io => 0 | .y => 1 | .w => 2 | .prog => 3 | .progTmp => 4
  | .pc => 5 | .pcTmp => 6 | .mem => 7 | .memTmp => 8 | .xRev => 9 | .m => 10

private def finToUK : Fin 11 → UK
  | ⟨0, _⟩ => .io | ⟨1, _⟩ => .y | ⟨2, _⟩ => .w | ⟨3, _⟩ => .prog | ⟨4, _⟩ => .progTmp
  | ⟨5, _⟩ => .pc | ⟨6, _⟩ => .pcTmp | ⟨7, _⟩ => .mem | ⟨8, _⟩ => .memTmp
  | ⟨9, _⟩ => .xRev | ⟨10, _⟩ => .m

private instance : Fintype UK :=
  Fintype.ofEquiv (Fin 11)
    { toFun := finToUK
      invFun := uKToFin
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private abbrev UΓ : UK → Type
  | .mem => Option Bool
  | .memTmp => Option Bool
  | _ => Bool

private inductive UVar where
  | init | b0 | b1 | sep
  deriving DecidableEq

private instance : Fintype UVar :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | ⟨0, _⟩ => .init | ⟨1, _⟩ => .b0 | ⟨2, _⟩ => .b1 | ⟨3, _⟩ => .sep
      invFun := fun | .init => 0 | .b0 => 1 | .b1 => 2 | .sep => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun v => by cases v <;> rfl }

private def uVarOfBoolOpt : Option Bool → UVar
  | none => .init
  | some false => .b0
  | some true => .b1

private def uVarOfMemOpt : Option (Option Bool) → UVar
  | none => .init
  | some none => .sep
  | some (some false) => .b0
  | some (some true) => .b1

private def uVarIsTrue : UVar → Bool
  | .b1 => true
  | _ => false

private def uVarIsSome : UVar → Bool
  | .init => false
  | _ => true

private def uVarIsSep : UVar → Bool
  | .sep => true
  | _ => false

private inductive UΛ where
  | unpackY
  | revY
  | unpackW
  | parseNumStacks
  | parseProg
  | parseProgSkipU (r : Fin 4)
  | parseX
  | parseM
  | checkPushW
  | pushX
  | clearM
  | simStep
  | fetchInstr
  | fetchSkipU (r : Fin 4)
  | execInstr
  | copyToPC
  | copyKForPush
  | copyNextForPush
  | doPush
  | copyKForPop
  | doPop
  | popSkip1
  | popSkip2a
  | popSkip2b
  | revProg (ret : Fin 3)
  | seekMem (isPop : Bool)
  | revMem (ret : Fin 4)
  | drain (acc : Bool) (idx : Fin 11)
  deriving DecidableEq

private def uΛList : List UΛ :=
  [.unpackY, .revY, .unpackW, .parseNumStacks, .parseProg, .parseX, .parseM,
   .checkPushW, .pushX, .clearM, .simStep, .fetchInstr, .execInstr, .copyToPC,
   .copyKForPush, .copyNextForPush, .doPush, .copyKForPop, .doPop,
   .popSkip1, .popSkip2a, .popSkip2b] ++
  ((List.finRange 4).map UΛ.parseProgSkipU) ++
  ((List.finRange 4).map UΛ.fetchSkipU) ++
  ((List.finRange 3).map UΛ.revProg) ++
  ([false, true].map UΛ.seekMem) ++
  ((List.finRange 4).map UΛ.revMem) ++
  (([false, true].flatMap fun b =>
    (List.finRange 11).map (UΛ.drain b)))

private instance : Fintype UΛ :=
  Fintype.ofList uΛList (by
    intro x
    cases x <;> simp [uΛList])

private def uDrainNext (acc : Bool) (i : Fin 11) : TM2.Stmt UΓ UΛ UVar :=
  if h : i.val + 1 < 11 then
    goto (fun _ => .drain acc ⟨i.val + 1, h⟩)
  else
    push .io (fun _ => acc) (load (fun _ => .init) halt)

private def uProg : UΛ → TM2.Stmt UΓ UΛ UVar
  | .unpackY =>
    pop .io (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (pop .io (fun _ _ => .init)
          (pop .io (fun _ _ => .init)
            (pop .io (fun _ o => uVarOfBoolOpt o)
              (push .xRev uVarIsTrue
                (pop .io (fun _ _ => .init)
                  (pop .io (fun _ _ => .init) (goto (fun _ => .unpackY))))))))
        (goto (fun _ => .revY)))
  | .revY =>
    pop .xRev (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (push .y uVarIsTrue (goto (fun _ => .revY)))
        (goto (fun _ => .unpackW)))
  | .unpackW =>
    pop .io (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (pop .io (fun _ o => uVarOfBoolOpt o)
          (push .w uVarIsTrue
            (pop .io (fun _ _ => .init) (goto (fun _ => .unpackW)))))
        (goto (fun _ => .parseNumStacks)))
  | .parseNumStacks =>
    pop .y (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (branch uVarIsTrue
          (push .mem (fun _ => none) (goto (fun _ => .parseNumStacks)))
          (push .mem (fun _ => none) (goto (fun _ => .parseProg))))
        (goto (fun _ => .drain false 0)))
  | .parseProg =>
    pop .y (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (branch uVarIsTrue
          (push .progTmp (fun _ => true)
            (pop .y (fun _ o => uVarOfBoolOpt o)
              (branch uVarIsSome
                (branch uVarIsTrue
                  (push .progTmp (fun _ => true)
                    (pop .y (fun _ o => uVarOfBoolOpt o)
                      (branch uVarIsSome
                        (branch uVarIsTrue
                          (push .progTmp (fun _ => true) (goto (fun _ => .parseProgSkipU 3)))
                          (push .progTmp (fun _ => false)
                            (pop .y (fun _ o => uVarOfBoolOpt o)
                              (branch uVarIsSome
                                (push .progTmp uVarIsTrue (goto (fun _ => .parseProgSkipU 1)))
                                (goto (fun _ => .drain false 0))))))
                        (goto (fun _ => .drain false 0)))))
                  (push .progTmp (fun _ => false)
                    (pop .y (fun _ o => uVarOfBoolOpt o)
                      (branch uVarIsSome
                        (branch uVarIsTrue
                          (push .progTmp (fun _ => true) (goto (fun _ => .parseProgSkipU 0)))
                          (push .progTmp (fun _ => false)
                            (pop .y (fun _ o => uVarOfBoolOpt o)
                              (branch uVarIsSome
                                (push .progTmp uVarIsTrue (goto (fun _ => .parseProg)))
                                (goto (fun _ => .drain false 0))))))
                        (goto (fun _ => .drain false 0))))))
                (goto (fun _ => .drain false 0)))))
          (push .progTmp (fun _ => false) (goto (fun _ => .revProg 0))))
        (goto (fun _ => .drain false 0)))
  | .parseProgSkipU r =>
    pop .y (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (branch uVarIsTrue
          (push .progTmp (fun _ => true) (goto (fun _ => .parseProgSkipU r)))
          (push .progTmp (fun _ => false)
            (match r with
             | ⟨0, _⟩ => goto (fun _ => .parseProg)
             | ⟨1, _⟩ => goto (fun _ => .parseProgSkipU 0)
             | ⟨2, _⟩ => goto (fun _ => .parseProgSkipU 1)
             | ⟨3, _⟩ => goto (fun _ => .parseProgSkipU 2))))
        (goto (fun _ => .drain false 0)))
  | .parseX =>
    pop .y (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (branch uVarIsTrue
          (pop .y (fun _ o => uVarOfBoolOpt o)
            (branch uVarIsSome
              (push .xRev uVarIsTrue (goto (fun _ => .parseX)))
              (goto (fun _ => .drain false 0))))
          (goto (fun _ => .parseM)))
        (goto (fun _ => .drain false 0)))
  | .parseM =>
    pop .y (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (branch uVarIsTrue
          (push .m (fun _ => true) (goto (fun _ => .parseM)))
          (goto (fun _ => .checkPushW)))
        (goto (fun _ => .drain false 0)))
  | .checkPushW =>
    pop .w (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (push .mem (fun _ => some false)
          (push .mem (fun v => some (uVarIsTrue v))
            (push .mem (fun _ => some true)
              (pop .m (fun _ o => uVarOfBoolOpt o)
                (branch uVarIsSome
                  (goto (fun _ => .checkPushW))
                  (goto (fun _ => .drain false 0)))))))
        (push .mem (fun _ => some false) (goto (fun _ => .pushX))))
  | .pushX =>
    pop .xRev (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (push .mem (fun _ => some false)
          (push .mem (fun _ => some true)
            (push .mem (fun v => some (uVarIsTrue v))
              (push .mem (fun _ => some true)
                (push .mem (fun _ => some true)
                  (push .mem (fun _ => some true) (goto (fun _ => .pushX))))))))
        (goto (fun _ => .clearM)))
  | .clearM =>
    pop .m (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (goto (fun _ => .clearM))
        (goto (fun _ => .simStep)))
  | .simStep =>
    pop .y (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (goto (fun _ => .fetchInstr))
        (goto (fun _ => .drain false 0)))
  | .fetchInstr =>
    pop .pc (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (pop .prog (fun _ o => uVarOfBoolOpt o)
          (branch uVarIsTrue
            (push .progTmp (fun _ => true)
              (pop .prog (fun _ o => uVarOfBoolOpt o)
                (branch uVarIsTrue
                  (push .progTmp (fun _ => true)
                    (pop .prog (fun _ o => uVarOfBoolOpt o)
                      (branch uVarIsTrue
                        (push .progTmp (fun _ => true) (goto (fun _ => .fetchSkipU 3)))
                        (push .progTmp (fun _ => false)
                          (pop .prog (fun _ o => uVarOfBoolOpt o)
                            (push .progTmp uVarIsTrue (goto (fun _ => .fetchSkipU 1))))))))
                  (push .progTmp (fun _ => false)
                    (pop .prog (fun _ o => uVarOfBoolOpt o)
                      (branch uVarIsTrue
                        (push .progTmp (fun _ => true) (goto (fun _ => .fetchSkipU 0)))
                        (push .progTmp (fun _ => false)
                          (pop .prog (fun _ o => uVarOfBoolOpt o)
                            (push .progTmp uVarIsTrue (goto (fun _ => .fetchInstr)))))))))))
            (goto (fun _ => .drain false 0))))
        (goto (fun _ => .execInstr)))
  | .fetchSkipU r =>
    pop .prog (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (push .progTmp (fun _ => true) (goto (fun _ => .fetchSkipU r)))
        (push .progTmp (fun _ => false)
          (match r with
           | ⟨0, _⟩ => goto (fun _ => .fetchInstr)
           | ⟨1, _⟩ => goto (fun _ => .fetchSkipU 0)
           | ⟨2, _⟩ => goto (fun _ => .fetchSkipU 1)
           | ⟨3, _⟩ => goto (fun _ => .fetchSkipU 2))))
  | .execInstr =>
    pop .prog (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (push .progTmp (fun _ => true)
          (pop .prog (fun _ o => uVarOfBoolOpt o)
            (branch uVarIsTrue
              (push .progTmp (fun _ => true)
                (pop .prog (fun _ o => uVarOfBoolOpt o)
                  (branch uVarIsTrue
                    (push .progTmp (fun _ => true) (goto (fun _ => .copyKForPop)))
                    (push .progTmp (fun _ => false)
                      (pop .prog (fun _ o => uVarOfBoolOpt o)
                        (push .progTmp uVarIsTrue
                          (push .w uVarIsTrue (goto (fun _ => .copyKForPush)))))))))
              (push .progTmp (fun _ => false)
                (pop .prog (fun _ o => uVarOfBoolOpt o)
                  (branch uVarIsTrue
                    (push .progTmp (fun _ => true) (goto (fun _ => .copyToPC)))
                    (push .progTmp (fun _ => false)
                      (pop .prog (fun _ o => uVarOfBoolOpt o)
                        (branch uVarIsTrue
                          (goto (fun _ => .drain true 0))
                          (goto (fun _ => .drain false 0)))))))))))
        (goto (fun _ => .drain false 0)))
  | .copyToPC =>
    pop .prog (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (push .progTmp (fun _ => true) (push .pc (fun _ => true) (goto (fun _ => .copyToPC))))
        (push .progTmp (fun _ => false) (goto (fun _ => .revProg 1))))
  | .copyKForPush =>
    pop .prog (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (push .progTmp (fun _ => true)
          (push .pcTmp (fun _ => true) (goto (fun _ => .copyKForPush))))
        (push .progTmp (fun _ => false) (goto (fun _ => .copyNextForPush))))
  | .copyNextForPush =>
    pop .prog (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (push .progTmp (fun _ => true)
          (push .pc (fun _ => true) (goto (fun _ => .copyNextForPush))))
        (push .progTmp (fun _ => false) (goto (fun _ => .revProg 2))))
  | .doPush =>
    peek .mem (fun _ o => uVarOfMemOpt o)
      (branch uVarIsSome
        (pop .w (fun _ o => uVarOfBoolOpt o)
          (push .mem (fun v => some (uVarIsTrue v)) (goto (fun _ => .revMem 0))))
        (goto (fun _ => .drain false 0)))
  | .copyKForPop =>
    pop .prog (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (push .progTmp (fun _ => true)
          (push .pcTmp (fun _ => true) (goto (fun _ => .copyKForPop))))
        (push .progTmp (fun _ => false) (goto (fun _ => .seekMem true))))
  | .doPop =>
    pop .mem (fun _ o => uVarOfMemOpt o)
      (branch uVarIsSome
        (branch uVarIsSep
          (push .mem (fun _ => none) (goto (fun _ => .revMem 1)))
          (branch uVarIsTrue
            (goto (fun _ => .revMem 3))
            (goto (fun _ => .revMem 2))))
        (goto (fun _ => .drain false 0)))
  | .popSkip1 =>
    pop .prog (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (push .progTmp (fun _ => true) (goto (fun _ => .popSkip1)))
        (push .progTmp (fun _ => false) (goto (fun _ => .copyToPC))))
  | .popSkip2a =>
    pop .prog (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (push .progTmp (fun _ => true) (goto (fun _ => .popSkip2a)))
        (push .progTmp (fun _ => false) (goto (fun _ => .popSkip2b))))
  | .popSkip2b =>
    pop .prog (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsTrue
        (push .progTmp (fun _ => true) (goto (fun _ => .popSkip2b)))
        (push .progTmp (fun _ => false) (goto (fun _ => .copyToPC))))
  | .revProg ret =>
    pop .progTmp (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (push .prog uVarIsTrue (goto (fun _ => .revProg ret)))
        (match ret with
         | ⟨0, _⟩ => goto (fun _ => .parseX)
         | ⟨1, _⟩ => goto (fun _ => .simStep)
         | ⟨2, _⟩ => goto (fun _ => .seekMem false)))
  | .seekMem isPop =>
    peek .pcTmp (fun _ o => uVarOfBoolOpt o)
      (branch uVarIsSome
        (pop .mem (fun _ o => uVarOfMemOpt o)
          (branch uVarIsSome
            (branch uVarIsSep
              (push .memTmp (fun _ => none)
                (pop .pcTmp (fun _ _ => .init) (goto (fun _ => .seekMem isPop))))
              (push .memTmp (fun v => some (uVarIsTrue v)) (goto (fun _ => .seekMem isPop))))
            (goto (fun _ => .drain false 0))))
        (goto (fun _ => if isPop then .doPop else .doPush)))
  | .revMem ret =>
    pop .memTmp (fun _ o => uVarOfMemOpt o)
      (branch uVarIsSome
        (branch uVarIsSep
          (push .mem (fun _ => none) (goto (fun _ => .revMem ret)))
          (push .mem (fun v => some (uVarIsTrue v)) (goto (fun _ => .revMem ret))))
        (match ret with
         | ⟨0, _⟩ => goto (fun _ => .simStep)
         | ⟨1, _⟩ => goto (fun _ => .copyToPC)
         | ⟨2, _⟩ => goto (fun _ => .popSkip1)
         | ⟨3, _⟩ => goto (fun _ => .popSkip2a)))
  | .drain acc i =>
    match i with
    | ⟨0, _⟩ => pop .io (fun _ o => uVarOfBoolOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 0)) (uDrainNext acc 0))
    | ⟨1, _⟩ => pop .y (fun _ o => uVarOfBoolOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 1)) (uDrainNext acc 1))
    | ⟨2, _⟩ => pop .w (fun _ o => uVarOfBoolOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 2)) (uDrainNext acc 2))
    | ⟨3, _⟩ => pop .prog (fun _ o => uVarOfBoolOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 3)) (uDrainNext acc 3))
    | ⟨4, _⟩ => pop .progTmp (fun _ o => uVarOfBoolOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 4)) (uDrainNext acc 4))
    | ⟨5, _⟩ => pop .pc (fun _ o => uVarOfBoolOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 5)) (uDrainNext acc 5))
    | ⟨6, _⟩ => pop .pcTmp (fun _ o => uVarOfBoolOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 6)) (uDrainNext acc 6))
    | ⟨7, _⟩ => pop .mem (fun _ o => uVarOfMemOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 7)) (uDrainNext acc 7))
    | ⟨8, _⟩ => pop .memTmp (fun _ o => uVarOfMemOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 8)) (uDrainNext acc 8))
    | ⟨9, _⟩ => pop .xRev (fun _ o => uVarOfBoolOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 9)) (uDrainNext acc 9))
    | ⟨10, _⟩ => pop .m (fun _ o => uVarOfBoolOpt o)
        (branch uVarIsSome (goto (fun _ => .drain acc 10)) (uDrainNext acc 10))

private instance : Fintype (UΓ UK.io) := inferInstanceAs (Fintype Bool)

private def uTM : FinTM2 where
  K := UK
  k₀ := .io
  k₁ := .io
  Γ := UΓ
  Λ := UΛ
  main := .unpackY
  σ := UVar
  initialState := .init
  m := uProg

private def mkUStk (io y w prog progTmp pc pcTmp xRev m : List Bool)
    (mem memTmp : List (Option Bool)) : ∀ k : UK, List (UΓ k)
  | .io => io
  | .y => y
  | .w => w
  | .prog => prog
  | .progTmp => progTmp
  | .pc => pc
  | .pcTmp => pcTmp
  | .mem => mem
  | .memTmp => memTmp
  | .xRev => xRev
  | .m => m

private def mkUCfg (l : Option UΛ) (v : UVar)
    (io y w prog progTmp pc pcTmp xRev m : List Bool)
    (mem memTmp : List (Option Bool)) : uTM.Cfg :=
  ⟨l, v, mkUStk io y w prog progTmp pc pcTmp xRev m mem memTmp⟩

private lemma upd_io (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List Bool) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .io s =
      mkUStk s y w pr pt pc pct xr m me mt := by funext k; cases k <;> rfl
private lemma upd_y (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List Bool) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .y s =
      mkUStk io s w pr pt pc pct xr m me mt := by funext k; cases k <;> rfl
private lemma upd_w (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List Bool) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .w s =
      mkUStk io y s pr pt pc pct xr m me mt := by funext k; cases k <;> rfl
private lemma upd_prog (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List Bool) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .prog s =
      mkUStk io y w s pt pc pct xr m me mt := by funext k; cases k <;> rfl
private lemma upd_progTmp (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List Bool) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .progTmp s =
      mkUStk io y w pr s pc pct xr m me mt := by funext k; cases k <;> rfl
private lemma upd_pc (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List Bool) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .pc s =
      mkUStk io y w pr pt s pct xr m me mt := by funext k; cases k <;> rfl
private lemma upd_pcTmp (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List Bool) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .pcTmp s =
      mkUStk io y w pr pt pc s xr m me mt := by funext k; cases k <;> rfl
private lemma upd_mem (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List (Option Bool)) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .mem s =
      mkUStk io y w pr pt pc pct xr m s mt := by funext k; cases k <;> rfl
private lemma upd_memTmp (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List (Option Bool)) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .memTmp s =
      mkUStk io y w pr pt pc pct xr m me s := by funext k; cases k <;> rfl
private lemma upd_xRev (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List Bool) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .xRev s =
      mkUStk io y w pr pt pc pct s m me mt := by funext k; cases k <;> rfl
private lemma upd_m (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (s : List Bool) :
    Function.update (mkUStk io y w pr pt pc pct xr m me mt) .m s =
      mkUStk io y w pr pt pc pct xr s me mt := by funext k; cases k <;> rfl

private lemma uTM_initList (s : List Bool) :
    initList uTM s = mkUCfg (some .unpackY) .init s [] [] [] [] [] [] [] [] [] [] := by
  simp only [initList, uTM, mkUCfg]
  congr 1
  funext k; cases k <;> rfl

private lemma uTM_haltList (s : List Bool) :
    haltList uTM s = mkUCfg none .init s [] [] [] [] [] [] [] [] [] [] := by
  simp only [haltList, uTM, mkUCfg]
  congr 1
  funext k; cases k <;> rfl

private lemma uStep_mk (l : UΛ) (v : UVar)
    (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool))
    (l' : Option UΛ) (v' : UVar)
    (io' y' w' pr' pt' pc' pct' xr' m' : List Bool) (me' mt' : List (Option Bool))
    (h : TM2.stepAux (uProg l) v (mkUStk io y w pr pt pc pct xr m me mt) =
         ⟨l', v', mkUStk io' y' w' pr' pt' pc' pct' xr' m' me' mt'⟩) :
    uTM.step (mkUCfg (some l) v io y w pr pt pc pct xr m me mt) =
      some (mkUCfg l' v' io' y' w' pr' pt' pc' pct' xr' m' me' mt') :=
  congrArg some h

private lemma uStep_halt (l : UΛ) (v : UVar)
    (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) (acc : Bool)
    (h : TM2.stepAux (uProg l) v (mkUStk io y w pr pt pc pct xr m me mt) =
         ⟨none, .init, mkUStk [acc] [] [] [] [] [] [] [] [] [] []⟩) :
    uTM.step (mkUCfg (some l) v io y w pr pt pc pct xr m me mt) =
      some (haltList uTM [acc]) :=
  (congrArg some h).trans (congrArg some (uTM_haltList [acc]).symm)

private lemma bitEncode_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]

private def encodeStacks (stks : List (List Bool)) : List (Option Bool) :=
  stks.flatMap (fun s => s.map some ++ [none])

private lemma encodeStacks_append (s₁ s₂ : List (List Bool)) :
    encodeStacks (s₁ ++ s₂) = encodeStacks s₁ ++ encodeStacks s₂ :=
  List.flatMap_append

private lemma encodeStacks_replicate_nil (n : ℕ) :
    encodeStacks (List.replicate n []) = List.replicate n none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [encodeStacks, List.replicate_succ, List.flatMap_cons, List.map_nil, List.nil_append,
      List.singleton_append]
    exact congrArg (none :: ·) ih

private lemma encodeStacks_cons (s : List Bool) (rest : List (List Bool)) :
    encodeStacks (s :: rest) = s.map some ++ [none] ++ encodeStacks rest := by
  simp [encodeStacks, List.append_assoc]

private lemma uVarIsTrue_ofBoolOpt (b : Bool) : uVarIsTrue (uVarOfBoolOpt (some b)) = b := by
  cases b <;> rfl

private lemma uVarIsSome_ofBoolOpt (b : Bool) : uVarIsSome (uVarOfBoolOpt (some b)) = true := by
  cases b <;> rfl

private lemma uVarIsTrue_ofMemOpt (b : Bool) : uVarIsTrue (uVarOfMemOpt (some (some b))) = b := by
  cases b <;> rfl

private lemma uVarIsSome_ofMemOpt (o : Option Bool) : uVarIsSome (uVarOfMemOpt (some o)) = true := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/- Section 3A: Drain, Unpack, Rewind, and Parse lemmas for uTM -/

private def runDrain_10 (acc : Bool) (v : UVar) (m : List Bool) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 10)) v [] [] [] [] [] [] [] [] m [] [])
      (some (haltList uTM [acc])) (m.length + 1) := by
  induction m generalizing v with
  | nil =>
    apply evals_step
    apply uStep_halt
    simp [uProg, uDrainNext, mkUStk, upd_m, upd_io, uVarOfBoolOpt, uVarIsSome]
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 10)) v [] [] [] [] [] [] [] [] (b :: t) [] [])
        (some (mkUCfg (some (.drain acc 10)) (uVarOfBoolOpt (some b)) [] [] [] [] [] [] [] [] t [] [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_m, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain_9 (acc : Bool) (v : UVar) (xr m : List Bool) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 9)) v [] [] [] [] [] [] [] xr m [] [])
      (some (haltList uTM [acc])) (xr.length + m.length + 2) := by
  induction xr generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 9)) v [] [] [] [] [] [] [] [] m [] [])
        (some (mkUCfg (some (.drain acc 10)) .init [] [] [] [] [] [] [] [] m [] [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_xRev, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_10 acc .init m)) (by simp; omega)
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 9)) v [] [] [] [] [] [] [] (b :: t) m [] [])
        (some (mkUCfg (some (.drain acc 9)) (uVarOfBoolOpt (some b)) [] [] [] [] [] [] [] t m [] [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_xRev, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain_8 (acc : Bool) (v : UVar) (xr m : List Bool) (mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 8)) v [] [] [] [] [] [] [] xr m [] mt)
      (some (haltList uTM [acc])) (mt.length + xr.length + m.length + 3) := by
  induction mt generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 8)) v [] [] [] [] [] [] [] xr m [] [])
        (some (mkUCfg (some (.drain acc 9)) .init [] [] [] [] [] [] [] xr m [] [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_memTmp, uVarOfMemOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_9 acc .init xr m)) (by simp; omega)
  | cons o t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 8)) v [] [] [] [] [] [] [] xr m [] (o :: t))
        (some (mkUCfg (some (.drain acc 8)) (uVarOfMemOpt (some o)) [] [] [] [] [] [] [] xr m [] t)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_memTmp, uVarIsSome_ofMemOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain_7 (acc : Bool) (v : UVar) (xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 7)) v [] [] [] [] [] [] [] xr m me mt)
      (some (haltList uTM [acc])) (me.length + mt.length + xr.length + m.length + 4) := by
  induction me generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 7)) v [] [] [] [] [] [] [] xr m [] mt)
        (some (mkUCfg (some (.drain acc 8)) .init [] [] [] [] [] [] [] xr m [] mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_mem, uVarOfMemOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_8 acc .init xr m mt)) (by simp; omega)
  | cons o t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 7)) v [] [] [] [] [] [] [] xr m (o :: t) mt)
        (some (mkUCfg (some (.drain acc 7)) (uVarOfMemOpt (some o)) [] [] [] [] [] [] [] xr m t mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_mem, uVarIsSome_ofMemOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain_6 (acc : Bool) (v : UVar) (pct xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 6)) v [] [] [] [] [] [] pct xr m me mt)
      (some (haltList uTM [acc])) (pct.length + me.length + mt.length + xr.length + m.length + 5) := by
  induction pct generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 6)) v [] [] [] [] [] [] [] xr m me mt)
        (some (mkUCfg (some (.drain acc 7)) .init [] [] [] [] [] [] [] xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_pcTmp, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_7 acc .init xr m me mt)) (by simp; omega)
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 6)) v [] [] [] [] [] [] (b :: t) xr m me mt)
        (some (mkUCfg (some (.drain acc 6)) (uVarOfBoolOpt (some b)) [] [] [] [] [] [] t xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_pcTmp, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain_5 (acc : Bool) (v : UVar) (pc pct xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 5)) v [] [] [] [] [] pc pct xr m me mt)
      (some (haltList uTM [acc])) (pc.length + pct.length + me.length + mt.length + xr.length + m.length + 6) := by
  induction pc generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 5)) v [] [] [] [] [] [] pct xr m me mt)
        (some (mkUCfg (some (.drain acc 6)) .init [] [] [] [] [] [] pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_pc, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_6 acc .init pct xr m me mt)) (by simp; omega)
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 5)) v [] [] [] [] [] (b :: t) pct xr m me mt)
        (some (mkUCfg (some (.drain acc 5)) (uVarOfBoolOpt (some b)) [] [] [] [] [] t pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_pc, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain_4 (acc : Bool) (v : UVar) (pt pc pct xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 4)) v [] [] [] [] pt pc pct xr m me mt)
      (some (haltList uTM [acc])) (pt.length + pc.length + pct.length + me.length + mt.length + xr.length + m.length + 7) := by
  induction pt generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 4)) v [] [] [] [] [] pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 5)) .init [] [] [] [] [] pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_progTmp, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_5 acc .init pc pct xr m me mt)) (by simp; omega)
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 4)) v [] [] [] [] (b :: t) pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 4)) (uVarOfBoolOpt (some b)) [] [] [] [] t pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_progTmp, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain_3 (acc : Bool) (v : UVar) (pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 3)) v [] [] [] pr pt pc pct xr m me mt)
      (some (haltList uTM [acc])) (pr.length + pt.length + pc.length + pct.length + me.length + mt.length + xr.length + m.length + 8) := by
  induction pr generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 3)) v [] [] [] [] pt pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 4)) .init [] [] [] [] pt pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_prog, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_4 acc .init pt pc pct xr m me mt)) (by simp; omega)
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 3)) v [] [] [] (b :: t) pt pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 3)) (uVarOfBoolOpt (some b)) [] [] [] t pt pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_prog, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain_2 (acc : Bool) (v : UVar) (w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 2)) v [] [] w pr pt pc pct xr m me mt)
      (some (haltList uTM [acc])) (w.length + pr.length + pt.length + pc.length + pct.length + me.length + mt.length + xr.length + m.length + 9) := by
  induction w generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 2)) v [] [] [] pr pt pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 3)) .init [] [] [] pr pt pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_w, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_3 acc .init pr pt pc pct xr m me mt)) (by simp; omega)
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 2)) v [] [] (b :: t) pr pt pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 2)) (uVarOfBoolOpt (some b)) [] [] t pr pt pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_w, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain_1 (acc : Bool) (v : UVar) (y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 1)) v [] y w pr pt pc pct xr m me mt)
      (some (haltList uTM [acc])) (y.length + w.length + pr.length + pt.length + pc.length + pct.length + me.length + mt.length + xr.length + m.length + 10) := by
  induction y generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 1)) v [] [] w pr pt pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 2)) .init [] [] w pr pt pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_2 acc .init w pr pt pc pct xr m me mt)) (by simp; omega)
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 1)) v [] (b :: t) w pr pt pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 1)) (uVarOfBoolOpt (some b)) [] t w pr pt pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_y, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runDrain (acc : Bool) (v : UVar)
    (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.drain acc 0)) v io y w pr pt pc pct xr m me mt)
      (some (haltList uTM [acc]))
      (io.length + y.length + w.length + pr.length + pt.length + pc.length + pct.length +
        me.length + mt.length + xr.length + m.length + 11) := by
  induction io generalizing v with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 0)) v [] y w pr pt pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 1)) .init [] y w pr pt pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, uDrainNext, mkUStk, upd_io, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain_1 acc .init y w pr pt pc pct xr m me mt)) (by simp; omega)
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.drain acc 0)) v (b :: t) y w pr pt pc pct xr m me mt)
        (some (mkUCfg (some (.drain acc 0)) (uVarOfBoolOpt (some b)) t y w pr pt pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_io, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

private def runUnpackY (v : UVar) (y rest xr : List Bool) :
    EvalsToInTime uTM.step
      (mkUCfg (some .unpackY) v (delimit (bitEncode y) ++ rest) [] [] [] [] [] [] xr [] [] [])
      (some (mkUCfg (some .revY) .b0 rest [] [] [] [] [] [] (y.reverse ++ xr) [] [] []))
      (y.length + 1) := by
  induction y generalizing v xr with
  | nil =>
    apply evals_step
    apply uStep_mk
    simp [delimit_bitEncode_nil, uProg, mkUStk, upd_io, uVarOfBoolOpt, uVarIsTrue]
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .unpackY) v (delimit (bitEncode (b :: t)) ++ rest) [] [] [] [] [] [] xr [] [] [])
        (some (mkUCfg (some .unpackY) .init (delimit (bitEncode t) ++ rest) [] [] [] [] [] [] (b :: xr) [] [] [])) 1 := by
      apply evals_step
      apply uStep_mk
      cases b <;> simp [delimit_bitEncode_cons, uProg, mkUStk, upd_io, upd_xRev,
        uVarOfBoolOpt, uVarIsTrue]
    have h2 := ih .init (b :: xr)
    rw [show t.reverse ++ (b :: xr) = (b :: t).reverse ++ xr by simp] at h2
    exact evals_weaken (evals_chain h1 h2) (by simp; omega)

private def runRevY (v : UVar) (io xr yAcc : List Bool) :
    EvalsToInTime uTM.step
      (mkUCfg (some .revY) v io yAcc [] [] [] [] [] xr [] [] [])
      (some (mkUCfg (some .unpackW) .init io (xr.reverse ++ yAcc) [] [] [] [] [] [] [] [] []))
      (xr.length + 1) := by
  induction xr generalizing v yAcc with
  | nil =>
    apply evals_step
    apply uStep_mk
    simp [uProg, mkUStk, upd_xRev, uVarOfBoolOpt, uVarIsSome]
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .revY) v io yAcc [] [] [] [] [] (b :: t) [] [] [])
        (some (mkUCfg (some .revY) (uVarOfBoolOpt (some b)) io (b :: yAcc) [] [] [] [] [] t [] [] [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_xRev, upd_y, uVarIsSome_ofBoolOpt, uVarIsTrue_ofBoolOpt]
    have h2 := ih (uVarOfBoolOpt (some b)) (b :: yAcc)
    rw [show t.reverse ++ (b :: yAcc) = (b :: t).reverse ++ yAcc by simp] at h2
    exact evals_weaken (evals_chain h1 h2) (by simp; omega)

private def runUnpackW (v : UVar) (y w wAcc : List Bool) :
    EvalsToInTime uTM.step
      (mkUCfg (some .unpackW) v (bitEncode w) y wAcc [] [] [] [] [] [] [] [])
      (some (mkUCfg (some .parseNumStacks) .init [] y (w.reverse ++ wAcc) [] [] [] [] [] [] [] []))
      (w.length + 1) := by
  induction w generalizing v wAcc with
  | nil =>
    apply evals_step
    apply uStep_mk
    simp [bitEncode_list_nil, uProg, mkUStk, upd_io, uVarOfBoolOpt, uVarIsSome]
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .unpackW) v (bitEncode (b :: t)) y wAcc [] [] [] [] [] [] [] [])
        (some (mkUCfg (some .unpackW) .init (bitEncode t) y (b :: wAcc) [] [] [] [] [] [] [] [])) 1 := by
      apply evals_step
      apply uStep_mk
      cases b <;> simp [bitEncode_list_cons, uProg, mkUStk, upd_io, upd_w,
        uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
    have h2 := ih .init (b :: wAcc)
    rw [show t.reverse ++ (b :: wAcc) = (b :: t).reverse ++ wAcc by simp] at h2
    exact evals_weaken (evals_chain h1 h2) (by simp; omega)

private def uRevProgTarget : Fin 3 → UΛ
  | ⟨0, _⟩ => .parseX
  | ⟨1, _⟩ => .simStep
  | ⟨2, _⟩ => .seekMem false

private def runRevProg (ret : Fin 3) (v : UVar)
    (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.revProg ret)) v io y w pr pt pc pct xr m me mt)
      (some (mkUCfg (some (uRevProgTarget ret)) .init io y w (pt.reverse ++ pr) [] pc pct xr m me mt))
      (pt.length + 1) := by
  induction pt generalizing v pr with
  | nil =>
    apply evals_step
    apply uStep_mk
    fin_cases ret <;> simp [uProg, uRevProgTarget, mkUStk, upd_progTmp, uVarOfBoolOpt, uVarIsSome]
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.revProg ret)) v io y w pr (b :: t) pc pct xr m me mt)
        (some (mkUCfg (some (.revProg ret)) (uVarOfBoolOpt (some b)) io y w (b :: pr) t pc pct xr m me mt)) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_progTmp, upd_prog, uVarIsSome_ofBoolOpt, uVarIsTrue_ofBoolOpt]
    have h2 := ih (uVarOfBoolOpt (some b)) (b :: pr)
    rw [show t.reverse ++ (b :: pr) = (b :: t).reverse ++ pr by simp] at h2
    exact evals_weaken (evals_chain h1 h2) (by simp; omega)

private def uRevMemTarget : Fin 4 → UΛ
  | ⟨0, _⟩ => .simStep
  | ⟨1, _⟩ => .copyToPC
  | ⟨2, _⟩ => .popSkip1
  | ⟨3, _⟩ => .popSkip2a

private def runRevMem (ret : Fin 4) (v : UVar)
    (io y w pr pt pc pct xr m : List Bool) (me mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.revMem ret)) v io y w pr pt pc pct xr m me mt)
      (some (mkUCfg (some (uRevMemTarget ret)) .init io y w pr pt pc pct xr m (mt.reverse ++ me) []))
      (mt.length + 1) := by
  induction mt generalizing v me with
  | nil =>
    apply evals_step
    apply uStep_mk
    fin_cases ret <;> simp [uProg, uRevMemTarget, mkUStk, upd_memTmp, uVarOfMemOpt, uVarIsSome]
  | cons o t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.revMem ret)) v io y w pr pt pc pct xr m me (o :: t))
        (some (mkUCfg (some (.revMem ret)) (uVarOfMemOpt (some o)) io y w pr pt pc pct xr m (o :: me) t)) 1 := by
      apply evals_step
      apply uStep_mk
      cases o with
      | none => simp [uProg, mkUStk, upd_memTmp, upd_mem, uVarOfMemOpt, uVarIsSome, uVarIsSep]
      | some b =>
        cases b <;> simp [uProg, mkUStk, upd_memTmp, upd_mem, uVarOfMemOpt, uVarIsSome, uVarIsSep, uVarIsTrue]
    have h2 := ih (uVarOfMemOpt (some o)) (o :: me)
    rw [show t.reverse ++ (o :: me) = (o :: t).reverse ++ me by simp] at h2
    exact evals_weaken (evals_chain h1 h2) (by simp; omega)

/- Parsing y on uTM -/

private def runParseNumStacks_some (v : UVar) (n : ℕ) (rest w : List Bool) (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .parseNumStacks) v [] (unary n ++ rest) w [] [] [] [] [] [] me [])
      (some (mkUCfg (some .parseProg) .b0 [] rest w [] [] [] [] [] [] (List.replicate (n + 1) none ++ me) []))
      (n + 1) := by
  induction n generalizing v me with
  | zero =>
    apply evals_step
    apply uStep_mk
    simp [unary, uProg, mkUStk, upd_y, upd_mem, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
  | succ n ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .parseNumStacks) v [] (unary (n + 1) ++ rest) w [] [] [] [] [] [] me [])
        (some (mkUCfg (some .parseNumStacks) .b1 [] (unary n ++ rest) w [] [] [] [] [] [] (none :: me) [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_y, upd_mem,
        uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
    have h2 := ih .b1 (none :: me)
    have hme_eq : List.replicate (n + 1) none ++ (none :: me) = List.replicate (n + 1 + 1) none ++ me := by
      rw [List.replicate_succ' (n := n + 1), List.append_assoc]
      rfl
    rw [hme_eq] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runParseNumStacks_none (v : UVar) (y w : List Bool) (me : List (Option Bool))
    (h : parseUnary y = none) :
    EvalsToInTime uTM.step
      (mkUCfg (some .parseNumStacks) v [] y w [] [] [] [] [] [] me [])
      (some (haltList uTM [false])) (2 * y.length + w.length + me.length + 12) := by
  induction y generalizing v me with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .parseNumStacks) v [] [] w [] [] [] [] [] [] me [])
        (some (mkUCfg (some (.drain false 0)) .init [] [] w [] [] [] [] [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w [] [] [] [] [] [] me []))
      (by simp; omega)
  | cons b t ih =>
    cases b with
    | false => simp [parseUnary] at h
    | true =>
      have ht : parseUnary t = none := by
        simp only [parseUnary, Option.map_eq_none_iff] at h
        exact h
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .parseNumStacks) v [] (true :: t) w [] [] [] [] [] [] me [])
          (some (mkUCfg (some .parseNumStacks) .b1 [] t w [] [] [] [] [] [] (none :: me) [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_y, upd_mem, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      exact evals_weaken (evals_chain h1 (ih .b1 (none :: me) ht)) (by simp; omega)

private def parseProgSkipNext : Fin 4 → UΛ
  | ⟨0, _⟩ => .parseProg
  | ⟨1, _⟩ => .parseProgSkipU 0
  | ⟨2, _⟩ => .parseProgSkipU 1
  | ⟨3, _⟩ => .parseProgSkipU 2

private def runParseProgSkipU_one_some (r : Fin 4) (v : UVar) (n : ℕ) (rest w pt : List Bool)
    (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.parseProgSkipU r)) v [] (unary n ++ rest) w [] pt [] [] [] [] me [])
      (some (mkUCfg (some (parseProgSkipNext r)) .b0 [] rest w [] ((unary n).reverse ++ pt) [] [] [] [] me []))
      (n + 1) := by
  induction n generalizing v pt with
  | zero =>
    apply evals_step
    apply uStep_mk
    fin_cases r <;> simp [unary, uProg, parseProgSkipNext, mkUStk, upd_y, upd_progTmp,
      uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
  | succ n ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.parseProgSkipU r)) v [] (unary (n + 1) ++ rest) w [] pt [] [] [] [] me [])
        (some (mkUCfg (some (.parseProgSkipU r)) .b1 [] (unary n ++ rest) w [] (true :: pt) [] [] [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_y, upd_progTmp,
        uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
    have h2 := ih .b1 (true :: pt)
    rw [show (unary n).reverse ++ (true :: pt) = (unary (n + 1)).reverse ++ pt by
      simp [unary, List.replicate_succ, List.reverse_cons, List.append_assoc]] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runParseProgSkipU_one_none (r : Fin 4) (v : UVar) (y w pt : List Bool)
    (me : List (Option Bool)) (h : parseUnary y = none) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.parseProgSkipU r)) v [] y w [] pt [] [] [] [] me [])
      (some (haltList uTM [false])) (2 * y.length + w.length + pt.length + me.length + 12) := by
  induction y generalizing v pt with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.parseProgSkipU r)) v [] [] w [] pt [] [] [] [] me [])
        (some (mkUCfg (some (.drain false 0)) .init [] [] w [] pt [] [] [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w [] pt [] [] [] [] me []))
      (by simp; omega)
  | cons b t ih =>
    cases b with
    | false => simp [parseUnary] at h
    | true =>
      have ht : parseUnary t = none := by
        simp only [parseUnary, Option.map_eq_none_iff] at h
        exact h
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some (.parseProgSkipU r)) v [] (true :: t) w [] pt [] [] [] [] me [])
          (some (mkUCfg (some (.parseProgSkipU r)) .b1 [] t w [] (true :: pt) [] [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_y, upd_progTmp, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      exact evals_weaken (evals_chain h1 (ih .b1 (true :: pt) ht)) (by simp; omega)

private def runParseProg_some (v : UVar) (prog : List UInstr) (rest w pt : List Bool)
    (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .parseProg) v [] (encodeProg prog ++ rest) w [] pt [] [] [] [] me [])
      (some (mkUCfg (some (.revProg 0)) .b0 [] rest w [] ((encodeProg prog).reverse ++ pt) [] [] [] [] me []))
      (encodeProg prog).length := by
  induction prog generalizing v pt with
  | nil =>
    apply evals_step
    apply uStep_mk
    simp [encodeProg, uProg, mkUStk, upd_y, upd_progTmp, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
  | cons ins tail ih =>
    cases ins with
    | halt b =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .parseProg) v [] (encodeProg (.halt b :: tail) ++ rest) w [] pt [] [] [] [] me [])
          (some (mkUCfg (some .parseProg) (uVarOfBoolOpt (some b)) [] (encodeProg tail ++ rest) w []
            (b :: false :: false :: true :: pt) [] [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        cases b <;> simp [encodeProg, encodeInstr, uProg, mkUStk, upd_y, upd_progTmp,
          uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      have h2 := ih (uVarOfBoolOpt (some b)) (b :: false :: false :: true :: pt)
      rw [show (encodeProg tail).reverse ++ (b :: false :: false :: true :: pt) =
          (encodeProg (.halt b :: tail)).reverse ++ pt by
        simp [encodeProg, encodeInstr, List.reverse_cons, List.append_assoc]] at h2
      exact evals_weaken (evals_chain h1 h2) (by simp [encodeProg, encodeInstr]; omega)
    | jmp nxt =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .parseProg) v [] (encodeProg (.jmp nxt :: tail) ++ rest) w [] pt [] [] [] [] me [])
          (some (mkUCfg (some (.parseProgSkipU 0)) .b1 [] (unary nxt ++ (encodeProg tail ++ rest)) w []
            (true :: false :: true :: pt) [] [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [encodeProg, encodeInstr, List.append_assoc, uProg, mkUStk, upd_y, upd_progTmp,
          uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      have h2 := runParseProgSkipU_one_some 0 .b1 nxt (encodeProg tail ++ rest) w
        (true :: false :: true :: pt) me
      have h3 := ih .b0 ((unary nxt).reverse ++ (true :: false :: true :: pt))
      rw [show (encodeProg tail).reverse ++ ((unary nxt).reverse ++ (true :: false :: true :: pt)) =
          (encodeProg (.jmp nxt :: tail)).reverse ++ pt by
        simp [encodeProg, encodeInstr, List.reverse_cons, List.append_assoc]] at h3
      exact evals_weaken (evals_chain (evals_chain h1 h2) h3)
        (by simp [encodeProg, encodeInstr, unary]; omega)
    | push k b nxt =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .parseProg) v [] (encodeProg (.push k b nxt :: tail) ++ rest) w [] pt [] [] [] [] me [])
          (some (mkUCfg (some (.parseProgSkipU 1)) (uVarOfBoolOpt (some b)) []
            (unary k ++ (unary nxt ++ (encodeProg tail ++ rest))) w []
            (b :: false :: true :: true :: pt) [] [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        cases b <;> simp [encodeProg, encodeInstr, List.append_assoc, uProg, mkUStk, upd_y, upd_progTmp,
          uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      have h2 := runParseProgSkipU_one_some 1 (uVarOfBoolOpt (some b)) k (unary nxt ++ (encodeProg tail ++ rest)) w
        (b :: false :: true :: true :: pt) me
      have h3 := runParseProgSkipU_one_some 0 .b0 nxt (encodeProg tail ++ rest) w
        ((unary k).reverse ++ (b :: false :: true :: true :: pt)) me
      have h4 := ih .b0 ((unary nxt).reverse ++ ((unary k).reverse ++ (b :: false :: true :: true :: pt)))
      rw [show (encodeProg tail).reverse ++
            ((unary nxt).reverse ++ ((unary k).reverse ++ (b :: false :: true :: true :: pt))) =
          (encodeProg (.push k b nxt :: tail)).reverse ++ pt by
        simp [encodeProg, encodeInstr, List.reverse_cons, List.append_assoc]] at h4
      exact evals_weaken (evals_chain (evals_chain (evals_chain h1 h2) h3) h4)
        (by simp [encodeProg, encodeInstr, unary]; omega)
    | pop k n0 n1 n2 =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .parseProg) v [] (encodeProg (.pop k n0 n1 n2 :: tail) ++ rest) w [] pt [] [] [] [] me [])
          (some (mkUCfg (some (.parseProgSkipU 3)) .b1 []
            (unary k ++ (unary n0 ++ (unary n1 ++ (unary n2 ++ (encodeProg tail ++ rest))))) w []
            (true :: true :: true :: pt) [] [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [encodeProg, encodeInstr, List.append_assoc, uProg, mkUStk, upd_y, upd_progTmp,
          uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      have h2 := runParseProgSkipU_one_some 3 .b1 k
        (unary n0 ++ (unary n1 ++ (unary n2 ++ (encodeProg tail ++ rest)))) w
        (true :: true :: true :: pt) me
      have h3 := runParseProgSkipU_one_some 2 .b0 n0
        (unary n1 ++ (unary n2 ++ (encodeProg tail ++ rest))) w
        ((unary k).reverse ++ (true :: true :: true :: pt)) me
      have h4 := runParseProgSkipU_one_some 1 .b0 n1
        (unary n2 ++ (encodeProg tail ++ rest)) w
        ((unary n0).reverse ++ ((unary k).reverse ++ (true :: true :: true :: pt))) me
      have h5 := runParseProgSkipU_one_some 0 .b0 n2
        (encodeProg tail ++ rest) w
        ((unary n1).reverse ++ ((unary n0).reverse ++ ((unary k).reverse ++ (true :: true :: true :: pt)))) me
      have h6 := ih .b0
        ((unary n2).reverse ++ ((unary n1).reverse ++ ((unary n0).reverse ++
          ((unary k).reverse ++ (true :: true :: true :: pt)))))
      rw [show (encodeProg tail).reverse ++
            ((unary n2).reverse ++ ((unary n1).reverse ++ ((unary n0).reverse ++
              ((unary k).reverse ++ (true :: true :: true :: pt))))) =
          (encodeProg (.pop k n0 n1 n2 :: tail)).reverse ++ pt by
        simp [encodeProg, encodeInstr, List.reverse_cons, List.append_assoc]] at h6
      exact evals_weaken (evals_chain (evals_chain (evals_chain (evals_chain (evals_chain h1 h2) h3) h4) h5) h6)
        (by simp [encodeProg, encodeInstr, unary]; omega)

private def runParseProg_none (v : UVar) (y w pt : List Bool) (me : List (Option Bool))
    (h : parseProg y = none) :
    EvalsToInTime uTM.step
      (mkUCfg (some .parseProg) v [] y w [] pt [] [] [] [] me [])
      (some (haltList uTM [false])) (2 * y.length + w.length + pt.length + me.length + 12) := by
  -- Strong induction on y.length
  have hstrong : ∀ N : ℕ, ∀ y : List Bool, y.length ≤ N → ∀ v pt,
      parseProg y = none →
      EvalsToInTime uTM.step
        (mkUCfg (some .parseProg) v [] y w [] pt [] [] [] [] me [])
        (some (haltList uTM [false])) (2 * y.length + w.length + pt.length + me.length + 12) := by
    intro N
    induction N with
    | zero =>
      intro y hy v pt _
      have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hy0
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .parseProg) v [] [] w [] pt [] [] [] [] me [])
          (some (mkUCfg (some (.drain false 0)) .init [] [] w [] pt [] [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome]
      exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w [] pt [] [] [] [] me []))
        (by simp; omega)
    | succ N ih =>
      intro y hy v pt hnone
      cases y with
      | nil =>
        have h1 : EvalsToInTime uTM.step
            (mkUCfg (some .parseProg) v [] [] w [] pt [] [] [] [] me [])
            (some (mkUCfg (some (.drain false 0)) .init [] [] w [] pt [] [] [] [] me [])) 1 := by
          apply evals_step
          apply uStep_mk
          simp [uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome]
        exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w [] pt [] [] [] [] me []))
          (by simp; omega)
      | cons b0 t0 =>
        cases b0 with
        | false =>
          have hsome : parseProg (false :: t0) = some ([], t0) := rfl
          rw [hsome] at hnone; cases hnone
        | true =>
          have hnone' : (parseInstr t0).bind (fun p =>
              (parseProg p.2).map (fun q => (p.1 :: q.1, q.2))) = none := by
            by_cases hpi : parseInstr t0 = none
            · simp [hpi]
            · obtain ⟨⟨ins, r1⟩, hr1⟩ := Option.ne_none_iff_exists'.mp hpi
              have hlen1 : t0 = encodeInstr ins ++ r1 := parseInstr_eq_some_imp hr1
              by_cases hpr : parseProg r1 = none
              · simp [hr1, hpr]
              · obtain ⟨⟨tail, r2⟩, hr2⟩ := Option.ne_none_iff_exists'.mp hpr
                have hlen2 : r1 = encodeProg tail ++ r2 := parseProg_eq_some_iff.mp hr2
                have hok : parseProg (true :: t0) = some (ins :: tail, r2) := by
                  rw [hlen1, hlen2, show true :: (encodeInstr ins ++ (encodeProg tail ++ r2)) =
                    encodeProg (ins :: tail) ++ r2 by simp [encodeProg, List.append_assoc]]
                  exact parseProg_encodeProg (ins :: tail) r2
                exact absurd (hnone.symm.trans hok) (by simp)
          cases t0 with
          | nil =>
            have h1 : EvalsToInTime uTM.step
                (mkUCfg (some .parseProg) v [] [true] w [] pt [] [] [] [] me [])
                (some (mkUCfg (some (.drain false 0)) .init [] [] w [] (true :: pt) [] [] [] [] me [])) 1 := by
              apply evals_step
              apply uStep_mk
              simp [uProg, mkUStk, upd_y, upd_progTmp, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
            exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w [] (true :: pt) [] [] [] [] me []))
              (by simp; omega)
          | cons b1 t1 =>
            cases t1 with
            | nil =>
              have h1 : EvalsToInTime uTM.step
                  (mkUCfg (some .parseProg) v [] [true, b1] w [] pt [] [] [] [] me [])
                  (some (mkUCfg (some (.drain false 0)) .init [] [] w [] (b1 :: true :: pt) [] [] [] [] me [])) 1 := by
                apply evals_step
                apply uStep_mk
                cases b1 <;> simp [uProg, mkUStk, upd_y, upd_progTmp, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
              exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w [] (b1 :: true :: pt) [] [] [] [] me []))
                (by simp; omega)
            | cons b2 t2 =>
              cases b1 <;> cases b2
              · -- halt tag 00
                cases t2 with
                | nil =>
                  have h1 : EvalsToInTime uTM.step
                      (mkUCfg (some .parseProg) v [] [true, false, false] w [] pt [] [] [] [] me [])
                      (some (mkUCfg (some (.drain false 0)) .init [] [] w [] (false :: false :: true :: pt) [] [] [] [] me [])) 1 := by
                    apply evals_step
                    apply uStep_mk
                    simp [uProg, mkUStk, upd_y, upd_progTmp, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
                  exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w [] (false :: false :: true :: pt) [] [] [] [] me []))
                    (by simp; omega)
                | cons b3 t3 =>
                  have ht3 : parseProg t3 = none := by
                    simpa [parseInstr] using hnone'
                  have h1 : EvalsToInTime uTM.step
                      (mkUCfg (some .parseProg) v [] (true :: false :: false :: b3 :: t3) w [] pt [] [] [] [] me [])
                      (some (mkUCfg (some .parseProg) (uVarOfBoolOpt (some b3)) [] t3 w []
                        (b3 :: false :: false :: true :: pt) [] [] [] [] me [])) 1 := by
                    apply evals_step
                    apply uStep_mk
                    cases b3 <;> simp [uProg, mkUStk, upd_y, upd_progTmp,
                      uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
                  exact evals_weaken (evals_chain h1 (ih t3 (by simp at hy; omega) (uVarOfBoolOpt (some b3)) _ ht3))
                    (by simp; omega)
              · -- jmp tag 01
                have h1 : EvalsToInTime uTM.step
                    (mkUCfg (some .parseProg) v [] (true :: false :: true :: t2) w [] pt [] [] [] [] me [])
                    (some (mkUCfg (some (.parseProgSkipU 0)) .b1 [] t2 w [] (true :: false :: true :: pt) [] [] [] [] me [])) 1 := by
                  apply evals_step
                  apply uStep_mk
                  simp [uProg, mkUStk, upd_y, upd_progTmp, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
                cases hu1 : parseUnary t2 with
                | none =>
                  exact evals_weaken
                    (evals_chain h1 (runParseProgSkipU_one_none 0 .b1 t2 w (true :: false :: true :: pt) me hu1))
                    (by simp; omega)
                | some p1 =>
                  rcases p1 with ⟨n1, r1⟩
                  have ht2_eq : t2 = unary n1 ++ r1 := parseUnary_eq_some_iff.mp hu1
                  have hr1_none : parseProg r1 = none := by
                    simpa [parseInstr, hu1] using hnone'
                  subst ht2_eq
                  have h2 := runParseProgSkipU_one_some 0 .b1 n1 r1 w (true :: false :: true :: pt) me
                  have h3 := ih r1 (by simp [unary] at hy; omega) .b0
                    ((unary n1).reverse ++ (true :: false :: true :: pt)) hr1_none
                  exact evals_weaken (evals_chain (evals_chain h1 h2) h3)
                    (by simp [unary]; omega)
              · -- push tag 10
                cases t2 with
                | nil =>
                  have h1 : EvalsToInTime uTM.step
                      (mkUCfg (some .parseProg) v [] [true, true, false] w [] pt [] [] [] [] me [])
                      (some (mkUCfg (some (.drain false 0)) .init [] [] w [] (false :: true :: true :: pt) [] [] [] [] me [])) 1 := by
                    apply evals_step
                    apply uStep_mk
                    simp [uProg, mkUStk, upd_y, upd_progTmp, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
                  exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w [] (false :: true :: true :: pt) [] [] [] [] me []))
                    (by simp; omega)
                | cons b3 t3 =>
                  have h1 : EvalsToInTime uTM.step
                      (mkUCfg (some .parseProg) v [] (true :: true :: false :: b3 :: t3) w [] pt [] [] [] [] me [])
                      (some (mkUCfg (some (.parseProgSkipU 1)) (uVarOfBoolOpt (some b3)) [] t3 w []
                        (b3 :: false :: true :: true :: pt) [] [] [] [] me [])) 1 := by
                    apply evals_step
                    apply uStep_mk
                    cases b3 <;> simp [uProg, mkUStk, upd_y, upd_progTmp,
                      uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
                  cases hu1 : parseUnary t3 with
                  | none =>
                    exact evals_weaken
                      (evals_chain h1 (runParseProgSkipU_one_none 1 (uVarOfBoolOpt (some b3)) t3 w (b3 :: false :: true :: true :: pt) me hu1))
                      (by simp; omega)
                  | some p1 =>
                    rcases p1 with ⟨n1, r1⟩
                    have ht3_eq : t3 = unary n1 ++ r1 := parseUnary_eq_some_iff.mp hu1
                    subst ht3_eq
                    have h2 := runParseProgSkipU_one_some 1 (uVarOfBoolOpt (some b3)) n1 r1 w (b3 :: false :: true :: true :: pt) me
                    cases hu2 : parseUnary r1 with
                    | none =>
                      exact evals_weaken
                        (evals_chain (evals_chain h1 h2)
                          (runParseProgSkipU_one_none 0 .b0 r1 w
                            ((unary n1).reverse ++ (b3 :: false :: true :: true :: pt)) me hu2))
                        (by simp [unary]; omega)
                    | some p2 =>
                      rcases p2 with ⟨n2, r2⟩
                      have hr1_eq : r1 = unary n2 ++ r2 := parseUnary_eq_some_iff.mp hu2
                      have hr2_none : parseProg r2 = none := by
                        simpa [parseInstr, hu1, hu2] using hnone'
                      subst hr1_eq
                      have h3 := runParseProgSkipU_one_some 0 .b0 n2 r2 w
                        ((unary n1).reverse ++ (b3 :: false :: true :: true :: pt)) me
                      have h4 := ih r2 (by simp [unary] at hy; omega) .b0
                        ((unary n2).reverse ++ ((unary n1).reverse ++ (b3 :: false :: true :: true :: pt))) hr2_none
                      exact evals_weaken (evals_chain (evals_chain (evals_chain h1 h2) h3) h4)
                        (by simp [unary]; omega)
              · -- pop tag 11
                have h1 : EvalsToInTime uTM.step
                    (mkUCfg (some .parseProg) v [] (true :: true :: true :: t2) w [] pt [] [] [] [] me [])
                    (some (mkUCfg (some (.parseProgSkipU 3)) .b1 [] t2 w [] (true :: true :: true :: pt) [] [] [] [] me [])) 1 := by
                  apply evals_step
                  apply uStep_mk
                  simp [uProg, mkUStk, upd_y, upd_progTmp, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
                cases hu1 : parseUnary t2 with
                | none =>
                  exact evals_weaken
                    (evals_chain h1 (runParseProgSkipU_one_none 3 .b1 t2 w (true :: true :: true :: pt) me hu1))
                    (by simp; omega)
                | some p1 =>
                  rcases p1 with ⟨n1, r1⟩
                  have ht2_eq : t2 = unary n1 ++ r1 := parseUnary_eq_some_iff.mp hu1
                  subst ht2_eq
                  have h2 := runParseProgSkipU_one_some 3 .b1 n1 r1 w (true :: true :: true :: pt) me
                  cases hu2 : parseUnary r1 with
                  | none =>
                    exact evals_weaken
                      (evals_chain (evals_chain h1 h2)
                        (runParseProgSkipU_one_none 2 .b0 r1 w
                          ((unary n1).reverse ++ (true :: true :: true :: pt)) me hu2))
                      (by simp [unary]; omega)
                  | some p2 =>
                    rcases p2 with ⟨n2, r2⟩
                    have hr1_eq : r1 = unary n2 ++ r2 := parseUnary_eq_some_iff.mp hu2
                    subst hr1_eq
                    have h3 := runParseProgSkipU_one_some 2 .b0 n2 r2 w
                      ((unary n1).reverse ++ (true :: true :: true :: pt)) me
                    cases hu3 : parseUnary r2 with
                    | none =>
                      exact evals_weaken
                        (evals_chain (evals_chain (evals_chain h1 h2) h3)
                          (runParseProgSkipU_one_none 1 .b0 r2 w
                            ((unary n2).reverse ++ ((unary n1).reverse ++ (true :: true :: true :: pt))) me hu3))
                        (by simp [unary]; omega)
                    | some p3 =>
                      rcases p3 with ⟨n3, r3⟩
                      have hr2_eq : r2 = unary n3 ++ r3 := parseUnary_eq_some_iff.mp hu3
                      subst hr2_eq
                      have h4 := runParseProgSkipU_one_some 1 .b0 n3 r3 w
                        ((unary n2).reverse ++ ((unary n1).reverse ++ (true :: true :: true :: pt))) me
                      cases hu4 : parseUnary r3 with
                      | none =>
                        exact evals_weaken
                          (evals_chain (evals_chain (evals_chain (evals_chain h1 h2) h3) h4)
                            (runParseProgSkipU_one_none 0 .b0 r3 w
                              ((unary n3).reverse ++ ((unary n2).reverse ++
                                ((unary n1).reverse ++ (true :: true :: true :: pt)))) me hu4))
                          (by simp [unary]; omega)
                      | some p4 =>
                        rcases p4 with ⟨n4, r4⟩
                        have hr3_eq : r3 = unary n4 ++ r4 := parseUnary_eq_some_iff.mp hu4
                        have hr4_none : parseProg r4 = none := by
                          simpa [parseInstr, hu1, hu2, hu3, hu4] using hnone'
                        subst hr3_eq
                        have h5 := runParseProgSkipU_one_some 0 .b0 n4 r4 w
                          ((unary n3).reverse ++ ((unary n2).reverse ++
                            ((unary n1).reverse ++ (true :: true :: true :: pt)))) me
                        have h6 := ih r4 (by simp [unary] at hy; omega)
                          .b0 ((unary n4).reverse ++ ((unary n3).reverse ++ ((unary n2).reverse ++
                            ((unary n1).reverse ++ (true :: true :: true :: pt))))) hr4_none
                        exact evals_weaken
                          (evals_chain (evals_chain (evals_chain (evals_chain (evals_chain h1 h2) h3) h4) h5) h6)
                          (by simp [unary]; omega)
  exact hstrong y.length y le_rfl v pt h

private def runParseX_some (v : UVar) (x rest w pr xr : List Bool) (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .parseX) v [] (delimit x ++ rest) w pr [] [] [] xr [] me [])
      (some (mkUCfg (some .parseM) .b0 [] rest w pr [] [] [] (x.reverse ++ xr) [] me []))
      (x.length + 1) := by
  induction x generalizing v xr with
  | nil =>
    apply evals_step
    apply uStep_mk
    simp [delimit, uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .parseX) v [] (delimit (b :: t) ++ rest) w pr [] [] [] xr [] me [])
        (some (mkUCfg (some .parseX) (uVarOfBoolOpt (some b)) [] (delimit t ++ rest) w pr [] [] [] (b :: xr) [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      cases b <;> simp [delimit, uProg, mkUStk, upd_y, upd_xRev,
        uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
    have h2 := ih (uVarOfBoolOpt (some b)) (b :: xr)
    rw [show t.reverse ++ (b :: xr) = (b :: t).reverse ++ xr by simp] at h2
    exact evals_weaken (evals_chain h1 h2) (by simp; omega)

private def runParseX_none (v : UVar) (y w pr xr : List Bool) (me : List (Option Bool))
    (h : undelimit y = none) :
    EvalsToInTime uTM.step
      (mkUCfg (some .parseX) v [] y w pr [] [] [] xr [] me [])
      (some (haltList uTM [false])) (2 * y.length + w.length + pr.length + xr.length + me.length + 12) := by
  have hstrong : ∀ N : ℕ, ∀ y : List Bool, y.length ≤ N → ∀ v xr,
      undelimit y = none →
      EvalsToInTime uTM.step
        (mkUCfg (some .parseX) v [] y w pr [] [] [] xr [] me [])
        (some (haltList uTM [false])) (2 * y.length + w.length + pr.length + xr.length + me.length + 12) := by
    intro N
    induction N with
    | zero =>
      intro y hy v xr _
      have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hy0
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .parseX) v [] [] w pr [] [] [] xr [] me [])
          (some (mkUCfg (some (.drain false 0)) .init [] [] w pr [] [] [] xr [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome]
      exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w pr [] [] [] xr [] me []))
        (by simp; omega)
    | succ N ih =>
      intro y hy v xr hnone
      cases y with
      | nil =>
        have h1 : EvalsToInTime uTM.step
            (mkUCfg (some .parseX) v [] [] w pr [] [] [] xr [] me [])
            (some (mkUCfg (some (.drain false 0)) .init [] [] w pr [] [] [] xr [] me [])) 1 := by
          apply evals_step
          apply uStep_mk
          simp [uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome]
        exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w pr [] [] [] xr [] me []))
          (by simp; omega)
      | cons b0 t0 =>
        cases b0 with
        | false => simp [undelimit] at hnone
        | true =>
          cases t0 with
          | nil =>
            have h1 : EvalsToInTime uTM.step
                (mkUCfg (some .parseX) v [] [true] w pr [] [] [] xr [] me [])
                (some (mkUCfg (some (.drain false 0)) .init [] [] w pr [] [] [] xr [] me [])) 1 := by
              apply evals_step
              apply uStep_mk
              simp [uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
            exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w pr [] [] [] xr [] me []))
              (by simp; omega)
          | cons b1 t1 =>
            have ht1 : undelimit t1 = none := by
              simp only [undelimit, Option.map_eq_none_iff] at hnone
              exact hnone
            have h1 : EvalsToInTime uTM.step
                (mkUCfg (some .parseX) v [] (true :: b1 :: t1) w pr [] [] [] xr [] me [])
                (some (mkUCfg (some .parseX) (uVarOfBoolOpt (some b1)) [] t1 w pr [] [] [] (b1 :: xr) [] me [])) 1 := by
              apply evals_step
              apply uStep_mk
              cases b1 <;> simp [uProg, mkUStk, upd_y, upd_xRev,
                uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
            exact evals_weaken (evals_chain h1 (ih t1 (by simp at hy; omega) (uVarOfBoolOpt (some b1)) (b1 :: xr) ht1))
              (by simp; omega)
  exact hstrong y.length y le_rfl v xr h

private def runParseM_some (v : UVar) (m : ℕ) (rest w pr xr mAcc : List Bool) (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .parseM) v [] (unary m ++ rest) w pr [] [] [] xr mAcc me [])
      (some (mkUCfg (some .checkPushW) .b0 [] rest w pr [] [] [] xr (List.replicate m true ++ mAcc) me []))
      (m + 1) := by
  induction m generalizing v mAcc with
  | zero =>
    apply evals_step
    apply uStep_mk
    simp [unary, uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
  | succ m ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .parseM) v [] (unary (m + 1) ++ rest) w pr [] [] [] xr mAcc me [])
        (some (mkUCfg (some .parseM) .b1 [] (unary m ++ rest) w pr [] [] [] xr (true :: mAcc) me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_y, upd_m,
        uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
    have h2 := ih .b1 (true :: mAcc)
    rw [show List.replicate m true ++ (true :: mAcc) = List.replicate (m + 1) true ++ mAcc by
      rw [List.replicate_succ', List.append_assoc]; rfl] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runParseM_none (v : UVar) (y w pr xr mAcc : List Bool) (me : List (Option Bool))
    (h : parseUnary y = none) :
    EvalsToInTime uTM.step
      (mkUCfg (some .parseM) v [] y w pr [] [] [] xr mAcc me [])
      (some (haltList uTM [false]))
      (2 * y.length + w.length + pr.length + xr.length + mAcc.length + me.length + 12) := by
  induction y generalizing v mAcc with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .parseM) v [] [] w pr [] [] [] xr mAcc me [])
        (some (mkUCfg (some (.drain false 0)) .init [] [] w pr [] [] [] xr mAcc me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome]
    exact evals_weaken (evals_chain h1 (runDrain false .init [] [] w pr [] [] [] xr mAcc me []))
      (by simp; omega)
  | cons b t ih =>
    cases b with
    | false => simp [parseUnary] at h
    | true =>
      have ht : parseUnary t = none := by
        simp only [parseUnary, Option.map_eq_none_iff] at h
        exact h
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .parseM) v [] (true :: t) w pr [] [] [] xr mAcc me [])
          (some (mkUCfg (some .parseM) .b1 [] t w pr [] [] [] xr (true :: mAcc) me [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_y, upd_m, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      exact evals_weaken (evals_chain h1 (ih .b1 (true :: mAcc) ht)) (by simp; omega)

private def runCheckPushW_le (v : UVar) (y wRev pr xr mRest : List Bool) (me : List (Option Bool))
    (hle : wRev.length ≤ mRest.length) :
    EvalsToInTime uTM.step
      (mkUCfg (some .checkPushW) v [] y wRev pr [] [] [] xr mRest me [])
      (some (mkUCfg (some .pushX) .init [] y [] pr [] [] [] xr (mRest.drop wRev.length)
        (some false :: (bitEncode wRev.reverse).map some ++ me) []))
      (wRev.length + 1) := by
  induction wRev generalizing v mRest me with
  | nil =>
    apply evals_step
    apply uStep_mk
    simp [bitEncode_list_nil, uProg, mkUStk, upd_w, upd_mem, uVarOfBoolOpt, uVarIsSome]
  | cons b t ih =>
    cases mRest with
    | nil => simp at hle
    | cons mb mt =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .checkPushW) v [] y (b :: t) pr [] [] [] xr (mb :: mt) me [])
          (some (mkUCfg (some .checkPushW) (uVarOfBoolOpt (some mb)) [] y t pr [] [] [] xr mt
            (some true :: some b :: some false :: me) [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_w, upd_mem, upd_m,
          uVarIsSome_ofBoolOpt, uVarIsTrue_ofBoolOpt]
      have h2 := ih (uVarOfBoolOpt (some mb)) mt (some true :: some b :: some false :: me) (by simp at hle; omega)
      have hme_eq : some false :: (bitEncode t.reverse).map some ++
          (some true :: some b :: some false :: me) =
          some false :: (bitEncode (b :: t).reverse).map some ++ me := by
        simp [List.reverse_cons, bitEncode_append, bitEncode_list_cons, bitEncode_list_nil,
          List.append_assoc]
      rw [hme_eq] at h2
      simpa [List.length_cons, List.drop_succ_cons] using
        evals_weaken (evals_chain h1 h2) (by omega)

private def runCheckPushW_gt (v : UVar) (y wRev pr xr mRest : List Bool) (me : List (Option Bool))
    (hgt : mRest.length < wRev.length) :
    EvalsToInTime uTM.step
      (mkUCfg (some .checkPushW) v [] y wRev pr [] [] [] xr mRest me [])
      (some (haltList uTM [false]))
      (y.length + 4 * wRev.length + pr.length + xr.length + mRest.length + me.length + 16) := by
  induction wRev generalizing v mRest me with
  | nil => simp at hgt
  | cons b t ih =>
    cases mRest with
    | nil =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .checkPushW) v [] y (b :: t) pr [] [] [] xr [] me [])
          (some (mkUCfg (some (.drain false 0)) .init [] y t pr [] [] [] xr []
            (some true :: some b :: some false :: me) [])) 1 := by
        apply evals_step
        apply uStep_mk
        cases b <;> simp [uProg, mkUStk, upd_w, upd_mem, upd_m,
          uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      exact evals_weaken
        (evals_chain h1 (runDrain false .init [] y t pr [] [] [] xr []
          (some true :: some b :: some false :: me) []))
        (by simp; omega)
    | cons mb mt =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .checkPushW) v [] y (b :: t) pr [] [] [] xr (mb :: mt) me [])
          (some (mkUCfg (some .checkPushW) (uVarOfBoolOpt (some mb)) [] y t pr [] [] [] xr mt
            (some true :: some b :: some false :: me) [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_w, upd_mem, upd_m,
          uVarIsSome_ofBoolOpt, uVarIsTrue_ofBoolOpt]
      exact evals_weaken
        (evals_chain h1 (ih _ mt (some true :: some b :: some false :: me) (by simp at hgt; omega)))
        (by simp; omega)

private def runPushX (v : UVar) (y pr xr xAcc mRest : List Bool) (tail : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .pushX) v [] y [] pr [] [] [] xr mRest
        ((delimit (bitEncode xAcc)).map some ++ tail) [])
      (some (mkUCfg (some .clearM) .init [] y [] pr [] [] [] [] mRest
        ((delimit (bitEncode (xr.reverse ++ xAcc))).map some ++ tail) []))
      (xr.length + 1) := by
  induction xr generalizing v xAcc with
  | nil =>
    apply evals_step
    apply uStep_mk
    simp [uProg, mkUStk, upd_xRev, uVarOfBoolOpt, uVarIsSome]
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .pushX) v [] y [] pr [] [] [] (b :: t) mRest
          ((delimit (bitEncode xAcc)).map some ++ tail) [])
        (some (mkUCfg (some .pushX) (uVarOfBoolOpt (some b)) [] y [] pr [] [] [] t mRest
          ((delimit (bitEncode (b :: xAcc))).map some ++ tail) [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [delimit_bitEncode_cons, uProg, mkUStk, upd_xRev, upd_mem,
        uVarIsSome_ofBoolOpt, uVarIsTrue_ofBoolOpt]
    have h2 := ih (uVarOfBoolOpt (some b)) (b :: xAcc)
    rw [show t.reverse ++ (b :: xAcc) = (b :: t).reverse ++ xAcc by simp] at h2
    exact evals_weaken (evals_chain h1 h2) (by simp; omega)

private def runClearM (v : UVar) (y pr mRest : List Bool) (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .clearM) v [] y [] pr [] [] [] [] mRest me [])
      (some (mkUCfg (some .simStep) .init [] y [] pr [] [] [] [] [] me []))
      (mRest.length + 1) := by
  induction mRest generalizing v with
  | nil =>
    apply evals_step
    apply uStep_mk
    simp [uProg, mkUStk, upd_m, uVarOfBoolOpt, uVarIsSome]
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .clearM) v [] y [] pr [] [] [] [] (b :: t) me [])
        (some (mkUCfg (some .clearM) (uVarOfBoolOpt (some b)) [] y [] pr [] [] [] [] t me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_m, uVarIsSome_ofBoolOpt]
    exact evals_weaken (evals_chain h1 (ih _)) (by simp; omega)

/- Section 3B: Simulation loop and IsPolyTime evalU -/

private def encodeProgPref : List UInstr → List Bool
  | [] => []
  | ins :: rest => true :: encodeInstr ins ++ encodeProgPref rest

private lemma encodeProg_append (p₁ p₂ : List UInstr) :
    encodeProg (p₁ ++ p₂) = encodeProgPref p₁ ++ encodeProg p₂ := by
  induction p₁ with
  | nil => rfl
  | cons ins tail ih =>
    simp [encodeProg, encodeProgPref, ih, List.append_assoc]

private lemma encodeProgPref_length_le (p₁ p₂ : List UInstr) :
    (encodeProgPref p₁).length ≤ (encodeProg (p₁ ++ p₂)).length := by
  rw [encodeProg_append]; simp

private lemma unary_length_le_encodeProg_of_mem {prog : List UInstr} {ins : UInstr}
    (hmem : ins ∈ prog) :
    (encodeInstr ins).length ≤ (encodeProg prog).length := by
  induction prog with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [encodeProg]; omega
    · have := ih htl
      simp only [encodeProg, List.length_cons, List.length_append]
      omega

private def fetchSkipNext : Fin 4 → UΛ
  | ⟨0, _⟩ => .fetchInstr
  | ⟨1, _⟩ => .fetchSkipU 0
  | ⟨2, _⟩ => .fetchSkipU 1
  | ⟨3, _⟩ => .fetchSkipU 2

private def runFetchSkipU_one (r : Fin 4) (v : UVar) (y : List Bool) (n : ℕ)
    (rest pt pc : List Bool) (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.fetchSkipU r)) v [] y [] (unary n ++ rest) pt pc [] [] [] me [])
      (some (mkUCfg (some (fetchSkipNext r)) .b0 [] y [] rest ((unary n).reverse ++ pt) pc [] [] [] me []))
      (n + 1) := by
  induction n generalizing v pt with
  | zero =>
    apply evals_step
    apply uStep_mk
    fin_cases r <;> simp [unary, uProg, fetchSkipNext, mkUStk, upd_prog, upd_progTmp,
      uVarOfBoolOpt, uVarIsTrue]
  | succ n ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.fetchSkipU r)) v [] y [] (unary (n + 1) ++ rest) pt pc [] [] [] me [])
        (some (mkUCfg (some (.fetchSkipU r)) .b1 [] y [] (unary n ++ rest) (true :: pt) pc [] [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_prog, upd_progTmp,
        uVarOfBoolOpt, uVarIsTrue]
    have h2 := ih .b1 (true :: pt)
    rw [show (unary n).reverse ++ (true :: pt) = (unary (n + 1)).reverse ++ pt by
      simp [unary, List.replicate_succ, List.reverse_cons, List.append_assoc]] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runFetchInstr_skip (v : UVar) (y : List Bool) (pref suf : List UInstr)
    (pt pcRest : List Bool) (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .fetchInstr) v [] y [] (encodeProg (pref ++ suf)) pt
        (List.replicate pref.length true ++ pcRest) [] [] [] me [])
      (some (mkUCfg (some .fetchInstr) (if pref.isEmpty then v else match pref.getLast? with
        | some (.halt b) => uVarOfBoolOpt (some b)
        | _ => .b0) [] y [] (encodeProg suf) ((encodeProgPref pref).reverse ++ pt) pcRest [] [] [] me []))
      (encodeProgPref pref).length := by
  -- Use existential next-var wrapper? Even simpler: prove with ∃ v', or just weaken to reach .execInstr!
  induction pref generalizing v pt with
  | nil =>
    simpa [encodeProgPref] using EvalsToInTime.refl uTM.step _
  | cons ins tail ih =>
    -- To avoid messy var tracking, we handle cases cleanly below in runFetchInstr_toExec / runFetchInstr_oob
    cases ins with
    | halt b =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .fetchInstr) v [] y [] (encodeProg (.halt b :: (tail ++ suf))) pt
            (true :: (List.replicate tail.length true ++ pcRest)) [] [] [] me [])
          (some (mkUCfg (some .fetchInstr) (uVarOfBoolOpt (some b)) [] y []
            (encodeProg (tail ++ suf)) (b :: false :: false :: true :: pt)
            (List.replicate tail.length true ++ pcRest) [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        cases b <;> simp [encodeProg, encodeInstr, uProg, mkUStk, upd_pc, upd_prog, upd_progTmp,
          uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      have h2 := ih (uVarOfBoolOpt (some b)) (b :: false :: false :: true :: pt)
      have hrev : (encodeProgPref tail).reverse ++ (b :: false :: false :: true :: pt) =
          (encodeProgPref (.halt b :: tail)).reverse ++ pt := by
        simp [encodeProgPref, encodeInstr, List.reverse_cons, List.append_assoc]
      rw [hrev] at h2
      have hvar : (if tail.isEmpty then uVarOfBoolOpt (some b)
          else match tail.getLast? with | some (.halt b') => uVarOfBoolOpt (some b') | _ => .b0) =
          (if (UInstr.halt b :: tail).isEmpty then v
          else match (UInstr.halt b :: tail).getLast? with
            | some (.halt b') => uVarOfBoolOpt (some b') | _ => .b0) := by
        cases tail <;> rfl
      rw [hvar] at h2
      simpa [List.length_cons, List.replicate_succ, List.cons_append] using
        evals_weaken (evals_chain h1 h2) (by simp [encodeProgPref, encodeInstr]; omega)
    | jmp nxt =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .fetchInstr) v [] y [] (encodeProg (.jmp nxt :: (tail ++ suf))) pt
            (true :: (List.replicate tail.length true ++ pcRest)) [] [] [] me [])
          (some (mkUCfg (some (.fetchSkipU 0)) .b1 [] y []
            (unary nxt ++ encodeProg (tail ++ suf)) (true :: false :: true :: pt)
            (List.replicate tail.length true ++ pcRest) [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [encodeProg, encodeInstr, uProg, mkUStk, upd_pc, upd_prog, upd_progTmp,
          uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      have h2 := runFetchSkipU_one 0 .b1 y nxt (encodeProg (tail ++ suf))
        (true :: false :: true :: pt) (List.replicate tail.length true ++ pcRest) me
      have h3 := ih .b0 ((unary nxt).reverse ++ (true :: false :: true :: pt))
      have hrev : (encodeProgPref tail).reverse ++ ((unary nxt).reverse ++ (true :: false :: true :: pt)) =
          (encodeProgPref (.jmp nxt :: tail)).reverse ++ pt := by
        simp [encodeProgPref, encodeInstr, List.reverse_cons, List.append_assoc]
      rw [hrev] at h3
      have hvar : (if tail.isEmpty then .b0
          else match tail.getLast? with | some (.halt b') => uVarOfBoolOpt (some b') | _ => .b0) =
          (if (UInstr.jmp nxt :: tail).isEmpty then v
          else match (UInstr.jmp nxt :: tail).getLast? with
            | some (.halt b') => uVarOfBoolOpt (some b') | _ => .b0) := by
        cases tail <;> rfl
      rw [hvar] at h3
      simpa [List.length_cons, List.replicate_succ, List.cons_append] using
        evals_weaken (evals_chain (evals_chain h1 h2) h3)
          (by simp [encodeProgPref, encodeInstr, unary]; omega)
    | push k b nxt =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .fetchInstr) v [] y [] (encodeProg (.push k b nxt :: (tail ++ suf))) pt
            (true :: (List.replicate tail.length true ++ pcRest)) [] [] [] me [])
          (some (mkUCfg (some (.fetchSkipU 1)) (uVarOfBoolOpt (some b)) [] y []
            (unary k ++ (unary nxt ++ encodeProg (tail ++ suf))) (b :: false :: true :: true :: pt)
            (List.replicate tail.length true ++ pcRest) [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        cases b <;> simp [encodeProg, encodeInstr, List.append_assoc, uProg, mkUStk, upd_pc, upd_prog, upd_progTmp,
          uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      have h2 := runFetchSkipU_one 1 (uVarOfBoolOpt (some b)) y k
        (unary nxt ++ encodeProg (tail ++ suf)) (b :: false :: true :: true :: pt)
        (List.replicate tail.length true ++ pcRest) me
      have h3 := runFetchSkipU_one 0 .b0 y nxt (encodeProg (tail ++ suf))
        ((unary k).reverse ++ (b :: false :: true :: true :: pt))
        (List.replicate tail.length true ++ pcRest) me
      have h4 := ih .b0 ((unary nxt).reverse ++ ((unary k).reverse ++ (b :: false :: true :: true :: pt)))
      have hrev : (encodeProgPref tail).reverse ++
            ((unary nxt).reverse ++ ((unary k).reverse ++ (b :: false :: true :: true :: pt))) =
          (encodeProgPref (.push k b nxt :: tail)).reverse ++ pt := by
        simp [encodeProgPref, encodeInstr, List.reverse_cons, List.append_assoc]
      rw [hrev] at h4
      have hvar : (if tail.isEmpty then .b0
          else match tail.getLast? with | some (.halt b') => uVarOfBoolOpt (some b') | _ => .b0) =
          (if (UInstr.push k b nxt :: tail).isEmpty then v
          else match (UInstr.push k b nxt :: tail).getLast? with
            | some (.halt b') => uVarOfBoolOpt (some b') | _ => .b0) := by
        cases tail <;> rfl
      rw [hvar] at h4
      simpa [List.length_cons, List.replicate_succ, List.cons_append] using
        evals_weaken (evals_chain (evals_chain (evals_chain h1 h2) h3) h4)
          (by simp [encodeProgPref, encodeInstr, unary]; omega)
    | pop k n0 n1 n2 =>
      have h1 : EvalsToInTime uTM.step
          (mkUCfg (some .fetchInstr) v [] y [] (encodeProg (.pop k n0 n1 n2 :: (tail ++ suf))) pt
            (true :: (List.replicate tail.length true ++ pcRest)) [] [] [] me [])
          (some (mkUCfg (some (.fetchSkipU 3)) .b1 [] y []
            (unary k ++ (unary n0 ++ (unary n1 ++ (unary n2 ++ encodeProg (tail ++ suf)))))
            (true :: true :: true :: pt) (List.replicate tail.length true ++ pcRest) [] [] [] me [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [encodeProg, encodeInstr, uProg, mkUStk, upd_pc, upd_prog, upd_progTmp,
          uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      have h2 := runFetchSkipU_one 3 .b1 y k
        (unary n0 ++ (unary n1 ++ (unary n2 ++ encodeProg (tail ++ suf))))
        (true :: true :: true :: pt) (List.replicate tail.length true ++ pcRest) me
      have h3 := runFetchSkipU_one 2 .b0 y n0
        (unary n1 ++ (unary n2 ++ encodeProg (tail ++ suf)))
        ((unary k).reverse ++ (true :: true :: true :: pt))
        (List.replicate tail.length true ++ pcRest) me
      have h4 := runFetchSkipU_one 1 .b0 y n1
        (unary n2 ++ encodeProg (tail ++ suf))
        ((unary n0).reverse ++ ((unary k).reverse ++ (true :: true :: true :: pt)))
        (List.replicate tail.length true ++ pcRest) me
      have h5 := runFetchSkipU_one 0 .b0 y n2
        (encodeProg (tail ++ suf))
        ((unary n1).reverse ++ ((unary n0).reverse ++ ((unary k).reverse ++ (true :: true :: true :: pt))))
        (List.replicate tail.length true ++ pcRest) me
      have h6 := ih .b0
        ((unary n2).reverse ++ ((unary n1).reverse ++ ((unary n0).reverse ++
          ((unary k).reverse ++ (true :: true :: true :: pt)))))
      have hrev : (encodeProgPref tail).reverse ++
            ((unary n2).reverse ++ ((unary n1).reverse ++ ((unary n0).reverse ++
              ((unary k).reverse ++ (true :: true :: true :: pt))))) =
          (encodeProgPref (.pop k n0 n1 n2 :: tail)).reverse ++ pt := by
        simp [encodeProgPref, encodeInstr, List.reverse_cons, List.append_assoc]
      rw [hrev] at h6
      have hvar : (if tail.isEmpty then .b0
          else match tail.getLast? with | some (.halt b') => uVarOfBoolOpt (some b') | _ => .b0) =
          (if (UInstr.pop k n0 n1 n2 :: tail).isEmpty then v
          else match (UInstr.pop k n0 n1 n2 :: tail).getLast? with
            | some (.halt b') => uVarOfBoolOpt (some b') | _ => .b0) := by
        cases tail <;> rfl
      rw [hvar] at h6
      simpa [List.length_cons, List.replicate_succ, List.cons_append] using
        evals_weaken (evals_chain (evals_chain (evals_chain (evals_chain (evals_chain h1 h2) h3) h4) h5) h6)
          (by simp [encodeProgPref, encodeInstr, unary]; omega)

private def runCopyToPC (v : UVar) (y : List Bool) (n : ℕ) (rest pt pcAcc : List Bool)
    (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .copyToPC) v [] y [] (unary n ++ rest) pt pcAcc [] [] [] me [])
      (some (mkUCfg (some (.revProg 1)) .b0 [] y [] rest ((unary n).reverse ++ pt)
        (List.replicate n true ++ pcAcc) [] [] [] me []))
      (n + 1) := by
  induction n generalizing v pt pcAcc with
  | zero =>
    apply evals_step
    apply uStep_mk
    simp [unary, uProg, mkUStk, upd_prog, upd_progTmp, uVarOfBoolOpt, uVarIsTrue]
  | succ n ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .copyToPC) v [] y [] (unary (n + 1) ++ rest) pt pcAcc [] [] [] me [])
        (some (mkUCfg (some .copyToPC) .b1 [] y [] (unary n ++ rest) (true :: pt) (true :: pcAcc) [] [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_prog, upd_progTmp, upd_pc,
        uVarOfBoolOpt, uVarIsTrue]
    have h2 := ih .b1 (true :: pt) (true :: pcAcc)
    rw [show (unary n).reverse ++ (true :: pt) = (unary (n + 1)).reverse ++ pt by
      simp [unary, List.replicate_succ, List.reverse_cons, List.append_assoc]] at h2
    rw [show List.replicate n true ++ (true :: pcAcc) = List.replicate (n + 1) true ++ pcAcc by
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runCopyKForPush (v : UVar) (y w : List Bool) (k : ℕ) (rest pt pctAcc : List Bool)
    (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .copyKForPush) v [] y w (unary k ++ rest) pt [] pctAcc [] [] me [])
      (some (mkUCfg (some .copyNextForPush) .b0 [] y w rest ((unary k).reverse ++ pt) []
        (List.replicate k true ++ pctAcc) [] [] me []))
      (k + 1) := by
  induction k generalizing v pt pctAcc with
  | zero =>
    apply evals_step
    apply uStep_mk
    simp [unary, uProg, mkUStk, upd_prog, upd_progTmp, uVarOfBoolOpt, uVarIsTrue]
  | succ k ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .copyKForPush) v [] y w (unary (k + 1) ++ rest) pt [] pctAcc [] [] me [])
        (some (mkUCfg (some .copyKForPush) .b1 [] y w (unary k ++ rest) (true :: pt) [] (true :: pctAcc) [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_prog, upd_progTmp, upd_pcTmp,
        uVarOfBoolOpt, uVarIsTrue]
    have h2 := ih .b1 (true :: pt) (true :: pctAcc)
    rw [show (unary k).reverse ++ (true :: pt) = (unary (k + 1)).reverse ++ pt by
      simp [unary, List.replicate_succ, List.reverse_cons, List.append_assoc]] at h2
    rw [show List.replicate k true ++ (true :: pctAcc) = List.replicate (k + 1) true ++ pctAcc by
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runCopyNextForPush (v : UVar) (y w : List Bool) (nxt : ℕ)
    (rest pt pcAcc pct : List Bool) (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .copyNextForPush) v [] y w (unary nxt ++ rest) pt pcAcc pct [] [] me [])
      (some (mkUCfg (some (.revProg 2)) .b0 [] y w rest ((unary nxt).reverse ++ pt)
        (List.replicate nxt true ++ pcAcc) pct [] [] me []))
      (nxt + 1) := by
  induction nxt generalizing v pt pcAcc with
  | zero =>
    apply evals_step
    apply uStep_mk
    simp [unary, uProg, mkUStk, upd_prog, upd_progTmp, uVarOfBoolOpt, uVarIsTrue]
  | succ nxt ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .copyNextForPush) v [] y w (unary (nxt + 1) ++ rest) pt pcAcc pct [] [] me [])
        (some (mkUCfg (some .copyNextForPush) .b1 [] y w (unary nxt ++ rest) (true :: pt)
          (true :: pcAcc) pct [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_prog, upd_progTmp, upd_pc,
        uVarOfBoolOpt, uVarIsTrue]
    have h2 := ih .b1 (true :: pt) (true :: pcAcc)
    rw [show (unary nxt).reverse ++ (true :: pt) = (unary (nxt + 1)).reverse ++ pt by
      simp [unary, List.replicate_succ, List.reverse_cons, List.append_assoc]] at h2
    rw [show List.replicate nxt true ++ (true :: pcAcc) = List.replicate (nxt + 1) true ++ pcAcc by
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runCopyKForPop (v : UVar) (y : List Bool) (k : ℕ) (rest pt pctAcc : List Bool)
    (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .copyKForPop) v [] y [] (unary k ++ rest) pt [] pctAcc [] [] me [])
      (some (mkUCfg (some (.seekMem true)) .b0 [] y [] rest ((unary k).reverse ++ pt) []
        (List.replicate k true ++ pctAcc) [] [] me []))
      (k + 1) := by
  induction k generalizing v pt pctAcc with
  | zero =>
    apply evals_step
    apply uStep_mk
    simp [unary, uProg, mkUStk, upd_prog, upd_progTmp, uVarOfBoolOpt, uVarIsTrue]
  | succ k ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .copyKForPop) v [] y [] (unary (k + 1) ++ rest) pt [] pctAcc [] [] me [])
        (some (mkUCfg (some .copyKForPop) .b1 [] y [] (unary k ++ rest) (true :: pt) [] (true :: pctAcc) [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_prog, upd_progTmp, upd_pcTmp,
        uVarOfBoolOpt, uVarIsTrue]
    have h2 := ih .b1 (true :: pt) (true :: pctAcc)
    rw [show (unary k).reverse ++ (true :: pt) = (unary (k + 1)).reverse ++ pt by
      simp [unary, List.replicate_succ, List.reverse_cons, List.append_assoc]] at h2
    rw [show List.replicate k true ++ (true :: pctAcc) = List.replicate (k + 1) true ++ pctAcc by
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runPopSkip1 (v : UVar) (y : List Bool) (n : ℕ) (rest pt : List Bool)
    (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .popSkip1) v [] y [] (unary n ++ rest) pt [] [] [] [] me [])
      (some (mkUCfg (some .copyToPC) .b0 [] y [] rest ((unary n).reverse ++ pt) [] [] [] [] me []))
      (n + 1) := by
  induction n generalizing v pt with
  | zero =>
    apply evals_step
    apply uStep_mk
    simp [unary, uProg, mkUStk, upd_prog, upd_progTmp, uVarOfBoolOpt, uVarIsTrue]
  | succ n ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .popSkip1) v [] y [] (unary (n + 1) ++ rest) pt [] [] [] [] me [])
        (some (mkUCfg (some .popSkip1) .b1 [] y [] (unary n ++ rest) (true :: pt) [] [] [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_prog, upd_progTmp,
        uVarOfBoolOpt, uVarIsTrue]
    have h2 := ih .b1 (true :: pt)
    rw [show (unary n).reverse ++ (true :: pt) = (unary (n + 1)).reverse ++ pt by
      simp [unary, List.replicate_succ, List.reverse_cons, List.append_assoc]] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runPopSkip2a (v : UVar) (y : List Bool) (n : ℕ) (rest pt : List Bool)
    (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .popSkip2a) v [] y [] (unary n ++ rest) pt [] [] [] [] me [])
      (some (mkUCfg (some .popSkip2b) .b0 [] y [] rest ((unary n).reverse ++ pt) [] [] [] [] me []))
      (n + 1) := by
  induction n generalizing v pt with
  | zero =>
    apply evals_step
    apply uStep_mk
    simp [unary, uProg, mkUStk, upd_prog, upd_progTmp, uVarOfBoolOpt, uVarIsTrue]
  | succ n ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .popSkip2a) v [] y [] (unary (n + 1) ++ rest) pt [] [] [] [] me [])
        (some (mkUCfg (some .popSkip2a) .b1 [] y [] (unary n ++ rest) (true :: pt) [] [] [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_prog, upd_progTmp,
        uVarOfBoolOpt, uVarIsTrue]
    have h2 := ih .b1 (true :: pt)
    rw [show (unary n).reverse ++ (true :: pt) = (unary (n + 1)).reverse ++ pt by
      simp [unary, List.replicate_succ, List.reverse_cons, List.append_assoc]] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runPopSkip2b (v : UVar) (y : List Bool) (n : ℕ) (rest pt : List Bool)
    (me : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some .popSkip2b) v [] y [] (unary n ++ rest) pt [] [] [] [] me [])
      (some (mkUCfg (some .copyToPC) .b0 [] y [] rest ((unary n).reverse ++ pt) [] [] [] [] me []))
      (n + 1) := by
  induction n generalizing v pt with
  | zero =>
    apply evals_step
    apply uStep_mk
    simp [unary, uProg, mkUStk, upd_prog, upd_progTmp, uVarOfBoolOpt, uVarIsTrue]
  | succ n ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .popSkip2b) v [] y [] (unary (n + 1) ++ rest) pt [] [] [] [] me [])
        (some (mkUCfg (some .popSkip2b) .b1 [] y [] (unary n ++ rest) (true :: pt) [] [] [] [] me [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [unary, List.replicate_succ, uProg, mkUStk, upd_prog, upd_progTmp,
        uVarOfBoolOpt, uVarIsTrue]
    have h2 := ih .b1 (true :: pt)
    rw [show (unary n).reverse ++ (true :: pt) = (unary (n + 1)).reverse ++ pt by
      simp [unary, List.replicate_succ, List.reverse_cons, List.append_assoc]] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runSeekOneStack (isPop : Bool) (v : UVar) (y w pr pt pc pctRest : List Bool)
    (s : List Bool) (meRest mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.seekMem isPop)) v [] y w pr pt pc (true :: pctRest) [] []
        (s.map some ++ [none] ++ meRest) mt)
      (some (mkUCfg (some (.seekMem isPop)) .init [] y w pr pt pc pctRest [] []
        meRest ((s.map some ++ [none]).reverse ++ mt)))
      (s.length + 1) := by
  induction s generalizing v mt with
  | nil =>
    apply evals_step
    apply uStep_mk
    simp [uProg, mkUStk, upd_mem, upd_memTmp, upd_pcTmp,
      uVarOfBoolOpt, uVarOfMemOpt, uVarIsSome, uVarIsSep]
  | cons b t ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some (.seekMem isPop)) v [] y w pr pt pc (true :: pctRest) [] []
          (some b :: (t.map some ++ [none] ++ meRest)) mt)
        (some (mkUCfg (some (.seekMem isPop)) (uVarOfMemOpt (some (some b))) [] y w pr pt pc
          (true :: pctRest) [] [] (t.map some ++ [none] ++ meRest) (some b :: mt))) 1 := by
      apply evals_step
      apply uStep_mk
      cases b <;> simp [uProg, mkUStk, upd_mem, upd_memTmp,
        uVarOfBoolOpt, uVarOfMemOpt, uVarIsSome, uVarIsSep, uVarIsTrue]
    have h2 := ih (uVarOfMemOpt (some (some b))) (some b :: mt)
    have hrev : (t.map some ++ [none]).reverse ++ (some b :: mt) =
        ((b :: t).map some ++ [none]).reverse ++ mt := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at h2
    simpa [List.length_cons, List.map_cons, List.cons_append] using
      evals_weaken (evals_chain h1 h2) (by omega)

private def runSeekStacks (isPop : Bool) (v : UVar) (y w pr pt pc pctRest : List Bool)
    (pref suf : List (List Bool)) (mt : List (Option Bool)) :
    EvalsToInTime uTM.step
      (mkUCfg (some (.seekMem isPop)) v [] y w pr pt pc
        (List.replicate pref.length true ++ pctRest) [] []
        (encodeStacks (pref ++ suf)) mt)
      (some (mkUCfg (some (.seekMem isPop)) (if pref.isEmpty then v else .init) [] y w pr pt pc
        pctRest [] [] (encodeStacks suf) ((encodeStacks pref).reverse ++ mt)))
      (encodeStacks pref).length := by
  induction pref generalizing v mt with
  | nil =>
    simpa [encodeStacks] using EvalsToInTime.refl uTM.step _
  | cons s rest ih =>
    have h1 := runSeekOneStack isPop v y w pr pt pc (List.replicate rest.length true ++ pctRest)
      s (encodeStacks (rest ++ suf)) mt
    have h2 := ih .init ((s.map some ++ [none]).reverse ++ mt)
    have hrev : (encodeStacks rest).reverse ++ ((s.map some ++ [none]).reverse ++ mt) =
        (encodeStacks (s :: rest)).reverse ++ mt := by
      simp [encodeStacks_cons, List.append_assoc]
    rw [hrev] at h2
    have hvar : (if rest.isEmpty then UVar.init else UVar.init) =
        (if (s :: rest).isEmpty then v else UVar.init) := by
      cases rest <;> rfl
    rw [hvar] at h2
    have hstep := evals_chain h1 h2
    have hlen : s.length + 1 + (encodeStacks rest).length = (encodeStacks (s :: rest)).length := by
      simp [encodeStacks_cons]; omega
    simpa [List.length_cons, List.replicate_succ, List.cons_append, encodeStacks_cons, hlen] using hstep

private def runOneSimStep (v : UVar) (prog : List UInstr) (pcN : ℕ) (stks : List (List Bool))
    (budget : List Bool) :
    match stepUMach prog pcN stks with
    | Sum.inl acc =>
      EvalsToInTime uTM.step
        (mkUCfg (some .fetchInstr) v [] budget [] (encodeProg prog) [] (List.replicate pcN true)
          [] [] [] (encodeStacks stks) [])
        (some (haltList uTM [acc]))
        (4 * (encodeProg prog).length + 4 * (encodeStacks stks).length + pcN + budget.length + 30)
    | Sum.inr (pc', stks') =>
      EvalsToInTime uTM.step
        (mkUCfg (some .fetchInstr) v [] budget [] (encodeProg prog) [] (List.replicate pcN true)
          [] [] [] (encodeStacks stks) [])
        (some (mkUCfg (some .simStep) .init [] budget [] (encodeProg prog) []
          (List.replicate pc' true) [] [] [] (encodeStacks stks') []))
        (4 * (encodeProg prog).length + 4 * (encodeStacks stks).length + pcN + 30) := by
  by_cases hpc : pcN < prog.length
  · have hsplit : prog = prog.take pcN ++ prog[pcN] :: prog.drop (pcN + 1) := by
      rw [List.cons_getElem_drop_succ (h := hpc), List.take_append_drop]
    set pref := prog.take pcN
    set ins := prog[pcN]'hpc
    set suf := prog.drop (pcN + 1)
    have hpref_len : pref.length = pcN := List.length_take_of_le (Nat.le_of_lt hpc)
    have hprog_get : prog[pcN]? = some ins := List.getElem?_eq_getElem hpc
    have hfetch0 := runFetchInstr_skip v budget pref (ins :: suf) [] [] (encodeStacks stks)
    rw [← hsplit, hpref_len, List.append_nil, List.append_nil] at hfetch0
    set vMid : UVar := if pref.isEmpty then v else match pref.getLast? with
      | some (.halt b) => uVarOfBoolOpt (some b)
      | _ => .b0
    have htoExec : EvalsToInTime uTM.step
        (mkUCfg (some .fetchInstr) vMid [] budget [] (encodeProg (ins :: suf))
          (encodeProgPref pref).reverse [] [] [] [] (encodeStacks stks) [])
        (some (mkUCfg (some .execInstr) .init [] budget [] (encodeProg (ins :: suf))
          (encodeProgPref pref).reverse [] [] [] [] (encodeStacks stks) [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_pc, uVarOfBoolOpt, uVarIsSome]
    have hAtExec := evals_chain hfetch0 htoExec
    have hpref_le : (encodeProgPref pref).length ≤ (encodeProg prog).length := by
      rw [hsplit]; exact encodeProgPref_length_le pref (ins :: suf)
    have hfull_eq : (encodeProgPref pref).reverse.reverse ++ encodeProg (ins :: suf) = encodeProg prog := by
      rw [List.reverse_reverse, ← encodeProg_append, ← hsplit]
    cases hins : ins with
    | halt acc =>
      simp only [stepUMach, hprog_get, hins]
      have hhalt : EvalsToInTime uTM.step
          (mkUCfg (some .execInstr) .init [] budget [] (encodeProg (.halt acc :: suf))
            (encodeProgPref pref).reverse [] [] [] [] (encodeStacks stks) [])
          (some (mkUCfg (some (.drain acc 0)) (uVarOfBoolOpt (some acc)) [] budget []
            (encodeProg suf) (false :: false :: true :: (encodeProgPref pref).reverse)
            [] [] [] [] (encodeStacks stks) [])) 1 := by
        apply evals_step
        apply uStep_mk
        cases acc <;> simp [encodeProg, encodeInstr, uProg, mkUStk, upd_prog, upd_progTmp,
          uVarOfBoolOpt, uVarIsTrue]
      have hdrain := runDrain acc (uVarOfBoolOpt (some acc)) [] budget []
        (encodeProg suf) (false :: false :: true :: (encodeProgPref pref).reverse)
        [] [] [] [] (encodeStacks stks) []
      have hlen_suf : (encodeProg suf).length ≤ (encodeProg prog).length := by
        rw [hsplit, hins, encodeProg_append]; simp [encodeProg, encodeInstr]; omega
      rw [hins] at hAtExec
      exact evals_weaken (evals_chain (evals_chain hAtExec hhalt) hdrain)
        (by simp; omega)
    | jmp nxt =>
      simp only [stepUMach, hprog_get, hins]
      have hexec : EvalsToInTime uTM.step
          (mkUCfg (some .execInstr) .init [] budget [] (encodeProg (.jmp nxt :: suf))
            (encodeProgPref pref).reverse [] [] [] [] (encodeStacks stks) [])
          (some (mkUCfg (some .copyToPC) .b1 [] budget [] (unary nxt ++ encodeProg suf)
            (true :: false :: true :: (encodeProgPref pref).reverse) [] [] [] [] (encodeStacks stks) [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [encodeProg, encodeInstr, uProg, mkUStk, upd_prog, upd_progTmp,
          uVarOfBoolOpt, uVarIsTrue]
      have hcopy := runCopyToPC .b1 budget nxt (encodeProg suf)
        (true :: false :: true :: (encodeProgPref pref).reverse) [] (encodeStacks stks)
      rw [List.append_nil] at hcopy
      have hrev := runRevProg 1 .b0 [] budget [] (encodeProg suf)
        ((unary nxt).reverse ++ (true :: false :: true :: (encodeProgPref pref).reverse))
        (List.replicate nxt true) [] [] [] (encodeStacks stks) []
      have hrestore : ((unary nxt).reverse ++ (true :: false :: true :: (encodeProgPref pref).reverse)).reverse ++
          encodeProg suf = encodeProg prog := by
        rw [hsplit, hins, encodeProg_append]
        simp [encodeProg, encodeInstr, List.append_assoc]
      have hnxt_le : nxt + 1 ≤ (encodeProg prog).length := by
        rw [hsplit, hins, encodeProg_append]; simp [encodeProg, encodeInstr, unary]; omega
      have hpt_le : ((unary nxt).reverse ++ (true :: false :: true :: (encodeProgPref pref).reverse)).length ≤
          (encodeProg prog).length := by
        rw [hsplit, hins, encodeProg_append]; simp [encodeProg, encodeInstr, unary]; omega
      rw [hrestore] at hrev
      dsimp only [uRevProgTarget] at hrev
      rw [hins] at hAtExec
      exact evals_weaken (evals_chain (evals_chain (evals_chain hAtExec hexec) hcopy) hrev)
        (by omega)
    | push k b nxt =>
      simp only [stepUMach, hprog_get, hins]
      have hexec : EvalsToInTime uTM.step
          (mkUCfg (some .execInstr) .init [] budget [] (encodeProg (.push k b nxt :: suf))
            (encodeProgPref pref).reverse [] [] [] [] (encodeStacks stks) [])
          (some (mkUCfg (some .copyKForPush) (uVarOfBoolOpt (some b)) [] budget [b]
            (unary k ++ (unary nxt ++ encodeProg suf))
            (b :: false :: true :: true :: (encodeProgPref pref).reverse)
            [] [] [] [] (encodeStacks stks) [])) 1 := by
        apply evals_step
        apply uStep_mk
        cases b <;> simp [encodeProg, encodeInstr, List.append_assoc, uProg, mkUStk,
          upd_prog, upd_progTmp, upd_w, uVarOfBoolOpt, uVarIsTrue]
      have hcopyK := runCopyKForPush (uVarOfBoolOpt (some b)) budget [b] k
        (unary nxt ++ encodeProg suf)
        (b :: false :: true :: true :: (encodeProgPref pref).reverse) [] (encodeStacks stks)
      rw [List.append_nil] at hcopyK
      have hcopyN := runCopyNextForPush .b0 budget [b] nxt (encodeProg suf)
        ((unary k).reverse ++ (b :: false :: true :: true :: (encodeProgPref pref).reverse))
        [] (List.replicate k true) (encodeStacks stks)
      rw [List.append_nil] at hcopyN
      have hrevP := runRevProg 2 .b0 [] budget [b] (encodeProg suf)
        ((unary nxt).reverse ++ ((unary k).reverse ++ (b :: false :: true :: true :: (encodeProgPref pref).reverse)))
        (List.replicate nxt true) (List.replicate k true) [] [] (encodeStacks stks) []
      have hrestore : ((unary nxt).reverse ++ ((unary k).reverse ++
            (b :: false :: true :: true :: (encodeProgPref pref).reverse))).reverse ++
          encodeProg suf = encodeProg prog := by
        rw [hsplit, hins, encodeProg_append]
        simp [encodeProg, encodeInstr, List.append_assoc]
      have hk_le : k + 1 ≤ (encodeProg prog).length := by
        rw [hsplit, hins, encodeProg_append]; simp [encodeProg, encodeInstr, unary]; omega
      have hnxt_le : nxt + 1 ≤ (encodeProg prog).length := by
        rw [hsplit, hins, encodeProg_append]; simp [encodeProg, encodeInstr, unary]; omega
      have hsum_push : (encodeProgPref pref).length + (k + 1) + (nxt + 1) + 4 ≤ (encodeProg prog).length := by
        rw [hsplit, hins, encodeProg_append]; simp [encodeProg, encodeInstr, unary]; omega
      have hpt_le : ((unary nxt).reverse ++ ((unary k).reverse ++
            (b :: false :: true :: true :: (encodeProgPref pref).reverse))).length ≤
          (encodeProg prog).length := by
        rw [hsplit, hins, encodeProg_append]; simp [encodeProg, encodeInstr, unary]; omega
      rw [hrestore] at hrevP
      rw [hins] at hAtExec
      have hAtSeek := evals_chain (evals_chain (evals_chain (evals_chain hAtExec hexec) hcopyK) hcopyN) hrevP
      dsimp only [uRevProgTarget] at hAtSeek
      split_ifs with hk
      · have hstks_split : stks = stks.take k ++ stks[k] :: stks.drop (k + 1) := by
          rw [List.cons_getElem_drop_succ (h := hk), List.take_append_drop]
        have htk_len : (stks.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
        have hseek0 := runSeekStacks false .init budget [b] (encodeProg prog) []
          (List.replicate nxt true) [] (stks.take k) (stks[k] :: stks.drop (k + 1)) []
        rw [← hstks_split, htk_len, List.append_nil, List.append_nil] at hseek0
        simp only [ite_self] at hseek0
        have htoPush : EvalsToInTime uTM.step
            (mkUCfg (some (.seekMem false)) .init [] budget [b] (encodeProg prog) []
              (List.replicate nxt true) [] [] []
              (encodeStacks (stks[k] :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)
            (some (mkUCfg (some .doPush) .init [] budget [b] (encodeProg prog) []
              (List.replicate nxt true) [] [] []
              (encodeStacks (stks[k] :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)) 1 := by
          apply evals_step
          apply uStep_mk
          simp [uProg, mkUStk, uVarOfBoolOpt, uVarIsSome]
        have hdoPush : EvalsToInTime uTM.step
            (mkUCfg (some .doPush) .init [] budget [b] (encodeProg prog) []
              (List.replicate nxt true) [] [] []
              (encodeStacks (stks[k] :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)
            (some (mkUCfg (some (.revMem 0)) (uVarOfBoolOpt (some b)) [] budget [] (encodeProg prog) []
              (List.replicate nxt true) [] [] []
              (encodeStacks ((b :: stks[k]) :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)) 1 := by
          apply evals_step
          apply uStep_mk
          cases hsk : stks[k] with
          | nil =>
            cases b <;> simp [encodeStacks_cons, uProg, mkUStk, upd_w, upd_mem,
              uVarOfBoolOpt, uVarOfMemOpt, uVarIsSome, uVarIsTrue]
          | cons b0 t0 =>
            cases b0 <;> cases b <;> simp [encodeStacks_cons, uProg, mkUStk, upd_w, upd_mem,
              uVarOfBoolOpt, uVarOfMemOpt, uVarIsSome, uVarIsTrue]
        have hrevM := runRevMem 0 (uVarOfBoolOpt (some b)) [] budget [] (encodeProg prog) []
          (List.replicate nxt true) [] [] []
          (encodeStacks ((b :: stks[k]) :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse
        have hset_eq : (encodeStacks (stks.take k)).reverse.reverse ++
            encodeStacks ((b :: stks[k]) :: stks.drop (k + 1)) =
            encodeStacks (stks.set k (b :: stks[k])) := by
          rw [List.reverse_reverse, ← encodeStacks_append]
          congr 1
          rw [List.set_eq_take_cons_drop _ hk]
        rw [hset_eq] at hrevM
        have htk_le : (encodeStacks (stks.take k)).length ≤ (encodeStacks stks).length := by
          rw [hstks_split, encodeStacks_append]; simp
        exact evals_weaken
          (evals_chain (evals_chain (evals_chain (evals_chain hAtSeek hseek0) htoPush) hdoPush) hrevM)
          (by simp only [List.length_reverse]; omega)
      · have hge : stks.length ≤ k := Nat.le_of_not_lt hk
        have hseekAll := runSeekStacks false .init budget [b] (encodeProg prog) []
          (List.replicate nxt true) (List.replicate (k - stks.length) true) stks [] []
        rw [List.append_nil, List.append_nil, ← List.replicate_add,
          show stks.length + (k - stks.length) = k by omega] at hseekAll
        simp only [ite_self] at hseekAll
        by_cases hkeq : k = stks.length
        · have hsub0 : k - stks.length = 0 := by omega
          rw [hsub0, List.replicate_zero] at hseekAll
          have htoPush : EvalsToInTime uTM.step
              (mkUCfg (some (.seekMem false)) .init [] budget [b] (encodeProg prog) []
                (List.replicate nxt true) [] [] [] [] (encodeStacks stks).reverse)
              (some (mkUCfg (some .doPush) .init [] budget [b] (encodeProg prog) []
                (List.replicate nxt true) [] [] [] [] (encodeStacks stks).reverse)) 1 := by
            apply evals_step
            apply uStep_mk
            simp [uProg, mkUStk, uVarOfBoolOpt, uVarIsSome]
          have hfail : EvalsToInTime uTM.step
              (mkUCfg (some .doPush) .init [] budget [b] (encodeProg prog) []
                (List.replicate nxt true) [] [] [] [] (encodeStacks stks).reverse)
              (some (mkUCfg (some (.drain false 0)) .init [] budget [b] (encodeProg prog) []
                (List.replicate nxt true) [] [] [] [] (encodeStacks stks).reverse)) 1 := by
            apply evals_step
            apply uStep_mk
            simp [uProg, mkUStk, uVarOfMemOpt, uVarIsSome]
          have hdrain := runDrain false .init [] budget [b] (encodeProg prog) []
            (List.replicate nxt true) [] [] [] [] (encodeStacks stks).reverse
          exact evals_weaken
            (evals_chain (evals_chain (evals_chain (evals_chain hAtSeek hseekAll) htoPush) hfail) hdrain)
            (by simp [unary]; omega)
        · let d := k - stks.length - 1
          have hd : k - stks.length = d + 1 := by omega
          rw [hd, List.replicate_succ] at hseekAll
          have hfail : EvalsToInTime uTM.step
              (mkUCfg (some (.seekMem false)) .init [] budget [b] (encodeProg prog) []
                (List.replicate nxt true) (true :: List.replicate d true) [] [] [] (encodeStacks stks).reverse)
              (some (mkUCfg (some (.drain false 0)) .init [] budget [b] (encodeProg prog) []
                (List.replicate nxt true) (true :: List.replicate d true) [] [] [] (encodeStacks stks).reverse)) 1 := by
            apply evals_step
            apply uStep_mk
            simp [uProg, mkUStk, upd_mem, uVarOfBoolOpt, uVarOfMemOpt, uVarIsSome]
          have hdrain := runDrain false .init [] budget [b] (encodeProg prog) []
            (List.replicate nxt true) (true :: List.replicate d true) [] [] [] (encodeStacks stks).reverse
          exact evals_weaken
            (evals_chain (evals_chain (evals_chain hAtSeek hseekAll) hfail) hdrain)
            (by simp [unary]; omega)
    | pop k n0 n1 n2 =>
      simp only [stepUMach, hprog_get, hins]
      have hexec : EvalsToInTime uTM.step
          (mkUCfg (some .execInstr) .init [] budget [] (encodeProg (.pop k n0 n1 n2 :: suf))
            (encodeProgPref pref).reverse [] [] [] [] (encodeStacks stks) [])
          (some (mkUCfg (some .copyKForPop) .b1 [] budget []
            (unary k ++ (unary n0 ++ (unary n1 ++ (unary n2 ++ encodeProg suf))))
            (true :: true :: true :: (encodeProgPref pref).reverse)
            [] [] [] [] (encodeStacks stks) [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [encodeProg, encodeInstr, List.append_assoc, uProg, mkUStk, upd_prog, upd_progTmp,
          uVarOfBoolOpt, uVarIsTrue]
      have hcopyK := runCopyKForPop .b1 budget k
        (unary n0 ++ (unary n1 ++ (unary n2 ++ encodeProg suf)))
        (true :: true :: true :: (encodeProgPref pref).reverse) [] (encodeStacks stks)
      rw [List.append_nil] at hcopyK
      set ptK := (unary k).reverse ++ (true :: true :: true :: (encodeProgPref pref).reverse)
      set prN0 := unary n0 ++ (unary n1 ++ (unary n2 ++ encodeProg suf))
      have hAtSeek := evals_chain (evals_chain (by rw [hins] at hAtExec; exact hAtExec) hexec) hcopyK
      have hlen_all : (encodeProgPref pref).length + (k + 1) + (n0 + 1) + (n1 + 1) + (n2 + 1) +
          (encodeProg suf).length + 3 = (encodeProg prog).length := by
        rw [hsplit, hins, encodeProg_append]; simp [encodeProg, encodeInstr, unary]; omega
      have hptK_len : ptK.length = (encodeProgPref pref).length + (k + 1) + 3 := by
        simp [ptK, unary]; omega
      have hprN0_len : prN0.length = (n0 + 1) + (n1 + 1) + (n2 + 1) + (encodeProg suf).length := by
        simp [prN0, unary]; omega
      split_ifs with hk
      · have hstks_split : stks = stks.take k ++ stks[k] :: stks.drop (k + 1) := by
          rw [List.cons_getElem_drop_succ (h := hk), List.take_append_drop]
        have htk_len : (stks.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
        have hseek0 := runSeekStacks true .b0 budget [] prN0 ptK [] []
          (stks.take k) (stks[k] :: stks.drop (k + 1)) []
        rw [← hstks_split, htk_len, List.append_nil, List.append_nil] at hseek0
        set vPop : UVar := if (stks.take k).isEmpty then .b0 else .init
        have htoPop : EvalsToInTime uTM.step
            (mkUCfg (some (.seekMem true)) vPop [] budget [] prN0 ptK [] [] [] []
              (encodeStacks (stks[k] :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)
            (some (mkUCfg (some .doPop) .init [] budget [] prN0 ptK [] [] [] []
              (encodeStacks (stks[k] :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)) 1 := by
          apply evals_step
          apply uStep_mk
          simp [uProg, mkUStk, uVarOfBoolOpt, uVarIsSome]
        have hAtPop := evals_chain (evals_chain hAtSeek hseek0) htoPop
        have htk_le : (encodeStacks (stks.take k)).length ≤ (encodeStacks stks).length := by
          rw [hstks_split, encodeStacks_append]; simp
        cases hsk : stks[k] with
        | nil =>
          have hdoPop : EvalsToInTime uTM.step
              (mkUCfg (some .doPop) .init [] budget [] prN0 ptK [] [] [] []
                (encodeStacks ([] :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)
              (some (mkUCfg (some (.revMem 1)) .sep [] budget [] prN0 ptK [] [] [] []
                (encodeStacks ([] :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)) 1 := by
            apply evals_step
            apply uStep_mk
            simp [encodeStacks_cons, uProg, mkUStk, upd_mem, uVarOfMemOpt, uVarIsSome, uVarIsSep]
          have hrevM := runRevMem 1 .sep [] budget [] prN0 ptK [] [] [] []
            (encodeStacks ([] :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse
          have hme_eq : (encodeStacks (stks.take k)).reverse.reverse ++
              encodeStacks ([] :: stks.drop (k + 1)) = encodeStacks stks := by
            rw [List.reverse_reverse, ← encodeStacks_append, ← hsk, ← hstks_split]
          rw [hme_eq] at hrevM
          dsimp only [uRevMemTarget] at hrevM
          have hcopy0 := runCopyToPC .init budget n0 (unary n1 ++ (unary n2 ++ encodeProg suf)) ptK [] (encodeStacks stks)
          rw [List.append_nil] at hcopy0
          have hrevP := runRevProg 1 .b0 [] budget [] (unary n1 ++ (unary n2 ++ encodeProg suf))
            ((unary n0).reverse ++ ptK) (List.replicate n0 true) [] [] [] (encodeStacks stks) []
          have hrestore : ((unary n0).reverse ++ ptK).reverse ++
              (unary n1 ++ (unary n2 ++ encodeProg suf)) = encodeProg prog := by
            rw [hsplit, hins, encodeProg_append]
            simp [ptK, encodeProg, encodeInstr, List.append_assoc]
          rw [hrestore] at hrevP
          dsimp only [uRevProgTarget] at hrevP
          rw [hsk] at hAtPop
          exact evals_weaken
            (evals_chain (evals_chain (evals_chain (evals_chain hAtPop hdoPop) hrevM) hcopy0) hrevP)
            (by simp [unary, hptK_len]; omega)
        | cons b0 rest0 =>
          cases b0 with
          | false =>
            have hdoPop : EvalsToInTime uTM.step
                (mkUCfg (some .doPop) .init [] budget [] prN0 ptK [] [] [] []
                  (encodeStacks ((false :: rest0) :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)
                (some (mkUCfg (some (.revMem 2)) .b0 [] budget [] prN0 ptK [] [] [] []
                  (encodeStacks (rest0 :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)) 1 := by
              apply evals_step
              apply uStep_mk
              simp [encodeStacks_cons, uProg, mkUStk, upd_mem, uVarOfMemOpt, uVarIsSome, uVarIsSep, uVarIsTrue]
            have hrevM := runRevMem 2 .b0 [] budget [] prN0 ptK [] [] [] []
              (encodeStacks (rest0 :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse
            have hme_eq : (encodeStacks (stks.take k)).reverse.reverse ++
                encodeStacks (rest0 :: stks.drop (k + 1)) = encodeStacks (stks.set k rest0) := by
              rw [List.reverse_reverse, ← encodeStacks_append]
              congr 1; rw [List.set_eq_take_cons_drop _ hk]
            rw [hme_eq] at hrevM
            dsimp only [uRevMemTarget] at hrevM
            have hskip0 := runPopSkip1 .init budget n0 (unary n1 ++ (unary n2 ++ encodeProg suf)) ptK
              (encodeStacks (stks.set k rest0))
            have hcopy1 := runCopyToPC .b0 budget n1 (unary n2 ++ encodeProg suf)
              ((unary n0).reverse ++ ptK) [] (encodeStacks (stks.set k rest0))
            rw [List.append_nil] at hcopy1
            have hrevP := runRevProg 1 .b0 [] budget [] (unary n2 ++ encodeProg suf)
              ((unary n1).reverse ++ ((unary n0).reverse ++ ptK))
              (List.replicate n1 true) [] [] [] (encodeStacks (stks.set k rest0)) []
            have hrestore : ((unary n1).reverse ++ ((unary n0).reverse ++ ptK)).reverse ++
                (unary n2 ++ encodeProg suf) = encodeProg prog := by
              rw [hsplit, hins, encodeProg_append]
              simp [ptK, encodeProg, encodeInstr, List.append_assoc]
            rw [hrestore] at hrevP
            dsimp only [uRevProgTarget] at hrevP
            rw [hsk] at hAtPop
            exact evals_weaken
              (evals_chain (evals_chain (evals_chain (evals_chain (evals_chain hAtPop hdoPop) hrevM) hskip0) hcopy1) hrevP)
              (by simp [unary, hptK_len]; omega)
          | true =>
            have hdoPop : EvalsToInTime uTM.step
                (mkUCfg (some .doPop) .init [] budget [] prN0 ptK [] [] [] []
                  (encodeStacks ((true :: rest0) :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)
                (some (mkUCfg (some (.revMem 3)) .b1 [] budget [] prN0 ptK [] [] [] []
                  (encodeStacks (rest0 :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse)) 1 := by
              apply evals_step
              apply uStep_mk
              simp [encodeStacks_cons, uProg, mkUStk, upd_mem, uVarOfMemOpt, uVarIsSome, uVarIsSep, uVarIsTrue]
            have hrevM := runRevMem 3 .b1 [] budget [] prN0 ptK [] [] [] []
              (encodeStacks (rest0 :: stks.drop (k + 1))) (encodeStacks (stks.take k)).reverse
            have hme_eq : (encodeStacks (stks.take k)).reverse.reverse ++
                encodeStacks (rest0 :: stks.drop (k + 1)) = encodeStacks (stks.set k rest0) := by
              rw [List.reverse_reverse, ← encodeStacks_append]
              congr 1; rw [List.set_eq_take_cons_drop _ hk]
            rw [hme_eq] at hrevM
            dsimp only [uRevMemTarget] at hrevM
            have hskip0 := runPopSkip2a .init budget n0 (unary n1 ++ (unary n2 ++ encodeProg suf)) ptK
              (encodeStacks (stks.set k rest0))
            have hskip1 := runPopSkip2b .b0 budget n1 (unary n2 ++ encodeProg suf)
              ((unary n0).reverse ++ ptK) (encodeStacks (stks.set k rest0))
            have hcopy2 := runCopyToPC .b0 budget n2 (encodeProg suf)
              ((unary n1).reverse ++ ((unary n0).reverse ++ ptK)) [] (encodeStacks (stks.set k rest0))
            rw [List.append_nil] at hcopy2
            have hrevP := runRevProg 1 .b0 [] budget [] (encodeProg suf)
              ((unary n2).reverse ++ ((unary n1).reverse ++ ((unary n0).reverse ++ ptK)))
              (List.replicate n2 true) [] [] [] (encodeStacks (stks.set k rest0)) []
            have hrestore : ((unary n2).reverse ++ ((unary n1).reverse ++ ((unary n0).reverse ++ ptK))).reverse ++
                encodeProg suf = encodeProg prog := by
              rw [hsplit, hins, encodeProg_append]
              simp [ptK, encodeProg, encodeInstr, List.append_assoc]
            rw [hrestore] at hrevP
            dsimp only [uRevProgTarget] at hrevP
            rw [hsk] at hAtPop
            exact evals_weaken
              (evals_chain (evals_chain (evals_chain (evals_chain (evals_chain (evals_chain hAtPop hdoPop) hrevM) hskip0) hskip1) hcopy2) hrevP)
              (by simp [unary, hptK_len]; omega)
      · have hge : stks.length ≤ k := Nat.le_of_not_lt hk
        have hseekAll := runSeekStacks true .b0 budget [] prN0 ptK []
          (List.replicate (k - stks.length) true) stks [] []
        rw [List.append_nil, List.append_nil, ← List.replicate_add,
          show stks.length + (k - stks.length) = k by omega] at hseekAll
        set vPopAll : UVar := if stks.isEmpty then .b0 else .init
        by_cases hkeq : k = stks.length
        · have hsub0 : k - stks.length = 0 := by omega
          rw [hsub0, List.replicate_zero] at hseekAll
          have htoPop : EvalsToInTime uTM.step
              (mkUCfg (some (.seekMem true)) vPopAll [] budget [] prN0 ptK [] [] [] [] [] (encodeStacks stks).reverse)
              (some (mkUCfg (some .doPop) .init [] budget [] prN0 ptK [] [] [] [] [] (encodeStacks stks).reverse)) 1 := by
            apply evals_step
            apply uStep_mk
            simp [uProg, mkUStk, uVarOfBoolOpt, uVarIsSome]
          have hfail : EvalsToInTime uTM.step
              (mkUCfg (some .doPop) .init [] budget [] prN0 ptK [] [] [] [] [] (encodeStacks stks).reverse)
              (some (mkUCfg (some (.drain false 0)) .init [] budget [] prN0 ptK [] [] [] [] [] (encodeStacks stks).reverse)) 1 := by
            apply evals_step
            apply uStep_mk
            simp [uProg, mkUStk, upd_mem, uVarOfMemOpt, uVarIsSome]
          have hdrain := runDrain false .init [] budget [] prN0 ptK [] [] [] [] [] (encodeStacks stks).reverse
          exact evals_weaken
            (evals_chain (evals_chain (evals_chain (evals_chain hAtSeek hseekAll) htoPop) hfail) hdrain)
            (by simp [hptK_len, hprN0_len]; omega)
        · let d := k - stks.length - 1
          have hd : k - stks.length = d + 1 := by omega
          rw [hd, List.replicate_succ] at hseekAll
          have hfail : EvalsToInTime uTM.step
              (mkUCfg (some (.seekMem true)) vPopAll [] budget [] prN0 ptK [] (true :: List.replicate d true) [] [] [] (encodeStacks stks).reverse)
              (some (mkUCfg (some (.drain false 0)) .init [] budget [] prN0 ptK [] (true :: List.replicate d true) [] [] [] (encodeStacks stks).reverse)) 1 := by
            apply evals_step
            apply uStep_mk
            simp [uProg, mkUStk, upd_mem, uVarOfBoolOpt, uVarOfMemOpt, uVarIsSome]
          have hdrain := runDrain false .init [] budget [] prN0 ptK [] (true :: List.replicate d true) [] [] [] (encodeStacks stks).reverse
          exact evals_weaken
            (evals_chain (evals_chain (evals_chain hAtSeek hseekAll) hfail) hdrain)
            (by simp [hptK_len, hprN0_len]; omega)
  · have hge : prog.length ≤ pcN := Nat.le_of_not_lt hpc
    have hnone : prog[pcN]? = none := List.getElem?_eq_none hge
    simp only [stepUMach, hnone]
    have hskipAll := runFetchInstr_skip v budget prog [] [] (List.replicate (pcN - prog.length) true) (encodeStacks stks)
    rw [List.append_nil, List.append_nil, ← List.replicate_add,
      show prog.length + (pcN - prog.length) = pcN by omega] at hskipAll
    set vOob : UVar := if prog.isEmpty then v else match prog.getLast? with
      | some (.halt b) => uVarOfBoolOpt (some b)
      | _ => .b0
    have hpref_le : (encodeProgPref prog).length ≤ (encodeProg prog).length := by
      have := encodeProgPref_length_le prog []
      simpa using this
    by_cases hpceq : pcN = prog.length
    · have hsub0 : pcN - prog.length = 0 := by omega
      rw [hsub0, List.replicate_zero] at hskipAll
      have htoExec : EvalsToInTime uTM.step
          (mkUCfg (some .fetchInstr) vOob [] budget [] [false] (encodeProgPref prog).reverse
            [] [] [] [] (encodeStacks stks) [])
          (some (mkUCfg (some .execInstr) .init [] budget [] [false] (encodeProgPref prog).reverse
            [] [] [] [] (encodeStacks stks) [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_pc, uVarOfBoolOpt, uVarIsSome]
      have hfail : EvalsToInTime uTM.step
          (mkUCfg (some .execInstr) .init [] budget [] [false] (encodeProgPref prog).reverse
            [] [] [] [] (encodeStacks stks) [])
          (some (mkUCfg (some (.drain false 0)) .b0 [] budget [] [] (encodeProgPref prog).reverse
            [] [] [] [] (encodeStacks stks) [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_prog, uVarOfBoolOpt, uVarIsTrue]
      have hdrain := runDrain false .b0 [] budget [] [] (encodeProgPref prog).reverse
        [] [] [] [] (encodeStacks stks) []
      exact evals_weaken
        (evals_chain (evals_chain (evals_chain hskipAll htoExec) hfail) hdrain)
        (by simp; omega)
    · let d := pcN - prog.length - 1
      have hd : pcN - prog.length = d + 1 := by omega
      rw [hd, List.replicate_succ] at hskipAll
      have hfail : EvalsToInTime uTM.step
          (mkUCfg (some .fetchInstr) vOob [] budget [] [false] (encodeProgPref prog).reverse
            (true :: List.replicate d true) [] [] [] (encodeStacks stks) [])
          (some (mkUCfg (some (.drain false 0)) .b0 [] budget [] [] (encodeProgPref prog).reverse
            (List.replicate d true) [] [] [] (encodeStacks stks) [])) 1 := by
        apply evals_step
        apply uStep_mk
        simp [uProg, mkUStk, upd_pc, upd_prog, uVarOfBoolOpt, uVarIsSome, uVarIsTrue]
      have hdrain := runDrain false .b0 [] budget [] [] (encodeProgPref prog).reverse
        (List.replicate d true) [] [] [] (encodeStacks stks) []
      exact evals_weaken (evals_chain (evals_chain hskipAll hfail) hdrain)
        (by simp; omega)

private lemma stepUMach_bounds {prog : List UInstr} {pc pc' : ℕ}
    {stks stks' : List (List Bool)}
    (hstep : stepUMach prog pc stks = Sum.inr (pc', stks')) :
    pc' ≤ (encodeProg prog).length ∧
    (encodeStacks stks').length ≤ (encodeStacks stks).length + 1 := by
  cases hget : prog[pc]? with
  | none => simp [stepUMach, hget] at hstep
  | some ins =>
    have hmem : ins ∈ prog := List.mem_of_getElem? hget
    have hins_le := unary_length_le_encodeProg_of_mem hmem
    cases ins with
    | halt acc => simp [stepUMach, hget] at hstep
    | jmp nxt =>
      simp only [stepUMach, hget, Sum.inr.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      exact ⟨by simp [encodeInstr, unary] at hins_le; omega, le_add_right le_rfl⟩
    | push k b nxt =>
      simp only [stepUMach, hget] at hstep
      split_ifs at hstep with hk
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      refine ⟨by simp [encodeInstr, unary] at hins_le; omega, ?_⟩
      have hsp : stks = stks.take k ++ stks[k] :: stks.drop (k + 1) := by
        rw [List.cons_getElem_drop_succ (h := hk), List.take_append_drop]
      have hset : stks.set k (b :: stks[k]) = stks.take k ++ (b :: stks[k]) :: stks.drop (k + 1) :=
        List.set_eq_take_cons_drop _ hk
      have hlen_orig : (encodeStacks stks).length =
          (encodeStacks (stks.take k)).length + (stks[k].length + 1) +
            (encodeStacks (stks.drop (k + 1))).length := by
        have h1 : encodeStacks stks = encodeStacks (stks.take k ++ stks[k] :: stks.drop (k + 1)) :=
          congrArg encodeStacks hsp
        rw [h1, encodeStacks_append, encodeStacks_cons]
        simp; omega
      rw [hset, hlen_orig]
      simp [encodeStacks_append, encodeStacks_cons]; omega
    | pop k n0 n1 n2 =>
      simp only [stepUMach, hget] at hstep
      split_ifs at hstep with hk
      cases hsk : stks[k] with
      | nil =>
        simp only [hsk, Sum.inr.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        exact ⟨by simp [encodeInstr, unary] at hins_le; omega, le_add_right le_rfl⟩
      | cons b0 rest0 =>
        cases b0 <;> (
          simp only [hsk, Sum.inr.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          refine ⟨by simp [encodeInstr, unary] at hins_le; omega, ?_⟩
          have hsp : stks = stks.take k ++ stks[k] :: stks.drop (k + 1) := by
            rw [List.cons_getElem_drop_succ (h := hk), List.take_append_drop]
          have hset : stks.set k rest0 = stks.take k ++ rest0 :: stks.drop (k + 1) :=
            List.set_eq_take_cons_drop _ hk
          have hlen_orig : (encodeStacks stks).length =
              (encodeStacks (stks.take k)).length + (rest0.length + 2) +
                (encodeStacks (stks.drop (k + 1))).length := by
            have h1 : encodeStacks stks = encodeStacks (stks.take k ++ (stks[k]'hk) :: stks.drop (k + 1)) :=
              congrArg encodeStacks hsp
            rw [h1, hsk, encodeStacks_append, encodeStacks_cons]
            simp; omega
          rw [hset, hlen_orig]
          simp [encodeStacks_append, encodeStacks_cons]; omega)

private def runSim (v : UVar) (prog : List UInstr) (budget : List Bool) (pcN : ℕ)
    (stks : List (List Bool)) (hpc : pcN ≤ (encodeProg prog).length) :
    EvalsToInTime uTM.step
      (mkUCfg (some .simStep) v [] budget [] (encodeProg prog) [] (List.replicate pcN true)
        [] [] [] (encodeStacks stks) [])
      (some (haltList uTM [runUMach prog budget.length pcN stks]))
      ((budget.length + 1) * (6 * (encodeProg prog).length +
        5 * ((encodeStacks stks).length + budget.length) + 40)) := by
  induction budget generalizing v pcN stks with
  | nil =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .simStep) v [] [] [] (encodeProg prog) [] (List.replicate pcN true)
          [] [] [] (encodeStacks stks) [])
        (some (mkUCfg (some (.drain false 0)) .init [] [] [] (encodeProg prog) []
          (List.replicate pcN true) [] [] [] (encodeStacks stks) [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_y, uVarOfBoolOpt, uVarIsSome]
    have hdrain := runDrain false .init [] [] [] (encodeProg prog) []
      (List.replicate pcN true) [] [] [] (encodeStacks stks) []
    exact evals_weaken (evals_chain h1 hdrain) (by simp; omega)
  | cons b rest ih =>
    have h1 : EvalsToInTime uTM.step
        (mkUCfg (some .simStep) v [] (b :: rest) [] (encodeProg prog) []
          (List.replicate pcN true) [] [] [] (encodeStacks stks) [])
        (some (mkUCfg (some .fetchInstr) (uVarOfBoolOpt (some b)) [] rest []
          (encodeProg prog) [] (List.replicate pcN true) [] [] [] (encodeStacks stks) [])) 1 := by
      apply evals_step
      apply uStep_mk
      simp [uProg, mkUStk, upd_y, uVarIsSome_ofBoolOpt]
    have hstep := runOneSimStep (uVarOfBoolOpt (some b)) prog pcN stks rest
    cases hs : stepUMach prog pcN stks with
    | inl acc =>
      rw [hs] at hstep
      have hrun : runUMach prog (b :: rest).length pcN stks = acc := by
        simp [runUMach, hs]
      rw [hrun]
      exact evals_weaken (evals_chain h1 hstep) (by
        simp only [List.length_cons]
        nlinarith)
    | inr p =>
      rcases p with ⟨pc', stks'⟩
      rw [hs] at hstep
      have hrun : runUMach prog (b :: rest).length pcN stks =
          runUMach prog rest.length pc' stks' := by
        simp [runUMach, hs]
      rw [hrun]
      have ⟨hpc', hstks'⟩ := stepUMach_bounds hs
      have hrec := ih .init pc' stks' hpc'
      exact evals_weaken (evals_chain (evals_chain h1 hstep) hrec) (by
        simp only [List.length_cons]
        nlinarith)

private noncomputable def uTimePoly : Polynomial ℕ :=
  Polynomial.C 50 * Polynomial.X ^ 2 + Polynomial.C 100 * Polynomial.X + Polynomial.C 200

private lemma uTimePoly_eval (N : ℕ) :
    uTimePoly.eval N = 50 * N ^ 2 + 100 * N + 200 := by
  simp [uTimePoly]

private noncomputable def runUTotal (inp : List Bool × List Bool) :
    TM2OutputsInTime uTM (bitEncode inp) (some [evalU inp])
      (uTimePoly.eval (bitEncode inp).length) := by
  rcases inp with ⟨y, w⟩
  unfold TM2OutputsInTime
  simp only [Option.map_some, uTM_initList]
  have h1 := runUnpackY .init y (bitEncode w) []
  rw [List.append_nil] at h1
  have h2 := runRevY .b0 (bitEncode w) y.reverse []
  rw [List.reverse_reverse, List.append_nil] at h2
  have h3 := runUnpackW .init y w []
  rw [List.append_nil] at h3
  have hUnpacked := evals_chain (evals_chain h1 h2) h3
  change EvalsToInTime uTM.step
    (mkUCfg (some .unpackY) .init (delimit (bitEncode y) ++ bitEncode w) [] [] [] [] [] [] [] [] [] [])
    (some (haltList uTM [evalU (y, w)])) (uTimePoly.eval (bitEncode (y, w)).length)
  unfold evalU
  cases hp1 : parseUnary y with
  | none =>
    have hpy : parseY y = none := by simp [parseY, hp1]
    rw [hpy]
    have h4 := runParseNumStacks_none .init y w.reverse [] hp1
    exact evals_weaken (evals_chain hUnpacked h4)
      (by rw [uTimePoly_eval, bitEncode_pair_len]; simp; nlinarith)
  | some p1 =>
    rcases p1 with ⟨numStacks, r1⟩
    have hy1 : y = unary numStacks ++ r1 := parseUnary_eq_some_iff.mp hp1
    have h4 := runParseNumStacks_some .init numStacks r1 w.reverse []
    rw [List.append_nil] at h4
    have hAfterNS := evals_chain (by rw [hy1] at hUnpacked; exact hUnpacked) h4
    cases hp2 : parseProg r1 with
    | none =>
      have hpy : parseY y = none := by simp [parseY, hp1, hp2]
      rw [hpy]
      have h5 := runParseProg_none .b0 r1 w.reverse [] (List.replicate (numStacks + 1) none) hp2
      rw [hy1]
      exact evals_weaken (evals_chain hAfterNS h5)
        (by rw [uTimePoly_eval, bitEncode_pair_len]; simp [unary]; nlinarith)
    | some p2 =>
      rcases p2 with ⟨prog, r2⟩
      have hr1 : r1 = encodeProg prog ++ r2 := parseProg_eq_some_iff.mp hp2
      have h5 := runParseProg_some .b0 prog r2 w.reverse [] (List.replicate (numStacks + 1) none)
      rw [List.append_nil] at h5
      have h6 := runRevProg 0 .b0 [] r2 w.reverse [] (encodeProg prog).reverse [] [] [] []
        (List.replicate (numStacks + 1) none) []
      rw [List.reverse_reverse, List.append_nil] at h6
      dsimp only [uRevProgTarget] at h6
      have hAfterProg := evals_chain (evals_chain (by rw [hr1] at hAfterNS; exact hAfterNS) h5) h6
      cases hp3 : undelimit r2 with
      | none =>
        have hpy : parseY y = none := by simp [parseY, hp1, hp2, hp3]
        rw [hpy]
        have h7 := runParseX_none .init r2 w.reverse (encodeProg prog) []
          (List.replicate (numStacks + 1) none) hp3
        rw [hy1, hr1]
        exact evals_weaken (evals_chain hAfterProg h7)
          (by rw [uTimePoly_eval, bitEncode_pair_len]; simp [unary]; nlinarith)
      | some p3 =>
        rcases p3 with ⟨x, r3⟩
        have hr2 : r2 = delimit x ++ r3 := undelimit_eq_some_iff.mp hp3
        have h7 := runParseX_some .init x r3 w.reverse (encodeProg prog) []
          (List.replicate (numStacks + 1) none)
        rw [List.append_nil] at h7
        have hAfterX := evals_chain (by rw [hr2] at hAfterProg; exact hAfterProg) h7
        cases hp4 : parseUnary r3 with
        | none =>
          have hpy : parseY y = none := by simp [parseY, hp1, hp2, hp3, hp4]
          rw [hpy]
          have h8 := runParseM_none .b0 r3 w.reverse (encodeProg prog) x.reverse []
            (List.replicate (numStacks + 1) none) hp4
          rw [hy1, hr1, hr2]
          exact evals_weaken (evals_chain hAfterX h8)
            (by rw [uTimePoly_eval, bitEncode_pair_len]; simp [unary, length_delimit]; nlinarith)
        | some p4 =>
          rcases p4 with ⟨m, budget⟩
          have hr3 : r3 = unary m ++ budget := parseUnary_eq_some_iff.mp hp4
          have hpy : parseY y = some (numStacks, prog, x, m, budget) := by
            simp [parseY, hp1, hp2, hp3, hp4]
          rw [hpy]
          have h8 := runParseM_some .b0 m budget w.reverse (encodeProg prog) x.reverse []
            (List.replicate (numStacks + 1) none)
          rw [List.append_nil] at h8
          have hAfterM := evals_chain (by rw [hr3] at hAfterX; exact hAfterX) h8
          by_cases hwm : w.length ≤ m
          · simp only [hwm, ↓reduceIte]
            have h9 := runCheckPushW_le .b0 budget w.reverse (encodeProg prog) x.reverse
              (List.replicate m true) (List.replicate (numStacks + 1) none) (by simp; omega)
            rw [List.reverse_reverse] at h9
            have hme_x0 : some false :: (bitEncode w).map some ++ List.replicate (numStacks + 1) none =
                (delimit (bitEncode ([] : List Bool))).map some ++
                  ((bitEncode w).map some ++ List.replicate (numStacks + 1) none) := by
              simp [delimit_bitEncode_nil]
            rw [hme_x0] at h9
            have h10 := runPushX .init budget (encodeProg prog) x.reverse []
              ((List.replicate m true).drop w.reverse.length)
              ((bitEncode w).map some ++ List.replicate (numStacks + 1) none)
            rw [List.reverse_reverse, List.append_nil] at h10
            have hme_final : (delimit (bitEncode x)).map some ++
                ((bitEncode w).map some ++ List.replicate (numStacks + 1) none) =
                encodeStacks (bitEncode (x, w) :: List.replicate numStacks []) := by
              rw [encodeStacks_cons, encodeStacks_replicate_nil, bitEncode_pair_def, List.map_append]
              simp only [List.append_assoc, List.replicate_succ, List.cons_append, List.nil_append]
            rw [hme_final] at h10
            have h11 := runClearM .init budget (encodeProg prog)
              ((List.replicate m true).drop w.reverse.length)
              (encodeStacks (bitEncode (x, w) :: List.replicate numStacks []))
            have h12 := runSim .init prog budget 0
              (bitEncode (x, w) :: List.replicate numStacks []) (Nat.zero_le _)
            simp only [List.replicate_zero] at h12
            have hStksLen : (encodeStacks (bitEncode (x, w) :: List.replicate numStacks [])).length =
                6 * x.length + 3 * w.length + numStacks + 2 := by
              rw [encodeStacks_cons, encodeStacks_replicate_nil]
              simp [bitEncode_pair_len]; omega
            rw [hy1, hr1, hr2, hr3]
            exact evals_weaken
              (evals_chain (evals_chain (evals_chain (evals_chain hAfterM h9) h10) h11) h12)
              (by
                rw [uTimePoly_eval, bitEncode_pair_len, hStksLen]
                simp only [List.length_append, List.length_reverse, List.length_drop,
                  List.length_replicate, unary, length_delimit, List.length_singleton]
                have hsub : m - w.length ≤ m := Nat.sub_le m w.length
                nlinarith)
          · simp only [hwm, ↓reduceIte]
            have h9 := runCheckPushW_gt .b0 budget w.reverse (encodeProg prog) x.reverse
              (List.replicate m true) (List.replicate (numStacks + 1) none) (by simp; omega)
            rw [hy1, hr1, hr2, hr3]
            exact evals_weaken (evals_chain hAfterM h9) (by
              rw [uTimePoly_eval, bitEncode_pair_len]
              simp only [List.length_append, List.length_reverse, List.length_replicate,
                unary, length_delimit, List.length_singleton]
              nlinarith)

private def tm2_outputs_id {tm : FinTM2} (f : Bool → tm.Γ tm.k₀) (g : Bool → tm.Γ tm.k₁)
    (a b : List Bool) (a' : List (tm.Γ tm.k₀)) (b' : List (tm.Γ tm.k₁)) (m : ℕ)
    (ha : List.map f a = a') (hb : List.map g b = b')
    (h : TM2OutputsInTime tm a' (some b') m) :
    TM2OutputsInTime tm (List.map f a) (some (List.map g b)) m := by
  rw [ha, hb]; exact h

private lemma isPolyTime_evalU : IsPolyTime evalU :=
  ⟨{ tm := uTM
     inputAlphabet := ⟨fun b => b, fun b => b, fun _ => rfl, fun _ => rfl⟩
     outputAlphabet := ⟨fun b => b, fun b => b, fun _ => rfl, fun _ => rfl⟩
     time := uTimePoly
     outputsFun := fun inp =>
       tm2_outputs_id _ _ _ _ (bitEncode inp) [evalU inp] _
         (List.map_id' _) (List.map_id' _) (runUTotal inp) }⟩

end UniversalTM

/- Section 4: Polynomial-Time Reduction Machine f_TM and coNP-Completeness -/

section ReductionTM

private def redFn (hdr : List Bool) (p q : Polynomial ℕ) (x : List Bool) : List Bool :=
  hdr ++ delimit x ++ unary (p.eval x.length) ++ List.replicate (q.eval x.length) true

private inductive FK where
  | io | xRev | len | lenTmp | acc | tmp
  deriving DecidableEq

private instance : Fintype FK :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun | ⟨0, _⟩ => .io | ⟨1, _⟩ => .xRev | ⟨2, _⟩ => .len
                   | ⟨3, _⟩ => .lenTmp | ⟨4, _⟩ => .acc | ⟨5, _⟩ => .tmp
      invFun := fun | .io => 0 | .xRev => 1 | .len => 2 | .lenTmp => 3 | .acc => 4 | .tmp => 5
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive FVar where
  | init | b0 | b1
  deriving DecidableEq

private instance : Fintype FVar :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | ⟨0, _⟩ => .init | ⟨1, _⟩ => .b0 | ⟨2, _⟩ => .b1
      invFun := fun | .init => 0 | .b0 => 1 | .b1 => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun v => by cases v <;> rfl }

private def fVarOfOpt : Option Bool → FVar
  | none => .init
  | some false => .b0
  | some true => .b1

private def fVarIsSome : FVar → Bool
  | .init => false
  | _ => true

private def fVarIsTrue : FVar → Bool
  | .b1 => true
  | _ => false

private def fPushMany {Λ : Type} (k : FK) (b : Bool) :
    ℕ → TM2.Stmt (fun _ : FK => Bool) Λ FVar → TM2.Stmt (fun _ : FK => Bool) Λ FVar
  | 0, nxt => nxt
  | n + 1, nxt => push k (fun _ => b) (fPushMany k b n nxt)

private def fPushBits {Λ : Type} (k : FK) :
    List Bool → TM2.Stmt (fun _ : FK => Bool) Λ FVar → TM2.Stmt (fun _ : FK => Bool) Λ FVar
  | [], nxt => nxt
  | b :: rest, nxt => push k (fun _ => b) (fPushBits k rest nxt)

private lemma stepAux_fPushMany {Λ : Type} (k : FK) (b : Bool) (n : ℕ)
    (nxt : TM2.Stmt (fun _ : FK => Bool) Λ FVar) (v : FVar) (S : ∀ _ : FK, List Bool) :
    TM2.stepAux (fPushMany k b n nxt) v S =
      TM2.stepAux nxt v (Function.update S k (List.replicate n b ++ S k)) := by
  induction n generalizing S with
  | zero =>
    simp [fPushMany]
  | succ n ih =>
    simp only [fPushMany, TM2.stepAux]
    rw [ih]
    congr 1
    funext j
    by_cases h : j = k
    · subst h
      simp only [Function.update_self]
      rw [List.replicate_succ', List.append_assoc]
      rfl
    · simp [Function.update_of_ne h]

private lemma stepAux_fPushBits {Λ : Type} (k : FK) (bs : List Bool)
    (nxt : TM2.Stmt (fun _ : FK => Bool) Λ FVar) (v : FVar) (S : ∀ _ : FK, List Bool) :
    TM2.stepAux (fPushBits k bs nxt) v S =
      TM2.stepAux nxt v (Function.update S k (bs.reverse ++ S k)) := by
  induction bs generalizing S with
  | nil =>
    simp [fPushBits]
  | cons b rest ih =>
    simp only [fPushBits, TM2.stepAux]
    rw [ih]
    congr 1
    funext j
    by_cases h : j = k
    · subst h
      simp [Function.update_self, List.reverse_cons, List.append_assoc]
    · simp [Function.update_of_ne h]

private inductive FΛ (d : ℕ) where
  | unpackX
  | mulOuter (isP : Bool) (i : Fin (d + 1))
  | mulInner (isP : Bool) (i : Fin (d + 1))
  | mulRestore (isP : Bool) (i : Fin (d + 1))
  | moveTmp (isP : Bool) (i : Fin (d + 1))
  | emitUnary (isP : Bool)
  | emitX
  | drainLen
  deriving DecidableEq

private def fΛList (d : ℕ) : List (FΛ d) :=
  [.unpackX, .emitX, .drainLen, .emitUnary false, .emitUnary true] ++
  ([false, true].flatMap fun b =>
    (List.finRange (d + 1)).flatMap fun i =>
      [.mulOuter b i, .mulInner b i, .mulRestore b i, .moveTmp b i])

private instance (d : ℕ) : Fintype (FΛ d) :=
  Fintype.ofList (fΛList d) (by
    intro x
    cases x <;> simp [fΛList])

private def fProg (hdr : List Bool) (p q : Polynomial ℕ) :
    let d := max p.natDegree q.natDegree
    FΛ d → TM2.Stmt (fun _ : FK => Bool) (FΛ d) FVar :=
  let d := max p.natDegree q.natDegree
  fun l =>
    match l with
    | .unpackX =>
      pop .io (fun _ o => fVarOfOpt o)
        (branch fVarIsSome
          (pop .io (fun _ o => fVarOfOpt o)
            (push .xRev fVarIsTrue
              (push .len (fun _ => true)
                (pop .io (fun _ _ => .init) (goto (fun _ => .unpackX))))))
          (goto (fun _ => .moveTmp false ⟨d, Nat.lt_succ_self d⟩)))
    | .mulOuter isP i =>
      pop .acc (fun _ o => fVarOfOpt o)
        (branch fVarIsSome
          (goto (fun _ => .mulInner isP i))
          (goto (fun _ => .moveTmp isP i)))
    | .mulInner isP i =>
      pop .len (fun _ o => fVarOfOpt o)
        (branch fVarIsSome
          (push .tmp (fun _ => true)
            (push .lenTmp (fun _ => true) (goto (fun _ => .mulInner isP i))))
          (goto (fun _ => .mulRestore isP i)))
    | .mulRestore isP i =>
      pop .lenTmp (fun _ o => fVarOfOpt o)
        (branch fVarIsSome
          (push .len (fun _ => true) (goto (fun _ => .mulRestore isP i)))
          (goto (fun _ => .mulOuter isP i)))
    | .moveTmp isP i =>
      pop .tmp (fun _ o => fVarOfOpt o)
        (branch fVarIsSome
          (push .acc (fun _ => true) (goto (fun _ => .moveTmp isP i)))
          (let coeff := if isP then p.coeff i.val else q.coeff i.val
           fPushMany .acc true coeff
             (if h : 0 < i.val then
                goto (fun _ => .mulOuter isP ⟨i.val - 1, by omega⟩)
              else
                goto (fun _ => .emitUnary isP))))
    | .emitUnary isP =>
      pop .acc (fun _ o => fVarOfOpt o)
        (branch fVarIsSome
          (push .io (fun _ => false)
            (push .io (fun _ => true)
              (push .io (fun _ => true) (goto (fun _ => .emitUnary isP)))))
          (push .io (fun _ => false)
            (push .io (fun _ => false)
              (push .io (fun _ => true)
                (if isP then
                   goto (fun _ => .emitX)
                 else
                   goto (fun _ => .moveTmp true ⟨d, Nat.lt_succ_self d⟩))))))
    | .emitX =>
      pop .xRev (fun _ o => fVarOfOpt o)
        (branch fVarIsSome
          (push .io (fun _ => false)
            (push .io fVarIsTrue
              (push .io (fun _ => true)
                (push .io (fun _ => false)
                  (push .io (fun _ => true)
                    (push .io (fun _ => true) (goto (fun _ => .emitX))))))))
          (fPushBits .io (bitEncode hdr).reverse (goto (fun _ => .drainLen))))
    | .drainLen =>
      pop .len (fun _ o => fVarOfOpt o)
        (branch fVarIsSome
          (goto (fun _ => .drainLen))
          (load (fun _ => .init) halt))

private def fTM (hdr : List Bool) (p q : Polynomial ℕ) : FinTM2 where
  K := FK
  k₀ := .io
  k₁ := .io
  Γ _ := Bool
  Λ := FΛ (max p.natDegree q.natDegree)
  main := .unpackX
  σ := FVar
  initialState := .init
  m := fProg hdr p q

private def mkFStk (io xr len lt acc tmp : List Bool) : ∀ _ : FK, List Bool
  | .io => io
  | .xRev => xr
  | .len => len
  | .lenTmp => lt
  | .acc => acc
  | .tmp => tmp

private def mkFCfg (hdr : List Bool) (p q : Polynomial ℕ)
    (l : Option (FΛ (max p.natDegree q.natDegree))) (v : FVar)
    (io xr len lt acc tmp : List Bool) : (fTM hdr p q).Cfg :=
  ⟨l, v, mkFStk io xr len lt acc tmp⟩

private lemma fupd_io (io xr len lt acc tmp s : List Bool) :
    Function.update (mkFStk io xr len lt acc tmp) .io s = mkFStk s xr len lt acc tmp := by
  funext k; cases k <;> rfl
private lemma fupd_xRev (io xr len lt acc tmp s : List Bool) :
    Function.update (mkFStk io xr len lt acc tmp) .xRev s = mkFStk io s len lt acc tmp := by
  funext k; cases k <;> rfl
private lemma fupd_len (io xr len lt acc tmp s : List Bool) :
    Function.update (mkFStk io xr len lt acc tmp) .len s = mkFStk io xr s lt acc tmp := by
  funext k; cases k <;> rfl
private lemma fupd_lenTmp (io xr len lt acc tmp s : List Bool) :
    Function.update (mkFStk io xr len lt acc tmp) .lenTmp s = mkFStk io xr len s acc tmp := by
  funext k; cases k <;> rfl
private lemma fupd_acc (io xr len lt acc tmp s : List Bool) :
    Function.update (mkFStk io xr len lt acc tmp) .acc s = mkFStk io xr len lt s tmp := by
  funext k; cases k <;> rfl
private lemma fupd_tmp (io xr len lt acc tmp s : List Bool) :
    Function.update (mkFStk io xr len lt acc tmp) .tmp s = mkFStk io xr len lt acc s := by
  funext k; cases k <;> rfl

private lemma fTM_initList (hdr : List Bool) (p q : Polynomial ℕ) (s : List Bool) :
    initList (fTM hdr p q) s = mkFCfg hdr p q (some .unpackX) .init s [] [] [] [] [] := by
  simp only [initList, fTM, mkFCfg]
  congr 1; funext k; cases k <;> rfl

private lemma fTM_haltList (hdr : List Bool) (p q : Polynomial ℕ) (s : List Bool) :
    haltList (fTM hdr p q) s = mkFCfg hdr p q none .init s [] [] [] [] [] := by
  simp only [haltList, fTM, mkFCfg]
  congr 1; funext k; cases k <;> rfl

private lemma fStep_mk (hdr : List Bool) (p q : Polynomial ℕ)
    (l : FΛ (max p.natDegree q.natDegree)) (v : FVar) (io xr len lt acc tmp : List Bool)
    (l' : Option (FΛ (max p.natDegree q.natDegree))) (v' : FVar) (io' xr' len' lt' acc' tmp' : List Bool)
    (h : TM2.stepAux (fProg hdr p q l) v (mkFStk io xr len lt acc tmp) =
         ⟨l', v', mkFStk io' xr' len' lt' acc' tmp'⟩) :
    (fTM hdr p q).step (mkFCfg hdr p q (some l) v io xr len lt acc tmp) =
      some (mkFCfg hdr p q l' v' io' xr' len' lt' acc' tmp') :=
  congrArg some h

private lemma fStep_halt (hdr : List Bool) (p q : Polynomial ℕ)
    (l : FΛ (max p.natDegree q.natDegree)) (v : FVar) (io xr len lt acc tmp out : List Bool)
    (h : TM2.stepAux (fProg hdr p q l) v (mkFStk io xr len lt acc tmp) =
         ⟨none, .init, mkFStk out [] [] [] [] []⟩) :
    (fTM hdr p q).step (mkFCfg hdr p q (some l) v io xr len lt acc tmp) =
      some (haltList (fTM hdr p q) out) :=
  (congrArg some h).trans (congrArg some (fTM_haltList hdr p q out).symm)

private def runFUnpackX (hdr : List Bool) (p q : Polynomial ℕ) (v : FVar)
    (x xr len : List Bool) :
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some .unpackX) v (bitEncode x) xr len [] [] [])
      (some (mkFCfg hdr p q (some (.moveTmp false ⟨max p.natDegree q.natDegree, Nat.lt_succ_self _⟩))
        .init [] (x.reverse ++ xr) (List.replicate x.length true ++ len) [] [] []))
      (x.length + 1) := by
  induction x generalizing v xr len with
  | nil =>
    apply evals_step
    apply fStep_mk
    simp [bitEncode_list_nil, fProg, mkFStk, fupd_io, fVarOfOpt, fVarIsSome]
  | cons b t ih =>
    have h1 : EvalsToInTime (fTM hdr p q).step
        (mkFCfg hdr p q (some .unpackX) v (bitEncode (b :: t)) xr len [] [] [])
        (some (mkFCfg hdr p q (some .unpackX) .init (bitEncode t) (b :: xr) (true :: len) [] [] [])) 1 := by
      apply evals_step
      apply fStep_mk
      cases b <;> simp [bitEncode_list_cons, fProg, mkFStk, fupd_io, fupd_xRev, fupd_len,
        fVarOfOpt, fVarIsSome, fVarIsTrue]
    have h2 := ih .init (b :: xr) (true :: len)
    rw [show t.reverse ++ (b :: xr) = (b :: t).reverse ++ xr by simp] at h2
    have hlen_eq : List.replicate t.length true ++ (true :: len) =
        List.replicate (b :: t).length true ++ len := by
      simp only [List.length_cons]
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [hlen_eq] at h2
    exact evals_weaken (evals_chain h1 h2) (by simp; omega)

private def runFMulInner (hdr : List Bool) (p q : Polynomial ℕ) (isP : Bool)
    (i : Fin (max p.natDegree q.natDegree + 1)) (v : FVar) (io xr : List Bool)
    (n : ℕ) (lt acc tmp : List Bool) :
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some (.mulInner isP i)) v io xr (List.replicate n true) lt acc tmp)
      (some (mkFCfg hdr p q (some (.mulRestore isP i)) .init io xr []
        (List.replicate n true ++ lt) acc (List.replicate n true ++ tmp)))
      (n + 1) := by
  induction n generalizing v lt tmp with
  | zero =>
    apply evals_step
    apply fStep_mk
    simp [fProg, mkFStk, fupd_len, fVarOfOpt, fVarIsSome]
  | succ n ih =>
    have h1 : EvalsToInTime (fTM hdr p q).step
        (mkFCfg hdr p q (some (.mulInner isP i)) v io xr (List.replicate (n + 1) true) lt acc tmp)
        (some (mkFCfg hdr p q (some (.mulInner isP i)) .b1 io xr (List.replicate n true)
          (true :: lt) acc (true :: tmp))) 1 := by
      apply evals_step
      apply fStep_mk
      simp [List.replicate_succ, fProg, mkFStk, fupd_len, fupd_tmp, fupd_lenTmp, fVarOfOpt, fVarIsSome]
    have h2 := ih .b1 (true :: lt) (true :: tmp)
    have hlt_eq : List.replicate n true ++ (true :: lt) = List.replicate (n + 1) true ++ lt := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have htmp_eq : List.replicate n true ++ (true :: tmp) = List.replicate (n + 1) true ++ tmp := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hlt_eq, htmp_eq] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runFMulRestore (hdr : List Bool) (p q : Polynomial ℕ) (isP : Bool)
    (i : Fin (max p.natDegree q.natDegree + 1)) (v : FVar) (io xr len : List Bool)
    (n : ℕ) (acc tmp : List Bool) :
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some (.mulRestore isP i)) v io xr len (List.replicate n true) acc tmp)
      (some (mkFCfg hdr p q (some (.mulOuter isP i)) .init io xr (List.replicate n true ++ len) [] acc tmp))
      (n + 1) := by
  induction n generalizing v len with
  | zero =>
    apply evals_step
    apply fStep_mk
    simp [fProg, mkFStk, fupd_lenTmp, fVarOfOpt, fVarIsSome]
  | succ n ih =>
    have h1 : EvalsToInTime (fTM hdr p q).step
        (mkFCfg hdr p q (some (.mulRestore isP i)) v io xr len (List.replicate (n + 1) true) acc tmp)
        (some (mkFCfg hdr p q (some (.mulRestore isP i)) .b1 io xr (true :: len) (List.replicate n true) acc tmp)) 1 := by
      apply evals_step
      apply fStep_mk
      simp [List.replicate_succ, fProg, mkFStk, fupd_lenTmp, fupd_len, fVarOfOpt, fVarIsSome]
    have h2 := ih .b1 (true :: len)
    have hlen_eq : List.replicate n true ++ (true :: len) = List.replicate (n + 1) true ++ len := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hlen_eq] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runFMulOuter (hdr : List Bool) (p q : Polynomial ℕ) (isP : Bool)
    (i : Fin (max p.natDegree q.natDegree + 1)) (v : FVar) (io xr : List Bool)
    (n a : ℕ) (tmp : List Bool) :
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some (.mulOuter isP i)) v io xr (List.replicate n true) [] (List.replicate a true) tmp)
      (some (mkFCfg hdr p q (some (.moveTmp isP i)) .init io xr (List.replicate n true) [] []
        (List.replicate (a * n) true ++ tmp)))
      (a * (2 * n + 3) + 1) := by
  induction a generalizing v tmp with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append]
    apply evals_step
    apply fStep_mk
    simp [fProg, mkFStk, fupd_acc, fVarOfOpt, fVarIsSome]
  | succ a ih =>
    have h1 : EvalsToInTime (fTM hdr p q).step
        (mkFCfg hdr p q (some (.mulOuter isP i)) v io xr (List.replicate n true) []
          (List.replicate (a + 1) true) tmp)
        (some (mkFCfg hdr p q (some (.mulInner isP i)) .b1 io xr (List.replicate n true) []
          (List.replicate a true) tmp)) 1 := by
      apply evals_step
      apply fStep_mk
      simp [List.replicate_succ, fProg, mkFStk, fupd_acc, fVarOfOpt, fVarIsSome]
    have h2 := runFMulInner hdr p q isP i .b1 io xr n [] (List.replicate a true) tmp
    rw [List.append_nil] at h2
    have h3 := runFMulRestore hdr p q isP i .init io xr [] n (List.replicate a true) (List.replicate n true ++ tmp)
    rw [List.append_nil] at h3
    have h4 := ih .init (List.replicate n true ++ tmp)
    have htmp_eq : List.replicate (a * n) true ++ (List.replicate n true ++ tmp) =
        List.replicate ((a + 1) * n) true ++ tmp := by
      rw [← List.append_assoc, ← List.replicate_add]
      congr 2; ring
    rw [htmp_eq] at h4
    exact evals_weaken (evals_chain (evals_chain (evals_chain h1 h2) h3) h4)
      (by nlinarith)

private def runFMoveTmp (hdr : List Bool) (p q : Polynomial ℕ) (isP : Bool)
    (i : Fin (max p.natDegree q.natDegree + 1)) (v : FVar) (io xr len acc : List Bool) (t : ℕ) :
    let coeff := if isP then p.coeff i.val else q.coeff i.val
    let nextL : FΛ (max p.natDegree q.natDegree) :=
      if h : 0 < i.val then .mulOuter isP ⟨i.val - 1, by omega⟩ else .emitUnary isP
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some (.moveTmp isP i)) v io xr len [] acc (List.replicate t true))
      (some (mkFCfg hdr p q (some nextL) .init io xr len []
        (List.replicate coeff true ++ List.replicate t true ++ acc) []))
      (t + 1) := by
  induction t generalizing v acc with
  | zero =>
    apply evals_step
    apply fStep_mk
    simp only [List.replicate_zero, fProg, TM2.stepAux, mkFStk, List.head?_nil, fVarOfOpt,
      fVarIsSome, cond_false, List.tail_nil, fupd_tmp, stepAux_fPushMany, fupd_acc, List.append_nil]
    split_ifs <;> rfl
  | succ t ih =>
    have h1 : EvalsToInTime (fTM hdr p q).step
        (mkFCfg hdr p q (some (.moveTmp isP i)) v io xr len [] acc (List.replicate (t + 1) true))
        (some (mkFCfg hdr p q (some (.moveTmp isP i)) .b1 io xr len [] (true :: acc) (List.replicate t true))) 1 := by
      apply evals_step
      apply fStep_mk
      simp [List.replicate_succ, fProg, mkFStk, fupd_tmp, fupd_acc, fVarOfOpt, fVarIsSome]
    have h2 := ih .b1 (true :: acc)
    dsimp only at h2 ⊢
    have hacc_eq : List.replicate (if isP then p.coeff i.val else q.coeff i.val) true ++
        List.replicate t true ++ (true :: acc) =
        List.replicate (if isP then p.coeff i.val else q.coeff i.val) true ++
        List.replicate (t + 1) true ++ acc := by
      simp only [List.append_assoc]
      congr 1
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [hacc_eq] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def hornerVal (P : Polynomial ℕ) (n d : ℕ) : ℕ → ℕ
  | k =>
    if d < k then 0
    else (List.range (d - k + 1)).foldl (fun acc j => acc * n + P.coeff (d - j)) 0

private lemma hornerVal_top (P : Polynomial ℕ) (n d : ℕ) :
    hornerVal P n d d = P.coeff d := by
  simp [hornerVal]

private lemma hornerVal_step (P : Polynomial ℕ) (n d k : ℕ) (hk : k < d) :
    hornerVal P n d k = hornerVal P n d (k + 1) * n + P.coeff k := by
  have h1 : ¬ (d < k) := by omega
  have h2 : ¬ (d < k + 1) := by omega
  have h3 : d - k + 1 = (d - (k + 1) + 1) + 1 := by omega
  simp only [hornerVal, h1, h2, ↓reduceIte, h3, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  congr 1
  congr 1
  omega

private lemma hornerVal_eq_sum (P : Polynomial ℕ) (n d m : ℕ) (hm : m ≤ d) :
    (List.range (m + 1)).foldl (fun acc j => acc * n + P.coeff (d - j)) 0 =
      ∑ r ∈ Finset.range (m + 1), P.coeff (d - m + r) * n ^ r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    rw [Finset.sum_mul, Finset.sum_range_succ' (fun r => P.coeff (d - (m + 1) + r) * n ^ r)]
    simp only [Nat.add_zero, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    have hidx : d - (m + 1) + (r + 1) = d - m + r := by omega
    rw [hidx, pow_succ, mul_assoc]

private lemma hornerVal_zero (P : Polynomial ℕ) (n d : ℕ) (hd : P.natDegree ≤ d) :
    hornerVal P n d 0 = P.eval n := by
  have h0 : hornerVal P n d 0 = ∑ r ∈ Finset.range (d + 1), P.coeff r * n ^ r := by
    have hspec := hornerVal_eq_sum P n d d le_rfl
    simp only [Nat.sub_self, Nat.zero_add] at hspec
    simp only [hornerVal, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    exact hspec
  rw [h0, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]

private lemma hornerVal_le_eval_succ (P : Polynomial ℕ) (n d k : ℕ) (hd : P.natDegree ≤ d)
    (hk : k ≤ d) :
    hornerVal P n d k ≤ P.eval (n + 1) := by
  have h1 : ¬ (d < k) := by omega
  simp only [hornerVal, h1, ↓reduceIte]
  rw [hornerVal_eq_sum P n d (d - k) (Nat.sub_le d k), show d - (d - k) = k by omega]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  have hstep1 : ∑ r ∈ Finset.range (d - k + 1), P.coeff (k + r) * n ^ r ≤
      ∑ r ∈ Finset.range (d - k + 1), P.coeff (k + r) * (n + 1) ^ (k + r) := by
    apply Finset.sum_le_sum
    intro r _
    apply Nat.mul_le_mul_left
    calc n ^ r ≤ (n + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ n) r
      _ ≤ (n + 1) ^ (k + r) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  refine le_trans hstep1 ?_
  have hmap : ∑ r ∈ Finset.range (d - k + 1), P.coeff (k + r) * (n + 1) ^ (k + r) =
      ∑ j ∈ (Finset.range (d - k + 1)).map ⟨fun r => k + r, fun _ _ h => Nat.add_left_cancel h⟩,
        P.coeff j * (n + 1) ^ j := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  apply Finset.sum_le_sum_of_subset
  intro j hj
  rcases Finset.mem_map.mp hj with ⟨r, hr, rfl⟩
  simp only [Finset.mem_range] at hr ⊢
  change k + r < d + 1
  omega

private def runFHornerFrom (hdr : List Bool) (p q : Polynomial ℕ) (isP : Bool)
    (io xr : List Bool) (n : ℕ) (k : ℕ) (hk : k ≤ max p.natDegree q.natDegree) (v : FVar) :
    let P := if isP then p else q
    let d := max p.natDegree q.natDegree
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some (.mulOuter isP ⟨k, Nat.lt_succ_of_le hk⟩)) v io xr
        (List.replicate n true) [] (List.replicate (hornerVal P n d (k + 1)) true) [])
      (some (mkFCfg hdr p q (some (.emitUnary isP)) .init io xr
        (List.replicate n true) [] (List.replicate (P.eval n) true) []))
      ((k + 1) * (P.eval (n + 1) * (3 * n + 4) + 3)) := by
  let P := if isP then p else q
  let d := max p.natDegree q.natDegree
  have hPd : P.natDegree ≤ d := by
    cases isP <;> simp [P, d]
  induction k generalizing v with
  | zero =>
    have hmul := runFMulOuter hdr p q isP ⟨0, Nat.lt_succ_of_le hk⟩ v io xr n (hornerVal P n d 1) []
    rw [List.append_nil] at hmul
    have hmove := runFMoveTmp hdr p q isP ⟨0, Nat.lt_succ_of_le hk⟩ .init io xr
      (List.replicate n true) [] (hornerVal P n d 1 * n)
    simp only [Nat.not_lt_zero, ↓reduceDIte, List.append_nil, ← List.replicate_add] at hmove
    have hcoeff0 : (if isP then p.coeff 0 else q.coeff 0) = P.coeff 0 := by
      cases isP <;> rfl
    have hval0 : (if isP then p.coeff 0 else q.coeff 0) + hornerVal P n d 1 * n = P.eval n := by
      rw [hcoeff0, ← hornerVal_zero P n d hPd]
      by_cases hd0 : 0 < d
      · rw [hornerVal_step P n d 0 hd0]; ring
      · have hdeq : d = 0 := by omega
        rw [hdeq]
        simp [hornerVal]
    rw [hval0] at hmove
    have hle : hornerVal P n d 1 ≤ P.eval (n + 1) := by
      by_cases hd1 : 1 ≤ d
      · exact hornerVal_le_eval_succ P n d 1 hPd hd1
      · simp [hornerVal, show d < 1 by omega]
    exact evals_weaken (evals_chain hmul hmove) (by nlinarith)
  | succ k ih =>
    have hk' : k ≤ d := by omega
    have hmul := runFMulOuter hdr p q isP ⟨k + 1, Nat.lt_succ_of_le hk⟩ v io xr n
      (hornerVal P n d (k + 2)) []
    rw [List.append_nil] at hmul
    have hmove := runFMoveTmp hdr p q isP ⟨k + 1, Nat.lt_succ_of_le hk⟩ .init io xr
      (List.replicate n true) [] (hornerVal P n d (k + 2) * n)
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, List.append_nil,
      ← List.replicate_add] at hmove
    have hcoeffk : (if isP then p.coeff (k + 1) else q.coeff (k + 1)) = P.coeff (k + 1) := by
      cases isP <;> rfl
    have hvalk : (if isP then p.coeff (k + 1) else q.coeff (k + 1)) + hornerVal P n d (k + 2) * n =
        hornerVal P n d (k + 1) := by
      rw [hcoeffk]
      by_cases hkd : k + 1 < d
      · rw [hornerVal_step P n d (k + 1) hkd]; ring
      · have hkeq : k + 1 = d := by omega
        have hgt : d < k + 2 := by omega
        simp [hornerVal, hgt, hkeq]
    rw [hvalk] at hmove
    have hrec := ih hk' .init
    have hle : hornerVal P n d (k + 2) ≤ P.eval (n + 1) := by
      by_cases hd2 : k + 2 ≤ d
      · exact hornerVal_le_eval_succ P n d (k + 2) hPd hd2
      · simp [hornerVal, show d < k + 2 by omega]
    exact evals_weaken (evals_chain (evals_chain hmul hmove) hrec) (by
      have h1 : (k + 1 + 1) * (P.eval (n + 1) * (3 * n + 4) + 3) =
          (P.eval (n + 1) * (3 * n + 4) + 3) + (k + 1) * (P.eval (n + 1) * (3 * n + 4) + 3) := by
        ring
      nlinarith)

private def runFHornerStart (hdr : List Bool) (p q : Polynomial ℕ) (isP : Bool)
    (io xr : List Bool) (n : ℕ) (v : FVar) :
    let P := if isP then p else q
    let d := max p.natDegree q.natDegree
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some (.moveTmp isP ⟨d, Nat.lt_succ_self d⟩)) v io xr
        (List.replicate n true) [] [] [])
      (some (mkFCfg hdr p q (some (.emitUnary isP)) .init io xr
        (List.replicate n true) [] (List.replicate (P.eval n) true) []))
      ((d + 1) * (P.eval (n + 1) * (3 * n + 4) + 3) + 1) := by
  let P := if isP then p else q
  let d := max p.natDegree q.natDegree
  have hPd : P.natDegree ≤ d := by cases isP <;> simp [P, d]
  have hmove := runFMoveTmp hdr p q isP ⟨d, Nat.lt_succ_self d⟩ v io xr (List.replicate n true) [] 0
  simp only [List.replicate_zero, List.append_nil] at hmove
  have hcoeffd : (if isP then p.coeff d else q.coeff d) = P.coeff d := by
    cases isP <;> rfl
  by_cases hd0 : 0 < d
  · simp only [hd0, ↓reduceDIte] at hmove
    have htop : (if isP then p.coeff d else q.coeff d) = hornerVal P n d (d - 1 + 1) := by
      rw [hcoeffd, show d - 1 + 1 = d by omega, hornerVal_top]
    rw [htop] at hmove
    have hrec := runFHornerFrom hdr p q isP io xr n (d - 1) (by omega) .init
    exact evals_weaken (evals_chain hmove hrec) (by
      have hdm : d - 1 + 1 = d := by omega
      have hdeq : d = max p.natDegree q.natDegree := rfl
      rw [hdm, hdeq]
      nlinarith)
  · simp only [hd0, ↓reduceDIte] at hmove
    have hdeq : d = 0 := by omega
    have hval : (if isP then p.coeff d else q.coeff d) = P.eval n := by
      rw [hcoeffd, ← hornerVal_zero P n d hPd, hdeq, hornerVal_top]
    rw [hval] at hmove
    exact evals_weaken hmove (by
      have hpos : 1 ≤ (d + 1) * (P.eval (n + 1) * (3 * n + 4) + 3) := by
        calc 1 = 1 * 1 := rfl
          _ ≤ (d + 1) * (P.eval (n + 1) * (3 * n + 4) + 3) :=
            Nat.mul_le_mul (by omega) (by omega)
      omega)

private def runFEmitUnary (hdr : List Bool) (p q : Polynomial ℕ) (isP : Bool) (v : FVar)
    (io xr len : List Bool) (k : ℕ) :
    let nextL : FΛ (max p.natDegree q.natDegree) :=
      if isP then .emitX else .moveTmp true ⟨max p.natDegree q.natDegree, Nat.lt_succ_self _⟩
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some (.emitUnary isP)) v io xr len [] (List.replicate k true) [])
      (some (mkFCfg hdr p q (some nextL) .init
        (bitEncode [false] ++ bitEncode (List.replicate k true) ++ io) xr len [] [] []))
      (k + 1) := by
  induction k generalizing v io with
  | zero =>
    apply evals_step
    apply fStep_mk
    cases isP <;> simp [bitEncode_list_cons, bitEncode_list_nil, fProg, mkFStk,
      fupd_acc, fupd_io, fVarOfOpt, fVarIsSome]
  | succ k ih =>
    have h1 : EvalsToInTime (fTM hdr p q).step
        (mkFCfg hdr p q (some (.emitUnary isP)) v io xr len [] (List.replicate (k + 1) true) [])
        (some (mkFCfg hdr p q (some (.emitUnary isP)) .b1 (true :: true :: false :: io) xr len []
          (List.replicate k true) [])) 1 := by
      apply evals_step
      apply fStep_mk
      simp [List.replicate_succ, fProg, mkFStk, fupd_acc, fupd_io, fVarOfOpt, fVarIsSome]
    have h2 := ih .b1 (true :: true :: false :: io)
    have hio_eq : bitEncode [false] ++ bitEncode (List.replicate k true) ++ (true :: true :: false :: io) =
        bitEncode [false] ++ bitEncode (List.replicate (k + 1) true) ++ io := by
      simp only [List.append_assoc]
      congr 1
      rw [List.replicate_succ', bitEncode_append, List.append_assoc]
      rfl
    rw [hio_eq] at h2
    exact evals_weaken (evals_chain h1 h2) (by omega)

private def runFEmitX (hdr : List Bool) (p q : Polynomial ℕ) (v : FVar)
    (io xr len : List Bool) :
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some .emitX) v (bitEncode [false] ++ io) xr len [] [] [])
      (some (mkFCfg hdr p q (some .drainLen) .init
        (bitEncode hdr ++ bitEncode (delimit xr.reverse) ++ io) [] len [] [] []))
      (xr.length + 1) := by
  have hgen : ∀ xr acc : List Bool, ∀ v : FVar,
      EvalsToInTime (fTM hdr p q).step
        (mkFCfg hdr p q (some .emitX) v (bitEncode (delimit acc) ++ io) xr len [] [] [])
        (some (mkFCfg hdr p q (some .drainLen) .init
          (bitEncode hdr ++ bitEncode (delimit (xr.reverse ++ acc)) ++ io) [] len [] [] []))
        (xr.length + 1) := by
    intro xr
    induction xr with
    | nil =>
      intro acc v
      apply evals_step
      apply fStep_mk
      simp only [List.reverse_nil, List.nil_append, fProg, TM2.stepAux, mkFStk, List.head?_nil,
        fVarOfOpt, fVarIsSome, cond_false, List.tail_nil, fupd_xRev, stepAux_fPushBits, fupd_io,
        List.reverse_reverse, List.append_assoc]
    | cons b t ih =>
      intro acc v
      have h1 : EvalsToInTime (fTM hdr p q).step
          (mkFCfg hdr p q (some .emitX) v (bitEncode (delimit acc) ++ io) (b :: t) len [] [] [])
          (some (mkFCfg hdr p q (some .emitX) (fVarOfOpt (some b))
            (bitEncode (delimit (b :: acc)) ++ io) t len [] [] [])) 1 := by
        apply evals_step
        apply fStep_mk
        cases b <;> simp [delimit, bitEncode_list_cons, fProg, mkFStk, fupd_xRev, fupd_io,
          fVarOfOpt, fVarIsSome, fVarIsTrue]
      have h2 := ih (b :: acc) (fVarOfOpt (some b))
      rw [show t.reverse ++ (b :: acc) = (b :: t).reverse ++ acc by simp] at h2
      exact evals_weaken (evals_chain h1 h2) (by simp; omega)
  simpa [delimit] using hgen xr [] v

private def runFDrainLen (hdr : List Bool) (p q : Polynomial ℕ) (v : FVar)
    (out len : List Bool) :
    EvalsToInTime (fTM hdr p q).step
      (mkFCfg hdr p q (some .drainLen) v out [] len [] [] [])
      (some (haltList (fTM hdr p q) out))
      (len.length + 1) := by
  induction len generalizing v with
  | nil =>
    apply evals_step
    apply fStep_halt
    simp [fProg, mkFStk, fupd_len, fVarOfOpt, fVarIsSome]
  | cons b t ih =>
    have h1 : EvalsToInTime (fTM hdr p q).step
        (mkFCfg hdr p q (some .drainLen) v out [] (b :: t) [] [] [])
        (some (mkFCfg hdr p q (some .drainLen) (fVarOfOpt (some b)) out [] t [] [] [])) 1 := by
      apply evals_step
      apply fStep_mk
      cases b <;> simp [fProg, mkFStk, fupd_len, fVarOfOpt, fVarIsSome]
    exact evals_weaken (evals_chain h1 (ih (fVarOfOpt (some b)))) (by simp; omega)

private noncomputable def fTimePoly (p q : Polynomial ℕ) : Polynomial ℕ :=
  let d := max p.natDegree q.natDegree
  let pS := p.comp (Polynomial.X + Polynomial.C 1)
  let qS := q.comp (Polynomial.X + Polynomial.C 1)
  Polynomial.C (d + 1) * ((pS + qS) * (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) + Polynomial.C 6) +
    p + q + Polynomial.C 4 * Polynomial.X + Polynomial.C 20

private lemma isPolyTime_redFn (hdr : List Bool) (p q : Polynomial ℕ) :
    IsPolyTime (redFn hdr p q) := by
  refine ⟨{ tm := fTM hdr p q
            inputAlphabet := ⟨fun b => b, fun b => b, fun _ => rfl, fun _ => rfl⟩
            outputAlphabet := ⟨fun b => b, fun b => b, fun _ => rfl, fun _ => rfl⟩
            time := fTimePoly p q
            outputsFun := fun x => ?_ }⟩
  apply tm2_outputs_id _ _ _ _ (bitEncode x) (bitEncode (redFn hdr p q x)) _
    (List.map_id' _) (List.map_id' _)
  unfold TM2OutputsInTime
  simp only [fTM_initList]
  have hu := runFUnpackX hdr p q .init x [] []
  rw [List.append_nil, List.append_nil] at hu
  have hq := runFHornerStart hdr p q false [] x.reverse x.length .init
  simp only [Bool.false_eq_true, ↓reduceIte] at hq
  have heq := runFEmitUnary hdr p q false .init [] x.reverse (List.replicate x.length true) (q.eval x.length)
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at heq
  have hp := runFHornerStart hdr p q true
    (bitEncode [false] ++ bitEncode (List.replicate (q.eval x.length) true)) x.reverse x.length .init
  simp only [↓reduceIte] at hp
  have hep := runFEmitUnary hdr p q true .init
    (bitEncode [false] ++ bitEncode (List.replicate (q.eval x.length) true))
    x.reverse (List.replicate x.length true) (p.eval x.length)
  simp only [↓reduceIte] at hep
  have hex := runFEmitX hdr p q .init
    (bitEncode (List.replicate (p.eval x.length) true) ++
      (bitEncode [false] ++ bitEncode (List.replicate (q.eval x.length) true)))
    x.reverse (List.replicate x.length true)
  rw [List.reverse_reverse] at hex
  have hio_eq : bitEncode hdr ++ bitEncode (delimit x) ++
      (bitEncode (List.replicate (p.eval x.length) true) ++
        (bitEncode [false] ++ bitEncode (List.replicate (q.eval x.length) true))) =
      bitEncode (redFn hdr p q x) := by
    simp only [redFn, unary, bitEncode_append, List.append_assoc]
  rw [hio_eq] at hex
  have hdl := runFDrainLen hdr p q .init (bitEncode (redFn hdr p q x)) (List.replicate x.length true)
  have htot := evals_chain (evals_chain (evals_chain (evals_chain (evals_chain (evals_chain hu hq) heq) hp) hep) hex) hdl
  refine evals_weaken htot ?_
  have hlen : x.length ≤ (bitEncode x).length := by rw [bitEncode_list_len]; omega
  have hpm := poly_eval_mono p hlen
  have hqm := poly_eval_mono q hlen
  have hpSm := poly_eval_mono (p.comp (Polynomial.X + Polynomial.C 1)) hlen
  have hqSm := poly_eval_mono (q.comp (Polynomial.X + Polynomial.C 1)) hlen
  have hpS_eq : (p.comp (Polynomial.X + Polynomial.C 1)).eval x.length = p.eval (x.length + 1) := by
    simp [Polynomial.eval_comp]
  have hqS_eq : (q.comp (Polynomial.X + Polynomial.C 1)).eval x.length = q.eval (x.length + 1) := by
    simp [Polynomial.eval_comp]
  rw [hpS_eq] at hpSm
  rw [hqS_eq] at hqSm
  change _ ≤ (fTimePoly p q).eval (bitEncode x).length
  simp only [fTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, List.length_replicate, List.length_reverse]
  have hmul1 : (p.eval (x.length + 1) + q.eval (x.length + 1)) * (3 * x.length + 4) ≤
      ((p.comp (Polynomial.X + Polynomial.C 1)).eval (bitEncode x).length +
       (q.comp (Polynomial.X + Polynomial.C 1)).eval (bitEncode x).length) *
        (3 * (bitEncode x).length + 4) :=
    Nat.mul_le_mul (Nat.add_le_add hpSm hqSm) (by omega)
  have hmul2 := Nat.mul_le_mul_left (max p.natDegree q.natDegree + 1)
    (Nat.add_le_add_right hmul1 6)
  have hdist : (max p.natDegree q.natDegree + 1) * (q.eval (x.length + 1) * (3 * x.length + 4) + 3) +
      (max p.natDegree q.natDegree + 1) * (p.eval (x.length + 1) * (3 * x.length + 4) + 3) =
      (max p.natDegree q.natDegree + 1) *
        ((p.eval (x.length + 1) + q.eval (x.length + 1)) * (3 * x.length + 4) + 6) := by
    ring
  omega

end ReductionTM

/- Final Assembly: Inhabited coNP-Complete Language -/

open Classical in
private noncomputable def univCoNP : DecisionProblem :=
  fun y => decide (∀ w : List Bool, w.length ≤ y.length → evalU (y, w) = false)

private lemma univCoNP_compl_iff (y : List Bool) :
    (univCoNPᶜ y = true) ↔ ∃ w : List Bool, w.length ≤ y.length ∧ evalU (y, w) = true := by
  classical
  simp only [Pi.compl_apply, univCoNP]
  cases h : decide (∀ w : List Bool, w.length ≤ y.length → evalU (y, w) = false) with
  | true =>
    have hall : ∀ w : List Bool, w.length ≤ y.length → evalU (y, w) = false :=
      of_decide_eq_true h
    constructor
    · intro ht; cases ht
    · rintro ⟨w, hle, hev⟩; rw [hall w hle] at hev; cases hev
  | false =>
    have hnot : ¬ ∀ w : List Bool, w.length ≤ y.length → evalU (y, w) = false :=
      of_decide_eq_false h
    constructor
    · intro _
      push Not at hnot
      rcases hnot with ⟨w, hle, hne⟩
      exact ⟨w, hle, by cases hv : evalU (y, w) <;> simp_all⟩
    · intro _; rfl

private lemma univCoNP_mem_coNP : univCoNP ∈ coNP := by
  refine ⟨Polynomial.X, evalU, isPolyTime_evalU, fun y => ?_⟩
  simpa only [Polynomial.eval_X] using univCoNP_compl_iff y

private lemma univCoNP_nil : univCoNP [] = true := by
  classical
  change decide (∀ w : List Bool, w.length ≤ ([] : List Bool).length → evalU ([], w) = false) = true
  simp [evalU_nil]

end OMA.NPneCoNPR1H2R1H2R1H1

open ComplexityTheory BitstringEncoding OMA.NPneCoNPR1H2R1H2R1H1 in
theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1.H1 := by
  refine ⟨univCoNP, univCoNP_mem_coNP, ⟨[], univCoNP_nil⟩, fun M hM => ?_⟩
  rcases hM with ⟨pM, RM, ⟨c⟩, hMspec⟩
  let numStacks := cNumExtra c
  let prog := compiledProg c
  let hdr := unary numStacks ++ encodeProg prog
  let inLenPoly : Polynomial ℕ :=
    Polynomial.C 6 * Polynomial.X + Polynomial.C 3 * pM + Polynomial.C 1
  let qM : Polynomial ℕ := Polynomial.C (cStepCost c) * (c.time.comp inLenPoly)
  refine ⟨redFn hdr pM qM, isPolyTime_redFn hdr pM qM, fun x => ?_⟩
  have hiff : (Mᶜ x = true) ↔ (univCoNPᶜ (redFn hdr pM qM x) = true) := by
    rw [hMspec x, univCoNP_compl_iff]
    have hfx : redFn hdr pM qM x =
        encodeY numStacks prog x (pM.eval x.length) (qM.eval x.length) := by
      simp [redFn, encodeY, hdr, List.append_assoc]
    have hmle : pM.eval x.length ≤ (redFn hdr pM qM x).length := by
      rw [hfx]; exact m_le_length_encodeY numStacks prog x (pM.eval x.length) (qM.eval x.length)
    have hev : ∀ w : List Bool, w.length ≤ pM.eval x.length →
        evalU (redFn hdr pM qM x, w) = RM (x, w) := by
      intro w hw
      rw [hfx]
      simp only [evalU, parseY_encodeY, hw, ↓reduceIte, List.length_replicate]
      apply compileTM_correct c (x, w) (qM.eval x.length)
      have hlen : (bitEncode (x, w)).length ≤ inLenPoly.eval x.length := by
        rw [bitEncode_pair_len]
        simp only [inLenPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        omega
      have hmono := poly_eval_mono c.time hlen
      simp only [qM, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
      exact Nat.mul_le_mul_left (cStepCost c) hmono
    constructor
    · rintro ⟨w, hw, hR⟩
      exact ⟨w, le_trans hw hmle, by rw [hev w hw]; exact hR⟩
    · rintro ⟨w, _, hU⟩
      by_cases hw : w.length ≤ pM.eval x.length
      · exact ⟨w, hw, by rw [← hev w hw]; exact hU⟩
      · rw [hfx] at hU
        simp only [evalU, parseY_encodeY, hw, ↓reduceIte] at hU
        cases hU
  simp only [Pi.compl_apply] at hiff
  cases h1 : M x <;> cases h2 : univCoNP (redFn hdr pM qM x) <;> simp_all

