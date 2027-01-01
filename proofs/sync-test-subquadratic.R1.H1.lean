import OMAReductions.R_sync_test_subquadratic_R1
import Mathlib

-- Credit: @fullstackzach

namespace OMA.SyncTestH1

open OMA.S_sync_test_subquadratic OMA.R_sync_test_subquadratic_R1

/-! ## Part 1: Structured Word-RAM DSL, Compositional Semantics, and Helpers -/

/-! ### 1.1 Register and Memory-Slice Layout -/

private abbrev R_S : ℕ := 0
private abbrev R_RET : ℕ := 1
private abbrev R_N : ℕ := 2
private abbrev R_ONE : ℕ := 3
private abbrev R_TWO : ℕ := 4
private abbrev R_ZERO : ℕ := 5
private abbrev R_PIVOT : ℕ := 6
private abbrev R_L : ℕ := 7
private abbrev R_LAST : ℕ := 8
private abbrev R_N1 : ℕ := 9

private abbrev R_I : ℕ := 10
private abbrev R_J : ℕ := 11
private abbrev R_U : ℕ := 12
private abbrev R_V : ℕ := 13
private abbrev R_E : ℕ := 14
private abbrev R_QHEAD : ℕ := 15
private abbrev R_QTAIL : ℕ := 16
private abbrev R_CUR : ℕ := 17
private abbrev R_M : ℕ := 18
private abbrev R_G : ℕ := 19
private abbrev R_X : ℕ := 20
private abbrev R_Y : ℕ := 21
private abbrev R_REM : ℕ := 22
private abbrev R_VAL : ℕ := 23
private abbrev R_T1 : ℕ := 24
private abbrev R_T2 : ℕ := 25
private abbrev R_T3 : ℕ := 26
private abbrev R_ADDR : ℕ := 27

-- Base-address registers: reg (30 + k) = k * (2 * n + 1) for k = 1 .. 15
private abbrev RB_HEAD : ℕ := 31
private abbrev RB_TO : ℕ := 32
private abbrev RB_NEXT : ℕ := 33
private abbrev RB_VIS1 : ℕ := 34
private abbrev RB_Q1 : ℕ := 35
private abbrev RB_VIS2 : ℕ := 36
private abbrev RB_Q2 : ℕ := 37
private abbrev RB_VISA : ℕ := 38
private abbrev RB_RCYC : ℕ := 39
private abbrev RB_RPOS : ℕ := 40
private abbrev RB_REACH : ℕ := 41
private abbrev RB_Q3 : ℕ := 42
private abbrev RB_AST : ℕ := 43
private abbrev RB_CYC : ℕ := 44
private abbrev RB_CMIN : ℕ := 45

private def shiftInstr (off : ℕ) : Instr → Instr
  | .jumpIfZero a l => .jumpIfZero a (off + l)
  | .jumpIfLt a b l => .jumpIfLt a b (off + l)
  | i => i

private def shiftProg (off : ℕ) (p : Program) : Program :=
  p.map (shiftInstr off)

private lemma length_shiftProg (off : ℕ) (p : Program) :
    (shiftProg off p).length = p.length := List.length_map _

private inductive Stmt
  | skip
  | instr (i : Instr)
  | haltFalse
  | seq (s₁ s₂ : Stmt)
  | ifZero (r : ℕ) (t e : Stmt)
  | ifLt (a b : ℕ) (t e : Stmt)
  | whileLt (a b : ℕ) (body : Stmt)
  | whileNz (r : ℕ) (body : Stmt)

private def compile : Stmt → Program
  | .skip => []
  | .instr i => [i]
  | .haltFalse => [.halt false]
  | .seq s₁ s₂ =>
      let p₁ := compile s₁
      let p₂ := compile s₂
      p₁ ++ shiftProg p₁.length p₂
  | .ifZero r t e =>
      let pt := compile t
      let pe := compile e
      [.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
        [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++
        shiftProg (2 + pe.length) pt
  | .ifLt a b t e =>
      let pt := compile t
      let pe := compile e
      [.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
        [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++
        shiftProg (2 + pe.length) pt
  | .whileLt a b body =>
      let pb := compile body
      [.jumpIfLt a b 2, .jumpIfZero R_ZERO (3 + pb.length)] ++
        shiftProg 2 pb ++ [.jumpIfZero R_ZERO 0]
  | .whileNz r body =>
      let pb := compile body
      [.jumpIfZero r (2 + pb.length)] ++ shiftProg 1 pb ++ [.jumpIfZero R_ZERO 0]

private def seqList : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqList ss)

/-! ### 1.2 Compositional Trace Semantics (`Execs` and `HaltsF`) -/

private def Execs (p : Program) (w : ℕ) (x : List ℕ)
    (g₀ d₀ g₁ d₁ : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ f : ℕ → State, f 0 = ⟨0, g₀, d₀⟩ ∧ f t = ⟨p.length, g₁, d₁⟩ ∧
    ∀ i < t, (f i).pc < p.length ∧ step p w x (f i) = .inr (f (i + 1))

private def HaltsF (p : Program) (w : ℕ) (x : List ℕ)
    (g₀ d₀ : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ f : ℕ → State, f 0 = ⟨0, g₀, d₀⟩ ∧
    (∀ i < t, (f i).pc < p.length ∧ step p w x (f i) = .inr (f (i + 1))) ∧
    (f t).pc < p.length ∧ step p w x (f t) = .inl false

private def HasSubprog (P q : Program) (off : ℕ) : Prop :=
  off + q.length ≤ P.length ∧
  ∀ k < q.length, P[off + k]? = Option.map (shiftInstr off) q[k]?

private lemma step_subprog {P q : Program} {off w : ℕ} {x : List ℕ}
    (hsub : HasSubprog P q off) (s : State) (hs : s.pc < q.length) :
    step P w x ⟨off + s.pc, s.reg, s.mem⟩ =
      Sum.map id (fun s' => ⟨off + s'.pc, s'.reg, s'.mem⟩) (step q w x s) := by
  have hget : P[off + s.pc]? = Option.map (shiftInstr off) q[s.pc]? := hsub.2 s.pc hs
  simp only [step, hget]
  cases h : q[s.pc]? with
  | none => rfl
  | some instr =>
    cases instr <;> try rfl
    · simp only [Option.map, shiftInstr, Sum.map_inr]
      split <;> simp [Nat.add_assoc]
    · simp only [Option.map, shiftInstr, Sum.map_inr]
      split <;> simp [Nat.add_assoc]

private lemma lift_execs {P q : Program} {off w : ℕ} {x : List ℕ}
    {g₀ d₀ g₁ d₁ : ℕ → ℕ} {t : ℕ}
    (hsub : HasSubprog P q off) (he : Execs q w x g₀ d₀ g₁ d₁ t) :
    ∃ f : ℕ → State, f 0 = ⟨off, g₀, d₀⟩ ∧ f t = ⟨off + q.length, g₁, d₁⟩ ∧
      ∀ i < t, (f i).pc < P.length ∧ step P w x (f i) = .inr (f (i + 1)) := by
  obtain ⟨f, h0, ht, hstep⟩ := he
  refine ⟨fun i => ⟨off + (f i).pc, (f i).reg, (f i).mem⟩, ?_, ?_, ?_⟩
  · dsimp only; rw [h0]; simp
  · dsimp only; rw [ht]
  · intro i hi
    obtain ⟨hlt, hst⟩ := hstep i hi
    have hst' := step_subprog (w := w) (x := x) hsub (f i) hlt
    rw [hst] at hst'
    exact ⟨by dsimp only; have := hsub.1; omega, hst'⟩

private lemma lift_haltsF {P q : Program} {off w : ℕ} {x : List ℕ}
    {g₀ d₀ : ℕ → ℕ} {t : ℕ}
    (hsub : HasSubprog P q off) (hh : HaltsF q w x g₀ d₀ t) :
    ∃ f : ℕ → State, f 0 = ⟨off, g₀, d₀⟩ ∧
      (∀ i < t, (f i).pc < P.length ∧ step P w x (f i) = .inr (f (i + 1))) ∧
      (f t).pc < P.length ∧ step P w x (f t) = .inl false := by
  obtain ⟨f, h0, hstep, hlt_t, hst_t⟩ := hh
  refine ⟨fun i => ⟨off + (f i).pc, (f i).reg, (f i).mem⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [h0]; simp
  · intro i hi
    obtain ⟨hlt, hst⟩ := hstep i hi
    have hst' := step_subprog (w := w) (x := x) hsub (f i) hlt
    rw [hst] at hst'
    exact ⟨by dsimp only; have := hsub.1; omega, hst'⟩
  · dsimp only; have := hsub.1; omega
  · have hst' := step_subprog (w := w) (x := x) hsub (f t) hlt_t
    rw [hst_t] at hst'
    exact hst'

private lemma stitch_traces {P : Program} {w : ℕ} {x : List ℕ}
    {f₁ f₂ : ℕ → State} {t₁ t₂ : ℕ}
    (heq : f₁ t₁ = f₂ 0)
    (h₁ : ∀ i < t₁, (f₁ i).pc < P.length ∧ step P w x (f₁ i) = .inr (f₁ (i + 1)))
    (h₂ : ∀ i < t₂, (f₂ i).pc < P.length ∧ step P w x (f₂ i) = .inr (f₂ (i + 1))) :
    let f := fun i => if i ≤ t₁ then f₁ i else f₂ (i - t₁)
    f 0 = f₁ 0 ∧ f (t₁ + t₂) = f₂ t₂ ∧
      ∀ i < t₁ + t₂, (f i).pc < P.length ∧ step P w x (f i) = .inr (f (i + 1)) := by
  intro f
  refine ⟨by simp [f], ?_, ?_⟩
  · dsimp only [f]
    by_cases h2 : t₂ = 0
    · subst h2; simp [heq]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left]
  · intro i hi
    dsimp only [f]
    by_cases hlt : i < t₁
    · rw [if_pos (by omega), if_pos (by omega)]
      exact h₁ i hlt
    · by_cases heqi : i = t₁
      · subst heqi
        rw [if_pos (le_refl _), if_neg (by omega), Nat.add_sub_cancel_left, heq]
        exact h₂ 0 (by omega)
      · rw [if_neg (by omega), if_neg (by omega)]
        have hsub : i + 1 - t₁ = (i - t₁) + 1 := by omega
        rw [hsub]
        exact h₂ (i - t₁) (by omega)

private lemma hasSubprog_prefix (p₁ p₂ : Program) : HasSubprog (p₁ ++ p₂) p₁ 0 := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [zero_add, List.getElem?_append_left hk]
  cases h : p₁[k]? with
  | none => rfl
  | some instr =>
    cases instr <;> simp [shiftInstr]

private lemma hasSubprog_mid (pre q suf : Program) :
    HasSubprog (pre ++ shiftProg pre.length q ++ suf) q pre.length := by
  refine ⟨by simp [length_shiftProg], fun k hk => ?_⟩
  have h1 : pre.length + k < (pre ++ shiftProg pre.length q).length := by
    simp [length_shiftProg]; omega
  rw [List.getElem?_append_left h1, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  simp [shiftProg, List.getElem?_map]

private lemma hasSubprog_suffix (pre q : Program) :
    HasSubprog (pre ++ shiftProg pre.length q) q pre.length := by
  simpa using hasSubprog_mid pre q []

private lemma execs_skip (w : ℕ) (x : List ℕ) (g d : ℕ → ℕ) :
    Execs (compile .skip) w x g d g d 0 :=
  ⟨fun _ => ⟨0, g, d⟩, rfl, rfl, fun _ h => nomatch h⟩

private lemma haltsF_haltFalse (w : ℕ) (x : List ℕ) (g d : ℕ → ℕ) :
    HaltsF (compile .haltFalse) w x g d 0 :=
  ⟨fun _ => ⟨0, g, d⟩, rfl, (fun _ h => nomatch h), by simp [compile], by simp [compile, step]⟩

private lemma execs_instr {i : Instr} {w : ℕ} {x : List ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ}
    (h : step [i] w x ⟨0, g₀, d₀⟩ = .inr ⟨1, g₁, d₁⟩) :
    Execs (compile (.instr i)) w x g₀ d₀ g₁ d₁ 1 := by
  refine ⟨fun k => if k = 0 then ⟨0, g₀, d₀⟩ else ⟨1, g₁, d₁⟩, rfl, rfl, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact ⟨by simp [compile], h⟩

private lemma execs_seq {s₁ s₂ : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ g₁ d₁ g₂ d₂ : ℕ → ℕ} {t₁ t₂ : ℕ}
    (h₁ : Execs (compile s₁) w x g₀ d₀ g₁ d₁ t₁)
    (h₂ : Execs (compile s₂) w x g₁ d₁ g₂ d₂ t₂) :
    Execs (compile (.seq s₁ s₂)) w x g₀ d₀ g₂ d₂ (t₁ + t₂) := by
  dsimp only [compile]
  set p₁ := compile s₁
  set p₂ := compile s₂
  obtain ⟨f₁, hf₁0, hf₁t, hst₁⟩ := lift_execs (hasSubprog_prefix p₁ (shiftProg p₁.length p₂)) h₁
  obtain ⟨f₂, hf₂0, hf₂t, hst₂⟩ := lift_execs (hasSubprog_suffix p₁ p₂) h₂
  obtain ⟨h0, ht, hst⟩ := stitch_traces (hf₁t.trans (by simp [hf₂0])) hst₁ hst₂
  refine ⟨fun i => if i ≤ t₁ then f₁ i else f₂ (i - t₁), h0.trans hf₁0, ?_, hst⟩
  rw [ht, hf₂t]; simp [length_shiftProg]

private lemma haltsF_seq_left {s₁ s₂ : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ : ℕ → ℕ} {t₁ : ℕ}
    (h₁ : HaltsF (compile s₁) w x g₀ d₀ t₁) :
    HaltsF (compile (.seq s₁ s₂)) w x g₀ d₀ t₁ := by
  dsimp only [compile]
  set p₁ := compile s₁
  set p₂ := compile s₂
  obtain ⟨f₁, hf₁0, hst₁, hlt₁, hstop₁⟩ := lift_haltsF (hasSubprog_prefix p₁ (shiftProg p₁.length p₂)) h₁
  exact ⟨f₁, hf₁0, hst₁, hlt₁, hstop₁⟩

private lemma haltsF_seq_right {s₁ s₂ : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ g₁ d₁ : ℕ → ℕ} {t₁ t₂ : ℕ}
    (h₁ : Execs (compile s₁) w x g₀ d₀ g₁ d₁ t₁)
    (h₂ : HaltsF (compile s₂) w x g₁ d₁ t₂) :
    HaltsF (compile (.seq s₁ s₂)) w x g₀ d₀ (t₁ + t₂) := by
  dsimp only [compile]
  set p₁ := compile s₁
  set p₂ := compile s₂
  obtain ⟨f₁, hf₁0, hf₁t, hst₁⟩ := lift_execs (hasSubprog_prefix p₁ (shiftProg p₁.length p₂)) h₁
  obtain ⟨f₂, hf₂0, hst₂, hlt₂, hstop₂⟩ := lift_haltsF (hasSubprog_suffix p₁ p₂) h₂
  obtain ⟨h0, ht, hst⟩ := stitch_traces (hf₁t.trans (by simp [hf₂0])) hst₁ hst₂
  refine ⟨fun i => if i ≤ t₁ then f₁ i else f₂ (i - t₁), h0.trans hf₁0, hst, ?_, ?_⟩
  · rw [ht]; exact hlt₂
  · rw [ht]; exact hstop₂

private lemma execs_ifZero_true {r : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ g₁ d₁ : ℕ → ℕ} {k : ℕ}
    (hr : g₀ r = 0) (ht : Execs (compile t) w x g₀ d₀ g₁ d₁ k) :
    Execs (compile (.ifZero r t e)) w x g₀ d₀ g₁ d₁ (1 + k) := by
  dsimp only [compile]
  set pt := compile t
  set pe := compile e
  let pre := [.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)]
  have hpre_len : pre.length = 2 + pe.length := by simp [pre, length_shiftProg]; omega
  have hP_eq : ([.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
      [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt) =
      pre ++ shiftProg pre.length pt := by rw [hpre_len]
  rw [hP_eq]
  obtain ⟨f₂, hf₂0, hf₂t, hst₂⟩ := lift_execs (hasSubprog_suffix pre pt) ht
  let f₁ : ℕ → State := fun i => if i = 0 then ⟨0, g₀, d₀⟩ else ⟨pre.length, g₀, d₀⟩
  have hst₁ : ∀ i < 1, (f₁ i).pc < (pre ++ shiftProg pre.length pt).length ∧
      step (pre ++ shiftProg pre.length pt) w x (f₁ i) = .inr (f₁ (i + 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨by simp [f₁, pre], ?_⟩
    simp only [f₁, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step]
    have hget0 : (pre ++ shiftProg pre.length pt)[0]? = some (Instr.jumpIfZero r (2 + pe.length)) := by
      simp [pre]
    rw [hget0]
    simp only [hr, ↓reduceIte, hpre_len]
  obtain ⟨h0, hend, hst⟩ := stitch_traces (by simp [f₁, hf₂0]) hst₁ hst₂
  refine ⟨fun i => if i ≤ 1 then f₁ i else f₂ (i - 1), h0, ?_, hst⟩
  rw [hend, hf₂t]; simp [length_shiftProg]

private lemma haltsF_ifZero_true {r : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ : ℕ → ℕ} {k : ℕ}
    (hr : g₀ r = 0) (ht : HaltsF (compile t) w x g₀ d₀ k) :
    HaltsF (compile (.ifZero r t e)) w x g₀ d₀ (1 + k) := by
  dsimp only [compile]
  set pt := compile t
  set pe := compile e
  let pre := [.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)]
  have hpre_len : pre.length = 2 + pe.length := by simp [pre, length_shiftProg]; omega
  have hP_eq : ([.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
      [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt) =
      pre ++ shiftProg pre.length pt := by rw [hpre_len]
  rw [hP_eq]
  obtain ⟨f₂, hf₂0, hst₂, hlt₂, hstop₂⟩ := lift_haltsF (hasSubprog_suffix pre pt) ht
  let f₁ : ℕ → State := fun i => if i = 0 then ⟨0, g₀, d₀⟩ else ⟨pre.length, g₀, d₀⟩
  have hst₁ : ∀ i < 1, (f₁ i).pc < (pre ++ shiftProg pre.length pt).length ∧
      step (pre ++ shiftProg pre.length pt) w x (f₁ i) = .inr (f₁ (i + 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨by simp [f₁, pre], ?_⟩
    simp only [f₁, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step]
    have hget0 : (pre ++ shiftProg pre.length pt)[0]? = some (Instr.jumpIfZero r (2 + pe.length)) := by
      simp [pre]
    rw [hget0]
    simp only [hr, ↓reduceIte, hpre_len]
  obtain ⟨h0, hend, hst⟩ := stitch_traces (by simp [f₁, hf₂0]) hst₁ hst₂
  refine ⟨fun i => if i ≤ 1 then f₁ i else f₂ (i - 1), h0, hst, ?_, ?_⟩
  · rw [hend]; exact hlt₂
  · rw [hend]; exact hstop₂

private lemma execs_ifZero_false {r : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ g₁ d₁ : ℕ → ℕ} {k : ℕ}
    (hr : g₀ r ≠ 0) (hz : g₁ R_ZERO = 0) (he : Execs (compile e) w x g₀ d₀ g₁ d₁ k) :
    Execs (compile (.ifZero r t e)) w x g₀ d₀ g₁ d₁ (1 + k + 1) := by
  dsimp only [compile]
  set pt := compile t
  set pe := compile e
  let P := [.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt
  have hPlen : P.length = 2 + pe.length + pt.length := by simp [P, length_shiftProg]; omega
  have hsubE : HasSubprog P pe 1 := by
    have hEq : P = ([Instr.jumpIfZero r (2 + pe.length)] ++ shiftProg ([Instr.jumpIfZero r (2 + pe.length)]).length pe) ++
        ([Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt) := by
      simp [P, List.append_assoc]
    rw [hEq]
    exact hasSubprog_mid _ pe _
  obtain ⟨f₂, hf₂0, hf₂t, hst₂⟩ := lift_execs hsubE he
  let f₁ : ℕ → State := fun i => if i = 0 then ⟨0, g₀, d₀⟩ else ⟨1, g₀, d₀⟩
  have hst₁ : ∀ i < 1, (f₁ i).pc < P.length ∧ step P w x (f₁ i) = .inr (f₁ (i + 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨by simp only [f₁, ↓reduceIte]; omega, ?_⟩
    have hget0 : P[0]? = some (Instr.jumpIfZero r (2 + pe.length)) := by simp [P]
    simp only [f₁, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hget0, hr]
  obtain ⟨h12_0, h12_t, hst12⟩ := stitch_traces (by simp [f₁, hf₂0]) hst₁ hst₂
  let f₁₂ := fun i => if i ≤ 1 then f₁ i else f₂ (i - 1)
  let f₃ : ℕ → State := fun i => if i = 0 then ⟨1 + pe.length, g₁, d₁⟩ else ⟨P.length, g₁, d₁⟩
  have hst₃ : ∀ i < 1, (f₃ i).pc < P.length ∧ step P w x (f₃ i) = .inr (f₃ (i + 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hgetJ : P[1 + pe.length]? = some (Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)) := by
      have hpre : ([Instr.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe).length = 1 + pe.length := by
        simp [length_shiftProg]; omega
      have hlt : 1 + pe.length < ([Instr.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
          [Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)]).length := by simp [length_shiftProg]; omega
      simp only [P]
      rw [List.getElem?_append_left hlt, List.getElem?_append_right (by omega), hpre, Nat.sub_self]
      rfl
    refine ⟨by simp only [f₃, ↓reduceIte]; omega, ?_⟩
    simp only [f₃, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hgetJ, hz, hPlen]
  obtain ⟨h0, hend, hst⟩ := stitch_traces (h12_t.trans hf₂t) hst12 hst₃
  exact ⟨fun i => if i ≤ 1 + k then f₁₂ i else f₃ (i - (1 + k)), h0.trans h12_0, hend, hst⟩

private lemma haltsF_ifZero_false {r : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ : ℕ → ℕ} {k : ℕ}
    (hr : g₀ r ≠ 0) (he : HaltsF (compile e) w x g₀ d₀ k) :
    HaltsF (compile (.ifZero r t e)) w x g₀ d₀ (1 + k) := by
  dsimp only [compile]
  set pt := compile t
  set pe := compile e
  let P := [.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt
  have hPlen : P.length = 2 + pe.length + pt.length := by simp [P, length_shiftProg]; omega
  have hsubE : HasSubprog P pe 1 := by
    have hEq : P = ([Instr.jumpIfZero r (2 + pe.length)] ++ shiftProg ([Instr.jumpIfZero r (2 + pe.length)]).length pe) ++
        ([Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt) := by
      simp [P, List.append_assoc]
    rw [hEq]
    exact hasSubprog_mid _ pe _
  obtain ⟨f₂, hf₂0, hst₂, hlt₂, hstop₂⟩ := lift_haltsF hsubE he
  let f₁ : ℕ → State := fun i => if i = 0 then ⟨0, g₀, d₀⟩ else ⟨1, g₀, d₀⟩
  have hst₁ : ∀ i < 1, (f₁ i).pc < P.length ∧ step P w x (f₁ i) = .inr (f₁ (i + 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨by simp only [f₁, ↓reduceIte]; omega, ?_⟩
    have hget0 : P[0]? = some (Instr.jumpIfZero r (2 + pe.length)) := by simp [P]
    simp only [f₁, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hget0, hr]
  obtain ⟨h0, hend, hst⟩ := stitch_traces (by simp [f₁, hf₂0]) hst₁ hst₂
  exact ⟨fun i => if i ≤ 1 then f₁ i else f₂ (i - 1), h0, hst, by rw [hend]; exact hlt₂, by rw [hend]; exact hstop₂⟩

private lemma execs_ifLt_true {a b : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ g₁ d₁ : ℕ → ℕ} {k : ℕ}
    (hlt : g₀ a < g₀ b) (ht : Execs (compile t) w x g₀ d₀ g₁ d₁ k) :
    Execs (compile (.ifLt a b t e)) w x g₀ d₀ g₁ d₁ (1 + k) := by
  dsimp only [compile]
  set pt := compile t
  set pe := compile e
  let pre := [.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)]
  have hpre_len : pre.length = 2 + pe.length := by simp [pre, length_shiftProg]; omega
  have hP_eq : ([.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
      [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt) =
      pre ++ shiftProg pre.length pt := by rw [hpre_len]
  rw [hP_eq]
  obtain ⟨f₂, hf₂0, hf₂t, hst₂⟩ := lift_execs (hasSubprog_suffix pre pt) ht
  let f₁ : ℕ → State := fun i => if i = 0 then ⟨0, g₀, d₀⟩ else ⟨pre.length, g₀, d₀⟩
  have hst₁ : ∀ i < 1, (f₁ i).pc < (pre ++ shiftProg pre.length pt).length ∧
      step (pre ++ shiftProg pre.length pt) w x (f₁ i) = .inr (f₁ (i + 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨by simp [f₁, pre], ?_⟩
    simp only [f₁, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step]
    have hget0 : (pre ++ shiftProg pre.length pt)[0]? = some (Instr.jumpIfLt a b (2 + pe.length)) := by
      simp [pre]
    rw [hget0]
    simp only [hlt, ↓reduceIte, hpre_len]
  obtain ⟨h0, hend, hst⟩ := stitch_traces (by simp [f₁, hf₂0]) hst₁ hst₂
  refine ⟨fun i => if i ≤ 1 then f₁ i else f₂ (i - 1), h0, ?_, hst⟩
  rw [hend, hf₂t]; simp [length_shiftProg]

private lemma haltsF_ifLt_true {a b : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ : ℕ → ℕ} {k : ℕ}
    (hlt : g₀ a < g₀ b) (ht : HaltsF (compile t) w x g₀ d₀ k) :
    HaltsF (compile (.ifLt a b t e)) w x g₀ d₀ (1 + k) := by
  dsimp only [compile]
  set pt := compile t
  set pe := compile e
  let pre := [.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)]
  have hpre_len : pre.length = 2 + pe.length := by simp [pre, length_shiftProg]; omega
  have hP_eq : ([.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
      [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt) =
      pre ++ shiftProg pre.length pt := by rw [hpre_len]
  rw [hP_eq]
  obtain ⟨f₂, hf₂0, hst₂, hlt₂, hstop₂⟩ := lift_haltsF (hasSubprog_suffix pre pt) ht
  let f₁ : ℕ → State := fun i => if i = 0 then ⟨0, g₀, d₀⟩ else ⟨pre.length, g₀, d₀⟩
  have hst₁ : ∀ i < 1, (f₁ i).pc < (pre ++ shiftProg pre.length pt).length ∧
      step (pre ++ shiftProg pre.length pt) w x (f₁ i) = .inr (f₁ (i + 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨by simp [f₁, pre], ?_⟩
    simp only [f₁, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step]
    have hget0 : (pre ++ shiftProg pre.length pt)[0]? = some (Instr.jumpIfLt a b (2 + pe.length)) := by
      simp [pre]
    rw [hget0]
    simp only [hlt, ↓reduceIte, hpre_len]
  obtain ⟨h0, hend, hst⟩ := stitch_traces (by simp [f₁, hf₂0]) hst₁ hst₂
  exact ⟨fun i => if i ≤ 1 then f₁ i else f₂ (i - 1), h0, hst, by rw [hend]; exact hlt₂, by rw [hend]; exact hstop₂⟩

private lemma execs_ifLt_false {a b : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ}
    {g₀ d₀ g₁ d₁ : ℕ → ℕ} {k : ℕ}
    (hle : g₀ b ≤ g₀ a) (hz : g₁ R_ZERO = 0) (he : Execs (compile e) w x g₀ d₀ g₁ d₁ k) :
    Execs (compile (.ifLt a b t e)) w x g₀ d₀ g₁ d₁ (1 + k + 1) := by
  dsimp only [compile]
  set pt := compile t
  set pe := compile e
  let P := [.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt
  have hPlen : P.length = 2 + pe.length + pt.length := by simp [P, length_shiftProg]; omega
  have hsubE : HasSubprog P pe 1 := by
    have hEq : P = ([Instr.jumpIfLt a b (2 + pe.length)] ++ shiftProg ([Instr.jumpIfLt a b (2 + pe.length)]).length pe) ++
        ([Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt) := by
      simp [P, List.append_assoc]
    rw [hEq]
    exact hasSubprog_mid _ pe _
  obtain ⟨f₂, hf₂0, hf₂t, hst₂⟩ := lift_execs hsubE he
  have hnotlt : ¬ g₀ a < g₀ b := by omega
  let f₁ : ℕ → State := fun i => if i = 0 then ⟨0, g₀, d₀⟩ else ⟨1, g₀, d₀⟩
  have hst₁ : ∀ i < 1, (f₁ i).pc < P.length ∧ step P w x (f₁ i) = .inr (f₁ (i + 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨by simp only [f₁, ↓reduceIte]; omega, ?_⟩
    have hget0 : P[0]? = some (Instr.jumpIfLt a b (2 + pe.length)) := by simp [P]
    simp only [f₁, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hget0, hnotlt]
  obtain ⟨h12_0, h12_t, hst12⟩ := stitch_traces (by simp [f₁, hf₂0]) hst₁ hst₂
  let f₁₂ := fun i => if i ≤ 1 then f₁ i else f₂ (i - 1)
  let f₃ : ℕ → State := fun i => if i = 0 then ⟨1 + pe.length, g₁, d₁⟩ else ⟨P.length, g₁, d₁⟩
  have hst₃ : ∀ i < 1, (f₃ i).pc < P.length ∧ step P w x (f₃ i) = .inr (f₃ (i + 1)) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hgetJ : P[1 + pe.length]? = some (Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)) := by
      have hpre : ([Instr.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe).length = 1 + pe.length := by
        simp [length_shiftProg]; omega
      have hlt : 1 + pe.length < ([Instr.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
          [Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)]).length := by simp [length_shiftProg]; omega
      simp only [P]
      rw [List.getElem?_append_left hlt, List.getElem?_append_right (by omega), hpre, Nat.sub_self]
      rfl
    refine ⟨by simp only [f₃, ↓reduceIte]; omega, ?_⟩
    simp only [f₃, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hgetJ, hz, hPlen]
  obtain ⟨h0, hend, hst⟩ := stitch_traces (h12_t.trans hf₂t) hst12 hst₃
  exact ⟨fun i => if i ≤ 1 + k then f₁₂ i else f₃ (i - (1 + k)), h0.trans h12_0, hend, hst⟩

private lemma execs_whileLt (a b : ℕ) (body : Stmt) (w : ℕ) (x : List ℕ)
    (Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ)
    (hzero : ∀ g d, Inv g d → g R_ZERO = 0)
    (hstep : ∀ g d, Inv g d → g a < g b →
      ∃ g' d' tb, Execs (compile body) w x g d g' d' tb ∧
        Inv g' d' ∧ tb + 3 + Φ g' d' ≤ Φ g d) :
    ∀ g d, Inv g d →
      ∃ g' d' t, Execs (compile (.whileLt a b body)) w x g d g' d' t ∧
        Inv g' d' ∧ g' b ≤ g' a ∧ t + Φ g' d' ≤ Φ g d + 2 := by
  dsimp only [compile]
  set pb := compile body
  let P := [.jumpIfLt a b 2, .jumpIfZero R_ZERO (3 + pb.length)] ++
    shiftProg 2 pb ++ [.jumpIfZero R_ZERO 0]
  have hPlen : P.length = 3 + pb.length := by simp [P, length_shiftProg]; omega
  have hsubB : HasSubprog P pb 2 := by
    have hEq : P = ([Instr.jumpIfLt a b 2, Instr.jumpIfZero R_ZERO (3 + pb.length)] ++
        shiftProg ([Instr.jumpIfLt a b 2, Instr.jumpIfZero R_ZERO (3 + pb.length)]).length pb) ++
        [Instr.jumpIfZero R_ZERO 0] := by simp [P, List.append_assoc]
    rw [hEq]
    exact hasSubprog_mid _ pb _
  have hget0 : P[0]? = some (Instr.jumpIfLt a b 2) := by simp [P]
  have hget1 : P[1]? = some (Instr.jumpIfZero R_ZERO (3 + pb.length)) := by simp [P]
  have hgetBack : P[2 + pb.length]? = some (Instr.jumpIfZero R_ZERO 0) := by
    have hpre : ([Instr.jumpIfLt a b 2, Instr.jumpIfZero R_ZERO (3 + pb.length)] ++ shiftProg 2 pb).length =
        2 + pb.length := by simp [length_shiftProg]; omega
    simp only [P]
    rw [List.getElem?_append_right (by omega), hpre, Nat.sub_self]
    rfl
  suffices hgen : ∀ M g d, Φ g d ≤ M → Inv g d →
      ∃ g' d' t, Execs P w x g d g' d' t ∧ Inv g' d' ∧ g' b ≤ g' a ∧ t + Φ g' d' ≤ Φ g d + 2 by
    intro g d hinv
    exact hgen (Φ g d) g d (le_refl _) hinv
  intro M
  induction M with
  | zero =>
    intro g d hΦ hinv
    by_cases hlt : g a < g b
    · obtain ⟨g', d', tb, _, _, hdec⟩ := hstep g d hinv hlt
      omega
    · have hz := hzero g d hinv
      let f : ℕ → State := fun i =>
        if i = 0 then ⟨0, g, d⟩ else if i = 1 then ⟨1, g, d⟩ else ⟨P.length, g, d⟩
      refine ⟨g, d, 2, ⟨f, rfl, rfl, fun i hi => ?_⟩, hinv, by omega, by omega⟩
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · refine ⟨by simp only [f, ↓reduceIte]; omega, ?_⟩
        simp only [f, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hget0, hlt]
      · refine ⟨by simp only [f, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; omega, ?_⟩
        simp only [f, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show (1 : ℕ) + 1 ≠ 0 by omega,
          show (1 : ℕ) + 1 ≠ 1 by omega, step, hget1, hz, hPlen]
  | succ M ih =>
    intro g d hΦ hinv
    by_cases hlt : g a < g b
    · obtain ⟨g₁, d₁, tb, hbody, hinv₁, hdec⟩ := hstep g d hinv hlt
      obtain ⟨g₂, d₂, t₂, hex₂, hinv₂, hle₂, hbd₂⟩ := ih g₁ d₁ (by omega) hinv₁
      obtain ⟨fb, hfb0, hfbt, hstb⟩ := lift_execs hsubB hbody
      obtain ⟨f₂, hf₂0, hf₂t, hst₂⟩ := hex₂
      let f₀ : ℕ → State := fun i => if i = 0 then ⟨0, g, d⟩ else ⟨2, g, d⟩
      have hst₀ : ∀ i < 1, (f₀ i).pc < P.length ∧ step P w x (f₀ i) = .inr (f₀ (i + 1)) := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨by simp only [f₀, ↓reduceIte]; omega, ?_⟩
        simp only [f₀, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hget0, hlt]
      obtain ⟨h01_0, h01_t, hst01⟩ := stitch_traces (by simp [f₀, hfb0]) hst₀ hstb
      let f01 := fun i => if i ≤ 1 then f₀ i else fb (i - 1)
      have hz₁ := hzero g₁ d₁ hinv₁
      let fback : ℕ → State := fun i => if i = 0 then ⟨2 + pb.length, g₁, d₁⟩ else ⟨0, g₁, d₁⟩
      have hstBack : ∀ i < 1, (fback i).pc < P.length ∧ step P w x (fback i) = .inr (fback (i + 1)) := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨by simp only [fback, ↓reduceIte]; omega, ?_⟩
        simp only [fback, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hgetBack, hz₁]
      obtain ⟨h012_0, h012_t, hst012⟩ := stitch_traces (h01_t.trans hfbt) hst01 hstBack
      let f012 := fun i => if i ≤ 1 + tb then f01 i else fback (i - (1 + tb))
      obtain ⟨hAll0, hAllt, hstAll⟩ := stitch_traces (h012_t.trans hf₂0.symm) hst012 hst₂
      refine ⟨g₂, d₂, (1 + tb + 1) + t₂, ⟨fun i => if i ≤ 1 + tb + 1 then f012 i else f₂ (i - (1 + tb + 1)),
        hAll0.trans (h012_0.trans h01_0), hAllt.trans hf₂t, hstAll⟩, hinv₂, hle₂, by omega⟩
    · have hz := hzero g d hinv
      let f : ℕ → State := fun i =>
        if i = 0 then ⟨0, g, d⟩ else if i = 1 then ⟨1, g, d⟩ else ⟨P.length, g, d⟩
      refine ⟨g, d, 2, ⟨f, rfl, rfl, fun i hi => ?_⟩, hinv, by omega, by omega⟩
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · refine ⟨by simp only [f, ↓reduceIte]; omega, ?_⟩
        simp only [f, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hget0, hlt]
      · refine ⟨by simp only [f, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; omega, ?_⟩
        simp only [f, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show (1 : ℕ) + 1 ≠ 0 by omega,
          show (1 : ℕ) + 1 ≠ 1 by omega, step, hget1, hz, hPlen]

private lemma execs_whileNz (r : ℕ) (body : Stmt) (w : ℕ) (x : List ℕ)
    (Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ)
    (hzero : ∀ g d, Inv g d → g R_ZERO = 0)
    (hstep : ∀ g d, Inv g d → g r ≠ 0 →
      ∃ g' d' tb, Execs (compile body) w x g d g' d' tb ∧
        Inv g' d' ∧ tb + 2 + Φ g' d' ≤ Φ g d) :
    ∀ g d, Inv g d →
      ∃ g' d' t, Execs (compile (.whileNz r body)) w x g d g' d' t ∧
        Inv g' d' ∧ g' r = 0 ∧ t + Φ g' d' ≤ Φ g d + 1 := by
  dsimp only [compile]
  set pb := compile body
  let P := [Instr.jumpIfZero r (2 + pb.length)] ++ shiftProg 1 pb ++ [Instr.jumpIfZero R_ZERO 0]
  have hPlen : P.length = 2 + pb.length := by simp [P, length_shiftProg]; omega
  have hsubB : HasSubprog P pb 1 := by
    have hEq : P = ([Instr.jumpIfZero r (2 + pb.length)] ++
        shiftProg ([Instr.jumpIfZero r (2 + pb.length)]).length pb) ++
        [Instr.jumpIfZero R_ZERO 0] := by simp [P, List.append_assoc]
    rw [hEq]
    exact hasSubprog_mid _ pb _
  have hget0 : P[0]? = some (Instr.jumpIfZero r (2 + pb.length)) := by simp [P]
  have hgetBack : P[1 + pb.length]? = some (Instr.jumpIfZero R_ZERO 0) := by
    have hpre : ([Instr.jumpIfZero r (2 + pb.length)] ++ shiftProg 1 pb).length =
        1 + pb.length := by simp [length_shiftProg]; omega
    simp only [P]
    rw [List.getElem?_append_right (by omega), hpre, Nat.sub_self]
    rfl
  suffices hgen : ∀ M g d, Φ g d ≤ M → Inv g d →
      ∃ g' d' t, Execs P w x g d g' d' t ∧ Inv g' d' ∧ g' r = 0 ∧ t + Φ g' d' ≤ Φ g d + 1 by
    intro g d hinv
    exact hgen (Φ g d) g d (le_refl _) hinv
  intro M
  induction M with
  | zero =>
    intro g d hΦ hinv
    by_cases hnz : g r ≠ 0
    · obtain ⟨g', d', tb, _, _, hdec⟩ := hstep g d hinv hnz
      omega
    · have hr0 : g r = 0 := by omega
      let f : ℕ → State := fun i => if i = 0 then ⟨0, g, d⟩ else ⟨P.length, g, d⟩
      refine ⟨g, d, 1, ⟨f, rfl, rfl, fun i hi => ?_⟩, hinv, hr0, by omega⟩
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨by simp only [f, ↓reduceIte]; omega, ?_⟩
      simp only [f, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hget0, hr0, hPlen]
  | succ M ih =>
    intro g d hΦ hinv
    by_cases hnz : g r ≠ 0
    · obtain ⟨g₁, d₁, tb, hbody, hinv₁, hdec⟩ := hstep g d hinv hnz
      obtain ⟨g₂, d₂, t₂, hex₂, hinv₂, hr₂, hbd₂⟩ := ih g₁ d₁ (by omega) hinv₁
      obtain ⟨fb, hfb0, hfbt, hstb⟩ := lift_execs hsubB hbody
      obtain ⟨f₂, hf₂0, hf₂t, hst₂⟩ := hex₂
      let f₀ : ℕ → State := fun i => if i = 0 then ⟨0, g, d⟩ else ⟨1, g, d⟩
      have hst₀ : ∀ i < 1, (f₀ i).pc < P.length ∧ step P w x (f₀ i) = .inr (f₀ (i + 1)) := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨by simp only [f₀, ↓reduceIte]; omega, ?_⟩
        simp only [f₀, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hget0, hnz]
      obtain ⟨h01_0, h01_t, hst01⟩ := stitch_traces (by simp [f₀, hfb0]) hst₀ hstb
      let f01 := fun i => if i ≤ 1 then f₀ i else fb (i - 1)
      have hz₁ := hzero g₁ d₁ hinv₁
      let fback : ℕ → State := fun i => if i = 0 then ⟨1 + pb.length, g₁, d₁⟩ else ⟨0, g₁, d₁⟩
      have hstBack : ∀ i < 1, (fback i).pc < P.length ∧ step P w x (fback i) = .inr (fback (i + 1)) := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨by simp only [fback, ↓reduceIte]; omega, ?_⟩
        simp only [fback, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hgetBack, hz₁]
      obtain ⟨h012_0, h012_t, hst012⟩ := stitch_traces (h01_t.trans hfbt) hst01 hstBack
      let f012 := fun i => if i ≤ 1 + tb then f01 i else fback (i - (1 + tb))
      obtain ⟨hAll0, hAllt, hstAll⟩ := stitch_traces (h012_t.trans hf₂0.symm) hst012 hst₂
      refine ⟨g₂, d₂, (1 + tb + 1) + t₂, ⟨fun i => if i ≤ 1 + tb + 1 then f012 i else f₂ (i - (1 + tb + 1)),
        hAll0.trans (h012_0.trans h01_0), hAllt.trans hf₂t, hstAll⟩, hinv₂, hr₂, by omega⟩
    · have hr0 : g r = 0 := by omega
      let f : ℕ → State := fun i => if i = 0 then ⟨0, g, d⟩ else ⟨P.length, g, d⟩
      refine ⟨g, d, 1, ⟨f, rfl, rfl, fun i hi => ?_⟩, hinv, hr0, by omega⟩
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨by simp only [f, ↓reduceIte]; omega, ?_⟩
      simp only [f, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, step, hget0, hr0, hPlen]

/-! ### 1.3 Word-Size Bounds, Single-Instruction & Macro Rules -/

private lemma two_pow_w_bound (B n : ℕ) (hB : 4 ≤ B) :
    20 * (2 * n + 1) + 50 < 2 ^ (B * Nat.clog 2 (2 * n + 3)) := by
  have h1 : 2 * n + 3 ≤ 2 ^ Nat.clog 2 (2 * n + 3) := Nat.le_pow_clog (by omega) _
  have h2 : (2 * n + 3) ^ 4 ≤ (2 ^ Nat.clog 2 (2 * n + 3)) ^ 4 := Nat.pow_le_pow_left h1 4
  have h3 : (2 ^ Nat.clog 2 (2 * n + 3)) ^ 4 ≤ (2 ^ Nat.clog 2 (2 * n + 3)) ^ B :=
    Nat.pow_le_pow_right (Nat.one_le_two_pow) hB
  have h4 : (2 ^ Nat.clog 2 (2 * n + 3)) ^ B = 2 ^ (B * Nat.clog 2 (2 * n + 3)) := by
    rw [← pow_mul, Nat.mul_comm]
  have h5 : 20 * (2 * n + 1) + 50 < (2 * n + 3) ^ 4 := by
    have hpoly : (2 * n + 3) ^ 4 = 16 * n ^ 4 + 96 * n ^ 3 + 216 * n ^ 2 + 216 * n + 81 := by ring
    rw [hpoly]
    nlinarith
  omega

private lemma slice_addr_ne {S k₁ k₂ i₁ i₂ : ℕ} (hk : k₁ ≠ k₂) (h1 : i₁ < S) (h2 : i₂ < S) :
    k₁ * S + i₁ ≠ k₂ * S + i₂ := by
  by_cases hlt : k₁ < k₂
  · have : (k₁ + 1) * S ≤ k₂ * S := Nat.mul_le_mul_right S hlt
    nlinarith
  · have hgt : k₂ < k₁ := by omega
    have : (k₂ + 1) * S ≤ k₁ * S := Nat.mul_le_mul_right S hgt
    nlinarith

private lemma encode_getD_zero {n : ℕ} (a b : Fin n → Fin n) :
    (encode a b).getD 0 0 = n := rfl

private lemma encode_getD_a {n : ℕ} (a b : Fin n → Fin n) (q : Fin n) :
    (encode a b).getD (1 + q.val) 0 = (a q).val := by
  unfold encode
  simp only [List.cons_append, List.getD_eq_getElem?_getD]
  rw [show 1 + q.val = q.val + 1 by omega, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp)]
  simp

private lemma encode_getD_b {n : ℕ} (a b : Fin n → Fin n) (q : Fin n) :
    (encode a b).getD (n + 1 + q.val) 0 = (b q).val := by
  unfold encode
  simp only [List.cons_append, List.getD_eq_getElem?_getD]
  rw [show n + 1 + q.val = (n + q.val) + 1 by omega, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp

private lemma execs_const {dst v w : ℕ} {x : List ℕ} {g d : ℕ → ℕ} (hv : v < 2 ^ w) :
    Execs (compile (.instr (.const dst v))) w x g d (Function.update g dst v) d 1 := by
  apply execs_instr
  simp [step, Nat.mod_eq_of_lt hv]

private lemma execs_add {dst r₁ r₂ w : ℕ} {x : List ℕ} {g d : ℕ → ℕ}
    (h : g r₁ + g r₂ < 2 ^ w) :
    Execs (compile (.instr (.op .add dst r₁ r₂))) w x g d
      (Function.update g dst (g r₁ + g r₂)) d 1 := by
  apply execs_instr
  simp [step, Op.eval, Nat.mod_eq_of_lt h]

private lemma execs_sub {dst r₁ r₂ w : ℕ} {x : List ℕ} {g d : ℕ → ℕ}
    (hle : g r₂ ≤ g r₁) (hlt : g r₁ < 2 ^ w) :
    Execs (compile (.instr (.op .sub dst r₁ r₂))) w x g d
      (Function.update g dst (g r₁ - g r₂)) d 1 := by
  apply execs_instr
  have hmod : (g r₁ + 2 ^ w - g r₂) % 2 ^ w = g r₁ - g r₂ := by
    rw [show g r₁ + 2 ^ w - g r₂ = (g r₁ - g r₂) + 2 ^ w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp [step, Op.eval, hmod]

private lemma execs_mod {dst r₁ r₂ w : ℕ} {x : List ℕ} {g d : ℕ → ℕ} :
    Execs (compile (.instr (.op .mod dst r₁ r₂))) w x g d
      (Function.update g dst (g r₁ % g r₂)) d 1 := by
  apply execs_instr
  simp [step, Op.eval]

private lemma execs_load {dst rAddr w : ℕ} {x : List ℕ} {g d : ℕ → ℕ} :
    Execs (compile (.instr (.load dst rAddr))) w x g d
      (Function.update g dst (d (g rAddr))) d 1 := by
  apply execs_instr
  simp [step]

private lemma execs_store {rAddr rVal w : ℕ} {x : List ℕ} {g d : ℕ → ℕ} :
    Execs (compile (.instr (.store rAddr rVal))) w x g d
      g (Function.update d (g rAddr) (g rVal)) 1 := by
  apply execs_instr
  simp [step]

private lemma execs_input {dst rAddr w : ℕ} {x : List ℕ} {g d : ℕ → ℕ}
    (hlt : x.getD (g rAddr) 0 < 2 ^ w) :
    Execs (compile (.instr (.input dst rAddr))) w x g d
      (Function.update g dst (x.getD (g rAddr) 0)) d 1 := by
  apply execs_instr
  simp only [step, List.getElem?_cons_zero, zero_add]
  rw [Nat.mod_eq_of_lt hlt]

-- Convenience statement constructors for array read/write and transition lookup
private def loadArr (dst rBase rIdx : ℕ) : Stmt :=
  .seq (.instr (.op .add R_ADDR rBase rIdx)) (.instr (.load dst R_ADDR))

private def storeArr (rBase rIdx rVal : ℕ) : Stmt :=
  .seq (.instr (.op .add R_ADDR rBase rIdx)) (.instr (.store R_ADDR rVal))

private def readA (dst rV : ℕ) : Stmt :=
  .seq (.instr (.op .add R_ADDR R_ONE rV)) (.instr (.input dst R_ADDR))

private def readB (dst rV : ℕ) : Stmt :=
  .seq (.instr (.op .add R_ADDR R_N1 rV)) (.instr (.input dst R_ADDR))

private lemma execs_loadArr {dst rBase rIdx w : ℕ} {x : List ℕ} {g d : ℕ → ℕ}
    (h : g rBase + g rIdx < 2 ^ w) :
    Execs (compile (loadArr dst rBase rIdx)) w x g d
      (Function.update (Function.update g R_ADDR (g rBase + g rIdx)) dst (d (g rBase + g rIdx))) d 2 := by
  unfold loadArr
  have h1 := execs_add (dst := R_ADDR) (r₁ := rBase) (r₂ := rIdx) (x := x) (d := d) h
  have h2 := execs_load (dst := dst) (rAddr := R_ADDR) (w := w) (x := x)
    (g := Function.update g R_ADDR (g rBase + g rIdx)) (d := d)
  simp only [Function.update_self] at h2
  exact execs_seq h1 h2

private lemma execs_storeArr {rBase rIdx rVal w : ℕ} {x : List ℕ} {g d : ℕ → ℕ}
    (hne : rVal ≠ R_ADDR) (h : g rBase + g rIdx < 2 ^ w) :
    Execs (compile (storeArr rBase rIdx rVal)) w x g d
      (Function.update g R_ADDR (g rBase + g rIdx))
      (Function.update d (g rBase + g rIdx) (g rVal)) 2 := by
  unfold storeArr
  have h1 := execs_add (dst := R_ADDR) (r₁ := rBase) (r₂ := rIdx) (x := x) (d := d) h
  have h2 := execs_store (rAddr := R_ADDR) (rVal := rVal) (w := w) (x := x)
    (g := Function.update g R_ADDR (g rBase + g rIdx)) (d := d)
  simp only [Function.update_self, Function.update_of_ne hne] at h2
  exact execs_seq h1 h2

private lemma execs_readA {n dst rV w : ℕ} {a b : Fin n → Fin n} {g d : ℕ → ℕ}
    (h1 : g R_ONE = 1) (hv : g rV < n) (hw : 20 * (2 * n + 1) + 50 < 2 ^ w) :
    Execs (compile (readA dst rV)) w (encode a b) g d
      (Function.update (Function.update g R_ADDR (1 + g rV)) dst (a ⟨g rV, hv⟩).val) d 2 := by
  unfold readA
  have ha1 : g R_ONE + g rV < 2 ^ w := by omega
  have hstep1 := execs_add (dst := R_ADDR) (r₁ := R_ONE) (r₂ := rV) (x := encode a b) (d := d) ha1
  rw [h1] at hstep1
  have hval : (encode a b).getD (1 + g rV) 0 = (a ⟨g rV, hv⟩).val := encode_getD_a a b ⟨g rV, hv⟩
  have hstep2 := execs_input (dst := dst) (rAddr := R_ADDR) (w := w) (x := encode a b)
    (g := Function.update g R_ADDR (1 + g rV)) (d := d)
    (by simp only [Function.update_self, hval]; have := (a ⟨g rV, hv⟩).isLt; omega)
  simp only [Function.update_self, hval] at hstep2
  exact execs_seq hstep1 hstep2

private lemma execs_readB {n dst rV w : ℕ} {a b : Fin n → Fin n} {g d : ℕ → ℕ}
    (hn1 : g R_N1 = n + 1) (hv : g rV < n) (hw : 20 * (2 * n + 1) + 50 < 2 ^ w) :
    Execs (compile (readB dst rV)) w (encode a b) g d
      (Function.update (Function.update g R_ADDR (n + 1 + g rV)) dst (b ⟨g rV, hv⟩).val) d 2 := by
  unfold readB
  have hb1 : g R_N1 + g rV < 2 ^ w := by omega
  have hstep1 := execs_add (dst := R_ADDR) (r₁ := R_N1) (r₂ := rV) (x := encode a b) (d := d) hb1
  rw [hn1] at hstep1
  have hval : (encode a b).getD (n + 1 + g rV) 0 = (b ⟨g rV, hv⟩).val := encode_getD_b a b ⟨g rV, hv⟩
  have hstep2 := execs_input (dst := dst) (rAddr := R_ADDR) (w := w) (x := encode a b)
    (g := Function.update g R_ADDR (n + 1 + g rV)) (d := d)
    (by simp only [Function.update_self, hval]; have := (b ⟨g rV, hv⟩).isLt; omega)
  simp only [Function.update_self, hval] at hstep2
  exact execs_seq hstep1 hstep2

private lemma execs_readA_val {n dst rV w : ℕ} {a b : Fin n → Fin n} {g d : ℕ → ℕ} {v : Fin n}
    (h1 : g R_ONE = 1) (hv : g rV = v.val) (hw : 20 * (2 * n + 1) + 50 < 2 ^ w) :
    Execs (compile (readA dst rV)) w (encode a b) g d
      (Function.update (Function.update g R_ADDR (1 + v.val)) dst (a v).val) d 2 := by
  have h := execs_readA (dst := dst) (rV := rV) (w := w) (a := a) (b := b) (g := g) (d := d)
    h1 (by rw [hv]; exact v.isLt) hw
  have hfin : (⟨g rV, by rw [hv]; exact v.isLt⟩ : Fin n) = v := Fin.ext hv
  simpa only [hv, hfin] using h

private lemma execs_readB_val {n dst rV w : ℕ} {a b : Fin n → Fin n} {g d : ℕ → ℕ} {v : Fin n}
    (hn1 : g R_N1 = n + 1) (hv : g rV = v.val) (hw : 20 * (2 * n + 1) + 50 < 2 ^ w) :
    Execs (compile (readB dst rV)) w (encode a b) g d
      (Function.update (Function.update g R_ADDR (n + 1 + v.val)) dst (b v).val) d 2 := by
  have h := execs_readB (dst := dst) (rV := rV) (w := w) (a := a) (b := b) (g := g) (d := d)
    hn1 (by rw [hv]; exact v.isLt) hw
  have hfin : (⟨g rV, by rw [hv]; exact v.isLt⟩ : Fin n) = v := Fin.ext hv
  simpa only [hv, hfin] using h

/-! ## Part 2: Pure Graph & Functional-Graph Lemmas -/

private def RevEdge {n : ℕ} (a b : Fin n → Fin n) (v u : Fin n) : Prop :=
  a u = v ∨ b u = v

private lemma reach_of_rev_step {n : ℕ} {a b : Fin n → Fin n} {v u target : Fin n}
    (he : RevEdge a b v u) (hr : ∃ w, apply a b w v = target) :
    ∃ w, apply a b w u = target := by
  obtain ⟨w, hw⟩ := hr
  rcases he with ha | hb
  · exact ⟨false :: w, by simpa [apply, ha] using hw⟩
  · exact ⟨true :: w, by simpa [apply, hb] using hw⟩

private lemma rev_closed_reach {n : ℕ} {a b : Fin n → Fin n} (S : Fin n → Prop)
    (hclosed : ∀ v u, S v → RevEdge a b v u → S u)
    {q r : Fin n} (hr : S r) (hreach : ∃ u, apply a b u q = r) : S q := by
  obtain ⟨u, hu⟩ := hreach
  induction u generalizing q with
  | nil => simp only [apply, List.foldl_nil] at hu; exact hu ▸ hr
  | cons c t ih =>
    simp only [apply, List.foldl_cons] at hu
    have hnext : S (if c then b q else a q) := ih hu
    cases c with
    | false => exact hclosed (a q) q (by simpa using hnext) (Or.inl rfl)
    | true => exact hclosed (b q) q (by simpa using hnext) (Or.inr rfl)

private lemma fwd_closed_reach {n : ℕ} {a b : Fin n → Fin n} (S : Fin n → Prop)
    (hclosed : ∀ v, S v → S (a v) ∧ S (b v))
    {r y : Fin n} (hr : S r) (hreach : ∃ u, apply a b u r = y) : S y := by
  obtain ⟨u, hu⟩ := hreach
  induction u generalizing r with
  | nil => simp only [apply, List.foldl_nil] at hu; exact hu ▸ hr
  | cons c t ih =>
    simp only [apply, List.foldl_cons] at hu
    cases c with
    | false => exact ih (hclosed r hr).1 hu
    | true => exact ih (hclosed r hr).2 hu

private lemma reach_of_a_iterate {n : ℕ} (a b : Fin n → Fin n) (x : Fin n) (k : ℕ) :
    ∃ u, apply a b u x = a^[k] x :=
  ⟨List.replicate k false, unary a b k x⟩

private lemma minimalPeriod_eq_of_first_return {n : ℕ} (a : Fin n → Fin n) (r : Fin n) (L : ℕ)
    (hLpos : 0 < L) (hret : a^[L] r = r)
    (hdist : ∀ i j, i < L → j < L → a^[i] r = a^[j] r → i = j) :
    Function.minimalPeriod a r = L := by
  have hper : Function.IsPeriodicPt a L r := hret
  have hdvd : Function.minimalPeriod a r ∣ L := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod a r :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.mk_mem_periodicPts hLpos hper)
  have hle : Function.minimalPeriod a r ≤ L := Nat.le_of_dvd hLpos hdvd
  by_contra hne
  have hlt : Function.minimalPeriod a r < L := by omega
  have heq : a^[Function.minimalPeriod a r] r = a^[0] r :=
    Function.isPeriodicPt_minimalPeriod a r
  have h0 := hdist (Function.minimalPeriod a r) 0 hlt hLpos heq
  omega

private lemma cycle_mem_minimalPeriod {n : ℕ} (a : Fin n → Fin n) (cStart : Fin n) (M : ℕ)
    (hMpos : 0 < M) (hret : a^[M] cStart = cStart)
    (hdist : ∀ i j, i < M → j < M → a^[i] cStart = a^[j] cStart → i = j)
    (idx : ℕ) :
    a^[idx] cStart ∈ Function.periodicPts a ∧ Function.minimalPeriod a (a^[idx] cStart) = M := by
  have hper_c : Function.IsPeriodicPt a M cStart := hret
  have hmem_c : cStart ∈ Function.periodicPts a := Function.mk_mem_periodicPts hMpos hper_c
  have hmp_c : Function.minimalPeriod a cStart = M :=
    minimalPeriod_eq_of_first_return a cStart M hMpos hret hdist
  have hper_y : Function.IsPeriodicPt a M (a^[idx] cStart) := hper_c.apply_iterate idx
  have hmem_y : a^[idx] cStart ∈ Function.periodicPts a := Function.mk_mem_periodicPts hMpos hper_y
  refine ⟨hmem_y, ?_⟩
  rw [← hmp_c]
  exact Function.minimalPeriod_apply_iterate hmem_c idx

private lemma orbit_min_iff_mod_gcd {n : ℕ} (a : Fin n → Fin n) (cStart : Fin n) (L M : ℕ)
    (hMpos : 0 < M) (hret : a^[M] cStart = cStart)
    (idx : ℕ) (hidx : idx < M) :
    let g := Nat.gcd L M
    let y := a^[idx] cStart
    (∀ j < M, y ≤ (a^[L])^[j] y) ↔ (∀ k < M, k % g = idx % g → y ≤ a^[k] cStart) := by
  intro g y
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right L hMpos
  have hgL : g ∣ L := Nat.gcd_dvd_left L M
  have hgM : g ∣ M := Nat.gcd_dvd_right L M
  have hper_c : Function.IsPeriodicPt a M cStart := hret
  constructor
  · intro hj k hk hmod
    -- Use Bezout identity in Z: g = L * u + M * v
    let u : ℤ := Nat.gcdA L M
    let v : ℤ := Nat.gcdB L M
    have hbez : (g : ℤ) = (L : ℤ) * u + (M : ℤ) * v := Nat.gcd_eq_gcd_ab L M
    -- d := (k + M - idx) % M is divisible by g
    let d : ℕ := (k + M - idx) % M
    have hd_mod : d % g = 0 := by
      have h1 : d % g = (k + M - idx) % g := Nat.mod_mod_of_dvd _ hgM
      rw [h1]
      have h2 : (k + M - idx) + idx = k + M := by omega
      have h3 : ((k + M - idx) % g + idx % g) % g = (k + M) % g := by
        rw [← Nat.add_mod, h2]
      have h4 : (k + M) % g = k % g := by
        obtain ⟨qM, hqM⟩ := hgM
        rw [hqM, Nat.add_mul_mod_self_left]
      rw [h4, hmod] at h3
      have hlt : (k + M - idx) % g < g := Nat.mod_lt _ hgpos
      have hlt2 : idx % g < g := Nat.mod_lt _ hgpos
      by_cases hsum : (k + M - idx) % g + idx % g < g
      · rw [Nat.mod_eq_of_lt hsum] at h3; omega
      · rw [show (k + M - idx) % g + idx % g = ((k + M - idx) % g + idx % g - g) + g by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3
        omega
    obtain ⟨q, hq⟩ : g ∣ d := Nat.dvd_of_mod_eq_zero hd_mod
    let uNat : ℕ := (u % (M : ℤ)).toNat
    have huNat_mod : (uNat : ℤ) ≡ u [ZMOD (M : ℤ)] := by
      have hnn : 0 ≤ u % (M : ℤ) := Int.emod_nonneg u (by omega)
      dsimp only [uNat]
      rw [Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq u M
    let j : ℕ := (uNat * q) % M
    have hjlt : j < M := Nat.mod_lt _ hMpos
    have hstep_eq : (a^[L])^[j] y = a^[k] cStart := by
      rw [← Function.iterate_mul]
      change a^[L * j] (a^[idx] cStart) = a^[k] cStart
      rw [← Function.iterate_add_apply]
      rw [← hper_c.iterate_mod_apply (L * j + idx)]
      have hcong : ((L * j + idx : ℕ) : ℤ) ≡ (k : ℤ) [ZMOD (M : ℤ)] := by
        have hj_eq : (j : ℤ) ≡ u * (q : ℤ) [ZMOD (M : ℤ)] := by
          have h1 : (j : ℤ) ≡ (uNat : ℤ) * (q : ℤ) [ZMOD (M : ℤ)] := by
            dsimp only [j]; push_cast; exact Int.mod_modEq _ _
          exact h1.trans (huNat_mod.mul_right (q : ℤ))
        have hLj : ((L : ℤ) * (j : ℤ)) ≡ (g : ℤ) * (q : ℤ) [ZMOD (M : ℤ)] := by
          have h1 : (L : ℤ) * (j : ℤ) ≡ (L : ℤ) * (u * (q : ℤ)) [ZMOD (M : ℤ)] :=
            hj_eq.mul_left (L : ℤ)
          have h2 : (L : ℤ) * (u * (q : ℤ)) ≡ (g : ℤ) * (q : ℤ) [ZMOD (M : ℤ)] := by
            rw [Int.ModEq]
            have : (L : ℤ) * (u * (q : ℤ)) - (g : ℤ) * (q : ℤ) = (M : ℤ) * (-(v * (q : ℤ))) := by
              linear_combination -(q : ℤ) * hbez
            exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [this, Int.mul_emod_right])
          exact h1.trans h2
        have hgq : (g : ℤ) * (q : ℤ) = (d : ℤ) := by exact_mod_cast hq.symm
        have hd_cong : (d : ℤ) + (idx : ℤ) ≡ (k : ℤ) [ZMOD (M : ℤ)] := by
          have h1 : (d : ℤ) ≡ ((k + M - idx : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
            dsimp only [d]; push_cast; exact Int.mod_modEq _ _
          have h2 : (d : ℤ) + (idx : ℤ) ≡ ((k + M - idx : ℕ) : ℤ) + (idx : ℤ) [ZMOD (M : ℤ)] :=
            h1.add_right (idx : ℤ)
          have h3 : ((k + M - idx : ℕ) : ℤ) + (idx : ℤ) = (k : ℤ) + (M : ℤ) := by omega
          rw [h3] at h2
          exact h2.trans (by rw [Int.ModEq]; simp)
        push_cast
        exact (hLj.add_right (idx : ℤ)).trans (by rw [hgq]; exact hd_cong)
      have hmod_eq : (L * j + idx) % M = k := by
        have h1 : ((L * j + idx : ℕ) : ℤ) % (M : ℤ) = (k : ℤ) % (M : ℤ) := hcong
        have h2 : (((L * j + idx) % M : ℕ) : ℤ) = ((k % M : ℕ) : ℤ) := by
          simpa [Int.natCast_emod] using h1
        have h3 : (L * j + idx) % M = k % M := Int.ofNat.inj h2
        rwa [Nat.mod_eq_of_lt hk] at h3
      rw [hmod_eq]
    rw [← hstep_eq]
    exact hj j hjlt
  · intro hk j _
    rw [← Function.iterate_mul]
    change y ≤ a^[L * j] (a^[idx] cStart)
    rw [← Function.iterate_add_apply, ← hper_c.iterate_mod_apply (L * j + idx)]
    apply hk _ (Nat.mod_lt _ hMpos)
    rw [Nat.mod_mod_of_dvd _ hgM]
    obtain ⟨qL, hqL⟩ := hgL
    rw [hqL, mul_assoc, Nat.mul_add_mod]

private lemma same_cycle_flip_iff {n : ℕ} (a : Fin n → Fin n) (r y : Fin n)
    (hr : r ∈ Function.periodicPts a) (hy : y ∈ Function.periodicPts a) (hne : y ≠ r) :
    let L := Function.minimalPeriod a r
    (∀ i < L, a^[i] y = r → y ≤ a^[i] r) ↔
      ∀ p < L, a^[p] r = y → y ≤ a^[L - p] r := by
  intro L
  have hLpos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hr
  have hper_r : Function.IsPeriodicPt a L r := Function.isPeriodicPt_minimalPeriod a r
  constructor
  · intro h p hp hpy
    have hp_pos : 0 < p := by
      by_contra h0
      have : p = 0 := by omega
      subst this; exact hne hpy.symm
    have hi_lt : L - p < L := by omega
    apply h (L - p) hi_lt
    rw [← hpy, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hper_r
  · intro h i hi hiy
    have hi_pos : 0 < i := by
      by_contra h0
      have : i = 0 := by omega
      subst this; exact hne hiy
    have hback : a^[L - i] r = y := by
      have hmp_y : Function.minimalPeriod a y = L := by
        have h1 := Function.minimalPeriod_apply_iterate hy i
        rw [hiy] at h1
        exact h1.symm
      have hper_y : Function.IsPeriodicPt a L y := hmp_y ▸ Function.isPeriodicPt_minimalPeriod a y
      rw [← hiy, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      exact hper_y
    have hle := h (L - i) (by omega) hback
    rwa [show L - (L - i) = i by omega] at hle

/-! ## Part 3: Concrete Linear-Time Word-RAM Program and Per-Phase Proofs -/

/-! ### 3.1 Base Registers, Slice Accessors, and Small Statement Macros -/

private def BaseRegs (n : ℕ) (g : ℕ → ℕ) : Prop :=
  g R_S = 2 * n + 1 ∧
  g R_N = n ∧
  g R_ONE = 1 ∧
  g R_TWO = 2 ∧
  g R_ZERO = 0 ∧
  g R_N1 = n + 1 ∧
  ∀ k, 1 ≤ k → k ≤ 15 → g (30 + k) = k * (2 * n + 1)

private lemma baseRegs_update {n : ℕ} {g : ℕ → ℕ} {r v : ℕ} (hb : BaseRegs n g)
    (hr : r = 1 ∨ (6 ≤ r ∧ r ≤ 8) ∨ (10 ≤ r ∧ r ≤ 27)) :
    BaseRegs n (Function.update g r v) := by
  obtain ⟨hS, hN, h1, h2, h0, hN1, hB⟩ := hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk1 hk2 => ?_⟩
  all_goals rw [Function.update_of_ne (by (try simp only [R_S, R_N, R_ONE, R_TWO, R_ZERO, R_N1]); omega)]
  · exact hS
  · exact hN
  · exact h1
  · exact h2
  · exact h0
  · exact hN1
  · exact hB k hk1 hk2

private def sliceGet (n : ℕ) (d : ℕ → ℕ) (k i : ℕ) : ℕ :=
  d (k * (2 * n + 1) + i)

private lemma sliceGet_update_ne {n k₁ k₂ i₁ i₂ v : ℕ} {d : ℕ → ℕ}
    (hk : k₁ ≠ k₂) (h1 : i₁ < 2 * n + 1) (h2 : i₂ < 2 * n + 1) :
    sliceGet n (Function.update d (k₁ * (2 * n + 1) + i₁) v) k₂ i₂ = sliceGet n d k₂ i₂ := by
  unfold sliceGet
  exact Function.update_of_ne (slice_addr_ne hk h1 h2).symm _ _

private lemma sliceGet_update_eq {n k i₁ i₂ v : ℕ} {d : ℕ → ℕ} :
    sliceGet n (Function.update d (k * (2 * n + 1) + i₁) v) k i₂ =
      if i₂ = i₁ then v else sliceGet n d k i₂ := by
  unfold sliceGet
  by_cases h : i₂ = i₁
  · subst h; simp
  · rw [if_neg h, Function.update_of_ne (by omega)]

private def copyReg (dst src : ℕ) : Stmt := .instr (.op .add dst src R_ZERO)
private def incReg (r : ℕ) : Stmt := .instr (.op .add r r R_ONE)
private def decReg (r : ℕ) : Stmt := .instr (.op .sub r r R_ONE)
private def setZero (r : ℕ) : Stmt := .instr (.const r 0)

private lemma execs_copyReg {dst src w : ℕ} {x : List ℕ} {g d : ℕ → ℕ}
    (hz : g R_ZERO = 0) (hs : g src < 2 ^ w) :
    Execs (compile (copyReg dst src)) w x g d (Function.update g dst (g src)) d 1 := by
  unfold copyReg
  have h := execs_add (dst := dst) (r₁ := src) (r₂ := R_ZERO) (w := w) (x := x) (g := g) (d := d) (by omega)
  simpa [hz] using h

private lemma execs_incReg {r w : ℕ} {x : List ℕ} {g d : ℕ → ℕ}
    (h1 : g R_ONE = 1) (hr : g r + 1 < 2 ^ w) :
    Execs (compile (incReg r)) w x g d (Function.update g r (g r + 1)) d 1 := by
  unfold incReg
  have h := execs_add (dst := r) (r₁ := r) (r₂ := R_ONE) (w := w) (x := x) (g := g) (d := d) (by omega)
  simpa [h1] using h

private lemma execs_decReg {r w : ℕ} {x : List ℕ} {g d : ℕ → ℕ}
    (h1 : g R_ONE = 1) (hge : 1 ≤ g r) (hlt : g r < 2 ^ w) :
    Execs (compile (decReg r)) w x g d (Function.update g r (g r - 1)) d 1 := by
  unfold decReg
  have h := execs_sub (dst := r) (r₁ := r) (r₂ := R_ONE) (w := w) (x := x) (g := g) (d := d) (by omega) hlt
  simpa [h1] using h

private lemma execs_setZero {r w : ℕ} {x : List ℕ} {g d : ℕ → ℕ} (hw : 0 < 2 ^ w) :
    Execs (compile (setZero r)) w x g d (Function.update g r 0) d 1 :=
  execs_const hw

/-! ### 3.2 Phase 0: Initialization (`stmtInit`) -/

private def stmtInit : Stmt :=
  seqList [
    .instr (.input R_N R_ZERO),
    .ifZero R_N .haltFalse .skip,
    .instr (.const R_ONE 1),
    .instr (.const R_TWO 2),
    .instr (.op .add R_N1 R_N R_ONE),
    .instr (.op .add 31 R_ZERO R_S),
    .instr (.op .add 32 31 R_S),
    .instr (.op .add 33 32 R_S),
    .instr (.op .add 34 33 R_S),
    .instr (.op .add 35 34 R_S),
    .instr (.op .add 36 35 R_S),
    .instr (.op .add 37 36 R_S),
    .instr (.op .add 38 37 R_S),
    .instr (.op .add 39 38 R_S),
    .instr (.op .add 40 39 R_S),
    .instr (.op .add 41 40 R_S),
    .instr (.op .add 42 41 R_S),
    .instr (.op .add 43 42 R_S),
    .instr (.op .add 44 43 R_S),
    .instr (.op .add 45 44 R_S)
  ]

private lemma stmtInit_zero {B : ℕ} (hB : 4 ≤ B) (a b : Fin 0 → Fin 0) :
    let w := B * Nat.clog 2 (2 * 0 + 3)
    ∃ t, t ≤ 5 ∧ HaltsF (compile stmtInit) w (encode a b)
      (init (2 * 0 + 1)).reg (init (2 * 0 + 1)).mem t := by
  intro w
  have hw : 20 * (2 * 0 + 1) + 50 < 2 ^ w := two_pow_w_bound B 0 hB
  let g₀ := (init 1).reg
  let d₀ := (init 1).mem
  have hg0z : g₀ R_ZERO = 0 := by simp [g₀, init]
  have h1 : Execs (compile (.instr (.input R_N R_ZERO))) w (encode a b) g₀ d₀
      (Function.update g₀ R_N 0) d₀ 1 := by
    have h := execs_input (dst := R_N) (rAddr := R_ZERO) (w := w) (x := encode a b) (g := g₀) (d := d₀)
      (by rw [hg0z, encode_getD_zero]; omega)
    rw [hg0z, encode_getD_zero] at h; exact h
  have h2 : HaltsF (compile (.ifZero R_N .haltFalse .skip)) w (encode a b)
      (Function.update g₀ R_N 0) d₀ (1 + 0) :=
    haltsF_ifZero_true (by simp) (haltsF_haltFalse w (encode a b) _ _)
  refine ⟨1 + (1 + 0), by omega, ?_⟩
  unfold stmtInit seqList
  exact haltsF_seq_right h1 (haltsF_seq_left h2)

private lemma stmtInit_pos {B n : ℕ} (hB : 4 ≤ B) (hn : 0 < n) (a b : Fin n → Fin n) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g d t, t ≤ 30 ∧
      Execs (compile stmtInit) w (encode a b) (init (2 * n + 1)).reg (init (2 * n + 1)).mem g d t ∧
      BaseRegs n g ∧ (∀ addr, d addr = 0) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let g₀ := (init (2 * n + 1)).reg
  let d₀ := (init (2 * n + 1)).mem
  have hstep : ∀ {s₁ s₂ : Stmt} {ga gb gc d : ℕ → ℕ} {t₁ t₂ : ℕ},
      Execs (compile s₁) w (encode a b) ga d gb d t₁ →
      Execs (compile s₂) w (encode a b) gb d gc d t₂ →
      Execs (compile (.seq s₁ s₂)) w (encode a b) ga d gc d (t₁ + t₂) :=
    fun h₁ h₂ => execs_seq h₁ h₂
  have h0_S : g₀ R_S = 2 * n + 1 := by simp [g₀, init]
  have h0_Z : g₀ R_ZERO = 0 := by simp [g₀, init]
  have e1 : Execs (compile (.instr (.input R_N R_ZERO))) w (encode a b) g₀ d₀
      (Function.update g₀ R_N n) d₀ 1 := by
    have h := execs_input (dst := R_N) (rAddr := R_ZERO) (w := w) (x := encode a b) (g := g₀) (d := d₀)
      (by rw [h0_Z, encode_getD_zero]; omega)
    rw [h0_Z, encode_getD_zero] at h; exact h
  set g1 := Function.update g₀ R_N n
  have e2 : Execs (compile (.ifZero R_N .haltFalse .skip)) w (encode a b) g1 d₀ g1 d₀ (1 + 0 + 1) :=
    execs_ifZero_false (by simp [g1]; omega) (by simp [g1, h0_Z]) (execs_skip _ _ _ _)
  have e3 : Execs (compile (.instr (.const R_ONE 1))) w (encode a b) g1 d₀ (Function.update g1 R_ONE 1) d₀ 1 :=
    execs_const (by omega)
  set g3 := Function.update g1 R_ONE 1
  have e4 : Execs (compile (.instr (.const R_TWO 2))) w (encode a b) g3 d₀ (Function.update g3 R_TWO 2) d₀ 1 :=
    execs_const (by omega)
  set g4 := Function.update g3 R_TWO 2
  have e5 : Execs (compile (.instr (.op .add R_N1 R_N R_ONE))) w (encode a b) g4 d₀
      (Function.update g4 R_N1 (n + 1)) d₀ 1 := by
    have h := execs_add (dst := R_N1) (r₁ := R_N) (r₂ := R_ONE) (w := w) (x := encode a b) (g := g4) (d := d₀)
      (by simp [g4, g3, g1]; omega)
    simpa [g4, g3, g1] using h
  set g5 := Function.update g4 R_N1 (n + 1)
  have h5_S : g5 R_S = 2 * n + 1 := by simp [g5, g4, g3, g1, h0_S]
  have h5_Z : g5 R_ZERO = 0 := by simp [g5, g4, g3, g1, h0_Z]
  have hbaseStep : ∀ (rPrev rCur k : ℕ) (g : ℕ → ℕ),
      g R_S = 2 * n + 1 → g rPrev = k * (2 * n + 1) → k ≤ 15 →
      Execs (compile (.instr (.op .add rCur rPrev R_S))) w (encode a b) g d₀
        (Function.update g rCur ((k + 1) * (2 * n + 1))) d₀ 1 := by
    intro rPrev rCur k g hS hP hk
    have h := execs_add (dst := rCur) (r₁ := rPrev) (r₂ := R_S) (w := w) (x := encode a b) (g := g) (d := d₀)
      (by rw [hP, hS]; nlinarith)
    rw [hP, hS, show k * (2 * n + 1) + (2 * n + 1) = (k + 1) * (2 * n + 1) by ring] at h
    exact h
  have b1 := hbaseStep R_ZERO 31 0 g5 h5_S (by simp [h5_Z]) (by omega)
  set g31 := Function.update g5 31 (1 * (2 * n + 1))
  have b2 := hbaseStep 31 32 1 g31 (by simp [g31, h5_S]) (by simp [g31]) (by omega)
  set g32 := Function.update g31 32 (2 * (2 * n + 1))
  have b3 := hbaseStep 32 33 2 g32 (by simp [g32, g31, h5_S]) (by simp [g32]) (by omega)
  set g33 := Function.update g32 33 (3 * (2 * n + 1))
  have b4 := hbaseStep 33 34 3 g33 (by simp [g33, g32, g31, h5_S]) (by simp [g33]) (by omega)
  set g34 := Function.update g33 34 (4 * (2 * n + 1))
  have b5 := hbaseStep 34 35 4 g34 (by simp [g34, g33, g32, g31, h5_S]) (by simp [g34]) (by omega)
  set g35 := Function.update g34 35 (5 * (2 * n + 1))
  have b6 := hbaseStep 35 36 5 g35 (by simp [g35, g34, g33, g32, g31, h5_S]) (by simp [g35]) (by omega)
  set g36 := Function.update g35 36 (6 * (2 * n + 1))
  have b7 := hbaseStep 36 37 6 g36 (by simp [g36, g35, g34, g33, g32, g31, h5_S]) (by simp [g36]) (by omega)
  set g37 := Function.update g36 37 (7 * (2 * n + 1))
  have b8 := hbaseStep 37 38 7 g37 (by simp [g37, g36, g35, g34, g33, g32, g31, h5_S]) (by simp [g37]) (by omega)
  set g38 := Function.update g37 38 (8 * (2 * n + 1))
  have b9 := hbaseStep 38 39 8 g38 (by simp [g38, g37, g36, g35, g34, g33, g32, g31, h5_S]) (by simp [g38]) (by omega)
  set g39 := Function.update g38 39 (9 * (2 * n + 1))
  have b10 := hbaseStep 39 40 9 g39 (by simp [g39, g38, g37, g36, g35, g34, g33, g32, g31, h5_S]) (by simp [g39]) (by omega)
  set g40 := Function.update g39 40 (10 * (2 * n + 1))
  have b11 := hbaseStep 40 41 10 g40 (by simp [g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, h5_S]) (by simp [g40]) (by omega)
  set g41 := Function.update g40 41 (11 * (2 * n + 1))
  have b12 := hbaseStep 41 42 11 g41 (by simp [g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, h5_S]) (by simp [g41]) (by omega)
  set g42 := Function.update g41 42 (12 * (2 * n + 1))
  have b13 := hbaseStep 42 43 12 g42 (by simp [g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, h5_S]) (by simp [g42]) (by omega)
  set g43 := Function.update g42 43 (13 * (2 * n + 1))
  have b14 := hbaseStep 43 44 13 g43 (by simp [g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, h5_S]) (by simp [g43]) (by omega)
  set g44 := Function.update g43 44 (14 * (2 * n + 1))
  have b15 := hbaseStep 44 45 14 g44 (by simp [g44, g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, h5_S]) (by simp [g44]) (by omega)
  set g45 := Function.update g44 45 (15 * (2 * n + 1))
  have hAll := hstep e1 (hstep e2 (hstep e3 (hstep e4 (hstep e5
    (hstep b1 (hstep b2 (hstep b3 (hstep b4 (hstep b5
      (hstep b6 (hstep b7 (hstep b8 (hstep b9 (hstep b10
        (hstep b11 (hstep b12 (hstep b13 (hstep b14 b15))))))))))))))))))
  refine ⟨g45, d₀, _, by omega, hAll, ?_, fun _ => rfl⟩
  refine ⟨by simp [g45, g44, g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, h5_S],
    by simp [g45, g44, g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, g5, g4, g3, g1],
    by simp [g45, g44, g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, g5, g4, g3],
    by simp [g45, g44, g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, g5, g4],
    by simp [g45, g44, g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, h5_Z],
    by simp [g45, g44, g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31, g5],
    fun k hk1 hk2 => ?_⟩
  interval_cases k <;> simp [g45, g44, g43, g42, g41, g40, g39, g38, g37, g36, g35, g34, g33, g32, g31]

/-! ### 3.3 Phase 1: Build Reversed Graph Linked Lists (`stmtBuildRev`) -/

private def stmtAddRevEdge : Stmt :=
  seqList [
    incReg R_E,
    storeArr RB_TO R_E R_U,
    loadArr R_T1 RB_HEAD R_V,
    storeArr RB_NEXT R_E R_T1,
    storeArr RB_HEAD R_V R_E
  ]

private def stmtBuildRev : Stmt :=
  seqList [
    setZero R_U,
    setZero R_E,
    .whileLt R_U R_N (seqList [
      readA R_V R_U,
      stmtAddRevEdge,
      readB R_V R_U,
      stmtAddRevEdge,
      incReg R_U
    ])
  ]

private def edgeTargets {n : ℕ} (a b : Fin n → Fin n) (e : ℕ) (v : Fin n) : Prop :=
  ∃ u : Fin n, (e = 2 * u.val + 1 ∧ a u = v) ∨ (e = 2 * u.val + 2 ∧ b u = v)

private def chainMem (n : ℕ) (d : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | e + 1, x =>
      decide (x = e + 1) ||
        if sliceGet n d 3 (e + 1) < e + 1 then chainMem n d (sliceGet n d 3 (e + 1)) x else false
termination_by e => e

private def ChainSet (n : ℕ) (d : ℕ → ℕ) (e x : ℕ) : Prop :=
  chainMem n d e x = true

private def chainLen (n : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 =>
      if sliceGet n d 3 (e + 1) < e + 1 then 1 + chainLen n d (sliceGet n d 3 (e + 1)) else 1
termination_by e => e

private lemma chainSet_of_lt {n e x : ℕ} {d : ℕ → ℕ} (he : 0 < e) (hnext : sliceGet n d 3 e < e) :
    ChainSet n d e x ↔ x = e ∨ ChainSet n d (sliceGet n d 3 e) x := by
  cases e with
  | zero => omega
  | succ k =>
    unfold ChainSet
    rw [chainMem]
    simp [hnext]

private lemma chainLen_of_lt {n e : ℕ} {d : ℕ → ℕ} (he : 0 < e) (hnext : sliceGet n d 3 e < e) :
    chainLen n d e = 1 + chainLen n d (sliceGet n d 3 e) := by
  cases e with
  | zero => omega
  | succ k =>
    rw [chainLen]
    simp [hnext]

private lemma chainSet_eq_of_next_eq {n e : ℕ} {d₁ d₂ : ℕ → ℕ}
    (hnext : ∀ k, 1 ≤ k → k ≤ e → sliceGet n d₁ 3 k = sliceGet n d₂ 3 k) :
    (∀ x, ChainSet n d₁ e x ↔ ChainSet n d₂ e x) ∧ chainLen n d₁ e = chainLen n d₂ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [ChainSet, chainMem, chainLen]
    | succ k =>
      have hkeq := hnext (k + 1) (by omega) (le_refl _)
      rw [chainLen, chainLen, hkeq]
      by_cases hlt : sliceGet n d₂ 3 (k + 1) < k + 1
      · obtain ⟨hc, hl⟩ := ih (sliceGet n d₂ 3 (k + 1)) hlt (fun m hm1 hm2 => hnext m hm1 (by omega))
        refine ⟨fun x => ?_, by simp [hlt, hl]⟩
        unfold ChainSet
        rw [chainMem, chainMem, hkeq]
        simp only [hlt, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        exact or_congr_right (hc x)
      · refine ⟨fun x => ?_, by simp [hlt]⟩
        unfold ChainSet
        rw [chainMem, chainMem, hkeq]
        simp [hlt]

private def RevGraphPrefix {n : ℕ} (a b : Fin n → Fin n) (d : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ v : Fin n, sliceGet n d 1 v.val ≤ 2 * m) ∧
  (∀ e, 1 ≤ e → e ≤ 2 * m →
    sliceGet n d 2 e < n ∧ sliceGet n d 3 e < e ∧
    (∃ u : Fin n, (e = 2 * u.val + 1 ∨ e = 2 * u.val + 2) ∧ sliceGet n d 2 e = u.val)) ∧
  (∀ (v : Fin n) (e : ℕ), ChainSet n d (sliceGet n d 1 v.val) e ↔
    (1 ≤ e ∧ e ≤ 2 * m ∧ edgeTargets a b e v))

private lemma revGraphPrefix_addEdge {n : ℕ} {d : ℕ → ℕ}
    {eNew uVal : ℕ} {vTgt : Fin n}
    (hhead : ∀ v : Fin n, sliceGet n d 1 v.val < eNew)
    (hePos : 1 ≤ eNew) (heLt : eNew < 2 * n + 1) :
    let d1 := Function.update d (2 * (2 * n + 1) + eNew) uVal
    let d2 := Function.update d1 (3 * (2 * n + 1) + eNew) (sliceGet n d 1 vTgt.val)
    let d3 := Function.update d2 (1 * (2 * n + 1) + vTgt.val) eNew
    (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → ∀ i < 2 * n + 1, sliceGet n d3 k i = sliceGet n d k i) ∧
    (∀ v : Fin n, sliceGet n d3 1 v.val = if v = vTgt then eNew else sliceGet n d 1 v.val) ∧
    (∀ e, 1 ≤ e → e ≤ eNew → sliceGet n d3 2 e = if e = eNew then uVal else sliceGet n d 2 e) ∧
    (∀ e, 1 ≤ e → e ≤ eNew → sliceGet n d3 3 e = if e = eNew then sliceGet n d 1 vTgt.val else sliceGet n d 3 e) ∧
    (∀ (v : Fin n) (e : ℕ), ChainSet n d3 (sliceGet n d3 1 v.val) e ↔
      (v = vTgt ∧ e = eNew) ∨ ChainSet n d (sliceGet n d 1 v.val) e) := by
  intro d1 d2 d3
  have hvLt : vTgt.val < 2 * n + 1 := by omega
  have hS3 : ∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → ∀ i < 2 * n + 1, sliceGet n d3 k i = sliceGet n d k i := by
    intro k hk1 hk2 hk3 i hi
    rw [sliceGet_update_ne (by omega) hvLt hi, sliceGet_update_ne (by omega) heLt hi,
      sliceGet_update_ne (by omega) heLt hi]
  have hH3 : ∀ v : Fin n, sliceGet n d3 1 v.val = if v = vTgt then eNew else sliceGet n d 1 v.val := by
    intro v
    have hvL : v.val < 2 * n + 1 := by omega
    rw [sliceGet_update_eq, sliceGet_update_ne (by omega) heLt hvL,
      sliceGet_update_ne (by omega) heLt hvL]
    by_cases hv : v = vTgt
    · subst hv; simp
    · rw [if_neg (fun h => hv (Fin.ext h)), if_neg hv]
  have hT3 : ∀ e, 1 ≤ e → e ≤ eNew → sliceGet n d3 2 e = if e = eNew then uVal else sliceGet n d 2 e := by
    intro e _ he
    rw [sliceGet_update_ne (by omega) hvLt (by omega), sliceGet_update_ne (by omega) heLt (by omega),
      sliceGet_update_eq]
  have hN3 : ∀ e, 1 ≤ e → e ≤ eNew → sliceGet n d3 3 e = if e = eNew then sliceGet n d 1 vTgt.val else sliceGet n d 3 e := by
    intro e _ he
    rw [sliceGet_update_ne (by omega) hvLt (by omega), sliceGet_update_eq,
      sliceGet_update_ne (by omega) heLt (by omega)]
  refine ⟨hS3, hH3, hT3, hN3, fun v e => ?_⟩
  have hnext_old : ∀ k, 1 ≤ k → k ≤ sliceGet n d 1 v.val → sliceGet n d3 3 k = sliceGet n d 3 k := by
    intro k hk1 hk2
    have hlt : k < eNew := lt_of_le_of_lt hk2 (hhead v)
    rw [hN3 k hk1 (by omega), if_neg (by omega)]
  have hcs_old := (chainSet_eq_of_next_eq hnext_old).1
  rw [hH3 v]
  by_cases hv : v = vTgt
  · subst hv
    rw [if_pos rfl]
    have hne : sliceGet n d3 3 eNew = sliceGet n d 1 v.val := by
      rw [hN3 eNew hePos (le_refl _), if_pos rfl]
    rw [chainSet_of_lt (by omega) (by rw [hne]; exact hhead v), hne, hcs_old e]
    simp
  · rw [if_neg hv, hcs_old e]
    simp [hv]

private lemma chainLen_sum_le {n : ℕ} (a b : Fin n → Fin n) (d : ℕ → ℕ)
    (hRG : RevGraphPrefix a b d n) :
    (∑ v : Fin n, chainLen n d (sliceGet n d 1 v.val)) ≤ 2 * n := by
  have hcard : ∀ e, e ≤ 2 * n →
      (∀ k, 1 ≤ k → k ≤ e → sliceGet n d 3 k < k) →
      chainLen n d e = ((Finset.Icc 1 (2 * n)).filter fun x => chainMem n d e x = true).card := by
    intro e
    induction e using Nat.strong_induction_on with
    | h e ih =>
      intro he hlt
      cases e with
      | zero =>
        simp only [chainLen]
        symm
        apply Finset.card_eq_zero.mpr
        ext x; simp [chainMem]
      | succ k =>
        have hklt := hlt (k + 1) (by omega) (le_refl _)
        rw [chainLen_of_lt (by omega) hklt]
        have hih := ih (sliceGet n d 3 (k + 1)) hklt (by omega) (fun m hm1 hm2 => hlt m hm1 (by omega))
        rw [hih]
        have hnot : k + 1 ∉ (Finset.Icc 1 (2 * n)).filter (fun x => chainMem n d (sliceGet n d 3 (k + 1)) x = true) := by
          intro hm
          have hc : ChainSet n d (sliceGet n d 3 (k + 1)) (k + 1) := (Finset.mem_filter.mp hm).2
          have hle_chain : ∀ c x, (∀ m, 1 ≤ m → m ≤ c → sliceGet n d 3 m < m) → ChainSet n d c x → x ≤ c := by
            intro c
            induction c using Nat.strong_induction_on with
            | h c ihc =>
              intro x hlm hcx
              cases c with
              | zero => simp [ChainSet, chainMem] at hcx
              | succ c' =>
                have h1 := hlm (c' + 1) (by omega) (le_refl _)
                rw [chainSet_of_lt (by omega) h1] at hcx
                rcases hcx with rfl | hrest
                · exact le_refl _
                · have := ihc _ h1 x (fun m hm1 hm2 => hlm m hm1 (by omega)) hrest
                  omega
          have hle := hle_chain _ _ (fun m hm1 hm2 => hlt m hm1 (by omega)) hc
          omega
        have hset : (Finset.Icc 1 (2 * n)).filter (fun x => chainMem n d (k + 1) x = true) =
            insert (k + 1) ((Finset.Icc 1 (2 * n)).filter (fun x => chainMem n d (sliceGet n d 3 (k + 1)) x = true)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
          have hcs := chainSet_of_lt (n := n) (d := d) (e := k + 1) (x := x) (by omega) hklt
          unfold ChainSet at hcs
          rw [hcs]
          constructor
          · rintro ⟨⟨hx1, hx2⟩, rfl | hrest⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hx1, hx2⟩, hrest⟩
          · rintro (rfl | ⟨⟨hx1, hx2⟩, hrest⟩)
            · exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
            · exact ⟨⟨hx1, hx2⟩, Or.inr hrest⟩
        rw [hset, Finset.card_insert_of_notMem hnot, add_comm]
  have hnext : ∀ k, 1 ≤ k → k ≤ 2 * n → sliceGet n d 3 k < k := fun k hk1 hk2 => (hRG.2.1 k hk1 hk2).2.1
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun v => (Finset.Icc 1 (2 * n)).filter fun x => chainMem n d (sliceGet n d 1 v.val) x = true) := by
    intro v1 _ v2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := ((hRG.2.2 v1 x).mp (Finset.mem_filter.mp hx1).2).2.2
    have h2 := ((hRG.2.2 v2 x).mp (Finset.mem_filter.mp hx2).2).2.2
    rcases h1 with ⟨u1, ⟨he1, ha1⟩ | ⟨he1, hb1⟩⟩ <;> rcases h2 with ⟨u2, ⟨he2, ha2⟩ | ⟨he2, hb2⟩⟩
    · have : u1 = u2 := Fin.ext (by omega); subst this; exact hne (ha1.symm.trans ha2)
    · omega
    · omega
    · have : u1 = u2 := Fin.ext (by omega); subst this; exact hne (hb1.symm.trans hb2)
  calc ∑ v : Fin n, chainLen n d (sliceGet n d 1 v.val)
      = ∑ v : Fin n, ((Finset.Icc 1 (2 * n)).filter fun x => chainMem n d (sliceGet n d 1 v.val) x = true).card := by
          apply Finset.sum_congr rfl
          intro v _
          exact hcard _ (hRG.1 v) (fun k hk1 hk2 => hnext k hk1 (le_trans hk2 (hRG.1 v)))
    _ = (Finset.univ.biUnion fun v : Fin n =>
          (Finset.Icc 1 (2 * n)).filter fun x => chainMem n d (sliceGet n d 1 v.val) x = true).card :=
          (Finset.card_biUnion (fun v1 hv1 v2 hv2 hne => hdisj hv1 hv2 hne)).symm
    _ ≤ (Finset.Icc 1 (2 * n)).card := by
          apply Finset.card_le_card
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨v, _, hvx⟩
          exact (Finset.mem_filter.mp hvx).1
    _ = 2 * n := by simp

private lemma stmtBuildRev_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀) (hd₀ : ∀ addr, d₀ addr = 0) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 30 * n + 10 ∧
      Execs (compile stmtBuildRev) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧ RevGraphPrefix a b d₁ n ∧
      (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = 0) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have s1 := execs_setZero (r := R_U) (w := w) (x := x) (g := g₀) (d := d₀) (by omega)
  set ga := Function.update g₀ R_U 0
  have s2 := execs_setZero (r := R_E) (w := w) (x := x) (g := ga) (d := d₀) (by omega)
  set gb := Function.update ga R_E 0
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    BaseRegs n g ∧ g R_U ≤ n ∧ g R_E = 2 * g R_U ∧
    RevGraphPrefix a b d (g R_U) ∧
    (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → ∀ i < 2 * n + 1, sliceGet n d k i = 0)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g _ => 30 * (n - g R_U)
  have hInv0 : Inv gb d₀ := by
    refine ⟨baseRegs_update (baseRegs_update hb₀ (by decide)) (by decide),
      by simp [gb, ga], by simp [gb, ga], ?_, fun _ _ _ _ _ _ => hd₀ _⟩
    simp only [gb, ga, Function.update_of_ne (show R_U ≠ R_E by decide), Function.update_self]
    refine ⟨fun _ => by simp [sliceGet, hd₀], fun _ h1 h2 => by omega, fun v e => ?_⟩
    simp [sliceGet, hd₀, ChainSet, chainMem]; omega
  have hLoop := execs_whileLt R_U R_N
    (seqList [readA R_V R_U, stmtAddRevEdge, readB R_V R_U, stmtAddRevEdge, incReg R_U])
    w x Inv Φ (fun g _ h => h.1.2.2.2.2.1) ?_ gb d₀ hInv0
  · obtain ⟨g₁, d₁, tL, hExecL, hInv1, hge1, htL⟩ := hLoop
    have hu_eq : g₁ R_U = n := by have := hInv1.1.2.1; have := hInv1.2.1; omega
    refine ⟨g₁, d₁, 1 + (1 + tL), ?_, execs_seq s1 (execs_seq s2 hExecL), hInv1.1,
      hu_eq ▸ hInv1.2.2.2.1, hInv1.2.2.2.2⟩
    have : Φ gb d₀ = 30 * n := by simp [Φ, gb, ga]
    omega
  · intro g d ⟨hb, hu_le, he_eq, hRG, hRest⟩ hlt
    have hu_lt : g R_U < n := by rw [hb.2.1] at hlt; exact hlt
    set u : Fin n := ⟨g R_U, hu_lt⟩
    have huval : u.val = g R_U := rfl
    have hIns : ∀ (gI dI : ℕ → ℕ) (vTgt : Fin n) (ePrev : ℕ),
        BaseRegs n gI → gI R_U = u.val → gI R_E = ePrev → gI R_V = vTgt.val → ePrev < 2 * n →
        ∃ gOut,
          Execs (compile stmtAddRevEdge) w x gI dI gOut
            (Function.update
              (Function.update
                (Function.update dI (2 * (2 * n + 1) + (ePrev + 1)) u.val)
                (3 * (2 * n + 1) + (ePrev + 1)) (sliceGet n dI 1 vTgt.val))
              (1 * (2 * n + 1) + vTgt.val) (ePrev + 1))
            9 ∧
          BaseRegs n gOut ∧ gOut R_U = u.val ∧ gOut R_E = ePrev + 1 := by
      intro gI dI vTgt ePrev hbI hU hE hV heLt
      have hb1 : gI RB_HEAD = 1 * (2 * n + 1) := hbI.2.2.2.2.2.2 1 (by omega) (by omega)
      have hb2 : gI RB_TO = 2 * (2 * n + 1) := hbI.2.2.2.2.2.2 2 (by omega) (by omega)
      have hb3 : gI RB_NEXT = 3 * (2 * n + 1) := hbI.2.2.2.2.2.2 3 (by omega) (by omega)
      have t1 := execs_incReg (r := R_E) (w := w) (x := x) (g := gI) (d := dI) hbI.2.2.1 (by omega)
      rw [hE] at t1
      set g1 := Function.update gI R_E (ePrev + 1)
      have t2 := execs_storeArr (rBase := RB_TO) (rIdx := R_E) (rVal := R_U) (w := w) (x := x) (g := g1) (d := dI)
        (by decide) (by simp [g1, hb2]; omega)
      simp only [g1, Function.update_of_ne (show RB_TO ≠ R_E by decide), Function.update_self,
        Function.update_of_ne (show R_U ≠ R_E by decide), hb2, hU] at t2
      set g2 := Function.update g1 R_ADDR (2 * (2 * n + 1) + (ePrev + 1))
      set d1 := Function.update dI (2 * (2 * n + 1) + (ePrev + 1)) u.val
      have t3 := execs_loadArr (dst := R_T1) (rBase := RB_HEAD) (rIdx := R_V) (w := w) (x := x) (g := g2) (d := d1)
        (by simp [g2, g1, hb1, hV]; omega)
      have hhd_eq : d1 (1 * (2 * n + 1) + vTgt.val) = sliceGet n dI 1 vTgt.val :=
        sliceGet_update_ne (by omega) (by omega) (by omega)
      simp only [g2, g1, Function.update_of_ne (show RB_HEAD ≠ R_ADDR by decide),
        Function.update_of_ne (show RB_HEAD ≠ R_E by decide),
        Function.update_of_ne (show R_V ≠ R_ADDR by decide),
        Function.update_of_ne (show R_V ≠ R_E by decide), hb1, hV, hhd_eq] at t3
      set g3 := Function.update (Function.update g2 R_ADDR (1 * (2 * n + 1) + vTgt.val)) R_T1 (sliceGet n dI 1 vTgt.val)
      have t4 := execs_storeArr (rBase := RB_NEXT) (rIdx := R_E) (rVal := R_T1) (w := w) (x := x) (g := g3) (d := d1)
        (by decide) (by simp [g3, g2, g1, hb3]; omega)
      simp only [g3, g2, g1, Function.update_of_ne (show RB_NEXT ≠ R_T1 by decide),
        Function.update_of_ne (show RB_NEXT ≠ R_ADDR by decide),
        Function.update_of_ne (show RB_NEXT ≠ R_E by decide),
        Function.update_of_ne (show R_E ≠ R_T1 by decide),
        Function.update_of_ne (show R_E ≠ R_ADDR by decide), Function.update_self, hb3] at t4
      set g4 := Function.update g3 R_ADDR (3 * (2 * n + 1) + (ePrev + 1))
      set d2 := Function.update d1 (3 * (2 * n + 1) + (ePrev + 1)) (sliceGet n dI 1 vTgt.val)
      have t5 := execs_storeArr (rBase := RB_HEAD) (rIdx := R_V) (rVal := R_E) (w := w) (x := x) (g := g4) (d := d2)
        (by decide) (by simp [g4, g3, g2, g1, hb1, hV]; omega)
      simp only [g4, g3, g2, g1, Function.update_of_ne (show RB_HEAD ≠ R_ADDR by decide),
        Function.update_of_ne (show RB_HEAD ≠ R_T1 by decide),
        Function.update_of_ne (show RB_HEAD ≠ R_E by decide),
        Function.update_of_ne (show R_V ≠ R_ADDR by decide),
        Function.update_of_ne (show R_V ≠ R_T1 by decide),
        Function.update_of_ne (show R_V ≠ R_E by decide),
        Function.update_of_ne (show R_E ≠ R_ADDR by decide),
        Function.update_of_ne (show R_E ≠ R_T1 by decide), Function.update_self, hb1, hV] at t5
      refine ⟨Function.update g4 R_ADDR (1 * (2 * n + 1) + vTgt.val), ?_, ?_, ?_, ?_⟩
      · unfold stmtAddRevEdge seqList
        exact execs_seq t1 (execs_seq t2 (execs_seq t3 (execs_seq t4 t5)))
      · exact baseRegs_update (baseRegs_update (baseRegs_update (baseRegs_update
          (baseRegs_update (baseRegs_update hbI (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
      · simp [g4, g3, g2, g1, hU]
      · simp [g4, g3, g2, g1]
    -- Edge 1: a(u) -> u at e = 2u + 1
    have rA := execs_readA (dst := R_V) (rV := R_U) (w := w) (a := a) (b := b) (g := g) (d := d)
      hb.2.2.1 hu_lt hw
    set gA := Function.update (Function.update g R_ADDR (1 + g R_U)) R_V (a u).val
    have hbA : BaseRegs n gA := baseRegs_update (baseRegs_update hb (by decide)) (by decide)
    obtain ⟨g1, iA, hb1, h1_u, h1_e⟩ := hIns gA d (a u) (2 * u.val) hbA (by simp [gA, u]) (by simp [gA, he_eq, u])
      (by simp [gA]) (by omega)
    set d1 := Function.update
      (Function.update (Function.update d (2 * (2 * n + 1) + (2 * u.val + 1)) u.val)
        (3 * (2 * n + 1) + (2 * u.val + 1)) (sliceGet n d 1 (a u).val))
      (1 * (2 * n + 1) + (a u).val) (2 * u.val + 1)
    have h1_prop := revGraphPrefix_addEdge (d := d) (eNew := 2 * u.val + 1)
      (uVal := u.val) (vTgt := a u) (fun v => by have := hRG.1 v; omega) (by omega) (by omega)
    obtain ⟨h1_rest, h1_hd, h1_to, h1_nx, h1_cs⟩ := h1_prop
    -- Edge 2: b(u) -> u at e = 2u + 2
    have rB := execs_readB (dst := R_V) (rV := R_U) (w := w) (a := a) (b := b) (g := g1) (d := d1)
      hb1.2.2.2.2.2.1 (by rw [h1_u]; exact u.isLt) hw
    have rB' : Execs (compile (readB R_V R_U)) w x g1 d1
        (Function.update (Function.update g1 R_ADDR (n + 1 + g1 R_U)) R_V (b u).val) d1 2 := by
      have hfeq : (⟨g1 R_U, by rw [h1_u]; exact u.isLt⟩ : Fin n) = u := Fin.ext h1_u
      simpa [hfeq] using rB
    set gB := Function.update (Function.update g1 R_ADDR (n + 1 + g1 R_U)) R_V (b u).val
    have hB_u : gB R_U = u.val := by simp [gB, h1_u]
    have hB_e : gB R_E = 2 * u.val + 1 := by simp [gB, h1_e]
    have hB_v : gB R_V = (b u).val := by simp [gB]
    have hbB : BaseRegs n gB := baseRegs_update (baseRegs_update hb1 (by decide)) (by decide)
    obtain ⟨g2, iB, hb2, h2_u, h2_e⟩ := hIns gB d1 (b u) (2 * u.val + 1) hbB hB_u hB_e hB_v (by omega)
    set d2 := Function.update
      (Function.update (Function.update d1 (2 * (2 * n + 1) + (2 * u.val + 1 + 1)) u.val)
        (3 * (2 * n + 1) + (2 * u.val + 1 + 1)) (sliceGet n d1 1 (b u).val))
      (1 * (2 * n + 1) + (b u).val) (2 * u.val + 1 + 1)
    have h2_prop := revGraphPrefix_addEdge (d := d1) (eNew := 2 * u.val + 2)
      (uVal := u.val) (vTgt := b u)
      (fun v => by rw [h1_hd v]; split_ifs <;> have := hRG.1 v <;> omega) (by omega) (by omega)
    obtain ⟨h2_rest, h2_hd, h2_to, h2_nx, h2_cs⟩ := h2_prop
    -- Increment u
    have incU := execs_incReg (r := R_U) (w := w) (x := x) (g := g2) (d := d2)
      hb2.2.2.1 (by rw [h2_u]; omega)
    set g3 := Function.update g2 R_U (g2 R_U + 1)
    have hg3_u : g3 R_U = u.val + 1 := by simp [g3, h2_u]
    have hg3_e : g3 R_E = 2 * (u.val + 1) := by simp [g3, h2_e]; omega
    have hBody : Execs (compile (seqList [readA R_V R_U, stmtAddRevEdge, readB R_V R_U,
        stmtAddRevEdge, incReg R_U])) w x g d g3 d2 23 :=
      execs_seq rA (execs_seq iA (execs_seq rB' (execs_seq iB incU)))
    refine ⟨g3, d2, 23, hBody, ⟨baseRegs_update hb2 (by decide), by omega, by omega, ?_, ?_⟩, ?_⟩
    · rw [hg3_u]
      refine ⟨fun v => by rw [h2_hd v]; split_ifs <;> (try omega); rw [h1_hd v]; split_ifs <;> have := hRG.1 v <;> omega,
        fun e he1 he2 => ?_, fun v e => ?_⟩
      · rw [h2_to e he1 he2, h2_nx e he1 he2]
        by_cases heB : e = 2 * u.val + 2
        · rw [if_pos heB, if_pos heB]
          refine ⟨u.isLt, ?_, ⟨u, Or.inr heB, rfl⟩⟩
          rw [h1_hd (b u)]; split_ifs <;> have := hRG.1 (b u) <;> omega
        · rw [if_neg heB, if_neg heB, h1_to e he1 (by omega), h1_nx e he1 (by omega)]
          by_cases heA : e = 2 * u.val + 1
          · rw [if_pos heA, if_pos heA]
            exact ⟨u.isLt, by have := hRG.1 (a u); omega, ⟨u, Or.inl heA, rfl⟩⟩
          · rw [if_neg heA, if_neg heA]
            exact hRG.2.1 e he1 (by omega)
      · rw [h2_cs v e, h1_cs v e, hRG.2.2 v e]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨by omega, by omega, ⟨u, Or.inr ⟨rfl, rfl⟩⟩⟩
          · exact ⟨by omega, by omega, ⟨u, Or.inl ⟨rfl, rfl⟩⟩⟩
          · exact ⟨h1, by omega, h3⟩
        · rintro ⟨h1, h2, ⟨u', ⟨he', ha'⟩ | ⟨he', hb'⟩⟩⟩
          · by_cases hu' : u'.val = u.val
            · have : u' = u := Fin.ext hu'; subst this
              right; left; exact ⟨ha'.symm, he'⟩
            · right; right; exact ⟨h1, by omega, ⟨u', Or.inl ⟨he', ha'⟩⟩⟩
          · by_cases hu' : u'.val = u.val
            · have : u' = u := Fin.ext hu'; subst this
              left; exact ⟨hb'.symm, he'⟩
            · right; right; exact ⟨h1, by omega, ⟨u', Or.inr ⟨he', hb'⟩⟩⟩
    · intro k hk1 hk2 hk3 i hi
      rw [h2_rest k hk1 hk2 hk3 i hi, h1_rest k hk1 hk2 hk3 i hi, hRest k hk1 hk2 hk3 i hi]
    · simp only [Φ, hg3_u, u]; omega

/-! ### 3.4 Shared Reversed-BFS Subprogram (`stmtRevBFS`), Phase 2 (`stmtMotherBFS`), Phase 3 (`stmtCheckReach`) -/

private def stmtRevBFS (rBaseVis rBaseQ : ℕ) : Stmt :=
  .whileLt R_QHEAD R_QTAIL (seqList [
    loadArr R_V rBaseQ R_QHEAD,
    incReg R_QHEAD,
    loadArr R_E RB_HEAD R_V,
    .whileNz R_E (seqList [
      loadArr R_U RB_TO R_E,
      loadArr R_T1 rBaseVis R_U,
      .ifZero R_T1 (seqList [
        storeArr rBaseVis R_U R_ONE,
        storeArr rBaseQ R_QTAIL R_U,
        incReg R_QTAIL
      ]) .skip,
      loadArr R_E RB_NEXT R_E
    ])
  ])

private def poppedSet {n : ℕ} (d : ℕ → ℕ) (kQ qHead : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => ∃ i < qHead, sliceGet n d kQ i = v.val

private def remEdges {n : ℕ} (d : ℕ → ℕ) (kQ qHead : ℕ) : ℕ :=
  ∑ v ∈ Finset.univ \ poppedSet (n := n) d kQ qHead, chainLen n d (sliceGet n d 1 v.val)

private lemma remEdges_le {n : ℕ} {a b : Fin n → Fin n} {d : ℕ → ℕ}
    (hRG : RevGraphPrefix a b d n) (kQ qHead : ℕ) :
    remEdges (n := n) d kQ qHead ≤ 2 * n := by
  unfold remEdges
  exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (chainLen_sum_le a b d hRG)

private def RevBFSInv {n : ℕ} (a b : Fin n → Fin n) (kVis kQ : ℕ)
    (ReachOK : Fin n → Prop) (g d : ℕ → ℕ) : Prop :=
  BaseRegs n g ∧
  RevGraphPrefix a b d n ∧
  g R_QHEAD ≤ g R_QTAIL ∧ g R_QTAIL ≤ n ∧
  (∀ i < g R_QTAIL, sliceGet n d kQ i < n) ∧
  (∀ i j, i < g R_QTAIL → j < g R_QTAIL → sliceGet n d kQ i = sliceGet n d kQ j → i = j) ∧
  (∀ v : Fin n, (sliceGet n d kVis v.val = 0 ∨ sliceGet n d kVis v.val = 1) ∧
    (sliceGet n d kVis v.val = 1 ↔ ∃ i < g R_QTAIL, sliceGet n d kQ i = v.val)) ∧
  (∀ v : Fin n, sliceGet n d kVis v.val = 1 → ReachOK v) ∧
  (∀ (i : ℕ) (_hi : i < g R_QHEAD) (hi' : sliceGet n d kQ i < n) (u : Fin n),
    RevEdge a b ⟨sliceGet n d kQ i, hi'⟩ u → sliceGet n d kVis u.val = 1)

private lemma stmtRevBFS_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (kVis kQ : ℕ) (hkVis1 : 4 ≤ kVis) (hkVis2 : kVis ≤ 15)
    (hkQ1 : 4 ≤ kQ) (hkQ2 : kQ ≤ 15) (hkNe : kVis ≠ kQ)
    (ReachOK : Fin n → Prop)
    (hReachClosed : ∀ v u, ReachOK v → RevEdge a b v u → ReachOK u)
    (g₀ d₀ : ℕ → ℕ) (hInv₀ : RevBFSInv a b kVis kQ ReachOK g₀ d₀) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t,
      Execs (compile (stmtRevBFS (30 + kVis) (30 + kQ))) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      RevBFSInv a b kVis kQ ReachOK g₁ d₁ ∧
      g₁ R_QHEAD = g₁ R_QTAIL ∧
      g₀ R_QTAIL ≤ g₁ R_QTAIL ∧
      g₁ R_I = g₀ R_I ∧ g₁ R_LAST = g₀ R_LAST ∧
      (∀ k, k ≠ kVis → k ≠ kQ → ∀ i < 2 * n + 1, sliceGet n d₁ k i = sliceGet n d₀ k i) ∧
      (∀ v : Fin n, sliceGet n d₀ kVis v.val = 1 → sliceGet n d₁ kVis v.val = 1) ∧
      t + 25 * (n - g₁ R_QHEAD) + 20 * remEdges (n := n) d₁ kQ (g₁ R_QHEAD) ≤
        25 * (n - g₀ R_QHEAD) + 20 * remEdges (n := n) d₀ kQ (g₀ R_QHEAD) + 2 := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  let rVis := 30 + kVis
  let rQ := 30 + kQ
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    RevBFSInv a b kVis kQ ReachOK g d ∧
    g₀ R_QTAIL ≤ g R_QTAIL ∧
    g R_I = g₀ R_I ∧ g R_LAST = g₀ R_LAST ∧
    (∀ k, k ≠ kVis → k ≠ kQ → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d₀ k i) ∧
    (∀ v : Fin n, sliceGet n d₀ kVis v.val = 1 → sliceGet n d kVis v.val = 1)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g d =>
    25 * (n - g R_QHEAD) + 20 * remEdges (n := n) d kQ (g R_QHEAD)
  have hInvInit : Inv g₀ d₀ :=
    ⟨hInv₀, le_refl _, rfl, rfl, fun _ _ _ _ _ => rfl, fun _ h => h⟩
  have hOuter := execs_whileLt R_QHEAD R_QTAIL
    (seqList [
      loadArr R_V rQ R_QHEAD,
      incReg R_QHEAD,
      loadArr R_E RB_HEAD R_V,
      .whileNz R_E (seqList [
        loadArr R_U RB_TO R_E,
        loadArr R_T1 rVis R_U,
        .ifZero R_T1 (seqList [
          storeArr rVis R_U R_ONE,
          storeArr rQ R_QTAIL R_U,
          incReg R_QTAIL
        ]) .skip,
        loadArr R_E RB_NEXT R_E
      ])
    ]) w x Inv Φ (fun _ _ h => h.1.1.2.2.2.2.1) ?_ g₀ d₀ hInvInit
  · obtain ⟨g₁, d₁, t, hEx, hI1, hge, ht⟩ := hOuter
    have hEq : g₁ R_QHEAD = g₁ R_QTAIL := by have := hI1.1.2.2.1; omega
    exact ⟨g₁, d₁, t, hEx, hI1.1, hEq, hI1.2.1, hI1.2.2.1, hI1.2.2.2.1, hI1.2.2.2.2.1, hI1.2.2.2.2.2, by dsimp only [Φ] at ht; omega⟩
  · intro g d ⟨hBFS, hqt0, hgI, hgLast, hMemOut, hVisMono⟩ hlt
    obtain ⟨hb, hRG, hqh_le, hqt_le, hQlt, hQinj, hVisIff, hVisReach, hPopClosed⟩ := hBFS
    have hBaseVis : g rVis = kVis * (2 * n + 1) := hb.2.2.2.2.2.2 kVis (by omega) (by omega)
    have hBaseQ : g rQ = kQ * (2 * n + 1) := hb.2.2.2.2.2.2 kQ (by omega) (by omega)
    have hBase1 : g RB_HEAD = 1 * (2 * n + 1) := hb.2.2.2.2.2.2 1 (by omega) (by omega)
    have hqh_lt_n : g R_QHEAD < n := by omega
    have hv_lt : sliceGet n d kQ (g R_QHEAD) < n := hQlt (g R_QHEAD) hlt
    set v : Fin n := ⟨sliceGet n d kQ (g R_QHEAD), hv_lt⟩
    have hv_val : v.val = sliceGet n d kQ (g R_QHEAD) := rfl
    have hv_vis : sliceGet n d kVis v.val = 1 := (hVisIff v).2.mpr ⟨g R_QHEAD, hlt, hv_val⟩
    have hv_reach : ReachOK v := hVisReach v hv_vis
    -- Step 1: load v = Q[qHead]
    have hQbound : kQ * (2 * n + 1) ≤ 15 * (2 * n + 1) := Nat.mul_le_mul_right _ hkQ2
    have hVisbound : kVis * (2 * n + 1) ≤ 15 * (2 * n + 1) := Nat.mul_le_mul_right _ hkVis2
    have s1 := execs_loadArr (dst := R_V) (rBase := rQ) (rIdx := R_QHEAD) (w := w) (x := x) (g := g) (d := d)
      (by rw [hBaseQ]; omega)
    rw [hBaseQ] at s1
    set g1 := Function.update (Function.update g R_ADDR (kQ * (2 * n + 1) + g R_QHEAD)) R_V v.val
    have hb1 : BaseRegs n g1 := baseRegs_update (baseRegs_update hb (by decide)) (by decide)
    -- Step 2: qHead += 1
    have s2 := execs_incReg (r := R_QHEAD) (w := w) (x := x) (g := g1) (d := d)
      hb1.2.2.1 (by simp [g1]; omega)
    set g2 := Function.update g1 R_QHEAD (g R_QHEAD + 1)
    have hg2_eq : Function.update g1 R_QHEAD (g1 R_QHEAD + 1) = g2 := by simp [g2, g1]
    rw [hg2_eq] at s2
    have hb2 : BaseRegs n g2 := baseRegs_update hb1 (by decide)
    -- Step 3: e = HEAD[v]
    have s3 := execs_loadArr (dst := R_E) (rBase := RB_HEAD) (rIdx := R_V) (w := w) (x := x) (g := g2) (d := d)
      (by rw [hb2.2.2.2.2.2.2 1 (by omega) (by omega)]; simp [g2, g1]; omega)
    have hg2_b1 : g2 RB_HEAD = 1 * (2 * n + 1) := hb2.2.2.2.2.2.2 1 (by omega) (by omega)
    have hg2_v : g2 R_V = v.val := by simp [g2, g1]
    rw [hg2_b1, hg2_v] at s3
    set g3 := Function.update (Function.update g2 R_ADDR (1 * (2 * n + 1) + v.val)) R_E (sliceGet n d 1 v.val)
    have hb3 : BaseRegs n g3 := baseRegs_update (baseRegs_update hb2 (by decide)) (by decide)
    -- Show remEdges drops by chainLen v when qHead increments
    have hv_not_pop : v ∉ poppedSet (n := n) d kQ (g R_QHEAD) := by
      intro hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨i, hi, heq⟩
      have := hQinj i (g R_QHEAD) (by omega) hlt (heq.trans hv_val.symm)
      omega
    have hpop_succ : poppedSet (n := n) d kQ (g R_QHEAD + 1) =
        insert v (poppedSet (n := n) d kQ (g R_QHEAD)) := by
      ext z
      simp only [poppedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, hi, heq⟩
        by_cases hi_eq : i = g R_QHEAD
        · subst hi_eq; left; exact Fin.ext (heq.symm.trans hv_val.symm)
        · right; exact ⟨i, by omega, heq⟩
      · rintro (rfl | ⟨i, hi, heq⟩)
        · exact ⟨g R_QHEAD, by omega, hv_val⟩
        · exact ⟨i, by omega, heq⟩
    have hrem_drop : remEdges (n := n) d kQ (g R_QHEAD) =
        chainLen n d (sliceGet n d 1 v.val) + remEdges (n := n) d kQ (g R_QHEAD + 1) := by
      unfold remEdges
      rw [hpop_succ]
      have hv_mem : v ∈ Finset.univ \ poppedSet (n := n) d kQ (g R_QHEAD) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_pop⟩
      have hsd : Finset.univ \ insert v (poppedSet (n := n) d kQ (g R_QHEAD)) =
          (Finset.univ \ poppedSet (n := n) d kQ (g R_QHEAD)).erase v := by
        ext z; simp [and_comm]
      rw [hsd]
      exact (Finset.add_sum_erase _ _ hv_mem).symm
    -- Inner loop invariant over e along v's chain
    let InnerInv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun gi di =>
      BaseRegs n gi ∧
      gi R_QHEAD = g R_QHEAD + 1 ∧
      gi R_QHEAD ≤ gi R_QTAIL ∧ gi R_QTAIL ≤ n ∧
      g R_QTAIL ≤ gi R_QTAIL ∧
      gi R_I = g₀ R_I ∧ gi R_LAST = g₀ R_LAST ∧
      gi R_E ≤ 2 * n ∧
      (∀ x, ChainSet n d (gi R_E) x → ChainSet n d (sliceGet n d 1 v.val) x) ∧
      (∀ e, ChainSet n d (sliceGet n d 1 v.val) e → ¬ ChainSet n d (gi R_E) e →
        ∀ u : Fin n, sliceGet n d 2 e = u.val → sliceGet n di kVis u.val = 1) ∧
      (∀ k, k ≠ kVis → k ≠ kQ → ∀ i < 2 * n + 1, sliceGet n di k i = sliceGet n d k i) ∧
      (∀ i < g R_QHEAD + 1, sliceGet n di kQ i = sliceGet n d kQ i) ∧
      (∀ i < gi R_QTAIL, sliceGet n di kQ i < n) ∧
      (∀ i j, i < gi R_QTAIL → j < gi R_QTAIL → sliceGet n di kQ i = sliceGet n di kQ j → i = j) ∧
      (∀ z : Fin n, (sliceGet n di kVis z.val = 0 ∨ sliceGet n di kVis z.val = 1) ∧
        (sliceGet n di kVis z.val = 1 ↔ ∃ i < gi R_QTAIL, sliceGet n di kQ i = z.val)) ∧
      (∀ z : Fin n, sliceGet n d kVis z.val = 1 → sliceGet n di kVis z.val = 1) ∧
      (∀ z : Fin n, sliceGet n di kVis z.val = 1 → ReachOK z)
    let Φin : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun gi _ => 20 * chainLen n d (gi R_E)
    have hIn0 : InnerInv g3 d := by
      refine ⟨hb3, by simp [g3, g2], by simp [g3, g2, g1]; omega, by simp [g3, g2, g1]; omega,
        by simp [g3, g2, g1], by simp [g3, g2, g1, hgI], by simp [g3, g2, g1, hgLast],
        by simp [g3]; exact hRG.1 v,
        fun _ hx => by simpa [g3] using hx,
        fun e h1 h2 => by simp [g3] at h2; exact absurd h1 h2,
        fun _ _ _ _ _ => rfl, fun _ _ => rfl,
        by simpa [g3, g2, g1] using hQlt,
        by simpa [g3, g2, g1] using hQinj,
        by simpa [g3, g2, g1] using hVisIff,
        fun _ h => h, hVisReach⟩
    have hInner := execs_whileNz R_E
      (seqList [
        loadArr R_U RB_TO R_E,
        loadArr R_T1 rVis R_U,
        .ifZero R_T1 (seqList [
          storeArr rVis R_U R_ONE,
          storeArr rQ R_QTAIL R_U,
          incReg R_QTAIL
        ]) .skip,
        loadArr R_E RB_NEXT R_E
      ]) w x InnerInv Φin (fun _ _ h => h.1.2.2.2.2.1) ?_ g3 d hIn0
    · obtain ⟨gf, df, tIn, hExIn, hIf, hE0, htIn⟩ := hInner
      obtain ⟨hbf, hqhf, hqhle, hqtle, hqtg, hgIf, hgLastf, _, _, hDoneE, hMemf, hQpref,
        hQltf, hQinjf, hVisf, hVismf, hVisRf⟩ := hIf
      have hRGf : RevGraphPrefix a b df n := by
        have hs1 : ∀ i < 2 * n + 1, sliceGet n df 1 i = sliceGet n d 1 i := hMemf 1 (by omega) (by omega)
        have hs2 : ∀ i < 2 * n + 1, sliceGet n df 2 i = sliceGet n d 2 i := hMemf 2 (by omega) (by omega)
        have hs3 : ∀ i < 2 * n + 1, sliceGet n df 3 i = sliceGet n d 3 i := hMemf 3 (by omega) (by omega)
        refine ⟨fun z => by rw [hs1 z.val (by omega)]; exact hRG.1 z,
          fun e he1 he2 => by rw [hs2 e (by omega), hs3 e (by omega)]; exact hRG.2.1 e he1 he2,
          fun z e => ?_⟩
        rw [hs1 z.val (by omega)]
        have hcs := (chainSet_eq_of_next_eq (n := n) (e := sliceGet n d 1 z.val) (d₁ := df) (d₂ := d)
          (fun k hk1 hk2 => hs3 k (by have := hRG.1 z; omega))).1 e
        rw [hcs]
        exact hRG.2.2 z e
      have hPopf : ∀ (i : ℕ) (hi : i < gf R_QHEAD) (hi' : sliceGet n df kQ i < n) (u : Fin n),
          RevEdge a b ⟨sliceGet n df kQ i, hi'⟩ u → sliceGet n df kVis u.val = 1 := by
        intro i hi hi' u hedge
        rw [hqhf] at hi
        by_cases hilt : i < g R_QHEAD
        · have hqi : sliceGet n df kQ i = sliceGet n d kQ i := hQpref i (by omega)
          have hveq : (⟨sliceGet n df kQ i, hi'⟩ : Fin n) = ⟨sliceGet n d kQ i, hQlt i (by omega)⟩ := Fin.ext hqi
          rw [hveq] at hedge
          exact hVismf u (hPopClosed i hilt (hQlt i (by omega)) u hedge)
        · have hieq : i = g R_QHEAD := by omega
          subst hieq
          have hqi : sliceGet n df kQ (g R_QHEAD) = v.val := (hQpref (g R_QHEAD) (by omega)).trans hv_val.symm
          have hveq : (⟨sliceGet n df kQ (g R_QHEAD), hi'⟩ : Fin n) = v := Fin.ext hqi
          rw [hveq] at hedge
          have hET : ∃ e, 1 ≤ e ∧ e ≤ 2 * n ∧ edgeTargets a b e v ∧ sliceGet n d 2 e = u.val := by
            rcases hedge with ha | hb'
            · refine ⟨2 * u.val + 1, by omega, by omega, ⟨u, Or.inl ⟨rfl, ha⟩⟩, ?_⟩
              obtain ⟨_, _, u', hu', hto⟩ := hRG.2.1 (2 * u.val + 1) (by omega) (by omega)
              have : u' = u := Fin.ext (by rcases hu' with h | h <;> omega)
              rw [hto, this]
            · refine ⟨2 * u.val + 2, by omega, by omega, ⟨u, Or.inr ⟨rfl, hb'⟩⟩, ?_⟩
              obtain ⟨_, _, u', hu', hto⟩ := hRG.2.1 (2 * u.val + 2) (by omega) (by omega)
              have : u' = u := Fin.ext (by rcases hu' with h | h <;> omega)
              rw [hto, this]
          obtain ⟨e, he1, he2, het, hto⟩ := hET
          have hcs_e : ChainSet n d (sliceGet n d 1 v.val) e := (hRG.2.2 v e).mpr ⟨he1, he2, het⟩
          have hnot : ¬ ChainSet n d (gf R_E) e := by rw [hE0]; simp [ChainSet, chainMem]
          exact hDoneE e hcs_e hnot u hto
      have hrem_eq : remEdges (n := n) df kQ (gf R_QHEAD) = remEdges (n := n) d kQ (g R_QHEAD + 1) := by
        unfold remEdges
        have hps : poppedSet (n := n) df kQ (gf R_QHEAD) = poppedSet (n := n) d kQ (g R_QHEAD + 1) := by
          ext z
          simp only [poppedSet, Finset.mem_filter, Finset.mem_univ, true_and, hqhf]
          constructor <;> rintro ⟨i, hi, heq⟩
          · exact ⟨i, hi, (hQpref i hi).symm.trans heq⟩
          · exact ⟨i, hi, (hQpref i hi).trans heq⟩
        rw [hps]
        apply Finset.sum_congr rfl
        intro z _
        rw [hMemf 1 (by omega) (by omega) z.val (by omega)]
        exact (chainSet_eq_of_next_eq (n := n) (e := sliceGet n d 1 z.val) (d₁ := df) (d₂ := d)
          (fun k hk1 hk2 => hMemf 3 (by omega) (by omega) k (by have := hRG.1 z; omega))).2
      have hPhiIn0 : Φin g3 d = 20 * chainLen n d (sliceGet n d 1 v.val) := by simp [Φin, g3]
      refine ⟨gf, df, 2 + (1 + (2 + tIn)), execs_seq s1 (execs_seq s2 (execs_seq s3 hExIn)),
        ⟨⟨hbf, hRGf, hqhle, hqtle, hQltf, hQinjf, hVisf, hVisRf, hPopf⟩,
         le_trans hqt0 hqtg, hgIf, hgLastf,
         fun k hk1 hk2 i hi => (hMemf k hk1 hk2 i hi).trans (hMemOut k hk1 hk2 i hi),
         fun z hz => hVismf z (hVisMono z hz)⟩, ?_⟩
      dsimp only [Φ]
      rw [hrem_eq, hqhf, hrem_drop]
      omega
    · intro gi di ⟨hbi, hqhi, hqhle, hqtle, hqtg, hgIi, hgLasti, he_le, hSub, hDone,
        hMemi, hQpref, hQlti, hQinji, hVisi, hVismi, hVisRi⟩ he_nz
      have he_pos : 1 ≤ gi R_E := by omega
      have hBVis : gi rVis = kVis * (2 * n + 1) := hbi.2.2.2.2.2.2 kVis (by omega) (by omega)
      have hBQ : gi rQ = kQ * (2 * n + 1) := hbi.2.2.2.2.2.2 kQ (by omega) (by omega)
      have hB2 : gi RB_TO = 2 * (2 * n + 1) := hbi.2.2.2.2.2.2 2 (by omega) (by omega)
      have hB3 : gi RB_NEXT = 3 * (2 * n + 1) := hbi.2.2.2.2.2.2 3 (by omega) (by omega)
      have he_in_v : ChainSet n d (sliceGet n d 1 v.val) (gi R_E) := by
        apply hSub
        have hnx := (hRG.2.1 (gi R_E) he_pos he_le).2.1
        exact (chainSet_of_lt (by omega) hnx).mpr (Or.inl rfl)
      have he_to_eq : sliceGet n di 2 (gi R_E) = sliceGet n d 2 (gi R_E) :=
        hMemi 2 (by omega) (by omega) (gi R_E) (by omega)
      have he_nx_eq : sliceGet n di 3 (gi R_E) = sliceGet n d 3 (gi R_E) :=
        hMemi 3 (by omega) (by omega) (gi R_E) (by omega)
      have hu_lt : sliceGet n d 2 (gi R_E) < n := (hRG.2.1 (gi R_E) he_pos he_le).1
      set u : Fin n := ⟨sliceGet n d 2 (gi R_E), hu_lt⟩
      have hu_val : u.val = sliceGet n d 2 (gi R_E) := rfl
      have hEdge_vu : RevEdge a b v u := by
        obtain ⟨_, _, u', hu', hto⟩ := hRG.2.1 (gi R_E) he_pos he_le
        obtain ⟨_, _, u'', hu''⟩ := (hRG.2.2 v (gi R_E)).mp he_in_v
        have hu_eq1 : u' = u := Fin.ext (hto.symm.trans hu_val.symm)
        have hu_eq2 : u'' = u' := by
          rcases hu' with h1 | h1 <;> rcases hu'' with ⟨h2, _⟩ | ⟨h2, _⟩ <;> exact Fin.ext (by omega)
        subst hu_eq1; subst hu_eq2
        rcases hu'' with ⟨_, ha⟩ | ⟨_, hb'⟩
        · exact Or.inl ha
        · exact Or.inr hb'
      have hu_reach : ReachOK u := hReachClosed v u hv_reach hEdge_vu
      -- 1. u := TO[e]
      have p1 := execs_loadArr (dst := R_U) (rBase := RB_TO) (rIdx := R_E) (w := w) (x := x) (g := gi) (d := di)
        (by rw [hB2]; omega)
      rw [hB2] at p1
      have hto_d : di (2 * (2 * n + 1) + gi R_E) = u.val := he_to_eq.trans hu_val.symm
      rw [hto_d] at p1
      set gi1 := Function.update (Function.update gi R_ADDR (2 * (2 * n + 1) + gi R_E)) R_U u.val
      have hbi1 : BaseRegs n gi1 := baseRegs_update (baseRegs_update hbi (by decide)) (by decide)
      -- 2. t1 := VIS[u]
      have p2 := execs_loadArr (dst := R_T1) (rBase := rVis) (rIdx := R_U) (w := w) (x := x) (g := gi1) (d := di)
        (by rw [hbi1.2.2.2.2.2.2 kVis (by omega) (by omega)]; simp [gi1]; omega)
      have hgi1_vis : gi1 rVis = kVis * (2 * n + 1) := hbi1.2.2.2.2.2.2 kVis (by omega) (by omega)
      have hgi1_u : gi1 R_U = u.val := by simp [gi1]
      rw [hgi1_vis, hgi1_u] at p2
      set gi2 := Function.update (Function.update gi1 R_ADDR (kVis * (2 * n + 1) + u.val)) R_T1 (sliceGet n di kVis u.val)
      have hbi2 : BaseRegs n gi2 := baseRegs_update (baseRegs_update hbi1 (by decide)) (by decide)
      -- 3. if t1 = 0 then mark u and push to Q
      have hBranch : ∃ gi3 di3 tB, tB ≤ 6 ∧
          Execs (compile (.ifZero R_T1 (seqList [storeArr rVis R_U R_ONE, storeArr rQ R_QTAIL R_U, incReg R_QTAIL]) .skip))
            w x gi2 di gi3 di3 tB ∧
          BaseRegs n gi3 ∧
          gi3 R_QHEAD = g R_QHEAD + 1 ∧ gi3 R_E = gi R_E ∧
          gi3 R_I = g₀ R_I ∧ gi3 R_LAST = g₀ R_LAST ∧
          gi3 R_QHEAD ≤ gi3 R_QTAIL ∧ gi3 R_QTAIL ≤ n ∧ g R_QTAIL ≤ gi3 R_QTAIL ∧
          sliceGet n di3 kVis u.val = 1 ∧
          (∀ k, k ≠ kVis → k ≠ kQ → ∀ i < 2 * n + 1, sliceGet n di3 k i = sliceGet n d k i) ∧
          (∀ i < g R_QHEAD + 1, sliceGet n di3 kQ i = sliceGet n d kQ i) ∧
          (∀ i < gi3 R_QTAIL, sliceGet n di3 kQ i < n) ∧
          (∀ i j, i < gi3 R_QTAIL → j < gi3 R_QTAIL → sliceGet n di3 kQ i = sliceGet n di3 kQ j → i = j) ∧
          (∀ z : Fin n, (sliceGet n di3 kVis z.val = 0 ∨ sliceGet n di3 kVis z.val = 1) ∧
            (sliceGet n di3 kVis z.val = 1 ↔ ∃ i < gi3 R_QTAIL, sliceGet n di3 kQ i = z.val)) ∧
          (∀ z : Fin n, sliceGet n di kVis z.val = 1 → sliceGet n di3 kVis z.val = 1) ∧
          (∀ z : Fin n, sliceGet n di3 kVis z.val = 1 → ReachOK z) := by
        rcases (hVisi u).1 with hu0 | hu1
        · -- u is unvisited! Must have gi R_QTAIL < n
          have hqt_lt_n : gi R_QTAIL < n := by
            by_contra hge
            have hqeq : gi R_QTAIL = n := by omega
            let fQ : Fin n → Fin n := fun i => ⟨sliceGet n di kQ i.val, hQlti i.val (by omega)⟩
            have hfQ_inj : Function.Injective fQ := fun i1 i2 heq =>
              Fin.ext (hQinji i1.val i2.val (by omega) (by omega) (congrArg Fin.val heq))
            obtain ⟨i, hi⟩ := Finite.surjective_of_injective hfQ_inj u
            have hv1 : sliceGet n di kVis u.val = 1 :=
              (hVisi u).2.mpr ⟨i.val, by omega, congrArg Fin.val hi⟩
            omega
          have hgi2_vis : gi2 rVis = kVis * (2 * n + 1) := hbi2.2.2.2.2.2.2 kVis (by omega) (by omega)
          have hgi2_q : gi2 rQ = kQ * (2 * n + 1) := hbi2.2.2.2.2.2.2 kQ (by omega) (by omega)
          have hgi2_u : gi2 R_U = u.val := by simp [gi2, gi1]
          have hgi2_qt : gi2 R_QTAIL = gi R_QTAIL := by simp [gi2, gi1]
          have q1 := execs_storeArr (rBase := rVis) (rIdx := R_U) (rVal := R_ONE) (w := w) (x := x) (g := gi2) (d := di)
            (by decide) (by rw [hgi2_vis, hgi2_u]; omega)
          rw [hgi2_vis, hgi2_u, hbi2.2.2.1] at q1
          set gi2a := Function.update gi2 R_ADDR (kVis * (2 * n + 1) + u.val)
          set di1 := Function.update di (kVis * (2 * n + 1) + u.val) 1
          have hbi2a : BaseRegs n gi2a := baseRegs_update hbi2 (by decide)
          have hgi2a_q : gi2a rQ = kQ * (2 * n + 1) := hbi2a.2.2.2.2.2.2 kQ (by omega) (by omega)
          have hgi2a_qt : gi2a R_QTAIL = gi R_QTAIL := by simp [gi2a, hgi2_qt]
          have hgi2a_u : gi2a R_U = u.val := by simp [gi2a, hgi2_u]
          have q2 := execs_storeArr (rBase := rQ) (rIdx := R_QTAIL) (rVal := R_U) (w := w) (x := x) (g := gi2a) (d := di1)
            (by decide) (by rw [hgi2a_q, hgi2a_qt]; omega)
          rw [hgi2a_q, hgi2a_qt, hgi2a_u] at q2
          set gi2b := Function.update gi2a R_ADDR (kQ * (2 * n + 1) + gi R_QTAIL)
          set di2 := Function.update di1 (kQ * (2 * n + 1) + gi R_QTAIL) u.val
          have hbi2b : BaseRegs n gi2b := baseRegs_update hbi2a (by decide)
          have hgi2b_qt : gi2b R_QTAIL = gi R_QTAIL := by simp [gi2b, hgi2a_qt]
          have q3 := execs_incReg (r := R_QTAIL) (w := w) (x := x) (g := gi2b) (d := di2)
            hbi2b.2.2.1 (by rw [hgi2b_qt]; omega)
          rw [hgi2b_qt] at q3
          set gi3 := Function.update gi2b R_QTAIL (gi R_QTAIL + 1)
          have hbi3 : BaseRegs n gi3 := baseRegs_update hbi2b (by decide)
          have hVis_upd : ∀ z : Fin n, sliceGet n di2 kVis z.val = if z = u then 1 else sliceGet n di kVis z.val := by
            intro z
            rw [sliceGet_update_ne hkNe.symm (by omega) (by omega), sliceGet_update_eq]
            by_cases hz : z = u
            · subst hz; simp
            · rw [if_neg (fun h => hz (Fin.ext h)), if_neg hz]
          have hQ_upd : ∀ i < 2 * n + 1, sliceGet n di2 kQ i = if i = gi R_QTAIL then u.val else sliceGet n di kQ i := by
            intro i hi
            rw [sliceGet_update_eq, sliceGet_update_ne hkNe (by omega) hi]
          refine ⟨gi3, di2, 1 + (2 + (2 + 1)), by omega,
            execs_ifZero_true (by simp [gi2, hu0]) (execs_seq q1 (execs_seq q2 q3)),
            hbi3, by simp [gi3, gi2b, gi2a, gi2, gi1, hqhi], by simp [gi3, gi2b, gi2a, gi2, gi1],
            by simp [gi3, gi2b, gi2a, gi2, gi1, hgIi], by simp [gi3, gi2b, gi2a, gi2, gi1, hgLasti],
            by simp [gi3, gi2b, gi2a, gi2, gi1, hqhi]; omega, by simp [gi3]; omega, by simp [gi3]; omega,
            by rw [hVis_upd u, if_pos rfl],
            fun k hk1 hk2 i hi => by
              rw [sliceGet_update_ne hk2.symm (by omega) hi, sliceGet_update_ne hk1.symm (by omega) hi,
                hMemi k hk1 hk2 i hi],
            fun i hi => by
              rw [hQ_upd i (by omega), if_neg (by omega), hQpref i hi],
            fun i hi => by
              simp only [gi3, Function.update_self] at hi
              rw [hQ_upd i (by omega)]; split_ifs
              · exact u.isLt
              · exact hQlti i (by omega),
            fun i j hi hj heq => by
              simp only [gi3, Function.update_self] at hi hj
              rw [hQ_upd i (by omega), hQ_upd j (by omega)] at heq
              by_cases hiq : i = gi R_QTAIL <;> by_cases hjq : j = gi R_QTAIL
              · omega
              · rw [if_pos hiq, if_neg hjq] at heq
                have := (hVisi u).2.mpr ⟨j, by omega, heq.symm⟩; omega
              · rw [if_neg hiq, if_pos hjq] at heq
                have := (hVisi u).2.mpr ⟨i, by omega, heq⟩; omega
              · rw [if_neg hiq, if_neg hjq] at heq
                exact hQinji i j (by omega) (by omega) heq,
            fun z => by
              rw [hVis_upd z]
              refine ⟨by split_ifs; exact Or.inr rfl; exact (hVisi z).1, ?_⟩
              simp only [gi3, Function.update_self]
              by_cases hz : z = u
              · subst hz; simp only [↓reduceIte, true_iff]
                exact ⟨gi R_QTAIL, by omega, by rw [hQ_upd (gi R_QTAIL) (by omega), if_pos rfl]⟩
              · rw [if_neg hz, (hVisi z).2]
                constructor
                · rintro ⟨i, hi, heq⟩
                  exact ⟨i, by omega, by rw [hQ_upd i (by omega), if_neg (by omega)]; exact heq⟩
                · rintro ⟨i, hi, heq⟩
                  rw [hQ_upd i (by omega)] at heq
                  by_cases hiq : i = gi R_QTAIL
                  · rw [if_pos hiq] at heq; exact absurd (Fin.ext heq.symm) hz
                  · rw [if_neg hiq] at heq; exact ⟨i, by omega, heq⟩,
            fun z hz => by rw [hVis_upd z]; split_ifs; rfl; exact hz,
            fun z hz => by
              rw [hVis_upd z] at hz
              by_cases hzu : z = u
              · subst hzu; exact hu_reach
              · rw [if_neg hzu] at hz; exact hVisRi z hz⟩
        · -- u already visited
          refine ⟨gi2, di, 1 + 0 + 1, by omega,
            execs_ifZero_false (by simp [gi2, hu1]) hbi2.2.2.2.2.1 (execs_skip _ _ _ _),
            hbi2, by simp [gi2, gi1, hqhi], by simp [gi2, gi1],
            by simp [gi2, gi1, hgIi], by simp [gi2, gi1, hgLasti],
            by simp [gi2, gi1, hqhi]; omega, by simp [gi2, gi1]; omega, by simp [gi2, gi1]; omega,
            hu1, hMemi, hQpref,
            by simpa [gi2, gi1] using hQlti,
            by simpa [gi2, gi1] using hQinji,
            by simpa [gi2, gi1] using hVisi,
            fun _ h => h, hVisRi⟩
      obtain ⟨gi3, di3, tB, htB, hExB, hbi3, hqh3, hE3, hgI3, hgL3, hqhle3, hqtle3, hqtg3,
        huVis3, hMem3, hQpref3, hQlt3, hQinj3, hVis3, hVism3, hVisR3⟩ := hBranch
      -- 4. e := NEXT[e]
      have hgi3_b3 : gi3 RB_NEXT = 3 * (2 * n + 1) := hbi3.2.2.2.2.2.2 3 (by omega) (by omega)
      have p4 := execs_loadArr (dst := R_E) (rBase := RB_NEXT) (rIdx := R_E) (w := w) (x := x) (g := gi3) (d := di3)
        (by rw [hgi3_b3, hE3]; omega)
      have hnx3 : di3 (3 * (2 * n + 1) + gi R_E) = sliceGet n d 3 (gi R_E) :=
        hMem3 3 (by omega) (by omega) (gi R_E) (by omega)
      rw [hgi3_b3, hE3, hnx3] at p4
      set gi4 := Function.update (Function.update gi3 R_ADDR (3 * (2 * n + 1) + gi R_E)) R_E (sliceGet n d 3 (gi R_E))
      have hbi4 : BaseRegs n gi4 := baseRegs_update (baseRegs_update hbi3 (by decide)) (by decide)
      have hnx_lt : sliceGet n d 3 (gi R_E) < gi R_E := (hRG.2.1 (gi R_E) he_pos he_le).2.1
      have hcl_eq : chainLen n d (gi R_E) = 1 + chainLen n d (sliceGet n d 3 (gi R_E)) :=
        chainLen_of_lt (by omega) hnx_lt
      refine ⟨gi4, di3, 2 + (2 + (tB + 2)), execs_seq p1 (execs_seq p2 (execs_seq hExB p4)),
        ⟨hbi4, by simp [gi4, hqh3], by simp [gi4]; omega, by simp [gi4]; omega, by simp [gi4]; omega,
         by simp [gi4, hgI3], by simp [gi4, hgL3], by simp [gi4]; omega,
         fun x hx => by
           simp only [gi4, Function.update_self] at hx
           exact hSub x ((chainSet_of_lt (by omega) hnx_lt).mpr (Or.inr hx)),
         fun e he1 he2 u' hu' => by
           simp only [gi4, Function.update_self] at he2
           by_cases hee : e = gi R_E
           · subst hee
             have : u' = u := Fin.ext (hu'.symm.trans hu_val.symm)
             subst this; exact huVis3
           · have hnot_old : ¬ ChainSet n d (gi R_E) e := by
               rw [chainSet_of_lt (by omega) hnx_lt]; push Not; exact ⟨hee, he2⟩
             exact hVism3 u' (hDone e he1 hnot_old u' hu'),
         hMem3, hQpref3,
         by simpa [gi4] using hQlt3,
         by simpa [gi4] using hQinj3,
         by simpa [gi4] using hVis3,
         fun z hz => hVism3 z (hVismi z hz), hVisR3⟩, ?_⟩
      dsimp only [Φin]
      simp only [gi4, Function.update_self]
      omega

private def stmtMotherBFS : Stmt :=
  seqList [
    setZero R_I,
    setZero R_QHEAD,
    setZero R_QTAIL,
    setZero R_LAST,
    .whileLt R_I R_N (seqList [
      loadArr R_T1 RB_VIS1 R_I,
      .ifZero R_T1 (seqList [
        copyReg R_LAST R_I,
        storeArr RB_VIS1 R_I R_ONE,
        storeArr RB_Q1 R_QTAIL R_I,
        incReg R_QTAIL,
        stmtRevBFS RB_VIS1 RB_Q1
      ]) .skip,
      incReg R_I
    ])
  ]

private lemma stmtMotherBFS_spec {B n : ℕ} (hB : 4 ≤ B) (hn : 0 < n) (a b : Fin n → Fin n)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀) (hRG₀ : RevGraphPrefix a b d₀ n)
    (hZero₀ : ∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → ∀ i < 2 * n + 1, sliceGet n d₀ k i = 0) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 120 * n + 20 ∧
      Execs (compile stmtMotherBFS) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧ RevGraphPrefix a b d₁ n ∧
      g₁ R_LAST < n ∧
      ((∃ r : Fin n, ∀ q : Fin n, ∃ u, apply a b u q = r) →
        ∀ r0 : Fin n, r0.val = g₁ R_LAST → ∀ q : Fin n, ∃ u, apply a b u q = r0) ∧
      (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 4 → k ≠ 5 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = 0) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have z1 := execs_setZero (r := R_I) (w := w) (x := x) (g := g₀) (d := d₀) (by omega)
  set g1 := Function.update g₀ R_I 0
  have z2 := execs_setZero (r := R_QHEAD) (w := w) (x := x) (g := g1) (d := d₀) (by omega)
  set g2 := Function.update g1 R_QHEAD 0
  have z3 := execs_setZero (r := R_QTAIL) (w := w) (x := x) (g := g2) (d := d₀) (by omega)
  set g3 := Function.update g2 R_QTAIL 0
  have z4 := execs_setZero (r := R_LAST) (w := w) (x := x) (g := g3) (d := d₀) (by omega)
  set g4 := Function.update g3 R_LAST 0
  have hb4 : BaseRegs n g4 :=
    baseRegs_update (baseRegs_update (baseRegs_update (baseRegs_update hb₀ (by decide)) (by decide)) (by decide)) (by decide)
  -- Invariant: VIS1 is RevEdge-closed; every v < R_I has VIS1[v] = 1;
  -- and if R_I > 0, then for every mother vertex m, either VIS1[m] = 0 or (∃ u, apply a b u m = lastRoot)!
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    RevBFSInv a b 4 5 (fun _ => True) g d ∧
    g R_I ≤ n ∧ g R_LAST < n ∧ g R_QHEAD = g R_QTAIL ∧
    (∀ v : Fin n, v.val < g R_I → sliceGet n d 4 v.val = 1) ∧
    (∀ m : Fin n, (∀ q : Fin n, ∃ u, apply a b u q = m) →
      sliceGet n d 4 m.val = 1 → ∀ r0 : Fin n, r0.val = g R_LAST → ∃ u, apply a b u m = r0) ∧
    (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 4 → k ≠ 5 → ∀ i < 2 * n + 1, sliceGet n d k i = 0)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g d =>
    25 * (n - g R_I) + 25 * (n - g R_QHEAD) + 20 * remEdges (n := n) d 5 (g R_QHEAD)
  have hInv0 : Inv g4 d₀ := by
    refine ⟨⟨hb4, hRG₀, by simp [g4, g3, g2], by simp [g4, g3],
      fun _ h => by simp [g4, g3] at h, fun _ _ h => by simp [g4, g3] at h,
      fun v => ⟨Or.inl (hZero₀ 4 (by omega) (by omega) (by omega) v.val (by omega)),
        ⟨fun h => by rw [hZero₀ 4 (by omega) (by omega) (by omega) v.val (by omega)] at h; omega,
         fun ⟨_, hi, _⟩ => by simp [g4, g3] at hi⟩⟩,
      fun _ _ => trivial, fun _ hi => by simp [g4, g3, g2] at hi⟩,
      by simp [g4, g3, g2, g1], by simp [g4]; exact hn, by simp [g4, g3, g2],
      fun _ h => by simp [g4, g3, g2, g1] at h,
      fun m _ hm _ _ => by rw [hZero₀ 4 (by omega) (by omega) (by omega) m.val (by omega)] at hm; omega,
      fun k hk1 hk2 hk3 _ _ i hi => hZero₀ k hk1 hk2 hk3 i hi⟩
  have hLoop := execs_whileLt R_I R_N
    (seqList [
      loadArr R_T1 RB_VIS1 R_I,
      .ifZero R_T1 (seqList [
        copyReg R_LAST R_I,
        storeArr RB_VIS1 R_I R_ONE,
        storeArr RB_Q1 R_QTAIL R_I,
        incReg R_QTAIL,
        stmtRevBFS RB_VIS1 RB_Q1
      ]) .skip,
      incReg R_I
    ]) w x Inv Φ (fun _ _ h => h.1.1.2.2.2.2.1) ?_ g4 d₀ hInv0
  · obtain ⟨gf, df, tL, hExL, hIf, hge, htL⟩ := hLoop
    have hi_eq : gf R_I = n := by have := hIf.1.1.2.1; have := hIf.2.1; omega
    have hrem0 := remEdges_le hRG₀ 5 0
    have hPhi0 : Φ g4 d₀ ≤ 90 * n := by
      have h4I : g4 R_I = 0 := by simp [g4, g3, g2, g1]
      have h4Q : g4 R_QHEAD = 0 := by simp [g4, g3, g2]
      dsimp only [Φ]
      rw [h4I, h4Q]
      omega
    refine ⟨gf, df, 1 + (1 + (1 + (1 + tL))), by omega,
      execs_seq z1 (execs_seq z2 (execs_seq z3 (execs_seq z4 hExL))),
      hIf.1.1, hIf.1.2.1, hIf.2.2.1, ?_, hIf.2.2.2.2.2.2⟩
    rintro ⟨m, hm⟩ r0 hr0 q
    have hm1 : sliceGet n df 4 m.val = 1 := hIf.2.2.2.2.1 m (by rw [hi_eq]; exact m.isLt)
    obtain ⟨u1, hu1⟩ := hm q
    obtain ⟨u2, hu2⟩ := hIf.2.2.2.2.2.1 m hm hm1 r0 hr0
    exact ⟨u1 ++ u2, by rw [follow, hu1, hu2]⟩
  · intro g d ⟨hBFS, hi_le, hlast_lt, hqh_eq, hVisPrev, hMom, hRest0⟩ hlt
    obtain ⟨hb, hRG, hqh_le, hqt_le, hQlt, hQinj, hVisIff, _, hPopClosed⟩ := hBFS
    have hi_lt : g R_I < n := by rw [hb.2.1] at hlt; exact hlt
    set s : Fin n := ⟨g R_I, hi_lt⟩
    have hs_val : s.val = g R_I := rfl
    have hBVis : g RB_VIS1 = 4 * (2 * n + 1) := hb.2.2.2.2.2.2 4 (by omega) (by omega)
    have hBQ : g RB_Q1 = 5 * (2 * n + 1) := hb.2.2.2.2.2.2 5 (by omega) (by omega)
    have p1 := execs_loadArr (dst := R_T1) (rBase := RB_VIS1) (rIdx := R_I) (w := w) (x := x) (g := g) (d := d)
      (by rw [hBVis]; nlinarith)
    rw [hBVis] at p1
    set ga := Function.update (Function.update g R_ADDR (4 * (2 * n + 1) + g R_I)) R_T1 (sliceGet n d 4 s.val)
    have hba : BaseRegs n ga := baseRegs_update (baseRegs_update hb (by decide)) (by decide)
    -- Closedness of current VIS1 under RevEdge
    have hVisClosed : ∀ v u : Fin n, sliceGet n d 4 v.val = 1 → RevEdge a b v u → sliceGet n d 4 u.val = 1 := by
      intro v u hv hedge
      obtain ⟨j, hj, hqj⟩ := (hVisIff v).2.mp hv
      have hveq : v = ⟨sliceGet n d 5 j, hQlt j hj⟩ := Fin.ext hqj.symm
      rw [hveq] at hedge
      exact hPopClosed j (by omega) (hQlt j hj) u hedge
    rcases (hVisIff s).1 with hs0 | hs1
    · -- s is unvisited! Run BFS from s
      have hqt_lt_n : g R_QTAIL < n := by
        by_contra hge
        have hqeq : g R_QTAIL = n := by omega
        let fQ : Fin n → Fin n := fun j => ⟨sliceGet n d 5 j.val, hQlt j.val (by omega)⟩
        have hinj : Function.Injective fQ := fun j1 j2 heq =>
          Fin.ext (hQinj j1.val j2.val (by omega) (by omega) (congrArg Fin.val heq))
        obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj s
        have := (hVisIff s).2.mpr ⟨j.val, by omega, congrArg Fin.val hj⟩
        omega
      have c1 := execs_copyReg (dst := R_LAST) (src := R_I) (w := w) (x := x) (g := ga) (d := d)
        hba.2.2.2.2.1 (by simp [ga]; omega)
      set gb := Function.update ga R_LAST s.val
      have hgb_eq : Function.update ga R_LAST (ga R_I) = gb := by simp [gb, ga, hs_val]
      rw [hgb_eq] at c1
      have hbb : BaseRegs n gb := baseRegs_update hba (by decide)
      have c2 := execs_storeArr (rBase := RB_VIS1) (rIdx := R_I) (rVal := R_ONE) (w := w) (x := x) (g := gb) (d := d)
        (by decide) (by rw [hbb.2.2.2.2.2.2 4 (by omega) (by omega)]; simp [gb, ga]; nlinarith)
      rw [hbb.2.2.2.2.2.2 4 (by omega) (by omega), show gb R_I = s.val by simp [gb, ga, hs_val], hbb.2.2.1] at c2
      set gc := Function.update gb R_ADDR (4 * (2 * n + 1) + s.val)
      set d1 := Function.update d (4 * (2 * n + 1) + s.val) 1
      have hbc : BaseRegs n gc := baseRegs_update hbb (by decide)
      have c3 := execs_storeArr (rBase := RB_Q1) (rIdx := R_QTAIL) (rVal := R_I) (w := w) (x := x) (g := gc) (d := d1)
        (by decide) (by rw [hbc.2.2.2.2.2.2 5 (by omega) (by omega)]; simp [gc, gb, ga]; nlinarith)
      rw [hbc.2.2.2.2.2.2 5 (by omega) (by omega), show gc R_QTAIL = g R_QTAIL by simp [gc, gb, ga],
        show gc R_I = s.val by simp [gc, gb, ga, hs_val]] at c3
      set gd := Function.update gc R_ADDR (5 * (2 * n + 1) + g R_QTAIL)
      set d2 := Function.update d1 (5 * (2 * n + 1) + g R_QTAIL) s.val
      have hbd : BaseRegs n gd := baseRegs_update hbc (by decide)
      have c4 := execs_incReg (r := R_QTAIL) (w := w) (x := x) (g := gd) (d := d2)
        hbd.2.2.1 (by simp [gd, gc, gb, ga]; omega)
      rw [show gd R_QTAIL = g R_QTAIL by simp [gd, gc, gb, ga]] at c4
      set ge := Function.update gd R_QTAIL (g R_QTAIL + 1)
      have hbe : BaseRegs n ge := baseRegs_update hbd (by decide)
      let ReachOK : Fin n → Prop := fun z => sliceGet n d 4 z.val = 1 ∨ ∃ u, apply a b u z = s
      have hRCl : ∀ v u, ReachOK v → RevEdge a b v u → ReachOK u := by
        intro v u hv hedge
        rcases hv with hv1 | hvr
        · exact Or.inl (hVisClosed v u hv1 hedge)
        · exact Or.inr (reach_of_rev_step hedge hvr)
      have hVis_d2 : ∀ z : Fin n, sliceGet n d2 4 z.val = if z = s then 1 else sliceGet n d 4 z.val := by
        intro z
        rw [sliceGet_update_ne (by omega) (by omega) (by omega), sliceGet_update_eq]
        by_cases hz : z = s
        · subst hz; simp
        · rw [if_neg (fun h => hz (Fin.ext h)), if_neg hz]
      have hQ_d2 : ∀ j < 2 * n + 1, sliceGet n d2 5 j = if j = g R_QTAIL then s.val else sliceGet n d 5 j := by
        intro j hj
        rw [sliceGet_update_eq, sliceGet_update_ne (by omega) (by omega) hj]
      have hRG2 : RevGraphPrefix a b d2 n := by
        have hm : ∀ k, k ≠ 4 → k ≠ 5 → ∀ i < 2 * n + 1, sliceGet n d2 k i = sliceGet n d k i := fun k hk4 hk5 i hi => by
          rw [sliceGet_update_ne hk5.symm (by omega) hi, sliceGet_update_ne hk4.symm (by omega) hi]
        refine ⟨fun z => by rw [hm 1 (by omega) (by omega) z.val (by omega)]; exact hRG.1 z,
          fun e he1 he2 => by rw [hm 2 (by omega) (by omega) e (by omega), hm 3 (by omega) (by omega) e (by omega)]; exact hRG.2.1 e he1 he2,
          fun z e => ?_⟩
        rw [hm 1 (by omega) (by omega) z.val (by omega)]
        rw [(chainSet_eq_of_next_eq (n := n) (e := sliceGet n d 1 z.val) (d₁ := d2) (d₂ := d)
          (fun k hk1 hk2 => hm 3 (by omega) (by omega) k (by have := hRG.1 z; omega))).1 e]
        exact hRG.2.2 z e
      have hBFS_e : RevBFSInv a b 4 5 ReachOK ge d2 := by
        refine ⟨hbe, hRG2, by simp [ge, gd, gc, gb, ga]; omega, by simp [ge]; omega,
          fun j hj => by
            simp only [ge, Function.update_self] at hj
            rw [hQ_d2 j (by omega)]; split_ifs
            · exact s.isLt
            · exact hQlt j (by omega),
          fun j1 j2 h1 h2 heq => by
            simp only [ge, Function.update_self] at h1 h2
            rw [hQ_d2 j1 (by omega), hQ_d2 j2 (by omega)] at heq
            by_cases hj1 : j1 = g R_QTAIL <;> by_cases hj2 : j2 = g R_QTAIL
            · omega
            · rw [if_pos hj1, if_neg hj2] at heq; have := (hVisIff s).2.mpr ⟨j2, by omega, heq.symm⟩; omega
            · rw [if_neg hj1, if_pos hj2] at heq; have := (hVisIff s).2.mpr ⟨j1, by omega, heq⟩; omega
            · rw [if_neg hj1, if_neg hj2] at heq; exact hQinj j1 j2 (by omega) (by omega) heq,
          fun z => by
            rw [hVis_d2 z]
            refine ⟨by split_ifs; exact Or.inr rfl; exact (hVisIff z).1, ?_⟩
            simp only [ge, Function.update_self]
            by_cases hz : z = s
            · subst hz; simp only [↓reduceIte, true_iff]
              exact ⟨g R_QTAIL, by omega, by rw [hQ_d2 (g R_QTAIL) (by omega), if_pos rfl]⟩
            · rw [if_neg hz, (hVisIff z).2]
              constructor
              · rintro ⟨j, hj, heq⟩; exact ⟨j, by omega, by rw [hQ_d2 j (by omega), if_neg (by omega)]; exact heq⟩
              · rintro ⟨j, hj, heq⟩
                rw [hQ_d2 j (by omega)] at heq
                by_cases hjq : j = g R_QTAIL
                · rw [if_pos hjq] at heq; exact absurd (Fin.ext heq.symm) hz
                · rw [if_neg hjq] at heq; exact ⟨j, by omega, heq⟩,
          fun z hz => by
            rw [hVis_d2 z] at hz
            by_cases hzs : z = s
            · subst hzs; exact Or.inr ⟨[], rfl⟩
            · rw [if_neg hzs] at hz; exact Or.inl hz,
          fun j hj hj' u hedge => by
            have hj_lt : j < g R_QHEAD := by simpa [ge, gd, gc, gb, ga] using hj
            have hqj : sliceGet n d2 5 j = sliceGet n d 5 j := by rw [hQ_d2 j (by omega), if_neg (by omega)]
            have hveq : (⟨sliceGet n d2 5 j, hj'⟩ : Fin n) = ⟨sliceGet n d 5 j, hQlt j (by omega)⟩ := Fin.ext hqj
            rw [hveq] at hedge
            rw [hVis_d2 u]; split_ifs
            · rfl
            · exact hPopClosed j hj_lt (hQlt j (by omega)) u hedge⟩
      obtain ⟨gf, df, tB, hExB, hBFSf, hqhf, _, hgIf, hgLastf, hMemf, hVismf, htB⟩ :=
        stmtRevBFS_spec hB a b 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) ReachOK hRCl ge d2 hBFS_e
      have hge_I : gf R_I = s.val := hgIf.trans (by simp [ge, gd, gc, gb, ga, hs_val])
      have hge_Last : gf R_LAST = s.val := hgLastf.trans (by simp [ge, gd, gc, gb, ga])
      have hinc := execs_incReg (r := R_I) (w := w) (x := x) (g := gf) (d := df)
        hBFSf.1.2.2.1 (by rw [hge_I]; omega)
      rw [hge_I] at hinc
      set gOut := Function.update gf R_I (s.val + 1)
      have hrem_d2 : remEdges (n := n) d2 5 (ge R_QHEAD) = remEdges (n := n) d 5 (g R_QHEAD) := by
        have hqh_e : ge R_QHEAD = g R_QHEAD := by simp [ge, gd, gc, gb, ga]
        rw [hqh_e]
        unfold remEdges
        have hps : poppedSet (n := n) d2 5 (g R_QHEAD) = poppedSet (n := n) d 5 (g R_QHEAD) := by
          ext z; simp only [poppedSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨j, hj, heq⟩
          · rw [hQ_d2 j (by omega), if_neg (by omega)] at heq; exact ⟨j, hj, heq⟩
          · exact ⟨j, hj, by rw [hQ_d2 j (by omega), if_neg (by omega)]; exact heq⟩
        rw [hps]
        apply Finset.sum_congr rfl
        intro z _
        have hm1 : sliceGet n d2 1 z.val = sliceGet n d 1 z.val := by
          rw [sliceGet_update_ne (by omega) (by omega) (by omega), sliceGet_update_ne (by omega) (by omega) (by omega)]
        rw [hm1]
        exact (chainSet_eq_of_next_eq (n := n) (e := sliceGet n d 1 z.val) (d₁ := d2) (d₂ := d)
          (fun k hk1 hk2 => by
            rw [sliceGet_update_ne (by omega) (by omega) (by have := hRG.1 z; omega),
              sliceGet_update_ne (by omega) (by omega) (by have := hRG.1 z; omega)])).2
      have hBFS_out : RevBFSInv a b 4 5 (fun _ => True) gOut df :=
        ⟨baseRegs_update hBFSf.1 (by decide), hBFSf.2.1,
         by simpa [gOut] using hBFSf.2.2.1, by simpa [gOut] using hBFSf.2.2.2.1,
         by simpa [gOut] using hBFSf.2.2.2.2.1, by simpa [gOut] using hBFSf.2.2.2.2.2.1,
         by simpa [gOut] using hBFSf.2.2.2.2.2.2.1, fun _ _ => trivial,
         by simpa [gOut] using hBFSf.2.2.2.2.2.2.2.2⟩
      have hMom_out : ∀ m : Fin n, (∀ q : Fin n, ∃ u, apply a b u q = m) →
          sliceGet n df 4 m.val = 1 → ∀ r0 : Fin n, r0.val = gOut R_LAST → ∃ u, apply a b u m = r0 := by
        intro m hm hm1 r0 hr0
        have hmo : sliceGet n d 4 m.val = 0 := by
          by_contra hne
          have hm1_old : sliceGet n d 4 m.val = 1 := by rcases (hVisIff m).1 with h0 | h1; exact absurd h0 hne; exact h1
          have hs1_old : sliceGet n d 4 s.val = 1 := rev_closed_reach (fun z => sliceGet n d 4 z.val = 1) hVisClosed hm1_old (hm s)
          omega
        rcases hBFSf.2.2.2.2.2.2.2.1 m hm1 with hOld | hReachS
        · omega
        · have hLeq : r0 = s := Fin.ext (hr0.trans (by simp [gOut, hge_Last]))
          rw [hLeq]; exact hReachS
      have hga_t1_0 : ga R_T1 = 0 := by simp [ga]; exact hs0
      refine ⟨gOut, df, 2 + ((1 + (1 + (2 + (2 + (1 + tB))))) + 1),
        execs_seq p1 (execs_seq (execs_ifZero_true hga_t1_0
          (execs_seq c1 (execs_seq c2 (execs_seq c3 (execs_seq c4 hExB))))) hinc),
        ⟨hBFS_out, by simp [gOut], by simp [gOut, hge_Last],
         by simp [gOut, hqhf],
         fun v hv => by
           simp only [gOut, Function.update_self] at hv
           by_cases hvs : v = s
           · subst hvs; exact hVismf s (by rw [hVis_d2 s, if_pos rfl])
           · exact hVismf v (by rw [hVis_d2 v, if_neg hvs]; exact hVisPrev v (by omega)),
         hMom_out,
         fun k hk1 hk2 hk3 hk4 hk5 i hi => by
           rw [hMemf k hk4 hk5 i hi, sliceGet_update_ne hk5.symm (by omega) hi,
             sliceGet_update_ne hk4.symm (by omega) hi, hRest0 k hk1 hk2 hk3 hk4 hk5 i hi]⟩, ?_⟩
      dsimp only [Φ]
      simp only [gOut, Function.update_of_ne (show R_QHEAD ≠ R_I by decide), Function.update_self]
      rw [hrem_d2, show ge R_QHEAD = g R_QHEAD by simp [ge, gd, gc, gb, ga]] at htB
      omega
    · -- s already visited! Skip and increment R_I
      have hinc := execs_incReg (r := R_I) (w := w) (x := x) (g := ga) (d := d)
        hba.2.2.1 (by simp [ga]; omega)
      set gOut := Function.update ga R_I (s.val + 1)
      have hga_eq : Function.update ga R_I (ga R_I + 1) = gOut := by simp [gOut, ga, hs_val]
      rw [hga_eq] at hinc
      have hBFS_out : RevBFSInv a b 4 5 (fun _ => True) gOut d :=
        ⟨baseRegs_update hba (by decide), hRG,
         by simpa [gOut, ga] using hqh_le, by simpa [gOut, ga] using hqt_le,
         by simpa [gOut, ga] using hQlt, by simpa [gOut, ga] using hQinj,
         by simpa [gOut, ga] using hVisIff, fun _ _ => trivial,
         by simpa [gOut, ga] using hPopClosed⟩
      have hga_t1_1 : ga R_T1 ≠ 0 := by simp [ga]; omega
      refine ⟨gOut, d, 2 + ((1 + 0 + 1) + 1),
        execs_seq p1 (execs_seq (execs_ifZero_false hga_t1_1 hba.2.2.2.2.1 (execs_skip _ _ _ _)) hinc),
        ⟨hBFS_out, by simp [gOut], by simp [gOut, ga]; exact hlast_lt,
         by simp [gOut, ga, hqh_eq],
         fun v hv => by
           simp only [gOut, Function.update_self] at hv
           by_cases hvs : v = s
           · subst hvs; exact hs1
           · exact hVisPrev v (by omega),
         fun m hm hm1 r0 hr0 => hMom m hm hm1 r0 (hr0.trans (by simp [gOut, ga])),
         hRest0⟩, ?_⟩
      dsimp only [Φ]
      simp only [gOut, ga, Function.update_of_ne (show R_QHEAD ≠ R_I by decide),
        Function.update_of_ne (show R_QHEAD ≠ R_T1 by decide),
        Function.update_of_ne (show R_QHEAD ≠ R_ADDR by decide), Function.update_self]
      omega

private def stmtCheckReach : Stmt :=
  seqList [
    storeArr RB_VIS2 R_LAST R_ONE,
    setZero R_QHEAD,
    storeArr RB_Q2 R_ZERO R_LAST,
    copyReg R_QTAIL R_ONE,
    stmtRevBFS RB_VIS2 RB_Q2,
    .ifLt R_QTAIL R_N .haltFalse .skip
  ]

private lemma stmtCheckReach_spec {B n : ℕ} (hB : 4 ≤ B) (hn : 0 < n) (a b : Fin n → Fin n)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀) (hRG₀ : RevGraphPrefix a b d₀ n)
    (hlast_lt : g₀ R_LAST < n)
    (hMother : (∃ r : Fin n, ∀ q : Fin n, ∃ u, apply a b u q = r) →
      ∀ q : Fin n, ∃ u, apply a b u q = ⟨g₀ R_LAST, hlast_lt⟩)
    (hRest0 : ∀ k, 6 ≤ k → k ≤ 15 → ∀ i < 2 * n + 1, sliceGet n d₀ k i = 0)
    (hD0 : ∀ i < 2 * n + 1, sliceGet n d₀ 0 i = 0) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ((¬ ∃ r : Fin n, ∀ q : Fin n, ∃ u, apply a b u q = r) →
      ∃ t, t ≤ 100 * n + 20 ∧ HaltsF (compile stmtCheckReach) w (encode a b) g₀ d₀ t) ∧
    ((∃ r : Fin n, ∀ q : Fin n, ∃ u, apply a b u q = r) →
      ∃ g₁ d₁ t, t ≤ 100 * n + 20 ∧
        Execs (compile stmtCheckReach) w (encode a b) g₀ d₀ g₁ d₁ t ∧
        BaseRegs n g₁ ∧ g₁ R_LAST = g₀ R_LAST ∧
        (∀ q : Fin n, ∃ u, apply a b u q = ⟨g₀ R_LAST, hlast_lt⟩) ∧
        (∀ k, 8 ≤ k → k ≤ 15 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = 0) ∧
        (∀ i < 2 * n + 1, sliceGet n d₁ 0 i = 0)) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  set r0 : Fin n := ⟨g₀ R_LAST, hlast_lt⟩
  have hr0_val : r0.val = g₀ R_LAST := rfl
  -- Execute setup + BFS2
  have s1 := execs_storeArr (rBase := RB_VIS2) (rIdx := R_LAST) (rVal := R_ONE) (w := w) (x := x) (g := g₀) (d := d₀)
    (by decide) (by rw [hb₀.2.2.2.2.2.2 6 (by omega) (by omega)]; nlinarith)
  rw [hb₀.2.2.2.2.2.2 6 (by omega) (by omega), hb₀.2.2.1] at s1
  set g1 := Function.update g₀ R_ADDR (6 * (2 * n + 1) + g₀ R_LAST)
  set d1 := Function.update d₀ (6 * (2 * n + 1) + g₀ R_LAST) 1
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  have s2 := execs_setZero (r := R_QHEAD) (w := w) (x := x) (g := g1) (d := d1) (by omega)
  set g2 := Function.update g1 R_QHEAD 0
  have hb2 : BaseRegs n g2 := baseRegs_update hb1 (by decide)
  have s3 := execs_storeArr (rBase := RB_Q2) (rIdx := R_ZERO) (rVal := R_LAST) (w := w) (x := x) (g := g2) (d := d1)
    (by decide) (by rw [hb2.2.2.2.2.2.2 7 (by omega) (by omega), hb2.2.2.2.2.1]; omega)
  rw [hb2.2.2.2.2.2.2 7 (by omega) (by omega), hb2.2.2.2.2.1, show g2 R_LAST = g₀ R_LAST by simp [g2, g1]] at s3
  set g3 := Function.update g2 R_ADDR (7 * (2 * n + 1) + 0)
  set d2 := Function.update d1 (7 * (2 * n + 1) + 0) (g₀ R_LAST)
  have hb3 : BaseRegs n g3 := baseRegs_update hb2 (by decide)
  have s4 := execs_copyReg (dst := R_QTAIL) (src := R_ONE) (w := w) (x := x) (g := g3) (d := d2)
    hb3.2.2.2.2.1 (by rw [hb3.2.2.1]; omega)
  rw [hb3.2.2.1] at s4
  set g4 := Function.update g3 R_QTAIL 1
  have hb4 : BaseRegs n g4 := baseRegs_update hb3 (by decide)
  let ReachOK : Fin n → Prop := fun z => ∃ u, apply a b u z = r0
  have hRCl : ∀ v u, ReachOK v → RevEdge a b v u → ReachOK u := fun _ _ hv he => reach_of_rev_step he hv
  have hVis_d2 : ∀ z : Fin n, sliceGet n d2 6 z.val = if z = r0 then 1 else 0 := by
    intro z
    rw [sliceGet_update_ne (by omega) (by omega) (by omega), sliceGet_update_eq,
      hRest0 6 (by omega) (by omega) z.val (by omega)]
    by_cases hz : z = r0
    · subst hz; simp [hr0_val]
    · rw [if_neg (fun h => hz (Fin.ext h)), if_neg hz]
  have hRG2 : RevGraphPrefix a b d2 n := by
    have hm : ∀ k, k ≠ 6 → k ≠ 7 → ∀ i < 2 * n + 1, sliceGet n d2 k i = sliceGet n d₀ k i := fun k hk6 hk7 i hi => by
      rw [sliceGet_update_ne hk7.symm (by omega) hi, sliceGet_update_ne hk6.symm (by omega) hi]
    refine ⟨fun z => by rw [hm 1 (by omega) (by omega) z.val (by omega)]; exact hRG₀.1 z,
      fun e he1 he2 => by rw [hm 2 (by omega) (by omega) e (by omega), hm 3 (by omega) (by omega) e (by omega)]; exact hRG₀.2.1 e he1 he2,
      fun z e => ?_⟩
    rw [hm 1 (by omega) (by omega) z.val (by omega)]
    rw [(chainSet_eq_of_next_eq (n := n) (e := sliceGet n d₀ 1 z.val) (d₁ := d2) (d₂ := d₀)
      (fun k hk1 hk2 => hm 3 (by omega) (by omega) k (by have := hRG₀.1 z; omega))).1 e]
    exact hRG₀.2.2 z e
  have hBFS4 : RevBFSInv a b 6 7 ReachOK g4 d2 := by
    refine ⟨hb4, hRG2, by simp [g4, g3, g2], by simp [g4]; omega,
      fun i hi => by
        simp only [g4, Function.update_self] at hi
        have hi0 : i = 0 := by omega
        subst hi0; rw [sliceGet_update_eq, if_pos rfl]; exact hlast_lt,
      fun i j hi hj _ => by simp only [g4, Function.update_self] at hi hj; omega,
      fun z => by
        rw [hVis_d2 z]
        refine ⟨by split_ifs <;> simp, ?_⟩
        simp only [g4, Function.update_self]
        by_cases hz : z = r0
        · subst hz; simp only [↓reduceIte, true_iff]
          exact ⟨0, by omega, by rw [sliceGet_update_eq, if_pos rfl, hr0_val]⟩
        · rw [if_neg hz]
          constructor
          · intro h; omega
          · rintro ⟨i, hi, heq⟩
            have hi0 : i = 0 := by omega
            subst hi0; rw [sliceGet_update_eq, if_pos rfl] at heq
            exact absurd (Fin.ext heq.symm) hz,
      fun z hz => by
        rw [hVis_d2 z] at hz
        by_cases hzr : z = r0
        · subst hzr; exact ⟨[], rfl⟩
        · rw [if_neg hzr] at hz; omega,
      fun i hi => by simp [g4, g3, g2] at hi⟩
  obtain ⟨gf, df, tB, hExB, hBFSf, hqhf, _, _, hgLastf, hMemf, hVismf, htB⟩ :=
    stmtRevBFS_spec hB a b 6 7 (by omega) (by omega) (by omega) (by omega) (by omega) ReachOK hRCl g4 d2 hBFS4
  have hLast_eq : gf R_LAST = g₀ R_LAST := hgLastf.trans (by simp [g4, g3, g2, g1])
  have hPre : Execs (compile (seqList [storeArr RB_VIS2 R_LAST R_ONE, setZero R_QHEAD,
      storeArr RB_Q2 R_ZERO R_LAST, copyReg R_QTAIL R_ONE, stmtRevBFS RB_VIS2 RB_Q2]))
      w x g₀ d₀ gf df (2 + (1 + (2 + (1 + tB)))) :=
    execs_seq s1 (execs_seq s2 (execs_seq s3 (execs_seq s4 hExB)))
  have htB_le : tB ≤ 65 * n + 2 := by
    have hr := remEdges_le hRG2 7 (g4 R_QHEAD)
    omega
  -- Characterize gf R_QTAIL = n iff all states reach r0
  have hAll_iff : gf R_QTAIL = n ↔ ∀ q : Fin n, ∃ u, apply a b u q = r0 := by
    constructor
    · intro hqn q
      let fQ : Fin n → Fin n := fun i => ⟨sliceGet n df 7 i.val, hBFSf.2.2.2.2.1 i.val (by omega)⟩
      have hinj : Function.Injective fQ := fun i1 i2 heq =>
        Fin.ext (hBFSf.2.2.2.2.2.1 i1.val i2.val (by omega) (by omega) (congrArg Fin.val heq))
      obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj q
      have hv1 : sliceGet n df 6 q.val = 1 :=
        (hBFSf.2.2.2.2.2.2.1 q).2.mpr ⟨i.val, by omega, congrArg Fin.val hi⟩
      exact hBFSf.2.2.2.2.2.2.2.1 q hv1
    · intro hall
      have hClosed : ∀ v u : Fin n, sliceGet n df 6 v.val = 1 → RevEdge a b v u → sliceGet n df 6 u.val = 1 := by
        intro v u hv he
        obtain ⟨i, hi, hqi⟩ := (hBFSf.2.2.2.2.2.2.1 v).2.mp hv
        have hveq : v = ⟨sliceGet n df 7 i, hBFSf.2.2.2.2.1 i hi⟩ := Fin.ext hqi.symm
        rw [hveq] at he
        exact hBFSf.2.2.2.2.2.2.2.2 i (by omega) (hBFSf.2.2.2.2.1 i hi) u he
      have hr0_1 : sliceGet n df 6 r0.val = 1 := hVismf r0 (by rw [hVis_d2 r0, if_pos rfl])
      have hall1 : ∀ q : Fin n, sliceGet n df 6 q.val = 1 :=
        fun q => rev_closed_reach (fun z => sliceGet n df 6 z.val = 1) hClosed hr0_1 (hall q)
      have hsurj : ∀ q : Fin n, ∃ i : Fin (gf R_QTAIL), sliceGet n df 7 i.val = q.val := by
        intro q
        obtain ⟨i, hi, heq⟩ := (hBFSf.2.2.2.2.2.2.1 q).2.mp (hall1 q)
        exact ⟨⟨i, hi⟩, heq⟩
      let gInv : Fin n → Fin (gf R_QTAIL) := fun q => (hsurj q).choose
      have hgInv_inj : Function.Injective gInv := fun q1 q2 heq => by
        have h1 : sliceGet n df 7 (gInv q1).val = q1.val := (hsurj q1).choose_spec
        have h2 : sliceGet n df 7 (gInv q2).val = q2.val := (hsurj q2).choose_spec
        rw [heq] at h1
        exact Fin.ext (h1.symm.trans h2)
      have hle := Fintype.card_le_of_injective gInv hgInv_inj
      simp only [Fintype.card_fin] at hle
      have := hBFSf.2.2.2.1
      omega
  constructor
  · intro hNo
    have hlt_n : gf R_QTAIL < gf R_N := by
      rw [hBFSf.1.2.1]
      have hle := hBFSf.2.2.2.1
      by_contra hge
      have hqn : gf R_QTAIL = n := by omega
      exact hNo ⟨r0, hAll_iff.mp hqn⟩
    refine ⟨2 + (1 + (2 + (1 + (tB + (1 + 0))))), by omega, ?_⟩
    unfold stmtCheckReach seqList
    exact haltsF_seq_right s1 (haltsF_seq_right s2 (haltsF_seq_right s3 (haltsF_seq_right s4
      (haltsF_seq_right hExB (haltsF_ifLt_true hlt_n (haltsF_haltFalse _ _ _ _))))))
  · intro hYes
    have hall : ∀ q : Fin n, ∃ u, apply a b u q = r0 := hMother hYes
    have hqn : gf R_QTAIL = n := hAll_iff.mpr hall
    have hge_n : gf R_N ≤ gf R_QTAIL := by rw [hBFSf.1.2.1, hqn]
    refine ⟨gf, df, 2 + (1 + (2 + (1 + (tB + (1 + 0 + 1))))), by omega, ?_,
      hBFSf.1, hLast_eq, hall, ?_, ?_⟩
    · unfold stmtCheckReach seqList
      exact execs_seq s1 (execs_seq s2 (execs_seq s3 (execs_seq s4
        (execs_seq hExB (execs_ifLt_false hge_n hBFSf.1.2.2.2.2.1 (execs_skip _ _ _ _))))))
    · intro k hk1 hk2 i hi
      rw [hMemf k (by omega) (by omega) i hi, sliceGet_update_ne (by omega) (by omega) hi,
        sliceGet_update_ne (by omega) (by omega) hi, hRest0 k (by omega) hk2 i hi]
    · intro i hi
      rw [hMemf 0 (by omega) (by omega) i hi, sliceGet_update_ne (by omega) (by omega) hi,
        sliceGet_update_ne (by omega) (by omega) hi, hD0 i hi]

/-! ### 3.5 Phase 4: Finding a Periodic Pivot `r` and Tracing Its `a`-Cycle (`stmtFindPivot`) -/

private def cntZeroSlice (n : ℕ) (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => sliceGet n d k v.val = 0)).card

private lemma cntZeroSlice_le (n : ℕ) (d : ℕ → ℕ) (k : ℕ) : cntZeroSlice n d k ≤ n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun v => sliceGet n d k v.val = 0)
  simpa [cntZeroSlice] using h

private lemma cntZeroSlice_set_nz {n k val : ℕ} {d : ℕ → ℕ} {v : Fin n}
    (hv0 : sliceGet n d k v.val = 0) (hval : val ≠ 0) :
    cntZeroSlice n (Function.update d (k * (2 * n + 1) + v.val) val) k + 1 = cntZeroSlice n d k := by
  unfold cntZeroSlice
  set S := Finset.univ.filter (fun z : Fin n => sliceGet n d k z.val = 0)
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩
  have hEq : Finset.univ.filter (fun z : Fin n => sliceGet n (Function.update d (k * (2 * n + 1) + v.val) val) k z.val = 0) =
      S.erase v := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, sliceGet_update_eq]
    by_cases hzv : z = v
    · subst hzv; simp [hval]
    · have hne : z.val ≠ v.val := fun h => hzv (Fin.ext h)
      simp [hzv, hne]
  rw [hEq, Finset.card_erase_add_one hvS]

private lemma cntZeroSlice_congr {n k : ℕ} {d₁ d₂ : ℕ → ℕ}
    (h : ∀ v : Fin n, sliceGet n d₁ k v.val = sliceGet n d₂ k v.val) :
    cntZeroSlice n d₁ k = cntZeroSlice n d₂ k := by
  unfold cntZeroSlice
  congr 1; ext v; simp [h v]

private def stmtFindPivot : Stmt :=
  seqList [
    copyReg R_CUR R_LAST,
    copyReg R_T2 R_ONE,
    .whileNz R_T2 (seqList [
      storeArr RB_VISA R_CUR R_ONE,
      readA R_CUR R_CUR,
      loadArr R_T1 RB_VISA R_CUR,
      .ifZero R_T1 (copyReg R_T2 R_ONE) (setZero R_T2)
    ]),
    copyReg R_PIVOT R_CUR,
    setZero R_L,
    copyReg R_T2 R_ONE,
    .whileNz R_T2 (seqList [
      storeArr RB_RCYC R_L R_CUR,
      incReg R_L,
      storeArr RB_RPOS R_CUR R_L,
      readA R_CUR R_CUR,
      loadArr R_T1 RB_RPOS R_CUR,
      .ifZero R_T1 (copyReg R_T2 R_ONE) (setZero R_T2)
    ])
  ]

private lemma stmtFindPivot_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀) (hlast_lt : g₀ R_LAST < n)
    (hReachAll : ∀ q : Fin n, ∃ u, apply a b u q = ⟨g₀ R_LAST, hlast_lt⟩)
    (hRest0 : ∀ k, 8 ≤ k → k ≤ 15 → ∀ i < 2 * n + 1, sliceGet n d₀ k i = 0)
    (hD0 : ∀ i < 2 * n + 1, sliceGet n d₀ 0 i = 0) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 60 * n + 20 ∧
      Execs (compile stmtFindPivot) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧
      ∃ (r : Fin n), g₁ R_PIVOT = r.val ∧
        (∀ q : Fin n, ∃ u, apply a b u q = r) ∧
        r ∈ Function.periodicPts a ∧
        g₁ R_L = Function.minimalPeriod a r ∧
        0 < g₁ R_L ∧ g₁ R_L ≤ n ∧
        (∀ i < g₁ R_L, sliceGet n d₁ 9 i = (a^[i] r).val) ∧
        (∀ v : Fin n, (sliceGet n d₁ 10 v.val = 0 ↔ ∀ p < g₁ R_L, a^[p] r ≠ v) ∧
          (0 < sliceGet n d₁ 10 v.val → sliceGet n d₁ 10 v.val ≤ g₁ R_L ∧
            a^[sliceGet n d₁ 10 v.val - 1] r = v)) ∧
        (∀ k, 11 ≤ k → k ≤ 15 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = 0) ∧
        (∀ i < 2 * n + 1, sliceGet n d₁ 0 i = 0) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  set r0 : Fin n := ⟨g₀ R_LAST, hlast_lt⟩
  have hr0_val : r0.val = g₀ R_LAST := rfl
  -- Preamble before loop 1
  have s1 := execs_copyReg (dst := R_CUR) (src := R_LAST) (w := w) (x := x) (g := g₀) (d := d₀)
    hb₀.2.2.2.2.1 (by omega)
  set g1 := Function.update g₀ R_CUR r0.val
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  have s2 := execs_copyReg (dst := R_T2) (src := R_ONE) (w := w) (x := x) (g := g1) (d := d₀)
    hb1.2.2.2.2.1 (by rw [hb1.2.2.1]; omega)
  rw [hb1.2.2.1] at s2
  set g2 := Function.update g1 R_T2 1
  have hb2 : BaseRegs n g2 := baseRegs_update hb1 (by decide)
  -- Loop 1: walk a from r0 until revisiting a vertex in VIS_A (slice 8)
  let Inv1 : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    BaseRegs n g ∧
    (g R_T2 = 0 ∨ g R_T2 = 1) ∧
    (∃ (steps : ℕ), g R_CUR = (a^[steps] r0).val ∧
      (∀ z : Fin n, sliceGet n d 8 z.val = 0 ∨ sliceGet n d 8 z.val = 1) ∧
      (∀ z : Fin n, sliceGet n d 8 z.val = 1 ↔ ∃ j < steps, a^[j] r0 = z) ∧
      (g R_T2 = 1 ↔ sliceGet n d 8 (a^[steps] r0).val = 0)) ∧
    (∀ k, k ≠ 8 → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d₀ k i)
  let Φ1 : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun _ d => 20 * cntZeroSlice n d 8
  have hInv1_0 : Inv1 g2 d₀ := by
    refine ⟨hb2, Or.inr (by simp [g2]), ⟨0, by simp [g2, g1],
      fun z => Or.inl (hRest0 8 (by omega) (by omega) z.val (by omega)),
      fun z => ⟨fun h => by rw [hRest0 8 (by omega) (by omega) z.val (by omega)] at h; omega,
        fun ⟨j, hj, _⟩ => by omega⟩,
      by simp [g2, hRest0 8 (by omega) (by omega) r0.val (by omega)]⟩,
      fun _ _ _ _ => rfl⟩
  have hLoop1 := execs_whileNz R_T2
    (seqList [
      storeArr RB_VISA R_CUR R_ONE,
      readA R_CUR R_CUR,
      loadArr R_T1 RB_VISA R_CUR,
      .ifZero R_T1 (copyReg R_T2 R_ONE) (setZero R_T2)
    ]) w x Inv1 Φ1 (fun _ _ h => h.1.2.2.2.2.1) ?_ g2 d₀ hInv1_0
  · obtain ⟨g3, d1, t1, hEx1, hI3, hT2_0, ht1⟩ := hLoop1
    obtain ⟨hb3, _, ⟨steps, hcur3, hVis3, hVisIff3, hT2iff3⟩, hMem1⟩ := hI3
    set r : Fin n := a^[steps] r0
    have hr_val : g3 R_CUR = r.val := hcur3
    have hr_vis : sliceGet n d1 8 r.val = 1 := by
      rcases hVis3 r with h0 | h1
      · have := hT2iff3.mpr h0; omega
      · exact h1
    obtain ⟨j0, hj0_lt, hj0_eq⟩ := (hVisIff3 r).mp hr_vis
    have hr_per : r ∈ Function.periodicPts a := by
      have hper : Function.IsPeriodicPt a (steps - j0) r := by
        change a^[steps - j0] r = r
        rw [← hj0_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
        exact hj0_eq.symm
      exact Function.mk_mem_periodicPts (by omega) hper
    have hr_reach : ∀ q : Fin n, ∃ u, apply a b u q = r := by
      intro q
      obtain ⟨u1, hu1⟩ := hReachAll q
      obtain ⟨u2, hu2⟩ := reach_of_a_iterate a b r0 steps
      exact ⟨u1 ++ u2, by rw [follow, hu1, hu2]⟩
    -- Setup for Loop 2: R_PIVOT := R_CUR, R_L := 0, R_T2 := 1
    have p1 := execs_copyReg (dst := R_PIVOT) (src := R_CUR) (w := w) (x := x) (g := g3) (d := d1)
      hb3.2.2.2.2.1 (by rw [hr_val]; omega)
    rw [hr_val] at p1
    set g4 := Function.update g3 R_PIVOT r.val
    have hb4 : BaseRegs n g4 := baseRegs_update hb3 (by decide)
    have p2 := execs_setZero (r := R_L) (w := w) (x := x) (g := g4) (d := d1) (by omega)
    set g5 := Function.update g4 R_L 0
    have hb5 : BaseRegs n g5 := baseRegs_update hb4 (by decide)
    have p3 := execs_copyReg (dst := R_T2) (src := R_ONE) (w := w) (x := x) (g := g5) (d := d1)
      hb5.2.2.2.2.1 (by rw [hb5.2.2.1]; omega)
    rw [hb5.2.2.1] at p3
    set g6 := Function.update g5 R_T2 1
    have hb6 : BaseRegs n g6 := baseRegs_update hb5 (by decide)
    -- Loop 2: trace r's a-cycle into RCYC (9) and RPOS (10)
    let Inv2 : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
      BaseRegs n g ∧
      g R_PIVOT = r.val ∧
      g R_L ≤ n ∧
      (g R_T2 = 0 ∨ g R_T2 = 1) ∧
      g R_CUR = (a^[g R_L] r).val ∧
      (∀ i < g R_L, sliceGet n d 9 i = (a^[i] r).val) ∧
      (∀ i j, i < g R_L → j < g R_L → a^[i] r = a^[j] r → i = j) ∧
      (∀ z : Fin n, (sliceGet n d 10 z.val = 0 ↔ ∀ i < g R_L, a^[i] r ≠ z) ∧
        (0 < sliceGet n d 10 z.val → sliceGet n d 10 z.val ≤ g R_L ∧
          a^[sliceGet n d 10 z.val - 1] r = z)) ∧
      (g R_T2 = 1 ↔ sliceGet n d 10 (a^[g R_L] r).val = 0) ∧
      (∀ k, k ≠ 9 → k ≠ 10 → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d1 k i)
    let Φ2 : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun _ d => 25 * cntZeroSlice n d 10
    have hRpos0 : ∀ i < 2 * n + 1, sliceGet n d1 10 i = 0 := fun i hi =>
      (hMem1 10 (by omega) i hi).trans (hRest0 10 (by omega) (by omega) i hi)
    have hInv2_0 : Inv2 g6 d1 := by
      refine ⟨hb6, by simp [g6, g5, g4], by simp [g6, g5], Or.inr (by simp [g6]),
        by simp [g6, g5, g4, hr_val],
        fun i hi => by simp [g6, g5] at hi,
        fun i _ hi => by simp [g6, g5] at hi,
        fun z => ⟨by simp [hRpos0 z.val (by omega), g6, g5],
          fun h => by rw [hRpos0 z.val (by omega)] at h; omega⟩,
        by simp [g6, g5, hRpos0 r.val (by omega)],
        fun _ _ _ _ _ => rfl⟩
    have hLoop2 := execs_whileNz R_T2
      (seqList [
        storeArr RB_RCYC R_L R_CUR,
        incReg R_L,
        storeArr RB_RPOS R_CUR R_L,
        readA R_CUR R_CUR,
        loadArr R_T1 RB_RPOS R_CUR,
        .ifZero R_T1 (copyReg R_T2 R_ONE) (setZero R_T2)
      ]) w x Inv2 Φ2 (fun _ _ h => h.1.2.2.2.2.1) ?_ g6 d1 hInv2_0
    · obtain ⟨gf, df, t2, hEx2, hIf, hT2f, ht2⟩ := hLoop2
      obtain ⟨hbf, hpivf, hLle, _, _, hRcyc, hDist, hRpos, hT2iff_f, hMem2⟩ := hIf
      have hLpos : 0 < gf R_L := by
        by_contra h0
        have hL0 : gf R_L = 0 := by omega
        have hpos_r : sliceGet n df 10 (a^[gf R_L] r).val = 0 :=
          (hRpos (a^[gf R_L] r)).1.mpr (fun i hi => by omega)
        have := hT2iff_f.mpr hpos_r
        omega
      have hcur_pos : 0 < sliceGet n df 10 (a^[gf R_L] r).val := by
        by_contra h0
        have hz : sliceGet n df 10 (a^[gf R_L] r).val = 0 := by omega
        have := hT2iff_f.mpr hz
        omega
      obtain ⟨hp_le, hp_eq⟩ := (hRpos (a^[gf R_L] r)).2 hcur_pos
      set p := sliceGet n df 10 (a^[gf R_L] r).val - 1
      have hp_lt : p < gf R_L := by omega
      -- Since r ∈ periodicPts a, first return MUST be to r (i.e. p = 0)!
      have hp_zero : p = 0 := by
        by_contra hp_nz
        have hTpos : 0 < Function.minimalPeriod a r := Function.minimalPeriod_pos_of_mem_periodicPts hr_per
        have hTper : Function.IsPeriodicPt a (Function.minimalPeriod a r) r :=
          Function.isPeriodicPt_minimalPeriod a r
        set m := p + 1
        have hmT : p ≤ m * Function.minimalPeriod a r :=
          Nat.le_trans (Nat.le_succ p) (Nat.le_mul_of_pos_right m hTpos)
        have hret_m : ∀ k, a^[k * Function.minimalPeriod a r] r = r := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hTper, ih]
        have hshift := congrArg (a^[m * Function.minimalPeriod a r - p]) hp_eq
        rw [← Function.iterate_add_apply a (m * Function.minimalPeriod a r - p) p r,
          Nat.sub_add_cancel hmT, hret_m m] at hshift
        rw [← Function.iterate_add_apply a (m * Function.minimalPeriod a r - p) (gf R_L) r] at hshift
        have hsub : m * Function.minimalPeriod a r - p + gf R_L =
            (gf R_L - p) + m * Function.minimalPeriod a r := by omega
        rw [hsub, Function.iterate_add_apply a (gf R_L - p) (m * Function.minimalPeriod a r) r, hret_m m] at hshift
        have heq0 := hDist 0 (gf R_L - p) hLpos (by omega) hshift
        omega
      have hret_r : a^[gf R_L] r = r := by
        rw [← hp_eq, hp_zero]; rfl
      have hL_eq : gf R_L = Function.minimalPeriod a r :=
        (minimalPeriod_eq_of_first_return a r (gf R_L) hLpos hret_r hDist).symm
      have hc1 := cntZeroSlice_le n d₀ 8
      have hc2 := cntZeroSlice_le n d1 10
      refine ⟨gf, df, 1 + (1 + (t1 + (1 + (1 + (1 + t2))))), by dsimp only [Φ1, Φ2] at ht1 ht2; omega,
        execs_seq s1 (execs_seq s2 (execs_seq hEx1 (execs_seq p1 (execs_seq p2 (execs_seq p3 hEx2))))),
        hbf, r, hpivf, hr_reach, hr_per, hL_eq, hLpos, hLle, hRcyc, hRpos,
        fun k hk1 hk2 i hi => by
          rw [hMem2 k (by omega) (by omega) i hi, hMem1 k (by omega) i hi, hRest0 k (by omega) hk2 i hi],
        fun i hi => by
          rw [hMem2 0 (by omega) (by omega) i hi, hMem1 0 (by omega) i hi, hD0 i hi]⟩
    · -- Loop 2 body
      intro g d ⟨hb, hpiv, hLle, hT2, hcur, hRcyc, hDist, hRpos, hT2iff, hMem⟩ hT2nz
      have hT2_1 : g R_T2 = 1 := by omega
      set v : Fin n := a^[g R_L] r
      have hv_zero : sliceGet n d 10 v.val = 0 := hT2iff.mp hT2_1
      have hL_lt : g R_L < n := by
        by_contra hge
        have hLeq : g R_L = n := by omega
        let fC : Fin n → Fin n := fun i => a^[i.val] r
        have hfC_inj : Function.Injective fC := fun i1 i2 heq =>
          Fin.ext (hDist i1.val i2.val (by omega) (by omega) heq)
        obtain ⟨i, hi⟩ := Finite.surjective_of_injective hfC_inj v
        exact (hRpos v).1.mp hv_zero i.val (by omega) hi
      -- 1. RCYC[L] := cur
      have q1 := execs_storeArr (rBase := RB_RCYC) (rIdx := R_L) (rVal := R_CUR) (w := w) (x := x) (g := g) (d := d)
        (by decide) (by rw [hb.2.2.2.2.2.2 9 (by omega) (by omega)]; omega)
      rw [hb.2.2.2.2.2.2 9 (by omega) (by omega), hcur] at q1
      set ga := Function.update g R_ADDR (9 * (2 * n + 1) + g R_L)
      set da := Function.update d (9 * (2 * n + 1) + g R_L) v.val
      have hba : BaseRegs n ga := baseRegs_update hb (by decide)
      -- 2. L += 1
      have q2 := execs_incReg (r := R_L) (w := w) (x := x) (g := ga) (d := da)
        hba.2.2.1 (by simp [ga]; omega)
      rw [show ga R_L = g R_L by simp [ga]] at q2
      set gb := Function.update ga R_L (g R_L + 1)
      have hbb : BaseRegs n gb := baseRegs_update hba (by decide)
      -- 3. RPOS[cur] := L
      have q3 := execs_storeArr (rBase := RB_RPOS) (rIdx := R_CUR) (rVal := R_L) (w := w) (x := x) (g := gb) (d := da)
        (by decide) (by rw [hbb.2.2.2.2.2.2 10 (by omega) (by omega), show gb R_CUR = v.val by simp [gb, ga, hcur]]; omega)
      rw [hbb.2.2.2.2.2.2 10 (by omega) (by omega), show gb R_CUR = v.val by simp [gb, ga, hcur],
        show gb R_L = g R_L + 1 by simp [gb]] at q3
      set gc := Function.update gb R_ADDR (10 * (2 * n + 1) + v.val)
      set db := Function.update da (10 * (2 * n + 1) + v.val) (g R_L + 1)
      have hbc : BaseRegs n gc := baseRegs_update hbb (by decide)
      -- 4. cur := a(cur)
      have hgc_cur : gc R_CUR = v.val := by simp [gc, gb, ga, hcur]
      have q4 := execs_readA_val (dst := R_CUR) (rV := R_CUR) (w := w) (a := a) (b := b) (g := gc) (d := db) (v := v)
        hbc.2.2.1 hgc_cur hw
      have hav : a v = a^[g R_L + 1] r := (Function.iterate_succ_apply' a (g R_L) r).symm
      rw [hav] at q4
      set gd := Function.update (Function.update gc R_ADDR (1 + v.val)) R_CUR (a^[g R_L + 1] r).val
      have hbd : BaseRegs n gd := baseRegs_update (baseRegs_update hbc (by decide)) (by decide)
      -- 5. t1 := RPOS[cur]
      have q5 := execs_loadArr (dst := R_T1) (rBase := RB_RPOS) (rIdx := R_CUR) (w := w) (x := x) (g := gd) (d := db)
        (by rw [hbd.2.2.2.2.2.2 10 (by omega) (by omega), show gd R_CUR = (a^[g R_L + 1] r).val by simp [gd]]; omega)
      rw [hbd.2.2.2.2.2.2 10 (by omega) (by omega), show gd R_CUR = (a^[g R_L + 1] r).val by simp [gd]] at q5
      set ge := Function.update (Function.update gd R_ADDR (10 * (2 * n + 1) + (a^[g R_L + 1] r).val)) R_T1
        (sliceGet n db 10 (a^[g R_L + 1] r).val)
      have hbe : BaseRegs n ge := baseRegs_update (baseRegs_update hbd (by decide)) (by decide)
      -- 6. if t1 = 0 then t2 := 1 else t2 := 0
      have hBr : ∃ gf tB, tB ≤ 3 ∧
          Execs (compile (.ifZero R_T1 (copyReg R_T2 R_ONE) (setZero R_T2))) w x ge db gf db tB ∧
          BaseRegs n gf ∧ gf R_PIVOT = r.val ∧ gf R_L = g R_L + 1 ∧
          gf R_CUR = (a^[g R_L + 1] r).val ∧ (gf R_T2 = 0 ∨ gf R_T2 = 1) ∧
          (gf R_T2 = 1 ↔ sliceGet n db 10 (a^[g R_L + 1] r).val = 0) := by
        by_cases hz : sliceGet n db 10 (a^[g R_L + 1] r).val = 0
        · have hge_t1 : ge R_T1 = 0 := by simp [ge]; exact hz
          have b1 := execs_copyReg (dst := R_T2) (src := R_ONE) (w := w) (x := x) (g := ge) (d := db)
            hbe.2.2.2.2.1 (by rw [hbe.2.2.1]; omega)
          rw [hbe.2.2.1] at b1
          exact ⟨Function.update ge R_T2 1, 1 + 1, by omega,
            execs_ifZero_true hge_t1 b1, baseRegs_update hbe (by decide),
            by simp [ge, gd, gc, gb, ga, hpiv], by simp [ge, gd, gc, gb], by simp [ge, gd],
            Or.inr (by simp), by simp only [Function.update_self]; exact iff_of_true trivial hz⟩
        · have hge_t1 : ge R_T1 ≠ 0 := by simp [ge]; exact hz
          have b1 := execs_setZero (r := R_T2) (w := w) (x := x) (g := ge) (d := db) (by omega)
          exact ⟨Function.update ge R_T2 0, 1 + 1 + 1, by omega,
            execs_ifZero_false hge_t1 hbe.2.2.2.2.1 b1, baseRegs_update hbe (by decide),
            by simp [ge, gd, gc, gb, ga, hpiv], by simp [ge, gd, gc, gb], by simp [ge, gd],
            Or.inl (by simp), by simp only [Function.update_self]; exact iff_of_false (by omega) hz⟩
      obtain ⟨gf, tB, htB, hExB, hbf, hpivf, hLf, hcurf, hT2f, hT2iff_f⟩ := hBr
      have hdb10 : ∀ z : Fin n, sliceGet n db 10 z.val = if z = v then g R_L + 1 else sliceGet n d 10 z.val := by
        intro z
        rw [sliceGet_update_eq, sliceGet_update_ne (by omega) (by omega) (by omega)]
        by_cases hzv : z = v
        · subst hzv; simp
        · rw [if_neg (fun h => hzv (Fin.ext h)), if_neg hzv]
      have hcnt_drop : cntZeroSlice n db 10 + 1 = cntZeroSlice n d 10 := by
        have hda10 : cntZeroSlice n da 10 = cntZeroSlice n d 10 :=
          cntZeroSlice_congr (fun z => sliceGet_update_ne (by omega) (by omega) (by omega))
        have hv_da0 : sliceGet n da 10 v.val = 0 := by
          rw [sliceGet_update_ne (by omega) (by omega) (by omega)]; exact hv_zero
        rw [← hda10]
        exact cntZeroSlice_set_nz hv_da0 (by omega)
      refine ⟨gf, db, 2 + (1 + (2 + (2 + (2 + tB)))),
        execs_seq q1 (execs_seq q2 (execs_seq q3 (execs_seq q4 (execs_seq q5 hExB)))),
        ⟨hbf, hpivf, by omega, hT2f, by rw [hLf]; exact hcurf,
         fun i hi => by
           rw [hLf] at hi
           rw [sliceGet_update_ne (by omega) (by omega) (by omega), sliceGet_update_eq]
           by_cases hie : i = g R_L
           · subst hie; simp [v]
           · rw [if_neg hie]; exact hRcyc i (by omega),
         fun i j hi hj heq => by
           rw [hLf] at hi hj
           by_cases hiL : i = g R_L <;> by_cases hjL : j = g R_L
           · omega
           · subst hiL; exact absurd heq.symm ((hRpos v).1.mp hv_zero j (by omega))
           · subst hjL; exact absurd heq ((hRpos v).1.mp hv_zero i (by omega))
           · exact hDist i j (by omega) (by omega) heq,
         fun z => by
           rw [hdb10 z, hLf]
           by_cases hzv : z = v
           · subst hzv
             rw [if_pos rfl]
             refine ⟨⟨fun h => by omega, fun h => absurd rfl (h (g R_L) (by omega))⟩,
               fun _ => ⟨by omega, by simp [v]⟩⟩
           · rw [if_neg hzv]
             refine ⟨by
               rw [(hRpos z).1]
               constructor
               · intro h i hi
                 by_cases hiL : i = g R_L
                 · subst hiL; exact fun heq => hzv heq.symm
                 · exact h i (by omega)
               · intro h i hi; exact h i (by omega),
               fun hpos => let ⟨h1, h2⟩ := (hRpos z).2 hpos; ⟨by omega, h2⟩⟩,
         by rw [hLf]; exact hT2iff_f,
         fun k hk9 hk10 i hi => by
           rw [sliceGet_update_ne hk10.symm (by omega) hi, sliceGet_update_ne hk9.symm (by omega) hi,
             hMem k hk9 hk10 i hi]⟩, ?_⟩
      dsimp only [Φ2]
      omega
  · -- Loop 1 body
    intro g d ⟨hb, hT2, ⟨steps, hcur, hVis, hVisIff, hT2iff⟩, hMem⟩ hT2nz
    have hT2_1 : g R_T2 = 1 := by omega
    set v : Fin n := a^[steps] r0
    have hv_zero : sliceGet n d 8 v.val = 0 := hT2iff.mp hT2_1
    -- 1. VIS_A[cur] := 1
    have q1 := execs_storeArr (rBase := RB_VISA) (rIdx := R_CUR) (rVal := R_ONE) (w := w) (x := x) (g := g) (d := d)
      (by decide) (by rw [hb.2.2.2.2.2.2 8 (by omega) (by omega), hcur]; omega)
    rw [hb.2.2.2.2.2.2 8 (by omega) (by omega), hcur, hb.2.2.1] at q1
    set ga := Function.update g R_ADDR (8 * (2 * n + 1) + v.val)
    set da := Function.update d (8 * (2 * n + 1) + v.val) 1
    have hba : BaseRegs n ga := baseRegs_update hb (by decide)
    -- 2. cur := a(cur)
    have hga_cur : ga R_CUR = v.val := by simp [ga, hcur]
    have q2 := execs_readA_val (dst := R_CUR) (rV := R_CUR) (w := w) (a := a) (b := b) (g := ga) (d := da) (v := v)
      hba.2.2.1 hga_cur hw
    have hav : a v = a^[steps + 1] r0 := (Function.iterate_succ_apply' a steps r0).symm
    rw [hav] at q2
    set gb := Function.update (Function.update ga R_ADDR (1 + v.val)) R_CUR (a^[steps + 1] r0).val
    have hbb : BaseRegs n gb := baseRegs_update (baseRegs_update hba (by decide)) (by decide)
    -- 3. t1 := VIS_A[cur]
    have q3 := execs_loadArr (dst := R_T1) (rBase := RB_VISA) (rIdx := R_CUR) (w := w) (x := x) (g := gb) (d := da)
      (by rw [hbb.2.2.2.2.2.2 8 (by omega) (by omega), show gb R_CUR = (a^[steps + 1] r0).val by simp [gb]]; omega)
    rw [hbb.2.2.2.2.2.2 8 (by omega) (by omega), show gb R_CUR = (a^[steps + 1] r0).val by simp [gb]] at q3
    set gc := Function.update (Function.update gb R_ADDR (8 * (2 * n + 1) + (a^[steps + 1] r0).val)) R_T1
      (sliceGet n da 8 (a^[steps + 1] r0).val)
    have hbc : BaseRegs n gc := baseRegs_update (baseRegs_update hbb (by decide)) (by decide)
    -- 4. if t1 = 0 then t2 := 1 else t2 := 0
    have hBr : ∃ gf tB, tB ≤ 3 ∧
        Execs (compile (.ifZero R_T1 (copyReg R_T2 R_ONE) (setZero R_T2))) w x gc da gf da tB ∧
        BaseRegs n gf ∧ gf R_CUR = (a^[steps + 1] r0).val ∧ (gf R_T2 = 0 ∨ gf R_T2 = 1) ∧
        (gf R_T2 = 1 ↔ sliceGet n da 8 (a^[steps + 1] r0).val = 0) := by
      by_cases hz : sliceGet n da 8 (a^[steps + 1] r0).val = 0
      · have hgc_t1 : gc R_T1 = 0 := by simp [gc]; exact hz
        have b1 := execs_copyReg (dst := R_T2) (src := R_ONE) (w := w) (x := x) (g := gc) (d := da)
          hbc.2.2.2.2.1 (by rw [hbc.2.2.1]; omega)
        rw [hbc.2.2.1] at b1
        exact ⟨Function.update gc R_T2 1, 1 + 1, by omega,
          execs_ifZero_true hgc_t1 b1, baseRegs_update hbc (by decide),
          by simp [gc, gb], Or.inr (by simp), by simp only [Function.update_self]; exact iff_of_true trivial hz⟩
      · have hgc_t1 : gc R_T1 ≠ 0 := by simp [gc]; exact hz
        have b1 := execs_setZero (r := R_T2) (w := w) (x := x) (g := gc) (d := da) (by omega)
        exact ⟨Function.update gc R_T2 0, 1 + 1 + 1, by omega,
          execs_ifZero_false hgc_t1 hbc.2.2.2.2.1 b1, baseRegs_update hbc (by decide),
          by simp [gc, gb], Or.inl (by simp), by simp only [Function.update_self]; exact iff_of_false (by omega) hz⟩
    obtain ⟨gf, tB, htB, hExB, hbf, hcurf, hT2f, hT2iff_f⟩ := hBr
    have hda8 : ∀ z : Fin n, sliceGet n da 8 z.val = if z = v then 1 else sliceGet n d 8 z.val := by
      intro z
      rw [sliceGet_update_eq]
      by_cases hzv : z = v
      · subst hzv; simp
      · rw [if_neg (fun h => hzv (Fin.ext h)), if_neg hzv]
    have hcnt_drop : cntZeroSlice n da 8 + 1 = cntZeroSlice n d 8 :=
      cntZeroSlice_set_nz hv_zero (by omega)
    refine ⟨gf, da, 2 + (2 + (2 + tB)),
      execs_seq q1 (execs_seq q2 (execs_seq q3 hExB)),
      ⟨hbf, hT2f, ⟨steps + 1, hcurf,
        fun z => by rw [hda8 z]; split_ifs; exact Or.inr rfl; exact hVis z,
        fun z => by
          rw [hda8 z]
          by_cases hzv : z = v
          · subst hzv; simp only [↓reduceIte, true_iff]; exact ⟨steps, by omega, rfl⟩
          · rw [if_neg hzv, hVisIff z]
            constructor
            · rintro ⟨j, hj, heq⟩; exact ⟨j, by omega, heq⟩
            · rintro ⟨j, hj, heq⟩
              by_cases hjs : j = steps
              · subst hjs; exact absurd heq.symm hzv
              · exact ⟨j, by omega, heq⟩,
        hT2iff_f⟩,
       fun k hk8 i hi => by rw [sliceGet_update_ne hk8.symm (by omega) hi, hMem k hk8 i hi]⟩, ?_⟩
    dsimp only [Φ1]
    omega

/-! ### 3.6 Phase 5: Forward BFS from Pivot `r` (`stmtForwardBFS`) -/

private def stmtPushReach (rU : ℕ) : Stmt :=
  seqList [
    loadArr R_T1 RB_REACH rU,
    .ifZero R_T1 (seqList [
      storeArr RB_REACH rU R_ONE,
      storeArr RB_Q3 R_QTAIL rU,
      incReg R_QTAIL
    ]) .skip
  ]

private def FwdBFSInv {n : ℕ} (a b : Fin n → Fin n) (r : Fin n) (g d : ℕ → ℕ) : Prop :=
  BaseRegs n g ∧
  g R_QHEAD ≤ g R_QTAIL ∧ g R_QTAIL ≤ n ∧
  (∀ i < g R_QTAIL, sliceGet n d 12 i < n) ∧
  (∀ i j, i < g R_QTAIL → j < g R_QTAIL → sliceGet n d 12 i = sliceGet n d 12 j → i = j) ∧
  (∀ v : Fin n, (sliceGet n d 11 v.val = 0 ∨ sliceGet n d 11 v.val = 1) ∧
    (sliceGet n d 11 v.val = 1 ↔ ∃ i < g R_QTAIL, sliceGet n d 12 i = v.val)) ∧
  (∀ v : Fin n, sliceGet n d 11 v.val = 1 → ∃ u, apply a b u r = v) ∧
  (∀ (i : ℕ) (_hi : i < g R_QHEAD) (hi' : sliceGet n d 12 i < n),
    sliceGet n d 11 (a ⟨sliceGet n d 12 i, hi'⟩).val = 1 ∧
    sliceGet n d 11 (b ⟨sliceGet n d 12 i, hi'⟩).val = 1)

private lemma stmtPushReach_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n) (r u : Fin n)
    (hreach_u : ∃ w, apply a b w r = u) (g d : ℕ → ℕ) (hInv : FwdBFSInv a b r g d)
    (hgu : g R_U = u.val) (hgPiv : g R_PIVOT = r.val) (hgL : g R_L = Function.minimalPeriod a r) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g' d' t, t ≤ 8 ∧
      Execs (compile (stmtPushReach R_U)) w (encode a b) g d g' d' t ∧
      FwdBFSInv a b r g' d' ∧
      g' R_QHEAD = g R_QHEAD ∧ g R_QTAIL ≤ g' R_QTAIL ∧
      g' R_PIVOT = r.val ∧ g' R_L = Function.minimalPeriod a r ∧
      g' R_V = g R_V ∧ sliceGet n d' 11 u.val = 1 ∧
      (∀ z : Fin n, sliceGet n d 11 z.val = 1 → sliceGet n d' 11 z.val = 1) ∧
      (∀ i < g R_QTAIL, sliceGet n d' 12 i = sliceGet n d 12 i) ∧
      (∀ k, k ≠ 11 → k ≠ 12 → ∀ i < 2 * n + 1, sliceGet n d' k i = sliceGet n d k i) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  obtain ⟨hb, hqh_le, hqt_le, hQlt, hQinj, hVisIff, hVisReach, hPopClosed⟩ := hInv
  have p1 := execs_loadArr (dst := R_T1) (rBase := RB_REACH) (rIdx := R_U) (w := w) (x := x) (g := g) (d := d)
    (by rw [hb.2.2.2.2.2.2 11 (by omega) (by omega), hgu]; omega)
  rw [hb.2.2.2.2.2.2 11 (by omega) (by omega), hgu] at p1
  set g1 := Function.update (Function.update g R_ADDR (11 * (2 * n + 1) + u.val)) R_T1 (sliceGet n d 11 u.val)
  have hb1 : BaseRegs n g1 := baseRegs_update (baseRegs_update hb (by decide)) (by decide)
  rcases (hVisIff u).1 with hu0 | hu1
  · have hqt_lt : g R_QTAIL < n := by
      by_contra hge
      have hqeq : g R_QTAIL = n := by omega
      let fQ : Fin n → Fin n := fun i => ⟨sliceGet n d 12 i.val, hQlt i.val (by omega)⟩
      have hinj : Function.Injective fQ := fun i1 i2 heq =>
        Fin.ext (hQinj i1.val i2.val (by omega) (by omega) (congrArg Fin.val heq))
      obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj u
      have := (hVisIff u).2.mpr ⟨i.val, by omega, congrArg Fin.val hi⟩
      omega
    have q1 := execs_storeArr (rBase := RB_REACH) (rIdx := R_U) (rVal := R_ONE) (w := w) (x := x) (g := g1) (d := d)
      (by decide) (by rw [hb1.2.2.2.2.2.2 11 (by omega) (by omega), show g1 R_U = u.val by simp [g1, hgu]]; omega)
    rw [hb1.2.2.2.2.2.2 11 (by omega) (by omega), show g1 R_U = u.val by simp [g1, hgu], hb1.2.2.1] at q1
    set g2 := Function.update g1 R_ADDR (11 * (2 * n + 1) + u.val)
    set d1 := Function.update d (11 * (2 * n + 1) + u.val) 1
    have hb2 : BaseRegs n g2 := baseRegs_update hb1 (by decide)
    have q2 := execs_storeArr (rBase := RB_Q3) (rIdx := R_QTAIL) (rVal := R_U) (w := w) (x := x) (g := g2) (d := d1)
      (by decide) (by rw [hb2.2.2.2.2.2.2 12 (by omega) (by omega), show g2 R_QTAIL = g R_QTAIL by simp [g2, g1]]; omega)
    rw [hb2.2.2.2.2.2.2 12 (by omega) (by omega), show g2 R_QTAIL = g R_QTAIL by simp [g2, g1],
      show g2 R_U = u.val by simp [g2, g1, hgu]] at q2
    set g3 := Function.update g2 R_ADDR (12 * (2 * n + 1) + g R_QTAIL)
    set d2 := Function.update d1 (12 * (2 * n + 1) + g R_QTAIL) u.val
    have hb3 : BaseRegs n g3 := baseRegs_update hb2 (by decide)
    have q3 := execs_incReg (r := R_QTAIL) (w := w) (x := x) (g := g3) (d := d2)
      hb3.2.2.1 (by simp [g3, g2, g1]; omega)
    rw [show g3 R_QTAIL = g R_QTAIL by simp [g3, g2, g1]] at q3
    set g4 := Function.update g3 R_QTAIL (g R_QTAIL + 1)
    have hb4 : BaseRegs n g4 := baseRegs_update hb3 (by decide)
    have hVis_upd : ∀ z : Fin n, sliceGet n d2 11 z.val = if z = u then 1 else sliceGet n d 11 z.val := by
      intro z
      rw [sliceGet_update_ne (by omega) (by omega) (by omega), sliceGet_update_eq]
      by_cases hz : z = u
      · subst hz; simp
      · rw [if_neg (fun h => hz (Fin.ext h)), if_neg hz]
    have hQ_upd : ∀ i < 2 * n + 1, sliceGet n d2 12 i = if i = g R_QTAIL then u.val else sliceGet n d 12 i := by
      intro i hi
      rw [sliceGet_update_eq, sliceGet_update_ne (by omega) (by omega) hi]
    have hg1_t1 : g1 R_T1 = 0 := by simp [g1]; exact hu0
    refine ⟨g4, d2, 2 + (1 + (2 + (2 + 1))), by omega,
      execs_seq p1 (execs_ifZero_true hg1_t1 (execs_seq q1 (execs_seq q2 q3))),
      ⟨hb4, by simp [g4, g3, g2, g1]; omega, by simp [g4]; omega,
       fun i hi => by
         simp only [g4, Function.update_self] at hi
         rw [hQ_upd i (by omega)]; split_ifs
         · exact u.isLt
         · exact hQlt i (by omega),
       fun i j hi hj heq => by
         simp only [g4, Function.update_self] at hi hj
         rw [hQ_upd i (by omega), hQ_upd j (by omega)] at heq
         by_cases hiq : i = g R_QTAIL <;> by_cases hjq : j = g R_QTAIL
         · omega
         · rw [if_pos hiq, if_neg hjq] at heq; have := (hVisIff u).2.mpr ⟨j, by omega, heq.symm⟩; omega
         · rw [if_neg hiq, if_pos hjq] at heq; have := (hVisIff u).2.mpr ⟨i, by omega, heq⟩; omega
         · rw [if_neg hiq, if_neg hjq] at heq; exact hQinj i j (by omega) (by omega) heq,
       fun z => by
         rw [hVis_upd z]
         refine ⟨by split_ifs; exact Or.inr rfl; exact (hVisIff z).1, ?_⟩
         simp only [g4, Function.update_self]
         by_cases hz : z = u
         · subst hz; simp only [↓reduceIte, true_iff]
           exact ⟨g R_QTAIL, by omega, by rw [hQ_upd (g R_QTAIL) (by omega), if_pos rfl]⟩
         · rw [if_neg hz, (hVisIff z).2]
           constructor
           · rintro ⟨i, hi, heq⟩; exact ⟨i, by omega, by rw [hQ_upd i (by omega), if_neg (by omega)]; exact heq⟩
           · rintro ⟨i, hi, heq⟩
             rw [hQ_upd i (by omega)] at heq
             by_cases hiq : i = g R_QTAIL
             · rw [if_pos hiq] at heq; exact absurd (Fin.ext heq.symm) hz
             · rw [if_neg hiq] at heq; exact ⟨i, by omega, heq⟩,
       fun z hz => by
         rw [hVis_upd z] at hz
         by_cases hzu : z = u
         · subst hzu; exact hreach_u
         · rw [if_neg hzu] at hz; exact hVisReach z hz,
       fun i hi hi' => by
         have hi_lt : i < g R_QHEAD := by simpa [g4, g3, g2, g1] using hi
         have hqi : sliceGet n d2 12 i = sliceGet n d 12 i := by rw [hQ_upd i (by omega), if_neg (by omega)]
         have hveq : (⟨sliceGet n d2 12 i, hi'⟩ : Fin n) = ⟨sliceGet n d 12 i, hQlt i (by omega)⟩ := Fin.ext hqi
         rw [hveq, hVis_upd, hVis_upd]
         obtain ⟨ha1, hb1'⟩ := hPopClosed i hi_lt (hQlt i (by omega))
         exact ⟨by split_ifs; rfl; exact ha1, by split_ifs; rfl; exact hb1'⟩⟩,
      by simp [g4, g3, g2, g1], by simp [g4], by simp [g4, g3, g2, g1, hgPiv], by simp [g4, g3, g2, g1, hgL],
      by simp [g4, g3, g2, g1], by rw [hVis_upd u, if_pos rfl],
      fun z hz => by rw [hVis_upd z]; split_ifs; rfl; exact hz,
      fun i hi => by rw [hQ_upd i (by omega), if_neg (by omega)],
      fun k hk11 hk12 i hi => by
        rw [sliceGet_update_ne hk12.symm (by omega) hi, sliceGet_update_ne hk11.symm (by omega) hi]⟩
  · have hg1_t1 : g1 R_T1 ≠ 0 := by simp [g1]; omega
    refine ⟨g1, d, 2 + (1 + 0 + 1), by omega,
      execs_seq p1 (execs_ifZero_false hg1_t1 hb1.2.2.2.2.1 (execs_skip _ _ _ _)),
      ⟨hb1, by simpa [g1] using hqh_le, by simpa [g1] using hqt_le,
       by simpa [g1] using hQlt, by simpa [g1] using hQinj, by simpa [g1] using hVisIff,
       hVisReach, by simpa [g1] using hPopClosed⟩,
      by simp [g1], by simp [g1], by simp [g1, hgPiv], by simp [g1, hgL], by simp [g1], hu1,
      fun _ h => h, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

private def stmtForwardBFS : Stmt :=
  seqList [
    storeArr RB_REACH R_PIVOT R_ONE,
    setZero R_QHEAD,
    storeArr RB_Q3 R_ZERO R_PIVOT,
    copyReg R_QTAIL R_ONE,
    .whileLt R_QHEAD R_QTAIL (seqList [
      loadArr R_V RB_Q3 R_QHEAD,
      readA R_U R_V,
      stmtPushReach R_U,
      readB R_U R_V,
      stmtPushReach R_U,
      incReg R_QHEAD
    ])
  ]

private lemma stmtForwardBFS_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n) (r : Fin n)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀)
    (hgPiv : g₀ R_PIVOT = r.val) (hgL : g₀ R_L = Function.minimalPeriod a r)
    (hRest0 : ∀ k, 11 ≤ k → k ≤ 15 → ∀ i < 2 * n + 1, sliceGet n d₀ k i = 0) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 40 * n + 20 ∧
      Execs (compile stmtForwardBFS) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧ g₁ R_PIVOT = r.val ∧ g₁ R_L = Function.minimalPeriod a r ∧
      (∀ y : Fin n, (sliceGet n d₁ 11 y.val = 0 ∨ sliceGet n d₁ 11 y.val = 1) ∧
        (sliceGet n d₁ 11 y.val = 1 ↔ ∃ u, apply a b u r = y)) ∧
      (∀ k, k ≠ 11 → k ≠ 12 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = sliceGet n d₀ k i) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have s1 := execs_storeArr (rBase := RB_REACH) (rIdx := R_PIVOT) (rVal := R_ONE) (w := w) (x := x) (g := g₀) (d := d₀)
    (by decide) (by rw [hb₀.2.2.2.2.2.2 11 (by omega) (by omega), hgPiv]; omega)
  rw [hb₀.2.2.2.2.2.2 11 (by omega) (by omega), hgPiv, hb₀.2.2.1] at s1
  set g1 := Function.update g₀ R_ADDR (11 * (2 * n + 1) + r.val)
  set d1 := Function.update d₀ (11 * (2 * n + 1) + r.val) 1
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  have s2 := execs_setZero (r := R_QHEAD) (w := w) (x := x) (g := g1) (d := d1) (by omega)
  set g2 := Function.update g1 R_QHEAD 0
  have hb2 : BaseRegs n g2 := baseRegs_update hb1 (by decide)
  have s3 := execs_storeArr (rBase := RB_Q3) (rIdx := R_ZERO) (rVal := R_PIVOT) (w := w) (x := x) (g := g2) (d := d1)
    (by decide) (by rw [hb2.2.2.2.2.2.2 12 (by omega) (by omega), hb2.2.2.2.2.1]; omega)
  rw [hb2.2.2.2.2.2.2 12 (by omega) (by omega), hb2.2.2.2.2.1, show g2 R_PIVOT = r.val by simp [g2, g1, hgPiv]] at s3
  set g3 := Function.update g2 R_ADDR (12 * (2 * n + 1) + 0)
  set d2 := Function.update d1 (12 * (2 * n + 1) + 0) r.val
  have hb3 : BaseRegs n g3 := baseRegs_update hb2 (by decide)
  have s4 := execs_copyReg (dst := R_QTAIL) (src := R_ONE) (w := w) (x := x) (g := g3) (d := d2)
    hb3.2.2.2.2.1 (by rw [hb3.2.2.1]; omega)
  rw [hb3.2.2.1] at s4
  set g4 := Function.update g3 R_QTAIL 1
  have hb4 : BaseRegs n g4 := baseRegs_update hb3 (by decide)
  have hVis_d2 : ∀ z : Fin n, sliceGet n d2 11 z.val = if z = r then 1 else 0 := by
    intro z
    rw [sliceGet_update_ne (by omega) (by omega) (by omega), sliceGet_update_eq,
      hRest0 11 (by omega) (by omega) z.val (by omega)]
    by_cases hz : z = r
    · subst hz; simp
    · rw [if_neg (fun h => hz (Fin.ext h)), if_neg hz]
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    FwdBFSInv a b r g d ∧
    g R_PIVOT = r.val ∧ g R_L = Function.minimalPeriod a r ∧
    sliceGet n d 11 r.val = 1 ∧
    (∀ k, k ≠ 11 → k ≠ 12 → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d₀ k i)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g _ => 30 * (n - g R_QHEAD)
  have hInv0 : Inv g4 d2 := by
    refine ⟨⟨hb4, by simp [g4, g3, g2], by simp [g4]; have := r.isLt; omega,
      fun i hi => by
        simp only [g4, Function.update_self] at hi
        have hi0 : i = 0 := by omega
        subst hi0; rw [sliceGet_update_eq, if_pos rfl]; exact r.isLt,
      fun i j hi hj _ => by simp only [g4, Function.update_self] at hi hj; omega,
      fun z => by
        rw [hVis_d2 z]
        refine ⟨by split_ifs <;> simp, ?_⟩
        simp only [g4, Function.update_self]
        by_cases hz : z = r
        · subst hz; simp only [↓reduceIte, true_iff]
          exact ⟨0, by omega, by rw [sliceGet_update_eq, if_pos rfl]⟩
        · rw [if_neg hz]
          exact ⟨fun h => by omega, fun ⟨i, hi, heq⟩ => by
            have hi0 : i = 0 := by omega
            subst hi0; rw [sliceGet_update_eq, if_pos rfl] at heq
            exact absurd (Fin.ext heq.symm) hz⟩,
      fun z hz => by
        rw [hVis_d2 z] at hz
        by_cases hzr : z = r
        · subst hzr; exact ⟨[], rfl⟩
        · rw [if_neg hzr] at hz; omega,
      fun i hi => by simp [g4, g3, g2] at hi⟩,
      by simp [g4, g3, g2, g1, hgPiv], by simp [g4, g3, g2, g1, hgL],
      by rw [hVis_d2 r, if_pos rfl],
      fun k hk11 hk12 i hi => by
        rw [sliceGet_update_ne hk12.symm (by omega) hi, sliceGet_update_ne hk11.symm (by omega) hi]⟩
  have hLoop := execs_whileLt R_QHEAD R_QTAIL
    (seqList [
      loadArr R_V RB_Q3 R_QHEAD,
      readA R_U R_V,
      stmtPushReach R_U,
      readB R_U R_V,
      stmtPushReach R_U,
      incReg R_QHEAD
    ]) w x Inv Φ (fun _ _ h => h.1.1.2.2.2.2.1) ?_ g4 d2 hInv0
  · obtain ⟨gf, df, tL, hExL, ⟨hBFSf, hpivf, hLf, hr1, hMemf⟩, hge, htL⟩ := hLoop
    have hqeq : gf R_QHEAD = gf R_QTAIL := by have := hBFSf.2.1; omega
    have hClosed : ∀ v : Fin n, sliceGet n df 11 v.val = 1 →
        sliceGet n df 11 (a v).val = 1 ∧ sliceGet n df 11 (b v).val = 1 := by
      intro v hv
      obtain ⟨i, hi, hqi⟩ := (hBFSf.2.2.2.2.2.1 v).2.mp hv
      have hveq : v = ⟨sliceGet n df 12 i, hBFSf.2.2.2.1 i hi⟩ := Fin.ext hqi.symm
      rw [hveq]
      exact hBFSf.2.2.2.2.2.2.2 i (by omega) (hBFSf.2.2.2.1 i hi)
    have hPhi0 : Φ g4 d2 = 30 * n := by dsimp only [Φ]; simp [g4, g3, g2]
    refine ⟨gf, df, 2 + (1 + (2 + (1 + tL))), by omega,
      execs_seq s1 (execs_seq s2 (execs_seq s3 (execs_seq s4 hExL))),
      hBFSf.1, hpivf, hLf,
      fun y => ⟨(hBFSf.2.2.2.2.2.1 y).1,
        ⟨hBFSf.2.2.2.2.2.2.1 y, fun hr => fwd_closed_reach (fun z => sliceGet n df 11 z.val = 1) hClosed hr1 hr⟩⟩,
      hMemf⟩
  · intro g d ⟨hBFS, hpiv, hL, hr1, hMem⟩ hlt
    obtain ⟨hb, hqh_le, hqt_le, hQlt, hQinj, hVisIff, hVisReach, hPopClosed⟩ := hBFS
    have hv_lt : sliceGet n d 12 (g R_QHEAD) < n := hQlt (g R_QHEAD) hlt
    set v : Fin n := ⟨sliceGet n d 12 (g R_QHEAD), hv_lt⟩
    have hv_val : v.val = sliceGet n d 12 (g R_QHEAD) := rfl
    have hv_reach : ∃ u, apply a b u r = v := hVisReach v ((hVisIff v).2.mpr ⟨g R_QHEAD, hlt, hv_val⟩)
    have hav_reach : ∃ u, apply a b u r = a v := by
      obtain ⟨u, hu⟩ := hv_reach
      exact ⟨u ++ [false], by rw [follow, hu]; rfl⟩
    have hbv_reach : ∃ u, apply a b u r = b v := by
      obtain ⟨u, hu⟩ := hv_reach
      exact ⟨u ++ [true], by rw [follow, hu]; rfl⟩
    -- 1. v := Q3[qHead]
    have p1 := execs_loadArr (dst := R_V) (rBase := RB_Q3) (rIdx := R_QHEAD) (w := w) (x := x) (g := g) (d := d)
      (by rw [hb.2.2.2.2.2.2 12 (by omega) (by omega)]; omega)
    rw [hb.2.2.2.2.2.2 12 (by omega) (by omega)] at p1
    set g1 := Function.update (Function.update g R_ADDR (12 * (2 * n + 1) + g R_QHEAD)) R_V v.val
    have hb1 : BaseRegs n g1 := baseRegs_update (baseRegs_update hb (by decide)) (by decide)
    -- 2. u := a(v)
    have hg1_v : g1 R_V = v.val := by simp [g1]
    have p2 := execs_readA_val (dst := R_U) (rV := R_V) (w := w) (a := a) (b := b) (g := g1) (d := d) (v := v)
      hb1.2.2.1 hg1_v hw
    set g2 := Function.update (Function.update g1 R_ADDR (1 + v.val)) R_U (a v).val
    have hb2 : BaseRegs n g2 := baseRegs_update (baseRegs_update hb1 (by decide)) (by decide)
    have hInv2 : FwdBFSInv a b r g2 d :=
      ⟨hb2, by simpa [g2, g1] using hqh_le, by simpa [g2, g1] using hqt_le,
       by simpa [g2, g1] using hQlt, by simpa [g2, g1] using hQinj,
       by simpa [g2, g1] using hVisIff, hVisReach, by simpa [g2, g1] using hPopClosed⟩
    -- 3. push a(v)
    obtain ⟨g3, d3, tA, htA, p3, hInv3, hqh3, hqt3, hpiv3, hL3, hv3, hav3, hmono3, hQpref3, hMem3⟩ :=
      stmtPushReach_spec hB a b r (a v) hav_reach g2 d hInv2 (by simp [g2])
        (by simp [g2, g1, hpiv]) (by simp [g2, g1, hL])
    -- 4. u := b(v)
    have hg3_v : g3 R_V = v.val := hv3.trans (by simp [g2, g1])
    have p4 := execs_readB_val (dst := R_U) (rV := R_V) (w := w) (a := a) (b := b) (g := g3) (d := d3) (v := v)
      hInv3.1.2.2.2.2.2.1 hg3_v hw
    set g4' := Function.update (Function.update g3 R_ADDR (n + 1 + v.val)) R_U (b v).val
    have hb4' : BaseRegs n g4' := baseRegs_update (baseRegs_update hInv3.1 (by decide)) (by decide)
    have hInv4' : FwdBFSInv a b r g4' d3 :=
      ⟨hb4', by simpa [g4'] using hInv3.2.1, by simpa [g4'] using hInv3.2.2.1,
       by simpa [g4'] using hInv3.2.2.2.1, by simpa [g4'] using hInv3.2.2.2.2.1,
       by simpa [g4'] using hInv3.2.2.2.2.2.1, hInv3.2.2.2.2.2.2.1,
       by simpa [g4'] using hInv3.2.2.2.2.2.2.2⟩
    -- 5. push b(v)
    obtain ⟨g5, d5, tB, htB, p5, hInv5, hqh5, hqt5, hpiv5, hL5, _, hbv5, hmono5, hQpref5, hMem5⟩ :=
      stmtPushReach_spec hB a b r (b v) hbv_reach g4' d3 hInv4' (by simp [g4'])
        (by simp [g4', hpiv3]) (by simp [g4', hL3])
    -- 6. qHead += 1
    have hqh5_eq : g5 R_QHEAD = g R_QHEAD := hqh5.trans (by simp [g4', hqh3, g2, g1])
    have p6 := execs_incReg (r := R_QHEAD) (w := w) (x := x) (g := g5) (d := d5)
      hInv5.1.2.2.1 (by rw [hqh5_eq]; omega)
    rw [hqh5_eq] at p6
    set g6 := Function.update g5 R_QHEAD (g R_QHEAD + 1)
    have hb6 : BaseRegs n g6 := baseRegs_update hInv5.1 (by decide)
    have hg2_qt : g2 R_QTAIL = g R_QTAIL := by simp [g2, g1]
    have hg4'_qt : g4' R_QTAIL = g3 R_QTAIL := by simp [g4']
    have hqt5_ge : g R_QHEAD + 1 ≤ g5 R_QTAIL := by omega
    have hQhead_eq : sliceGet n d5 12 (g R_QHEAD) = v.val :=
      (hQpref5 (g R_QHEAD) (by omega)).trans ((hQpref3 (g R_QHEAD) (by omega)).trans hv_val.symm)
    refine ⟨g6, d5, 2 + (2 + (tA + (2 + (tB + 1)))),
      execs_seq p1 (execs_seq p2 (execs_seq p3 (execs_seq p4 (execs_seq p5 p6)))),
      ⟨⟨hb6, by simp [g6]; exact hqt5_ge, by simpa [g6] using hInv5.2.2.1,
        by simpa [g6] using hInv5.2.2.2.1, by simpa [g6] using hInv5.2.2.2.2.1,
        by simpa [g6] using hInv5.2.2.2.2.2.1, hInv5.2.2.2.2.2.2.1,
        fun i hi hi' => by
          simp only [g6, Function.update_self] at hi
          by_cases hilt : i < g R_QHEAD
          · exact hInv5.2.2.2.2.2.2.2 i (by omega) hi'
          · have hieq : i = g R_QHEAD := by omega
            subst hieq
            have hveq : (⟨sliceGet n d5 12 (g R_QHEAD), hi'⟩ : Fin n) = v := Fin.ext hQhead_eq
            rw [hveq]
            exact ⟨hmono5 (a v) hav3, hbv5⟩⟩,
       by simp [g6, hpiv5], by simp [g6, hL5], hmono5 r (hmono3 r hr1),
       fun k hk11 hk12 i hi => (hMem5 k hk11 hk12 i hi).trans ((hMem3 k hk11 hk12 i hi).trans (hMem k hk11 hk12 i hi))⟩, ?_⟩
    dsimp only [Φ]
    simp only [g6, Function.update_self]
    omega

/-! ### 3.7 Phase 6 Subroutines: Euclid GCD, CMIN Init/Pass1, and Pass2 Marking -/

private def stmtEuclid : Stmt :=
  seqList [
    copyReg R_X R_L,
    copyReg R_Y R_M,
    .whileNz R_Y (seqList [
      .instr (.op .mod R_T1 R_X R_Y),
      copyReg R_X R_Y,
      copyReg R_Y R_T1
    ]),
    copyReg R_G R_X
  ]

private lemma stmtEuclid_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀)
    (hL_le : g₀ R_L ≤ n) (hM_pos : 0 < g₀ R_M) (hM_le : g₀ R_M ≤ n) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ t, t ≤ 10 * g₀ R_M + 5 ∧
      Execs (compile stmtEuclid) w (encode a b) g₀ d₀ g₁ d₀ t ∧
      BaseRegs n g₁ ∧
      g₁ R_G = Nat.gcd (g₀ R_L) (g₀ R_M) ∧
      0 < g₁ R_G ∧ g₁ R_G ≤ g₀ R_M ∧
      g₁ R_I = g₀ R_I ∧ g₁ R_PIVOT = g₀ R_PIVOT ∧ g₁ R_L = g₀ R_L ∧ g₁ R_M = g₀ R_M := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have s1 := execs_copyReg (dst := R_X) (src := R_L) (w := w) (x := x) (g := g₀) (d := d₀)
    hb₀.2.2.2.2.1 (by omega)
  set g1 := Function.update g₀ R_X (g₀ R_L)
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  have s2 := execs_copyReg (dst := R_Y) (src := R_M) (w := w) (x := x) (g := g1) (d := d₀)
    hb1.2.2.2.2.1 (by simp [g1]; omega)
  rw [show g1 R_M = g₀ R_M by simp [g1]] at s2
  set g2 := Function.update g1 R_Y (g₀ R_M)
  have hb2 : BaseRegs n g2 := baseRegs_update hb1 (by decide)
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    d = d₀ ∧ BaseRegs n g ∧ g R_X ≤ n ∧ g R_Y ≤ n ∧
    Nat.gcd (g R_X) (g R_Y) = Nat.gcd (g₀ R_L) (g₀ R_M) ∧
    g R_I = g₀ R_I ∧ g R_PIVOT = g₀ R_PIVOT ∧ g R_L = g₀ R_L ∧ g R_M = g₀ R_M
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g _ => 10 * g R_Y
  have hInv0 : Inv g2 d₀ :=
    ⟨rfl, hb2, by simp [g2, g1]; exact hL_le, by simp [g2]; exact hM_le,
     by simp [g2, g1], by simp [g2, g1], by simp [g2, g1], by simp [g2, g1], by simp [g2, g1]⟩
  have hLoop := execs_whileNz R_Y
    (seqList [.instr (.op .mod R_T1 R_X R_Y), copyReg R_X R_Y, copyReg R_Y R_T1])
    w x Inv Φ (fun _ _ h => h.2.1.2.2.2.2.1) ?_ g2 d₀ hInv0
  · obtain ⟨g3, d3, tL, hExL, ⟨hd3, hb3, hx3, _, hgcd3, hgI3, hgP3, hgL3, hgM3⟩, hy0, htL⟩ := hLoop
    rw [hd3] at hExL
    have hX_eq : g3 R_X = Nat.gcd (g₀ R_L) (g₀ R_M) := by
      simpa [hy0] using hgcd3
    have s3 := execs_copyReg (dst := R_G) (src := R_X) (w := w) (x := x) (g := g3) (d := d₀)
      hb3.2.2.2.2.1 (by omega)
    set g4 := Function.update g3 R_G (g3 R_X)
    have hGpos : 0 < Nat.gcd (g₀ R_L) (g₀ R_M) := Nat.gcd_pos_of_pos_right _ hM_pos
    have hGle : Nat.gcd (g₀ R_L) (g₀ R_M) ≤ g₀ R_M := Nat.le_of_dvd hM_pos (Nat.gcd_dvd_right _ _)
    have hPhi0 : Φ g2 d₀ = 10 * g₀ R_M := by dsimp only [Φ]; simp [g2]
    refine ⟨g4, 1 + (1 + (tL + 1)), by omega,
      execs_seq s1 (execs_seq s2 (execs_seq hExL s3)),
      baseRegs_update hb3 (by decide), by simp only [g4, Function.update_self, hX_eq],
      by simp only [g4, Function.update_self, hX_eq]; exact hGpos,
      by simp only [g4, Function.update_self, hX_eq]; exact hGle,
      by simp [g4, hgI3], by simp [g4, hgP3], by simp [g4, hgL3], by simp [g4, hgM3]⟩
  · intro g d ⟨hd, hb, hx_le, hy_le, hgcd, hgI, hgP, hgL, hgM⟩ hy_nz
    rw [hd]
    have hy_pos : 0 < g R_Y := by omega
    have hmod_lt : g R_X % g R_Y < g R_Y := Nat.mod_lt _ hy_pos
    have p1 := execs_mod (dst := R_T1) (r₁ := R_X) (r₂ := R_Y) (w := w) (x := x) (g := g) (d := d₀)
    set ga := Function.update g R_T1 (g R_X % g R_Y)
    have hba : BaseRegs n ga := baseRegs_update hb (by decide)
    have p2 := execs_copyReg (dst := R_X) (src := R_Y) (w := w) (x := x) (g := ga) (d := d₀)
      hba.2.2.2.2.1 (by simp [ga]; omega)
    rw [show ga R_Y = g R_Y by simp [ga]] at p2
    set gb := Function.update ga R_X (g R_Y)
    have hbb : BaseRegs n gb := baseRegs_update hba (by decide)
    have p3 := execs_copyReg (dst := R_Y) (src := R_T1) (w := w) (x := x) (g := gb) (d := d₀)
      hbb.2.2.2.2.1 (by simp [gb, ga]; omega)
    rw [show gb R_T1 = g R_X % g R_Y by simp [gb, ga]] at p3
    set gc := Function.update gb R_Y (g R_X % g R_Y)
    have hgcd' : Nat.gcd (g R_Y) (g R_X % g R_Y) = Nat.gcd (g₀ R_L) (g₀ R_M) := by
      rw [← hgcd, Nat.gcd_comm (g R_X) (g R_Y), Nat.gcd_rec (g R_Y) (g R_X), Nat.gcd_comm]
    refine ⟨gc, d₀, 1 + (1 + 1), execs_seq p1 (execs_seq p2 p3),
      ⟨rfl, baseRegs_update hbb (by decide), by simp [gc, gb]; exact hy_le,
       by simp [gc]; omega, by simp [gc, gb, hgcd'],
       by simp [gc, gb, ga, hgI], by simp [gc, gb, ga, hgP],
       by simp [gc, gb, ga, hgL], by simp [gc, gb, ga, hgM]⟩, ?_⟩
    dsimp only [Φ]
    simp only [gc, Function.update_self]
    omega

private def stmtInitCMin : Stmt :=
  seqList [
    setZero R_J,
    .whileLt R_J R_G (seqList [
      storeArr RB_CMIN R_J R_N,
      incReg R_J
    ])
  ]

private lemma stmtInitCMin_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀) (hG_le : g₀ R_G ≤ n) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 10 * g₀ R_G + 4 ∧
      Execs (compile stmtInitCMin) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧
      g₁ R_I = g₀ R_I ∧ g₁ R_PIVOT = g₀ R_PIVOT ∧ g₁ R_L = g₀ R_L ∧
      g₁ R_M = g₀ R_M ∧ g₁ R_G = g₀ R_G ∧
      (∀ rem < g₀ R_G, sliceGet n d₁ 15 rem = n) ∧
      (∀ k, k ≠ 15 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = sliceGet n d₀ k i) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have s1 := execs_setZero (r := R_J) (w := w) (x := x) (g := g₀) (d := d₀) (by omega)
  set g1 := Function.update g₀ R_J 0
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    BaseRegs n g ∧ g R_J ≤ g₀ R_G ∧
    g R_I = g₀ R_I ∧ g R_PIVOT = g₀ R_PIVOT ∧ g R_L = g₀ R_L ∧ g R_M = g₀ R_M ∧ g R_G = g₀ R_G ∧
    (∀ rem < g R_J, sliceGet n d 15 rem = n) ∧
    (∀ k, k ≠ 15 → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d₀ k i)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g _ => 10 * (g₀ R_G - g R_J)
  have hInv0 : Inv g1 d₀ :=
    ⟨hb1, by simp [g1], by simp [g1], by simp [g1], by simp [g1], by simp [g1], by simp [g1],
     fun _ h => by simp [g1] at h, fun _ _ _ _ => rfl⟩
  have hLoop := execs_whileLt R_J R_G (seqList [storeArr RB_CMIN R_J R_N, incReg R_J])
    w x Inv Φ (fun _ _ h => h.1.2.2.2.2.1) ?_ g1 d₀ hInv0
  · obtain ⟨gf, df, tL, hExL, ⟨hbf, hjle, hgI, hgP, hgL, hgM, hgG, hCmin, hMem⟩, hge, htL⟩ := hLoop
    have hj_eq : gf R_J = g₀ R_G := by omega
    have hPhi0 : Φ g1 d₀ = 10 * g₀ R_G := by dsimp only [Φ]; simp [g1]
    exact ⟨gf, df, 1 + tL, by omega, execs_seq s1 hExL, hbf, hgI, hgP, hgL, hgM, hgG,
      by simpa [hj_eq] using hCmin, hMem⟩
  · intro g d ⟨hb, hjle, hgI, hgP, hgL, hgM, hgG, hCmin, hMem⟩ hlt
    have hj_lt : g R_J < g₀ R_G := by omega
    have p1 := execs_storeArr (rBase := RB_CMIN) (rIdx := R_J) (rVal := R_N) (w := w) (x := x) (g := g) (d := d)
      (by decide) (by rw [hb.2.2.2.2.2.2 15 (by omega) (by omega)]; omega)
    rw [hb.2.2.2.2.2.2 15 (by omega) (by omega), hb.2.1] at p1
    set ga := Function.update g R_ADDR (15 * (2 * n + 1) + g R_J)
    set da := Function.update d (15 * (2 * n + 1) + g R_J) n
    have hba : BaseRegs n ga := baseRegs_update hb (by decide)
    have p2 := execs_incReg (r := R_J) (w := w) (x := x) (g := ga) (d := da)
      hba.2.2.1 (by simp [ga]; omega)
    rw [show ga R_J = g R_J by simp [ga]] at p2
    set gb := Function.update ga R_J (g R_J + 1)
    refine ⟨gb, da, 2 + 1, execs_seq p1 p2,
      ⟨baseRegs_update hba (by decide), by simp [gb]; omega,
       by simp [gb, ga, hgI], by simp [gb, ga, hgP], by simp [gb, ga, hgL],
       by simp [gb, ga, hgM], by simp [gb, ga, hgG],
       fun rem hrem => by
         simp only [gb, Function.update_self] at hrem
         rw [sliceGet_update_eq]
         by_cases hr : rem = g R_J
         · subst hr; simp
         · rw [if_neg hr]; exact hCmin rem (by omega),
       fun k hk i hi => by rw [sliceGet_update_ne hk.symm (by omega) hi, hMem k hk i hi]⟩, ?_⟩
    dsimp only [Φ]
    simp only [gb, Function.update_self]
    omega

private def stmtPass1CMin : Stmt :=
  seqList [
    setZero R_J,
    .whileLt R_J R_M (seqList [
      loadArr R_V RB_CYC R_J,
      .instr (.op .mod R_REM R_J R_G),
      loadArr R_VAL RB_CMIN R_REM,
      .ifLt R_V R_VAL (storeArr RB_CMIN R_REM R_V) .skip,
      incReg R_J
    ])
  ]

private lemma stmtPass1CMin_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (cStart : Fin n) (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀)
    (hM_pos : 0 < g₀ R_M) (hM_le : g₀ R_M ≤ n)
    (hG_pos : 0 < g₀ R_G) (hG_le : g₀ R_G ≤ g₀ R_M)
    (hCyc : ∀ j < g₀ R_M, sliceGet n d₀ 14 j = (a^[j] cStart).val)
    (hCMin0 : ∀ rem < g₀ R_G, sliceGet n d₀ 15 rem = n) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 20 * g₀ R_M + 4 ∧
      Execs (compile stmtPass1CMin) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧
      g₁ R_I = g₀ R_I ∧ g₁ R_PIVOT = g₀ R_PIVOT ∧ g₁ R_L = g₀ R_L ∧
      g₁ R_M = g₀ R_M ∧ g₁ R_G = g₀ R_G ∧
      (∀ rem < g₀ R_G,
        (∀ k < g₀ R_M, k % g₀ R_G = rem → sliceGet n d₁ 15 rem ≤ (a^[k] cStart).val) ∧
        (∃ k < g₀ R_M, k % g₀ R_G = rem ∧ sliceGet n d₁ 15 rem = (a^[k] cStart).val)) ∧
      (∀ k, k ≠ 15 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = sliceGet n d₀ k i) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have s1 := execs_setZero (r := R_J) (w := w) (x := x) (g := g₀) (d := d₀) (by omega)
  set g1 := Function.update g₀ R_J 0
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    BaseRegs n g ∧ g R_J ≤ g₀ R_M ∧
    g R_I = g₀ R_I ∧ g R_PIVOT = g₀ R_PIVOT ∧ g R_L = g₀ R_L ∧ g R_M = g₀ R_M ∧ g R_G = g₀ R_G ∧
    (∀ rem < g₀ R_G,
      (∀ k < g R_J, k % g₀ R_G = rem → sliceGet n d 15 rem ≤ (a^[k] cStart).val) ∧
      (sliceGet n d 15 rem = n ∨ ∃ k < g R_J, k % g₀ R_G = rem ∧ sliceGet n d 15 rem = (a^[k] cStart).val)) ∧
    (∀ k, k ≠ 15 → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d₀ k i)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g _ => 20 * (g₀ R_M - g R_J)
  have hInv0 : Inv g1 d₀ :=
    ⟨hb1, by simp [g1], by simp [g1], by simp [g1], by simp [g1], by simp [g1], by simp [g1],
     fun rem hrem => ⟨fun k hk => by simp [g1] at hk, Or.inl (hCMin0 rem hrem)⟩,
     fun _ _ _ _ => rfl⟩
  have hLoop := execs_whileLt R_J R_M
    (seqList [
      loadArr R_V RB_CYC R_J,
      .instr (.op .mod R_REM R_J R_G),
      loadArr R_VAL RB_CMIN R_REM,
      .ifLt R_V R_VAL (storeArr RB_CMIN R_REM R_V) .skip,
      incReg R_J
    ]) w x Inv Φ (fun _ _ h => h.1.2.2.2.2.1) ?_ g1 d₀ hInv0
  · obtain ⟨gf, df, tL, hExL, ⟨hbf, hjle, hgI, hgP, hgL, hgM, hgG, hCmin, hMem⟩, hge, htL⟩ := hLoop
    have hj_eq : gf R_J = g₀ R_M := by omega
    have hPhi0 : Φ g1 d₀ = 20 * g₀ R_M := by dsimp only [Φ]; simp [g1]
    refine ⟨gf, df, 1 + tL, by omega, execs_seq s1 hExL, hbf, hgI, hgP, hgL, hgM, hgG, ?_, hMem⟩
    intro rem hrem
    obtain ⟨hle, hor⟩ := hCmin rem hrem
    rw [hj_eq] at hle hor
    refine ⟨hle, ?_⟩
    rcases hor with hn_eq | hex
    · have hle_rem := hle rem (by omega) (Nat.mod_eq_of_lt hrem)
      have := (a^[rem] cStart).isLt
      omega
    · exact hex
  · intro g d ⟨hb, hjle, hgI, hgP, hgL, hgM, hgG, hCmin, hMem⟩ hlt
    have hj_lt : g R_J < g₀ R_M := by omega
    set y : Fin n := a^[g R_J] cStart
    have hcyc_j : sliceGet n d 14 (g R_J) = y.val :=
      (hMem 14 (by omega) (g R_J) (by omega)).trans (hCyc (g R_J) hj_lt)
    -- 1. v := CYC[j]
    have p1 := execs_loadArr (dst := R_V) (rBase := RB_CYC) (rIdx := R_J) (w := w) (x := x) (g := g) (d := d)
      (by rw [hb.2.2.2.2.2.2 14 (by omega) (by omega)]; omega)
    rw [hb.2.2.2.2.2.2 14 (by omega) (by omega)] at p1
    have hd14 : d (14 * (2 * n + 1) + g R_J) = y.val := hcyc_j
    rw [hd14] at p1
    set ga := Function.update (Function.update g R_ADDR (14 * (2 * n + 1) + g R_J)) R_V y.val
    have hba : BaseRegs n ga := baseRegs_update (baseRegs_update hb (by decide)) (by decide)
    -- 2. rem := j % g
    have p2 := execs_mod (dst := R_REM) (r₁ := R_J) (r₂ := R_G) (w := w) (x := x) (g := ga) (d := d)
    rw [show ga R_J = g R_J by simp [ga], show ga R_G = g₀ R_G by simp [ga, hgG]] at p2
    set rem := g R_J % g₀ R_G
    have hrem_lt : rem < g₀ R_G := Nat.mod_lt _ hG_pos
    set gb := Function.update ga R_REM rem
    have hbb : BaseRegs n gb := baseRegs_update hba (by decide)
    -- 3. val := CMIN[rem]
    have p3 := execs_loadArr (dst := R_VAL) (rBase := RB_CMIN) (rIdx := R_REM) (w := w) (x := x) (g := gb) (d := d)
      (by rw [hbb.2.2.2.2.2.2 15 (by omega) (by omega), show gb R_REM = rem by simp [gb]]; omega)
    rw [hbb.2.2.2.2.2.2 15 (by omega) (by omega), show gb R_REM = rem by simp [gb]] at p3
    set gc := Function.update (Function.update gb R_ADDR (15 * (2 * n + 1) + rem)) R_VAL (sliceGet n d 15 rem)
    have hbc : BaseRegs n gc := baseRegs_update (baseRegs_update hbb (by decide)) (by decide)
    -- 4. if v < val then CMIN[rem] := v else skip
    have hBr : ∃ gd d' tB, tB ≤ 3 ∧
        Execs (compile (.ifLt R_V R_VAL (storeArr RB_CMIN R_REM R_V) .skip)) w x gc d gd d' tB ∧
        BaseRegs n gd ∧ gd R_J = g R_J ∧
        gd R_I = g₀ R_I ∧ gd R_PIVOT = g₀ R_PIVOT ∧ gd R_L = g₀ R_L ∧ gd R_M = g₀ R_M ∧ gd R_G = g₀ R_G ∧
        (∀ r' < g₀ R_G, sliceGet n d' 15 r' = if r' = rem then min y.val (sliceGet n d 15 rem) else sliceGet n d 15 r') ∧
        (∀ k, k ≠ 15 → ∀ i < 2 * n + 1, sliceGet n d' k i = sliceGet n d₀ k i) := by
      by_cases hlt_v : y.val < sliceGet n d 15 rem
      · have hgc_lt : gc R_V < gc R_VAL := by simp [gc, gb, ga]; exact hlt_v
        have q1 := execs_storeArr (rBase := RB_CMIN) (rIdx := R_REM) (rVal := R_V) (w := w) (x := x) (g := gc) (d := d)
          (by decide) (by rw [hbc.2.2.2.2.2.2 15 (by omega) (by omega), show gc R_REM = rem by simp [gc, gb]]; omega)
        rw [hbc.2.2.2.2.2.2 15 (by omega) (by omega), show gc R_REM = rem by simp [gc, gb],
          show gc R_V = y.val by simp [gc, gb, ga]] at q1
        refine ⟨Function.update gc R_ADDR (15 * (2 * n + 1) + rem),
          Function.update d (15 * (2 * n + 1) + rem) y.val, 1 + 2, by omega,
          execs_ifLt_true hgc_lt q1, baseRegs_update hbc (by decide),
          by simp [gc, gb, ga], by simp [gc, gb, ga, hgI], by simp [gc, gb, ga, hgP],
          by simp [gc, gb, ga, hgL], by simp [gc, gb, ga, hgM], by simp [gc, gb, ga, hgG],
          fun r' _ => by
            rw [sliceGet_update_eq]
            by_cases hr : r' = rem
            · subst hr; simp [Nat.min_eq_left (Nat.le_of_lt hlt_v)]
            · rw [if_neg hr, if_neg hr],
          fun k hk i hi => by rw [sliceGet_update_ne hk.symm (by omega) hi, hMem k hk i hi]⟩
      · have hgc_ge : gc R_VAL ≤ gc R_V := by simp [gc, gb, ga]; omega
        refine ⟨gc, d, 1 + 0 + 1, by omega,
          execs_ifLt_false hgc_ge hbc.2.2.2.2.1 (execs_skip _ _ _ _), hbc,
          by simp [gc, gb, ga], by simp [gc, gb, ga, hgI], by simp [gc, gb, ga, hgP],
          by simp [gc, gb, ga, hgL], by simp [gc, gb, ga, hgM], by simp [gc, gb, ga, hgG],
          fun r' _ => by
            by_cases hr : r' = rem
            · subst hr; simp [Nat.min_eq_right (show sliceGet n d 15 rem ≤ y.val by omega)]
            · rw [if_neg hr],
          hMem⟩
    obtain ⟨gd, d', tB, htB, p4, hbd, hgdJ, hgdI, hgdP, hgdL, hgdM, hgdG, hd15, hMem'⟩ := hBr
    -- 5. j += 1
    have p5 := execs_incReg (r := R_J) (w := w) (x := x) (g := gd) (d := d')
      hbd.2.2.1 (by rw [hgdJ]; omega)
    rw [hgdJ] at p5
    set ge := Function.update gd R_J (g R_J + 1)
    refine ⟨ge, d', 2 + (1 + (2 + (tB + 1))),
      execs_seq p1 (execs_seq p2 (execs_seq p3 (execs_seq p4 p5))),
      ⟨baseRegs_update hbd (by decide), by simp [ge]; omega,
       by simp [ge, hgdI], by simp [ge, hgdP], by simp [ge, hgdL], by simp [ge, hgdM], by simp [ge, hgdG],
       fun r' hr' => by
         rw [hd15 r' hr']
         simp only [ge, Function.update_self]
         obtain ⟨hle_old, hor_old⟩ := hCmin r' hr'
         by_cases hr : r' = rem
         · subst hr
           rw [if_pos rfl]
           refine ⟨fun k hk hkmod => ?_, ?_⟩
           · by_cases hkj : k = g R_J
             · subst hkj; exact Nat.min_le_left _ _
             · exact le_trans (Nat.min_le_right _ _) (hle_old k (by omega) hkmod)
           · by_cases hlt_v : y.val ≤ sliceGet n d 15 rem
             · right; exact ⟨g R_J, by omega, rfl, Nat.min_eq_left hlt_v⟩
             · rw [Nat.min_eq_right (by omega)]
               rcases hor_old with hn_eq | ⟨k, hk, hkm, hkeq⟩
               · exact Or.inl hn_eq
               · exact Or.inr ⟨k, by omega, hkm, hkeq⟩
         · rw [if_neg hr]
           refine ⟨fun k hk hkmod => ?_, ?_⟩
           · have hkj : k ≠ g R_J := by intro h; subst h; exact hr hkmod.symm
             exact hle_old k (by omega) hkmod
           · rcases hor_old with hn_eq | ⟨k, hk, hkm, hkeq⟩
             · exact Or.inl hn_eq
             · exact Or.inr ⟨k, by omega, hkm, hkeq⟩,
       hMem'⟩, ?_⟩
    dsimp only [Φ]
    simp only [ge, Function.update_self]
    omega

private def H1MarkPred {n : ℕ} (a b : Fin n → Fin n) (r y : Fin n) : Prop :=
  y ≠ r ∧ (∃ u, apply a b u r = y) ∧ y ∈ Function.periodicPts a ∧
  (∀ j < Function.minimalPeriod a y, y ≤ (a^[Function.minimalPeriod a r])^[j] y) ∧
  (∀ i < Function.minimalPeriod a r, a^[i] y = r → y ≤ a^[i] r)

private def stmtPass2Mark : Stmt :=
  seqList [
    setZero R_J,
    .whileLt R_J R_M (seqList [
      loadArr R_V RB_CYC R_J,
      copyReg R_T3 R_ONE,
      .ifLt R_V R_PIVOT .skip (.ifLt R_PIVOT R_V .skip (setZero R_T3)),
      loadArr R_T1 RB_REACH R_V,
      .ifZero R_T1 (setZero R_T3) .skip,
      .instr (.op .mod R_REM R_J R_G),
      loadArr R_VAL RB_CMIN R_REM,
      .ifLt R_VAL R_V (setZero R_T3) .skip,
      loadArr R_T1 RB_RPOS R_V,
      .ifZero R_T1 .skip (seqList [
        decReg R_T1,
        .ifZero R_T1 .skip (seqList [
          .instr (.op .sub R_T2 R_L R_T1),
          loadArr R_VAL RB_RCYC R_T2,
          .ifLt R_VAL R_V (setZero R_T3) .skip
        ])
      ]),
      storeArr R_ZERO R_V R_T3,
      incReg R_J
    ])
  ]

private lemma stmtPass2Mark_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (r cStart : Fin n) (hr_per : r ∈ Function.periodicPts a)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀)
    (hgPiv : g₀ R_PIVOT = r.val) (hgL : g₀ R_L = Function.minimalPeriod a r)
    (hL_le : g₀ R_L ≤ n)
    (hM_pos : 0 < g₀ R_M) (hM_le : g₀ R_M ≤ n)
    (hret : a^[g₀ R_M] cStart = cStart)
    (hdist : ∀ i j, i < g₀ R_M → j < g₀ R_M → a^[i] cStart = a^[j] cStart → i = j)
    (hG_eq : g₀ R_G = Nat.gcd (g₀ R_L) (g₀ R_M))
    (hRcyc : ∀ i < g₀ R_L, sliceGet n d₀ 9 i = (a^[i] r).val)
    (hRpos : ∀ v : Fin n, (sliceGet n d₀ 10 v.val = 0 ↔ ∀ p < g₀ R_L, a^[p] r ≠ v) ∧
      (0 < sliceGet n d₀ 10 v.val → sliceGet n d₀ 10 v.val ≤ g₀ R_L ∧
        a^[sliceGet n d₀ 10 v.val - 1] r = v))
    (hReach : ∀ v : Fin n, (sliceGet n d₀ 11 v.val = 0 ∨ sliceGet n d₀ 11 v.val = 1) ∧
      (sliceGet n d₀ 11 v.val = 1 ↔ ∃ u, apply a b u r = v))
    (hCyc : ∀ j < g₀ R_M, sliceGet n d₀ 14 j = (a^[j] cStart).val)
    (hCMin : ∀ rem < g₀ R_G,
      (∀ k < g₀ R_M, k % g₀ R_G = rem → sliceGet n d₀ 15 rem ≤ (a^[k] cStart).val) ∧
      (∃ k < g₀ R_M, k % g₀ R_G = rem ∧ sliceGet n d₀ 15 rem = (a^[k] cStart).val)) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 45 * g₀ R_M + 4 ∧
      Execs (compile stmtPass2Mark) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧
      g₁ R_I = g₀ R_I ∧ g₁ R_PIVOT = r.val ∧ g₁ R_L = Function.minimalPeriod a r ∧
      (∀ j < g₀ R_M, (sliceGet n d₁ 0 (a^[j] cStart).val = 1 ↔ H1MarkPred a b r (a^[j] cStart))) ∧
      (∀ z : Fin n, (∀ j < g₀ R_M, a^[j] cStart ≠ z) → sliceGet n d₁ 0 z.val = sliceGet n d₀ 0 z.val) ∧
      (∀ k, k ≠ 0 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = sliceGet n d₀ k i) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have hG_pos : 0 < g₀ R_G := by rw [hG_eq]; exact Nat.gcd_pos_of_pos_right _ hM_pos
  have hG_le : g₀ R_G ≤ g₀ R_M := by rw [hG_eq]; exact Nat.le_of_dvd hM_pos (Nat.gcd_dvd_right _ _)
  have s1 := execs_setZero (r := R_J) (w := w) (x := x) (g := g₀) (d := d₀) (by omega)
  set g1 := Function.update g₀ R_J 0
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    BaseRegs n g ∧ g R_J ≤ g₀ R_M ∧
    g R_I = g₀ R_I ∧ g R_PIVOT = r.val ∧ g R_L = Function.minimalPeriod a r ∧
    g R_M = g₀ R_M ∧ g R_G = g₀ R_G ∧
    (∀ j < g R_J, (sliceGet n d 0 (a^[j] cStart).val = 1 ↔ H1MarkPred a b r (a^[j] cStart))) ∧
    (∀ z : Fin n, (∀ j < g R_J, a^[j] cStart ≠ z) → sliceGet n d 0 z.val = sliceGet n d₀ 0 z.val) ∧
    (∀ k, k ≠ 0 → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d₀ k i)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g _ => 45 * (g₀ R_M - g R_J)
  have hInv0 : Inv g1 d₀ :=
    ⟨hb1, by simp [g1], by simp [g1], by simp [g1, hgPiv], by simp [g1, hgL],
     by simp [g1], by simp [g1],
     fun j hj => by simp [g1] at hj, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hLoop := execs_whileLt R_J R_M
    (seqList [
      loadArr R_V RB_CYC R_J,
      copyReg R_T3 R_ONE,
      .ifLt R_V R_PIVOT .skip (.ifLt R_PIVOT R_V .skip (setZero R_T3)),
      loadArr R_T1 RB_REACH R_V,
      .ifZero R_T1 (setZero R_T3) .skip,
      .instr (.op .mod R_REM R_J R_G),
      loadArr R_VAL RB_CMIN R_REM,
      .ifLt R_VAL R_V (setZero R_T3) .skip,
      loadArr R_T1 RB_RPOS R_V,
      .ifZero R_T1 .skip (seqList [
        decReg R_T1,
        .ifZero R_T1 .skip (seqList [
          .instr (.op .sub R_T2 R_L R_T1),
          loadArr R_VAL RB_RCYC R_T2,
          .ifLt R_VAL R_V (setZero R_T3) .skip
        ])
      ]),
      storeArr R_ZERO R_V R_T3,
      incReg R_J
    ]) w x Inv Φ (fun _ _ h => h.1.2.2.2.2.1) ?_ g1 d₀ hInv0
  · obtain ⟨gf, df, tL, hExL, ⟨hbf, hjle, hgI, hgP, hgLf, hgM, _, hDone, hUn, hMem⟩, hge, htL⟩ := hLoop
    have hj_eq : gf R_J = g₀ R_M := by omega
    have hPhi0 : Φ g1 d₀ = 45 * g₀ R_M := by dsimp only [Φ]; simp [g1]
    exact ⟨gf, df, 1 + tL, by omega, execs_seq s1 hExL, hbf, hgI, hgP, hgLf,
      by simpa [hj_eq] using hDone, by simpa [hj_eq] using hUn, hMem⟩
  · intro g d ⟨hb, hjle, hgI, hgP, hgLf, hgM, hgG, hDone, hUn, hMem⟩ hlt
    have hj_lt : g R_J < g₀ R_M := by omega
    set y : Fin n := a^[g R_J] cStart
    have hy_per_mp := cycle_mem_minimalPeriod a cStart (g₀ R_M) hM_pos hret hdist (g R_J)
    -- Step 1: v := CYC[j], t3 := 1
    have hcyc_j : d (14 * (2 * n + 1) + g R_J) = y.val :=
      (hMem 14 (by omega) (g R_J) (by omega)).trans (hCyc (g R_J) hj_lt)
    have p1 := execs_loadArr (dst := R_V) (rBase := RB_CYC) (rIdx := R_J) (w := w) (x := x) (g := g) (d := d)
      (by rw [hb.2.2.2.2.2.2 14 (by omega) (by omega)]; omega)
    rw [hb.2.2.2.2.2.2 14 (by omega) (by omega), hcyc_j] at p1
    set g1' := Function.update (Function.update g R_ADDR (14 * (2 * n + 1) + g R_J)) R_V y.val
    have hb1' : BaseRegs n g1' := baseRegs_update (baseRegs_update hb (by decide)) (by decide)
    have p2 := execs_copyReg (dst := R_T3) (src := R_ONE) (w := w) (x := x) (g := g1') (d := d)
      hb1'.2.2.2.2.1 (by rw [hb1'.2.2.1]; omega)
    rw [hb1'.2.2.1] at p2
    set g2 := Function.update g1' R_T3 1
    have hb2 : BaseRegs n g2 := baseRegs_update hb1' (by decide)
    -- Step 2 (C1): if y = r then t3 := 0
    have hC1 : ∃ g3 t1, t1 ≤ 5 ∧
        Execs (compile (.ifLt R_V R_PIVOT .skip (.ifLt R_PIVOT R_V .skip (setZero R_T3)))) w x g2 d g3 d t1 ∧
        BaseRegs n g3 ∧ g3 R_J = g R_J ∧ g3 R_V = y.val ∧
        g3 R_I = g₀ R_I ∧ g3 R_PIVOT = r.val ∧ g3 R_L = Function.minimalPeriod a r ∧
        g3 R_M = g₀ R_M ∧ g3 R_G = g₀ R_G ∧
        (g3 R_T3 = 0 ∨ g3 R_T3 = 1) ∧ (g3 R_T3 = 1 ↔ y ≠ r) := by
      have hg2v : g2 R_V = y.val := by simp [g2, g1']
      have hg2p : g2 R_PIVOT = r.val := by simp [g2, g1', hgP]
      by_cases h1 : y.val < r.val
      · refine ⟨g2, 1 + 0, by omega, execs_ifLt_true (by rw [hg2v, hg2p]; exact h1) (execs_skip _ _ _ _),
          hb2, by simp [g2, g1'], hg2v, by simp [g2, g1', hgI], hg2p, by simp [g2, g1', hgLf],
          by simp [g2, g1', hgM], by simp [g2, g1', hgG], Or.inr (by simp [g2]),
          by simp only [g2, Function.update_self]; exact iff_of_true trivial (fun h => by rw [h] at h1; omega)⟩
      · by_cases h2 : r.val < y.val
        · refine ⟨g2, 1 + (1 + 0) + 1, by omega,
            execs_ifLt_false (by rw [hg2v, hg2p]; omega) hb2.2.2.2.2.1
              (execs_ifLt_true (by rw [hg2v, hg2p]; exact h2) (execs_skip _ _ _ _)),
            hb2, by simp [g2, g1'], hg2v, by simp [g2, g1', hgI], hg2p, by simp [g2, g1', hgLf],
            by simp [g2, g1', hgM], by simp [g2, g1', hgG], Or.inr (by simp [g2]),
            by simp only [g2, Function.update_self]; exact iff_of_true trivial (fun h => by rw [h] at h2; omega)⟩
        · have hyr : y = r := Fin.ext (by omega)
          have z0 := execs_setZero (r := R_T3) (w := w) (x := x) (g := g2) (d := d) (by omega)
          refine ⟨Function.update g2 R_T3 0, 1 + (1 + 1 + 1) + 1, by omega,
            execs_ifLt_false (by rw [hg2v, hg2p]; omega) hb2.2.2.2.2.1
              (execs_ifLt_false (by rw [hg2v, hg2p]; omega) hb2.2.2.2.2.1 z0),
            baseRegs_update hb2 (by decide), by simp [g2, g1'], by simp [hg2v],
            by simp [g2, g1', hgI], by simp [hg2p], by simp [g2, g1', hgLf],
            by simp [g2, g1', hgM], by simp [g2, g1', hgG], Or.inl (by simp),
            by simp only [Function.update_self]; exact iff_of_false (by omega) (fun h => h hyr)⟩
    obtain ⟨g3, t1, ht1, p3, hb3, hg3J, hg3V, hg3I, hg3P, hg3L, hg3M, hg3G, hg3T3_01, hg3T3⟩ := hC1
    -- Step 3 (C2): t1 := REACH[v]; if t1 = 0 then t3 := 0
    have p4 := execs_loadArr (dst := R_T1) (rBase := RB_REACH) (rIdx := R_V) (w := w) (x := x) (g := g3) (d := d)
      (by rw [hb3.2.2.2.2.2.2 11 (by omega) (by omega), hg3V]; omega)
    rw [hb3.2.2.2.2.2.2 11 (by omega) (by omega), hg3V] at p4
    have hd11 : d (11 * (2 * n + 1) + y.val) = sliceGet n d₀ 11 y.val := hMem 11 (by omega) y.val (by omega)
    rw [hd11] at p4
    set g4 := Function.update (Function.update g3 R_ADDR (11 * (2 * n + 1) + y.val)) R_T1 (sliceGet n d₀ 11 y.val)
    have hb4 : BaseRegs n g4 := baseRegs_update (baseRegs_update hb3 (by decide)) (by decide)
    have hC2 : ∃ g5 t2, t2 ≤ 2 ∧
        Execs (compile (.ifZero R_T1 (setZero R_T3) .skip)) w x g4 d g5 d t2 ∧
        BaseRegs n g5 ∧ g5 R_J = g R_J ∧ g5 R_V = y.val ∧
        g5 R_I = g₀ R_I ∧ g5 R_PIVOT = r.val ∧ g5 R_L = Function.minimalPeriod a r ∧
        g5 R_M = g₀ R_M ∧ g5 R_G = g₀ R_G ∧
        (g5 R_T3 = 0 ∨ g5 R_T3 = 1) ∧ (g5 R_T3 = 1 ↔ y ≠ r ∧ ∃ u, apply a b u r = y) := by
      rcases (hReach y).1 with hr0 | hr1
      · have hg4t1 : g4 R_T1 = 0 := by simp [g4]; exact hr0
        have z0 := execs_setZero (r := R_T3) (w := w) (x := x) (g := g4) (d := d) (by omega)
        refine ⟨Function.update g4 R_T3 0, 1 + 1, by omega, execs_ifZero_true hg4t1 z0,
          baseRegs_update hb4 (by decide), by simp [g4, hg3J], by simp [g4, hg3V],
          by simp [g4, hg3I], by simp [g4, hg3P], by simp [g4, hg3L], by simp [g4, hg3M], by simp [g4, hg3G],
          Or.inl (by simp),
          by simp only [Function.update_self]
             exact iff_of_false (by omega) (fun ⟨_, hu⟩ => by have := (hReach y).2.mpr hu; omega)⟩
      · have hg4t1 : g4 R_T1 ≠ 0 := by simp [g4]; omega
        refine ⟨g4, 1 + 0 + 1, by omega, execs_ifZero_false hg4t1 hb4.2.2.2.2.1 (execs_skip _ _ _ _),
          hb4, by simp [g4, hg3J], by simp [g4, hg3V], by simp [g4, hg3I], by simp [g4, hg3P],
          by simp [g4, hg3L], by simp [g4, hg3M], by simp [g4, hg3G],
          by simpa [g4] using hg3T3_01,
          by have hT3eq : g4 R_T3 = g3 R_T3 := by simp [g4]
             rw [hT3eq, hg3T3]
             exact ⟨fun h => ⟨h, (hReach y).2.mp hr1⟩, fun h => h.1⟩⟩
    obtain ⟨g5, t2, ht2, p5, hb5, hg5J, hg5V, hg5I, hg5P, hg5L, hg5M, hg5G, hg5T3_01, hg5T3⟩ := hC2
    -- Step 4 (C3): rem := j % g; val := CMIN[rem]; if val < v then t3 := 0
    have p6 := execs_mod (dst := R_REM) (r₁ := R_J) (r₂ := R_G) (w := w) (x := x) (g := g5) (d := d)
    rw [hg5J, hg5G] at p6
    set rem := g R_J % g₀ R_G
    have hrem_lt : rem < g₀ R_G := Nat.mod_lt _ hG_pos
    set g6 := Function.update g5 R_REM rem
    have hb6 : BaseRegs n g6 := baseRegs_update hb5 (by decide)
    have p7 := execs_loadArr (dst := R_VAL) (rBase := RB_CMIN) (rIdx := R_REM) (w := w) (x := x) (g := g6) (d := d)
      (by rw [hb6.2.2.2.2.2.2 15 (by omega) (by omega), show g6 R_REM = rem by simp [g6]]; omega)
    rw [hb6.2.2.2.2.2.2 15 (by omega) (by omega), show g6 R_REM = rem by simp [g6]] at p7
    have hd15 : d (15 * (2 * n + 1) + rem) = sliceGet n d₀ 15 rem := hMem 15 (by omega) rem (by omega)
    rw [hd15] at p7
    set g7 := Function.update (Function.update g6 R_ADDR (15 * (2 * n + 1) + rem)) R_VAL (sliceGet n d₀ 15 rem)
    have hb7 : BaseRegs n g7 := baseRegs_update (baseRegs_update hb6 (by decide)) (by decide)
    have hOrbIff : ¬ (sliceGet n d₀ 15 rem < y.val) ↔
        ∀ j < Function.minimalPeriod a y, y ≤ (a^[Function.minimalPeriod a r])^[j] y := by
      rw [hy_per_mp.2]
      have horb := orbit_min_iff_mod_gcd a cStart (Function.minimalPeriod a r) (g₀ R_M) hM_pos hret (g R_J) hj_lt
      dsimp only at horb
      rw [horb, ← hgL, ← hG_eq]
      obtain ⟨hle_c, ⟨k0, hk0_lt, hk0_mod, hk0_eq⟩⟩ := hCMin rem hrem_lt
      constructor
      · intro hge k hk hkmod
        have hcmin_le_y : sliceGet n d₀ 15 rem ≤ y.val := hle_c (g R_J) hj_lt rfl
        have heq_y : sliceGet n d₀ 15 rem = y.val := by omega
        have := hle_c k hk hkmod
        change y.val ≤ (a^[k] cStart).val; omega
      · intro hall
        have := hall k0 hk0_lt hk0_mod
        change y.val ≤ (a^[k0] cStart).val at this
        omega
    have hC3 : ∃ g8 t3, t3 ≤ 2 ∧
        Execs (compile (.ifLt R_VAL R_V (setZero R_T3) .skip)) w x g7 d g8 d t3 ∧
        BaseRegs n g8 ∧ g8 R_J = g R_J ∧ g8 R_V = y.val ∧
        g8 R_I = g₀ R_I ∧ g8 R_PIVOT = r.val ∧ g8 R_L = Function.minimalPeriod a r ∧
        g8 R_M = g₀ R_M ∧ g8 R_G = g₀ R_G ∧
        (g8 R_T3 = 0 ∨ g8 R_T3 = 1) ∧
        (g8 R_T3 = 1 ↔ y ≠ r ∧ (∃ u, apply a b u r = y) ∧
          ∀ j < Function.minimalPeriod a y, y ≤ (a^[Function.minimalPeriod a r])^[j] y) := by
      have hg7val : g7 R_VAL = sliceGet n d₀ 15 rem := by simp [g7]
      have hg7v : g7 R_V = y.val := by simp [g7, g6, hg5V]
      by_cases hlt_c : sliceGet n d₀ 15 rem < y.val
      · have z0 := execs_setZero (r := R_T3) (w := w) (x := x) (g := g7) (d := d) (by omega)
        refine ⟨Function.update g7 R_T3 0, 1 + 1, by omega,
          execs_ifLt_true (by rw [hg7val, hg7v]; exact hlt_c) z0,
          baseRegs_update hb7 (by decide), by simp [g7, g6, hg5J], by simp [hg7v],
          by simp [g7, g6, hg5I], by simp [g7, g6, hg5P], by simp [g7, g6, hg5L],
          by simp [g7, g6, hg5M], by simp [g7, g6, hg5G], Or.inl (by simp),
          by simp only [Function.update_self]
             exact iff_of_false (by omega) (fun ⟨_, _, horb⟩ => hOrbIff.mpr horb hlt_c)⟩
      · refine ⟨g7, 1 + 0 + 1, by omega,
          execs_ifLt_false (by rw [hg7val, hg7v]; omega) hb7.2.2.2.2.1 (execs_skip _ _ _ _),
          hb7, by simp [g7, g6, hg5J], hg7v, by simp [g7, g6, hg5I], by simp [g7, g6, hg5P],
          by simp [g7, g6, hg5L], by simp [g7, g6, hg5M], by simp [g7, g6, hg5G],
          by simpa [g7, g6] using hg5T3_01,
          by have hT3eq : g7 R_T3 = g5 R_T3 := by simp [g7, g6]
             rw [hT3eq, hg5T3]
             exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hOrbIff.mp hlt_c⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩⟩
    obtain ⟨g8, t3, ht3, p8, hb8, hg8J, hg8V, hg8I, hg8P, hg8L, hg8M, hg8G, hg8T3_01, hg8T3⟩ := hC3
    -- Step 5 (C4): same-cycle flip check via RPOS[v] and RCYC[L - (RPOS[v] - 1)]
    have p9 := execs_loadArr (dst := R_T1) (rBase := RB_RPOS) (rIdx := R_V) (w := w) (x := x) (g := g8) (d := d)
      (by rw [hb8.2.2.2.2.2.2 10 (by omega) (by omega), hg8V]; omega)
    rw [hb8.2.2.2.2.2.2 10 (by omega) (by omega), hg8V] at p9
    have hd10 : d (10 * (2 * n + 1) + y.val) = sliceGet n d₀ 10 y.val := hMem 10 (by omega) y.val (by omega)
    rw [hd10] at p9
    set g9 := Function.update (Function.update g8 R_ADDR (10 * (2 * n + 1) + y.val)) R_T1 (sliceGet n d₀ 10 y.val)
    have hb9 : BaseRegs n g9 := baseRegs_update (baseRegs_update hb8 (by decide)) (by decide)
    have hC4 : ∃ g10 t4, t4 ≤ 10 ∧
        Execs (compile (.ifZero R_T1 .skip (seqList [
          decReg R_T1,
          .ifZero R_T1 .skip (seqList [
            .instr (.op .sub R_T2 R_L R_T1),
            loadArr R_VAL RB_RCYC R_T2,
            .ifLt R_VAL R_V (setZero R_T3) .skip
          ])
        ]))) w x g9 d g10 d t4 ∧
        BaseRegs n g10 ∧ g10 R_J = g R_J ∧ g10 R_V = y.val ∧
        g10 R_I = g₀ R_I ∧ g10 R_PIVOT = r.val ∧ g10 R_L = Function.minimalPeriod a r ∧
        g10 R_M = g₀ R_M ∧ g10 R_G = g₀ R_G ∧
        (g10 R_T3 = 1 ↔ H1MarkPred a b r y) := by
      by_cases hp0 : sliceGet n d₀ 10 y.val = 0
      · -- y not on r's cycle -> C4 vacuously holds whenever y ≠ r!
        have hg9t1 : g9 R_T1 = 0 := by simp [g9]; exact hp0
        refine ⟨g9, 1 + 0, by omega, execs_ifZero_true hg9t1 (execs_skip _ _ _ _),
          hb9, by simp [g9, hg8J], by simp [g9, hg8V], by simp [g9, hg8I], by simp [g9, hg8P],
          by simp [g9, hg8L], by simp [g9, hg8M], by simp [g9, hg8G], ?_⟩
        have hT3eq : g9 R_T3 = g8 R_T3 := by simp [g9]
        rw [hT3eq, hg8T3]
        refine ⟨fun ⟨hne, hre, horb⟩ => ⟨hne, hre, hy_per_mp.1, horb, ?_⟩, fun h => ⟨h.1, h.2.1, h.2.2.2.1⟩⟩
        have hsf := same_cycle_flip_iff a r y hr_per hy_per_mp.1 hne
        dsimp only at hsf
        rw [hsf]
        intro p hp hpy
        exact absurd hpy ((hRpos y).1.mp hp0 p (by omega))
      · -- y IS on r's cycle: 0 < pos ≤ L and a^[pos - 1] r = y
        have hpos_pos : 0 < sliceGet n d₀ 10 y.val := by omega
        obtain ⟨hpos_le, hpos_eq⟩ := (hRpos y).2 hpos_pos
        have hg9t1_nz : g9 R_T1 ≠ 0 := by simp [g9]; omega
        have d1 := execs_decReg (r := R_T1) (w := w) (x := x) (g := g9) (d := d)
          hb9.2.2.1 (by simp [g9]; omega) (by simp [g9]; omega)
        rw [show g9 R_T1 = sliceGet n d₀ 10 y.val by simp [g9]] at d1
        set g9a := Function.update g9 R_T1 (sliceGet n d₀ 10 y.val - 1)
        have hb9a : BaseRegs n g9a := baseRegs_update hb9 (by decide)
        by_cases hp1 : sliceGet n d₀ 10 y.val - 1 = 0
        · -- pos = 1 => y = r! So g8 R_T3 was ALREADY 0!
          have hyr : y = r := by simpa [hp1] using hpos_eq.symm
          have hg9a_t1 : g9a R_T1 = 0 := by simp [g9a, hp1]
          refine ⟨g9a, 1 + (1 + (1 + 0)) + 1, by omega,
            execs_ifZero_false hg9t1_nz hb9.2.2.2.2.1 (execs_seq d1 (execs_ifZero_true hg9a_t1 (execs_skip _ _ _ _))),
            hb9a, by simp [g9a, g9, hg8J], by simp [g9a, g9, hg8V], by simp [g9a, g9, hg8I],
            by simp [g9a, g9, hg8P], by simp [g9a, g9, hg8L], by simp [g9a, g9, hg8M], by simp [g9a, g9, hg8G], ?_⟩
          have hT3eq : g9a R_T3 = g8 R_T3 := by simp [g9a, g9]
          rw [hT3eq, hg8T3]
          exact ⟨fun h => absurd hyr h.1, fun h => absurd hyr h.1⟩
        · -- 0 < pos - 1 < L: check opp := RCYC[L - (pos - 1)] = a^[L - (pos - 1)] r
          set p := sliceGet n d₀ 10 y.val - 1
          have hp_pos : 0 < p := by omega
          have hp_lt : p < g₀ R_L := by omega
          have hsub_lt : g₀ R_L - p < g₀ R_L := by omega
          have hg9a_t1_nz : g9a R_T1 ≠ 0 := by simp [g9a]; omega
          have d2 := execs_sub (dst := R_T2) (r₁ := R_L) (r₂ := R_T1) (w := w) (x := x) (g := g9a) (d := d)
            (by simp [g9a, g9, hg8L, ← hgL]; omega) (by simp [g9a, g9, hg8L, ← hgL]; omega)
          rw [show g9a R_L = g₀ R_L by simp [g9a, g9, hg8L, hgL], show g9a R_T1 = p by simp [g9a]; rfl] at d2
          set g9b := Function.update g9a R_T2 (g₀ R_L - p)
          have hb9b : BaseRegs n g9b := baseRegs_update hb9a (by decide)
          have d3 := execs_loadArr (dst := R_VAL) (rBase := RB_RCYC) (rIdx := R_T2) (w := w) (x := x) (g := g9b) (d := d)
            (by rw [hb9b.2.2.2.2.2.2 9 (by omega) (by omega), show g9b R_T2 = g₀ R_L - p by simp [g9b]]; omega)
          rw [hb9b.2.2.2.2.2.2 9 (by omega) (by omega), show g9b R_T2 = g₀ R_L - p by simp [g9b]] at d3
          have hd9 : d (9 * (2 * n + 1) + (g₀ R_L - p)) = (a^[g₀ R_L - p] r).val :=
            (hMem 9 (by omega) (g₀ R_L - p) (by omega)).trans (hRcyc (g₀ R_L - p) hsub_lt)
          rw [hd9] at d3
          set g9c := Function.update (Function.update g9b R_ADDR (9 * (2 * n + 1) + (g₀ R_L - p))) R_VAL (a^[g₀ R_L - p] r).val
          have hb9c : BaseRegs n g9c := baseRegs_update (baseRegs_update hb9b (by decide)) (by decide)
          have hUniqueP : ∀ q < g₀ R_L, a^[q] r = y → q = p := by
            intro q hq hqy
            have hper_r : Function.IsPeriodicPt a (g₀ R_L) r := by rw [hgL]; exact Function.isPeriodicPt_minimalPeriod a r
            have hmp : Function.minimalPeriod a r = g₀ R_L := hgL.symm
            by_contra hne_q
            -- If q ≠ p, say q < p (or p < q), then a^[|p-q|] r = r contradicting minimalPeriod!
            have hshift : ∀ u v, u < v → v < g₀ R_L → a^[u] r = a^[v] r → False := by
              intro u v huv hv heq
              have hret_m : ∀ k, a^[k * g₀ R_L] r = r := by
                intro k; induction k with
                | zero => simp
                | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper_r, ih]
              have hLpos : 0 < g₀ R_L := by omega
              have hm : u ≤ (u + 1) * g₀ R_L := Nat.le_trans (Nat.le_succ u) (Nat.le_mul_of_pos_right _ hLpos)
              have hs := congrArg (a^[(u + 1) * g₀ R_L - u]) heq
              rw [← Function.iterate_add_apply a ((u + 1) * g₀ R_L - u) u r, Nat.sub_add_cancel hm, hret_m (u + 1)] at hs
              rw [← Function.iterate_add_apply a ((u + 1) * g₀ R_L - u) v r] at hs
              have hadd : (u + 1) * g₀ R_L - u + v = (v - u) + (u + 1) * g₀ R_L := by omega
              rw [hadd, Function.iterate_add_apply a (v - u) ((u + 1) * g₀ R_L) r, hret_m (u + 1)] at hs
              have hdvd : Function.minimalPeriod a r ∣ (v - u) :=
                Function.IsPeriodicPt.minimalPeriod_dvd (by exact hs.symm)
              have hle := Nat.le_of_dvd (by omega) hdvd
              omega
            rcases lt_or_gt_of_ne hne_q with hlt_qp | hgt_qp
            · exact hshift q p hlt_qp hp_lt (hqy.trans hpos_eq.symm)
            · exact hshift p q hgt_qp hq (hpos_eq.trans hqy.symm)
          have hFlipIff : y ≠ r → (¬ ((a^[g₀ R_L - p] r).val < y.val) ↔
              ∀ i < Function.minimalPeriod a r, a^[i] y = r → y ≤ a^[i] r) := by
            intro hne
            have hsf := same_cycle_flip_iff a r y hr_per hy_per_mp.1 hne
            dsimp only at hsf
            rw [hsf, ← hgL]
            constructor
            · intro hge q hq hqy
              have hqp := hUniqueP q hq hqy
              rw [hqp]; change y.val ≤ (a^[g₀ R_L - p] r).val; omega
            · intro hall
              have hle := hall p hp_lt hpos_eq
              change y.val ≤ (a^[g₀ R_L - p] r).val at hle
              omega
          have hg9c_val : g9c R_VAL = (a^[g₀ R_L - p] r).val := by simp [g9c]
          have hg9c_v : g9c R_V = y.val := by simp [g9c, g9b, g9a, g9, hg8V]
          by_cases hlt_opp : (a^[g₀ R_L - p] r).val < y.val
          · have z0 := execs_setZero (r := R_T3) (w := w) (x := x) (g := g9c) (d := d) (by omega)
            refine ⟨Function.update g9c R_T3 0, 1 + (1 + (1 + (1 + (2 + (1 + 1))) + 1)) + 1, by omega,
              execs_ifZero_false hg9t1_nz hb9.2.2.2.2.1 (execs_seq d1
                (execs_ifZero_false hg9a_t1_nz hb9a.2.2.2.2.1 (execs_seq d2 (execs_seq d3
                  (execs_ifLt_true (by rw [hg9c_val, hg9c_v]; exact hlt_opp) z0))))),
              baseRegs_update hb9c (by decide), by simp [g9c, g9b, g9a, g9, hg8J], by simp [hg9c_v],
              by simp [g9c, g9b, g9a, g9, hg8I], by simp [g9c, g9b, g9a, g9, hg8P],
              by simp [g9c, g9b, g9a, g9, hg8L], by simp [g9c, g9b, g9a, g9, hg8M],
              by simp [g9c, g9b, g9a, g9, hg8G],
              by simp only [Function.update_self]
                 exact iff_of_false (by omega) (fun h => (hFlipIff h.1).mpr h.2.2.2.2 hlt_opp)⟩
          · refine ⟨g9c, 1 + (1 + (1 + (1 + (2 + (1 + 0 + 1))) + 1)) + 1, by omega,
              execs_ifZero_false hg9t1_nz hb9.2.2.2.2.1 (execs_seq d1
                (execs_ifZero_false hg9a_t1_nz hb9a.2.2.2.2.1 (execs_seq d2 (execs_seq d3
                  (execs_ifLt_false (by rw [hg9c_val, hg9c_v]; omega) hb9c.2.2.2.2.1 (execs_skip _ _ _ _)))))),
              hb9c, by simp [g9c, g9b, g9a, g9, hg8J], hg9c_v,
              by simp [g9c, g9b, g9a, g9, hg8I], by simp [g9c, g9b, g9a, g9, hg8P],
              by simp [g9c, g9b, g9a, g9, hg8L], by simp [g9c, g9b, g9a, g9, hg8M],
              by simp [g9c, g9b, g9a, g9, hg8G],
              by have hT3eq : g9c R_T3 = g8 R_T3 := by simp [g9c, g9b, g9a, g9]
                 rw [hT3eq, hg8T3]
                 exact ⟨fun ⟨hne, hre, horb⟩ => ⟨hne, hre, hy_per_mp.1, horb, (hFlipIff hne).mp hlt_opp⟩,
                   fun h => ⟨h.1, h.2.1, h.2.2.2.1⟩⟩⟩
    obtain ⟨g10, t4, ht4, p10, hb10, hg10J, hg10V, hg10I, hg10P, hg10L, hg10M, hg10G, hg10T3⟩ := hC4
    -- Step 6: D[v] := t3; j += 1
    have p11 := execs_storeArr (rBase := R_ZERO) (rIdx := R_V) (rVal := R_T3) (w := w) (x := x) (g := g10) (d := d)
      (by decide) (by rw [hb10.2.2.2.2.1, hg10V]; omega)
    rw [hb10.2.2.2.2.1, hg10V] at p11
    set g11 := Function.update g10 R_ADDR (0 + y.val)
    set d1 := Function.update d (0 + y.val) (g10 R_T3)
    have hb11 : BaseRegs n g11 := baseRegs_update hb10 (by decide)
    have p12 := execs_incReg (r := R_J) (w := w) (x := x) (g := g11) (d := d1)
      hb11.2.2.1 (by simp [g11, hg10J]; omega)
    rw [show g11 R_J = g R_J by simp [g11, hg10J]] at p12
    set g12 := Function.update g11 R_J (g R_J + 1)
    have hd1_0 : ∀ z : Fin n, sliceGet n d1 0 z.val = if z = y then g10 R_T3 else sliceGet n d 0 z.val := by
      intro z
      have haddr : (0 + y.val : ℕ) = 0 * (2 * n + 1) + y.val := by omega
      dsimp only [d1]; rw [haddr, sliceGet_update_eq]
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [if_neg (fun h => hzy (Fin.ext h)), if_neg hzy]
    refine ⟨g12, d1, 2 + (1 + (t1 + (2 + (t2 + (1 + (2 + (t3 + (2 + (t4 + (2 + 1)))))))))),
      execs_seq p1 (execs_seq p2 (execs_seq p3 (execs_seq p4 (execs_seq p5
        (execs_seq p6 (execs_seq p7 (execs_seq p8 (execs_seq p9 (execs_seq p10 (execs_seq p11 p12)))))))))),
      ⟨baseRegs_update hb11 (by decide), by simp [g12]; omega,
       by simp [g12, g11, hg10I], by simp [g12, g11, hg10P], by simp [g12, g11, hg10L],
       by simp [g12, g11, hg10M], by simp [g12, g11, hg10G],
       fun j hj => by
         simp only [g12, Function.update_self] at hj
         rw [hd1_0 (a^[j] cStart)]
         by_cases hjj : j = g R_J
         · subst hjj; rw [if_pos rfl]; exact hg10T3
         · have hne : a^[j] cStart ≠ y := fun h => hjj (hdist j (g R_J) (by omega) hj_lt h)
           rw [if_neg hne]; exact hDone j (by omega),
       fun z hz => by
         simp only [g12, Function.update_self] at hz
         rw [hd1_0 z, if_neg (fun h => hz (g R_J) (by omega) h.symm)]
         exact hUn z (fun j hj => hz j (by omega)),
       fun k hk i hi => by
         have haddr : (0 + y.val : ℕ) = 0 * (2 * n + 1) + y.val := by omega
         dsimp only [d1]; rw [haddr, sliceGet_update_ne hk.symm (by omega) hi]
         exact hMem k hk i hi⟩, ?_⟩
    dsimp only [Φ]
    simp only [g12, Function.update_self]
    omega

/-! ### 3.8 Phase 6 Outer Cycle Decomposition and Marking (`stmtCycleMarks`) -/

private def cntNot2 (n : ℕ) (d : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => sliceGet n d 13 v.val < 2)).card

private lemma cntNot2_le (n : ℕ) (d : ℕ → ℕ) : cntNot2 n d ≤ n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun v => sliceGet n d 13 v.val < 2)
  simpa [cntNot2] using h

private lemma cntNot2_congr {n : ℕ} {d₁ d₂ : ℕ → ℕ}
    (h : ∀ v : Fin n, sliceGet n d₁ 13 v.val = sliceGet n d₂ 13 v.val) :
    cntNot2 n d₁ = cntNot2 n d₂ := by
  unfold cntNot2; congr 1; ext v; simp [h v]

private lemma cntNot2_set_one {n : ℕ} {d : ℕ → ℕ} {v : Fin n} (hv0 : sliceGet n d 13 v.val = 0) :
    cntNot2 n (Function.update d (13 * (2 * n + 1) + v.val) 1) = cntNot2 n d := by
  unfold cntNot2; congr 1; ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceGet_update_eq]
  by_cases hzv : z = v
  · subst hzv; simp [hv0]
  · have hne : z.val ≠ v.val := fun h => hzv (Fin.ext h)
    simp [hne]

private lemma cntNot2_set_two {n : ℕ} {d : ℕ → ℕ} {v : Fin n} (hvlt : sliceGet n d 13 v.val < 2) :
    cntNot2 n (Function.update d (13 * (2 * n + 1) + v.val) 2) + 1 = cntNot2 n d := by
  unfold cntNot2
  set S := Finset.univ.filter (fun z : Fin n => sliceGet n d 13 z.val < 2)
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvlt⟩
  have hEq : Finset.univ.filter (fun z : Fin n =>
      sliceGet n (Function.update d (13 * (2 * n + 1) + v.val) 2) 13 z.val < 2) = S.erase v := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, sliceGet_update_eq]
    by_cases hzv : z = v
    · subst hzv; simp
    · have hne : z.val ≠ v.val := fun h => hzv (Fin.ext h)
      simp [hzv, hne]
  rw [hEq, Finset.card_erase_add_one hvS]

private lemma cntZeroSlice_set_two_of_nz {n : ℕ} {d : ℕ → ℕ} {v : Fin n} (hv : sliceGet n d 13 v.val ≠ 0) :
    cntZeroSlice n (Function.update d (13 * (2 * n + 1) + v.val) 2) 13 = cntZeroSlice n d 13 := by
  unfold cntZeroSlice; congr 1; ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceGet_update_eq]
  by_cases hzv : z = v
  · subst hzv; simp [hv]
  · have hne : z.val ≠ v.val := fun h => hzv (Fin.ext h)
    simp [hne]

private def stmtWalkZero : Stmt :=
  seqList [
    copyReg R_CUR R_I,
    copyReg R_T2 R_ONE,
    .whileNz R_T2 (seqList [
      storeArr RB_AST R_CUR R_ONE,
      readA R_CUR R_CUR,
      loadArr R_T1 RB_AST R_CUR,
      .ifZero R_T1 (copyReg R_T2 R_ONE) (setZero R_T2)
    ])
  ]

private lemma stmtWalkZero_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (s : Fin n) (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀)
    (hgI : g₀ R_I = s.val)
    (_hAst02 : ∀ z : Fin n, sliceGet n d₀ 13 z.val = 0 ∨ sliceGet n d₀ 13 z.val = 2)
    (hs0 : sliceGet n d₀ 13 s.val = 0) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t k, 0 < k ∧ k ≤ n ∧ t ≤ 15 * k + 5 ∧
      Execs (compile stmtWalkZero) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧ g₁ R_I = s.val ∧ g₁ R_PIVOT = g₀ R_PIVOT ∧ g₁ R_L = g₀ R_L ∧
      g₁ R_CUR = (a^[k] s).val ∧
      (∀ i j, i < k → j < k → a^[i] s = a^[j] s → i = j) ∧
      (∀ j < k, sliceGet n d₀ 13 (a^[j] s).val = 0) ∧
      (∀ z : Fin n, sliceGet n d₁ 13 z.val = if (∃ j < k, a^[j] s = z) then 1 else sliceGet n d₀ 13 z.val) ∧
      sliceGet n d₁ 13 (a^[k] s).val ≠ 0 ∧
      cntZeroSlice n d₁ 13 + k = cntZeroSlice n d₀ 13 ∧
      cntNot2 n d₁ = cntNot2 n d₀ ∧
      (∀ k', k' ≠ 13 → ∀ i < 2 * n + 1, sliceGet n d₁ k' i = sliceGet n d₀ k' i) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have s1 := execs_copyReg (dst := R_CUR) (src := R_I) (w := w) (x := x) (g := g₀) (d := d₀)
    hb₀.2.2.2.2.1 (by rw [hgI]; omega)
  rw [hgI] at s1
  set g1 := Function.update g₀ R_CUR s.val
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  have s2 := execs_copyReg (dst := R_T2) (src := R_ONE) (w := w) (x := x) (g := g1) (d := d₀)
    hb1.2.2.2.2.1 (by rw [hb1.2.2.1]; omega)
  rw [hb1.2.2.1] at s2
  set g2 := Function.update g1 R_T2 1
  have hb2 : BaseRegs n g2 := baseRegs_update hb1 (by decide)
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    BaseRegs n g ∧ g R_I = s.val ∧ g R_PIVOT = g₀ R_PIVOT ∧ g R_L = g₀ R_L ∧
    (g R_T2 = 0 ∨ g R_T2 = 1) ∧
    (∃ k, k ≤ n ∧ g R_CUR = (a^[k] s).val ∧
      (∀ i j, i < k → j < k → a^[i] s = a^[j] s → i = j) ∧
      (∀ j < k, sliceGet n d₀ 13 (a^[j] s).val = 0) ∧
      (∀ z : Fin n, sliceGet n d 13 z.val = if (∃ j < k, a^[j] s = z) then 1 else sliceGet n d₀ 13 z.val) ∧
      (g R_T2 = 1 ↔ sliceGet n d 13 (a^[k] s).val = 0) ∧
      cntZeroSlice n d 13 + k = cntZeroSlice n d₀ 13 ∧
      cntNot2 n d = cntNot2 n d₀) ∧
    (∀ k', k' ≠ 13 → ∀ i < 2 * n + 1, sliceGet n d k' i = sliceGet n d₀ k' i)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun _ d => 15 * cntZeroSlice n d 13
  have hInv0 : Inv g2 d₀ := by
    refine ⟨hb2, by simp [g2, g1, hgI], by simp [g2, g1], by simp [g2, g1], Or.inr (by simp [g2]),
      ⟨0, Nat.zero_le n, by simp [g2, g1], fun _ _ h => by omega, fun _ h => by omega,
       fun z => by simp, by simp [g2, hs0], by omega, rfl⟩,
      fun _ _ _ _ => rfl⟩
  have hLoop := execs_whileNz R_T2
    (seqList [
      storeArr RB_AST R_CUR R_ONE,
      readA R_CUR R_CUR,
      loadArr R_T1 RB_AST R_CUR,
      .ifZero R_T1 (copyReg R_T2 R_ONE) (setZero R_T2)
    ]) w x Inv Φ (fun _ _ h => h.1.2.2.2.2.1) ?_ g2 d₀ hInv0
  · obtain ⟨gf, df, tL, hExL, ⟨hbf, hgIf, hgPf, hgLf, _, ⟨k, hkle, hcurf, hdist, hall0, hAstf, hT2iff, hcz, hcn2⟩, hMem⟩, hT20, htL⟩ := hLoop
    have hnz : sliceGet n df 13 (a^[k] s).val ≠ 0 := by
      intro hz; have := hT2iff.mpr hz; omega
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      have : sliceGet n df 13 s.val = 0 := by rw [hAstf s]; simp [hs0]
      exact hnz this
    dsimp only [Φ] at htL
    exact ⟨gf, df, 1 + (1 + tL), k, hkpos, hkle, by omega,
      execs_seq s1 (execs_seq s2 hExL), hbf, hgIf, hgPf, hgLf, hcurf, hdist, hall0, hAstf, hnz, hcz, hcn2, hMem⟩
  · intro g d ⟨hb, hgI', hgP', hgL', hT2, ⟨k, hkle, hcur, hdist, hall0, hAst, hT2iff, hcz, hcn2⟩, hMem⟩ hT2nz
    have hT2_1 : g R_T2 = 1 := by omega
    set v : Fin n := a^[k] s
    have hv0 : sliceGet n d 13 v.val = 0 := hT2iff.mp hT2_1
    have hv_not_prev : ∀ j < k, a^[j] s ≠ v := by
      intro j hj heq
      have h1 : sliceGet n d 13 v.val = 1 := by rw [hAst v, if_pos ⟨j, hj, heq⟩]
      omega
    have hv_d0_0 : sliceGet n d₀ 13 v.val = 0 := by
      rw [hAst v, if_neg (by push Not; exact hv_not_prev)] at hv0; exact hv0
    have hk_lt : k < n := by
      have hc := cntZeroSlice_le n d₀ 13
      have hpos : 0 < cntZeroSlice n d 13 := by
        unfold cntZeroSlice
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩⟩
      omega
    -- 1. ASTATE[cur] := 1
    have q1 := execs_storeArr (rBase := RB_AST) (rIdx := R_CUR) (rVal := R_ONE) (w := w) (x := x) (g := g) (d := d)
      (by decide) (by rw [hb.2.2.2.2.2.2 13 (by omega) (by omega), hcur]; omega)
    rw [hb.2.2.2.2.2.2 13 (by omega) (by omega), hcur, hb.2.2.1] at q1
    set ga := Function.update g R_ADDR (13 * (2 * n + 1) + v.val)
    set da := Function.update d (13 * (2 * n + 1) + v.val) 1
    have hba : BaseRegs n ga := baseRegs_update hb (by decide)
    -- 2. cur := a(cur)
    have q2 := execs_readA_val (dst := R_CUR) (rV := R_CUR) (w := w) (a := a) (b := b) (g := ga) (d := da) (v := v)
      hba.2.2.1 (by simp [ga, hcur]) hw
    have hav : a v = a^[k + 1] s := (Function.iterate_succ_apply' a k s).symm
    rw [hav] at q2
    set gb := Function.update (Function.update ga R_ADDR (1 + v.val)) R_CUR (a^[k + 1] s).val
    have hbb : BaseRegs n gb := baseRegs_update (baseRegs_update hba (by decide)) (by decide)
    -- 3. t1 := ASTATE[cur]
    have q3 := execs_loadArr (dst := R_T1) (rBase := RB_AST) (rIdx := R_CUR) (w := w) (x := x) (g := gb) (d := da)
      (by rw [hbb.2.2.2.2.2.2 13 (by omega) (by omega), show gb R_CUR = (a^[k + 1] s).val by simp [gb]]; omega)
    rw [hbb.2.2.2.2.2.2 13 (by omega) (by omega), show gb R_CUR = (a^[k + 1] s).val by simp [gb]] at q3
    set gc := Function.update (Function.update gb R_ADDR (13 * (2 * n + 1) + (a^[k + 1] s).val)) R_T1
      (sliceGet n da 13 (a^[k + 1] s).val)
    have hbc : BaseRegs n gc := baseRegs_update (baseRegs_update hbb (by decide)) (by decide)
    -- 4. if t1 = 0 then t2 := 1 else t2 := 0
    have hBr : ∃ gf tB, tB ≤ 3 ∧
        Execs (compile (.ifZero R_T1 (copyReg R_T2 R_ONE) (setZero R_T2))) w x gc da gf da tB ∧
        BaseRegs n gf ∧ gf R_I = s.val ∧ gf R_PIVOT = g₀ R_PIVOT ∧ gf R_L = g₀ R_L ∧
        gf R_CUR = (a^[k + 1] s).val ∧ (gf R_T2 = 0 ∨ gf R_T2 = 1) ∧
        (gf R_T2 = 1 ↔ sliceGet n da 13 (a^[k + 1] s).val = 0) := by
      by_cases hz : sliceGet n da 13 (a^[k + 1] s).val = 0
      · have hgc_t1 : gc R_T1 = 0 := by simp [gc]; exact hz
        have b1 := execs_copyReg (dst := R_T2) (src := R_ONE) (w := w) (x := x) (g := gc) (d := da)
          hbc.2.2.2.2.1 (by rw [hbc.2.2.1]; omega)
        rw [hbc.2.2.1] at b1
        exact ⟨Function.update gc R_T2 1, 1 + 1, by omega,
          execs_ifZero_true hgc_t1 b1, baseRegs_update hbc (by decide),
          by simp [gc, gb, ga, hgI'], by simp [gc, gb, ga, hgP'], by simp [gc, gb, ga, hgL'],
          by simp [gc, gb], Or.inr (by simp),
          by simp only [Function.update_self]; exact iff_of_true trivial hz⟩
      · have hgc_t1 : gc R_T1 ≠ 0 := by simp [gc]; exact hz
        have b1 := execs_setZero (r := R_T2) (w := w) (x := x) (g := gc) (d := da) (by omega)
        exact ⟨Function.update gc R_T2 0, 1 + 1 + 1, by omega,
          execs_ifZero_false hgc_t1 hbc.2.2.2.2.1 b1, baseRegs_update hbc (by decide),
          by simp [gc, gb, ga, hgI'], by simp [gc, gb, ga, hgP'], by simp [gc, gb, ga, hgL'],
          by simp [gc, gb], Or.inl (by simp),
          by simp only [Function.update_self]; exact iff_of_false (by omega) hz⟩
    obtain ⟨gf, tB, htB, hExB, hbf, hgIf, hgPf, hgLf, hcurf, hT2f, hT2iff_f⟩ := hBr
    have hcz_drop : cntZeroSlice n da 13 + 1 = cntZeroSlice n d 13 := cntZeroSlice_set_nz hv0 (by omega)
    have hcn2_eq : cntNot2 n da = cntNot2 n d := cntNot2_set_one hv0
    refine ⟨gf, da, 2 + (2 + (2 + tB)), execs_seq q1 (execs_seq q2 (execs_seq q3 hExB)),
      ⟨hbf, hgIf, hgPf, hgLf, hT2f,
       ⟨k + 1, by omega, hcurf,
        fun i j hi hj heq => by
          by_cases hik : i = k <;> by_cases hjk : j = k
          · omega
          · subst hik; exact absurd heq.symm (hv_not_prev j (by omega))
          · subst hjk; exact absurd heq (hv_not_prev i (by omega))
          · exact hdist i j (by omega) (by omega) heq,
        fun j hj => by
          by_cases hjk : j = k
          · subst hjk; exact hv_d0_0
          · exact hall0 j (by omega),
        fun z => by
          rw [sliceGet_update_eq, hAst z]
          by_cases hzv : z = v
          · subst hzv; simp only [↓reduceIte]; rw [if_pos ⟨k, by omega, rfl⟩]
          · have hne : z.val ≠ v.val := fun h => hzv (Fin.ext h)
            rw [if_neg hne]
            by_cases hex : ∃ j < k, a^[j] s = z
            · obtain ⟨j, hj, hje⟩ := hex
              rw [if_pos ⟨j, hj, hje⟩, if_pos ⟨j, by omega, hje⟩]
            · rw [if_neg hex, if_neg]
              rintro ⟨j, hj, hje⟩
              by_cases hjk : j = k
              · subst hjk; exact hzv hje.symm
              · exact hex ⟨j, by omega, hje⟩,
        hT2iff_f, by omega, hcn2_eq.trans hcn2⟩,
       fun k' hk' i hi => by rw [sliceGet_update_ne hk'.symm (by omega) hi, hMem k' hk' i hi]⟩, ?_⟩
    dsimp only [Φ]
    omega

private def stmtTraceCycle : Stmt :=
  seqList [
    setZero R_M,
    copyReg R_T2 R_ONE,
    .whileNz R_T2 (seqList [
      storeArr RB_CYC R_M R_CUR,
      storeArr RB_AST R_CUR R_TWO,
      incReg R_M,
      readA R_CUR R_CUR,
      loadArr R_T1 RB_AST R_CUR,
      .ifLt R_T1 R_TWO (copyReg R_T2 R_ONE) (setZero R_T2)
    ])
  ]

private lemma stmtTraceCycle_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (cStart : Fin n) (M : ℕ) (hMpos : 0 < M) (hMle : M ≤ n)
    (hret : a^[M] cStart = cStart)
    (hdist : ∀ i j, i < M → j < M → a^[i] cStart = a^[j] cStart → i = j)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀)
    (hgCur : g₀ R_CUR = cStart.val)
    (hCycOne : ∀ j < M, sliceGet n d₀ 13 (a^[j] cStart).val = 1) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 20 * M + 5 ∧
      Execs (compile stmtTraceCycle) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧ g₁ R_M = M ∧
      g₁ R_I = g₀ R_I ∧ g₁ R_PIVOT = g₀ R_PIVOT ∧ g₁ R_L = g₀ R_L ∧
      (∀ j < M, sliceGet n d₁ 14 j = (a^[j] cStart).val) ∧
      (∀ z : Fin n, sliceGet n d₁ 13 z.val = if (∃ j < M, a^[j] cStart = z) then 2 else sliceGet n d₀ 13 z.val) ∧
      cntZeroSlice n d₁ 13 = cntZeroSlice n d₀ 13 ∧
      cntNot2 n d₁ + M = cntNot2 n d₀ ∧
      (∀ k, k ≠ 13 → k ≠ 14 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = sliceGet n d₀ k i) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have s1 := execs_setZero (r := R_M) (w := w) (x := x) (g := g₀) (d := d₀) (by omega)
  set g1 := Function.update g₀ R_M 0
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  have s2 := execs_copyReg (dst := R_T2) (src := R_ONE) (w := w) (x := x) (g := g1) (d := d₀)
    hb1.2.2.2.2.1 (by rw [hb1.2.2.1]; omega)
  rw [hb1.2.2.1] at s2
  set g2 := Function.update g1 R_T2 1
  have hb2 : BaseRegs n g2 := baseRegs_update hb1 (by decide)
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    BaseRegs n g ∧ g R_M ≤ M ∧
    g R_I = g₀ R_I ∧ g R_PIVOT = g₀ R_PIVOT ∧ g R_L = g₀ R_L ∧
    (g R_T2 = 0 ∨ g R_T2 = 1) ∧
    g R_CUR = (a^[g R_M] cStart).val ∧
    (g R_T2 = 1 ↔ g R_M < M) ∧
    (∀ j < g R_M, sliceGet n d 14 j = (a^[j] cStart).val) ∧
    (∀ z : Fin n, sliceGet n d 13 z.val = if (∃ j < g R_M, a^[j] cStart = z) then 2 else sliceGet n d₀ 13 z.val) ∧
    cntZeroSlice n d 13 = cntZeroSlice n d₀ 13 ∧
    cntNot2 n d + g R_M = cntNot2 n d₀ ∧
    (∀ k, k ≠ 13 → k ≠ 14 → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d₀ k i)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g _ => 20 * (M - g R_M)
  have hInv0 : Inv g2 d₀ :=
    ⟨hb2, by simp [g2, g1], by simp [g2, g1], by simp [g2, g1], by simp [g2, g1],
     Or.inr (by simp [g2]), by simp [g2, g1, hgCur], by simp [g2, g1, hMpos],
     fun _ h => by simp [g2, g1] at h, fun z => by simp [g2, g1], rfl, by simp [g2, g1],
     fun _ _ _ _ _ => rfl⟩
  have hLoop := execs_whileNz R_T2
    (seqList [
      storeArr RB_CYC R_M R_CUR,
      storeArr RB_AST R_CUR R_TWO,
      incReg R_M,
      readA R_CUR R_CUR,
      loadArr R_T1 RB_AST R_CUR,
      .ifLt R_T1 R_TWO (copyReg R_T2 R_ONE) (setZero R_T2)
    ]) w x Inv Φ (fun _ _ h => h.1.2.2.2.2.1) ?_ g2 d₀ hInv0
  · obtain ⟨gf, df, tL, hExL, ⟨hbf, hMle', hgI, hgP, hgL, _, _, hT2iff, hCyc, hAst, hcz, hcn2, hMem⟩, hT20, htL⟩ := hLoop
    have hMeq : gf R_M = M := by
      by_contra hne
      have := hT2iff.mpr (by omega)
      omega
    have hPhi0 : Φ g2 d₀ = 20 * M := by dsimp only [Φ]; simp [g2, g1]
    exact ⟨gf, df, 1 + (1 + tL), by omega, execs_seq s1 (execs_seq s2 hExL),
      hbf, hMeq, hgI, hgP, hgL, by simpa [hMeq] using hCyc, by simpa [hMeq] using hAst,
      hcz, by simpa [hMeq] using hcn2, hMem⟩
  · intro g d ⟨hb, hMle', hgI, hgP, hgL, hT2, hcur, hT2iff, hCyc, hAst, hcz, hcn2, hMem⟩ hT2nz
    have hMlt : g R_M < M := hT2iff.mp (by omega)
    set v : Fin n := a^[g R_M] cStart
    have hv_ast1 : sliceGet n d 13 v.val = 1 := by
      rw [hAst v, if_neg]
      · exact hCycOne (g R_M) hMlt
      · rintro ⟨j, hj, hje⟩
        have := hdist j (g R_M) (by omega) hMlt hje
        omega
    -- 1. CYC[m] := cur
    have q1 := execs_storeArr (rBase := RB_CYC) (rIdx := R_M) (rVal := R_CUR) (w := w) (x := x) (g := g) (d := d)
      (by decide) (by rw [hb.2.2.2.2.2.2 14 (by omega) (by omega)]; omega)
    rw [hb.2.2.2.2.2.2 14 (by omega) (by omega), hcur] at q1
    set ga := Function.update g R_ADDR (14 * (2 * n + 1) + g R_M)
    set da := Function.update d (14 * (2 * n + 1) + g R_M) v.val
    have hba : BaseRegs n ga := baseRegs_update hb (by decide)
    -- 2. ASTATE[cur] := 2
    have q2 := execs_storeArr (rBase := RB_AST) (rIdx := R_CUR) (rVal := R_TWO) (w := w) (x := x) (g := ga) (d := da)
      (by decide) (by rw [hba.2.2.2.2.2.2 13 (by omega) (by omega), show ga R_CUR = v.val by simp [ga, hcur]]; omega)
    rw [hba.2.2.2.2.2.2 13 (by omega) (by omega), show ga R_CUR = v.val by simp [ga, hcur], hba.2.2.2.1] at q2
    set gb := Function.update ga R_ADDR (13 * (2 * n + 1) + v.val)
    set db := Function.update da (13 * (2 * n + 1) + v.val) 2
    have hbb : BaseRegs n gb := baseRegs_update hba (by decide)
    -- 3. m += 1
    have q3 := execs_incReg (r := R_M) (w := w) (x := x) (g := gb) (d := db)
      hbb.2.2.1 (by simp [gb, ga]; omega)
    rw [show gb R_M = g R_M by simp [gb, ga]] at q3
    set gc := Function.update gb R_M (g R_M + 1)
    have hbc : BaseRegs n gc := baseRegs_update hbb (by decide)
    -- 4. cur := a(cur)
    have q4 := execs_readA_val (dst := R_CUR) (rV := R_CUR) (w := w) (a := a) (b := b) (g := gc) (d := db) (v := v)
      hbc.2.2.1 (by simp [gc, gb, ga, hcur]) hw
    have hav : a v = a^[g R_M + 1] cStart := (Function.iterate_succ_apply' a (g R_M) cStart).symm
    rw [hav] at q4
    set gd := Function.update (Function.update gc R_ADDR (1 + v.val)) R_CUR (a^[g R_M + 1] cStart).val
    have hbd : BaseRegs n gd := baseRegs_update (baseRegs_update hbc (by decide)) (by decide)
    -- 5. t1 := ASTATE[cur]
    have q5 := execs_loadArr (dst := R_T1) (rBase := RB_AST) (rIdx := R_CUR) (w := w) (x := x) (g := gd) (d := db)
      (by rw [hbd.2.2.2.2.2.2 13 (by omega) (by omega), show gd R_CUR = (a^[g R_M + 1] cStart).val by simp [gd]]; omega)
    rw [hbd.2.2.2.2.2.2 13 (by omega) (by omega), show gd R_CUR = (a^[g R_M + 1] cStart).val by simp [gd]] at q5
    set ge := Function.update (Function.update gd R_ADDR (13 * (2 * n + 1) + (a^[g R_M + 1] cStart).val)) R_T1
      (sliceGet n db 13 (a^[g R_M + 1] cStart).val)
    have hbe : BaseRegs n ge := baseRegs_update (baseRegs_update hbd (by decide)) (by decide)
    have hdb13 : ∀ z : Fin n, sliceGet n db 13 z.val =
        if (∃ j < g R_M + 1, a^[j] cStart = z) then 2 else sliceGet n d₀ 13 z.val := by
      intro z
      rw [sliceGet_update_eq, sliceGet_update_ne (by omega) (by omega) (by omega), hAst z]
      by_cases hzv : z = v
      · subst hzv; simp only [↓reduceIte]; rw [if_pos ⟨g R_M, by omega, rfl⟩]
      · have hne : z.val ≠ v.val := fun h => hzv (Fin.ext h)
        rw [if_neg hne]
        by_cases hex : ∃ j < g R_M, a^[j] cStart = z
        · obtain ⟨j, hj, hje⟩ := hex
          rw [if_pos ⟨j, hj, hje⟩, if_pos ⟨j, by omega, hje⟩]
        · rw [if_neg hex, if_neg]
          rintro ⟨j, hj, hje⟩
          by_cases hjm : j = g R_M
          · subst hjm; exact hzv hje.symm
          · exact hex ⟨j, by omega, hje⟩
    -- 6. if t1 < 2 then t2 := 1 else t2 := 0
    have hBr : ∃ gf tB, tB ≤ 3 ∧
        Execs (compile (.ifLt R_T1 R_TWO (copyReg R_T2 R_ONE) (setZero R_T2))) w x ge db gf db tB ∧
        BaseRegs n gf ∧ gf R_M = g R_M + 1 ∧
        gf R_I = g₀ R_I ∧ gf R_PIVOT = g₀ R_PIVOT ∧ gf R_L = g₀ R_L ∧
        gf R_CUR = (a^[g R_M + 1] cStart).val ∧ (gf R_T2 = 0 ∨ gf R_T2 = 1) ∧
        (gf R_T2 = 1 ↔ g R_M + 1 < M) := by
      by_cases hnext : g R_M + 1 < M
      · have hnext1 : sliceGet n db 13 (a^[g R_M + 1] cStart).val = 1 := by
          rw [hdb13, if_neg]
          · exact hCycOne (g R_M + 1) hnext
          · rintro ⟨j, hj, hje⟩
            have := hdist j (g R_M + 1) (by omega) hnext hje
            omega
        have hlt2 : ge R_T1 < ge R_TWO := by
          rw [hbe.2.2.2.1]; simp only [ge, Function.update_self]; rw [hnext1]; omega
        have b1 := execs_copyReg (dst := R_T2) (src := R_ONE) (w := w) (x := x) (g := ge) (d := db)
          hbe.2.2.2.2.1 (by rw [hbe.2.2.1]; omega)
        rw [hbe.2.2.1] at b1
        exact ⟨Function.update ge R_T2 1, 1 + 1, by omega,
          execs_ifLt_true hlt2 b1, baseRegs_update hbe (by decide),
          by simp [ge, gd, gc], by simp [ge, gd, gc, gb, ga, hgI],
          by simp [ge, gd, gc, gb, ga, hgP], by simp [ge, gd, gc, gb, ga, hgL],
          by simp [ge, gd], Or.inr (by simp),
          by simp only [Function.update_self]; exact iff_of_true trivial hnext⟩
      · have hmeq : g R_M + 1 = M := by omega
        have hnext2 : sliceGet n db 13 (a^[g R_M + 1] cStart).val = 2 := by
          rw [hdb13, if_pos ⟨0, by omega, by rw [hmeq, hret]; rfl⟩]
        have hge2 : ge R_TWO ≤ ge R_T1 := by
          rw [hbe.2.2.2.1]; simp only [ge, Function.update_self]; rw [hnext2]
        have b1 := execs_setZero (r := R_T2) (w := w) (x := x) (g := ge) (d := db) (by omega)
        exact ⟨Function.update ge R_T2 0, 1 + 1 + 1, by omega,
          execs_ifLt_false hge2 hbe.2.2.2.2.1 b1, baseRegs_update hbe (by decide),
          by simp [ge, gd, gc], by simp [ge, gd, gc, gb, ga, hgI],
          by simp [ge, gd, gc, gb, ga, hgP], by simp [ge, gd, gc, gb, ga, hgL],
          by simp [ge, gd], Or.inl (by simp),
          by simp only [Function.update_self]; exact iff_of_false (by omega) hnext⟩
    obtain ⟨gf, tB, htB, hExB, hbf, hMf, hgIf, hgPf, hgLf, hcurf, hT2f, hT2iff_f⟩ := hBr
    have hda13 : ∀ z : Fin n, sliceGet n da 13 z.val = sliceGet n d 13 z.val := fun z =>
      sliceGet_update_ne (by omega) (by omega) (by omega)
    have hcz_eq : cntZeroSlice n db 13 = cntZeroSlice n d₀ 13 := by
      have h1 : cntZeroSlice n da 13 = cntZeroSlice n d 13 := cntZeroSlice_congr hda13
      have h2 : cntZeroSlice n db 13 = cntZeroSlice n da 13 :=
        cntZeroSlice_set_two_of_nz (by rw [hda13 v, hv_ast1]; omega)
      omega
    have hcn2_drop : cntNot2 n db + (g R_M + 1) = cntNot2 n d₀ := by
      have h1 : cntNot2 n da = cntNot2 n d := cntNot2_congr hda13
      have h2 : cntNot2 n db + 1 = cntNot2 n da := cntNot2_set_two (by rw [hda13 v, hv_ast1]; omega)
      omega
    refine ⟨gf, db, 2 + (2 + (1 + (2 + (2 + tB)))),
      execs_seq q1 (execs_seq q2 (execs_seq q3 (execs_seq q4 (execs_seq q5 hExB)))),
      ⟨hbf, by omega, hgIf, hgPf, hgLf, hT2f, by rw [hMf]; exact hcurf,
       by rw [hMf]; exact hT2iff_f,
       fun j hj => by
         rw [hMf] at hj
         rw [sliceGet_update_ne (by omega) (by omega) (by omega), sliceGet_update_eq]
         by_cases hjm : j = g R_M
         · subst hjm; simp [v]
         · rw [if_neg hjm]; exact hCyc j (by omega),
       by rw [hMf]; exact hdb13, hcz_eq, by rw [hMf]; exact hcn2_drop,
       fun k hk13 hk14 i hi => by
         rw [sliceGet_update_ne hk13.symm (by omega) hi, sliceGet_update_ne hk14.symm (by omega) hi,
           hMem k hk13 hk14 i hi]⟩, ?_⟩
    dsimp only [Φ]
    rw [hMf]
    omega

private def stmtCleanupPrefix : Stmt :=
  seqList [
    copyReg R_CUR R_I,
    loadArr R_T1 RB_AST R_CUR,
    .whileLt R_T1 R_TWO (seqList [
      storeArr RB_AST R_CUR R_TWO,
      readA R_CUR R_CUR,
      loadArr R_T1 RB_AST R_CUR
    ])
  ]

private lemma stmtCleanupPrefix_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (s : Fin n) (pLen : ℕ)
    (hdist : ∀ i j, i < pLen → j < pLen → a^[i] s = a^[j] s → i = j)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀)
    (hgI : g₀ R_I = s.val)
    (hPrefOne : ∀ j < pLen, sliceGet n d₀ 13 (a^[j] s).val = 1)
    (hStopTwo : sliceGet n d₀ 13 (a^[pLen] s).val = 2) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 12 * pLen + 6 ∧
      Execs (compile stmtCleanupPrefix) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧ g₁ R_I = s.val ∧ g₁ R_PIVOT = g₀ R_PIVOT ∧ g₁ R_L = g₀ R_L ∧
      (∀ z : Fin n, sliceGet n d₁ 13 z.val = if (∃ j < pLen, a^[j] s = z) then 2 else sliceGet n d₀ 13 z.val) ∧
      cntZeroSlice n d₁ 13 = cntZeroSlice n d₀ 13 ∧
      cntNot2 n d₁ + pLen = cntNot2 n d₀ ∧
      (∀ k, k ≠ 13 → ∀ i < 2 * n + 1, sliceGet n d₁ k i = sliceGet n d₀ k i) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have s1 := execs_copyReg (dst := R_CUR) (src := R_I) (w := w) (x := x) (g := g₀) (d := d₀)
    hb₀.2.2.2.2.1 (by rw [hgI]; omega)
  rw [hgI] at s1
  set g1 := Function.update g₀ R_CUR s.val
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  have s2 := execs_loadArr (dst := R_T1) (rBase := RB_AST) (rIdx := R_CUR) (w := w) (x := x) (g := g1) (d := d₀)
    (by rw [hb1.2.2.2.2.2.2 13 (by omega) (by omega), show g1 R_CUR = s.val by simp [g1]]; omega)
  rw [hb1.2.2.2.2.2.2 13 (by omega) (by omega), show g1 R_CUR = s.val by simp [g1]] at s2
  set g2 := Function.update (Function.update g1 R_ADDR (13 * (2 * n + 1) + s.val)) R_T1 (sliceGet n d₀ 13 s.val)
  have hb2 : BaseRegs n g2 := baseRegs_update (baseRegs_update hb1 (by decide)) (by decide)
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    BaseRegs n g ∧ g R_I = s.val ∧ g R_PIVOT = g₀ R_PIVOT ∧ g R_L = g₀ R_L ∧
    (∃ steps, steps ≤ pLen ∧ g R_CUR = (a^[steps] s).val ∧
      g R_T1 = sliceGet n d 13 (a^[steps] s).val ∧
      (∀ z : Fin n, sliceGet n d 13 z.val = if (∃ j < steps, a^[j] s = z) then 2 else sliceGet n d₀ 13 z.val) ∧
      cntZeroSlice n d 13 = cntZeroSlice n d₀ 13 ∧
      cntNot2 n d + steps = cntNot2 n d₀) ∧
    (∀ k, k ≠ 13 → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d₀ k i)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun _ d => 12 * cntNot2 n d
  have hInv0 : Inv g2 d₀ :=
    ⟨hb2, by simp [g2, g1, hgI], by simp [g2, g1], by simp [g2, g1],
     ⟨0, Nat.zero_le pLen, by simp [g2, g1], by simp [g2], fun z => by simp, rfl, by omega⟩,
     fun _ _ _ _ => rfl⟩
  have hLoop := execs_whileLt R_T1 R_TWO
    (seqList [storeArr RB_AST R_CUR R_TWO, readA R_CUR R_CUR, loadArr R_T1 RB_AST R_CUR])
    w x Inv Φ (fun _ _ h => h.1.2.2.2.2.1) ?_ g2 d₀ hInv0
  · obtain ⟨gf, df, tL, hExL, ⟨hbf, hgIf, hgPf, hgLf, ⟨steps, hsle, _, hT1f, hAstf, hcz, hcn2⟩, hMem⟩, hge2, htL⟩ := hLoop
    have hs_eq : steps = pLen := by
      by_contra hne
      have hslt : steps < pLen := by omega
      have h1 : sliceGet n df 13 (a^[steps] s).val = 1 := by
        rw [hAstf, if_neg]
        · exact hPrefOne steps hslt
        · rintro ⟨j, hj, hje⟩
          have := hdist j steps (by omega) hslt hje; omega
      rw [hbf.2.2.2.1, hT1f, h1] at hge2; omega
    subst hs_eq
    dsimp only [Φ] at htL
    exact ⟨gf, df, 1 + (2 + tL), by omega, execs_seq s1 (execs_seq s2 hExL),
      hbf, hgIf, hgPf, hgLf, hAstf, hcz, hcn2, hMem⟩
  · intro g d ⟨hb, hgI', hgP', hgL', ⟨steps, hsle, hcur, hT1, hAst, hcz, hcn2⟩, hMem⟩ hlt2
    have hslt : steps < pLen := by
      by_contra hge
      have hseq : steps = pLen := by omega
      have h2 : sliceGet n d 13 (a^[steps] s).val = 2 := by
        rw [hAst]; split_ifs
        · rfl
        · rw [hseq]; exact hStopTwo
      rw [hb.2.2.2.1, hT1, h2] at hlt2; omega
    set v : Fin n := a^[steps] s
    have hv1 : sliceGet n d 13 v.val = 1 := by
      rw [hAst, if_neg]
      · exact hPrefOne steps hslt
      · rintro ⟨j, hj, hje⟩
        have := hdist j steps (by omega) hslt hje; omega
    -- 1. ASTATE[cur] := 2
    have q1 := execs_storeArr (rBase := RB_AST) (rIdx := R_CUR) (rVal := R_TWO) (w := w) (x := x) (g := g) (d := d)
      (by decide) (by rw [hb.2.2.2.2.2.2 13 (by omega) (by omega), hcur]; omega)
    rw [hb.2.2.2.2.2.2 13 (by omega) (by omega), hcur, hb.2.2.2.1] at q1
    set ga := Function.update g R_ADDR (13 * (2 * n + 1) + v.val)
    set da := Function.update d (13 * (2 * n + 1) + v.val) 2
    have hba : BaseRegs n ga := baseRegs_update hb (by decide)
    -- 2. cur := a(cur)
    have q2 := execs_readA_val (dst := R_CUR) (rV := R_CUR) (w := w) (a := a) (b := b) (g := ga) (d := da) (v := v)
      hba.2.2.1 (by simp [ga, hcur]) hw
    have hav : a v = a^[steps + 1] s := (Function.iterate_succ_apply' a steps s).symm
    rw [hav] at q2
    set gb := Function.update (Function.update ga R_ADDR (1 + v.val)) R_CUR (a^[steps + 1] s).val
    have hbb : BaseRegs n gb := baseRegs_update (baseRegs_update hba (by decide)) (by decide)
    -- 3. t1 := ASTATE[cur]
    have q3 := execs_loadArr (dst := R_T1) (rBase := RB_AST) (rIdx := R_CUR) (w := w) (x := x) (g := gb) (d := da)
      (by rw [hbb.2.2.2.2.2.2 13 (by omega) (by omega), show gb R_CUR = (a^[steps + 1] s).val by simp [gb]]; omega)
    rw [hbb.2.2.2.2.2.2 13 (by omega) (by omega), show gb R_CUR = (a^[steps + 1] s).val by simp [gb]] at q3
    set gc := Function.update (Function.update gb R_ADDR (13 * (2 * n + 1) + (a^[steps + 1] s).val)) R_T1
      (sliceGet n da 13 (a^[steps + 1] s).val)
    have hcz_eq : cntZeroSlice n da 13 = cntZeroSlice n d₀ 13 :=
      (cntZeroSlice_set_two_of_nz (by omega)).trans hcz
    have hcn2_drop : cntNot2 n da + 1 = cntNot2 n d := cntNot2_set_two (by omega)
    refine ⟨gc, da, 2 + (2 + 2), execs_seq q1 (execs_seq q2 q3),
      ⟨baseRegs_update (baseRegs_update hbb (by decide)) (by decide),
       by simp [gc, gb, ga, hgI'], by simp [gc, gb, ga, hgP'], by simp [gc, gb, ga, hgL'],
       ⟨steps + 1, by omega, by simp [gc, gb], by simp [gc],
        fun z => by
          rw [sliceGet_update_eq, hAst z]
          by_cases hzv : z = v
          · subst hzv; simp only [↓reduceIte]; rw [if_pos ⟨steps, by omega, rfl⟩]
          · have hne : z.val ≠ v.val := fun h => hzv (Fin.ext h)
            rw [if_neg hne]
            by_cases hex : ∃ j < steps, a^[j] s = z
            · obtain ⟨j, hj, hje⟩ := hex
              rw [if_pos ⟨j, hj, hje⟩, if_pos ⟨j, by omega, hje⟩]
            · rw [if_neg hex, if_neg]
              rintro ⟨j, hj, hje⟩
              by_cases hjs : j = steps
              · subst hjs; exact hzv hje.symm
              · exact hex ⟨j, by omega, hje⟩,
        hcz_eq, by omega⟩,
       fun k hk i hi => by rw [sliceGet_update_ne hk.symm (by omega) hi, hMem k hk i hi]⟩, ?_⟩
    dsimp only [Φ]
    omega

private def stmtCycleMarks : Stmt :=
  seqList [
    setZero R_I,
    .whileLt R_I R_N (seqList [
      loadArr R_T1 RB_AST R_I,
      .ifZero R_T1 (seqList [
        stmtWalkZero,
        loadArr R_T1 RB_AST R_CUR,
        .ifLt R_T1 R_TWO (seqList [
          stmtTraceCycle,
          stmtEuclid,
          stmtInitCMin,
          stmtPass1CMin,
          stmtPass2Mark
        ]) .skip,
        stmtCleanupPrefix
      ]) .skip,
      incReg R_I
    ])
  ]

private lemma stmtCycleMarks_spec {B n : ℕ} (hB : 4 ≤ B) (a b : Fin n → Fin n)
    (r : Fin n) (hr_per : r ∈ Function.periodicPts a)
    (g₀ d₀ : ℕ → ℕ) (hb₀ : BaseRegs n g₀)
    (hgPiv : g₀ R_PIVOT = r.val) (hgL : g₀ R_L = Function.minimalPeriod a r)
    (_hL_pos : 0 < g₀ R_L) (hL_le : g₀ R_L ≤ n)
    (hRcyc : ∀ i < g₀ R_L, sliceGet n d₀ 9 i = (a^[i] r).val)
    (hRpos : ∀ v : Fin n, (sliceGet n d₀ 10 v.val = 0 ↔ ∀ p < g₀ R_L, a^[p] r ≠ v) ∧
      (0 < sliceGet n d₀ 10 v.val → sliceGet n d₀ 10 v.val ≤ g₀ R_L ∧
        a^[sliceGet n d₀ 10 v.val - 1] r = v))
    (hReach : ∀ v : Fin n, (sliceGet n d₀ 11 v.val = 0 ∨ sliceGet n d₀ 11 v.val = 1) ∧
      (sliceGet n d₀ 11 v.val = 1 ↔ ∃ u, apply a b u r = v))
    (hAst0 : ∀ i < 2 * n + 1, sliceGet n d₀ 13 i = 0)
    (hD0 : ∀ i < 2 * n + 1, sliceGet n d₀ 0 i = 0) :
    let w := B * Nat.clog 2 (2 * n + 3)
    ∃ g₁ d₁ t, t ≤ 250 * n + 20 ∧
      Execs (compile stmtCycleMarks) w (encode a b) g₀ d₀ g₁ d₁ t ∧
      BaseRegs n g₁ ∧ g₁ R_PIVOT = r.val ∧
      (∀ y : Fin n, d₁ y.val = 1 ↔ H1MarkPred a b r y) := by
  intro w
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := two_pow_w_bound B n hB
  let x := encode a b
  have s1 := execs_setZero (r := R_I) (w := w) (x := x) (g := g₀) (d := d₀) (by omega)
  set g1 := Function.update g₀ R_I 0
  have hb1 : BaseRegs n g1 := baseRegs_update hb₀ (by decide)
  let Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun g d =>
    BaseRegs n g ∧ g R_I ≤ n ∧ g R_PIVOT = r.val ∧ g R_L = Function.minimalPeriod a r ∧
    (∀ z : Fin n, sliceGet n d 13 z.val = 0 ∨ sliceGet n d 13 z.val = 2) ∧
    (∀ z : Fin n, z.val < g R_I → sliceGet n d 13 z.val = 2) ∧
    (∀ z : Fin n, sliceGet n d 13 z.val = 2 → sliceGet n d 13 (a z).val = 2) ∧
    (∀ y : Fin n, sliceGet n d 13 y.val = 0 → sliceGet n d 0 y.val = 0) ∧
    (∀ y : Fin n, sliceGet n d 13 y.val = 2 → (sliceGet n d 0 y.val = 1 ↔ H1MarkPred a b r y)) ∧
    (∀ k, k = 9 ∨ k = 10 ∨ k = 11 → ∀ i < 2 * n + 1, sliceGet n d k i = sliceGet n d₀ k i)
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun g d =>
    60 * (n - g R_I) + 20 * cntZeroSlice n d 13 + 150 * cntNot2 n d
  have hInv0 : Inv g1 d₀ :=
    ⟨hb1, by simp [g1], by simp [g1, hgPiv], by simp [g1, hgL],
     fun z => Or.inl (hAst0 z.val (by omega)),
     fun _ h => by simp [g1] at h,
     fun z hz => by rw [hAst0 z.val (by omega)] at hz; omega,
     fun y _ => hD0 y.val (by omega),
     fun y hy => by rw [hAst0 y.val (by omega)] at hy; omega,
     fun _ _ _ _ => rfl⟩
  have hLoop := execs_whileLt R_I R_N
    (seqList [
      loadArr R_T1 RB_AST R_I,
      .ifZero R_T1 (seqList [
        stmtWalkZero,
        loadArr R_T1 RB_AST R_CUR,
        .ifLt R_T1 R_TWO (seqList [
          stmtTraceCycle,
          stmtEuclid,
          stmtInitCMin,
          stmtPass1CMin,
          stmtPass2Mark
        ]) .skip,
        stmtCleanupPrefix
      ]) .skip,
      incReg R_I
    ]) w x Inv Φ (fun _ _ h => h.1.2.2.2.2.1) ?_ g1 d₀ hInv0
  · obtain ⟨gf, df, tL, hExL, ⟨hbf, hile, hpivf, _, _, hDone2, _, _, hMarks2, _⟩, hge, htL⟩ := hLoop
    have hi_eq : gf R_I = n := by rw [hbf.2.1] at hge; omega
    have hcz0 := cntZeroSlice_le n d₀ 13
    have hcn0 := cntNot2_le n d₀
    have hPhi0 : Φ g1 d₀ ≤ 230 * n := by dsimp only [Φ]; simp [g1]; omega
    refine ⟨gf, df, 1 + tL, by omega, execs_seq s1 hExL, hbf, hpivf, fun y => ?_⟩
    have hy2 : sliceGet n df 13 y.val = 2 := hDone2 y (by rw [hi_eq]; exact y.isLt)
    have hm := hMarks2 y hy2
    simpa [sliceGet] using hm
  · intro g d ⟨hb, hile, hpiv, hLf, hAst02, hDone2, hClosed2, hDzero, hMarks2, hMem91011⟩ hlt
    have hi_lt : g R_I < n := by rw [hb.2.1] at hlt; exact hlt
    set s : Fin n := ⟨g R_I, hi_lt⟩
    have hs_val : s.val = g R_I := rfl
    have hClosed2_iter : ∀ z : Fin n, sliceGet n d 13 z.val = 2 → ∀ m, sliceGet n d 13 (a^[m] z).val = 2 := by
      intro z hz m
      induction m with
      | zero => exact hz
      | succ m ih => rw [Function.iterate_succ_apply']; exact hClosed2 _ ih
    -- 1. t1 := ASTATE[i]
    have p1 := execs_loadArr (dst := R_T1) (rBase := RB_AST) (rIdx := R_I) (w := w) (x := x) (g := g) (d := d)
      (by rw [hb.2.2.2.2.2.2 13 (by omega) (by omega)]; omega)
    rw [hb.2.2.2.2.2.2 13 (by omega) (by omega)] at p1
    set ga := Function.update (Function.update g R_ADDR (13 * (2 * n + 1) + s.val)) R_T1 (sliceGet n d 13 s.val)
    have hba : BaseRegs n ga := baseRegs_update (baseRegs_update hb (by decide)) (by decide)
    rcases hAst02 s with hs0 | hs2
    · -- ASTATE[s] = 0: walk 0 -> 1, optionally process cycle, cleanup prefix 1 -> 2
      have hga_t1 : ga R_T1 = 0 := by simp [ga]; exact hs0
      obtain ⟨gW, dW, tW, k, hk_pos, hk_le, htW, hExW, hbW, hgWI, hgWP, hgWL, hgWCur, hdistW, hall0W,
        hAstW, hWnz, hczW, hcn2W, hMemW⟩ :=
        stmtWalkZero_spec hB a b s ga d hba (by simp [ga, hs_val]) hAst02 hs0
      have hWP : gW R_PIVOT = r.val := hgWP.trans (by simp [ga, hpiv])
      have hWL : gW R_L = Function.minimalPeriod a r := hgWL.trans (by simp [ga, hLf])
      -- Load t1 := ASTATE[cur]
      have p2 := execs_loadArr (dst := R_T1) (rBase := RB_AST) (rIdx := R_CUR) (w := w) (x := x) (g := gW) (d := dW)
        (by rw [hbW.2.2.2.2.2.2 13 (by omega) (by omega), hgWCur]; omega)
      rw [hbW.2.2.2.2.2.2 13 (by omega) (by omega), hgWCur] at p2
      set gW1 := Function.update (Function.update gW R_ADDR (13 * (2 * n + 1) + (a^[k] s).val)) R_T1
        (sliceGet n dW 13 (a^[k] s).val)
      have hbW1 : BaseRegs n gW1 := baseRegs_update (baseRegs_update hbW (by decide)) (by decide)
      -- Split on whether a^[k] s hit a walk vertex (ASTATE = 1, new cycle) or an old vertex (ASTATE = 2)
      have hCycleBranch : ∃ gC dC tC pLen, pLen ≤ k ∧
          Execs (compile (.ifLt R_T1 R_TWO (seqList [stmtTraceCycle, stmtEuclid, stmtInitCMin, stmtPass1CMin, stmtPass2Mark]) .skip))
            w x gW1 dW gC dC tC ∧
          BaseRegs n gC ∧ gC R_I = s.val ∧ gC R_PIVOT = r.val ∧ gC R_L = Function.minimalPeriod a r ∧
          (∀ j < pLen, sliceGet n dC 13 (a^[j] s).val = 1) ∧
          sliceGet n dC 13 (a^[pLen] s).val = 2 ∧
          (∀ z : Fin n, sliceGet n dC 13 z.val = 1 ↔ ∃ j < pLen, a^[j] s = z) ∧
          (∀ z : Fin n, sliceGet n dC 13 z.val = 0 ∨ sliceGet n dC 13 z.val = 1 ∨ sliceGet n dC 13 z.val = 2) ∧
          (∀ z : Fin n, sliceGet n d 13 z.val = 2 → sliceGet n dC 13 z.val = 2) ∧
          (∀ z : Fin n, sliceGet n dC 13 z.val = 2 → sliceGet n dC 13 (a z).val = 2) ∧
          (∀ j < pLen, a^[j] s ∉ Function.periodicPts a) ∧
          (∀ y : Fin n, sliceGet n dC 13 y.val ≠ 2 → sliceGet n dC 0 y.val = 0) ∧
          (∀ y : Fin n, sliceGet n dC 13 y.val = 2 → (sliceGet n dC 0 y.val = 1 ↔ H1MarkPred a b r y)) ∧
          (∀ k', k' = 9 ∨ k' = 10 ∨ k' = 11 → ∀ i < 2 * n + 1, sliceGet n dC k' i = sliceGet n d₀ k' i) ∧
          cntZeroSlice n dC 13 = cntZeroSlice n dW 13 ∧
          tC + 150 * cntNot2 n dC ≤ 150 * cntNot2 n dW + 25 := by
        by_cases hHit1 : ∃ j0 < k, a^[j0] s = a^[k] s
        · -- Case B: NEW CYCLE of length M = k - j0 starting at cStart = a^[k] s = a^[j0] s!
          obtain ⟨j0, hj0_lt, hj0_eq⟩ := hHit1
          set M := k - j0
          have hMpos : 0 < M := by omega
          have hMle : M ≤ n := by omega
          set cStart : Fin n := a^[k] s
          have hcStart_eq : a^[j0] s = cStart := hj0_eq
          have hcIter : ∀ j, a^[j] cStart = a^[j0 + j] s := fun j => by
            rw [← hcStart_eq, ← Function.iterate_add_apply, Nat.add_comm]
          have hret : a^[M] cStart = cStart := by
            rw [hcIter M, show j0 + M = k by omega]
          have hdistC : ∀ i j, i < M → j < M → a^[i] cStart = a^[j] cStart → i = j := by
            intro i j hi hj heq
            rw [hcIter i, hcIter j] at heq
            have := hdistW (j0 + i) (j0 + j) (by omega) (by omega) heq
            omega
          have hAst_k1 : sliceGet n dW 13 cStart.val = 1 := by
            rw [hAstW cStart, if_pos ⟨j0, hj0_lt, hcStart_eq⟩]
          have hCycOne : ∀ j < M, sliceGet n dW 13 (a^[j] cStart).val = 1 := by
            intro j hj; rw [hAstW, if_pos ⟨j0 + j, by omega, (hcIter j).symm⟩]
          have hlt2 : gW1 R_T1 < gW1 R_TWO := by
            rw [hbW1.2.2.2.1]; simp only [gW1, Function.update_self]; change sliceGet n dW 13 cStart.val < 2; omega
          -- Run 5 cycle steps: trace, Euclid, initCMin, pass1, pass2
          obtain ⟨gT, dT, tT, htT, hExT, hbT, hTM, hgTI, hgTP, hgTL, hCycT, hAstT, hczT, hcn2T, hMemT⟩ :=
            stmtTraceCycle_spec hB a b cStart M hMpos hMle hret hdistC gW1 dW hbW1
              (by simp [gW1, hgWCur]) hCycOne
          have hTI : gT R_I = s.val := hgTI.trans (by simp [gW1, hgWI])
          have hTP : gT R_PIVOT = r.val := hgTP.trans (by simp [gW1, hWP])
          have hTL : gT R_L = Function.minimalPeriod a r := hgTL.trans (by simp [gW1, hWL])
          obtain ⟨gE, tE, htE, hExE, hbE, hEG, hEGpos, hEGle, hEI, hEP, hEL, hEM⟩ :=
            stmtEuclid_spec hB a b gT dT hbT (by omega) (by omega) (by omega)
          obtain ⟨gI, dI, tI, htI, hExI, hbI, hII, hIP, hIL, hIM, hIG, hCMin0, hMemI⟩ :=
            stmtInitCMin_spec hB a b gE dT hbE (by omega)
          have hCycI : ∀ j < gI R_M, sliceGet n dI 14 j = (a^[j] cStart).val := fun j hj => by
            rw [hMemI 14 (by omega) j (by omega)]; exact hCycT j (by omega)
          obtain ⟨gP1, dP1, tP1, htP1, hExP1, hbP1, hP1I, hP1P, hP1L, hP1M, hP1G, hCMin1, hMemP1⟩ :=
            stmtPass1CMin_spec hB a b cStart gI dI hbI (by omega) (by omega) (by omega) (by omega) hCycI
              (fun rem hrem => hCMin0 rem (by omega))
          have hMem91011_P1 : ∀ k', k' = 9 ∨ k' = 10 ∨ k' = 11 → ∀ i < 2 * n + 1,
              sliceGet n dP1 k' i = sliceGet n d₀ k' i := by
            intro k' hk' i hi
            rw [hMemP1 k' (by rcases hk' with rfl | rfl | rfl <;> omega) i hi,
              hMemI k' (by rcases hk' with rfl | rfl | rfl <;> omega) i hi,
              hMemT k' (by rcases hk' with rfl | rfl | rfl <;> omega) (by rcases hk' with rfl | rfl | rfl <;> omega) i hi,
              hMemW k' (by rcases hk' with rfl | rfl | rfl <;> omega) i hi,
              hMem91011 k' hk' i hi]
          have hP1L_eq : gP1 R_L = g₀ R_L := by omega
          have hCycP1 : ∀ j < gP1 R_M, sliceGet n dP1 14 j = (a^[j] cStart).val := fun j hj => by
            rw [hMemP1 14 (by omega) j (by omega)]; exact hCycI j (by omega)
          obtain ⟨gP2, dP2, tP2, htP2, hExP2, hbP2, hP2I, hP2P, hP2L, hDoneC, hUnC, hMemP2⟩ :=
            stmtPass2Mark_spec hB a b r cStart hr_per gP1 dP1 hbP1
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (by rw [hP1M, hIM, hEM, hTM]; exact hret)
              (by rw [hP1M, hIM, hEM, hTM]; exact hdistC)
              (by rw [hP1G, hIG, hEG, hP1L, hIL, hEL, hP1M, hIM, hEM])
              (fun i hi => by rw [hMem91011_P1 9 (Or.inl rfl) i (by omega)]; exact hRcyc i (by omega))
              (fun v => by rw [hMem91011_P1 10 (Or.inr (Or.inl rfl)) v.val (by omega), hP1L_eq]; exact hRpos v)
              (fun v => by rw [hMem91011_P1 11 (Or.inr (Or.inr rfl)) v.val (by omega)]; exact hReach v)
              hCycP1 (by simpa only [hP1G, hP1M] using hCMin1)
          -- Characterize slice 13 of dP2 (= slice 13 of dT)
          have hAst_P2 : ∀ z : Fin n, sliceGet n dP2 13 z.val =
              if (∃ j < M, a^[j] cStart = z) then 2 else sliceGet n dW 13 z.val := fun z => by
            rw [hMemP2 13 (by omega) z.val (by omega), hMemP1 13 (by omega) z.val (by omega),
              hMemI 13 (by omega) z.val (by omega), hAstT z]
          have hD_P1 : ∀ z : Fin n, sliceGet n dP1 0 z.val = sliceGet n d 0 z.val := fun z => by
            rw [hMemP1 0 (by omega) z.val (by omega), hMemI 0 (by omega) z.val (by omega),
              hMemT 0 (by omega) (by omega) z.val (by omega), hMemW 0 (by omega) z.val (by omega)]
          have hcz_P2 : cntZeroSlice n dP2 13 = cntZeroSlice n dW 13 :=
            (cntZeroSlice_congr (fun z => by
              rw [hMemP2 13 (by omega) z.val (by omega), hMemP1 13 (by omega) z.val (by omega),
                hMemI 13 (by omega) z.val (by omega)])).trans hczT
          have hcn2_P2 : cntNot2 n dP2 + M = cntNot2 n dW := by
            have h := cntNot2_congr (d₁ := dP2) (d₂ := dT) (fun z => by
              rw [hMemP2 13 (by omega) z.val (by omega), hMemP1 13 (by omega) z.val (by omega),
                hMemI 13 (by omega) z.val (by omega)])
            omega
          refine ⟨gP2, dP2, 1 + (tT + (tE + (tI + (tP1 + tP2)))), j0, by omega,
            execs_ifLt_true hlt2 (execs_seq hExT (execs_seq hExE (execs_seq hExI (execs_seq hExP1 hExP2)))),
            hbP2, by omega, hP2P, hP2L,
            fun j hj => by
              rw [hAst_P2, if_neg]
              · rw [hAstW, if_pos ⟨j, by omega, rfl⟩]
              · rintro ⟨m, hm, hme⟩
                rw [hcIter m] at hme
                have := hdistW (j0 + m) j (by omega) (by omega) hme; omega,
            by rw [hAst_P2, if_pos ⟨0, hMpos, hcStart_eq.symm⟩],
            fun z => by
              rw [hAst_P2 z, hAstW z]
              constructor
              · intro h1
                by_cases hC : ∃ m < M, a^[m] cStart = z
                · rw [if_pos hC] at h1; omega
                · rw [if_neg hC] at h1
                  by_cases hW : ∃ j < k, a^[j] s = z
                  · obtain ⟨j, hj, hje⟩ := hW
                    by_cases hjlt : j < j0
                    · exact ⟨j, hjlt, hje⟩
                    · exact absurd ⟨j - j0, by omega, by rw [hcIter, show j0 + (j - j0) = j by omega]; exact hje⟩ hC
                  · rw [if_neg hW] at h1
                    rcases hAst02 z with h0 | h2 <;> omega
              · rintro ⟨j, hj, hje⟩
                rw [if_neg, if_pos ⟨j, by omega, hje⟩]
                rintro ⟨m, hm, hme⟩
                rw [hcIter m] at hme
                have := hdistW (j0 + m) j (by omega) (by omega) (hme.trans hje.symm); omega,
            fun z => by
              rw [hAst_P2 z, hAstW z]
              split_ifs
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl rfl)
              · rcases hAst02 z with h0 | h2
                · exact Or.inl h0
                · exact Or.inr (Or.inr h2),
            fun z hz2 => by
              rw [hAst_P2 z]
              split_ifs
              · rfl
              · rw [hAstW z, if_neg]
                · exact hz2
                · rintro ⟨j, hj, hje⟩; have := hall0W j hj; rw [hje] at this; omega,
            fun z hz2 => by
              rw [hAst_P2 z] at hz2
              by_cases hC : ∃ m < M, a^[m] cStart = z
              · obtain ⟨m, hm, hme⟩ := hC
                rw [hAst_P2 (a z), if_pos]
                by_cases hmlt : m + 1 < M
                · exact ⟨m + 1, hmlt, by rw [← hme, Function.iterate_succ_apply']⟩
                · exact ⟨0, hMpos, by rw [← hme, ← Function.iterate_succ_apply' a m cStart, show m.succ = M by omega, hret]; rfl⟩
              · rw [if_neg hC, hAstW z] at hz2
                have hnotW : ¬ ∃ j < k, a^[j] s = z := by
                  intro hex; rw [if_pos hex] at hz2; omega
                rw [if_neg hnotW] at hz2
                have haz2 : sliceGet n d 13 (a z).val = 2 := hClosed2 z hz2
                rw [hAst_P2 (a z)]
                split_ifs
                · rfl
                · rw [hAstW (a z), if_neg]
                  · exact haz2
                  · rintro ⟨j, hj, hje⟩; have := hall0W j hj; rw [hje] at this; omega,
            fun j hj hper => by
              -- Prefix vertex a^[j] s (j < j0) cannot be periodic: it flows into cycle C!
              have hTpos : 0 < Function.minimalPeriod a (a^[j] s) :=
                Function.minimalPeriod_pos_of_mem_periodicPts hper
              have hTper : Function.IsPeriodicPt a (Function.minimalPeriod a (a^[j] s)) (a^[j] s) :=
                Function.isPeriodicPt_minimalPeriod a (a^[j] s)
              set mult := j0 + 1
              have hmul : j0 - j ≤ mult * Function.minimalPeriod a (a^[j] s) :=
                Nat.le_trans (by omega) (Nat.le_mul_of_pos_right mult hTpos)
              have hret_m : ∀ q, a^[q * Function.minimalPeriod a (a^[j] s)] (a^[j] s) = a^[j] s := by
                intro q; induction q with
                | zero => simp
                | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hTper, ih]
              set rem := (mult * Function.minimalPeriod a (a^[j] s) - (j0 - j)) % M
              have hperC : Function.IsPeriodicPt a M cStart := hret
              have hEq : a^[j] s = a^[j0 + rem] s := by
                rw [← hcIter rem, hperC.iterate_mod_apply, ← hcStart_eq,
                  ← Function.iterate_add_apply]
                rw [show mult * Function.minimalPeriod a (a^[j] s) - (j0 - j) + j0 =
                    mult * Function.minimalPeriod a (a^[j] s) + j by omega,
                  Function.iterate_add_apply, hret_m mult]
              have hremlt : rem < M := Nat.mod_lt _ hMpos
              have := hdistW j (j0 + rem) (by omega) (by omega) hEq
              omega,
            fun y hy_ne2 => by
              have hnotC : ∀ m < gP1 R_M, a^[m] cStart ≠ y := by
                intro m hm heq
                rw [hP1M, hIM, hEM, hTM] at hm
                exact hy_ne2 (by rw [hAst_P2 y, if_pos ⟨m, hm, heq⟩])
              rw [hUnC y hnotC, hD_P1 y]
              apply hDzero y
              rcases hAst02 y with h0 | h2
              · exact h0
              · exfalso; apply hy_ne2
                rw [hAst_P2 y]; split_ifs
                · rfl
                · rw [hAstW y, if_neg]
                  · exact h2
                  · rintro ⟨j, hj, hje⟩; have := hall0W j hj; rw [hje] at this; omega,
            fun y hy2 => by
              rw [hAst_P2 y] at hy2
              by_cases hC : ∃ m < M, a^[m] cStart = y
              · obtain ⟨m, hm, hme⟩ := hC
                subst hme
                exact hDoneC m (by omega)
              · rw [if_neg hC, hAstW y] at hy2
                have hnotW : ¬ ∃ j < k, a^[j] s = y := by
                  intro hex; rw [if_pos hex] at hy2; omega
                rw [if_neg hnotW] at hy2
                have hnotC' : ∀ m < gP1 R_M, a^[m] cStart ≠ y := fun m hm heq =>
                  hC ⟨m, by omega, heq⟩
                rw [hUnC y hnotC', hD_P1 y]
                exact hMarks2 y hy2,
            fun k' hk' i hi => by
              rw [hMemP2 k' (by rcases hk' with rfl | rfl | rfl <;> omega) i hi, hMem91011_P1 k' hk' i hi],
            hcz_P2, by omega⟩
        · -- Case A: a^[k] s was ALREADY 2 (not in walk)! Skip cycle processing, pLen = k
          have hAst_k2 : sliceGet n dW 13 (a^[k] s).val = 2 := by
            rw [hAstW, if_neg hHit1]
            rcases hAst02 (a^[k] s) with h0 | h2
            · rw [hAstW, if_neg hHit1] at hWnz; exact absurd h0 hWnz
            · exact h2
          have hge2 : gW1 R_TWO ≤ gW1 R_T1 := by rw [hbW1.2.2.2.1]; simp [gW1, hAst_k2]
          refine ⟨gW1, dW, 1 + 0 + 1, k, le_refl k,
            execs_ifLt_false hge2 hbW1.2.2.2.2.1 (execs_skip _ _ _ _),
            hbW1, by simp [gW1, hgWI], by simp [gW1, hWP], by simp [gW1, hWL],
            fun j hj => by rw [hAstW, if_pos ⟨j, hj, rfl⟩],
            hAst_k2,
            fun z => by
              rw [hAstW z]
              constructor
              · intro h1
                by_cases hW : ∃ j < k, a^[j] s = z
                · exact hW
                · rw [if_neg hW] at h1; rcases hAst02 z with h0 | h2 <;> omega
              · intro hW; rw [if_pos hW],
            fun z => by
              rw [hAstW z]; split_ifs
              · exact Or.inr (Or.inl rfl)
              · rcases hAst02 z with h0 | h2
                · exact Or.inl h0
                · exact Or.inr (Or.inr h2),
            fun z hz2 => by
              rw [hAstW z, if_neg]
              · exact hz2
              · rintro ⟨j, hj, hje⟩; have := hall0W j hj; rw [hje] at this; omega,
            fun z hz2 => by
              rw [hAstW z] at hz2
              have hnotW : ¬ ∃ j < k, a^[j] s = z := by intro hex; rw [if_pos hex] at hz2; omega
              rw [if_neg hnotW] at hz2
              have haz2 : sliceGet n d 13 (a z).val = 2 := hClosed2 z hz2
              rw [hAstW (a z), if_neg]
              · exact haz2
              · rintro ⟨j, hj, hje⟩; have := hall0W j hj; rw [hje] at this; omega,
            fun j hj hper => by
              -- a^[j] s flows to a^[k] s which has ASTATE = 2 in d -> impossible if periodic!
              have hTpos : 0 < Function.minimalPeriod a (a^[j] s) :=
                Function.minimalPeriod_pos_of_mem_periodicPts hper
              have hTper : Function.IsPeriodicPt a (Function.minimalPeriod a (a^[j] s)) (a^[j] s) :=
                Function.isPeriodicPt_minimalPeriod a (a^[j] s)
              have hmul : k - j ≤ k * Function.minimalPeriod a (a^[j] s) :=
                Nat.le_trans (by omega) (Nat.le_mul_of_pos_right k hTpos)
              have hret_m : ∀ q, a^[q * Function.minimalPeriod a (a^[j] s)] (a^[j] s) = a^[j] s := by
                intro q; induction q with
                | zero => simp
                | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hTper, ih]
              have hk2_d : sliceGet n d 13 (a^[k] s).val = 2 := by
                rw [hAstW, if_neg hHit1] at hAst_k2; exact hAst_k2
              have hj2_d := hClosed2_iter (a^[k] s) hk2_d (k * Function.minimalPeriod a (a^[j] s) - (k - j))
              rw [← Function.iterate_add_apply, show k * Function.minimalPeriod a (a^[j] s) - (k - j) + k =
                  k * Function.minimalPeriod a (a^[j] s) + j by omega,
                Function.iterate_add_apply, hret_m k] at hj2_d
              have := hall0W j hj
              omega,
            fun y hy_ne2 => by
              rw [hMemW 0 (by omega) y.val (by omega)]
              apply hDzero y
              rcases hAst02 y with h0 | h2
              · exact h0
              · exfalso; apply hy_ne2
                rw [hAstW y, if_neg]
                · exact h2
                · rintro ⟨j, hj, hje⟩; have := hall0W j hj; rw [hje] at this; omega,
            fun y hy2 => by
              rw [hAstW y] at hy2
              have hnotW : ¬ ∃ j < k, a^[j] s = y := by intro hex; rw [if_pos hex] at hy2; omega
              rw [if_neg hnotW] at hy2
              rw [hMemW 0 (by omega) y.val (by omega)]
              exact hMarks2 y hy2,
            fun k' hk' i hi => by
              rw [hMemW k' (by rcases hk' with rfl | rfl | rfl <;> omega) i hi, hMem91011 k' hk' i hi],
            rfl, by omega⟩
      obtain ⟨gC, dC, tC, pLen, hpLen_le, hExC, hbC, hgCI, hgCP, hgCL, hPref1, hStop2, hOneIff,
        hAst012C, hMono2C, hClosed2C, hPrefNotPer, hDzeroC, hMarks2C, hMem91011C, hczC, htC⟩ := hCycleBranch
      -- Cleanup prefix 1 -> 2
      obtain ⟨gF, dF, tF, htF, hExF, hbF, hgFI, hgFP, hgFL, hAstF, hczF, hcn2F, hMemF⟩ :=
        stmtCleanupPrefix_spec hB a b s pLen (fun i j hi hj => hdistW i j (by omega) (by omega))
          gC dC hbC hgCI hPref1 hStop2
      have hinc := execs_incReg (r := R_I) (w := w) (x := x) (g := gF) (d := dF)
        hbF.2.2.1 (by rw [hgFI]; omega)
      rw [hgFI] at hinc
      set gOut := Function.update gF R_I (s.val + 1)
      have hF_02 : ∀ z : Fin n, sliceGet n dF 13 z.val = 0 ∨ sliceGet n dF 13 z.val = 2 := by
        intro z
        rw [hAstF z]
        by_cases hP : ∃ j < pLen, a^[j] s = z
        · rw [if_pos hP]; exact Or.inr rfl
        · rw [if_neg hP]
          rcases hAst012C z with h0 | h1 | h2
          · exact Or.inl h0
          · exact absurd ((hOneIff z).mp h1) hP
          · exact Or.inr h2
      have hFs2 : sliceGet n dF 13 s.val = 2 := by
        rw [hAstF s]
        by_cases hp0 : 0 < pLen
        · rw [if_pos ⟨0, hp0, rfl⟩]
        · have hpz : pLen = 0 := by omega
          subst hpz; rw [if_neg (by simp)]; exact hStop2
      refine ⟨gOut, dF, 2 + ((1 + (tW + (2 + (tC + tF)))) + 1),
        execs_seq p1 (execs_seq (execs_ifZero_true hga_t1 (execs_seq hExW (execs_seq p2 (execs_seq hExC hExF)))) hinc),
        ⟨baseRegs_update hbF (by decide), by simp [gOut], by simp [gOut, hgFP, hgCP], by simp [gOut, hgFL, hgCL],
         hF_02,
         fun z hz => by
           simp only [gOut, Function.update_self] at hz
           by_cases hzs : z = s
           · subst hzs; exact hFs2
           · rw [hAstF z]; split_ifs
             · rfl
             · exact hMono2C z (hDone2 z (by omega)),
         fun z hz2 => by
           rw [hAstF z] at hz2
           by_cases hP : ∃ j < pLen, a^[j] s = z
           · obtain ⟨j, hj, hje⟩ := hP
             rw [hAstF (a z)]
             by_cases hjlt : j + 1 < pLen
             · rw [if_pos ⟨j + 1, hjlt, by rw [← hje, Function.iterate_succ_apply']⟩]
             · have hjeq : j + 1 = pLen := by omega
               split_ifs
               · rfl
               · rw [← hje, ← Function.iterate_succ_apply' a j s, show j.succ = pLen by omega]; exact hStop2
           · rw [if_neg hP] at hz2
             rw [hAstF (a z)]; split_ifs
             · rfl
             · exact hClosed2C z hz2,
         fun y hy0 => by
           rw [hMemF 0 (by omega) y.val (by omega)]
           apply hDzeroC y
           intro h2; rw [hAstF y] at hy0; split_ifs at hy0; omega,
         fun y hy2 => by
           rw [hMemF 0 (by omega) y.val (by omega)]
           rw [hAstF y] at hy2
           by_cases hP : ∃ j < pLen, a^[j] s = y
           · obtain ⟨j, hj, hje⟩ := hP
             have hy_not2 : sliceGet n dC 13 y.val ≠ 2 := by rw [← hje, hPref1 j hj]; omega
             have hyD0 : sliceGet n dC 0 y.val = 0 := hDzeroC y hy_not2
             rw [hyD0]
             exact iff_of_false (by omega) (fun h => hPrefNotPer j hj (hje.symm ▸ h.2.2.1))
           · rw [if_neg hP] at hy2
             exact hMarks2C y hy2,
         fun k' hk' i hi => by
           rw [hMemF k' (by rcases hk' with rfl | rfl | rfl <;> omega) i hi, hMem91011C k' hk' i hi]⟩, ?_⟩
      dsimp only [Φ]
      simp only [gOut, Function.update_self]
      omega
    · -- ASTATE[s] = 2: skip and increment R_I
      have hga_t1 : ga R_T1 ≠ 0 := by simp [ga, hs2]
      have hinc := execs_incReg (r := R_I) (w := w) (x := x) (g := ga) (d := d)
        hba.2.2.1 (by simp [ga]; omega)
      rw [show ga R_I = s.val by simp [ga, hs_val]] at hinc
      set gOut := Function.update ga R_I (s.val + 1)
      refine ⟨gOut, d, 2 + ((1 + 0 + 1) + 1),
        execs_seq p1 (execs_seq (execs_ifZero_false hga_t1 hba.2.2.2.2.1 (execs_skip _ _ _ _)) hinc),
        ⟨baseRegs_update hba (by decide), by simp [gOut], by simp [gOut, ga, hpiv],
         by simp [gOut, ga, hLf], hAst02,
         fun z hz => by
           simp only [gOut, Function.update_self] at hz
           by_cases hzs : z = s
           · subst hzs; exact hs2
           · exact hDone2 z (by omega),
         hClosed2, hDzero, hMarks2, hMem91011⟩, ?_⟩
      dsimp only [Φ]
      simp only [gOut, Function.update_self]
      omega

/-! ### 3.9 Phase 7 (`stmtFinish`), Full Program, and Main Theorem `OMA.solution` -/

private def stmtFinish : Stmt :=
  copyReg R_RET R_PIVOT

private def fullStmt : Stmt :=
  seqList [
    stmtInit,
    stmtBuildRev,
    stmtMotherBFS,
    stmtCheckReach,
    stmtFindPivot,
    stmtForwardBFS,
    stmtCycleMarks,
    stmtFinish
  ]

end OMA.SyncTestH1

theorem OMA.solution : OMA.R_sync_test_subquadratic_R1.H1 := by
  intro B hB
  refine ⟨OMA.SyncTestH1.compile OMA.SyncTestH1.fullStmt, 600, ?_⟩
  intro n a b
  dsimp only
  let w := B * Nat.clog 2 (2 * n + 3)
  let x := OMA.S_sync_test_subquadratic.encode a b
  have hw : 20 * (2 * n + 1) + 50 < 2 ^ w := OMA.SyncTestH1.two_pow_w_bound B n hB
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨t0, ht0, hH0⟩ := OMA.SyncTestH1.stmtInit_zero hB a b
    have hHFull : OMA.SyncTestH1.HaltsF (OMA.SyncTestH1.compile OMA.SyncTestH1.fullStmt) w x
        (OMA.S_sync_test_subquadratic.init (2 * 0 + 1)).reg (OMA.S_sync_test_subquadratic.init (2 * 0 + 1)).mem t0 := by
      unfold OMA.SyncTestH1.fullStmt OMA.SyncTestH1.seqList
      exact OMA.SyncTestH1.haltsF_seq_left hH0
    obtain ⟨f, hf0, hstep, hlt, hstop⟩ := hHFull
    refine ⟨f, t0, by omega, hf0, hstep, Or.inl ⟨?_, hlt, hstop⟩⟩
    rintro ⟨r, _⟩
    exact Fin.elim0 r
  · have hn : 0 < n := by omega
    obtain ⟨g0, d0, t0, ht0, hEx0, hb0, hd0⟩ := OMA.SyncTestH1.stmtInit_pos hB hn a b
    obtain ⟨g1, d1, t1, ht1, hEx1, hb1, hRG1, hZero1⟩ :=
      OMA.SyncTestH1.stmtBuildRev_spec hB a b g0 d0 hb0 hd0
    obtain ⟨g2, d2, t2, ht2, hEx2, hb2, hRG2, hlast2, hMom2, hRest2⟩ :=
      OMA.SyncTestH1.stmtMotherBFS_spec hB hn a b g1 d1 hb1 hRG1 hZero1
    have hChk := OMA.SyncTestH1.stmtCheckReach_spec hB hn a b g2 d2 hb2 hRG2 hlast2
      (fun hex => hMom2 hex ⟨g2 OMA.SyncTestH1.R_LAST, hlast2⟩ rfl)
      (fun k hk1 hk2 i hi => hRest2 k (by omega) (by omega) (by omega) (by omega) (by omega) i hi)
      (fun i hi => hRest2 0 (by omega) (by omega) (by omega) (by omega) (by omega) i hi)
    by_cases hHas : ∃ r : Fin n, ∀ q : Fin n, ∃ u, OMA.S_sync_test_subquadratic.apply a b u q = r
    · obtain ⟨g3, d3, t3, ht3, hEx3, hb3, hLast3, hReachAll3, hRest3, hD0_3⟩ := hChk.2 hHas
      have hlast3_lt : g3 OMA.SyncTestH1.R_LAST < n := by omega
      have hReachAll3' : ∀ q : Fin n, ∃ u, OMA.S_sync_test_subquadratic.apply a b u q =
          ⟨g3 OMA.SyncTestH1.R_LAST, hlast3_lt⟩ := by
        intro q
        have hEq : (⟨g3 OMA.SyncTestH1.R_LAST, hlast3_lt⟩ : Fin n) = ⟨g2 OMA.SyncTestH1.R_LAST, hlast2⟩ :=
          Fin.ext hLast3
        rw [hEq]; exact hReachAll3 q
      obtain ⟨g4, d4, t4, ht4, hEx4, hb4, r, hpiv4, hReachAll_r, hr_per, hL4, hLpos4, hLle4,
        hRcyc4, hRpos4, hRest4, hD0_4⟩ :=
        OMA.SyncTestH1.stmtFindPivot_spec hB a b g3 d3 hb3 hlast3_lt hReachAll3' hRest3 hD0_3
      obtain ⟨g5, d5, t5, ht5, hEx5, hb5, hpiv5, hL5, hReach5, hMem5⟩ :=
        OMA.SyncTestH1.stmtForwardBFS_spec hB a b r g4 d4 hb4 hpiv4 hL4 hRest4
      obtain ⟨g6, d6, t6, ht6, hEx6, hb6, hpiv6, hMarks6⟩ :=
        OMA.SyncTestH1.stmtCycleMarks_spec hB a b r hr_per g5 d5 hb5 hpiv5 hL5
          (by omega) (by omega)
          (fun i hi => by rw [hMem5 9 (by omega) (by omega) i (by omega)]; exact hRcyc4 i (by omega))
          (fun v => by rw [hMem5 10 (by omega) (by omega) v.val (by omega), hL5, ← hL4]; exact hRpos4 v)
          hReach5
          (fun i hi => by rw [hMem5 13 (by omega) (by omega) i hi]; exact hRest4 13 (by omega) (by omega) i hi)
          (fun i hi => by rw [hMem5 0 (by omega) (by omega) i hi]; exact hD0_4 i hi)
      have hEx7 : OMA.SyncTestH1.Execs (OMA.SyncTestH1.compile OMA.SyncTestH1.stmtFinish) w x
          g6 d6 (Function.update g6 OMA.SyncTestH1.R_RET r.val) d6 1 := by
        unfold OMA.SyncTestH1.stmtFinish
        have h := OMA.SyncTestH1.execs_copyReg (dst := OMA.SyncTestH1.R_RET) (src := OMA.SyncTestH1.R_PIVOT)
          (w := w) (x := x) (g := g6) (d := d6) hb6.2.2.2.2.1 (by rw [hpiv6]; omega)
        rwa [hpiv6] at h
      have hExFull : OMA.SyncTestH1.Execs (OMA.SyncTestH1.compile OMA.SyncTestH1.fullStmt) w x
          (OMA.S_sync_test_subquadratic.init (2 * n + 1)).reg
          (OMA.S_sync_test_subquadratic.init (2 * n + 1)).mem
          (Function.update g6 OMA.SyncTestH1.R_RET r.val) d6
          (t0 + (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 1))))))) := by
        unfold OMA.SyncTestH1.fullStmt OMA.SyncTestH1.seqList
        exact OMA.SyncTestH1.execs_seq hEx0 (OMA.SyncTestH1.execs_seq hEx1 (OMA.SyncTestH1.execs_seq hEx2
          (OMA.SyncTestH1.execs_seq hEx3 (OMA.SyncTestH1.execs_seq hEx4 (OMA.SyncTestH1.execs_seq hEx5
            (OMA.SyncTestH1.execs_seq hEx6 hEx7))))))
      obtain ⟨f, hf0, hft, hstep⟩ := hExFull
      refine ⟨f, t0 + (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 1)))))), by omega, hf0, hstep,
        Or.inr ⟨r, Function.update g6 OMA.SyncTestH1.R_RET r.val, d6, hft, ?_, ?_, hReachAll_r, hr_per, hMarks6⟩⟩
      · rw [Function.update_of_ne (by decide)]; exact hb6.1
      · simp [OMA.SyncTestH1.R_RET]
    · obtain ⟨t3, ht3, hH3⟩ := hChk.1 hHas
      have hHFull : OMA.SyncTestH1.HaltsF (OMA.SyncTestH1.compile OMA.SyncTestH1.fullStmt) w x
          (OMA.S_sync_test_subquadratic.init (2 * n + 1)).reg
          (OMA.S_sync_test_subquadratic.init (2 * n + 1)).mem (t0 + (t1 + (t2 + t3))) := by
        unfold OMA.SyncTestH1.fullStmt OMA.SyncTestH1.seqList
        exact OMA.SyncTestH1.haltsF_seq_right hEx0 (OMA.SyncTestH1.haltsF_seq_right hEx1
          (OMA.SyncTestH1.haltsF_seq_right hEx2 (OMA.SyncTestH1.haltsF_seq_left hH3)))
      obtain ⟨f, hf0, hstep, hlt, hstop⟩ := hHFull
      exact ⟨f, t0 + (t1 + (t2 + t3)), by omega, hf0, hstep, Or.inl ⟨hHas, hlt, hstop⟩⟩
