import OMAReductions.R_e_triangle_almost_linear_R1
import Mathlib

-- Credit: @fullstackzach

namespace OMA.ETriangleH2

open OMA.S_e_triangle_almost_linear OMA.R_e_triangle_almost_linear_R1

/-! ## Part 1: Randomized Word-RAM DSL and Compositional Trace Semantics -/

private abbrev R_NWORDS : ℕ := 0
private abbrev R_N : ℕ := 1
private abbrev R_ONE : ℕ := 2
private abbrev R_TWO : ℕ := 3
private abbrev R_ZERO : ℕ := 4
private abbrev R_CX : ℕ := 5
private abbrev R_LX : ℕ := 6
private abbrev R_L : ℕ := 7
private abbrev R_M : ℕ := 8
private abbrev R_HALF : ℕ := 9
private abbrev R_YBUF : ℕ := 10
private abbrev R_32 : ℕ := 12

private abbrev R_ANS : ℕ := 13
private abbrev R_PBASE : ℕ := 14
private abbrev R_C1 : ℕ := 15
private abbrev R_J1 : ℕ := 16
private abbrev R_C2 : ℕ := 17
private abbrev R_J2 : ℕ := 18
private abbrev R_C3 : ℕ := 19
private abbrev R_J3 : ℕ := 20
private abbrev R_TH1 : ℕ := 21
private abbrev R_TH2 : ℕ := 22
private abbrev R_TH3 : ℕ := 23
private abbrev R_B1 : ℕ := 24
private abbrev R_B2 : ℕ := 25
private abbrev R_B3 : ℕ := 26
private abbrev R_YLEN : ℕ := 27
private abbrev R_MODP : ℕ := 28
private abbrev R_REP : ℕ := 29
private abbrev R_VOTES : ℕ := 30
private abbrev R_PRES : ℕ := 31

private abbrev R_S1 : ℕ := 32
private abbrev R_S2 : ℕ := 33
private abbrev R_S3 : ℕ := 34
private abbrev R_S4 : ℕ := 35
private abbrev R_S5 : ℕ := 36
private abbrev R_S6 : ℕ := 37
private abbrev R_S7 : ℕ := 38
private abbrev R_S8 : ℕ := 39
private abbrev R_S9 : ℕ := 40
private abbrev R_S10 : ℕ := 41
private abbrev R_S11 : ℕ := 42
private abbrev R_ADDR : ℕ := 43
private abbrev R_PTMP1 : ℕ := 44
private abbrev R_PTMP2 : ℕ := 45
private abbrev R_PTMP3 : ℕ := 46

private abbrev P_OFF : ℕ := 50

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
  | halt (b : Bool)
  | raw (p : Program)
  | seq (s₁ s₂ : Stmt)
  | ifZero (r : ℕ) (t e : Stmt)
  | ifLt (a b : ℕ) (t e : Stmt)
  | whileLt (a b : ℕ) (body : Stmt)
  | whileNz (r : ℕ) (body : Stmt)

private def compile : Stmt → Program
  | .skip => []
  | .instr i => [i]
  | .halt b => [.halt b]
  | .raw p => p
  | .seq s₁ s₂ =>
      let p₁ := compile s₁
      p₁ ++ shiftProg p₁.length (compile s₂)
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

/-! ### 1.2 Compositional Trace Semantics (`Execs`) and Coin Prefix Independence -/

private def Execs (p : Program) (w : ℕ) (x : List ℕ) (coins : ℕ → Bool)
    (τ₀ : ℕ) (g₀ d₀ g₁ d₁ : ℕ → ℕ) (dt : ℕ) : Prop :=
  ∃ f : ℕ → State, f 0 = ⟨τ₀, 0, g₀, d₀⟩ ∧ f dt = ⟨τ₀ + dt, p.length, g₁, d₁⟩ ∧
    ∀ i < dt, (f i).pc < p.length ∧ step p w x coins (f i) = .inr (f (i + 1))

private def Halts (p : Program) (w : ℕ) (x : List ℕ) (coins : ℕ → Bool)
    (τ₀ : ℕ) (g₀ d₀ : ℕ → ℕ) (b : Bool) (dt : ℕ) : Prop :=
  ∃ f : ℕ → State, f 0 = ⟨τ₀, 0, g₀, d₀⟩ ∧
    (∀ i < dt, (f i).pc < p.length ∧ step p w x coins (f i) = .inr (f (i + 1))) ∧
    (f dt).pc < p.length ∧ step p w x coins (f dt) = .inl b

private lemma step_time_eq {p : Program} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool} {s s' : State}
    (h : step p w x coins s = .inr s') : s'.time = s.time + 1 := by
  unfold step at h
  cases hp : p[s.pc]? with
  | none => simp [hp] at h
  | some instr =>
    rw [hp] at h
    cases instr <;> simp at h <;> cases h <;> rfl

private lemma step_coin_indep {p : Program} {w : ℕ} {x : List ℕ} {c₁ c₂ : ℕ → Bool} {s : State}
    (hc : c₁ s.time = c₂ s.time) :
    step p w x c₁ s = step p w x c₂ s := by
  unfold step
  cases hp : p[s.pc]? with
  | none => rfl
  | some instr =>
    cases instr <;> simp [hc]

private lemma execs_time_at {p : Program} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ dt : ℕ} {f : ℕ → State}
    (h0 : (f 0).time = τ₀)
    (hstep : ∀ i < dt, step p w x coins (f i) = .inr (f (i + 1))) :
    ∀ i ≤ dt, (f i).time = τ₀ + i := by
  intro i hi
  induction i with
  | zero => simpa using h0
  | succ k ih =>
    have hk := step_time_eq (hstep k (by omega))
    have := ih (by omega)
    omega

private lemma execs_coin_indep {p : Program} {w : ℕ} {x : List ℕ} {c₁ c₂ : ℕ → Bool}
    {τ₀ dt : ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ}
    (hagree : ∀ j < dt, c₁ (τ₀ + j) = c₂ (τ₀ + j))
    (he : Execs p w x c₁ τ₀ g₀ d₀ g₁ d₁ dt) :
    Execs p w x c₂ τ₀ g₀ d₀ g₁ d₁ dt := by
  obtain ⟨f, h0, hdt, hstep⟩ := he
  have htime := execs_time_at (p := p) (w := w) (x := x) (coins := c₁) (τ₀ := τ₀) (dt := dt)
    (by rw [h0]) (fun i hi => (hstep i hi).2)
  refine ⟨f, h0, hdt, fun i hi => ⟨(hstep i hi).1, ?_⟩⟩
  rw [← step_coin_indep (c₁ := c₁) (c₂ := c₂) (by rw [htime i (by omega)]; exact hagree i hi)]
  exact (hstep i hi).2

private lemma execs_det {p : Program} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ dt₁ dt₂ : ℕ} {g₀ d₀ g₁ d₁ g₂ d₂ : ℕ → ℕ}
    (h1 : Execs p w x coins τ₀ g₀ d₀ g₁ d₁ dt₁)
    (h2 : Execs p w x coins τ₀ g₀ d₀ g₂ d₂ dt₂) :
    dt₁ = dt₂ ∧ g₁ = g₂ ∧ d₁ = d₂ := by
  obtain ⟨f₁, h10, h1e, h1s⟩ := h1
  obtain ⟨f₂, h20, h2e, h2s⟩ := h2
  have hfeq : ∀ i, i ≤ dt₁ → i ≤ dt₂ → f₁ i = f₂ i := by
    intro i hi1 hi2
    induction i with
    | zero => rw [h10, h20]
    | succ k ih =>
      have hk := ih (by omega) (by omega)
      have s1 := (h1s k (by omega)).2
      have s2 := (h2s k (by omega)).2
      rw [hk] at s1
      exact Sum.inr.inj (s1.symm.trans s2)
  have hdt : dt₁ = dt₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hEq := hfeq dt₁ (le_refl _) (by omega)
      have hpc1 : (f₁ dt₁).pc = p.length := by rw [h1e]
      have hpc2 : (f₂ dt₁).pc < p.length := (h2s dt₁ hlt).1
      rw [hEq] at hpc1; omega
    · have hEq := hfeq dt₂ (by omega) (le_refl _)
      have hpc2 : (f₂ dt₂).pc = p.length := by rw [h2e]
      have hpc1 : (f₁ dt₂).pc < p.length := (h1s dt₂ hgt).1
      rw [← hEq] at hpc2; omega
  subst hdt
  have hEq := hfeq dt₁ (le_refl _) (le_refl _)
  rw [h1e, h2e] at hEq
  cases hEq
  exact ⟨rfl, rfl, rfl⟩

private lemma halts_to_run {p : Program} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ dt fuel : ℕ} {g₀ d₀ : ℕ → ℕ} {b : Bool}
    (hfuel : dt + 1 ≤ fuel) (hh : Halts p w x coins τ₀ g₀ d₀ b dt) :
    run p w x coins fuel ⟨τ₀, 0, g₀, d₀⟩ = some b := by
  obtain ⟨f, h0, hstep, _, hstop⟩ := hh
  rw [← h0]
  have hgo : ∀ k, k ≤ dt → ∀ m, (dt - k) + 1 ≤ m → run p w x coins m (f k) = some b := by
    intro k hk
    -- induction on (dt - k)
    obtain ⟨d, hd⟩ : ∃ d, dt - k = d := ⟨dt - k, rfl⟩
    induction d generalizing k with
    | zero =>
      intro m hm
      have hkeq : k = dt := by omega
      subst hkeq
      cases m with
      | zero => omega
      | succ m' => simp [run, hstop]
    | succ d' ih =>
      intro m hm
      cases m with
      | zero => omega
      | succ m' =>
        have hlt : k < dt := by omega
        simp only [run, (hstep k hlt).2]
        exact ih (k + 1) (by omega) (by omega) m' (by omega)
  exact hgo 0 (Nat.zero_le dt) fuel (by omega)

private def HasSubprog (P q : Program) (off : ℕ) : Prop :=
  off + q.length ≤ P.length ∧
  ∀ k < q.length, P[off + k]? = Option.map (shiftInstr off) q[k]?

private lemma step_subprog {P q : Program} {off w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    (hsub : HasSubprog P q off) (s : State) (hs : s.pc < q.length) :
    step P w x coins ⟨s.time, off + s.pc, s.reg, s.mem⟩ =
      Sum.map id (fun s' => ⟨s'.time, off + s'.pc, s'.reg, s'.mem⟩) (step q w x coins s) := by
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

private lemma lift_execs {P q : Program} {off w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ dt : ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ}
    (hsub : HasSubprog P q off) (he : Execs q w x coins τ₀ g₀ d₀ g₁ d₁ dt) :
    ∃ f : ℕ → State, f 0 = ⟨τ₀, off, g₀, d₀⟩ ∧ f dt = ⟨τ₀ + dt, off + q.length, g₁, d₁⟩ ∧
      ∀ i < dt, (f i).pc < P.length ∧ step P w x coins (f i) = .inr (f (i + 1)) := by
  obtain ⟨f, h0, hdt, hstep⟩ := he
  refine ⟨fun i => ⟨(f i).time, off + (f i).pc, (f i).reg, (f i).mem⟩, ?_, ?_, ?_⟩
  · dsimp only; rw [h0]; simp
  · dsimp only; rw [hdt]
  · intro i hi
    obtain ⟨hlt, hst⟩ := hstep i hi
    have hst' := step_subprog (w := w) (x := x) (coins := coins) hsub (f i) hlt
    rw [hst] at hst'
    exact ⟨by dsimp only; have := hsub.1; omega, hst'⟩

private lemma lift_halts {P q : Program} {off w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ dt : ℕ} {g₀ d₀ : ℕ → ℕ} {b : Bool}
    (hsub : HasSubprog P q off) (hh : Halts q w x coins τ₀ g₀ d₀ b dt) :
    ∃ f : ℕ → State, f 0 = ⟨τ₀, off, g₀, d₀⟩ ∧
      (∀ i < dt, (f i).pc < P.length ∧ step P w x coins (f i) = .inr (f (i + 1))) ∧
      (f dt).pc < P.length ∧ step P w x coins (f dt) = .inl b := by
  obtain ⟨f, h0, hstep, hlt_t, hst_t⟩ := hh
  refine ⟨fun i => ⟨(f i).time, off + (f i).pc, (f i).reg, (f i).mem⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [h0]; simp
  · intro i hi
    obtain ⟨hlt, hst⟩ := hstep i hi
    have hst' := step_subprog (w := w) (x := x) (coins := coins) hsub (f i) hlt
    rw [hst] at hst'
    exact ⟨by dsimp only; have := hsub.1; omega, hst'⟩
  · dsimp only; have := hsub.1; omega
  · have hst' := step_subprog (w := w) (x := x) (coins := coins) hsub (f dt) hlt_t
    rw [hst_t] at hst'
    exact hst'

private lemma stitch_traces {P : Program} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {f₁ f₂ : ℕ → State} {t₁ t₂ : ℕ}
    (h1 : ∀ i < t₁, (f₁ i).pc < P.length ∧ step P w x coins (f₁ i) = .inr (f₁ (i + 1)))
    (h2 : ∀ i < t₂, (f₂ i).pc < P.length ∧ step P w x coins (f₂ i) = .inr (f₂ (i + 1)))
    (hjoin : f₁ t₁ = f₂ 0) :
    let f := fun i => if i ≤ t₁ then f₁ i else f₂ (i - t₁)
    f 0 = f₁ 0 ∧ f (t₁ + t₂) = f₂ t₂ ∧
      ∀ i < t₁ + t₂, (f i).pc < P.length ∧ step P w x coins (f i) = .inr (f (i + 1)) := by
  intro f
  refine ⟨by simp [f], ?_, ?_⟩
  · dsimp only [f]
    by_cases ht2 : t₂ = 0
    · subst ht2; simp [hjoin]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left]
  · intro i hi
    by_cases hlt : i < t₁
    · dsimp only [f]
      rw [if_pos (by omega), if_pos (by omega)]
      exact h1 i hlt
    · by_cases heq : i = t₁
      · dsimp only [f]
        rw [heq, if_pos (le_refl _), if_neg (by omega), show t₁ + 1 - t₁ = 1 by omega, hjoin]
        exact h2 0 (by omega)
      · dsimp only [f]
        rw [if_neg (by omega), if_neg (by omega), show i + 1 - t₁ = (i - t₁) + 1 by omega]
        exact h2 (i - t₁) (by omega)

private lemma hasSubprog_prefix (p₁ p₂ : Program) : HasSubprog (p₁ ++ p₂) p₁ 0 := by
  refine ⟨by simp, fun k hk => ?_⟩
  simp only [Nat.zero_add, List.getElem?_append_left hk]
  have hsome : p₁[k]? = some p₁[k] := List.getElem?_eq_getElem hk
  rw [hsome]
  cases p₁[k] <;> simp [shiftInstr]

private lemma hasSubprog_shift_append (pre q suf : Program) :
    HasSubprog (pre ++ shiftProg pre.length q ++ suf) q pre.length := by
  refine ⟨by simp [length_shiftProg], fun k hk => ?_⟩
  have hlen : (pre ++ shiftProg pre.length q).length = pre.length + q.length := by
    simp [length_shiftProg]
  rw [List.getElem?_append_left (by omega)]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp [shiftProg, List.getElem?_map]

private lemma hasSubprog_shift_suffix (pre q : Program) :
    HasSubprog (pre ++ shiftProg pre.length q) q pre.length := by
  simpa using hasSubprog_shift_append pre q []

private lemma execs_skip (w : ℕ) (x : List ℕ) (coins : ℕ → Bool) (τ₀ : ℕ) (g d : ℕ → ℕ) :
    Execs (compile .skip) w x coins τ₀ g d g d 0 :=
  ⟨fun _ => ⟨τ₀, 0, g, d⟩, rfl, rfl, fun _ h => nomatch h⟩

private lemma execs_instr {i : Instr} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ : ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ}
    (h : step [i] w x coins ⟨τ₀, 0, g₀, d₀⟩ = .inr ⟨τ₀ + 1, 1, g₁, d₁⟩) :
    Execs (compile (.instr i)) w x coins τ₀ g₀ d₀ g₁ d₁ 1 := by
  refine ⟨fun k => if k = 0 then ⟨τ₀, 0, g₀, d₀⟩ else ⟨τ₀ + 1, 1, g₁, d₁⟩, rfl, rfl, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact ⟨by simp [compile], h⟩

private lemma halts_halt (b : Bool) (w : ℕ) (x : List ℕ) (coins : ℕ → Bool) (τ₀ : ℕ) (g d : ℕ → ℕ) :
    Halts (compile (.halt b)) w x coins τ₀ g d b 0 :=
  ⟨fun _ => ⟨τ₀, 0, g, d⟩, rfl, (fun _ h => nomatch h), by simp [compile], by simp [compile, step]⟩

private lemma execs_seq {s₁ s₂ : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ t₁ t₂ : ℕ} {g₀ d₀ g₁ d₁ g₂ d₂ : ℕ → ℕ}
    (h1 : Execs (compile s₁) w x coins τ₀ g₀ d₀ g₁ d₁ t₁)
    (h2 : Execs (compile s₂) w x coins (τ₀ + t₁) g₁ d₁ g₂ d₂ t₂) :
    Execs (compile (.seq s₁ s₂)) w x coins τ₀ g₀ d₀ g₂ d₂ (t₁ + t₂) := by
  change Execs (compile s₁ ++ shiftProg (compile s₁).length (compile s₂)) w x coins τ₀ g₀ d₀ g₂ d₂ (t₁ + t₂)
  obtain ⟨f₁, hf10, hf1t, hstep1⟩ := lift_execs (hasSubprog_prefix (compile s₁) _) h1
  obtain ⟨f₂, hf20, hf2t, hstep2⟩ := lift_execs (hasSubprog_shift_suffix (compile s₁) (compile s₂)) h2
  have hst := stitch_traces hstep1 hstep2 (by rw [hf1t, hf20]; simp)
  refine ⟨fun i => if i ≤ t₁ then f₁ i else f₂ (i - t₁), hst.1.trans hf10, ?_, hst.2.2⟩
  rw [hst.2.1, hf2t]
  simp [length_shiftProg, Nat.add_assoc]

private lemma halts_seq_right {s₁ s₂ : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ t₁ t₂ : ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ} {b : Bool}
    (h1 : Execs (compile s₁) w x coins τ₀ g₀ d₀ g₁ d₁ t₁)
    (h2 : Halts (compile s₂) w x coins (τ₀ + t₁) g₁ d₁ b t₂) :
    Halts (compile (.seq s₁ s₂)) w x coins τ₀ g₀ d₀ b (t₁ + t₂) := by
  change Halts (compile s₁ ++ shiftProg (compile s₁).length (compile s₂)) w x coins τ₀ g₀ d₀ b (t₁ + t₂)
  obtain ⟨f₁, hf10, hf1t, hstep1⟩ := lift_execs (hasSubprog_prefix (compile s₁) _) h1
  obtain ⟨f₂, hf20, hstep2, hlt2, hstop2⟩ := lift_halts (hasSubprog_shift_suffix (compile s₁) (compile s₂)) h2
  have hst := stitch_traces hstep1 hstep2 (by rw [hf1t, hf20]; simp)
  refine ⟨fun i => if i ≤ t₁ then f₁ i else f₂ (i - t₁), hst.1.trans hf10, hst.2.2, ?_, ?_⟩
  · rw [hst.2.1]; exact hlt2
  · rw [hst.2.1]; exact hstop2

private lemma execs_ifZero_true {r : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ tt : ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ}
    (hr : g₀ r = 0)
    (ht : Execs (compile t) w x coins (τ₀ + 1) g₀ d₀ g₁ d₁ tt) :
    Execs (compile (.ifZero r t e)) w x coins τ₀ g₀ d₀ g₁ d₁ (1 + tt) := by
  set pt := compile t
  set pe := compile e
  set P := [.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt
  change Execs P w x coins τ₀ g₀ d₀ g₁ d₁ (1 + tt)
  have hlenP : P.length = 2 + pe.length + pt.length := by simp [P, length_shiftProg]; omega
  have hsubT : HasSubprog P pt (2 + pe.length) := by
    have hpre : ([Instr.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
        [Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)]).length = 2 + pe.length := by
      simp [length_shiftProg]; omega
    have h := hasSubprog_shift_suffix
      ([Instr.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
        [Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)]) pt
    rw [hpre] at h; exact h
  obtain ⟨ft, hft0, hft1, hstept⟩ := lift_execs hsubT ht
  have hstep0 : step P w x coins ⟨τ₀, 0, g₀, d₀⟩ = .inr (ft 0) := by
    rw [hft0]; simp [P, step, hr]
  refine ⟨fun i => if i = 0 then ⟨τ₀, 0, g₀, d₀⟩ else ft (i - 1), rfl, ?_, ?_⟩
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hft1, ← hlenP, Nat.add_assoc]
  · intro i hi
    cases i with
    | zero => exact ⟨by simp only [↓reduceIte]; omega, by simpa using hstep0⟩
    | succ k => exact hstept k (by omega)

private lemma execs_ifZero_false {r : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ te : ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ}
    (hr : g₀ r ≠ 0) (hz : g₁ R_ZERO = 0)
    (he : Execs (compile e) w x coins (τ₀ + 1) g₀ d₀ g₁ d₁ te) :
    Execs (compile (.ifZero r t e)) w x coins τ₀ g₀ d₀ g₁ d₁ (1 + te + 1) := by
  set pt := compile t
  set pe := compile e
  set P := [.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt
  change Execs P w x coins τ₀ g₀ d₀ g₁ d₁ (1 + te + 1)
  have hlenP : P.length = 2 + pe.length + pt.length := by simp [P, length_shiftProg]; omega
  have hsubE : HasSubprog P pe 1 := by
    have h := hasSubprog_shift_append [.jumpIfZero r (2 + pe.length)] pe
      ([.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt)
    simpa [P, List.append_assoc] using h
  obtain ⟨fe, hfe0, hfe1, hstepe⟩ := lift_execs hsubE he
  have hstep0 : step P w x coins ⟨τ₀, 0, g₀, d₀⟩ = .inr (fe 0) := by
    rw [hfe0]; simp [P, step, hr]
  have hgetJ : P[1 + pe.length]? = some (.jumpIfZero R_ZERO (2 + pe.length + pt.length)) := by
    have hpre : ([Instr.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe).length = 1 + pe.length := by
      simp [length_shiftProg]; omega
    have : P = ([.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe) ++
        ([.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt) := by
      simp [P, List.append_assoc]
    rw [this, List.getElem?_append_right (by omega), hpre, Nat.sub_self]; rfl
  have hstepJ : step P w x coins (fe te) = .inr ⟨τ₀ + (1 + te + 1), P.length, g₁, d₁⟩ := by
    rw [hfe1, step, hgetJ]
    simp [hz, hlenP, Nat.add_assoc]
  let f : ℕ → State := fun i =>
    if i = 0 then ⟨τ₀, 0, g₀, d₀⟩
    else if i ≤ 1 + te then fe (i - 1)
    else ⟨τ₀ + (1 + te + 1), P.length, g₁, d₁⟩
  refine ⟨f, rfl, by simp [f], ?_⟩
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; exact ⟨by simp only [f, ↓reduceIte]; omega, by simpa [f] using hstep0⟩
  · by_cases hilt : i < 1 + te
    · simp only [f, hi0, ↓reduceIte, show i ≤ 1 + te by omega, show i + 1 ≠ 0 by omega,
        show i + 1 ≤ 1 + te by omega, show i + 1 - 1 = (i - 1) + 1 by omega]
      exact hstepe (i - 1) (by omega)
    · have hieq : i = 1 + te := by omega
      subst hieq
      simp only [f, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, le_refl,
        Nat.add_sub_cancel_left, show ¬(1 + te + 1 ≤ 1 + te) by omega]
      exact ⟨by rw [hfe1]; dsimp only; omega, hstepJ⟩

private lemma halts_ifZero_true {r : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ tt : ℕ} {g₀ d₀ : ℕ → ℕ} {b : Bool}
    (hr : g₀ r = 0)
    (ht : Halts (compile t) w x coins (τ₀ + 1) g₀ d₀ b tt) :
    Halts (compile (.ifZero r t e)) w x coins τ₀ g₀ d₀ b (1 + tt) := by
  set pt := compile t
  set pe := compile e
  set P := [.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt
  change Halts P w x coins τ₀ g₀ d₀ b (1 + tt)
  have hlenP : P.length = 2 + pe.length + pt.length := by simp [P, length_shiftProg]; omega
  have hsubT : HasSubprog P pt (2 + pe.length) := by
    have hpre : ([Instr.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
        [Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)]).length = 2 + pe.length := by
      simp [length_shiftProg]; omega
    have h := hasSubprog_shift_suffix
      ([Instr.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
        [Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)]) pt
    rw [hpre] at h; exact h
  obtain ⟨ft, hft0, hstept, hlt_t, hstop_t⟩ := lift_halts hsubT ht
  have hstep0 : step P w x coins ⟨τ₀, 0, g₀, d₀⟩ = .inr (ft 0) := by
    rw [hft0]; simp [P, step, hr]
  refine ⟨fun i => if i = 0 then ⟨τ₀, 0, g₀, d₀⟩ else ft (i - 1), rfl, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact ⟨by simp only [↓reduceIte]; omega, by simpa using hstep0⟩
    | succ k => exact hstept k (by omega)
  · simp [hlt_t]
  · simp [hstop_t]

private lemma halts_ifZero_false {r : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ te : ℕ} {g₀ d₀ : ℕ → ℕ} {b : Bool}
    (hr : g₀ r ≠ 0)
    (he : Halts (compile e) w x coins (τ₀ + 1) g₀ d₀ b te) :
    Halts (compile (.ifZero r t e)) w x coins τ₀ g₀ d₀ b (1 + te) := by
  set pt := compile t
  set pe := compile e
  set P := [.jumpIfZero r (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt
  change Halts P w x coins τ₀ g₀ d₀ b (1 + te)
  have hlenP : P.length = 2 + pe.length + pt.length := by simp [P, length_shiftProg]; omega
  have hsubE : HasSubprog P pe 1 := by
    have h := hasSubprog_shift_append [.jumpIfZero r (2 + pe.length)] pe
      ([.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt)
    simpa [P, List.append_assoc] using h
  obtain ⟨fe, hfe0, hstepe, hlt_e, hstop_e⟩ := lift_halts hsubE he
  have hstep0 : step P w x coins ⟨τ₀, 0, g₀, d₀⟩ = .inr (fe 0) := by
    rw [hfe0]; simp [P, step, hr]
  refine ⟨fun i => if i = 0 then ⟨τ₀, 0, g₀, d₀⟩ else fe (i - 1), rfl, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact ⟨by simp only [↓reduceIte]; omega, by simpa using hstep0⟩
    | succ k => exact hstepe k (by omega)
  · simp [hlt_e]
  · simp [hstop_e]

private lemma execs_ifLt_true {a b : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ tt : ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ}
    (hlt : g₀ a < g₀ b)
    (ht : Execs (compile t) w x coins (τ₀ + 1) g₀ d₀ g₁ d₁ tt) :
    Execs (compile (.ifLt a b t e)) w x coins τ₀ g₀ d₀ g₁ d₁ (1 + tt) := by
  set pt := compile t
  set pe := compile e
  set P := [.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt
  change Execs P w x coins τ₀ g₀ d₀ g₁ d₁ (1 + tt)
  have hlenP : P.length = 2 + pe.length + pt.length := by simp [P, length_shiftProg]; omega
  have hsubT : HasSubprog P pt (2 + pe.length) := by
    have hpre : ([Instr.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
        [Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)]).length = 2 + pe.length := by
      simp [length_shiftProg]; omega
    have h := hasSubprog_shift_suffix
      ([Instr.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
        [Instr.jumpIfZero R_ZERO (2 + pe.length + pt.length)]) pt
    rw [hpre] at h; exact h
  obtain ⟨ft, hft0, hft1, hstept⟩ := lift_execs hsubT ht
  have hstep0 : step P w x coins ⟨τ₀, 0, g₀, d₀⟩ = .inr (ft 0) := by
    rw [hft0]; simp [P, step, hlt]
  refine ⟨fun i => if i = 0 then ⟨τ₀, 0, g₀, d₀⟩ else ft (i - 1), rfl, ?_, ?_⟩
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hft1, ← hlenP, Nat.add_assoc]
  · intro i hi
    cases i with
    | zero => exact ⟨by simp only [↓reduceIte]; omega, by simpa using hstep0⟩
    | succ k => exact hstept k (by omega)

private lemma execs_ifLt_false {a b : ℕ} {t e : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ te : ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ}
    (hge : g₀ b ≤ g₀ a) (hz : g₁ R_ZERO = 0)
    (he : Execs (compile e) w x coins (τ₀ + 1) g₀ d₀ g₁ d₁ te) :
    Execs (compile (.ifLt a b t e)) w x coins τ₀ g₀ d₀ g₁ d₁ (1 + te + 1) := by
  set pt := compile t
  set pe := compile e
  set P := [.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe ++
    [.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt
  change Execs P w x coins τ₀ g₀ d₀ g₁ d₁ (1 + te + 1)
  have hlenP : P.length = 2 + pe.length + pt.length := by simp [P, length_shiftProg]; omega
  have hsubE : HasSubprog P pe 1 := by
    have h := hasSubprog_shift_append [.jumpIfLt a b (2 + pe.length)] pe
      ([.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt)
    simpa [P, List.append_assoc] using h
  obtain ⟨fe, hfe0, hfe1, hstepe⟩ := lift_execs hsubE he
  have hstep0 : step P w x coins ⟨τ₀, 0, g₀, d₀⟩ = .inr (fe 0) := by
    rw [hfe0]; simp [P, step, Nat.not_lt.mpr hge]
  have hgetJ : P[1 + pe.length]? = some (.jumpIfZero R_ZERO (2 + pe.length + pt.length)) := by
    have hpre : ([Instr.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe).length = 1 + pe.length := by
      simp [length_shiftProg]; omega
    have : P = ([.jumpIfLt a b (2 + pe.length)] ++ shiftProg 1 pe) ++
        ([.jumpIfZero R_ZERO (2 + pe.length + pt.length)] ++ shiftProg (2 + pe.length) pt) := by
      simp [P, List.append_assoc]
    rw [this, List.getElem?_append_right (by omega), hpre, Nat.sub_self]; rfl
  have hstepJ : step P w x coins (fe te) = .inr ⟨τ₀ + (1 + te + 1), P.length, g₁, d₁⟩ := by
    rw [hfe1, step, hgetJ]
    simp [hz, hlenP, Nat.add_assoc]
  let f : ℕ → State := fun i =>
    if i = 0 then ⟨τ₀, 0, g₀, d₀⟩
    else if i ≤ 1 + te then fe (i - 1)
    else ⟨τ₀ + (1 + te + 1), P.length, g₁, d₁⟩
  refine ⟨f, rfl, by simp [f], ?_⟩
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; exact ⟨by simp only [f, ↓reduceIte]; omega, by simpa [f] using hstep0⟩
  · by_cases hilt : i < 1 + te
    · simp only [f, hi0, ↓reduceIte, show i ≤ 1 + te by omega, show i + 1 ≠ 0 by omega,
        show i + 1 ≤ 1 + te by omega, show i + 1 - 1 = (i - 1) + 1 by omega]
      exact hstepe (i - 1) (by omega)
    · have hieq : i = 1 + te := by omega
      subst hieq
      simp only [f, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, le_refl,
        Nat.add_sub_cancel_left, show ¬(1 + te + 1 ≤ 1 + te) by omega]
      exact ⟨by rw [hfe1]; dsimp only; omega, hstepJ⟩

private lemma execs_whileLt_step {a b : ℕ} {body : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ tb tRest : ℕ} {g₀ d₀ g₁ d₁ g₂ d₂ : ℕ → ℕ}
    (hlt : g₀ a < g₀ b) (hz1 : g₁ R_ZERO = 0)
    (hb : Execs (compile body) w x coins (τ₀ + 1) g₀ d₀ g₁ d₁ tb)
    (hrest : Execs (compile (.whileLt a b body)) w x coins (τ₀ + (1 + tb + 1)) g₁ d₁ g₂ d₂ tRest) :
    Execs (compile (.whileLt a b body)) w x coins τ₀ g₀ d₀ g₂ d₂ ((1 + tb + 1) + tRest) := by
  set pb := compile body
  set P := [.jumpIfLt a b 2, .jumpIfZero R_ZERO (3 + pb.length)] ++
    shiftProg 2 pb ++ [.jumpIfZero R_ZERO 0]
  change Execs P w x coins τ₀ g₀ d₀ g₂ d₂ ((1 + tb + 1) + tRest)
  have hlenP : P.length = 3 + pb.length := by simp [P, length_shiftProg]; omega
  have hsubB : HasSubprog P pb 2 := by
    have h := hasSubprog_shift_append [.jumpIfLt a b 2, .jumpIfZero R_ZERO (3 + pb.length)] pb [.jumpIfZero R_ZERO 0]
    simpa [P] using h
  obtain ⟨fb, hfb0, hfb1, hstepb⟩ := lift_execs hsubB hb
  obtain ⟨fr, hfr0, hfr1, hstepr⟩ := hrest
  have hstep0 : step P w x coins ⟨τ₀, 0, g₀, d₀⟩ = .inr (fb 0) := by
    rw [hfb0]; simp [P, step, hlt]
  have hgetBack : P[2 + pb.length]? = some (.jumpIfZero R_ZERO 0) := by
    have hpre : ([Instr.jumpIfLt a b 2, Instr.jumpIfZero R_ZERO (3 + pb.length)] ++ shiftProg 2 pb).length = 2 + pb.length := by
      simp [length_shiftProg]; omega
    rw [show P = ([.jumpIfLt a b 2, .jumpIfZero R_ZERO (3 + pb.length)] ++ shiftProg 2 pb) ++
        [.jumpIfZero R_ZERO 0] from rfl, List.getElem?_append_right (by omega), hpre, Nat.sub_self]; rfl
  have hstepBack : step P w x coins (fb tb) = .inr (fr 0) := by
    rw [hfb1, hfr0, step, hgetBack]; simp [hz1, Nat.add_assoc]
  let f1 : ℕ → State := fun i =>
    if i = 0 then ⟨τ₀, 0, g₀, d₀⟩
    else if i ≤ 1 + tb then fb (i - 1)
    else fr 0
  have hf1_step : ∀ i < 1 + tb + 1, (f1 i).pc < P.length ∧ step P w x coins (f1 i) = .inr (f1 (i + 1)) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨by simp only [f1, ↓reduceIte]; omega, by simpa [f1] using hstep0⟩
    · by_cases hilt : i < 1 + tb
      · simp only [f1, hi0, ↓reduceIte, show i ≤ 1 + tb by omega, show i + 1 ≠ 0 by omega,
          show i + 1 ≤ 1 + tb by omega, show i + 1 - 1 = (i - 1) + 1 by omega]
        exact hstepb (i - 1) (by omega)
      · have hieq : i = 1 + tb := by omega
        subst hieq
        simp only [f1, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, le_refl,
          Nat.add_sub_cancel_left, show ¬(1 + tb + 1 ≤ 1 + tb) by omega]
        exact ⟨by rw [hfb1]; dsimp only; omega, hstepBack⟩
  have hst := stitch_traces hf1_step hstepr (by simp [f1])
  refine ⟨fun i => if i ≤ 1 + tb + 1 then f1 i else fr (i - (1 + tb + 1)), hst.1, ?_, hst.2.2⟩
  rw [hst.2.1, hfr1]
  simp only [Nat.add_assoc]
  rfl

private lemma execs_whileLt_exit {a b : ℕ} {body : Stmt} {w : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {τ₀ : ℕ} {g d : ℕ → ℕ} (hge : g b ≤ g a) (hz : g R_ZERO = 0) :
    Execs (compile (.whileLt a b body)) w x coins τ₀ g d g d 2 := by
  set pb := compile body
  set P := [.jumpIfLt a b 2, .jumpIfZero R_ZERO (3 + pb.length)] ++
    shiftProg 2 pb ++ [.jumpIfZero R_ZERO 0]
  change Execs P w x coins τ₀ g d g d 2
  have hlenP : P.length = 3 + pb.length := by simp [P, length_shiftProg]; omega
  let f : ℕ → State := fun i =>
    if i = 0 then ⟨τ₀, 0, g, d⟩
    else if i = 1 then ⟨τ₀ + 1, 1, g, d⟩
    else ⟨τ₀ + 2, P.length, g, d⟩
  refine ⟨f, rfl, by simp [f], ?_⟩
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; exact ⟨by simp only [f, ↓reduceIte]; omega, by simp [f, P, step, Nat.not_lt.mpr hge]⟩
  · have hi1 : i = 1 := by omega
    subst hi1
    have hget1 : P[1]? = some (.jumpIfZero R_ZERO (3 + pb.length)) := rfl
    exact ⟨by simp only [f, one_ne_zero, ↓reduceIte]; omega, by simp [f, step, hget1, hz, hlenP]⟩

private lemma execs_whileLt (a b : ℕ) (body : Stmt) (w : ℕ) (x : List ℕ) (coins : ℕ → Bool)
    (Inv : (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (Φ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ)
    (hZero : ∀ g d, Inv g d → g R_ZERO = 0)
    (hStep : ∀ τ g d, Inv g d → g a < g b →
      ∃ g' d' tb, Execs (compile body) w x coins (τ + 1) g d g' d' tb ∧
        Inv g' d' ∧ tb + 3 + Φ g' d' ≤ Φ g d) :
    ∀ τ₀ g₀ d₀, Inv g₀ d₀ →
      ∃ g₁ d₁ t, Execs (compile (.whileLt a b body)) w x coins τ₀ g₀ d₀ g₁ d₁ t ∧
        Inv g₁ d₁ ∧ g₁ b ≤ g₁ a ∧ t + Φ g₁ d₁ ≤ Φ g₀ d₀ + 2 := by
  intro τ₀ g₀ d₀ hInv₀
  suffices h : ∀ M τ g d, Inv g d → Φ g d ≤ M →
      ∃ g₁ d₁ t, Execs (compile (.whileLt a b body)) w x coins τ g d g₁ d₁ t ∧
        Inv g₁ d₁ ∧ g₁ b ≤ g₁ a ∧ t + Φ g₁ d₁ ≤ Φ g d + 2 from
    h (Φ g₀ d₀) τ₀ g₀ d₀ hInv₀ (le_refl _)
  intro M
  induction M with
  | zero =>
    intro τ g d hInv hΦ
    have hge : g b ≤ g a := by
      by_contra hlt
      obtain ⟨_, _, _, _, _, hdec⟩ := hStep τ g d hInv (by omega)
      omega
    exact ⟨g, d, 2, execs_whileLt_exit hge (hZero g d hInv), hInv, hge, by omega⟩
  | succ M ih =>
    intro τ g d hInv hΦ
    by_cases hlt : g a < g b
    · obtain ⟨g', d', tb, hExB, hInv', hdec⟩ := hStep τ g d hInv hlt
      obtain ⟨g₁, d₁, tr, hExR, hInv₁, hge₁, htr⟩ := ih (τ + (1 + tb + 1)) g' d' hInv' (by omega)
      exact ⟨g₁, d₁, (1 + tb + 1) + tr, execs_whileLt_step hlt (hZero g' d' hInv') hExB hExR,
        hInv₁, hge₁, by omega⟩
    · have hge : g b ≤ g a := Nat.not_lt.mp hlt
      exact ⟨g, d, 2, execs_whileLt_exit hge (hZero g d hInv), hInv, hge, by omega⟩

/-! ### 1.3 Single-Instruction Lemmas and Small Statement Macros -/

private lemma execs_const {dst v w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (hv : v < 2 ^ w) :
    Execs (compile (.instr (.const dst v))) w x coins τ₀ g d (Function.update g dst v) d 1 := by
  apply execs_instr
  simp [step, Nat.mod_eq_of_lt hv]

private lemma execs_add {dst r₁ r₂ w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (h : g r₁ + g r₂ < 2 ^ w) :
    Execs (compile (.instr (.op .add dst r₁ r₂))) w x coins τ₀ g d
      (Function.update g dst (g r₁ + g r₂)) d 1 := by
  apply execs_instr
  simp [step, Op.eval, Nat.mod_eq_of_lt h]

private lemma execs_sub {dst r₁ r₂ w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (hle : g r₂ ≤ g r₁) (hlt : g r₁ < 2 ^ w) :
    Execs (compile (.instr (.op .sub dst r₁ r₂))) w x coins τ₀ g d
      (Function.update g dst (g r₁ - g r₂)) d 1 := by
  apply execs_instr
  have hmod : (g r₁ + 2 ^ w - g r₂) % 2 ^ w = g r₁ - g r₂ := by
    rw [show g r₁ + 2 ^ w - g r₂ = (g r₁ - g r₂) + 2 ^ w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp [step, Op.eval, hmod]

private lemma execs_mul {dst r₁ r₂ w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (h : g r₁ * g r₂ < 2 ^ w) :
    Execs (compile (.instr (.op .mul dst r₁ r₂))) w x coins τ₀ g d
      (Function.update g dst (g r₁ * g r₂)) d 1 := by
  apply execs_instr
  simp [step, Op.eval, Nat.mod_eq_of_lt h]

private lemma execs_shl {dst r₁ r₂ w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (h : g r₁ <<< g r₂ < 2 ^ w) :
    Execs (compile (.instr (.op .shl dst r₁ r₂))) w x coins τ₀ g d
      (Function.update g dst (g r₁ <<< g r₂)) d 1 := by
  apply execs_instr
  simp [step, Op.eval, Nat.mod_eq_of_lt h]

private lemma execs_load {dst rAddr w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ} :
    Execs (compile (.instr (.load dst rAddr))) w x coins τ₀ g d
      (Function.update g dst (d (g rAddr))) d 1 := by
  apply execs_instr
  simp [step]

private lemma execs_store {rAddr rVal w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ} :
    Execs (compile (.instr (.store rAddr rVal))) w x coins τ₀ g d
      g (Function.update d (g rAddr) (g rVal)) 1 := by
  apply execs_instr
  simp [step]

private lemma execs_input {dst rAddr w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (hlt : x.getD (g rAddr) 0 < 2 ^ w) :
    Execs (compile (.instr (.input dst rAddr))) w x coins τ₀ g d
      (Function.update g dst (x.getD (g rAddr) 0)) d 1 := by
  apply execs_instr
  simp only [step, List.getElem?_cons_zero]
  rw [Nat.mod_eq_of_lt hlt]

private lemma execs_random {dst w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ} :
    Execs (compile (.instr (.random dst))) w x coins τ₀ g d
      (Function.update g dst (coins τ₀).toNat) d 1 := by
  apply execs_instr
  simp [step]

private def copyReg (dst src : ℕ) : Stmt := .instr (.op .add dst src R_ZERO)
private def incReg (r : ℕ) : Stmt := .instr (.op .add r r R_ONE)
private def setZero (r : ℕ) : Stmt := .instr (.const r 0)
private def loadArr (dst rBase rIdx : ℕ) : Stmt :=
  .seq (.instr (.op .add R_ADDR rBase rIdx)) (.instr (.load dst R_ADDR))
private def storeArr (rBase rIdx rVal : ℕ) : Stmt :=
  .seq (.instr (.op .add R_ADDR rBase rIdx)) (.instr (.store R_ADDR rVal))

private lemma execs_copyReg {dst src w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (hz : g R_ZERO = 0) (hs : g src < 2 ^ w) :
    Execs (compile (copyReg dst src)) w x coins τ₀ g d (Function.update g dst (g src)) d 1 := by
  unfold copyReg
  have h := execs_add (dst := dst) (r₁ := src) (r₂ := R_ZERO) (w := w) (τ₀ := τ₀) (x := x)
    (coins := coins) (g := g) (d := d) (by omega)
  simpa [hz] using h

private lemma execs_incReg {r w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (h1 : g R_ONE = 1) (hr : g r + 1 < 2 ^ w) :
    Execs (compile (incReg r)) w x coins τ₀ g d (Function.update g r (g r + 1)) d 1 := by
  unfold incReg
  have h := execs_add (dst := r) (r₁ := r) (r₂ := R_ONE) (w := w) (τ₀ := τ₀) (x := x)
    (coins := coins) (g := g) (d := d) (by omega)
  simpa [h1] using h

private lemma execs_setZero {r w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (hw : 0 < 2 ^ w) :
    Execs (compile (setZero r)) w x coins τ₀ g d (Function.update g r 0) d 1 :=
  execs_const hw

private lemma execs_loadArr {dst rBase rIdx w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (h : g rBase + g rIdx < 2 ^ w) :
    Execs (compile (loadArr dst rBase rIdx)) w x coins τ₀ g d
      (Function.update (Function.update g R_ADDR (g rBase + g rIdx)) dst (d (g rBase + g rIdx))) d 2 := by
  unfold loadArr
  have h1 := execs_add (dst := R_ADDR) (r₁ := rBase) (r₂ := rIdx) (w := w) (τ₀ := τ₀) (x := x)
    (coins := coins) (d := d) h
  have h2 := execs_load (dst := dst) (rAddr := R_ADDR) (w := w) (τ₀ := τ₀ + 1) (x := x)
    (coins := coins) (g := Function.update g R_ADDR (g rBase + g rIdx)) (d := d)
  simp only [Function.update_self] at h2
  exact execs_seq h1 h2

private lemma execs_storeArr {rBase rIdx rVal w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (hne : rVal ≠ R_ADDR) (h : g rBase + g rIdx < 2 ^ w) :
    Execs (compile (storeArr rBase rIdx rVal)) w x coins τ₀ g d
      (Function.update g R_ADDR (g rBase + g rIdx))
      (Function.update d (g rBase + g rIdx) (g rVal)) 2 := by
  unfold storeArr
  have h1 := execs_add (dst := R_ADDR) (r₁ := rBase) (r₂ := rIdx) (w := w) (τ₀ := τ₀) (x := x)
    (coins := coins) (d := d) h
  have h2 := execs_store (rAddr := R_ADDR) (rVal := rVal) (w := w) (τ₀ := τ₀ + 1) (x := x)
    (coins := coins) (g := Function.update g R_ADDR (g rBase + g rIdx)) (d := d)
  simp only [Function.update_self, Function.update_of_ne hne] at h2
  exact execs_seq h1 h2

/-! ## Part 2: Finite-Coin Averages, Stopping-Time Factorization, and Binomial Chebyshev -/

private noncomputable def bitAvg (m : ℕ) (f : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ r : Fin m → Bool, f r) / (2 : ℝ) ^ m

private lemma bitAvg_const (m : ℕ) (c : ℝ) : bitAvg m (fun _ => c) = c := by
  unfold bitAvg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hne]

private lemma bitAvg_mono {m : ℕ} {f g : (Fin m → Bool) → ℝ} (h : ∀ r, f r ≤ g r) :
    bitAvg m f ≤ bitAvg m g := by
  unfold bitAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => h r) (by positivity)

private lemma bitAvg_indicator (m : ℕ) (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    bitAvg m (fun r => if P r then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ m := by
  unfold bitAvg
  simp [Finset.sum_boole]

private def splitEquiv {m k : ℕ} (hk : k ≤ m) :
    (Fin m → Bool) ≃ (Fin k → Bool) × (Fin (m - k) → Bool) where
  toFun r := (fun i => r ⟨i.val, by omega⟩, fun j => r ⟨k + j.val, by omega⟩)
  invFun p := fun idx =>
    if h : idx.val < k then p.1 ⟨idx.val, h⟩ else p.2 ⟨idx.val - k, by omega⟩
  left_inv r := by
    funext idx
    by_cases h : idx.val < k
    · simp [h]
    · simp [h, Nat.add_sub_cancel' (Nat.not_lt.mp h)]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext i
    · simp [i.isLt]
    · simp [show ¬(k + i.val < k) by omega]

private lemma bitAvg_stopping_ge {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (stop : (Fin m → Bool) → ℕ) (hstop_le : ∀ r, stop r ≤ m)
    (out : (Fin m → Bool) → α)
    (hpref : ∀ r₁ r₂, (∀ i : Fin m, i.val < stop r₁ → r₁ i = r₂ i) →
      stop r₂ = stop r₁ ∧ out r₂ = out r₁)
    (cont : α → (k : ℕ) → (Fin (m - k) → Bool) → ℝ)
    (val : α → ℝ)
    (hcont : ∀ (a : α) (k : ℕ) (_hk : k ≤ m),
      (∃ r, stop r = k ∧ out r = a) →
      val a ≤ bitAvg (m - k) (cont a k)) :
    bitAvg m (fun r => val (out r)) ≤
      bitAvg m (fun r => cont (out r) (stop r) (fun j => r ⟨stop r + j.val, by have := hstop_le r; omega⟩)) := by
  unfold bitAvg
  apply div_le_div_of_nonneg_right _ (by positivity)
  -- Partition Finset.univ by (k, a) ∈ range (m + 1) ×ˢ univ
  let idxSet : Finset (ℕ × α) := (Finset.range (m + 1)) ×ˢ (Finset.univ : Finset α)
  have hpart : ∀ (F : (Fin m → Bool) → ℝ),
      ∑ r : Fin m → Bool, F r =
        ∑ p ∈ idxSet, ∑ r ∈ Finset.univ.filter (fun r => stop r = p.1 ∧ out r = p.2), F r := by
    intro F
    rw [← Finset.sum_biUnion]
    · congr 1
      ext r
      simp only [Finset.mem_univ, Finset.mem_biUnion, idxSet, Finset.mem_product, Finset.mem_range,
        Finset.mem_filter, true_and, true_iff]
      exact ⟨(stop r, out r), ⟨Nat.lt_succ_of_le (hstop_le r), trivial⟩, rfl, rfl⟩
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  rw [hpart, hpart]
  apply Finset.sum_le_sum
  rintro ⟨k, a⟩ hka
  have hk : k ≤ m := by
    simp only [idxSet, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hka
    omega
  set S := Finset.univ.filter (fun r : Fin m → Bool => stop r = k ∧ out r = a)
  by_cases hSne : S.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hSne
    have hr₀_spec : stop r₀ = k ∧ out r₀ = a := (Finset.mem_filter.mp hr₀).2
    have hval_le : val a ≤ bitAvg (m - k) (cont a k) := hcont a k hk ⟨r₀, hr₀_spec⟩
    -- Use splitEquiv hk to factor the sum over S into prefix * suffix
    let e := splitEquiv hk
    let P_pre : (Fin k → Bool) → Prop := fun pre =>
      let r := e.symm (pre, fun _ => false)
      stop r = k ∧ out r = a
    have hmem_iff : ∀ r : Fin m → Bool, (stop r = k ∧ out r = a) ↔ P_pre (e r).1 := by
      intro r
      have hagree : ∀ i : Fin m, i.val < k → r i = (e.symm ((e r).1, fun _ => false)) i := by
        intro i hi
        simp [e, splitEquiv, hi]
      constructor
      · intro ⟨hsk, hoa⟩
        have h := hpref r (e.symm ((e r).1, fun _ => false)) (fun i hi => hagree i (by omega))
        exact ⟨h.1.trans hsk, h.2.trans hoa⟩
      · intro ⟨hsk, hoa⟩
        have h := hpref (e.symm ((e r).1, fun _ => false)) r (fun i hi => (hagree i (by omega)).symm)
        exact ⟨h.1.trans hsk, h.2.trans hoa⟩
    -- Rewrite RHS sum over S
    have hRHS : ∑ r ∈ S, cont (out r) (stop r) (fun j => r ⟨stop r + j.val, by have := hstop_le r; omega⟩) =
        ((Finset.univ.filter P_pre).card : ℝ) * ∑ suf : Fin (m - k) → Bool, cont a k suf := by
      have h1 : ∑ r ∈ S, cont (out r) (stop r) (fun j => r ⟨stop r + j.val, by have := hstop_le r; omega⟩) =
          ∑ r ∈ S, cont a k (e r).2 := by
        apply Finset.sum_congr rfl
        intro r hr
        obtain ⟨hsk, hoa⟩ := (Finset.mem_filter.mp hr).2
        subst hsk; subst hoa; rfl
      rw [h1]
      have h2 : ∑ r ∈ S, cont a k (e r).2 =
          ∑ p ∈ (Finset.univ.filter P_pre) ×ˢ (Finset.univ : Finset (Fin (m - k) → Bool)), cont a k p.2 := by
        refine Finset.sum_nbij (fun r => e r) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro r hr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact (hmem_iff r).mp hr
        · intro r₁ _ r₂ _ heq; exact e.injective heq
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hmem_iff, e.apply_symm_apply]; exact hp
      rw [h2, Finset.sum_product]
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
    have hCard : (S.card : ℝ) = ((Finset.univ.filter P_pre).card : ℝ) * (2 : ℝ) ^ (m - k) := by
      have h1 : S.card = ((Finset.univ.filter P_pre) ×ˢ (Finset.univ : Finset (Fin (m - k) → Bool))).card := by
        refine Finset.card_nbij (fun r => e r) ?_ ?_ ?_
        · intro r hr
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact (hmem_iff r).mp hr
        · intro r₁ _ r₂ _ heq; exact e.injective heq
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hmem_iff, e.apply_symm_apply]; exact hp
      rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rfl
    have hLHS : ∑ r ∈ S, val (out r) = (S.card : ℝ) * val a := by
      have : ∑ r ∈ S, val (out r) = ∑ _r ∈ S, val a :=
        Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2.2]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    rw [hLHS, hRHS, hCard]
    unfold bitAvg at hval_le
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - k) := by positivity
    have hmul : val a * (2 : ℝ) ^ (m - k) ≤ ∑ suf : Fin (m - k) → Bool, cont a k suf :=
      (le_div_iff₀ hpos).mp hval_le
    calc
      ((Finset.univ.filter P_pre).card : ℝ) * (2 : ℝ) ^ (m - k) * val a
          = ((Finset.univ.filter P_pre).card : ℝ) * (val a * (2 : ℝ) ^ (m - k)) := by ring
      _ ≤ ((Finset.univ.filter P_pre).card : ℝ) * ∑ suf : Fin (m - k) → Bool, cont a k suf :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp

private lemma bitAvg_stopping_eq {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (stop : (Fin m → Bool) → ℕ) (hstop_le : ∀ r, stop r ≤ m)
    (out : (Fin m → Bool) → α)
    (hpref : ∀ r₁ r₂, (∀ i : Fin m, i.val < stop r₁ → r₁ i = r₂ i) →
      stop r₂ = stop r₁ ∧ out r₂ = out r₁)
    (cont : α → (k : ℕ) → (Fin (m - k) → Bool) → ℝ)
    (val : α → ℝ)
    (hcont : ∀ (a : α) (k : ℕ) (_hk : k ≤ m),
      (∃ r, stop r = k ∧ out r = a) →
      bitAvg (m - k) (cont a k) = val a) :
    bitAvg m (fun r => cont (out r) (stop r) (fun j => r ⟨stop r + j.val, by have := hstop_le r; omega⟩)) =
      bitAvg m (fun r => val (out r)) := by
  apply le_antisymm
  · have h := bitAvg_stopping_ge stop hstop_le out hpref (fun a k r => -cont a k r) (fun a => -val a)
      (fun a k hk hex => by
        have h1 : bitAvg (m - k) (fun r => -cont a k r) = -bitAvg (m - k) (cont a k) := by
          unfold bitAvg; simp [Finset.sum_neg_distrib, neg_div]
        rw [h1, hcont a k hk hex])
    have hL : bitAvg m (fun r => -val (out r)) = -bitAvg m (fun r => val (out r)) := by
      unfold bitAvg; simp [Finset.sum_neg_distrib, neg_div]
    have hR : bitAvg m (fun r => -cont (out r) (stop r) (fun j => r ⟨stop r + j.val, by have := hstop_le r; omega⟩)) =
        -bitAvg m (fun r => cont (out r) (stop r) (fun j => r ⟨stop r + j.val, by have := hstop_le r; omega⟩)) := by
      unfold bitAvg; simp [Finset.sum_neg_distrib, neg_div]
    linarith
  · exact bitAvg_stopping_ge stop hstop_le out hpref cont val
      (fun a k hk hex => le_of_eq (hcont a k hk hex).symm)

private lemma bitAvg_inj_marginal {k m : ℕ} (ι : Fin k ↪ Fin m) (h : (Fin k → Bool) → ℝ) :
    bitAvg m (fun r => h (fun i => r (ι i))) = bitAvg k h := by
  unfold bitAvg
  -- Partition Fin m into Set.range ι (equiv Fin k) and (Set.range ι)ᶜ (equiv Fin (m - k))
  let S : Finset (Fin m) := Finset.univ.map ι
  have hScard : S.card = k := by simp [S]
  have hCcard : Sᶜ.card = m - k := by
    have hsum := Finset.card_add_card_compl S
    simp only [Fintype.card_fin, hScard] at hsum
    omega
  let e : (Fin m → Bool) ≃ (Fin k → Bool) × ({x : Fin m // x ∈ Sᶜ} → Bool) :=
    { toFun := fun r => (fun i => r (ι i), fun x => r x.1)
      invFun := fun p idx =>
        if hmem : idx ∈ S then
          p.1 (Finset.mem_map.mp hmem).choose
        else
          p.2 ⟨idx, Finset.mem_compl.mpr hmem⟩
      left_inv := fun r => by
        funext idx
        by_cases hmem : idx ∈ S
        · simp only [hmem, ↓reduceDIte]
          have hspec := (Finset.mem_map.mp hmem).choose_spec
          rw [hspec.2]
        · simp [hmem]
      right_inv := fun ⟨p1, p2⟩ => by
        ext i
        · have hiS : ι i ∈ S := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
          simp only [hiS, ↓reduceDIte]
          have hspec := (Finset.mem_map.mp hiS).choose_spec
          have : (Finset.mem_map.mp hiS).choose = i := ι.injective hspec.2
          rw [this]
        · have hnot : i.1 ∉ S := Finset.mem_compl.mp i.2
          simp [hnot] }
  have hsum : ∑ r : Fin m → Bool, h (fun i => r (ι i)) =
      (2 : ℝ) ^ (m - k) * ∑ s : Fin k → Bool, h s := by
    have h1 : ∑ r : Fin m → Bool, h (fun i => r (ι i)) =
        ∑ p : (Fin k → Bool) × ({x : Fin m // x ∈ Sᶜ} → Bool), h p.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h1, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, hCcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  have hle : k ≤ m := by
    have := Fintype.card_le_of_injective ι ι.injective
    simpa using this
  rw [hsum, show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k by rw [← pow_add, Nat.sub_add_cancel hle]]
  have hpos : (2 : ℝ) ^ (m - k) ≠ 0 := by positivity
  field_simp [hpos]

/-! ### 2.2 Binomial Expectation (`binAvg`) and Elementary Chebyshev -/

private def binAvg : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, f => f 0
  | m + 1, p, f => p * binAvg m p (fun k => f (k + 1)) + (1 - p) * binAvg m p f

private lemma binAvg_const (m : ℕ) (p c : ℝ) : binAvg m p (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [binAvg, ih]; ring

private lemma binAvg_add (m : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    binAvg m p (fun k => f k + g k) = binAvg m p f + binAvg m p g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [binAvg, ih]; ring

private lemma binAvg_mul_const (m : ℕ) (p c : ℝ) (f : ℕ → ℝ) :
    binAvg m p (fun k => c * f k) = c * binAvg m p f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [binAvg, ih]; ring

private lemma binAvg_mono {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) :
    binAvg m p f ≤ binAvg m p g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
    simp only [binAvg]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih (fun k => h (k + 1))) hp0)
      (mul_le_mul_of_nonneg_left (ih h) (by linarith))

private lemma binAvg_mean (m : ℕ) (p : ℝ) :
    binAvg m p (fun k => (k : ℝ)) = (m : ℝ) * p := by
  induction m with
  | zero => simp [binAvg]
  | succ m ih =>
    simp only [binAvg]
    have hshift : binAvg m p (fun k => ((k + 1 : ℕ) : ℝ)) = binAvg m p (fun k => (k : ℝ)) + 1 := by
      have : (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) = (fun k : ℕ => (k : ℝ) + 1) := by funext k; push_cast; rfl
      rw [this, binAvg_add, binAvg_const]
    rw [hshift, ih]; push_cast; ring

private lemma binAvg_second_moment (m : ℕ) (p : ℝ) :
    binAvg m p (fun k => ((k : ℝ) - (m : ℝ) * p) ^ 2) = (m : ℝ) * p * (1 - p) := by
  induction m with
  | zero => simp [binAvg]
  | succ m ih =>
    simp only [binAvg]
    have h1 : (fun k : ℕ => (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 2) =
        fun k : ℕ => (((k : ℝ) - (m : ℝ) * p) ^ 2 + 2 * (1 - p) * ((k : ℝ) - (m : ℝ) * p)) + (1 - p) ^ 2 := by
      funext k; push_cast; ring
    have h2 : (fun k : ℕ => ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 2) =
        fun k : ℕ => (((k : ℝ) - (m : ℝ) * p) ^ 2 + (-2 * p) * ((k : ℝ) - (m : ℝ) * p)) + p ^ 2 := by
      funext k; push_cast; ring
    have hzero : binAvg m p (fun k => (k : ℝ) - (m : ℝ) * p) = 0 := by
      have : (fun k : ℕ => (k : ℝ) - (m : ℝ) * p) = fun k : ℕ => (k : ℝ) + (-(m : ℝ) * p) := by funext k; ring
      rw [this, binAvg_add, binAvg_mean, binAvg_const]; ring
    rw [h1, h2, binAvg_add, binAvg_add, binAvg_add, binAvg_add,
      binAvg_mul_const, binAvg_mul_const, binAvg_const, binAvg_const, ih, hzero]
    push_cast; ring

private lemma binAvg_chebyshev {M : ℕ} {p δ : ℝ} (hM : 0 < M)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hbias : 1 / 2 + δ ≤ p) :
    binAvg M p (fun k => if 2 * k ≤ M then (1 : ℝ) else 0) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpt : ∀ k : ℕ, ((M : ℝ) * δ) ^ 2 * (if 2 * k ≤ M then (1 : ℝ) else 0) ≤
      ((k : ℝ) - (M : ℝ) * p) ^ 2 := by
    intro k
    split_ifs with hk
    · rw [mul_one]
      have hkR : (2 : ℝ) * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
      have hdiff : (M : ℝ) * δ ≤ (M : ℝ) * p - (k : ℝ) := by nlinarith
      have hnn : 0 ≤ (M : ℝ) * δ := by positivity
      nlinarith
    · rw [mul_zero]; positivity
  have havg := binAvg_mono (m := M) hp0 hp1 hpt
  rw [binAvg_mul_const, binAvg_second_moment] at havg
  have hpv : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hbound : ((M : ℝ) * δ) ^ 2 * binAvg M p (fun k => if 2 * k ≤ M then (1 : ℝ) else 0) ≤ (M : ℝ) / 4 := by
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ## Part 3: Constant-Step Inline Compiler `simProg` for Arbitrary `p : Program` -/

private def maxRegInstr : Instr → ℕ
  | .const d _ => d
  | .op _ d a b => max d (max a b)
  | .load d a => max d a
  | .store a s => max a s
  | .input d a => max d a
  | .random d => d
  | .jumpIfZero a _ => a
  | .jumpIfLt a b _ => max a b
  | .halt _ => 0

private def regCount (p : Program) : ℕ :=
  p.foldl (fun acc i => max acc (maxRegInstr i + 1)) 1

private lemma regCount_pos (p : Program) : 1 ≤ regCount p := by
  unfold regCount
  suffices h : ∀ (l : List Instr) a, 1 ≤ a → 1 ≤ l.foldl (fun acc i => max acc (maxRegInstr i + 1)) a from
    h p 1 (le_refl 1)
  intro l
  induction l with
  | nil => intro a ha; exact ha
  | cons x xs ih => intro a ha; exact ih _ (le_trans ha (le_max_left _ _))

private lemma maxRegInstr_lt_regCount {p : Program} {i : Instr} (hi : i ∈ p) :
    maxRegInstr i < regCount p := by
  unfold regCount
  suffices h : ∀ (l : List Instr) a, (i ∈ l ∨ maxRegInstr i < a) →
      maxRegInstr i < l.foldl (fun acc j => max acc (maxRegInstr j + 1)) a from
    h p 1 (Or.inl hi)
  intro l
  induction l with
  | nil => rintro a (h | h); cases h; exact h
  | cons x xs ih =>
    rintro a (h | h)
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact ih _ (Or.inr (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
      · exact ih _ (Or.inl hmem)
    · exact ih _ (Or.inr (lt_of_lt_of_le h (le_max_left _ _)))

private def nopInstr : Instr := .op .add R_PTMP3 R_ZERO R_ZERO

private def pad10 (L : Program) : Program :=
  L ++ List.replicate (10 - L.length) nopInstr

private lemma length_pad10 {L : Program} (h : L.length ≤ 10) : (pad10 L).length = 10 := by
  simp [pad10]; omega

private def step5 (nextPC : ℕ) (L : Program) : Program :=
  pad10 (L ++ List.replicate (4 - L.length) nopInstr ++ [.jumpIfZero R_ZERO nextPC])

private lemma length_step5 {nextPC : ℕ} {L : Program} (h : L.length ≤ 4) :
    (step5 nextPC L).length = 10 := by
  unfold step5
  apply length_pad10
  simp; omega

private def compilePInstr (pLen pc : ℕ) (instr : Instr) : Program :=
  let nextPC := (pc + 1) * 10
  let exitFalsePC := pLen * 10
  let exitDonePC := pLen * 10 + 2
  let jumpPC := fun l => if l < pLen then l * 10 else exitFalsePC
  match instr with
  | .halt b => pad10 [.const R_PRES b.toNat, .jumpIfZero R_ZERO exitDonePC]
  | .const d v => step5 nextPC [.const (P_OFF + d) v, .op .mod (P_OFF + d) (P_OFF + d) R_MODP]
  | .op o d a b =>
    match o with
    | .add | .mul | .shl =>
        step5 nextPC [.op o (P_OFF + d) (P_OFF + a) (P_OFF + b), .op .mod (P_OFF + d) (P_OFF + d) R_MODP]
    | .sub =>
        step5 nextPC [.op .add R_PTMP1 (P_OFF + a) R_MODP, .op .sub R_PTMP1 R_PTMP1 (P_OFF + b),
          .op .mod (P_OFF + d) R_PTMP1 R_MODP]
    | .div | .mod | .and | .or | .xor | .shr =>
        step5 nextPC [.op o (P_OFF + d) (P_OFF + a) (P_OFF + b)]
  | .load d a => step5 nextPC [.op .add R_PTMP1 R_PBASE (P_OFF + a), .load (P_OFF + d) R_PTMP1]
  | .store a v => step5 nextPC [.op .add R_PTMP1 R_PBASE (P_OFF + a), .store R_PTMP1 (P_OFF + v)]
  | .input d a =>
      [.jumpIfLt (P_OFF + a) R_YLEN (pc * 10 + 5),
       .const (P_OFF + d) 0, nopInstr, nopInstr, .jumpIfZero R_ZERO nextPC,
       .op .add R_PTMP1 R_YBUF (P_OFF + a), .load R_PTMP1 R_PTMP1,
       .op .mod (P_OFF + d) R_PTMP1 R_MODP, .jumpIfZero R_ZERO nextPC, nopInstr]
  | .random d => step5 nextPC [.random (P_OFF + d)]
  | .jumpIfZero a l =>
      [nopInstr, nopInstr, .jumpIfZero (P_OFF + a) (pc * 10 + 5),
       nopInstr, .jumpIfZero R_ZERO nextPC,
       nopInstr, .jumpIfZero R_ZERO (jumpPC l), nopInstr, nopInstr, nopInstr]
  | .jumpIfLt a b l =>
      [nopInstr, nopInstr, .jumpIfLt (P_OFF + a) (P_OFF + b) (pc * 10 + 5),
       nopInstr, .jumpIfZero R_ZERO nextPC,
       nopInstr, .jumpIfZero R_ZERO (jumpPC l), nopInstr, nopInstr, nopInstr]

private lemma length_compilePInstr (pLen pc : ℕ) (instr : Instr) :
    (compilePInstr pLen pc instr).length = 10 := by
  cases instr with
  | op o _ _ _ => cases o <;> rfl
  | _ => rfl

private def simProg (p : Program) : Program :=
  (List.finRange p.length).flatMap (fun pc => compilePInstr p.length pc.val p[pc]) ++
    [.const R_PRES 0, .jumpIfZero R_ZERO (p.length * 10 + 2)]

private lemma length_simProg (p : Program) : (simProg p).length = p.length * 10 + 2 := by
  unfold simProg
  rw [List.length_append, List.length_flatMap]
  have hmap : ((List.finRange p.length).map fun pc => (compilePInstr p.length pc.val p[pc]).length) =
      List.replicate p.length 10 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [length_compilePInstr]
  rw [hmap, List.sum_replicate]
  simp

private lemma simProg_get_block (p : Program) (pc : Fin p.length) (j : ℕ) (hj : j < 10) :
    (simProg p)[pc.val * 10 + j]? = (compilePInstr p.length pc.val p[pc])[j]? := by
  unfold simProg
  set body := (List.finRange p.length).flatMap (fun i => compilePInstr p.length i.val p[i])
  have hbodyLen : ∀ l : List (Fin p.length),
      (l.flatMap (fun i => compilePInstr p.length i.val p[i])).length = l.length * 10 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs _ => simp [List.flatMap_cons, length_compilePInstr, Nat.succ_mul, Nat.add_comm]
  have hbl : body.length = p.length * 10 := by simpa [body] using hbodyLen (List.finRange p.length)
  rw [List.getElem?_append_left (by have := pc.isLt; omega)]
  have hsplit : List.finRange p.length =
      (List.finRange p.length).take pc.val ++ pc :: (List.finRange p.length).drop (pc.val + 1) := by
    have hlt := pc.isLt
    have hget : (List.finRange p.length)[pc.val] = pc := by simp
    conv_lhs => rw [← List.take_append_drop pc.val (List.finRange p.length)]
    rw [List.drop_eq_getElem_cons (by simp [hlt]), hget]
  dsimp only [body]
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have htakeLen : ((List.finRange p.length).take pc.val).length = pc.val := by
    simp [Nat.le_of_lt pc.isLt]
  have hprefLen : (((List.finRange p.length).take pc.val).flatMap
      (fun i => compilePInstr p.length i.val p[i])).length = pc.val * 10 := by
    rw [hbodyLen, htakeLen]
  rw [List.getElem?_append_right (by omega), hprefLen, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by rw [length_compilePInstr]; exact hj)]

private lemma simProg_body_len (p : Program) :
    ((List.finRange p.length).flatMap (fun i => compilePInstr p.length i.val p[i])).length = p.length * 10 := by
  have h := length_simProg p
  unfold simProg at h
  rw [List.length_append] at h
  simp only [List.length_cons, List.length_nil] at h
  omega

private lemma simProg_get_exit0 (p : Program) :
    (simProg p)[p.length * 10]? = some (.const R_PRES 0) := by
  unfold simProg
  have hlen := simProg_body_len p
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl

private lemma simProg_get_exit1 (p : Program) :
    (simProg p)[p.length * 10 + 1]? = some (.jumpIfZero R_ZERO (p.length * 10 + 2)) := by
  unfold simProg
  have hlen := simProg_body_len p
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]; rfl

private lemma op_eval_lt {w : ℕ} (o : Op) {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    o.eval w a b < 2 ^ w := by
  have hpos : 0 < 2 ^ w := by positivity
  cases o with
  | add | sub | mul | shl => exact Nat.mod_lt _ hpos
  | div => exact lt_of_le_of_lt (Nat.div_le_self a b) ha
  | mod => exact lt_of_le_of_lt (Nat.mod_le a b) ha
  | and => exact Nat.and_lt_two_pow a hb
  | or => exact Nat.or_lt_two_pow ha hb
  | xor => exact Nat.xor_lt_two_pow ha hb
  | shr => exact lt_of_le_of_lt (Nat.shiftRight_le a b) ha

private lemma step_preserves_lt {p : Program} {w : ℕ} (hw : 1 ≤ w) {y : List ℕ} {coins : ℕ → Bool}
    {s s' : State}
    (hreg : ∀ r, s.reg r < 2 ^ w) (hmem : ∀ a, s.mem a < 2 ^ w)
    (hst : step p w y coins s = .inr s') :
    (∀ r, s'.reg r < 2 ^ w) ∧ (∀ a, s'.mem a < 2 ^ w) := by
  have hpos : 0 < 2 ^ w := by positivity
  have h2le : 2 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw
    simpa using this
  unfold step at hst
  cases hp : p[s.pc]? with
  | none => simp [hp] at hst
  | some instr =>
    rw [hp] at hst
    cases instr with
    | halt _ => simp at hst
    | const d v =>
      simp only [Sum.inr.injEq] at hst; subst hst
      refine ⟨fun r => ?_, hmem⟩
      by_cases hr : r = d
      · subst hr; simp [Nat.mod_lt _ hpos]
      · simp [hr, hreg r]
    | op o d a b =>
      simp only [Sum.inr.injEq] at hst; subst hst
      refine ⟨fun r => ?_, hmem⟩
      by_cases hr : r = d
      · subst hr; simp [op_eval_lt o (hreg a) (hreg b)]
      · simp [hr, hreg r]
    | load d a =>
      simp only [Sum.inr.injEq] at hst; subst hst
      refine ⟨fun r => ?_, hmem⟩
      by_cases hr : r = d
      · subst hr; simp [hmem]
      · simp [hr, hreg r]
    | store a v =>
      simp only [Sum.inr.injEq] at hst; subst hst
      refine ⟨hreg, fun addr => ?_⟩
      by_cases ha : addr = s.reg a
      · subst ha; simp [hreg v]
      · simp [ha, hmem addr]
    | input d a =>
      simp only [Sum.inr.injEq] at hst; subst hst
      refine ⟨fun r => ?_, hmem⟩
      by_cases hr : r = d
      · subst hr; simp [Nat.mod_lt _ hpos]
      · simp [hr, hreg r]
    | random d =>
      simp only [Sum.inr.injEq] at hst; subst hst
      refine ⟨fun r => ?_, hmem⟩
      by_cases hr : r = d
      · subst hr
        have h1 : (coins s.time).toNat < 2 ^ w := by cases coins s.time <;> simp; omega
        simpa using h1
      · simp [hr, hreg r]
    | jumpIfZero _ _ =>
      simp only [Sum.inr.injEq] at hst; subst hst; exact ⟨hreg, hmem⟩
    | jumpIfLt _ _ _ =>
      simp only [Sum.inr.injEq] at hst; subst hst; exact ⟨hreg, hmem⟩

private def SimMatch (p : Program) (w_p : ℕ) (y : List ℕ) (base : ℕ)
    (g₀ d₀ : ℕ → ℕ) (sP : State) (gQ dQ : ℕ → ℕ) : Prop :=
  gQ R_ZERO = 0 ∧
  gQ R_YLEN = y.length ∧
  gQ R_MODP = 2 ^ w_p ∧
  gQ R_YBUF = g₀ R_YBUF ∧
  gQ R_PBASE = base ∧
  (∀ r < P_OFF, r ≠ R_PRES → r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → gQ r = g₀ r) ∧
  (∀ k < regCount p, gQ (P_OFF + k) = sP.reg k) ∧
  (∀ a < 2 ^ w_p, dQ (base + a) = sP.mem a) ∧
  (∀ addr, ¬ (base ≤ addr ∧ addr < base + 2 ^ w_p) → dQ addr = d₀ addr) ∧
  (∀ r, sP.reg r < 2 ^ w_p) ∧
  (∀ a, sP.mem a < 2 ^ w_p)

private lemma simPC_lt (p : Program) (pc : ℕ) :
    (if pc < p.length then pc * 10 else p.length * 10) < (simProg p).length := by
  rw [length_simProg]
  split_ifs with h <;> omega

private lemma pOff_ne {r d : ℕ} (h : r < P_OFF) : r ≠ P_OFF + d := by omega
private lemma rZ_ne_p (d : ℕ) : R_ZERO ≠ P_OFF + d := by unfold R_ZERO P_OFF; omega
private lemma rYL_ne_p (d : ℕ) : R_YLEN ≠ P_OFF + d := by unfold R_YLEN P_OFF; omega
private lemma rM_ne_p (d : ℕ) : R_MODP ≠ P_OFF + d := by unfold R_MODP P_OFF; omega
private lemma rYB_ne_p (d : ℕ) : R_YBUF ≠ P_OFF + d := by unfold R_YBUF P_OFF; omega
private lemma rPB_ne_p (d : ℕ) : R_PBASE ≠ P_OFF + d := by unfold R_PBASE P_OFF; omega
private lemma p_ne_t1 (d : ℕ) : P_OFF + d ≠ R_PTMP1 := by unfold P_OFF R_PTMP1; omega
private lemma p_ne_t3 (d : ℕ) : P_OFF + d ≠ R_PTMP3 := by unfold P_OFF R_PTMP3; omega

private lemma simMatch_nop {p : Program} {w_p w_q : ℕ} {y : List ℕ} {base : ℕ}
    {g₀ d₀ : ℕ → ℕ} {sP : State} {gQ dQ : ℕ → ℕ}
    (hm : SimMatch p w_p y base g₀ d₀ sP gQ dQ) :
    SimMatch p w_p y base g₀ d₀ sP (Function.update gQ R_PTMP3 ((0 + 0) % 2 ^ w_q)) dQ := by
  obtain ⟨hZ, hYL, hM, hYB, hPB, hLow, hReg, hMemP, hMemO, hRL, hML⟩ := hm
  refine ⟨by rw [Function.update_of_ne (by decide)]; exact hZ,
    by rw [Function.update_of_ne (by decide)]; exact hYL,
    by rw [Function.update_of_ne (by decide)]; exact hM,
    by rw [Function.update_of_ne (by decide)]; exact hYB,
    by rw [Function.update_of_ne (by decide)]; exact hPB,
    fun r hr h1 h2 h3 h4 => by rw [Function.update_of_ne h4]; exact hLow r hr h1 h2 h3 h4,
    fun k hk => by rw [Function.update_of_ne (p_ne_t3 k)]; exact hReg k hk,
    hMemP, hMemO, hRL, hML⟩

private lemma simProg_step_list {p : Program} {w_q : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {s0 s1 s2 s3 s4 s5 : State}
    (h0 : s0.pc < (simProg p).length ∧ step (simProg p) w_q x coins s0 = .inr s1)
    (h1 : s1.pc < (simProg p).length ∧ step (simProg p) w_q x coins s1 = .inr s2)
    (h2 : s2.pc < (simProg p).length ∧ step (simProg p) w_q x coins s2 = .inr s3)
    (h3 : s3.pc < (simProg p).length ∧ step (simProg p) w_q x coins s3 = .inr s4)
    (h4 : s4.pc < (simProg p).length ∧ step (simProg p) w_q x coins s4 = .inr s5) :
    ∃ f : ℕ → State, f 0 = s0 ∧ f 5 = s5 ∧
      ∀ i < 5, (f i).pc < (simProg p).length ∧ step (simProg p) w_q x coins (f i) = .inr (f (i + 1)) := by
  let f : ℕ → State := fun
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => s5
  refine ⟨f, rfl, rfl, fun i hi => ?_⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4

private lemma op_classify (o : Op) (h1 : o ≠ .sub) (h2 : ¬ (o = .add ∨ o = .mul ∨ o = .shl)) :
    o = .div ∨ o = .mod ∨ o = .and ∨ o = .or ∨ o = .xor ∨ o = .shr := by
  cases o <;> simp_all

private lemma compilePInstr_op_mod (pLen pc d a b : ℕ) {o : Op}
    (h : o = .add ∨ o = .mul ∨ o = .shl) :
    compilePInstr pLen pc (.op o d a b) =
      step5 ((pc + 1) * 10) [.op o (P_OFF + d) (P_OFF + a) (P_OFF + b), .op .mod (P_OFF + d) (P_OFF + d) R_MODP] := by
  rcases h with rfl | rfl | rfl <;> rfl

private lemma compilePInstr_op_other (pLen pc d a b : ℕ) {o : Op}
    (h : o = .div ∨ o = .mod ∨ o = .and ∨ o = .or ∨ o = .xor ∨ o = .shr) :
    compilePInstr pLen pc (.op o d a b) =
      step5 ((pc + 1) * 10) [.op o (P_OFF + d) (P_OFF + a) (P_OFF + b)] := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma op_eval_other_eq (w_q w_p a b : ℕ) {o : Op}
    (h : o = .div ∨ o = .mod ∨ o = .and ∨ o = .or ∨ o = .xor ∨ o = .shr) :
    Op.eval w_q o a b = Op.eval w_p o a b := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma op_eval_mod_eq {w_q w_p a b : ℕ} (hdvd : 2 ^ w_p ∣ 2 ^ w_q) {o : Op}
    (h : o = .add ∨ o = .mul ∨ o = .shl) :
    Op.eval w_q o a b % 2 ^ w_p = Op.eval w_p o a b := by
  rcases h with rfl | rfl | rfl <;> exact Nat.mod_mod_of_dvd _ hdvd

private lemma simProg_step_sim {p : Program} {w_p w_q : ℕ} (hwp1 : 1 ≤ w_p) (hwpq : w_p ≤ w_q)
    (h2wp : 2 * 2 ^ w_p < 2 ^ w_q) {x y : List ℕ} {coins c_p : ℕ → Bool}
    {base τ : ℕ} {g₀ d₀ gQ dQ : ℕ → ℕ} {sP sP' : State}
    (hYbuf : g₀ R_YBUF + y.length < 2 ^ w_q)
    (hYdisj : g₀ R_YBUF + y.length ≤ base)
    (hPbase : base + 2 ^ w_p < 2 ^ w_q)
    (hYmem : ∀ i < y.length, d₀ (g₀ R_YBUF + i) = y.getD i 0)
    (hm : SimMatch p w_p y base g₀ d₀ sP gQ dQ)
    (hcoin : c_p sP.time = coins τ)
    (hst : step p w_p y c_p sP = .inr sP') :
    ∃ gQ' dQ', SimMatch p w_p y base g₀ d₀ sP' gQ' dQ' ∧
      ∃ f : ℕ → State,
        f 0 = ⟨τ, if sP.pc < p.length then sP.pc * 10 else p.length * 10, gQ, dQ⟩ ∧
        f 5 = ⟨τ + 5, if sP'.pc < p.length then sP'.pc * 10 else p.length * 10, gQ', dQ'⟩ ∧
        ∀ i < 5, (f i).pc < (simProg p).length ∧ step (simProg p) w_q x coins (f i) = .inr (f (i + 1)) := by
  have hdvd : 2 ^ w_p ∣ 2 ^ w_q := Nat.pow_dvd_pow 2 hwpq
  have hwp_pos : 0 < 2 ^ w_p := by positivity
  have hpc_lt : sP.pc < p.length := by
    by_contra hge
    have hnone : p[sP.pc]? = none := List.getElem?_eq_none (Nat.not_lt.mp hge)
    simp [step, hnone] at hst
  set pcFin : Fin p.length := ⟨sP.pc, hpc_lt⟩
  have hgetP : p[sP.pc]? = some p[pcFin] := List.getElem?_eq_getElem hpc_lt
  have hmax : maxRegInstr p[pcFin] < regCount p := maxRegInstr_lt_regCount (List.getElem_mem hpc_lt)
  have hpres := step_preserves_lt hwp1 hm.2.2.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2.2.2 hst
  obtain ⟨hZ, hYL, hM, hYB, hPB, hLow, hReg, hMemP, hMemO, hRL, hML⟩ := hm
  have hlenS := length_simProg p
  have hblk : ∀ j < 10, (simProg p)[sP.pc * 10 + j]? = (compilePInstr p.length sP.pc p[pcFin])[j]? :=
    fun j hj => simProg_get_block p pcFin j hj
  rw [if_pos hpc_lt]
  have hstepP := hst
  simp only [step, hgetP] at hstepP
  -- Helper: update a P-register (P_OFF + d) and zero R_PTMP3 preserves SimMatch
  have hupd_reg : ∀ (d : ℕ) (v : ℕ) (hd : d < regCount p) (gX : ℕ → ℕ),
      gX R_ZERO = 0 → gX R_YLEN = y.length → gX R_MODP = 2 ^ w_p →
      gX R_YBUF = g₀ R_YBUF → gX R_PBASE = base →
      (∀ r < P_OFF, r ≠ R_PRES → r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → gX r = g₀ r) →
      (∀ k < regCount p, gX (P_OFF + k) = Function.update sP.reg d v k) →
      sP' = { sP with time := sP.time + 1, pc := sP.pc + 1, reg := Function.update sP.reg d v } →
      SimMatch p w_p y base g₀ d₀ sP' gX dQ := by
    intro d v hd gX h1 h2 h3 h4 h5 h6 h7 hsp
    refine ⟨h1, h2, h3, h4, h5, h6, fun k hk => ?_, fun a ha => ?_, hMemO, hpres.1, hpres.2⟩
    · rw [hsp]; exact h7 k hk
    · rw [hsp]; exact hMemP a ha
  -- Helper: pc + 1 matches (if sP.pc + 1 < p.length then ... else ...)
  have hnextPC_eq : (sP.pc + 1) * 10 =
      if sP.pc + 1 < p.length then (sP.pc + 1) * 10 else p.length * 10 := by
    by_cases h : sP.pc + 1 < p.length
    · rw [if_pos h]
    · rw [if_neg h]
      have heq : sP.pc + 1 = p.length := by omega
      rw [heq]
  have hpc10 : ∀ j < 10, sP.pc * 10 + j < (simProg p).length := fun j hj => by rw [hlenS]; omega
  cases hinstr : p[pcFin] with
  | halt _ => rw [hinstr] at hstepP; simp at hstepP
  | const d v =>
    rw [hinstr] at hstepP hblk hmax
    simp only [Sum.inr.injEq] at hstepP
    have hd : d < regCount p := by simp [maxRegInstr] at hmax; exact hmax
    have hg0 : (simProg p)[sP.pc * 10 + 0]? = some (.const (P_OFF + d) v) := hblk 0 (by omega)
    have hg1 : (simProg p)[sP.pc * 10 + 1]? = some (.op .mod (P_OFF + d) (P_OFF + d) R_MODP) := hblk 1 (by omega)
    have hg2 : (simProg p)[sP.pc * 10 + 2]? = some nopInstr := hblk 2 (by omega)
    have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := hblk 3 (by omega)
    have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := hblk 4 (by omega)
    set g1 := Function.update gQ (P_OFF + d) (v % 2 ^ w_q)
    set g2 := Function.update g1 (P_OFF + d) (v % 2 ^ w_p)
    set g3 := Function.update g2 R_PTMP3 0
    have hmod_eq : (v % 2 ^ w_q) % 2 ^ w_p = v % 2 ^ w_p := Nat.mod_mod_of_dvd v hdvd
    refine ⟨g3, dQ, hupd_reg d (v % 2 ^ w_p) hd g3
      (by simp [g3, g2, g1, hZ, rZ_ne_p])
      (by simp [g3, g2, g1, hYL, rYL_ne_p])
      (by simp [g3, g2, g1, hM, rM_ne_p])
      (by simp [g3, g2, g1, hYB, rYB_ne_p])
      (by simp [g3, g2, g1, hPB, rPB_ne_p])
      (fun r hr h1 h2 h3 h4 => by
        simp only [g3, g2, g1, Function.update_of_ne h4, Function.update_of_ne (pOff_ne hr)]
        exact hLow r hr h1 h2 h3 h4)
      (fun k hk => by
        rw [show g3 (P_OFF + k) = g2 (P_OFF + k) by simp [g3, p_ne_t3]]
        by_cases hkd : k = d
        · subst hkd; simp [g2]
        · simp only [g2, g1, Function.update_of_ne (show P_OFF + k ≠ P_OFF + d by omega),
            Function.update_of_ne hkd]
          exact hReg k hk)
      hstepP.symm, ?_⟩
    rw [← hstepP]; dsimp only; rw [← hnextPC_eq]
    refine simProg_step_list
      (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
      (s2 := ⟨τ + 2, sP.pc * 10 + 2, g2, dQ⟩)
      (s3 := ⟨τ + 3, sP.pc * 10 + 3, g3, dQ⟩)
      (s4 := ⟨τ + 4, sP.pc * 10 + 4, g3, dQ⟩) ?_ ?_ ?_ ?_ ?_
    · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = some (.const (P_OFF + d) v) from hg0, g1]⟩
    · exact ⟨hpc10 1 (by omega), by simp [step, hg1, Op.eval, g1, g2, rM_ne_p, hM, hmod_eq]⟩
    · exact ⟨hpc10 2 (by omega), by simp [step, hg2, nopInstr, Op.eval, g2, g1, g3, rZ_ne_p, hZ]⟩
    · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g3, g2, g1, rZ_ne_p, hZ]⟩
    · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g3, g2, g1, rZ_ne_p, hZ]⟩
  | op o d a b =>
    rw [hinstr] at hstepP hblk hmax
    simp only [Sum.inr.injEq] at hstepP
    have hd : d < regCount p := by simp [maxRegInstr] at hmax; omega
    have ha : a < regCount p := by simp [maxRegInstr] at hmax; omega
    have hb : b < regCount p := by simp [maxRegInstr] at hmax; omega
    have hga : gQ (P_OFF + a) = sP.reg a := hReg a ha
    have hgb : gQ (P_OFF + b) = sP.reg b := hReg b hb
    by_cases hsub : o = .sub
    · subst hsub
      have hg0 : (simProg p)[sP.pc * 10 + 0]? = some (.op .add R_PTMP1 (P_OFF + a) R_MODP) := hblk 0 (by omega)
      have hg1 : (simProg p)[sP.pc * 10 + 1]? = some (.op .sub R_PTMP1 R_PTMP1 (P_OFF + b)) := hblk 1 (by omega)
      have hg2 : (simProg p)[sP.pc * 10 + 2]? = some (.op .mod (P_OFF + d) R_PTMP1 R_MODP) := hblk 2 (by omega)
      have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := hblk 3 (by omega)
      have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := hblk 4 (by omega)
      have hra_lt := hRL a
      have hrb_lt := hRL b
      have hsum_lt : sP.reg a + 2 ^ w_p < 2 ^ w_q := by omega
      have hsub_mod : (sP.reg a + 2 ^ w_p + 2 ^ w_q - sP.reg b) % 2 ^ w_q = sP.reg a + 2 ^ w_p - sP.reg b := by
        rw [show sP.reg a + 2 ^ w_p + 2 ^ w_q - sP.reg b = (sP.reg a + 2 ^ w_p - sP.reg b) + 2 ^ w_q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      set g1 := Function.update gQ R_PTMP1 (sP.reg a + 2 ^ w_p)
      set g2 := Function.update g1 R_PTMP1 (sP.reg a + 2 ^ w_p - sP.reg b)
      set g3 := Function.update g2 (P_OFF + d) ((sP.reg a + 2 ^ w_p - sP.reg b) % 2 ^ w_p)
      set g4 := Function.update g3 R_PTMP3 0
      refine ⟨g4, dQ, hupd_reg d (Op.eval w_p .sub (sP.reg a) (sP.reg b)) hd g4
        (by simp [g4, g3, g2, g1, hZ, rZ_ne_p])
        (by simp [g4, g3, g2, g1, hYL, rYL_ne_p])
        (by simp [g4, g3, g2, g1, hM, rM_ne_p])
        (by simp [g4, g3, g2, g1, hYB, rYB_ne_p])
        (by simp [g4, g3, g2, g1, hPB, rPB_ne_p])
        (fun r hr h1 h2 h3 h4 => by
          simp only [g4, g3, g2, g1, Function.update_of_ne h4, Function.update_of_ne h2,
            Function.update_of_ne (pOff_ne hr)]
          exact hLow r hr h1 h2 h3 h4)
        (fun k hk => by
          rw [show g4 (P_OFF + k) = g3 (P_OFF + k) by simp [g4, p_ne_t3]]
          by_cases hkd : k = d
          · subst hkd; simp [g3, Op.eval]
          · simp only [g3, g2, g1, Function.update_of_ne (show P_OFF + k ≠ P_OFF + d by omega),
              Function.update_of_ne (p_ne_t1 k), Function.update_of_ne hkd]
            exact hReg k hk)
        hstepP.symm, ?_⟩
      rw [← hstepP]; dsimp only; rw [← hnextPC_eq]
      refine simProg_step_list
        (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
        (s2 := ⟨τ + 2, sP.pc * 10 + 2, g2, dQ⟩)
        (s3 := ⟨τ + 3, sP.pc * 10 + 3, g3, dQ⟩)
        (s4 := ⟨τ + 4, sP.pc * 10 + 4, g4, dQ⟩) ?_ ?_ ?_ ?_ ?_
      · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, Op.eval, hga, hM,
          Nat.mod_eq_of_lt hsum_lt, g1]⟩
      · exact ⟨hpc10 1 (by omega), by simp [step, hg1, Op.eval, g1, g2, p_ne_t1, hgb, hsub_mod]⟩
      · exact ⟨hpc10 2 (by omega), by simp [step, hg2, Op.eval, g2, g1, g3, hM]⟩
      · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g3, g2, g1, g4, rZ_ne_p, hZ]⟩
      · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g4, g3, g2, g1, rZ_ne_p, hZ]⟩
    · by_cases hmod : o = .add ∨ o = .mul ∨ o = .shl
      · have hcp := compilePInstr_op_mod p.length sP.pc d a b hmod
        have hg0 : (simProg p)[sP.pc * 10 + 0]? = some (.op o (P_OFF + d) (P_OFF + a) (P_OFF + b)) := by
          rw [hblk 0 (by omega), hcp]; rfl
        have hg1 : (simProg p)[sP.pc * 10 + 1]? = some (.op .mod (P_OFF + d) (P_OFF + d) R_MODP) := by
          rw [hblk 1 (by omega), hcp]; rfl
        have hg2 : (simProg p)[sP.pc * 10 + 2]? = some nopInstr := by
          rw [hblk 2 (by omega), hcp]; rfl
        have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := by
          rw [hblk 3 (by omega), hcp]; rfl
        have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := by
          rw [hblk 4 (by omega), hcp]; rfl
        set rawVal := Op.eval w_q o (sP.reg a) (sP.reg b)
        have hmod_eq : rawVal % 2 ^ w_p = Op.eval w_p o (sP.reg a) (sP.reg b) :=
          op_eval_mod_eq hdvd hmod
        set g1 := Function.update gQ (P_OFF + d) rawVal
        set g2 := Function.update g1 (P_OFF + d) (Op.eval w_p o (sP.reg a) (sP.reg b))
        set g3 := Function.update g2 R_PTMP3 0
        refine ⟨g3, dQ, hupd_reg d (Op.eval w_p o (sP.reg a) (sP.reg b)) hd g3
          (by simp [g3, g2, g1, hZ, rZ_ne_p])
          (by simp [g3, g2, g1, hYL, rYL_ne_p])
          (by simp [g3, g2, g1, hM, rM_ne_p])
          (by simp [g3, g2, g1, hYB, rYB_ne_p])
          (by simp [g3, g2, g1, hPB, rPB_ne_p])
          (fun r hr h1 h2 h3 h4 => by
            simp only [g3, g2, g1, Function.update_of_ne h4, Function.update_of_ne (pOff_ne hr)]
            exact hLow r hr h1 h2 h3 h4)
          (fun k hk => by
            rw [show g3 (P_OFF + k) = g2 (P_OFF + k) by simp [g3, p_ne_t3]]
            by_cases hkd : k = d
            · subst hkd; simp [g2]
            · simp only [g2, g1, Function.update_of_ne (show P_OFF + k ≠ P_OFF + d by omega),
                Function.update_of_ne hkd]
              exact hReg k hk)
          hstepP.symm, ?_⟩
        rw [← hstepP]; dsimp only; rw [← hnextPC_eq]
        refine simProg_step_list
          (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
          (s2 := ⟨τ + 2, sP.pc * 10 + 2, g2, dQ⟩)
          (s3 := ⟨τ + 3, sP.pc * 10 + 3, g3, dQ⟩)
          (s4 := ⟨τ + 4, sP.pc * 10 + 4, g3, dQ⟩) ?_ ?_ ?_ ?_ ?_
        · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, hga, hgb, g1, rawVal]⟩
        · exact ⟨hpc10 1 (by omega), by simp [step, hg1, Op.eval, g1, g2, rM_ne_p, hM, hmod_eq]⟩
        · exact ⟨hpc10 2 (by omega), by simp [step, hg2, nopInstr, Op.eval, g2, g1, g3, rZ_ne_p, hZ]⟩
        · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g3, g2, g1, rZ_ne_p, hZ]⟩
        · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g3, g2, g1, rZ_ne_p, hZ]⟩
      · have hother := op_classify o hsub hmod
        have hcp := compilePInstr_op_other p.length sP.pc d a b hother
        have hg0 : (simProg p)[sP.pc * 10 + 0]? = some (.op o (P_OFF + d) (P_OFF + a) (P_OFF + b)) := by
          rw [hblk 0 (by omega), hcp]; rfl
        have hg1 : (simProg p)[sP.pc * 10 + 1]? = some nopInstr := by
          rw [hblk 1 (by omega), hcp]; rfl
        have hg2 : (simProg p)[sP.pc * 10 + 2]? = some nopInstr := by
          rw [hblk 2 (by omega), hcp]; rfl
        have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := by
          rw [hblk 3 (by omega), hcp]; rfl
        have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := by
          rw [hblk 4 (by omega), hcp]; rfl
        have heval_eq : Op.eval w_q o (sP.reg a) (sP.reg b) = Op.eval w_p o (sP.reg a) (sP.reg b) :=
          op_eval_other_eq w_q w_p (sP.reg a) (sP.reg b) hother
        set g1 := Function.update gQ (P_OFF + d) (Op.eval w_p o (sP.reg a) (sP.reg b))
        set g2 := Function.update g1 R_PTMP3 0
        refine ⟨g2, dQ, hupd_reg d (Op.eval w_p o (sP.reg a) (sP.reg b)) hd g2
          (by simp [g2, g1, hZ, rZ_ne_p])
          (by simp [g2, g1, hYL, rYL_ne_p])
          (by simp [g2, g1, hM, rM_ne_p])
          (by simp [g2, g1, hYB, rYB_ne_p])
          (by simp [g2, g1, hPB, rPB_ne_p])
          (fun r hr h1 h2 h3 h4 => by
            simp only [g2, g1, Function.update_of_ne h4, Function.update_of_ne (pOff_ne hr)]
            exact hLow r hr h1 h2 h3 h4)
          (fun k hk => by
            rw [show g2 (P_OFF + k) = g1 (P_OFF + k) by simp [g2, p_ne_t3]]
            by_cases hkd : k = d
            · subst hkd; simp [g1]
            · simp only [g1, Function.update_of_ne (show P_OFF + k ≠ P_OFF + d by omega), Function.update_of_ne hkd]
              exact hReg k hk)
          hstepP.symm, ?_⟩
        rw [← hstepP]; dsimp only; rw [← hnextPC_eq]
        refine simProg_step_list
          (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
          (s2 := ⟨τ + 2, sP.pc * 10 + 2, g2, dQ⟩)
          (s3 := ⟨τ + 3, sP.pc * 10 + 3, g2, dQ⟩)
          (s4 := ⟨τ + 4, sP.pc * 10 + 4, g2, dQ⟩) ?_ ?_ ?_ ?_ ?_
        · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, hga, hgb, heval_eq, g1]⟩
        · exact ⟨hpc10 1 (by omega), by simp [step, hg1, nopInstr, Op.eval, g1, g2, rZ_ne_p, hZ]⟩
        · exact ⟨hpc10 2 (by omega), by simp [step, hg2, nopInstr, Op.eval, g2, g1, rZ_ne_p, hZ]⟩
        · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g2, g1, rZ_ne_p, hZ]⟩
        · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g2, g1, rZ_ne_p, hZ]⟩
  | load d a =>
    rw [hinstr] at hstepP hblk hmax
    simp only [Sum.inr.injEq] at hstepP
    have hd : d < regCount p := by simp [maxRegInstr] at hmax; omega
    have ha : a < regCount p := by simp [maxRegInstr] at hmax; omega
    have hga : gQ (P_OFF + a) = sP.reg a := hReg a ha
    have hra_lt := hRL a
    have hg0 : (simProg p)[sP.pc * 10 + 0]? = some (.op .add R_PTMP1 R_PBASE (P_OFF + a)) := hblk 0 (by omega)
    have hg1 : (simProg p)[sP.pc * 10 + 1]? = some (.load (P_OFF + d) R_PTMP1) := hblk 1 (by omega)
    have hg2 : (simProg p)[sP.pc * 10 + 2]? = some nopInstr := hblk 2 (by omega)
    have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := hblk 3 (by omega)
    have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := hblk 4 (by omega)
    set g1 := Function.update gQ R_PTMP1 (base + sP.reg a)
    set g2 := Function.update g1 (P_OFF + d) (sP.mem (sP.reg a))
    set g3 := Function.update g2 R_PTMP3 0
    refine ⟨g3, dQ, hupd_reg d (sP.mem (sP.reg a)) hd g3
      (by simp [g3, g2, g1, hZ, rZ_ne_p])
      (by simp [g3, g2, g1, hYL, rYL_ne_p])
      (by simp [g3, g2, g1, hM, rM_ne_p])
      (by simp [g3, g2, g1, hYB, rYB_ne_p])
      (by simp [g3, g2, g1, hPB, rPB_ne_p])
      (fun r hr h1 h2 h3 h4 => by
        simp only [g3, g2, g1, Function.update_of_ne h4, Function.update_of_ne h2,
          Function.update_of_ne (pOff_ne hr)]
        exact hLow r hr h1 h2 h3 h4)
      (fun k hk => by
        rw [show g3 (P_OFF + k) = g2 (P_OFF + k) by simp [g3, p_ne_t3]]
        by_cases hkd : k = d
        · subst hkd; simp [g2]
        · simp only [g2, g1, Function.update_of_ne (show P_OFF + k ≠ P_OFF + d by omega),
            Function.update_of_ne (p_ne_t1 k), Function.update_of_ne hkd]
          exact hReg k hk)
      hstepP.symm, ?_⟩
    rw [← hstepP]; dsimp only; rw [← hnextPC_eq]
    refine simProg_step_list
      (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
      (s2 := ⟨τ + 2, sP.pc * 10 + 2, g2, dQ⟩)
      (s3 := ⟨τ + 3, sP.pc * 10 + 3, g3, dQ⟩)
      (s4 := ⟨τ + 4, sP.pc * 10 + 4, g3, dQ⟩) ?_ ?_ ?_ ?_ ?_
    · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, Op.eval, hPB, hga,
        Nat.mod_eq_of_lt (show base + sP.reg a < 2 ^ w_q by omega), g1]⟩
    · exact ⟨hpc10 1 (by omega), by simp [step, hg1, g1, g2, hMemP (sP.reg a) hra_lt]⟩
    · exact ⟨hpc10 2 (by omega), by simp [step, hg2, nopInstr, Op.eval, g2, g1, g3, rZ_ne_p, hZ]⟩
    · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g3, g2, g1, rZ_ne_p, hZ]⟩
    · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g3, g2, g1, rZ_ne_p, hZ]⟩
  | store a v =>
    rw [hinstr] at hstepP hblk hmax
    simp only [Sum.inr.injEq] at hstepP
    have ha : a < regCount p := by simp [maxRegInstr] at hmax; omega
    have hv : v < regCount p := by simp [maxRegInstr] at hmax; omega
    have hga : gQ (P_OFF + a) = sP.reg a := hReg a ha
    have hgv : gQ (P_OFF + v) = sP.reg v := hReg v hv
    have hra_lt := hRL a
    have hg0 : (simProg p)[sP.pc * 10 + 0]? = some (.op .add R_PTMP1 R_PBASE (P_OFF + a)) := hblk 0 (by omega)
    have hg1 : (simProg p)[sP.pc * 10 + 1]? = some (.store R_PTMP1 (P_OFF + v)) := hblk 1 (by omega)
    have hg2 : (simProg p)[sP.pc * 10 + 2]? = some nopInstr := hblk 2 (by omega)
    have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := hblk 3 (by omega)
    have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := hblk 4 (by omega)
    set g1 := Function.update gQ R_PTMP1 (base + sP.reg a)
    set d1 := Function.update dQ (base + sP.reg a) (sP.reg v)
    set g2 := Function.update g1 R_PTMP3 0
    refine ⟨g2, d1, ?_, ?_⟩
    · refine ⟨by simp [g2, g1, hZ], by simp [g2, g1, hYL], by simp [g2, g1, hM],
        by simp [g2, g1, hYB], by simp [g2, g1, hPB],
        fun r hr h1 h2 h3 h4 => by simp only [g2, g1, Function.update_of_ne h4, Function.update_of_ne h2]; exact hLow r hr h1 h2 h3 h4,
        fun k hk => by rw [← hstepP]; simp [g2, g1, p_ne_t3, p_ne_t1, hReg k hk],
        fun addr haddr => by
          rw [← hstepP]; dsimp only [d1]
          by_cases h : addr = sP.reg a
          · subst h; simp
          · rw [Function.update_of_ne (by omega), Function.update_of_ne h]; exact hMemP addr haddr,
        fun addr hnot => by
          dsimp only [d1]
          rw [Function.update_of_ne (by omega)]
          exact hMemO addr hnot,
        hpres.1, hpres.2⟩
    · rw [← hstepP]; dsimp only; rw [← hnextPC_eq]
      refine simProg_step_list
        (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
        (s2 := ⟨τ + 2, sP.pc * 10 + 2, g1, d1⟩)
        (s3 := ⟨τ + 3, sP.pc * 10 + 3, g2, d1⟩)
        (s4 := ⟨τ + 4, sP.pc * 10 + 4, g2, d1⟩) ?_ ?_ ?_ ?_ ?_
      · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, Op.eval, hPB, hga,
          Nat.mod_eq_of_lt (show base + sP.reg a < 2 ^ w_q by omega), g1]⟩
      · exact ⟨hpc10 1 (by omega), by simp [step, hg1, g1, d1, p_ne_t1, hgv]⟩
      · exact ⟨hpc10 2 (by omega), by simp [step, hg2, nopInstr, Op.eval, g1, g2, hZ]⟩
      · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g2, g1, hZ]⟩
      · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g2, g1, hZ]⟩
  | input d a =>
    rw [hinstr] at hstepP hblk hmax
    simp only [Sum.inr.injEq] at hstepP
    have hd : d < regCount p := by simp [maxRegInstr] at hmax; omega
    have ha : a < regCount p := by simp [maxRegInstr] at hmax; omega
    have hga : gQ (P_OFF + a) = sP.reg a := hReg a ha
    have hg0 : (simProg p)[sP.pc * 10 + 0]? = some (.jumpIfLt (P_OFF + a) R_YLEN (sP.pc * 10 + 5)) := hblk 0 (by omega)
    by_cases hlt : sP.reg a < y.length
    · have hg5 : (simProg p)[sP.pc * 10 + 5]? = some (.op .add R_PTMP1 R_YBUF (P_OFF + a)) := hblk 5 (by omega)
      have hg6 : (simProg p)[sP.pc * 10 + 6]? = some (.load R_PTMP1 R_PTMP1) := hblk 6 (by omega)
      have hg7 : (simProg p)[sP.pc * 10 + 7]? = some (.op .mod (P_OFF + d) R_PTMP1 R_MODP) := hblk 7 (by omega)
      have hg8 : (simProg p)[sP.pc * 10 + 8]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := hblk 8 (by omega)
      have hdY : dQ (g₀ R_YBUF + sP.reg a) = y.getD (sP.reg a) 0 := by
        rw [hMemO (g₀ R_YBUF + sP.reg a) (by omega), hYmem (sP.reg a) hlt]
      set g1 := Function.update gQ R_PTMP1 (g₀ R_YBUF + sP.reg a)
      set g2 := Function.update g1 R_PTMP1 (y.getD (sP.reg a) 0)
      set g3 := Function.update g2 (P_OFF + d) (y.getD (sP.reg a) 0 % 2 ^ w_p)
      refine ⟨g3, dQ, hupd_reg d (y.getD (sP.reg a) 0 % 2 ^ w_p) hd g3
        (by simp [g3, g2, g1, hZ, rZ_ne_p])
        (by simp [g3, g2, g1, hYL, rYL_ne_p])
        (by simp [g3, g2, g1, hM, rM_ne_p])
        (by simp [g3, g2, g1, hYB, rYB_ne_p])
        (by simp [g3, g2, g1, hPB, rPB_ne_p])
        (fun r hr h1 h2 h3 h4 => by
          simp only [g3, g2, g1, Function.update_of_ne h2, Function.update_of_ne (pOff_ne hr)]
          exact hLow r hr h1 h2 h3 h4)
        (fun k hk => by
          by_cases hkd : k = d
          · subst hkd; simp [g3]
          · simp only [g3, g2, g1, Function.update_of_ne (show P_OFF + k ≠ P_OFF + d by omega),
              Function.update_of_ne (p_ne_t1 k), Function.update_of_ne hkd]
            exact hReg k hk)
        hstepP.symm, ?_⟩
      rw [← hstepP]; dsimp only; rw [← hnextPC_eq]
      refine simProg_step_list
        (s1 := ⟨τ + 1, sP.pc * 10 + 5, gQ, dQ⟩)
        (s2 := ⟨τ + 2, sP.pc * 10 + 6, g1, dQ⟩)
        (s3 := ⟨τ + 3, sP.pc * 10 + 7, g2, dQ⟩)
        (s4 := ⟨τ + 4, sP.pc * 10 + 8, g3, dQ⟩) ?_ ?_ ?_ ?_ ?_
      · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, hga, hYL, hlt]⟩
      · exact ⟨hpc10 5 (by omega), by simp [step, hg5, Op.eval, hYB, hga,
          Nat.mod_eq_of_lt (show g₀ R_YBUF + sP.reg a < 2 ^ w_q by omega), g1]⟩
      · exact ⟨hpc10 6 (by omega), by simp [step, hg6, g1, g2, hdY]⟩
      · exact ⟨hpc10 7 (by omega), by simp [step, hg7, Op.eval, g2, g1, g3, hM]⟩
      · exact ⟨hpc10 8 (by omega), by simp [step, hg8, g3, g2, g1, rZ_ne_p, hZ]⟩
    · have hg1 : (simProg p)[sP.pc * 10 + 1]? = some (.const (P_OFF + d) 0) := hblk 1 (by omega)
      have hg2 : (simProg p)[sP.pc * 10 + 2]? = some nopInstr := hblk 2 (by omega)
      have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := hblk 3 (by omega)
      have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := hblk 4 (by omega)
      have hget0 : y.getD (sP.reg a) 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hlt)]
      set g1 := Function.update gQ (P_OFF + d) 0
      set g2 := Function.update g1 R_PTMP3 0
      refine ⟨g2, dQ, hupd_reg d (y.getD (sP.reg a) 0 % 2 ^ w_p) hd g2
        (by simp [g2, g1, hZ, rZ_ne_p])
        (by simp [g2, g1, hYL, rYL_ne_p])
        (by simp [g2, g1, hM, rM_ne_p])
        (by simp [g2, g1, hYB, rYB_ne_p])
        (by simp [g2, g1, hPB, rPB_ne_p])
        (fun r hr h1 h2 h3 h4 => by
          simp only [g2, g1, Function.update_of_ne h4, Function.update_of_ne (pOff_ne hr)]
          exact hLow r hr h1 h2 h3 h4)
        (fun k hk => by
          rw [show g2 (P_OFF + k) = g1 (P_OFF + k) by simp [g2, p_ne_t3]]
          by_cases hkd : k = d
          · subst hkd; simp only [g1, Function.update_self]; rw [hget0]; simp
          · simp only [g1, Function.update_of_ne (show P_OFF + k ≠ P_OFF + d by omega), Function.update_of_ne hkd]
            exact hReg k hk)
        hstepP.symm, ?_⟩
      rw [← hstepP]; dsimp only; rw [← hnextPC_eq]
      refine simProg_step_list
        (s1 := ⟨τ + 1, sP.pc * 10 + 1, gQ, dQ⟩)
        (s2 := ⟨τ + 2, sP.pc * 10 + 2, g1, dQ⟩)
        (s3 := ⟨τ + 3, sP.pc * 10 + 3, g2, dQ⟩)
        (s4 := ⟨τ + 4, sP.pc * 10 + 4, g2, dQ⟩) ?_ ?_ ?_ ?_ ?_
      · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, hga, hYL, hlt]⟩
      · exact ⟨hpc10 1 (by omega), by simp [step, hg1, g1]⟩
      · exact ⟨hpc10 2 (by omega), by simp [step, hg2, nopInstr, Op.eval, g1, g2, rZ_ne_p, hZ]⟩
      · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g2, g1, rZ_ne_p, hZ]⟩
      · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g2, g1, rZ_ne_p, hZ]⟩
  | random d =>
    rw [hinstr] at hstepP hblk hmax
    simp only [Sum.inr.injEq] at hstepP
    have hd : d < regCount p := by simp [maxRegInstr] at hmax; exact hmax
    have hg0 : (simProg p)[sP.pc * 10 + 0]? = some (.random (P_OFF + d)) := hblk 0 (by omega)
    have hg1 : (simProg p)[sP.pc * 10 + 1]? = some nopInstr := hblk 1 (by omega)
    have hg2 : (simProg p)[sP.pc * 10 + 2]? = some nopInstr := hblk 2 (by omega)
    have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := hblk 3 (by omega)
    have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := hblk 4 (by omega)
    set g1 := Function.update gQ (P_OFF + d) (coins τ).toNat
    set g2 := Function.update g1 R_PTMP3 0
    refine ⟨g2, dQ, hupd_reg d (c_p sP.time).toNat hd g2
      (by simp [g2, g1, hZ, rZ_ne_p])
      (by simp [g2, g1, hYL, rYL_ne_p])
      (by simp [g2, g1, hM, rM_ne_p])
      (by simp [g2, g1, hYB, rYB_ne_p])
      (by simp [g2, g1, hPB, rPB_ne_p])
      (fun r hr h1 h2 h3 h4 => by
        simp only [g2, g1, Function.update_of_ne h4, Function.update_of_ne (pOff_ne hr)]
        exact hLow r hr h1 h2 h3 h4)
      (fun k hk => by
        rw [show g2 (P_OFF + k) = g1 (P_OFF + k) by simp [g2, p_ne_t3]]
        by_cases hkd : k = d
        · subst hkd; simp [g1, hcoin]
        · simp only [g1, Function.update_of_ne (show P_OFF + k ≠ P_OFF + d by omega), Function.update_of_ne hkd]
          exact hReg k hk)
      hstepP.symm, ?_⟩
    rw [← hstepP]; dsimp only; rw [← hnextPC_eq]
    refine simProg_step_list
      (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
      (s2 := ⟨τ + 2, sP.pc * 10 + 2, g2, dQ⟩)
      (s3 := ⟨τ + 3, sP.pc * 10 + 3, g2, dQ⟩)
      (s4 := ⟨τ + 4, sP.pc * 10 + 4, g2, dQ⟩) ?_ ?_ ?_ ?_ ?_
    · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, g1]⟩
    · exact ⟨hpc10 1 (by omega), by simp [step, hg1, nopInstr, Op.eval, g1, g2, rZ_ne_p, hZ]⟩
    · exact ⟨hpc10 2 (by omega), by simp [step, hg2, nopInstr, Op.eval, g2, g1, rZ_ne_p, hZ]⟩
    · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g2, g1, rZ_ne_p, hZ]⟩
    · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g2, g1, rZ_ne_p, hZ]⟩
  | jumpIfZero a l =>
    rw [hinstr] at hstepP hblk hmax
    simp only [Sum.inr.injEq] at hstepP
    have ha : a < regCount p := by simp [maxRegInstr] at hmax; exact hmax
    have hga : gQ (P_OFF + a) = sP.reg a := hReg a ha
    have hg0 : (simProg p)[sP.pc * 10 + 0]? = some nopInstr := hblk 0 (by omega)
    have hg1 : (simProg p)[sP.pc * 10 + 1]? = some nopInstr := hblk 1 (by omega)
    have hg2 : (simProg p)[sP.pc * 10 + 2]? = some (.jumpIfZero (P_OFF + a) (sP.pc * 10 + 5)) := hblk 2 (by omega)
    set g1 := Function.update gQ R_PTMP3 0
    have hm1 : SimMatch p w_p y base g₀ d₀ sP' g1 dQ := by
      refine ⟨by simp [g1, hZ], by simp [g1, hYL], by simp [g1, hM], by simp [g1, hYB], by simp [g1, hPB],
        fun r hr h1 h2 h3 h4 => by simp only [g1, Function.update_of_ne h4]; exact hLow r hr h1 h2 h3 h4,
        fun k hk => by rw [← hstepP]; simp [g1, p_ne_t3, hReg k hk],
        fun addr haddr => by rw [← hstepP]; exact hMemP addr haddr, hMemO, hpres.1, hpres.2⟩
    refine ⟨g1, dQ, hm1, ?_⟩
    rw [← hstepP]; dsimp only
    by_cases hz : sP.reg a = 0
    · have hg5 : (simProg p)[sP.pc * 10 + 5]? = some nopInstr := hblk 5 (by omega)
      have hg6 : (simProg p)[sP.pc * 10 + 6]? = some (.jumpIfZero R_ZERO (if l < p.length then l * 10 else p.length * 10)) := hblk 6 (by omega)
      simp only [hz, decide_true, ↓reduceIte]
      refine simProg_step_list
        (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
        (s2 := ⟨τ + 2, sP.pc * 10 + 2, g1, dQ⟩)
        (s3 := ⟨τ + 3, sP.pc * 10 + 5, g1, dQ⟩)
        (s4 := ⟨τ + 4, sP.pc * 10 + 6, g1, dQ⟩) ?_ ?_ ?_ ?_ ?_
      · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, nopInstr, Op.eval, hZ, g1]⟩
      · exact ⟨hpc10 1 (by omega), by simp [step, hg1, nopInstr, Op.eval, g1, hZ]⟩
      · exact ⟨hpc10 2 (by omega), by simp [step, hg2, g1, p_ne_t3, hga, hz]⟩
      · exact ⟨hpc10 5 (by omega), by simp [step, hg5, nopInstr, Op.eval, g1, hZ]⟩
      · exact ⟨hpc10 6 (by omega), by simp [step, hg6, g1, hZ]⟩
    · have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := hblk 3 (by omega)
      have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := hblk 4 (by omega)
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hnextPC_eq]
      refine simProg_step_list
        (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
        (s2 := ⟨τ + 2, sP.pc * 10 + 2, g1, dQ⟩)
        (s3 := ⟨τ + 3, sP.pc * 10 + 3, g1, dQ⟩)
        (s4 := ⟨τ + 4, sP.pc * 10 + 4, g1, dQ⟩) ?_ ?_ ?_ ?_ ?_
      · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, nopInstr, Op.eval, hZ, g1]⟩
      · exact ⟨hpc10 1 (by omega), by simp [step, hg1, nopInstr, Op.eval, g1, hZ]⟩
      · exact ⟨hpc10 2 (by omega), by simp [step, hg2, g1, p_ne_t3, hga, hz]⟩
      · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g1, hZ]⟩
      · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g1, hZ]⟩
  | jumpIfLt a b l =>
    rw [hinstr] at hstepP hblk hmax
    simp only [Sum.inr.injEq] at hstepP
    have ha : a < regCount p := by simp [maxRegInstr] at hmax; omega
    have hb : b < regCount p := by simp [maxRegInstr] at hmax; omega
    have hga : gQ (P_OFF + a) = sP.reg a := hReg a ha
    have hgb : gQ (P_OFF + b) = sP.reg b := hReg b hb
    have hg0 : (simProg p)[sP.pc * 10 + 0]? = some nopInstr := hblk 0 (by omega)
    have hg1 : (simProg p)[sP.pc * 10 + 1]? = some nopInstr := hblk 1 (by omega)
    have hg2 : (simProg p)[sP.pc * 10 + 2]? = some (.jumpIfLt (P_OFF + a) (P_OFF + b) (sP.pc * 10 + 5)) := hblk 2 (by omega)
    set g1 := Function.update gQ R_PTMP3 0
    have hm1 : SimMatch p w_p y base g₀ d₀ sP' g1 dQ := by
      refine ⟨by simp [g1, hZ], by simp [g1, hYL], by simp [g1, hM], by simp [g1, hYB], by simp [g1, hPB],
        fun r hr h1 h2 h3 h4 => by simp only [g1, Function.update_of_ne h4]; exact hLow r hr h1 h2 h3 h4,
        fun k hk => by rw [← hstepP]; simp [g1, p_ne_t3, hReg k hk],
        fun addr haddr => by rw [← hstepP]; exact hMemP addr haddr, hMemO, hpres.1, hpres.2⟩
    refine ⟨g1, dQ, hm1, ?_⟩
    rw [← hstepP]; dsimp only
    by_cases hlt : sP.reg a < sP.reg b
    · have hg5 : (simProg p)[sP.pc * 10 + 5]? = some nopInstr := hblk 5 (by omega)
      have hg6 : (simProg p)[sP.pc * 10 + 6]? = some (.jumpIfZero R_ZERO (if l < p.length then l * 10 else p.length * 10)) := hblk 6 (by omega)
      simp only [hlt, decide_true, ↓reduceIte]
      refine simProg_step_list
        (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
        (s2 := ⟨τ + 2, sP.pc * 10 + 2, g1, dQ⟩)
        (s3 := ⟨τ + 3, sP.pc * 10 + 5, g1, dQ⟩)
        (s4 := ⟨τ + 4, sP.pc * 10 + 6, g1, dQ⟩) ?_ ?_ ?_ ?_ ?_
      · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, nopInstr, Op.eval, hZ, g1]⟩
      · exact ⟨hpc10 1 (by omega), by simp [step, hg1, nopInstr, Op.eval, g1, hZ]⟩
      · exact ⟨hpc10 2 (by omega), by simp [step, hg2, g1, p_ne_t3, hga, hgb, hlt]⟩
      · exact ⟨hpc10 5 (by omega), by simp [step, hg5, nopInstr, Op.eval, g1, hZ]⟩
      · exact ⟨hpc10 6 (by omega), by simp [step, hg6, g1, hZ]⟩
    · have hg3 : (simProg p)[sP.pc * 10 + 3]? = some nopInstr := hblk 3 (by omega)
      have hg4 : (simProg p)[sP.pc * 10 + 4]? = some (.jumpIfZero R_ZERO ((sP.pc + 1) * 10)) := hblk 4 (by omega)
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hnextPC_eq]
      refine simProg_step_list
        (s1 := ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩)
        (s2 := ⟨τ + 2, sP.pc * 10 + 2, g1, dQ⟩)
        (s3 := ⟨τ + 3, sP.pc * 10 + 3, g1, dQ⟩)
        (s4 := ⟨τ + 4, sP.pc * 10 + 4, g1, dQ⟩) ?_ ?_ ?_ ?_ ?_
      · exact ⟨hpc10 0 (by omega), by simp [step, show (simProg p)[sP.pc * 10]? = _ from hg0, nopInstr, Op.eval, hZ, g1]⟩
      · exact ⟨hpc10 1 (by omega), by simp [step, hg1, nopInstr, Op.eval, g1, hZ]⟩
      · exact ⟨hpc10 2 (by omega), by simp [step, hg2, g1, p_ne_t3, hga, hgb, hlt]⟩
      · exact ⟨hpc10 3 (by omega), by simp [step, hg3, nopInstr, Op.eval, g1, hZ]⟩
      · exact ⟨hpc10 4 (by omega), by simp [step, hg4, g1, hZ]⟩

private lemma simProg_halt_sim {p : Program} {w_p w_q : ℕ} (hwq : 1 ≤ w_q)
    {x y : List ℕ} {coins c_p : ℕ → Bool}
    {base τ : ℕ} {g₀ d₀ gQ dQ : ℕ → ℕ} {sP : State} {b : Bool}
    (hm : SimMatch p w_p y base g₀ d₀ sP gQ dQ)
    (hst : step p w_p y c_p sP = .inl b) :
    ∃ gQ', gQ' R_PRES = b.toNat ∧
      (∀ r < P_OFF, r ≠ R_PRES → r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → gQ' r = g₀ r) ∧
      ∃ f : ℕ → State,
        f 0 = ⟨τ, if sP.pc < p.length then sP.pc * 10 else p.length * 10, gQ, dQ⟩ ∧
        f 2 = ⟨τ + 2, (simProg p).length, gQ', dQ⟩ ∧
        ∀ i < 2, (f i).pc < (simProg p).length ∧ step (simProg p) w_q x coins (f i) = .inr (f (i + 1)) := by
  have h2le : 2 ≤ 2 ^ w_q := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hwq; simpa using this
  have hbmod : b.toNat % 2 ^ w_q = b.toNat := Nat.mod_eq_of_lt (by cases b <;> dsimp [Bool.toNat] <;> omega)
  have hlenS := length_simProg p
  set g1 := Function.update gQ R_PRES b.toNat
  refine ⟨g1, by simp [g1], fun r hr h1 h2 h3 h4 => by dsimp only [g1]; rw [Function.update_of_ne h1]; exact hm.2.2.2.2.2.1 r hr h1 h2 h3 h4, ?_⟩
  by_cases hpc : sP.pc < p.length
  · have hgetP : p[sP.pc]? = some p[sP.pc] := List.getElem?_eq_getElem hpc
    simp only [step, hgetP] at hst
    have hhalt : p[sP.pc] = .halt b := by
      cases hi : p[sP.pc] <;> rw [hi] at hst <;> simp at hst
      subst hst; rfl
    have hg0 : (simProg p)[sP.pc * 10]? = some (.const R_PRES b.toNat) := by
      have h := simProg_get_block p ⟨sP.pc, hpc⟩ 0 (by omega)
      simpa [hhalt, compilePInstr, pad10] using h
    have hg1 : (simProg p)[sP.pc * 10 + 1]? = some (.jumpIfZero R_ZERO (p.length * 10 + 2)) := by
      have h := simProg_get_block p ⟨sP.pc, hpc⟩ 1 (by omega)
      simpa [hhalt, compilePInstr, pad10] using h
    rw [if_pos hpc]
    let f : ℕ → State := fun
      | 0 => ⟨τ, sP.pc * 10, gQ, dQ⟩
      | 1 => ⟨τ + 1, sP.pc * 10 + 1, g1, dQ⟩
      | _ => ⟨τ + 2, (simProg p).length, g1, dQ⟩
    refine ⟨f, rfl, rfl, fun i hi => ?_⟩
    match i with
    | 0 => exact ⟨by simp only [f]; omega, by simp [f, step, hg0, hbmod, g1]⟩
    | 1 => exact ⟨by simp only [f]; omega, by simp [f, step, hg1, g1, hm.1, hlenS]⟩
  · have hnone : p[sP.pc]? = none := List.getElem?_eq_none (Nat.not_lt.mp hpc)
    simp only [step, hnone, Sum.inl.injEq] at hst
    subst hst
    rw [if_neg hpc]
    let f : ℕ → State := fun
      | 0 => ⟨τ, p.length * 10, gQ, dQ⟩
      | 1 => ⟨τ + 1, p.length * 10 + 1, g1, dQ⟩
      | _ => ⟨τ + 2, (simProg p).length, g1, dQ⟩
    refine ⟨f, rfl, rfl, fun i hi => ?_⟩
    match i with
    | 0 => exact ⟨by simp only [f]; omega, by
        have hex0 := simProg_get_exit0 p
        simp only [f, step, hex0]; simp [g1]⟩
    | 1 => exact ⟨by simp only [f]; omega, by
        have hex1 := simProg_get_exit1 p
        simp only [f, step, hex1]; simp [g1, hm.1, hlenS]⟩

private lemma simProg_spec {p : Program} {w_p w_q : ℕ} (hwp1 : 1 ≤ w_p) (hwpq : w_p ≤ w_q)
    (h2wp : 2 * 2 ^ w_p < 2 ^ w_q) {x y : List ℕ} {coins : ℕ → Bool}
    {τ₀ fuel : ℕ} {g₀ d₀ : ℕ → ℕ} {b : Bool}
    (hylen : y.length < 2 ^ w_p)
    (hZ : g₀ R_ZERO = 0) (hYL : g₀ R_YLEN = y.length) (hM : g₀ R_MODP = 2 ^ w_p)
    (hYbuf : g₀ R_YBUF + y.length < 2 ^ w_q)
    (hYdisj : g₀ R_YBUF + y.length ≤ g₀ R_PBASE)
    (hPbase : g₀ R_PBASE + 2 ^ w_p < 2 ^ w_q)
    (hYmem : ∀ i < y.length, d₀ (g₀ R_YBUF + i) = y.getD i 0)
    (hPregs : ∀ k < regCount p, g₀ (P_OFF + k) = (init y.length).reg k)
    (hPmem : ∀ a < 2 ^ w_p, d₀ (g₀ R_PBASE + a) = 0)
    (hrun : run p w_p y (fun m => coins (τ₀ + 5 * m)) fuel (init y.length) = some b) :
    ∃ g₁ d₁ dt, dt ≤ 5 * fuel + 2 ∧
      Execs (simProg p) w_q x coins τ₀ g₀ d₀ g₁ d₁ dt ∧
      g₁ R_PRES = b.toNat ∧
      (∀ r < P_OFF, r ≠ R_PRES → r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → g₁ r = g₀ r) ∧
      (∀ addr, ¬ (g₀ R_PBASE ≤ addr ∧ addr < g₀ R_PBASE + 2 ^ w_p) → d₁ addr = d₀ addr) := by
  set c_p : ℕ → Bool := fun m => coins (τ₀ + 5 * m)
  set base := g₀ R_PBASE
  have hgo : ∀ m sP gQ dQ,
      SimMatch p w_p y base g₀ d₀ sP gQ dQ →
      run p w_p y c_p m sP = some b →
      ∃ g₁ d₁ dt, dt ≤ 5 * m + 2 ∧
        g₁ R_PRES = b.toNat ∧
        (∀ r < P_OFF, r ≠ R_PRES → r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → g₁ r = g₀ r) ∧
        (∀ addr, ¬ (base ≤ addr ∧ addr < base + 2 ^ w_p) → d₁ addr = d₀ addr) ∧
        ∃ f : ℕ → State,
          f 0 = ⟨τ₀ + 5 * sP.time, if sP.pc < p.length then sP.pc * 10 else p.length * 10, gQ, dQ⟩ ∧
          f dt = ⟨τ₀ + 5 * sP.time + dt, (simProg p).length, g₁, d₁⟩ ∧
          ∀ i < dt, (f i).pc < (simProg p).length ∧ step (simProg p) w_q x coins (f i) = .inr (f (i + 1)) := by
    intro m
    induction m with
    | zero => intro _ _ _ _ hr; simp [run] at hr
    | succ m ih =>
      intro sP gQ dQ hm hr
      simp only [run] at hr
      cases hs : step p w_p y c_p sP with
      | inl b' =>
        rw [hs] at hr; simp only [Option.some.injEq] at hr; subst hr
        obtain ⟨gQ', hres, hlow, f, hf0, hf2, hstep⟩ :=
          simProg_halt_sim (w_q := w_q) (by omega) (x := x) (coins := coins) (τ := τ₀ + 5 * sP.time) hm hs
        exact ⟨gQ', dQ, 2, by omega, hres, hlow, hm.2.2.2.2.2.2.2.2.1, f, hf0, hf2, hstep⟩
      | inr sP' =>
        rw [hs] at hr
        have ht' : sP'.time = sP.time + 1 := step_time_eq hs
        obtain ⟨gQ', dQ', hm', f1, hf10, hf15, hstep1⟩ :=
          simProg_step_sim hwp1 hwpq h2wp (x := x) (coins := coins) (c_p := c_p) hYbuf hYdisj hPbase hYmem hm rfl hs
        obtain ⟨g₁, d₁, dt', hdt', hres, hlow, hmemo, f2, hf20, hf2e, hstep2⟩ := ih sP' gQ' dQ' hm' hr
        have hjoin : f1 5 = f2 0 := by
          rw [hf15, hf20, ht']; simp only [State.mk.injEq, and_true]; omega
        have hst := stitch_traces hstep1 hstep2 hjoin
        refine ⟨g₁, d₁, 5 + dt', by omega, hres, hlow, hmemo,
          fun i => if i ≤ 5 then f1 i else f2 (i - 5),
          hst.1.trans hf10, ?_, hst.2.2⟩
        rw [hst.2.1, hf2e, ht']; simp only [State.mk.injEq, and_true]; omega
  have hm0 : SimMatch p w_p y base g₀ d₀ (init y.length) g₀ d₀ := by
    refine ⟨hZ, hYL, hM, rfl, rfl, fun _ _ _ _ _ _ => rfl, hPregs, hPmem, fun _ _ => rfl,
      fun r => ?_, fun _ => by simp [init]⟩
    unfold init; dsimp only
    by_cases hr0 : r = 0
    · subst hr0; simp [hylen]
    · simp [hr0]
  obtain ⟨g₁, d₁, dt, hdt, hres, hlow, hmemo, f, hf0, hfe, hstep⟩ := hgo fuel (init y.length) g₀ d₀ hm0 hrun
  refine ⟨g₁, d₁, dt, hdt, ⟨f, ?_, ?_, hstep⟩, hres, hlow, hmemo⟩
  · rw [hf0]; simp [init]
  · rw [hfe]; simp [init]

private def resetPRegsAux : ℕ → Stmt
  | 0 => .skip
  | k + 1 => .seq (resetPRegsAux k) (if k = 0 then copyReg (P_OFF + 0) R_YLEN else setZero (P_OFF + k))

private def resetPRegs (p : Program) : Stmt := resetPRegsAux (regCount p)

private lemma resetPRegsAux_spec {w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {g₀ d₀ : ℕ → ℕ} (hz : g₀ R_ZERO = 0) (hyl : g₀ R_YLEN < 2 ^ w) :
    ∀ k, ∃ g₁, Execs (compile (resetPRegsAux k)) w x coins τ₀ g₀ d₀ g₁ d₀ k ∧
      (∀ r < P_OFF, g₁ r = g₀ r) ∧
      (∀ j < k, g₁ (P_OFF + j) = if j = 0 then g₀ R_YLEN else 0) := by
  intro k
  induction k with
  | zero => exact ⟨g₀, execs_skip w x coins τ₀ g₀ d₀, fun _ _ => rfl, fun _ h => nomatch h⟩
  | succ k ih =>
    obtain ⟨g1, hEx1, hLow1, hSet1⟩ := ih
    by_cases hk0 : k = 0
    · subst hk0
      have hcopy := execs_copyReg (dst := P_OFF + 0) (src := R_YLEN) (w := w) (τ₀ := τ₀ + 0)
        (x := x) (coins := coins) (g := g1) (d := d₀)
        (by rw [hLow1 R_ZERO (by decide)]; exact hz)
        (by rw [hLow1 R_YLEN (by decide)]; exact hyl)
      rw [hLow1 R_YLEN (by decide)] at hcopy
      refine ⟨Function.update g1 (P_OFF + 0) (g₀ R_YLEN), execs_seq hEx1 hcopy,
        fun r hr => by rw [Function.update_of_ne (by omega)]; exact hLow1 r hr,
        fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; simp⟩
    · have hzero := execs_setZero (r := P_OFF + k) (w := w) (τ₀ := τ₀ + k)
        (x := x) (coins := coins) (g := g1) (d := d₀) (by positivity)
      refine ⟨Function.update g1 (P_OFF + k) 0, ?_,
        fun r hr => by rw [Function.update_of_ne (by omega)]; exact hLow1 r hr,
        fun j hj => by
          by_cases hjk : j = k
          · subst hjk; simp [hk0]
          · rw [Function.update_of_ne (by omega)]; exact hSet1 j (by omega)⟩
      change Execs (compile (.seq (resetPRegsAux k) (if k = 0 then copyReg (P_OFF + 0) R_YLEN else setZero (P_OFF + k))))
        w x coins τ₀ g₀ d₀ _ d₀ (k + 1)
      rw [if_neg hk0]
      exact execs_seq hEx1 hzero

private lemma resetPRegs_spec {p : Program} {w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {g₀ d₀ : ℕ → ℕ} (hz : g₀ R_ZERO = 0) (hyl : g₀ R_YLEN < 2 ^ w) :
    ∃ g₁, Execs (compile (resetPRegs p)) w x coins τ₀ g₀ d₀ g₁ d₀ (regCount p) ∧
      (∀ r < P_OFF, g₁ r = g₀ r) ∧
      (∀ k < regCount p, g₁ (P_OFF + k) = (init (g₀ R_YLEN)).reg k) := by
  obtain ⟨g₁, hEx, hLow, hSet⟩ := resetPRegsAux_spec hz hyl (regCount p)
  refine ⟨g₁, hEx, hLow, fun k hk => ?_⟩
  rw [hSet k hk]
  unfold init; dsimp only
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp [hk0]

/-! ## Part 4: Concrete Word-RAM Algorithm, Execution Specs, and Probabilistic Analysis -/

/-! ### 4.1 Parameters, Arithmetic Bounds, and `div`/`mod` Instruction Lemmas -/

private lemma execs_div {dst r₁ r₂ w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ} :
    Execs (compile (.instr (.op .div dst r₁ r₂))) w x coins τ₀ g d
      (Function.update g dst (g r₁ / g r₂)) d 1 := by
  apply execs_instr
  simp [step, Op.eval]

private lemma execs_mod {dst r₁ r₂ w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ} :
    Execs (compile (.instr (.op .mod dst r₁ r₂))) w x coins τ₀ g d
      (Function.update g dst (g r₁ % g r₂)) d 1 := by
  apply execs_instr
  simp [step, Op.eval]

private abbrev D_of (B : ℕ) : ℕ := 2 * B + 40
private def HALF_val (l_x : ℕ) : ℕ := 2 ^ 20 * l_x ^ 5
private def M_val (l_x : ℕ) : ℕ := 2 * HALF_val l_x + 1
private def K_of (p : Program) : ℕ := 2 ^ 40 * (regCount p + 60)

private lemma add_four_le_two_pow_succ {c : ℕ} (hc : 2 ≤ c) : c + 4 ≤ 2 ^ (c + 1) := by
  induction c, hc using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; omega

private lemma clog_y_le {N yLen : ℕ} (hN : 1 ≤ N) (hy : yLen ≤ 3 * N) :
    1 ≤ Nat.clog 2 (yLen + 2) ∧ Nat.clog 2 (yLen + 2) ≤ Nat.clog 2 (N + 2) + 2 := by
  constructor
  · have h : 0 < Nat.clog 2 (yLen + 2) := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by simp; omega)
    omega
  · have hle : yLen + 2 ≤ 2 ^ (Nat.clog 2 (N + 2) + 2) := by
      have h1 : N + 2 ≤ 2 ^ Nat.clog 2 (N + 2) := Nat.le_pow_clog (by omega) (N + 2)
      calc
        yLen + 2 ≤ 3 * N + 2 := by omega
        _ ≤ 4 * (N + 2) := by omega
        _ ≤ 4 * 2 ^ Nat.clog 2 (N + 2) := Nat.mul_le_mul_left 4 h1
        _ = 2 ^ (Nat.clog 2 (N + 2) + 2) := by rw [pow_add]; ring
    exact (Nat.clog_le_iff_le_pow (by omega)).mpr hle

private lemma word_bounds {n N B : ℕ} (hB : 1 ≤ B) (hnN : n < N) :
    2 ≤ Nat.clog 2 (N + 2) ∧ 6 ≤ Nat.clog 2 (N + 2) + 4 ∧
    1 ≤ Nat.clog 2 (n + 1) + 1 ∧ Nat.clog 2 (n + 1) + 1 < Nat.clog 2 (N + 2) + 4 ∧
    N + 2 ≤ 2 ^ Nat.clog 2 (N + 2) ∧
    B < 2 ^ (D_of B * Nat.clog 2 (N + 2)) ∧
    2 ^ (Nat.clog 2 (n + 1) + 1) < 2 ^ (D_of B * Nat.clog 2 (N + 2)) ∧
    M_val (Nat.clog 2 (N + 2) + 4) < 2 ^ (D_of B * Nat.clog 2 (N + 2)) ∧
    (32 * (Nat.clog 2 (n + 1) + 1)) ^ 3 < 2 ^ (D_of B * Nat.clog 2 (N + 2)) ∧
    100 * N + ((32 * (Nat.clog 2 (n + 1) + 1)) ^ 3 * M_val (Nat.clog 2 (N + 2) + 4) + 4) *
      2 ^ (2 * B * Nat.clog 2 (N + 2)) < 2 ^ (D_of B * Nat.clog 2 (N + 2)) := by
  set c_x := Nat.clog 2 (N + 2)
  set l_x := c_x + 4
  set L := Nat.clog 2 (n + 1) + 1
  set w_q := D_of B * c_x
  have hcx2 : 2 ≤ c_x := by
    have h1 : 1 < c_x := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by simp; omega)
    omega
  have hlx6 : 6 ≤ l_x := by omega
  have hL1 : 1 ≤ L := by omega
  have hL_le : L ≤ c_x + 1 := by
    have hmono : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (N + 2) := Nat.clog_mono_right 2 (by omega)
    omega
  have hL_lt : L < l_x := by omega
  have hN_pow : N + 2 ≤ 2 ^ c_x := Nat.le_pow_clog (by omega) (N + 2)
  have hlx_pow : l_x ≤ 2 ^ (c_x + 1) := add_four_le_two_pow_succ hcx2
  have hlx8 : l_x ^ 8 ≤ 2 ^ (8 * c_x + 8) := by
    calc
      l_x ^ 8 ≤ (2 ^ (c_x + 1)) ^ 8 := Nat.pow_le_pow_left hlx_pow 8
      _ = 2 ^ ((c_x + 1) * 8) := (pow_mul 2 (c_x + 1) 8).symm
      _ = 2 ^ (8 * c_x + 8) := by congr 1; omega
  have hNtri_le : (32 * L) ^ 3 ≤ 2 ^ 15 * l_x ^ 3 := by
    calc
      (32 * L) ^ 3 ≤ (32 * l_x) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 (le_of_lt hL_lt)) 3
      _ = 2 ^ 15 * l_x ^ 3 := by ring
  have hM_le : M_val l_x ≤ 2 ^ 22 * l_x ^ 5 := by
    have hpos : 1 ≤ l_x ^ 5 := Nat.one_le_pow _ _ (by omega)
    dsimp only [M_val, HALF_val]
    omega
  have hprod : (32 * L) ^ 3 * M_val l_x + 4 ≤ 2 ^ (8 * c_x + 46) := by
    have h1 : (32 * L) ^ 3 * M_val l_x ≤ 2 ^ (8 * c_x + 45) := by
      calc
        (32 * L) ^ 3 * M_val l_x ≤ (2 ^ 15 * l_x ^ 3) * (2 ^ 22 * l_x ^ 5) :=
          Nat.mul_le_mul hNtri_le hM_le
        _ = 2 ^ 37 * l_x ^ 8 := by ring
        _ ≤ 2 ^ 37 * 2 ^ (8 * c_x + 8) := Nat.mul_le_mul_left _ hlx8
        _ = 2 ^ (8 * c_x + 45) := by rw [← pow_add]; congr 1; omega
    have h4 : 4 ≤ 2 ^ (8 * c_x + 45) := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (8 * c_x + 45) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      (32 * L) ^ 3 * M_val l_x + 4 ≤ 2 ^ (8 * c_x + 45) + 2 ^ (8 * c_x + 45) := Nat.add_le_add h1 h4
      _ = 2 ^ (8 * c_x + 46) := by rw [pow_succ]; ring
  have h100N : 100 * N < 2 ^ (8 * c_x + 46) * 2 ^ (2 * B * c_x) := by
    have h1 : 100 * N < 2 ^ (c_x + 7) := by
      calc
        100 * N < 128 * (N + 2) := by omega
        _ ≤ 128 * 2 ^ c_x := Nat.mul_le_mul_left 128 hN_pow
        _ = 2 ^ (c_x + 7) := by rw [pow_add]; ring
    have h2 : 2 ^ (c_x + 7) ≤ 2 ^ (8 * c_x + 46) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ 2 ^ (2 * B * c_x) := Nat.one_le_pow _ _ (by omega)
    calc
      100 * N < 2 ^ (8 * c_x + 46) := lt_of_lt_of_le h1 h2
      _ = 2 ^ (8 * c_x + 46) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (8 * c_x + 46) * 2 ^ (2 * B * c_x) := Nat.mul_le_mul_left _ h3
  have hbig : 100 * N + ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) < 2 ^ w_q := by
    have hexp : 2 * B * c_x + (8 * c_x + 47) ≤ w_q := by
      have hwq_eq : w_q = 2 * B * c_x + 40 * c_x := by dsimp only [w_q, D_of]; ring
      omega
    have hmul : ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) ≤
        2 ^ (8 * c_x + 46) * 2 ^ (2 * B * c_x) := Nat.mul_le_mul_right _ hprod
    have hsum : 100 * N + ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) <
        2 * (2 ^ (8 * c_x + 46) * 2 ^ (2 * B * c_x)) := by omega
    have hrhs : 2 * (2 ^ (8 * c_x + 46) * 2 ^ (2 * B * c_x)) = 2 ^ (2 * B * c_x + (8 * c_x + 47)) := by
      rw [← pow_add, show 2 * 2 ^ (8 * c_x + 46 + 2 * B * c_x) = 2 ^ (8 * c_x + 46 + 2 * B * c_x + 1) by
        rw [pow_succ]; ring]
      congr 1; omega
    rw [hrhs] at hsum
    exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by omega) hexp)
  have hB_lt : B < 2 ^ w_q := by
    have h1 : B < 2 ^ B := Nat.lt_two_pow_self
    have h2 : B ≤ w_q := by
      calc
        B ≤ 2 * B + 40 := by omega
        _ = (2 * B + 40) * 1 := (Nat.mul_one _).symm
        _ ≤ (2 * B + 40) * c_x := Nat.mul_le_mul_left _ (by omega)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  have h2L_lt : 2 ^ L < 2 ^ w_q := by
    apply Nat.pow_lt_pow_right (by omega)
    have h1 : 40 * c_x ≤ w_q := by
      have : 40 ≤ D_of B := by dsimp only [D_of]; omega
      exact Nat.mul_le_mul_right c_x this
    omega
  have hpos_pow : 1 ≤ 2 ^ (2 * B * c_x) := Nat.one_le_pow _ _ (by omega)
  have hNtri_pos : 1 ≤ (32 * L) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hM_pos : 1 ≤ M_val l_x := by dsimp only [M_val]; omega
  have hM_lt : M_val l_x < 2 ^ w_q := by
    have : M_val l_x ≤ ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) := by
      calc
        M_val l_x = 1 * M_val l_x := (Nat.one_mul _).symm
        _ ≤ (32 * L) ^ 3 * M_val l_x := Nat.mul_le_mul_right _ hNtri_pos
        _ ≤ ((32 * L) ^ 3 * M_val l_x + 4) * 1 := by omega
        _ ≤ ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) := Nat.mul_le_mul_left _ hpos_pow
    omega
  have hNtri_lt : (32 * L) ^ 3 < 2 ^ w_q := by
    have : (32 * L) ^ 3 ≤ ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) := by
      calc
        (32 * L) ^ 3 = (32 * L) ^ 3 * 1 := (Nat.mul_one _).symm
        _ ≤ (32 * L) ^ 3 * M_val l_x := Nat.mul_le_mul_left _ hM_pos
        _ ≤ ((32 * L) ^ 3 * M_val l_x + 4) * 1 := by omega
        _ ≤ ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) := Nat.mul_le_mul_left _ hpos_pow
    omega
  exact ⟨hcx2, hlx6, hL1, hL_lt, hN_pow, hB_lt, h2L_lt, hM_lt, hNtri_lt, hbig⟩

private lemma encode_getD_zero {n : ℕ} (a : Fin n → List (Fin n)) :
    (encode a).getD 0 0 = n := by
  simp [encode]

private lemma encode_eq_val {n : ℕ} (a : Fin n → List (Fin n)) :
    encode a = n :: (List.finRange n).flatMap fun v => (a v).length :: (a v).map Fin.val := by
  unfold encode
  congr 1; apply List.flatMap_congr; intro v _
  congr 1
  change (List.map (fun u : ℕ => u) ((a v).flatMap (fun x : Fin n => [x.val]))) = (a v).map Fin.val
  rw [List.map_id']
  induction a v with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]

private lemma encode_getD_lt {n : ℕ} (a : Fin n → List (Fin n)) (hn : n < (encode a).length)
    (i : ℕ) : (encode a).getD i 0 < (encode a).length := by
  by_cases hi : i < (encode a).length
  · rw [List.getD_eq_getElem _ _ hi]
    set val := (encode a)[i]
    have hmem : val ∈ encode a := List.getElem_mem hi
    rw [encode_eq_val] at hmem
    simp only [List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hmem
    rcases hmem with h0 | ⟨u, h1 | ⟨w, _, hw⟩⟩
    · rw [h0]; exact hn
    · rw [h1]
      have hlen_sub : (a u).length + 1 ≤
          ((List.finRange n).flatMap fun v => (a v).length :: (a v).map Fin.val).length := by
        rw [List.length_flatMap]
        have hmem_map : (a u).length + 1 ∈
            (List.finRange n).map (fun v => ((a v).length :: (a v).map Fin.val).length) := by
          rw [List.mem_map]
          exact ⟨u, List.mem_finRange u, by simp⟩
        exact List.le_sum_of_mem hmem_map
      have hlen_enc : (encode a).length =
          1 + ((List.finRange n).flatMap fun v => (a v).length :: (a v).map Fin.val).length := by
        rw [encode_eq_val]; simp [Nat.add_comm]
      omega
    · rw [← hw]; exact lt_trans w.isLt hn
  · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]; omega

/-! ### 4.2 `BaseRegs`, `stmtClog`, and Phase 0 (`stmtInit`) -/

private def BaseRegs (n N L l_x : ℕ) (g : ℕ → ℕ) : Prop :=
  g R_NWORDS = N ∧ g R_N = n ∧ g R_ONE = 1 ∧ g R_TWO = 2 ∧ g R_ZERO = 0 ∧
  g R_CX = Nat.clog 2 (N + 2) ∧ g R_LX = l_x ∧ g R_L = L ∧
  g R_HALF = HALF_val l_x ∧ g R_M = M_val l_x ∧
  g R_YBUF = 96 * N ∧ g R_32 = 32

private def stmtClog (rDst rPow rVal : ℕ) : Stmt :=
  seqList [
    setZero rDst,
    copyReg rPow R_ONE,
    .whileLt rPow rVal (seqList [.instr (.op .add rPow rPow rPow), incReg rDst])
  ]

private lemma stmtClog_spec {rDst rPow rVal w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {g₀ d₀ : ℕ → ℕ}
    (hne1 : rDst ≠ rPow) (hne2 : rDst ≠ rVal) (hne3 : rPow ≠ rVal)
    (hZ1 : rDst ≠ R_ZERO) (hZ2 : rPow ≠ R_ZERO)
    (hO1 : rDst ≠ R_ONE) (hO2 : rPow ≠ R_ONE)
    (hz : g₀ R_ZERO = 0) (h1 : g₀ R_ONE = 1) (hw : 2 * 2 ^ Nat.clog 2 (g₀ rVal) < 2 ^ w) :
    ∃ g₁,
      Execs (compile (stmtClog rDst rPow rVal)) w x coins τ₀ g₀ d₀ g₁ d₀ (4 * Nat.clog 2 (g₀ rVal) + 4) ∧
      g₁ rDst = Nat.clog 2 (g₀ rVal) ∧
      g₁ rPow = 2 ^ Nat.clog 2 (g₀ rVal) ∧
      (∀ r, r ≠ rDst → r ≠ rPow → g₁ r = g₀ r) := by
  set v := g₀ rVal
  set c := Nat.clog 2 v
  have h1lt : 1 < 2 ^ w := by
    have : 1 ≤ 2 ^ c := Nat.one_le_pow _ _ (by omega)
    omega
  have hEx1 := execs_setZero (r := rDst) (w := w) (τ₀ := τ₀) (x := x) (coins := coins)
    (g := g₀) (d := d₀) (by omega)
  set gA := Function.update g₀ rDst 0
  have hEx2 := execs_copyReg (dst := rPow) (src := R_ONE) (w := w) (τ₀ := τ₀ + 1) (x := x)
    (coins := coins) (g := gA) (d := d₀)
    (by simp [gA, hZ1.symm, hz])
    (by simp [gA, hO1.symm, h1, h1lt])
  rw [show gA R_ONE = 1 by simp [gA, hO1.symm, h1]] at hEx2
  set gB := Function.update gA rPow 1
  have hLoop : ∀ rem τ g,
      g rDst + rem = c → g rPow = 2 ^ g rDst →
      (∀ r, r ≠ rDst → r ≠ rPow → g r = g₀ r) →
      ∃ g₁,
        Execs (compile (.whileLt rPow rVal (seqList [.instr (.op .add rPow rPow rPow), incReg rDst])))
          w x coins τ g d₀ g₁ d₀ (4 * rem + 2) ∧
        g₁ rDst = c ∧ g₁ rPow = 2 ^ c ∧
        (∀ r, r ≠ rDst → r ≠ rPow → g₁ r = g₀ r) := by
    intro rem
    induction rem with
    | zero =>
      intro τ g hsum hpow hoth
      have hk : g rDst = c := by omega
      have hge : g rVal ≤ g rPow := by
        rw [hoth rVal hne2.symm hne3.symm, hpow, hk]
        exact Nat.le_pow_clog (by omega) v
      have hz' : g R_ZERO = 0 := by rw [hoth R_ZERO hZ1.symm hZ2.symm, hz]
      exact ⟨g, execs_whileLt_exit hge hz', hk, by rw [hpow, hk], hoth⟩
    | succ rem ih =>
      intro τ g hsum hpow hoth
      have hklt : g rDst < c := by omega
      have hlt : g rPow < g rVal := by
        rw [hoth rVal hne2.symm hne3.symm, hpow]
        exact (Nat.lt_clog_iff_pow_lt (by omega)).mp hklt
      have h2pow : g rPow + g rPow < 2 ^ w := by
        rw [hpow]
        have : 2 ^ g rDst ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hadd := execs_add (dst := rPow) (r₁ := rPow) (r₂ := rPow) (w := w) (τ₀ := τ + 1)
        (x := x) (coins := coins) (g := g) (d := d₀) h2pow
      set g' := Function.update g rPow (g rPow + g rPow)
      have h1' : g' R_ONE = 1 := by
        rw [show g' R_ONE = g R_ONE by simp [g', hO2.symm], hoth R_ONE hO1.symm hO2.symm, h1]
      have hk1lt : g' rDst + 1 < 2 ^ w := by
        rw [show g' rDst = g rDst by simp [g', hne1]]
        have : g rDst + 1 ≤ 2 ^ c := by
          have := Nat.lt_two_pow_self (n := c)
          omega
        omega
      have hinc := execs_incReg (r := rDst) (w := w) (τ₀ := τ + 1 + 1) (x := x) (coins := coins)
        (g := g') (d := d₀) h1' hk1lt
      set g'' := Function.update g' rDst (g' rDst + 1)
      have hsum'' : g'' rDst + rem = c := by
        simp only [g'', g', Function.update_self, Function.update_of_ne hne1]; omega
      have hpow'' : g'' rPow = 2 ^ g'' rDst := by
        simp only [g'', g', Function.update_of_ne hne1.symm, Function.update_self,
          Function.update_of_ne hne1, hpow, pow_succ]; omega
      have hoth'' : ∀ r, r ≠ rDst → r ≠ rPow → g'' r = g₀ r := fun r hr1 hr2 => by
        simp only [g'', g', Function.update_of_ne hr1, Function.update_of_ne hr2]
        exact hoth r hr1 hr2
      obtain ⟨g₁, hExR, hdst₁, hpow₁, hoth₁⟩ := ih (τ + (1 + 2 + 1)) g'' hsum'' hpow'' hoth''
      have hz'' : g'' R_ZERO = 0 := by rw [hoth'' R_ZERO hZ1.symm hZ2.symm, hz]
      have hExStep := execs_whileLt_step hlt hz'' (execs_seq hadd hinc) hExR
      have htime : 1 + 2 + 1 + (4 * rem + 2) = 4 * (rem + 1) + 2 := by omega
      rw [htime] at hExStep
      exact ⟨g₁, hExStep, hdst₁, hpow₁, hoth₁⟩
  obtain ⟨g₁, hExL, hdst₁, hpow₁, hoth₁⟩ :=
    hLoop c (τ₀ + 2) gB
      (by simp [gB, gA, hne1])
      (by simp [gB, gA, hne1])
      (fun r hr1 hr2 => by simp [gB, gA, hr1, hr2])
  have hExAll := execs_seq hEx1 (execs_seq hEx2 hExL)
  have htime : 1 + (1 + (4 * c + 2)) = 4 * c + 4 := by omega
  rw [htime] at hExAll
  exact ⟨g₁, hExAll, hdst₁, hpow₁, hoth₁⟩

private def stmtInitA : Stmt :=
  seqList [
    setZero R_ZERO,
    .instr (.const R_ONE 1),
    .instr (.const R_TWO 2),
    .instr (.const R_32 32),
    .instr (.input R_N R_ZERO),
    .instr (.const R_S1 96),
    .instr (.op .mul R_YBUF R_NWORDS R_S1),
    .instr (.const R_S1 100),
    .instr (.op .mul R_PBASE R_NWORDS R_S1),
    setZero R_ANS,
    .instr (.op .add R_S1 R_NWORDS R_TWO)
  ]

private def stmtInitB : Stmt :=
  seqList [
    stmtClog R_CX R_S2 R_S1,
    .instr (.const R_S1 4),
    .instr (.op .add R_LX R_CX R_S1),
    .instr (.op .add R_S1 R_N R_ONE),
    stmtClog R_L R_S2 R_S1,
    incReg R_L
  ]

private def stmtInitC : Stmt :=
  seqList [
    copyReg R_S1 R_LX,
    .instr (.op .mul R_S1 R_S1 R_LX),
    .instr (.op .mul R_S1 R_S1 R_LX),
    .instr (.op .mul R_S1 R_S1 R_LX),
    .instr (.op .mul R_S1 R_S1 R_LX),
    .instr (.const R_S2 20),
    .instr (.op .shl R_HALF R_S1 R_S2),
    .instr (.op .add R_M R_HALF R_HALF),
    incReg R_M
  ]

private def stmtInit : Stmt := .seq stmtInitA (.seq stmtInitB stmtInitC)

private abbrev tInit (n N : ℕ) : ℕ :=
  24 + (4 * Nat.clog 2 (N + 2) + 4) + (4 * Nat.clog 2 (n + 1) + 4)

private lemma stmtInit_spec {n B : ℕ} (hB : 1 ≤ B) (a : Fin n → List (Fin n))
    (hnN : n < (encode a).length) (coins : ℕ → Bool) :
    let x := encode a
    let N := x.length
    let c_x := Nat.clog 2 (N + 2)
    let l_x := c_x + 4
    let L := Nat.clog 2 (n + 1) + 1
    let w_q := D_of B * c_x
    ∃ g₁,
      Execs (compile stmtInit) w_q x coins 0 (init N).reg (init N).mem g₁ (fun _ => 0) (tInit n N) ∧
      BaseRegs n N L l_x g₁ ∧ g₁ R_ANS = 0 ∧ g₁ R_PBASE = 100 * N := by
  intro x N c_x l_x L w_q
  have hnN' : n < N := hnN
  obtain ⟨hcx2, hlx6, hL1, hL_lt, hN_pow, _, h2L_lt, hM_lt, _, hbig⟩ := word_bounds (N := N) hB hnN'
  change 2 ≤ c_x at hcx2
  change 6 ≤ l_x at hlx6
  change 1 ≤ L at hL1
  change L < l_x at hL_lt
  change N + 2 ≤ 2 ^ c_x at hN_pow
  change 2 ^ L < 2 ^ w_q at h2L_lt
  change M_val l_x < 2 ^ w_q at hM_lt
  change 100 * N + ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) < 2 ^ w_q at hbig
  have h100N_lt : 100 * N < 2 ^ w_q := by omega
  have h2cx_lt : 2 * 2 ^ c_x < 2 ^ w_q := by
    have h1 : 2 * 2 ^ c_x = 2 ^ (c_x + 1) := by rw [pow_succ]; ring
    have h2 : 40 * c_x ≤ w_q := Nat.mul_le_mul_right c_x (by dsimp only [D_of]; omega)
    rw [h1]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have h2L1_lt : 2 * 2 ^ Nat.clog 2 (n + 1) < 2 ^ w_q := by
    have : 2 * 2 ^ Nat.clog 2 (n + 1) = 2 ^ L := by dsimp only [L]; rw [pow_succ]; ring
    rw [this]; exact h2L_lt
  have hN_lt : N < 2 ^ w_q := by omega
  have hn_lt : n < 2 ^ w_q := by omega
  have hHALF_lt : HALF_val l_x < 2 ^ w_q := by dsimp only [M_val] at hM_lt; omega
  have hlx5_lt : l_x ^ 5 < 2 ^ w_q := by
    have : l_x ^ 5 ≤ 2 ^ 20 * l_x ^ 5 := Nat.le_mul_of_pos_left _ (by positivity)
    exact lt_of_le_of_lt this hHALF_lt
  have hlx4_lt : l_x ^ 4 < 2 ^ w_q :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 5)) hlx5_lt
  have hlx3_lt : l_x ^ 3 < 2 ^ w_q :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 5)) hlx5_lt
  have hlx2_lt : l_x ^ 2 < 2 ^ w_q :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 5)) hlx5_lt
  have hlx_lt : l_x < 2 ^ w_q :=
    lt_of_le_of_lt (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ l_x) (by omega : 1 ≤ 5)) hlx5_lt
  have h200_lt : 200 < 2 ^ w_q := by
    have h1 : 200 < 2 ^ 8 := by decide
    have h2 : 8 ≤ w_q := by
      have : 40 * c_x ≤ w_q := Nat.mul_le_mul_right c_x (by dsimp only [D_of]; omega)
      omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  have hmem0 : (init N).mem = fun _ => 0 := rfl
  rw [hmem0]
  set g0 := (init N).reg
  have hg0_0 : g0 R_NWORDS = N := by simp [g0, init]
  -- Block A: steps 1..11
  have s1 := execs_setZero (r := R_ZERO) (w := w_q) (τ₀ := 0) (x := x) (coins := coins) (g := g0) (d := fun _ => 0) (by omega)
  set g1 := Function.update g0 R_ZERO 0
  have s2 := execs_const (dst := R_ONE) (v := 1) (w := w_q) (τ₀ := 1) (x := x) (coins := coins) (g := g1) (d := fun _ => 0) (by omega)
  set g2 := Function.update g1 R_ONE 1
  have s3 := execs_const (dst := R_TWO) (v := 2) (w := w_q) (τ₀ := 2) (x := x) (coins := coins) (g := g2) (d := fun _ => 0) (by omega)
  set g3 := Function.update g2 R_TWO 2
  have s4 := execs_const (dst := R_32) (v := 32) (w := w_q) (τ₀ := 3) (x := x) (coins := coins) (g := g3) (d := fun _ => 0) (by omega)
  set g4 := Function.update g3 R_32 32
  have hget0 : x.getD (g4 R_ZERO) 0 = n := by
    rw [show g4 R_ZERO = 0 by simp [g4, g3, g2, g1]]; exact encode_getD_zero a
  have s5 := execs_input (dst := R_N) (rAddr := R_ZERO) (w := w_q) (τ₀ := 4) (x := x) (coins := coins) (g := g4) (d := fun _ => 0)
    (by rw [hget0]; exact hn_lt)
  rw [hget0] at s5
  set g5 := Function.update g4 R_N n
  have s6 := execs_const (dst := R_S1) (v := 96) (w := w_q) (τ₀ := 5) (x := x) (coins := coins) (g := g5) (d := fun _ => 0) (by omega)
  set g6 := Function.update g5 R_S1 96
  have hg6_NW : g6 R_NWORDS = N := by simp [g6, g5, g4, g3, g2, g1, hg0_0]
  have s7 := execs_mul (dst := R_YBUF) (r₁ := R_NWORDS) (r₂ := R_S1) (w := w_q) (τ₀ := 6) (x := x) (coins := coins) (g := g6) (d := fun _ => 0)
    (by rw [hg6_NW, show g6 R_S1 = 96 by simp [g6]]; omega)
  rw [show g6 R_NWORDS * g6 R_S1 = 96 * N by rw [hg6_NW, show g6 R_S1 = 96 by simp [g6]]; ring] at s7
  set g7 := Function.update g6 R_YBUF (96 * N)
  have s8 := execs_const (dst := R_S1) (v := 100) (w := w_q) (τ₀ := 7) (x := x) (coins := coins) (g := g7) (d := fun _ => 0) (by omega)
  set g8 := Function.update g7 R_S1 100
  have hg8_NW : g8 R_NWORDS = N := by simp [g8, g7, hg6_NW]
  have s9 := execs_mul (dst := R_PBASE) (r₁ := R_NWORDS) (r₂ := R_S1) (w := w_q) (τ₀ := 8) (x := x) (coins := coins) (g := g8) (d := fun _ => 0)
    (by rw [hg8_NW, show g8 R_S1 = 100 by simp [g8]]; omega)
  rw [show g8 R_NWORDS * g8 R_S1 = 100 * N by rw [hg8_NW, show g8 R_S1 = 100 by simp [g8]]; ring] at s9
  set g9 := Function.update g8 R_PBASE (100 * N)
  have s10 := execs_setZero (r := R_ANS) (w := w_q) (τ₀ := 9) (x := x) (coins := coins) (g := g9) (d := fun _ => 0) (by omega)
  set g10 := Function.update g9 R_ANS 0
  have hg10_NW : g10 R_NWORDS = N := by simp [g10, g9, hg8_NW]
  have hg10_TWO : g10 R_TWO = 2 := by simp [g10, g9, g8, g7, g6, g5, g4, g3]
  have s11 := execs_add (dst := R_S1) (r₁ := R_NWORDS) (r₂ := R_TWO) (w := w_q) (τ₀ := 10) (x := x) (coins := coins) (g := g10) (d := fun _ => 0)
    (by rw [hg10_NW, hg10_TWO]; omega)
  rw [hg10_NW, hg10_TWO] at s11
  set g11 := Function.update g10 R_S1 (N + 2)
  have h11_NW : g11 R_NWORDS = N := by simp [g11, hg10_NW]
  have h11_N : g11 R_N = n := by simp [g11, g10, g9, g8, g7, g6, g5]
  have h11_ONE : g11 R_ONE = 1 := by simp [g11, g10, g9, g8, g7, g6, g5, g4, g3, g2]
  have h11_TWO : g11 R_TWO = 2 := by simp [g11, hg10_TWO]
  have h11_Z : g11 R_ZERO = 0 := by simp [g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1]
  have h11_Y : g11 R_YBUF = 96 * N := by simp [g11, g10, g9, g8, g7]
  have h11_32 : g11 R_32 = 32 := by simp [g11, g10, g9, g8, g7, g6, g5, g4]
  have h11_ANS : g11 R_ANS = 0 := by simp [g11, g10]
  have h11_PB : g11 R_PBASE = 100 * N := by simp [g11, g10, g9]
  -- Block B: stmtClog R_CX + compute R_LX + stmtClog R_L + inc R_L
  obtain ⟨g12, s12, hcx12, _, hoth12⟩ :=
    stmtClog_spec (rDst := R_CX) (rPow := R_S2) (rVal := R_S1) (w := w_q) (τ₀ := 11) (x := x) (coins := coins)
      (g₀ := g11) (d₀ := fun _ => 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h11_Z h11_ONE (by simp only [g11, Function.update_self]; exact h2cx_lt)
  simp only [g11, Function.update_self] at s12 hcx12
  set dt1 := 4 * c_x + 4
  have s13 := execs_const (dst := R_S1) (v := 4) (w := w_q) (τ₀ := 11 + dt1) (x := x) (coins := coins) (g := g12) (d := fun _ => 0) (by omega)
  set g13 := Function.update g12 R_S1 4
  have s14 := execs_add (dst := R_LX) (r₁ := R_CX) (r₂ := R_S1) (w := w_q) (τ₀ := 11 + dt1 + 1) (x := x) (coins := coins) (g := g13) (d := fun _ => 0)
    (by simp [g13, hcx12]; omega)
  rw [show g13 R_CX + g13 R_S1 = l_x by simp [g13, hcx12, l_x, c_x]] at s14
  set g14 := Function.update g13 R_LX l_x
  have h14_N : g14 R_N = n := by simp [g14, g13, hoth12 R_N (by decide) (by decide), h11_N]
  have h14_ONE : g14 R_ONE = 1 := by simp [g14, g13, hoth12 R_ONE (by decide) (by decide), h11_ONE]
  have s15 := execs_add (dst := R_S1) (r₁ := R_N) (r₂ := R_ONE) (w := w_q) (τ₀ := 11 + dt1 + 2) (x := x) (coins := coins) (g := g14) (d := fun _ => 0)
    (by rw [h14_N, h14_ONE]; omega)
  rw [h14_N, h14_ONE] at s15
  set g15 := Function.update g14 R_S1 (n + 1)
  obtain ⟨g16, s16, hL16, _, hoth16⟩ :=
    stmtClog_spec (rDst := R_L) (rPow := R_S2) (rVal := R_S1) (w := w_q) (τ₀ := 11 + dt1 + 3) (x := x) (coins := coins)
      (g₀ := g15) (d₀ := fun _ => 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [g15, g14, g13, hoth12 R_ZERO (by decide) (by decide), h11_Z])
      (by simp [g15, h14_ONE])
      (by simp only [g15, Function.update_self]; exact h2L1_lt)
  simp only [g15, Function.update_self] at s16 hL16
  set dt2 := 4 * Nat.clog 2 (n + 1) + 4
  have h16_ONE : g16 R_ONE = 1 := by rw [hoth16 R_ONE (by decide) (by decide)]; simp [g15, h14_ONE]
  have s17 := execs_incReg (r := R_L) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2) (x := x) (coins := coins) (g := g16) (d := fun _ => 0)
    h16_ONE (by rw [hL16]; have : Nat.clog 2 (n + 1) + 1 = L := rfl; omega)
  rw [show g16 R_L + 1 = L by rw [hL16]] at s17
  set g17 := Function.update g16 R_L L
  -- Milestone 17 register values
  have h17_NW : g17 R_NWORDS = N := by simp [g17, hoth16 R_NWORDS (by decide) (by decide), g15, g14, g13, hoth12 R_NWORDS (by decide) (by decide), h11_NW]
  have h17_N : g17 R_N = n := by simp [g17, hoth16 R_N (by decide) (by decide), g15, h14_N]
  have h17_ONE : g17 R_ONE = 1 := by simp [g17, h16_ONE]
  have h17_TWO : g17 R_TWO = 2 := by simp [g17, hoth16 R_TWO (by decide) (by decide), g15, g14, g13, hoth12 R_TWO (by decide) (by decide), h11_TWO]
  have h17_Z : g17 R_ZERO = 0 := by simp [g17, hoth16 R_ZERO (by decide) (by decide), g15, g14, g13, hoth12 R_ZERO (by decide) (by decide), h11_Z]
  have h17_CX : g17 R_CX = c_x := by simp only [g17, Function.update_of_ne (by decide : R_CX ≠ R_L), hoth16 R_CX (by decide) (by decide), g15, g14, g13, Function.update_of_ne (by decide : R_CX ≠ R_S1), Function.update_of_ne (by decide : R_CX ≠ R_LX), hcx12]; rfl
  have h17_LX : g17 R_LX = l_x := by simp [g17, hoth16 R_LX (by decide) (by decide), g15, g14]
  have h17_L : g17 R_L = L := by simp [g17]
  have h17_Y : g17 R_YBUF = 96 * N := by simp [g17, hoth16 R_YBUF (by decide) (by decide), g15, g14, g13, hoth12 R_YBUF (by decide) (by decide), h11_Y]
  have h17_32 : g17 R_32 = 32 := by simp [g17, hoth16 R_32 (by decide) (by decide), g15, g14, g13, hoth12 R_32 (by decide) (by decide), h11_32]
  have h17_ANS : g17 R_ANS = 0 := by simp [g17, hoth16 R_ANS (by decide) (by decide), g15, g14, g13, hoth12 R_ANS (by decide) (by decide), h11_ANS]
  have h17_PB : g17 R_PBASE = 100 * N := by simp [g17, hoth16 R_PBASE (by decide) (by decide), g15, g14, g13, hoth12 R_PBASE (by decide) (by decide), h11_PB]
  -- Block C: compute R_HALF and R_M
  have s18 := execs_copyReg (dst := R_S1) (src := R_LX) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2 + 1) (x := x) (coins := coins) (g := g17) (d := fun _ => 0)
    h17_Z (by rw [h17_LX]; exact hlx_lt)
  rw [h17_LX] at s18
  set g18 := Function.update g17 R_S1 l_x
  have h18_LX : g18 R_LX = l_x := by simp [g18, h17_LX]
  have s19 := execs_mul (dst := R_S1) (r₁ := R_S1) (r₂ := R_LX) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2 + 2) (x := x) (coins := coins) (g := g18) (d := fun _ => 0)
    (by simp only [g18, Function.update_self, h18_LX]; rw [← pow_two]; exact hlx2_lt)
  rw [show g18 R_S1 * g18 R_LX = l_x ^ 2 by simp only [g18, Function.update_self, h18_LX]; ring] at s19
  set g19 := Function.update g18 R_S1 (l_x ^ 2)
  have s20 := execs_mul (dst := R_S1) (r₁ := R_S1) (r₂ := R_LX) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2 + 3) (x := x) (coins := coins) (g := g19) (d := fun _ => 0)
    (by simp only [g19, Function.update_self, Function.update_of_ne (by decide : R_LX ≠ R_S1), h18_LX]; rw [show l_x ^ 2 * l_x = l_x ^ 3 by ring]; exact hlx3_lt)
  rw [show g19 R_S1 * g19 R_LX = l_x ^ 3 by simp only [g19, Function.update_self, Function.update_of_ne (by decide : R_LX ≠ R_S1), h18_LX]; ring] at s20
  set g20 := Function.update g19 R_S1 (l_x ^ 3)
  have s21 := execs_mul (dst := R_S1) (r₁ := R_S1) (r₂ := R_LX) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2 + 4) (x := x) (coins := coins) (g := g20) (d := fun _ => 0)
    (by simp only [g20, g19, Function.update_self, Function.update_of_ne (by decide : R_LX ≠ R_S1), h18_LX]; rw [show l_x ^ 3 * l_x = l_x ^ 4 by ring]; exact hlx4_lt)
  rw [show g20 R_S1 * g20 R_LX = l_x ^ 4 by simp only [g20, g19, Function.update_self, Function.update_of_ne (by decide : R_LX ≠ R_S1), h18_LX]; ring] at s21
  set g21 := Function.update g20 R_S1 (l_x ^ 4)
  have s22 := execs_mul (dst := R_S1) (r₁ := R_S1) (r₂ := R_LX) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2 + 5) (x := x) (coins := coins) (g := g21) (d := fun _ => 0)
    (by simp only [g21, g20, g19, Function.update_self, Function.update_of_ne (by decide : R_LX ≠ R_S1), h18_LX]; rw [show l_x ^ 4 * l_x = l_x ^ 5 by ring]; exact hlx5_lt)
  rw [show g21 R_S1 * g21 R_LX = l_x ^ 5 by simp only [g21, g20, g19, Function.update_self, Function.update_of_ne (by decide : R_LX ≠ R_S1), h18_LX]; ring] at s22
  set g22 := Function.update g21 R_S1 (l_x ^ 5)
  have s23 := execs_const (dst := R_S2) (v := 20) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2 + 6) (x := x) (coins := coins) (g := g22) (d := fun _ => 0) (by omega)
  set g23 := Function.update g22 R_S2 20
  have hshl_eq : l_x ^ 5 <<< 20 = HALF_val l_x := by
    rw [Nat.shiftLeft_eq]; dsimp only [HALF_val]; ring
  have s24 := execs_shl (dst := R_HALF) (r₁ := R_S1) (r₂ := R_S2) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2 + 7) (x := x) (coins := coins) (g := g23) (d := fun _ => 0)
    (by simp [g23, g22, hshl_eq, hHALF_lt])
  rw [show g23 R_S1 <<< g23 R_S2 = HALF_val l_x by simp [g23, g22, hshl_eq]] at s24
  set g24 := Function.update g23 R_HALF (HALF_val l_x)
  have s25 := execs_add (dst := R_M) (r₁ := R_HALF) (r₂ := R_HALF) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2 + 8) (x := x) (coins := coins) (g := g24) (d := fun _ => 0)
    (by simp [g24]; dsimp only [M_val] at hM_lt; omega)
  rw [show g24 R_HALF + g24 R_HALF = 2 * HALF_val l_x by simp [g24]; ring] at s25
  set g25 := Function.update g24 R_M (2 * HALF_val l_x)
  have h25_eq : ∀ r, r ≠ R_M → r ≠ R_HALF → r ≠ R_S2 → r ≠ R_S1 → g25 r = g17 r := fun r h1 h2 h3 h4 => by
    simp [g25, g24, g23, g22, g21, g20, g19, g18, h1, h2, h3, h4]
  have s26 := execs_incReg (r := R_M) (w := w_q) (τ₀ := 11 + dt1 + 3 + dt2 + 9) (x := x) (coins := coins) (g := g25) (d := fun _ => 0)
    (by rw [h25_eq R_ONE (by decide) (by decide) (by decide) (by decide), h17_ONE])
    (by simp [g25]; dsimp only [M_val] at hM_lt; omega)
  rw [show g25 R_M + 1 = M_val l_x by simp [g25, M_val]] at s26
  set g26 := Function.update g25 R_M (M_val l_x)
  have h26_eq : ∀ r, r ≠ R_M → r ≠ R_HALF → r ≠ R_S2 → r ≠ R_S1 → g26 r = g17 r := fun r h1 h2 h3 h4 => by
    rw [show g26 r = g25 r from Function.update_of_ne h1 _ _]; exact h25_eq r h1 h2 h3 h4
  have eA : Execs (compile stmtInitA) w_q x coins 0 g0 (fun _ => 0) g11 (fun _ => 0) 11 := by
    unfold stmtInitA seqList
    exact execs_seq s1 (execs_seq s2 (execs_seq s3 (execs_seq s4 (execs_seq s5 (execs_seq s6
      (execs_seq s7 (execs_seq s8 (execs_seq s9 (execs_seq s10 s11)))))))))
  have eB : Execs (compile stmtInitB) w_q x coins 11 g11 (fun _ => 0) g17 (fun _ => 0) (dt1 + (1 + (1 + (1 + (dt2 + 1))))) := by
    unfold stmtInitB seqList
    exact execs_seq s12 (execs_seq s13 (execs_seq s14 (execs_seq s15 (execs_seq s16 s17))))
  have eC : Execs (compile stmtInitC) w_q x coins (11 + (dt1 + (1 + (1 + (1 + (dt2 + 1)))))) g17 (fun _ => 0) g26 (fun _ => 0) 9 := by
    have hτC : 11 + (dt1 + (1 + (1 + (1 + (dt2 + 1))))) = 11 + dt1 + 3 + dt2 + 1 := by omega
    rw [hτC]
    unfold stmtInitC seqList
    exact execs_seq s18 (execs_seq s19 (execs_seq s20 (execs_seq s21 (execs_seq s22
      (execs_seq s23 (execs_seq s24 (execs_seq s25 s26)))))))
  have htime : 11 + ((dt1 + (1 + (1 + (1 + (dt2 + 1))))) + 9) = tInit n N := by
    dsimp only [tInit, dt1, dt2]; omega
  have hEx : Execs (compile stmtInit) w_q x coins 0 g0 (fun _ => 0) g26 (fun _ => 0) (tInit n N) := by
    rw [← htime]; unfold stmtInit; exact execs_seq eA (execs_seq eB eC)
  refine ⟨g26, hEx, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_NW]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_N]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_ONE]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_TWO]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_Z]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_CX]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_LX]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_L]
  · simp [g26, g25, g24]
  · simp [g26]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_Y]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_32]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_ANS]
  · rw [h26_eq _ (by decide) (by decide) (by decide) (by decide), h17_PB]

/-! ### 4.3 Phase 1 (`stmtSampleR`): Deterministic-Time Sampling of `z : R × R × R` -/

private abbrev RType (n L : ℕ) := Fin 32 → Fin n → Fin (2 ^ L)

private def bitsToNat : ∀ L, (Fin L → Bool) → ℕ
  | 0, _ => 0
  | L + 1, f => 2 * bitsToNat L (fun i => f ⟨i.val, by omega⟩) + (f ⟨L, by omega⟩).toNat

private lemma bitsToNat_lt : ∀ L (f : Fin L → Bool), bitsToNat L f < 2 ^ L
  | 0, _ => by simp [bitsToNat]
  | L + 1, f => by
    have ih := bitsToNat_lt L (fun i => f ⟨i.val, by omega⟩)
    have hb : (f ⟨L, by omega⟩).toNat ≤ 1 := by cases f ⟨L, by omega⟩ <;> decide
    simp only [bitsToNat, pow_succ]
    omega

private lemma bitsToNat_inj : ∀ L, Function.Injective (bitsToNat L)
  | 0 => fun f g _ => by funext i; exact Fin.elim0 i
  | L + 1 => fun f g h => by
    simp only [bitsToNat] at h
    have hf : (f ⟨L, by omega⟩).toNat ≤ 1 := by cases f ⟨L, by omega⟩ <;> decide
    have hg : (g ⟨L, by omega⟩).toNat ≤ 1 := by cases g ⟨L, by omega⟩ <;> decide
    have hhi : bitsToNat L (fun i => f ⟨i.val, by omega⟩) =
        bitsToNat L (fun i => g ⟨i.val, by omega⟩) := by omega
    have hlo : (f ⟨L, by omega⟩).toNat = (g ⟨L, by omega⟩).toNat := by omega
    have hpre := bitsToNat_inj L hhi
    funext i
    by_cases hi : i.val < L
    · exact congrFun hpre ⟨i.val, hi⟩
    · have hi' := i.isLt
      have hieq : i = ⟨L, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hieq]
      cases h1 : f ⟨L, by omega⟩ <;> cases h2 : g ⟨L, by omega⟩ <;> simp_all

private noncomputable def bitsToNatEquiv (L : ℕ) : (Fin L → Bool) ≃ Fin (2 ^ L) :=
  Equiv.ofBijective (fun f => ⟨bitsToNat L f, bitsToNat_lt L f⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => bitsToNat_inj L (congrArg Fin.val h), by simp⟩)

private def decodeZ (n L : ℕ) (bits : Fin (96 * n * L) → Bool) :
    RType n L × RType n L × RType n L :=
  let entry (idx : ℕ) (hidx : idx < 96 * n) : Fin (2 ^ L) :=
    ⟨bitsToNat L (fun bit => bits ⟨idx * L + bit.val, by
        calc
          idx * L + bit.val < idx * L + L := by omega
          _ = (idx + 1) * L := by ring
          _ ≤ (96 * n) * L := Nat.mul_le_mul_right L (by omega)⟩),
     bitsToNat_lt L _⟩
  (fun c u => entry (c.val * n + u.val) (by
      have hc := c.isLt; have hu := u.isLt
      calc
        c.val * n + u.val < c.val * n + n := by omega
        _ = (c.val + 1) * n := by ring
        _ ≤ 96 * n := Nat.mul_le_mul_right n (by omega)),
   fun c u => entry ((32 + c.val) * n + u.val) (by
      have hc := c.isLt; have hu := u.isLt
      calc
        (32 + c.val) * n + u.val < (32 + c.val) * n + n := by omega
        _ = (32 + c.val + 1) * n := by ring
        _ ≤ 96 * n := Nat.mul_le_mul_right n (by omega)),
   fun c u => entry ((64 + c.val) * n + u.val) (by
      have hc := c.isLt; have hu := u.isLt
      calc
        (64 + c.val) * n + u.val < (64 + c.val) * n + n := by omega
        _ = (64 + c.val + 1) * n := by ring
        _ ≤ 96 * n := Nat.mul_le_mul_right n (by omega)))

private lemma decodeZ_bijective (n L : ℕ) (hL : 1 ≤ L) :
    Function.Bijective (decodeZ n L) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro b₁ b₂ h
    funext k
    have hLpos : 0 < L := by omega
    have hn0 : n ≠ 0 := by intro hn; subst hn; exact absurd k.isLt (by simp)
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
    set idx := k.val / L
    set bit := k.val % L
    have hidx_lt : idx < 96 * n := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using k.isLt)
    have hbit_lt : bit < L := Nat.mod_lt _ hLpos
    have hk_eq : k = ⟨idx * L + bit, by
        calc
          idx * L + bit < idx * L + L := by omega
          _ = (idx + 1) * L := by ring
          _ ≤ (96 * n) * L := Nat.mul_le_mul_right L (by omega)⟩ := by
      ext; exact (Nat.div_add_mod' k.val L).symm
    have hcol_lt : idx / n < 96 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hidx_lt)
    have hu_lt : idx % n < n := Nat.mod_lt _ hnPos
    have hidx_decomp : (idx / n) * n + idx % n = idx := Nat.div_add_mod' idx n
    set u : Fin n := ⟨idx % n, hu_lt⟩
    have hbits_eq : bitsToNat L (fun b : Fin L => b₁ ⟨idx * L + b.val, by
        calc idx * L + b.val < idx * L + L := by omega
          _ = (idx + 1) * L := by ring
          _ ≤ (96 * n) * L := Nat.mul_le_mul_right L (by omega)⟩) =
      bitsToNat L (fun b : Fin L => b₂ ⟨idx * L + b.val, by
        calc idx * L + b.val < idx * L + L := by omega
          _ = (idx + 1) * L := by ring
          _ ≤ (96 * n) * L := Nat.mul_le_mul_right L (by omega)⟩) := by
      by_cases h1 : idx / n < 32
      · have hval := congrArg (fun z : RType n L × RType n L × RType n L => (z.1 ⟨idx / n, h1⟩ u).val) h
        simpa only [decodeZ, u, hidx_decomp] using hval
      · by_cases h2 : idx / n < 64
        · have hval := congrArg (fun z : RType n L × RType n L × RType n L => (z.2.1 ⟨idx / n - 32, by omega⟩ u).val) h
          have hd : (32 + (idx / n - 32)) * n + idx % n = idx := by rw [Nat.add_sub_cancel' (by omega)]; exact hidx_decomp
          simpa only [decodeZ, u, hd] using hval
        · have hval := congrArg (fun z : RType n L × RType n L × RType n L => (z.2.2 ⟨idx / n - 64, by omega⟩ u).val) h
          have hd : (64 + (idx / n - 64)) * n + idx % n = idx := by rw [Nat.add_sub_cancel' (by omega)]; exact hidx_decomp
          simpa only [decodeZ, u, hd] using hval
    have hfun := bitsToNat_inj L hbits_eq
    have hpt := congrFun hfun ⟨bit, hbit_lt⟩
    rw [hk_eq]
    exact hpt
  · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod, RType]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring

private abbrev tSample (n L : ℕ) : ℕ := 3 + 96 * n * (6 * L + 8) + 2

private abbrev sampleCoinIdx (L idx bit : ℕ) : ℕ := 3 + idx * (6 * L + 8) + 4 + 6 * bit

private def sampleCoinEmb (n L : ℕ) (hL : 1 ≤ L) : Fin (96 * n * L) ↪ Fin (tSample n L) where
  toFun k := ⟨sampleCoinIdx L (k.val / L) (k.val % L), by
    have hLpos : 0 < L := by omega
    have hq : k.val / L < 96 * n := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using k.isLt)
    have hr : k.val % L < L := Nat.mod_lt _ hLpos
    dsimp only [sampleCoinIdx, tSample]
    have h1 : 4 + 6 * (k.val % L) < 6 * L + 8 := by omega
    have h2 : (k.val / L + 1) * (6 * L + 8) ≤ 96 * n * (6 * L + 8) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (k.val / L) * (6 * L + 8) + (6 * L + 8) = (k.val / L + 1) * (6 * L + 8) := by ring
    omega⟩
  inj' k₁ k₂ h := by
    have hv := congrArg Fin.val h
    dsimp only [sampleCoinIdx] at hv
    have hLpos : 0 < L := by omega
    have hr1 : k₁.val % L < L := Nat.mod_lt _ hLpos
    have hr2 : k₂.val % L < L := Nat.mod_lt _ hLpos
    have hqeq : k₁.val / L = k₂.val / L := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁.val / L + 1) * (6 * L + 8) ≤ (k₂.val / L) * (6 * L + 8) :=
          Nat.mul_le_mul_right _ (by omega)
        have hstep : (k₁.val / L) * (6 * L + 8) + (6 * L + 8) = (k₁.val / L + 1) * (6 * L + 8) := by ring
        omega
      · have hle : (k₂.val / L + 1) * (6 * L + 8) ≤ (k₁.val / L) * (6 * L + 8) :=
          Nat.mul_le_mul_right _ (by omega)
        have hstep : (k₂.val / L) * (6 * L + 8) + (6 * L + 8) = (k₂.val / L + 1) * (6 * L + 8) := by ring
        omega
    have hreq : k₁.val % L = k₂.val % L := by
      rw [hqeq] at hv; omega
    ext
    calc
      k₁.val = L * (k₁.val / L) + k₁.val % L := (Nat.div_add_mod k₁.val L).symm
      _ = L * (k₂.val / L) + k₂.val % L := by rw [hqeq, hreq]
      _ = k₂.val := Nat.div_add_mod k₂.val L

private def stmtSampleInner : Stmt :=
  .whileLt R_S3 R_L (seqList [
    .instr (.random R_S5),
    .instr (.op .add R_S4 R_S4 R_S4),
    .instr (.op .add R_S4 R_S4 R_S5),
    incReg R_S3
  ])

private def stmtSampleR : Stmt :=
  seqList [
    .instr (.const R_S2 96),
    .instr (.op .mul R_S2 R_S2 R_N),
    setZero R_S1,
    .whileLt R_S1 R_S2 (seqList [
      setZero R_S4,
      setZero R_S3,
      stmtSampleInner,
      .instr (.store R_S1 R_S4),
      incReg R_S1
    ])
  ]

private lemma stmtSampleInner_spec {w τ₀ L : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {g₀ d₀ : ℕ → ℕ} (hZ : g₀ R_ZERO = 0) (h1 : g₀ R_ONE = 1) (hL : g₀ R_L = L)
    (hS3 : g₀ R_S3 = 0) (hS4 : g₀ R_S4 = 0) (h2L : 2 ^ L < 2 ^ w) :
    ∃ g₁,
      Execs (compile stmtSampleInner) w x coins τ₀ g₀ d₀ g₁ d₀ (6 * L + 2) ∧
      g₁ R_S4 = bitsToNat L (fun bit => coins (τ₀ + 1 + 6 * bit.val)) ∧
      (∀ r, r ≠ R_S3 → r ≠ R_S4 → r ≠ R_S5 → g₁ r = g₀ r) := by
  have hgo : ∀ rem k g,
      k + rem = L → g R_S3 = k →
      g R_S4 = bitsToNat k (fun bit => coins (τ₀ + 1 + 6 * bit.val)) →
      (∀ r, r ≠ R_S3 → r ≠ R_S4 → r ≠ R_S5 → g r = g₀ r) →
      ∃ g₁,
        Execs (compile stmtSampleInner) w x coins (τ₀ + 6 * k) g d₀ g₁ d₀ (6 * rem + 2) ∧
        g₁ R_S4 = bitsToNat L (fun bit => coins (τ₀ + 1 + 6 * bit.val)) ∧
        (∀ r, r ≠ R_S3 → r ≠ R_S4 → r ≠ R_S5 → g₁ r = g₀ r) := by
    intro rem
    induction rem with
    | zero =>
      intro k g hkr h3 h4 hoth
      have hkL : k = L := by omega
      subst hkL
      have hge : g R_L ≤ g R_S3 := by
        rw [hoth R_L (by decide) (by decide) (by decide), hL, h3]
      have hz' : g R_ZERO = 0 := by rw [hoth R_ZERO (by decide) (by decide) (by decide), hZ]
      exact ⟨g, execs_whileLt_exit hge hz', h4, hoth⟩
    | succ rem ih =>
      intro k g hkr h3 h4 hoth
      have hlt : g R_S3 < g R_L := by
        rw [hoth R_L (by decide) (by decide) (by decide), hL, h3]; omega
      set τ := τ₀ + 6 * k
      have s1 := execs_random (dst := R_S5) (w := w) (τ₀ := τ + 1) (x := x) (coins := coins) (g := g) (d := d₀)
      set g1 := Function.update g R_S5 (coins (τ + 1)).toNat
      have hg1_4 : g1 R_S4 = g R_S4 := by simp [g1]
      have hval_lt : g R_S4 < 2 ^ k := by rw [h4]; exact bitsToNat_lt k _
      have h2k_le : 2 ^ (k + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      have h2val_lt : g1 R_S4 + g1 R_S4 < 2 ^ w := by rw [hg1_4]; rw [pow_succ] at h2k_le; omega
      have s2 := execs_add (dst := R_S4) (r₁ := R_S4) (r₂ := R_S4) (w := w) (τ₀ := τ + 2) (x := x)
        (coins := coins) (g := g1) (d := d₀) h2val_lt
      set g2 := Function.update g1 R_S4 (g1 R_S4 + g1 R_S4)
      have hb_le : (coins (τ + 1)).toNat ≤ 1 := by cases coins (τ + 1) <;> decide
      have hadd_lt : g2 R_S4 + g2 R_S5 < 2 ^ w := by
        simp only [g2, g1, Function.update_self, Function.update_of_ne (by decide : R_S5 ≠ R_S4), hg1_4]
        rw [pow_succ] at h2k_le; omega
      have s3 := execs_add (dst := R_S4) (r₁ := R_S4) (r₂ := R_S5) (w := w) (τ₀ := τ + 3) (x := x)
        (coins := coins) (g := g2) (d := d₀) hadd_lt
      set g3 := Function.update g2 R_S4 (g2 R_S4 + g2 R_S5)
      have hg3_1 : g3 R_ONE = 1 := by
        simp only [g3, g2, g1, Function.update_of_ne (by decide : R_ONE ≠ R_S4),
          Function.update_of_ne (by decide : R_ONE ≠ R_S5)]
        rw [hoth R_ONE (by decide) (by decide) (by decide), h1]
      have hg3_3 : g3 R_S3 = k := by
        simp only [g3, g2, g1, Function.update_of_ne (by decide : R_S3 ≠ R_S4),
          Function.update_of_ne (by decide : R_S3 ≠ R_S5), h3]
      have hk1_lt : g3 R_S3 + 1 < 2 ^ w := by
        rw [hg3_3]
        have : k + 1 ≤ 2 ^ (k + 1) := le_of_lt Nat.lt_two_pow_self
        omega
      have s4 := execs_incReg (r := R_S3) (w := w) (τ₀ := τ + 4) (x := x) (coins := coins)
        (g := g3) (d := d₀) hg3_1 hk1_lt
      set g4 := Function.update g3 R_S3 (g3 R_S3 + 1)
      have hbody : Execs (compile (seqList [.instr (.random R_S5), .instr (.op .add R_S4 R_S4 R_S4),
          .instr (.op .add R_S4 R_S4 R_S5), incReg R_S3])) w x coins (τ + 1) g d₀ g4 d₀ 4 :=
        execs_seq s1 (execs_seq s2 (execs_seq s3 s4))
      have hg4_4 : g4 R_S4 = bitsToNat (k + 1) (fun bit => coins (τ₀ + 1 + 6 * bit.val)) := by
        simp only [g4, g3, g2, g1, Function.update_of_ne (by decide : R_S4 ≠ R_S3),
          Function.update_self, Function.update_of_ne (by decide : R_S5 ≠ R_S4),
          Function.update_of_ne (by decide : R_S4 ≠ R_S5), bitsToNat, h4, τ]
        have hτ : τ₀ + 6 * k + 1 = τ₀ + 1 + 6 * k := by omega
        rw [hτ]; ring
      have hg4_oth : ∀ r, r ≠ R_S3 → r ≠ R_S4 → r ≠ R_S5 → g4 r = g₀ r := fun r h1' h2' h3' => by
        simp only [g4, g3, g2, g1, Function.update_of_ne h1', Function.update_of_ne h2',
          Function.update_of_ne h3']
        exact hoth r h1' h2' h3'
      have hτnext : τ + (1 + 4 + 1) = τ₀ + 6 * (k + 1) := by dsimp only [τ]; omega
      obtain ⟨g₁, hExR, hres, hoth₁⟩ := ih (k + 1) g4 (by omega)
        (by simp [g4, hg3_3]) hg4_4 hg4_oth
      rw [← hτnext] at hExR
      have hz4 : g4 R_ZERO = 0 := by rw [hg4_oth R_ZERO (by decide) (by decide) (by decide), hZ]
      have hExStep := execs_whileLt_step hlt hz4 hbody hExR
      have htime : 1 + 4 + 1 + (6 * rem + 2) = 6 * (rem + 1) + 2 := by omega
      rw [htime] at hExStep
      exact ⟨g₁, hExStep, hres, hoth₁⟩
  simpa [bitsToNat] using hgo L 0 g₀ (by omega) hS3 (by simp [bitsToNat, hS4]) (fun _ _ _ _ => rfl)

private lemma stmtSampleR_spec {n N L l_x w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool}
    {g₀ d₀ : ℕ → ℕ}
    (hBase : BaseRegs n N L l_x g₀) (hnN : n < N) (hL1 : 1 ≤ L)
    (h96N : 96 * N < 2 ^ w) (h2L : 2 ^ L < 2 ^ w) :
    let bits : Fin (96 * n * L) → Bool := fun k => coins (τ₀ + (sampleCoinEmb n L hL1 k).val)
    let z := decodeZ n L bits
    ∃ g₁ d₁,
      Execs (compile stmtSampleR) w x coins τ₀ g₀ d₀ g₁ d₁ (tSample n L) ∧
      (∀ r, r ≠ R_S1 → r ≠ R_S2 → r ≠ R_S3 → r ≠ R_S4 → r ≠ R_S5 → g₁ r = g₀ r) ∧
      (∀ (c : Fin 32) (u : Fin n),
        d₁ (c.val * n + u.val) = (z.1 c u).val ∧
        d₁ ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
        d₁ ((64 + c.val) * n + u.val) = (z.2.2 c u).val) ∧
      (∀ addr, 96 * n ≤ addr → d₁ addr = d₀ addr) := by
  intro bits z
  rcases hBase with ⟨_, hN, h1, _, hZ, _, _, hL, _, _, _, _⟩
  have h96_lt : 96 < 2 ^ w := by omega
  have h96n_lt : 96 * n < 2 ^ w := by omega
  have s1 := execs_const (dst := R_S2) (v := 96) (w := w) (τ₀ := τ₀) (x := x) (coins := coins)
    (g := g₀) (d := d₀) h96_lt
  set g1 := Function.update g₀ R_S2 96
  have s2 := execs_mul (dst := R_S2) (r₁ := R_S2) (r₂ := R_N) (w := w) (τ₀ := τ₀ + 1) (x := x)
    (coins := coins) (g := g1) (d := d₀) (by simp [g1, hN, h96n_lt])
  rw [show g1 R_S2 * g1 R_N = 96 * n by simp [g1, hN]] at s2
  set g2 := Function.update g1 R_S2 (96 * n)
  have s3 := execs_setZero (r := R_S1) (w := w) (τ₀ := τ₀ + 2) (x := x) (coins := coins)
    (g := g2) (d := d₀) (by omega)
  set g3 := Function.update g2 R_S1 0
  have hgo : ∀ rem idx g d,
      idx + rem = 96 * n → g R_S1 = idx → g R_S2 = 96 * n →
      (∀ r, r ≠ R_S1 → r ≠ R_S2 → r ≠ R_S3 → r ≠ R_S4 → r ≠ R_S5 → g r = g₀ r) →
      (∀ j, (hj : j < idx) →
        d j = bitsToNat L (fun bit => coins (τ₀ + sampleCoinIdx L j bit.val))) →
      (∀ addr, idx ≤ addr → d addr = d₀ addr) →
      ∃ g₁ d₁,
        Execs (compile (.whileLt R_S1 R_S2 (seqList [
          setZero R_S4, setZero R_S3, stmtSampleInner,
          .instr (.store R_S1 R_S4), incReg R_S1])))
          w x coins (τ₀ + 3 + idx * (6 * L + 8)) g d g₁ d₁ (rem * (6 * L + 8) + 2) ∧
        (∀ r, r ≠ R_S1 → r ≠ R_S2 → r ≠ R_S3 → r ≠ R_S4 → r ≠ R_S5 → g₁ r = g₀ r) ∧
        (∀ j, (hj : j < 96 * n) →
          d₁ j = bitsToNat L (fun bit => coins (τ₀ + sampleCoinIdx L j bit.val))) ∧
        (∀ addr, 96 * n ≤ addr → d₁ addr = d₀ addr) := by
    intro rem
    induction rem with
    | zero =>
      intro idx g d hir h1' h2' hoth hmem hhi
      have hidx : idx = 96 * n := by omega
      subst hidx
      have hge : g R_S2 ≤ g R_S1 := by omega
      have hz' : g R_ZERO = 0 := by rw [hoth R_ZERO (by decide) (by decide) (by decide) (by decide) (by decide), hZ]
      exact ⟨g, d, by simpa using execs_whileLt_exit hge hz', hoth, hmem, hhi⟩
    | succ rem ih =>
      intro idx g d hir h1' h2' hoth hmem hhi
      have hlt : g R_S1 < g R_S2 := by omega
      set τ := τ₀ + 3 + idx * (6 * L + 8)
      have b1 := execs_setZero (r := R_S4) (w := w) (τ₀ := τ + 1) (x := x) (coins := coins)
        (g := g) (d := d) (by omega)
      set ga := Function.update g R_S4 0
      have b2 := execs_setZero (r := R_S3) (w := w) (τ₀ := τ + 2) (x := x) (coins := coins)
        (g := ga) (d := d) (by omega)
      set gb := Function.update ga R_S3 0
      have hgb_Z : gb R_ZERO = 0 := by
        simp only [gb, ga, Function.update_of_ne (by decide : R_ZERO ≠ R_S3),
          Function.update_of_ne (by decide : R_ZERO ≠ R_S4)]
        rw [hoth R_ZERO (by decide) (by decide) (by decide) (by decide) (by decide), hZ]
      have hgb_1 : gb R_ONE = 1 := by
        simp only [gb, ga, Function.update_of_ne (by decide : R_ONE ≠ R_S3),
          Function.update_of_ne (by decide : R_ONE ≠ R_S4)]
        rw [hoth R_ONE (by decide) (by decide) (by decide) (by decide) (by decide), h1]
      have hgb_L : gb R_L = L := by
        simp only [gb, ga, Function.update_of_ne (by decide : R_L ≠ R_S3),
          Function.update_of_ne (by decide : R_L ≠ R_S4)]
        rw [hoth R_L (by decide) (by decide) (by decide) (by decide) (by decide), hL]
      obtain ⟨gc, b3, hgc_4, hgc_oth⟩ :=
        stmtSampleInner_spec (w := w) (τ₀ := τ + 3) (L := L) (x := x) (coins := coins)
          (g₀ := gb) (d₀ := d) hgb_Z hgb_1 hgb_L (by simp [gb]) (by simp [gb, ga]) h2L
      have b4 := execs_store (rAddr := R_S1) (rVal := R_S4) (w := w) (τ₀ := τ + 3 + (6 * L + 2))
        (x := x) (coins := coins) (g := gc) (d := d)
      have hgc_1 : gc R_S1 = idx := by
        rw [hgc_oth R_S1 (by decide) (by decide) (by decide)]
        simp [gb, ga, h1']
      have hgc_2 : gc R_S2 = 96 * n := by
        rw [hgc_oth R_S2 (by decide) (by decide) (by decide)]
        simp [gb, ga, h2']
      have hgc_ONE : gc R_ONE = 1 := by
        rw [hgc_oth R_ONE (by decide) (by decide) (by decide), hgb_1]
      set d' := Function.update d (gc R_S1) (gc R_S4)
      have b5 := execs_incReg (r := R_S1) (w := w) (τ₀ := τ + 3 + (6 * L + 2) + 1)
        (x := x) (coins := coins) (g := gc) (d := d') hgc_ONE (by rw [hgc_1]; omega)
      set gd := Function.update gc R_S1 (gc R_S1 + 1)
      have hbody_time : 1 + (1 + ((6 * L + 2) + (1 + 1))) = 6 * L + 6 := by omega
      have hbody := execs_seq b1 (execs_seq b2 (execs_seq b3 (execs_seq b4 b5)))
      rw [hbody_time] at hbody
      have hgd_oth : ∀ r, r ≠ R_S1 → r ≠ R_S2 → r ≠ R_S3 → r ≠ R_S4 → r ≠ R_S5 → gd r = g₀ r :=
        fun r r1 r2 r3 r4 r5 => by
          rw [show gd r = gc r from Function.update_of_ne r1 _ _, hgc_oth r r3 r4 r5]
          simp only [gb, ga, Function.update_of_ne r3, Function.update_of_ne r4]
          exact hoth r r1 r2 r3 r4 r5
      have hd'_mem : ∀ j, j < idx + 1 →
          d' j = bitsToNat L (fun bit => coins (τ₀ + sampleCoinIdx L j bit.val)) := by
        intro j hj
        by_cases hji : j = idx
        · subst hji
          simp only [d', hgc_1, Function.update_self, hgc_4]
          congr 1; funext bit
          dsimp only [τ, sampleCoinIdx]
          congr 1; omega
        · simp only [d', hgc_1, Function.update_of_ne hji]
          exact hmem j (by omega)
      have hd'_hi : ∀ addr, idx + 1 ≤ addr → d' addr = d₀ addr := fun addr ha => by
        simp only [d', hgc_1, Function.update_of_ne (show addr ≠ idx by omega)]
        exact hhi addr (by omega)
      have hτnext : τ + (1 + (6 * L + 6) + 1) = τ₀ + 3 + (idx + 1) * (6 * L + 8) := by
        dsimp only [τ]; ring
      obtain ⟨g₁, d₁, hExR, hoth₁, hmem₁, hhi₁⟩ := ih (idx + 1) gd d' (by omega)
        (by simp [gd, hgc_1]) (by simp [gd, hgc_2]) hgd_oth hd'_mem hd'_hi
      rw [← hτnext] at hExR
      have hzd : gd R_ZERO = 0 := by rw [hgd_oth R_ZERO (by decide) (by decide) (by decide) (by decide) (by decide), hZ]
      have hExStep := execs_whileLt_step hlt hzd hbody hExR
      have hstep_time : 1 + (6 * L + 6) + 1 + (rem * (6 * L + 8) + 2) = (rem + 1) * (6 * L + 8) + 2 := by ring
      rw [hstep_time] at hExStep
      exact ⟨g₁, d₁, hExStep, hoth₁, hmem₁, hhi₁⟩
  obtain ⟨g₁, d₁, hExL, hoth₁, hmem₁, hhi₁⟩ := hgo (96 * n) 0 g3 d₀ (by omega)
    (by simp [g3]) (by simp [g3, g2])
    (fun r r1 r2 _ _ _ => by simp [g3, g2, g1, r1, r2])
    (fun _ h => nomatch h) (fun _ _ => rfl)
  simp only [Nat.zero_mul, Nat.add_zero] at hExL
  have hExAll := execs_seq s1 (execs_seq s2 (execs_seq s3 hExL))
  have htime : 1 + (1 + (1 + (96 * n * (6 * L + 8) + 2))) = tSample n L := by
    dsimp only [tSample]; omega
  rw [htime] at hExAll
  have hbit_match : ∀ (idx : ℕ) (hidx : idx < 96 * n) (bit : Fin L),
      coins (τ₀ + sampleCoinIdx L idx bit.val) =
      bits ⟨idx * L + bit.val, by
        calc idx * L + bit.val < idx * L + L := by omega
          _ = (idx + 1) * L := by ring
          _ ≤ 96 * n * L := Nat.mul_le_mul_right L (by omega)⟩ := by
    intro idx hidx bit
    dsimp only [bits]
    change coins (τ₀ + sampleCoinIdx L idx bit.val) =
      coins (τ₀ + sampleCoinIdx L ((idx * L + bit.val) / L) ((idx * L + bit.val) % L))
    have hLpos : 0 < L := by omega
    have hdiv : (idx * L + bit.val) / L = idx := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
    have hmod : (idx * L + bit.val) % L = bit.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
    rw [hdiv, hmod]
  refine ⟨g₁, d₁, hExAll, hoth₁, fun c u => ?_, hhi₁⟩
  have hc := c.isLt
  have hu := u.isLt
  have hidx0 : c.val * n + u.val < 96 * n := by
    calc c.val * n + u.val < c.val * n + n := by omega
      _ = (c.val + 1) * n := by ring
      _ ≤ 96 * n := Nat.mul_le_mul_right n (by omega)
  have hidx1 : (32 + c.val) * n + u.val < 96 * n := by
    calc (32 + c.val) * n + u.val < (32 + c.val) * n + n := by omega
      _ = (32 + c.val + 1) * n := by ring
      _ ≤ 96 * n := Nat.mul_le_mul_right n (by omega)
  have hidx2 : (64 + c.val) * n + u.val < 96 * n := by
    calc (64 + c.val) * n + u.val < (64 + c.val) * n + n := by omega
      _ = (64 + c.val + 1) * n := by ring
      _ ≤ 96 * n := Nat.mul_le_mul_right n (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hmem₁ _ hidx0]; dsimp only [z, decodeZ]; congr 1; funext bit; exact hbit_match _ hidx0 bit
  · rw [hmem₁ _ hidx1]; dsimp only [z, decodeZ]; congr 1; funext bit; exact hbit_match _ hidx1 bit
  · rw [hmem₁ _ hidx2]; dsimp only [z, decodeZ]; congr 1; funext bit; exact hbit_match _ hidx2 bit

/-! ### 4.4 Phase 2a (`stmtEncodeFiltered` and `stmtBuildY`): Filtered Adjacency Encoding -/

private lemma ne_lt_S1 {r : ℕ} (s : ℕ) (hr : r < R_S1) (hs : R_S1 ≤ s := by decide) : r ≠ s := by omega

private def adjChunk {n : ℕ} (a : Fin n → List (Fin n)) (u : Fin n) : List ℕ :=
  (a u).length :: (a u).map Fin.val

private def encodeChunks {n : ℕ} (a : Fin n → List (Fin n)) (k : ℕ) : List ℕ :=
  ((List.finRange n).take k).flatMap (adjChunk a)

private lemma encodeChunks_zero {n : ℕ} (a : Fin n → List (Fin n)) :
    encodeChunks a 0 = [] := rfl

private lemma encodeChunks_succ {n : ℕ} (a : Fin n → List (Fin n)) {k : ℕ} (hk : k < n) :
    encodeChunks a (k + 1) = encodeChunks a k ++ adjChunk a ⟨k, hk⟩ := by
  unfold encodeChunks
  rw [List.take_add_one]
  have hget : (List.finRange n)[k]? = some ⟨k, hk⟩ := by
    rw [List.getElem?_eq_getElem (by simp [hk])]; simp
  rw [hget, Option.toList_some, List.flatMap_append, List.flatMap_singleton]

private lemma encode_eq_cons_chunks {n : ℕ} (a : Fin n → List (Fin n)) :
    encode a = n :: encodeChunks a n := by
  rw [encode_eq_val]
  unfold encodeChunks adjChunk
  rw [List.take_of_length_le (by simp)]

private lemma encode_split_at {n : ℕ} (a : Fin n → List (Fin n)) {k : ℕ} (hk : k < n) :
    ∃ rest : List ℕ, encode a = (n :: encodeChunks a k) ++ adjChunk a ⟨k, hk⟩ ++ rest := by
  use ((List.finRange n).drop (k + 1)).flatMap (adjChunk a)
  rw [encode_eq_cons_chunks, List.cons_append, List.cons_append]
  congr 1
  unfold encodeChunks
  rw [← List.flatMap_singleton (f := adjChunk a), ← List.flatMap_append, ← List.flatMap_append]
  congr 1
  have h1 : (List.finRange n).take k ++ [⟨k, hk⟩] = (List.finRange n).take (k + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk])]; simp
  rw [h1, List.take_append_drop, List.take_of_length_le (by simp)]

private lemma encode_getD_deg {n : ℕ} (a : Fin n → List (Fin n)) {k : ℕ} (hk : k < n) :
    (encode a).getD (1 + (encodeChunks a k).length) 0 = (a ⟨k, hk⟩).length := by
  obtain ⟨rest, hsp⟩ := encode_split_at a hk
  rw [hsp]
  have hlen : (n :: encodeChunks a k).length = 1 + (encodeChunks a k).length := by simp; omega
  rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [adjChunk]; omega)]
  rw [List.getElem_append_right (by omega)]
  simp [adjChunk, hlen]

private lemma encode_getD_nbr {n : ℕ} (a : Fin n → List (Fin n)) {k j : ℕ}
    (hk : k < n) (hj : j < (a ⟨k, hk⟩).length) :
    (encode a).getD (1 + (encodeChunks a k).length + 1 + j) 0 = ((a ⟨k, hk⟩)[j]).val := by
  obtain ⟨rest, hsp⟩ := encode_split_at a hk
  rw [hsp]
  have hlen : (n :: encodeChunks a k).length = 1 + (encodeChunks a k).length := by simp; omega
  rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [adjChunk]; omega)]
  rw [List.getElem_append_right (by omega)]
  have hsub : 1 + (encodeChunks a k).length + 1 + j - (n :: encodeChunks a k).length = j + 1 := by omega
  simp only [hsub]
  rw [List.getElem_append_left (by simp [adjChunk]; omega)]
  simp [adjChunk]

private lemma encodeChunks_len_le {n : ℕ} (a : Fin n → List (Fin n)) {k : ℕ} (_hk : k ≤ n) :
    1 + (encodeChunks a k).length ≤ (encode a).length := by
  rw [encode_eq_cons_chunks, List.length_cons]
  have hsub : encodeChunks a k <+: encodeChunks a n := by
    unfold encodeChunks
    have htake : (List.finRange n).take k ++ ((List.finRange n).drop k) = List.finRange n :=
      List.take_append_drop k (List.finRange n)
    have htn : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
    conv_rhs => rw [htn, ← htake, List.flatMap_append]
    exact List.prefix_append _ _
  have := hsub.length_le
  omega

private lemma flatMap_adjChunk_filter_le {n : ℕ} (a : Fin n → List (Fin n))
    (P : Fin n → Fin n → Bool) (l : List (Fin n)) :
    (l.flatMap (adjChunk (fun u => (a u).filter (P u)))).length ≤ (l.flatMap (adjChunk a)).length := by
  induction l with
  | nil => simp
  | cons u us ih =>
    simp only [List.flatMap_cons, List.length_append, adjChunk, List.length_cons, List.length_map]
    have hf : ((a u).filter (P u)).length ≤ (a u).length := List.length_filter_le _ _
    omega

private lemma encode_filter_len_le {n : ℕ} (a : Fin n → List (Fin n)) (P : Fin n → Fin n → Bool) :
    (encode (fun u => (a u).filter (P u))).length ≤ (encode a).length := by
  rw [encode_eq_cons_chunks, encode_eq_cons_chunks, List.length_cons, List.length_cons]
  have := flatMap_adjChunk_filter_le a P ((List.finRange n).take n)
  exact Nat.succ_le_succ this

private lemma encodeChunks_filter_len_le {n : ℕ} (a : Fin n → List (Fin n)) (P : Fin n → Fin n → Bool) (k : ℕ) :
    (encodeChunks (fun u => (a u).filter (P u)) k).length ≤ (encodeChunks a k).length :=
  flatMap_adjChunk_filter_le a P ((List.finRange n).take k)

private def stmtEncodeInner (ltDir : Bool) (rTh1 rB2 rTh2 : ℕ) : Stmt :=
  .whileLt R_S7 R_S4 (seqList [
    .instr (.input R_S8 R_S1),
    incReg R_S1,
    .ifLt R_S3 rTh1
      (.seq (loadArr R_S9 rB2 R_S8)
        (.ifLt R_S9 rTh2
          (.ifLt (if ltDir then R_S2 else R_S8) (if ltDir then R_S8 else R_S2)
            (seqList [storeArr R_YBUF R_YLEN R_S8, incReg R_YLEN, incReg R_S6])
            .skip)
          .skip))
      .skip,
    incReg R_S7
  ])

private def stmtEncodeFiltered (ltDir : Bool) (rB1 rTh1 rB2 rTh2 : ℕ) : Stmt :=
  seqList [
    storeArr R_YBUF R_YLEN R_N,
    incReg R_YLEN,
    .instr (.const R_S1 1),
    setZero R_S2,
    .whileLt R_S2 R_N (seqList [
      loadArr R_S3 rB1 R_S2,
      .instr (.input R_S4 R_S1),
      incReg R_S1,
      copyReg R_S5 R_YLEN,
      incReg R_YLEN,
      setZero R_S6,
      setZero R_S7,
      stmtEncodeInner ltDir rTh1 rB2 rTh2,
      storeArr R_YBUF R_S5 R_S6,
      incReg R_S2
    ])
  ]

private lemma stmtEncodeInner_spec {n L l_x w : ℕ} (a : Fin n → List (Fin n))
    (ltDir : Bool) (rB1 rTh1 rB2 rTh2 : ℕ)
    (hrTh1 : rTh1 < R_S1) (hrB2 : rB2 < R_S1) (hrTh2 : rTh2 < R_S1)
    (hrTh1' : rTh1 ≠ R_YLEN) (hrB2' : rB2 ≠ R_YLEN) (hrTh2' : rTh2 ≠ R_YLEN)
    {k : ℕ} (hk : k < n) {yBase : ℕ} {g₀ d₀ : ℕ → ℕ}
    (hBase : BaseRegs n (encode a).length L l_x g₀) (hnN : n < (encode a).length)
    (h100N : 100 * (encode a).length < 2 ^ w)
    (hB2le : g₀ rB2 + n ≤ 96 * n)
    (hyBound : yBase + (a ⟨k, hk⟩).length ≤ 3 * (encode a).length)
    (hS1 : g₀ R_S1 = 1 + (encodeChunks a k).length + 1)
    (hS2 : g₀ R_S2 = k)
    (hS3 : g₀ R_S3 = d₀ (g₀ rB1 + k))
    (hS4 : g₀ R_S4 = (a ⟨k, hk⟩).length)
    (hS6 : g₀ R_S6 = 0)
    (hS7 : g₀ R_S7 = 0)
    (hYL : g₀ R_YLEN = yBase) :
    let N := (encode a).length
    let u : Fin n := ⟨k, hk⟩
    let P : Fin n → Bool := fun v =>
      decide (d₀ (g₀ rB1 + k) < g₀ rTh1) &&
      decide (d₀ (g₀ rB2 + v.val) < g₀ rTh2) &&
      (if ltDir then decide (u < v) else decide (v < u))
    let filt := ((a u).filter P).map Fin.val
    ∃ g₁ d₁ dt, dt ≤ 16 * (a u).length + 2 ∧
      (∀ coins τ₀, Execs (compile (stmtEncodeInner ltDir rTh1 rB2 rTh2)) w (encode a) coins τ₀ g₀ d₀ g₁ d₁ dt) ∧
      g₁ R_S1 = 1 + (encodeChunks a k).length + 1 + (a u).length ∧
      g₁ R_S6 = filt.length ∧
      g₁ R_YLEN = yBase + filt.length ∧
      (∀ r, r ≠ R_S1 → r ≠ R_S6 → r ≠ R_S7 → r ≠ R_S8 → r ≠ R_S9 → r ≠ R_ADDR → r ≠ R_YLEN → g₁ r = g₀ r) ∧
      (∀ idx < filt.length, d₁ (96 * N + yBase + idx) = filt.getD idx 0) ∧
      (∀ addr, ¬ (96 * N + yBase ≤ addr ∧ addr < 96 * N + yBase + filt.length) → d₁ addr = d₀ addr) := by
  intro N u P filt
  have hN_eq : (encode a).length = N := rfl
  have hau_eq : (a ⟨k, hk⟩).length = (a u).length := rfl
  rw [hN_eq] at hnN h100N hyBound hBase
  rw [hau_eq] at hyBound hS4
  set x := encode a
  have hBase' := hBase
  rcases hBase with ⟨_, _, h1, _, hZ, _, _, _, _, _, hYB, _⟩
  have hpos_bound : 1 + (encodeChunks a k).length + 1 + (a u).length ≤ N := by
    have h1' := encodeChunks_len_le a (k := k + 1) (by omega)
    rw [encodeChunks_succ a hk, List.length_append, hN_eq] at h1'
    simp only [adjChunk, List.length_cons, List.length_map] at h1'
    rw [hau_eq] at h1'
    omega
  let pref : ℕ → List ℕ := fun j => (((a u).take j).filter P).map Fin.val
  have hpref_le : ∀ j, (pref j).length ≤ j := fun j => by
    dsimp only [pref]; rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (List.length_take_le j (a u))
  have hgo : ∀ rem j g d,
      j + rem = (a u).length →
      g R_S1 = 1 + (encodeChunks a k).length + 1 + j →
      g R_S6 = (pref j).length →
      g R_S7 = j →
      g R_YLEN = yBase + (pref j).length →
      (∀ r, r ≠ R_S1 → r ≠ R_S6 → r ≠ R_S7 → r ≠ R_S8 → r ≠ R_S9 → r ≠ R_ADDR → r ≠ R_YLEN → g r = g₀ r) →
      (∀ idx < (pref j).length, d (96 * N + yBase + idx) = (pref j).getD idx 0) →
      (∀ addr, ¬ (96 * N + yBase ≤ addr ∧ addr < 96 * N + yBase + (pref j).length) → d addr = d₀ addr) →
      ∃ g₁ d₁ dt, dt ≤ 16 * rem + 2 ∧
        (∀ coins τ₀, Execs (compile (stmtEncodeInner ltDir rTh1 rB2 rTh2)) w x coins τ₀ g d g₁ d₁ dt) ∧
        g₁ R_S1 = 1 + (encodeChunks a k).length + 1 + (a u).length ∧
        g₁ R_S6 = filt.length ∧
        g₁ R_YLEN = yBase + filt.length ∧
        (∀ r, r ≠ R_S1 → r ≠ R_S6 → r ≠ R_S7 → r ≠ R_S8 → r ≠ R_S9 → r ≠ R_ADDR → r ≠ R_YLEN → g₁ r = g₀ r) ∧
        (∀ idx < filt.length, d₁ (96 * N + yBase + idx) = filt.getD idx 0) ∧
        (∀ addr, ¬ (96 * N + yBase ≤ addr ∧ addr < 96 * N + yBase + filt.length) → d₁ addr = d₀ addr) := by
    intro rem
    induction rem with
    | zero =>
      intro j g d hjr h1' h6' h7' hyl' hoth hmem hmo
      have hj_eq : j = (a u).length := by omega
      subst hj_eq
      have hpf : pref (a u).length = filt := by simp [pref, filt]
      rw [hpf] at h6' hyl' hmem hmo
      have hS4' : g R_S4 = (a u).length := by
        rw [hoth R_S4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hS4]
      have hz' : g R_ZERO = 0 := by
        rw [hoth R_ZERO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ]
      exact ⟨g, d, 2, by omega, fun coins τ₀ => execs_whileLt_exit (by omega) hz', h1', h6', hyl', hoth, hmem, hmo⟩
    | succ rem ih =>
      intro j g d hjr h1' h6' h7' hyl' hoth hmem hmo
      have hj_lt : j < (a u).length := by omega
      set v : Fin n := (a u)[j]
      have hS4' : g R_S4 = (a u).length := by
        rw [hoth R_S4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hS4]
      have hlt_loop : g R_S7 < g R_S4 := by omega
      have hONE' : g R_ONE = 1 := by
        rw [hoth R_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1]
      have hZ' : g R_ZERO = 0 := by
        rw [hoth R_ZERO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ]
      have hYB' : g R_YBUF = 96 * N := by
        rw [hoth R_YBUF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hYB]
      have hS2' : g R_S2 = k := by
        rw [hoth R_S2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hS2]
      have hS3' : g R_S3 = d₀ (g₀ rB1 + k) := by
        rw [hoth R_S3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hS3]
      have hTh1' : g rTh1 = g₀ rTh1 := hoth rTh1 (ne_lt_S1 R_S1 hrTh1) (ne_lt_S1 R_S6 hrTh1)
        (ne_lt_S1 R_S7 hrTh1) (ne_lt_S1 R_S8 hrTh1) (ne_lt_S1 R_S9 hrTh1) (ne_lt_S1 R_ADDR hrTh1) hrTh1'
      have hB2' : g rB2 = g₀ rB2 := hoth rB2 (ne_lt_S1 R_S1 hrB2) (ne_lt_S1 R_S6 hrB2)
        (ne_lt_S1 R_S7 hrB2) (ne_lt_S1 R_S8 hrB2) (ne_lt_S1 R_S9 hrB2) (ne_lt_S1 R_ADDR hrB2) hrB2'
      have hTh2' : g rTh2 = g₀ rTh2 := hoth rTh2 (ne_lt_S1 R_S1 hrTh2) (ne_lt_S1 R_S6 hrTh2)
        (ne_lt_S1 R_S7 hrTh2) (ne_lt_S1 R_S8 hrTh2) (ne_lt_S1 R_S9 hrTh2) (ne_lt_S1 R_ADDR hrTh2) hrTh2'
      -- Step 1: input R_S8 R_S1 (reads v.val)
      have hgetV : x.getD (g R_S1) 0 = v.val := by
        rw [h1']; exact encode_getD_nbr a hk hj_lt
      have hv_lt : v.val < 2 ^ w := by have := v.isLt; omega
      set ga := Function.update g R_S8 v.val
      have ha_ex : ∀ coins τ, Execs (compile (.instr (.input R_S8 R_S1))) w x coins τ g d ga d 1 :=
        fun coins τ => by
          have h := execs_input (dst := R_S8) (rAddr := R_S1) (w := w) (τ₀ := τ) (x := x) (coins := coins)
            (g := g) (d := d) (by rw [hgetV]; exact hv_lt)
          rw [hgetV] at h; exact h
      -- Step 2: incReg R_S1
      set gb := Function.update ga R_S1 (g R_S1 + 1)
      have hb_ex : ∀ coins τ, Execs (compile (incReg R_S1)) w x coins τ ga d gb d 1 :=
        fun coins τ => by
          have h := execs_incReg (r := R_S1) (w := w) (τ₀ := τ) (x := x) (coins := coins)
            (g := ga) (d := d) (by simp [ga, hONE']) (by simp [ga]; omega)
          simpa [ga, gb] using h
      -- Step 3: nested ifLt block
      set ifBlock : Stmt :=
        .ifLt R_S3 rTh1
          (.seq (loadArr R_S9 rB2 R_S8)
            (.ifLt R_S9 rTh2
              (.ifLt (if ltDir then R_S2 else R_S8) (if ltDir then R_S8 else R_S2)
                (seqList [storeArr R_YBUF R_YLEN R_S8, incReg R_YLEN, incReg R_S6])
                .skip)
              .skip))
          .skip
      have hgb_oth : ∀ r, r ≠ R_S1 → r ≠ R_S8 → gb r = g r := fun r r1 r8 => by simp [gb, ga, r1, r8]
      have hpref_step : pref (j + 1) = if P v then pref j ++ [v.val] else pref j := by
        dsimp only [pref]
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.filter_append]
        by_cases hpv : P v
        · simp [hpv, v]
        · simp [hpv, v]
      have hif_spec : ∃ gc d' tif, tif ≤ 9 ∧
          (∀ coins τ, Execs (compile ifBlock) w x coins τ gb d gc d' tif) ∧
          gc R_S1 = 1 + (encodeChunks a k).length + 1 + (j + 1) ∧
          gc R_S6 = (pref (j + 1)).length ∧
          gc R_S7 = j ∧
          gc R_YLEN = yBase + (pref (j + 1)).length ∧
          (∀ r, r ≠ R_S1 → r ≠ R_S6 → r ≠ R_S7 → r ≠ R_S8 → r ≠ R_S9 → r ≠ R_ADDR → r ≠ R_YLEN → gc r = g₀ r) ∧
          (∀ idx < (pref (j + 1)).length, d' (96 * N + yBase + idx) = (pref (j + 1)).getD idx 0) ∧
          (∀ addr, ¬ (96 * N + yBase ≤ addr ∧ addr < 96 * N + yBase + (pref (j + 1)).length) → d' addr = d₀ addr) := by
        have hgb_S3 : gb R_S3 = d₀ (g₀ rB1 + k) := by rw [hgb_oth R_S3 (by decide) (by decide), hS3']
        have hgb_Th1 : gb rTh1 = g₀ rTh1 := by rw [hgb_oth rTh1 (ne_lt_S1 R_S1 hrTh1) (ne_lt_S1 R_S8 hrTh1), hTh1']
        have hgb_B2 : gb rB2 = g₀ rB2 := by rw [hgb_oth rB2 (ne_lt_S1 R_S1 hrB2) (ne_lt_S1 R_S8 hrB2), hB2']
        have hgb_Th2 : gb rTh2 = g₀ rTh2 := by rw [hgb_oth rTh2 (ne_lt_S1 R_S1 hrTh2) (ne_lt_S1 R_S8 hrTh2), hTh2']
        have hgb_Z : gb R_ZERO = 0 := by rw [hgb_oth R_ZERO (by decide) (by decide), hZ']
        have hgb_S8 : gb R_S8 = v.val := by simp [gb, ga]
        have hgb_S1 : gb R_S1 = 1 + (encodeChunks a k).length + 1 + (j + 1) := by simp [gb, h1']; omega
        have hgb_S6 : gb R_S6 = (pref j).length := by rw [hgb_oth R_S6 (by decide) (by decide), h6']
        have hgb_S7 : gb R_S7 = j := by rw [hgb_oth R_S7 (by decide) (by decide), h7']
        have hgb_YL : gb R_YLEN = yBase + (pref j).length := by rw [hgb_oth R_YLEN (by decide) (by decide), hyl']
        have hgb_S2 : gb R_S2 = k := by rw [hgb_oth R_S2 (by decide) (by decide), hS2']
        have hgb_YB : gb R_YBUF = 96 * N := by rw [hgb_oth R_YBUF (by decide) (by decide), hYB']
        have hgb_ONE : gb R_ONE = 1 := by rw [hgb_oth R_ONE (by decide) (by decide), hONE']
        by_cases hc1 : d₀ (g₀ rB1 + k) < g₀ rTh1
        · -- cond1 holds: loadArr R_S9 rB2 R_S8
          have hd_v : d (g₀ rB2 + v.val) = d₀ (g₀ rB2 + v.val) := by
            apply hmo; have := v.isLt; omega
          have haddr_lt : gb rB2 + gb R_S8 < 2 ^ w := by rw [hgb_B2, hgb_S8]; have := v.isLt; omega
          set gc1 := Function.update (Function.update gb R_ADDR (g₀ rB2 + v.val)) R_S9 (d₀ (g₀ rB2 + v.val))
          have hload_ex : ∀ coins τ, Execs (compile (loadArr R_S9 rB2 R_S8)) w x coins τ gb d gc1 d 2 :=
            fun coins τ => by
              have h := execs_loadArr (dst := R_S9) (rBase := rB2) (rIdx := R_S8) (w := w) (τ₀ := τ)
                (x := x) (coins := coins) (g := gb) (d := d) haddr_lt
              simpa [hgb_B2, hgb_S8, hd_v, gc1] using h
          have hgc1_oth : ∀ r, r ≠ R_S9 → r ≠ R_ADDR → gc1 r = gb r := fun r r9 ra => by simp [gc1, r9, ra]
          have hgc1_Z : gc1 R_ZERO = 0 := by rw [hgc1_oth R_ZERO (by decide) (by decide), hgb_Z]
          have hgc1_S9 : gc1 R_S9 = d₀ (g₀ rB2 + v.val) := by simp [gc1]
          have hgc1_Th2 : gc1 rTh2 = g₀ rTh2 := by rw [hgc1_oth rTh2 (ne_lt_S1 R_S9 hrTh2) (ne_lt_S1 R_ADDR hrTh2), hgb_Th2]
          by_cases hc2 : d₀ (g₀ rB2 + v.val) < g₀ rTh2
          · -- cond2 holds: check direction
            by_cases hc3 : (if ltDir then u < v else v < u)
            · -- all 3 hold! P v = true
              have hpv : P v = true := by
                dsimp only [P]
                cases ltDir <;> simp [hc1, hc2] at hc3 ⊢ <;> exact hc3
              rw [hpref_step, if_pos hpv]
              have hlt3 : gc1 (if ltDir then R_S2 else R_S8) < gc1 (if ltDir then R_S8 else R_S2) := by
                cases ltDir
                · simp only [Bool.false_eq_true, ↓reduceIte] at hc3 ⊢
                  rw [hgc1_oth R_S8 (by decide) (by decide), hgb_S8, hgc1_oth R_S2 (by decide) (by decide), hgb_S2]
                  exact hc3
                · simp only [↓reduceIte] at hc3 ⊢
                  rw [hgc1_oth R_S2 (by decide) (by decide), hgb_S2, hgc1_oth R_S8 (by decide) (by decide), hgb_S8]
                  exact hc3
              have hgc1_YB : gc1 R_YBUF = 96 * N := by rw [hgc1_oth R_YBUF (by decide) (by decide), hgb_YB]
              have hgc1_YL : gc1 R_YLEN = yBase + (pref j).length := by rw [hgc1_oth R_YLEN (by decide) (by decide), hgb_YL]
              have hgc1_S8 : gc1 R_S8 = v.val := by rw [hgc1_oth R_S8 (by decide) (by decide), hgb_S8]
              have hgc1_ONE : gc1 R_ONE = 1 := by rw [hgc1_oth R_ONE (by decide) (by decide), hgb_ONE]
              have hgc1_S6 : gc1 R_S6 = (pref j).length := by rw [hgc1_oth R_S6 (by decide) (by decide), hgb_S6]
              have hpf_lt : (pref j).length < (a u).length := lt_of_le_of_lt (hpref_le j) hj_lt
              have hst_addr : gc1 R_YBUF + gc1 R_YLEN < 2 ^ w := by rw [hgc1_YB, hgc1_YL]; omega
              set gc2 := Function.update gc1 R_ADDR (96 * N + (yBase + (pref j).length))
              set d' := Function.update d (96 * N + (yBase + (pref j).length)) v.val
              set gc3 := Function.update gc2 R_YLEN (yBase + (pref j).length + 1)
              set gc4 := Function.update gc3 R_S6 ((pref j).length + 1)
              have hwr_ex : ∀ coins τ, Execs (compile (seqList [storeArr R_YBUF R_YLEN R_S8, incReg R_YLEN, incReg R_S6]))
                  w x coins τ gc1 d gc4 d' 4 := fun coins τ => by
                have e1 := execs_storeArr (rBase := R_YBUF) (rIdx := R_YLEN) (rVal := R_S8) (w := w) (τ₀ := τ)
                  (x := x) (coins := coins) (g := gc1) (d := d) (by decide) hst_addr
                simp only [hgc1_YB, hgc1_YL, hgc1_S8] at e1
                have e2 := execs_incReg (r := R_YLEN) (w := w) (τ₀ := τ + 2) (x := x) (coins := coins)
                  (g := gc2) (d := d') (by simp [gc2, hgc1_ONE]) (by simp [gc2, hgc1_YL]; omega)
                simp only [gc2, Function.update_of_ne (by decide : R_YLEN ≠ R_ADDR), hgc1_YL] at e2
                have e3 := execs_incReg (r := R_S6) (w := w) (τ₀ := τ + 3) (x := x) (coins := coins)
                  (g := gc3) (d := d') (by simp [gc3, gc2, hgc1_ONE]) (by simp [gc3, gc2, hgc1_S6]; omega)
                simp only [gc3, gc2, Function.update_of_ne (by decide : R_S6 ≠ R_YLEN),
                  Function.update_of_ne (by decide : R_S6 ≠ R_ADDR), hgc1_S6] at e3
                exact execs_seq e1 (execs_seq e2 e3)
              refine ⟨gc4, d', 9, by omega, fun coins τ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · exact execs_ifLt_true (a := R_S3) (b := rTh1) (by rw [hgb_S3, hgb_Th1]; exact hc1)
                  (execs_seq (hload_ex coins (τ + 1))
                    (execs_ifLt_true (a := R_S9) (b := rTh2) (by rw [hgc1_S9, hgc1_Th2]; exact hc2)
                      (execs_ifLt_true hlt3 (hwr_ex coins (τ + 1 + 2 + 1 + 1)))))
              · simp [gc4, gc3, gc2, hgc1_oth R_S1 (by decide) (by decide), hgb_S1]
              · simp [gc4]
              · simp [gc4, gc3, gc2, hgc1_oth R_S7 (by decide) (by decide), hgb_S7]
              · simp [gc4, gc3]; omega
              · intro r r1 r6 r7 r8 r9 ra ryl
                simp only [gc4, gc3, gc2, Function.update_of_ne r6, Function.update_of_ne ryl, Function.update_of_ne ra]
                rw [hgc1_oth r r9 ra, hgb_oth r r1 r8]
                exact hoth r r1 r6 r7 r8 r9 ra ryl
              · intro idx hidx
                simp only [List.length_append, List.length_singleton] at hidx
                by_cases hlast : idx = (pref j).length
                · subst hlast
                  simp only [d', show 96 * N + yBase + (pref j).length = 96 * N + (yBase + (pref j).length) by omega,
                    Function.update_self]
                  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
                  simp
                · have hidx' : idx < (pref j).length := by omega
                  simp only [d', Function.update_of_ne (show 96 * N + yBase + idx ≠ 96 * N + (yBase + (pref j).length) by omega)]
                  rw [hmem idx hidx']
                  rw [List.getD_eq_getElem _ _ hidx', List.getD_eq_getElem _ _ (by simp; omega),
                    List.getElem_append_left hidx']
              · intro addr ha
                simp only [List.length_append, List.length_singleton] at ha
                simp only [d', Function.update_of_ne (show addr ≠ 96 * N + (yBase + (pref j).length) by omega)]
                exact hmo addr (by omega)
            · -- cond3 fails: P v = false
              have hpv : P v = false := by
                dsimp only [P]
                cases ltDir <;> simp [hc1, hc2] at hc3 ⊢ <;> exact hc3
              rw [hpref_step, if_neg (by simp [hpv])]
              have hge3 : gc1 (if ltDir then R_S8 else R_S2) ≤ gc1 (if ltDir then R_S2 else R_S8) := by
                cases ltDir
                · simp only [Bool.false_eq_true, ↓reduceIte] at hc3 ⊢
                  rw [hgc1_oth R_S8 (by decide) (by decide), hgb_S8, hgc1_oth R_S2 (by decide) (by decide), hgb_S2]
                  exact Nat.not_lt.mp hc3
                · simp only [↓reduceIte] at hc3 ⊢
                  rw [hgc1_oth R_S2 (by decide) (by decide), hgb_S2, hgc1_oth R_S8 (by decide) (by decide), hgb_S8]
                  exact Nat.not_lt.mp hc3
              refine ⟨gc1, d, 6, by omega, fun coins τ => ?_,
                by rw [hgc1_oth R_S1 (by decide) (by decide), hgb_S1],
                by rw [hgc1_oth R_S6 (by decide) (by decide), hgb_S6],
                by rw [hgc1_oth R_S7 (by decide) (by decide), hgb_S7],
                by rw [hgc1_oth R_YLEN (by decide) (by decide), hgb_YL],
                fun r r1 r6 r7 r8 r9 ra ryl => by rw [hgc1_oth r r9 ra, hgb_oth r r1 r8]; exact hoth r r1 r6 r7 r8 r9 ra ryl,
                hmem, hmo⟩
              exact execs_ifLt_true (a := R_S3) (b := rTh1) (by rw [hgb_S3, hgb_Th1]; exact hc1)
                (execs_seq (hload_ex coins (τ + 1))
                  (execs_ifLt_true (a := R_S9) (b := rTh2) (by rw [hgc1_S9, hgc1_Th2]; exact hc2)
                    (execs_ifLt_false hge3 hgc1_Z (execs_skip w x coins _ gc1 d))))
          · -- cond2 fails: P v = false
            have hpv : P v = false := by simp [P, hc2]
            rw [hpref_step, if_neg (by simp [hpv])]
            refine ⟨gc1, d, 5, by omega, fun coins τ => ?_,
              by rw [hgc1_oth R_S1 (by decide) (by decide), hgb_S1],
              by rw [hgc1_oth R_S6 (by decide) (by decide), hgb_S6],
              by rw [hgc1_oth R_S7 (by decide) (by decide), hgb_S7],
              by rw [hgc1_oth R_YLEN (by decide) (by decide), hgb_YL],
              fun r r1 r6 r7 r8 r9 ra ryl => by rw [hgc1_oth r r9 ra, hgb_oth r r1 r8]; exact hoth r r1 r6 r7 r8 r9 ra ryl,
              hmem, hmo⟩
            exact execs_ifLt_true (a := R_S3) (b := rTh1) (by rw [hgb_S3, hgb_Th1]; exact hc1)
              (execs_seq (hload_ex coins (τ + 1))
                (execs_ifLt_false (a := R_S9) (b := rTh2) (by rw [hgc1_S9, hgc1_Th2]; exact Nat.not_lt.mp hc2)
                  hgc1_Z (execs_skip w x coins _ gc1 d)))
        · -- cond1 fails: P v = false
          have hpv : P v = false := by simp [P, hc1]
          rw [hpref_step, if_neg (by simp [hpv])]
          refine ⟨gb, d, 2, by omega, fun coins τ => ?_,
            hgb_S1, hgb_S6, hgb_S7, hgb_YL,
            fun r r1 r6 r7 r8 r9 ra ryl => by rw [hgb_oth r r1 r8]; exact hoth r r1 r6 r7 r8 r9 ra ryl,
            hmem, hmo⟩
          exact execs_ifLt_false (a := R_S3) (b := rTh1) (by rw [hgb_S3, hgb_Th1]; exact Nat.not_lt.mp hc1)
            hgb_Z (execs_skip w x coins _ gb d)
      obtain ⟨gc, d', tif, htif, hif_ex, hgc1, hgc6, hgc7, hgcYL, hgcOth, hmem', hmo'⟩ := hif_spec
      -- Step 4: incReg R_S7
      set gd := Function.update gc R_S7 (j + 1)
      have hgc_ONE : gc R_ONE = 1 := by
        rw [hgcOth R_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1]
      have hinc7 : ∀ coins τ, Execs (compile (incReg R_S7)) w x coins τ gc d' gd d' 1 :=
        fun coins τ => by
          have h := execs_incReg (r := R_S7) (w := w) (τ₀ := τ) (x := x) (coins := coins)
            (g := gc) (d := d') hgc_ONE (by rw [hgc7]; omega)
          simpa [gd, hgc7] using h
      have hbody_ex : ∀ coins τ, Execs (compile (seqList [.instr (.input R_S8 R_S1), incReg R_S1, ifBlock, incReg R_S7]))
          w x coins τ g d gd d' (1 + (1 + (tif + 1))) :=
        fun coins τ => execs_seq (ha_ex coins τ) (execs_seq (hb_ex coins (τ + 1))
          (execs_seq (hif_ex coins (τ + 1 + 1)) (hinc7 coins (τ + 1 + 1 + tif))))
      have hgd_oth : ∀ r, r ≠ R_S1 → r ≠ R_S6 → r ≠ R_S7 → r ≠ R_S8 → r ≠ R_S9 → r ≠ R_ADDR → r ≠ R_YLEN → gd r = g₀ r :=
        fun r r1 r6 r7 r8 r9 ra ryl => by
          rw [show gd r = gc r from Function.update_of_ne r7 _ _]
          exact hgcOth r r1 r6 r7 r8 r9 ra ryl
      obtain ⟨g₁, d₁, tR, htR, hExR, hg1, hg6, hgYL, hgOth, hmem₁, hmo₁⟩ :=
        ih (j + 1) gd d' (by omega)
          (by simp [gd, hgc1]) (by simp [gd, hgc6]) (by simp [gd]) (by simp [gd, hgcYL])
          hgd_oth hmem' hmo'
      have hgd_Z : gd R_ZERO = 0 := by
        rw [hgd_oth R_ZERO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ]
      refine ⟨g₁, d₁, 1 + (1 + (1 + (tif + 1))) + 1 + tR, by omega, fun coins τ₀ => ?_,
        hg1, hg6, hgYL, hgOth, hmem₁, hmo₁⟩
      exact execs_whileLt_step hlt_loop hgd_Z (hbody_ex coins (τ₀ + 1)) (hExR coins _)
  simpa [pref] using hgo (a u).length 0 g₀ d₀ (by omega) hS1 (by simp [pref, hS6]) hS7 (by simp [pref, hYL])
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ h => by simp [pref] at h) (fun _ _ => rfl)

private lemma stmtEncodeFiltered_spec {n L l_x w : ℕ} (a : Fin n → List (Fin n))
    (ltDir : Bool) (rB1 rTh1 rB2 rTh2 : ℕ)
    (hrB1 : rB1 < R_S1) (hrTh1 : rTh1 < R_S1) (hrB2 : rB2 < R_S1) (hrTh2 : rTh2 < R_S1)
    (hrB1' : rB1 ≠ R_YLEN) (hrTh1' : rTh1 ≠ R_YLEN) (hrB2' : rB2 ≠ R_YLEN) (hrTh2' : rTh2 ≠ R_YLEN)
    {yOff : ℕ} {g₀ d₀ : ℕ → ℕ}
    (hBase : BaseRegs n (encode a).length L l_x g₀) (hnN : n < (encode a).length)
    (h100N : 100 * (encode a).length < 2 ^ w)
    (hB1le : g₀ rB1 + n ≤ 96 * n) (hB2le : g₀ rB2 + n ≤ 96 * n)
    (hyOff : yOff + (encode a).length ≤ 3 * (encode a).length)
    (hYL : g₀ R_YLEN = yOff) :
    let N := (encode a).length
    let b : Fin n → List (Fin n) := fun u => (a u).filter fun v =>
      decide (d₀ (g₀ rB1 + u.val) < g₀ rTh1) &&
      decide (d₀ (g₀ rB2 + v.val) < g₀ rTh2) &&
      (if ltDir then decide (u < v) else decide (v < u))
    let encB := encode b
    ∃ g₁ d₁ dt, dt ≤ 20 * N + 10 ∧
      (∀ coins τ₀, Execs (compile (stmtEncodeFiltered ltDir rB1 rTh1 rB2 rTh2)) w (encode a) coins τ₀ g₀ d₀ g₁ d₁ dt) ∧
      g₁ R_YLEN = yOff + encB.length ∧
      (∀ r < R_S1, r ≠ R_YLEN → g₁ r = g₀ r) ∧
      (∀ idx < encB.length, d₁ (96 * N + yOff + idx) = encB.getD idx 0) ∧
      (∀ addr, ¬ (96 * N + yOff ≤ addr ∧ addr < 96 * N + yOff + encB.length) → d₁ addr = d₀ addr) := by
  intro N b encB
  have hN_eq : (encode a).length = N := rfl
  rw [hN_eq] at hnN h100N hyOff hBase
  set x := encode a
  have hBase0 := hBase
  rcases hBase with ⟨hNW, hN, h1, _, hZ, _, _, _, _, _, hYB, _⟩
  -- Prelude: storeArr R_YBUF R_YLEN R_N; incReg R_YLEN; const R_S1 1; setZero R_S2
  set g1 := Function.update g₀ R_ADDR (96 * N + yOff)
  set d1 := Function.update d₀ (96 * N + yOff) n
  have e1 : ∀ coins τ, Execs (compile (storeArr R_YBUF R_YLEN R_N)) w x coins τ g₀ d₀ g1 d1 2 :=
    fun coins τ => by
      have h := execs_storeArr (rBase := R_YBUF) (rIdx := R_YLEN) (rVal := R_N) (w := w) (τ₀ := τ)
        (x := x) (coins := coins) (g := g₀) (d := d₀) (by decide) (by rw [hYB, hYL]; omega)
      simpa [hYB, hYL, hN, g1, d1] using h
  set g2 := Function.update g1 R_YLEN (yOff + 1)
  have e2 : ∀ coins τ, Execs (compile (incReg R_YLEN)) w x coins τ g1 d1 g2 d1 1 :=
    fun coins τ => by
      have h := execs_incReg (r := R_YLEN) (w := w) (τ₀ := τ) (x := x) (coins := coins)
        (g := g1) (d := d1) (by simp [g1, h1]) (by simp [g1, hYL]; omega)
      simpa [g1, g2, hYL] using h
  set g3 := Function.update g2 R_S1 1
  have e3 : ∀ coins τ, Execs (compile (.instr (.const R_S1 1))) w x coins τ g2 d1 g3 d1 1 :=
    fun coins τ => execs_const (dst := R_S1) (v := 1) (w := w) (τ₀ := τ) (x := x) (coins := coins)
      (g := g2) (d := d1) (by omega)
  set g4 := Function.update g3 R_S2 0
  have e4 : ∀ coins τ, Execs (compile (setZero R_S2)) w x coins τ g3 d1 g4 d1 1 :=
    fun coins τ => execs_setZero (r := R_S2) (w := w) (τ₀ := τ) (x := x) (coins := coins)
      (g := g3) (d := d1) (by omega)
  -- Outer loop over k = 0 .. n
  have hgo : ∀ rem k g d,
      k + rem = n →
      g R_S1 = 1 + (encodeChunks a k).length →
      g R_S2 = k →
      g R_YLEN = yOff + 1 + (encodeChunks b k).length →
      (∀ r < R_S1, r ≠ R_YLEN → g r = g₀ r) →
      (∀ idx < 1 + (encodeChunks b k).length, d (96 * N + yOff + idx) = (n :: encodeChunks b k).getD idx 0) →
      (∀ addr, ¬ (96 * N + yOff ≤ addr ∧ addr < 96 * N + yOff + 1 + (encodeChunks b k).length) → d addr = d₀ addr) →
      ∃ g₁ d₁ dt, dt ≤ 20 * ((encodeChunks a n).length - (encodeChunks a k).length) + 2 ∧
        (∀ coins τ₀, Execs (compile (.whileLt R_S2 R_N (seqList [
          loadArr R_S3 rB1 R_S2, .instr (.input R_S4 R_S1), incReg R_S1,
          copyReg R_S5 R_YLEN, incReg R_YLEN, setZero R_S6, setZero R_S7,
          stmtEncodeInner ltDir rTh1 rB2 rTh2, storeArr R_YBUF R_S5 R_S6, incReg R_S2])))
          w x coins τ₀ g d g₁ d₁ dt) ∧
        g₁ R_YLEN = yOff + encB.length ∧
        (∀ r < R_S1, r ≠ R_YLEN → g₁ r = g₀ r) ∧
        (∀ idx < encB.length, d₁ (96 * N + yOff + idx) = encB.getD idx 0) ∧
        (∀ addr, ¬ (96 * N + yOff ≤ addr ∧ addr < 96 * N + yOff + encB.length) → d₁ addr = d₀ addr) := by
    intro rem
    induction rem with
    | zero =>
      intro k g d hkr _ h2' hyl' hoth hmem hmo
      have hk : k = n := by omega
      rw [hk] at h2' hyl' hmem hmo
      have henc : encB = n :: encodeChunks b n := encode_eq_cons_chunks b
      have hlen : encB.length = 1 + (encodeChunks b n).length := by rw [henc, List.length_cons]; omega
      have hge : g R_N ≤ g R_S2 := by rw [hoth R_N (by decide) (by decide), hN, h2']
      have hz' : g R_ZERO = 0 := by rw [hoth R_ZERO (by decide) (by decide), hZ]
      refine ⟨g, d, 2, by omega, fun coins τ₀ => execs_whileLt_exit hge hz', by omega, hoth, ?_, ?_⟩
      · intro idx hidx; rw [henc]; exact hmem idx (by omega)
      · intro addr ha; exact hmo addr (by omega)
    | succ rem ih =>
      intro k g d hkr h1' h2' hyl' hoth hmem hmo
      have hk : k < n := by omega
      set u : Fin n := ⟨k, hk⟩
      have hlt_loop : g R_S2 < g R_N := by rw [hoth R_N (by decide) (by decide), hN, h2']; exact hk
      have hBaseG : BaseRegs n N L l_x g := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.2.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.2.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.2.2.2.1)
          | (rw [hoth _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.2.2.2.2)
      have hB1g : g rB1 = g₀ rB1 := hoth rB1 hrB1 hrB1'
      have hB2g : g rB2 = g₀ rB2 := hoth rB2 hrB2 hrB2'
      have hTh1g : g rTh1 = g₀ rTh1 := hoth rTh1 hrTh1 hrTh1'
      have hTh2g : g rTh2 = g₀ rTh2 := hoth rTh2 hrTh2 hrTh2'
      have hchk_le : (encodeChunks b k).length ≤ (encodeChunks a k).length := encodeChunks_filter_len_le a _ k
      have hchk_next : 1 + (encodeChunks a k).length + 1 + (a u).length ≤ N := by
        have h := encodeChunks_len_le a (k := k + 1) (by omega)
        rw [encodeChunks_succ a hk, List.length_append, hN_eq] at h
        simp only [adjChunk, List.length_cons, List.length_map] at h
        have hu_eq : (a ⟨k, hk⟩).length = (a u).length := rfl
        rw [hu_eq] at h
        omega
      -- 1. loadArr R_S3 rB1 R_S2
      have hd_u : d (g₀ rB1 + k) = d₀ (g₀ rB1 + k) := hmo _ (by omega)
      set ga := Function.update (Function.update g R_ADDR (g₀ rB1 + k)) R_S3 (d₀ (g₀ rB1 + k))
      have s1 : ∀ coins τ, Execs (compile (loadArr R_S3 rB1 R_S2)) w x coins τ g d ga d 2 :=
        fun coins τ => by
          have h := execs_loadArr (dst := R_S3) (rBase := rB1) (rIdx := R_S2) (w := w) (τ₀ := τ)
            (x := x) (coins := coins) (g := g) (d := d) (by rw [hB1g, h2']; omega)
          simpa [hB1g, h2', hd_u, ga] using h
      -- 2. input R_S4 R_S1 (reads (a u).length)
      have hgetDeg : x.getD (ga R_S1) 0 = (a u).length := by
        simp only [ga, Function.update_of_ne (by decide : R_S1 ≠ R_S3),
          Function.update_of_ne (by decide : R_S1 ≠ R_ADDR), h1']
        exact encode_getD_deg a hk
      set gb := Function.update ga R_S4 (a u).length
      have s2 : ∀ coins τ, Execs (compile (.instr (.input R_S4 R_S1))) w x coins τ ga d gb d 1 :=
        fun coins τ => by
          have h := execs_input (dst := R_S4) (rAddr := R_S1) (w := w) (τ₀ := τ) (x := x) (coins := coins)
            (g := ga) (d := d) (by rw [hgetDeg]; omega)
          rw [hgetDeg] at h; exact h
      -- 3. incReg R_S1
      set gc := Function.update gb R_S1 (1 + (encodeChunks a k).length + 1)
      have s3 : ∀ coins τ, Execs (compile (incReg R_S1)) w x coins τ gb d gc d 1 :=
        fun coins τ => by
          have h := execs_incReg (r := R_S1) (w := w) (τ₀ := τ) (x := x) (coins := coins)
            (g := gb) (d := d) (by simp [gb, ga, hBaseG.2.2.1]) (by simp [gb, ga, h1']; omega)
          simpa [gb, ga, gc, h1'] using h
      -- 4. copyReg R_S5 R_YLEN
      set lenPos := yOff + 1 + (encodeChunks b k).length
      set gd := Function.update gc R_S5 lenPos
      have s4 : ∀ coins τ, Execs (compile (copyReg R_S5 R_YLEN)) w x coins τ gc d gd d 1 :=
        fun coins τ => by
          have h := execs_copyReg (dst := R_S5) (src := R_YLEN) (w := w) (τ₀ := τ) (x := x) (coins := coins)
            (g := gc) (d := d) (by simp [gc, gb, ga, hBaseG.2.2.2.2.1]) (by simp [gc, gb, ga, hyl']; omega)
          simpa [gc, gb, ga, gd, hyl', lenPos] using h
      -- 5. incReg R_YLEN
      set ge := Function.update gd R_YLEN (lenPos + 1)
      have s5 : ∀ coins τ, Execs (compile (incReg R_YLEN)) w x coins τ gd d ge d 1 :=
        fun coins τ => by
          have h := execs_incReg (r := R_YLEN) (w := w) (τ₀ := τ) (x := x) (coins := coins)
            (g := gd) (d := d) (by simp [gd, gc, gb, ga, hBaseG.2.2.1]) (by simp [gd, gc, gb, ga, hyl']; omega)
          simpa [gd, gc, gb, ga, ge, hyl', lenPos] using h
      -- 6. setZero R_S6; 7. setZero R_S7
      set gf := Function.update ge R_S6 0
      have s6 : ∀ coins τ, Execs (compile (setZero R_S6)) w x coins τ ge d gf d 1 :=
        fun coins τ => execs_setZero (r := R_S6) (w := w) (τ₀ := τ) (x := x) (coins := coins)
          (g := ge) (d := d) (by omega)
      set gg := Function.update gf R_S7 0
      have s7 : ∀ coins τ, Execs (compile (setZero R_S7)) w x coins τ gf d gg d 1 :=
        fun coins τ => execs_setZero (r := R_S7) (w := w) (τ₀ := τ) (x := x) (coins := coins)
          (g := gf) (d := d) (by omega)
      have hgg_low : ∀ r < R_S1, r ≠ R_YLEN → gg r = g₀ r := fun r hr hne => by
        simp only [gg, gf, ge, gd, gc, gb, ga,
          Function.update_of_ne (ne_lt_S1 R_S7 hr),
          Function.update_of_ne (ne_lt_S1 R_S6 hr),
          Function.update_of_ne hne,
          Function.update_of_ne (ne_lt_S1 R_S5 hr),
          Function.update_of_ne (ne_lt_S1 R_S1 hr),
          Function.update_of_ne (ne_lt_S1 R_S4 hr),
          Function.update_of_ne (ne_lt_S1 R_S3 hr),
          Function.update_of_ne (ne_lt_S1 R_ADDR hr)]
        exact hoth r hr hne
      have hBaseGG : BaseRegs n N L l_x gg := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.2.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.2.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.2.2.2.1)
          | (rw [hgg_low _ (by decide) (by decide)]; exact hBase0.2.2.2.2.2.2.2.2.2.2.2)
      -- 8. stmtEncodeInner
      have hd_arr : ∀ addr < 96 * n, d addr = d₀ addr := fun addr ha => hmo addr (by omega)
      have hgg_B1 : gg rB1 = g₀ rB1 := hgg_low rB1 hrB1 hrB1'
      have hgg_B2 : gg rB2 = g₀ rB2 := hgg_low rB2 hrB2 hrB2'
      have hgg_Th1 : gg rTh1 = g₀ rTh1 := hgg_low rTh1 hrTh1 hrTh1'
      have hgg_Th2 : gg rTh2 = g₀ rTh2 := hgg_low rTh2 hrTh2 hrTh2'
      obtain ⟨gh, d2, tin, htin, s8, hgh1, hgh6, hghYL, hghOth, hd2_in, hd2_out⟩ :=
        stmtEncodeInner_spec a ltDir rB1 rTh1 rB2 rTh2 hrTh1 hrB2 hrTh2 hrTh1' hrB2' hrTh2' hk
          (yBase := lenPos + 1) (g₀ := gg) (d₀ := d) hBaseGG hnN h100N (by rw [hgg_B2]; exact hB2le)
          (by have : (a ⟨k, hk⟩).length = (a u).length := rfl; omega)
          (by simp [gg, gf, ge, gd, gc]) (by simp [gg, gf, ge, gd, gc, gb, ga, h2'])
          (by simp [gg, gf, ge, gd, gc, gb, ga, hgg_B1, hd_u])
          (by simp [gg, gf, ge, gd, gc, gb]; rfl) (by simp [gg, gf]) (by simp [gg]) (by simp [gg, gf, ge])
      rw [hN_eq] at hd2_in hd2_out
      have hu_eq : (a ⟨k, hk⟩).length = (a u).length := rfl
      rw [hu_eq] at htin hgh1
      have hfilt_eq : (((a u).filter fun v =>
          decide (d (gg rB1 + k) < gg rTh1) && decide (d (gg rB2 + v.val) < gg rTh2) &&
          (if ltDir then decide (u < v) else decide (v < u))).map Fin.val) =
          (b u).map Fin.val := by
        congr 1; apply List.filter_congr; intro v _
        have hv1 : d (gg rB1 + k) = d₀ (g₀ rB1 + k) := by rw [hgg_B1]; exact hd_u
        have hv2 : d (gg rB2 + v.val) = d₀ (g₀ rB2 + v.val) := by
          rw [hgg_B2]; apply hd_arr; have := v.isLt; omega
        rw [hv1, hv2, hgg_Th1, hgg_Th2]
      change gh R_S6 = (((a u).filter fun v =>
          decide (d (gg rB1 + k) < gg rTh1) && decide (d (gg rB2 + v.val) < gg rTh2) &&
          (if ltDir then decide (u < v) else decide (v < u))).map Fin.val).length at hgh6
      change gh R_YLEN = lenPos + 1 + (((a u).filter fun v =>
          decide (d (gg rB1 + k) < gg rTh1) && decide (d (gg rB2 + v.val) < gg rTh2) &&
          (if ltDir then decide (u < v) else decide (v < u))).map Fin.val).length at hghYL
      change ∀ idx < (((a u).filter fun v =>
          decide (d (gg rB1 + k) < gg rTh1) && decide (d (gg rB2 + v.val) < gg rTh2) &&
          (if ltDir then decide (u < v) else decide (v < u))).map Fin.val).length,
          d2 (96 * N + (lenPos + 1) + idx) = (((a u).filter fun v =>
          decide (d (gg rB1 + k) < gg rTh1) && decide (d (gg rB2 + v.val) < gg rTh2) &&
          (if ltDir then decide (u < v) else decide (v < u))).map Fin.val).getD idx 0 at hd2_in
      change ∀ addr, ¬ (96 * N + (lenPos + 1) ≤ addr ∧ addr < 96 * N + (lenPos + 1) + (((a u).filter fun v =>
          decide (d (gg rB1 + k) < gg rTh1) && decide (d (gg rB2 + v.val) < gg rTh2) &&
          (if ltDir then decide (u < v) else decide (v < u))).map Fin.val).length) → d2 addr = d addr at hd2_out
      rw [hfilt_eq, List.length_map] at hgh6 hghYL hd2_in hd2_out
      -- 9. storeArr R_YBUF R_S5 R_S6 (backfill (b u).length at lenPos)
      have hgh_YB : gh R_YBUF = 96 * N := by
        rw [hghOth R_YBUF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBaseGG.2.2.2.2.2.2.2.2.2.2.1]
      have hgh_S5 : gh R_S5 = lenPos := by
        rw [hghOth R_S5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [gg, gf, ge, gd]
      set gi := Function.update gh R_ADDR (96 * N + lenPos)
      set d3 := Function.update d2 (96 * N + lenPos) (b u).length
      have s9 : ∀ coins τ, Execs (compile (storeArr R_YBUF R_S5 R_S6)) w x coins τ gh d2 gi d3 2 :=
        fun coins τ => by
          have h := execs_storeArr (rBase := R_YBUF) (rIdx := R_S5) (rVal := R_S6) (w := w) (τ₀ := τ)
            (x := x) (coins := coins) (g := gh) (d := d2) (by decide) (by rw [hgh_YB, hgh_S5]; omega)
          simpa [hgh_YB, hgh_S5, hgh6, gi, d3] using h
      -- 10. incReg R_S2
      have hgh_S2 : gh R_S2 = k := by
        rw [hghOth R_S2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [gg, gf, ge, gd, gc, gb, ga, h2']
      have hgh_ONE : gh R_ONE = 1 := by
        rw [hghOth R_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBaseGG.2.2.1]
      set gj := Function.update gi R_S2 (k + 1)
      have s10 : ∀ coins τ, Execs (compile (incReg R_S2)) w x coins τ gi d3 gj d3 1 :=
        fun coins τ => by
          have h := execs_incReg (r := R_S2) (w := w) (τ₀ := τ) (x := x) (coins := coins)
            (g := gi) (d := d3) (by simp [gi, hgh_ONE]) (by simp [gi, hgh_S2]; omega)
          simpa [gi, gj, hgh_S2] using h
      -- Combine body steps 1..10
      have hbody : ∀ coins τ, Execs (compile (seqList [
          loadArr R_S3 rB1 R_S2, .instr (.input R_S4 R_S1), incReg R_S1,
          copyReg R_S5 R_YLEN, incReg R_YLEN, setZero R_S6, setZero R_S7,
          stmtEncodeInner ltDir rTh1 rB2 rTh2, storeArr R_YBUF R_S5 R_S6, incReg R_S2]))
          w x coins τ g d gj d3 (2 + (1 + (1 + (1 + (1 + (1 + (1 + (tin + (2 + 1))))))))) :=
        fun coins τ =>
          execs_seq (s1 coins τ) (execs_seq (s2 coins _) (execs_seq (s3 coins _)
            (execs_seq (s4 coins _) (execs_seq (s5 coins _) (execs_seq (s6 coins _)
              (execs_seq (s7 coins _) (execs_seq (s8 coins _) (execs_seq (s9 coins _) (s10 coins _)))))))))
      have hgj_low : ∀ r < R_S1, r ≠ R_YLEN → gj r = g₀ r := fun r hr hne => by
        simp only [gj, gi, Function.update_of_ne (ne_lt_S1 R_S2 hr),
          Function.update_of_ne (ne_lt_S1 R_ADDR hr)]
        rw [hghOth r (ne_lt_S1 R_S1 hr) (ne_lt_S1 R_S6 hr) (ne_lt_S1 R_S7 hr)
          (ne_lt_S1 R_S8 hr) (ne_lt_S1 R_S9 hr) (ne_lt_S1 R_ADDR hr) hne]
        exact hgg_low r hr hne
      have ha_succ : (encodeChunks a (k + 1)).length = (encodeChunks a k).length + 1 + (a u).length := by
        rw [encodeChunks_succ a hk, List.length_append]
        simp [adjChunk]; omega
      have hbu_eq : (b ⟨k, hk⟩).length = (b u).length := rfl
      have hb_succ : (encodeChunks b (k + 1)).length = (encodeChunks b k).length + 1 + (b u).length := by
        rw [encodeChunks_succ b hk, List.length_append]
        simp only [adjChunk, List.length_cons, List.length_map, hbu_eq]; omega
      have hgj_S1 : gj R_S1 = 1 + (encodeChunks a (k + 1)).length := by
        simp only [gj, gi, Function.update_of_ne (by decide : R_S1 ≠ R_S2),
          Function.update_of_ne (by decide : R_S1 ≠ R_ADDR), hgh1, ha_succ]; omega
      have hgj_YL : gj R_YLEN = yOff + 1 + (encodeChunks b (k + 1)).length := by
        simp only [gj, gi, Function.update_of_ne (by decide : R_YLEN ≠ R_S2),
          Function.update_of_ne (by decide : R_YLEN ≠ R_ADDR), hghYL, hb_succ, lenPos]; omega
      have hd3_mem : ∀ idx < 1 + (encodeChunks b (k + 1)).length,
          d3 (96 * N + yOff + idx) = (n :: encodeChunks b (k + 1)).getD idx 0 := by
        intro idx hidx
        rw [hb_succ] at hidx
        rw [encodeChunks_succ b hk, ← List.cons_append]
        by_cases hlt1 : idx < 1 + (encodeChunks b k).length
        · have hne1 : 96 * N + yOff + idx ≠ 96 * N + lenPos := by dsimp only [lenPos]; omega
          simp only [d3, Function.update_of_ne hne1]
          rw [hd2_out _ (by dsimp only [lenPos]; omega), hmem idx hlt1]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp [adjChunk, hbu_eq]; omega),
            List.getElem_append_left (by simp; omega)]
        · by_cases heq1 : idx = 1 + (encodeChunks b k).length
          · subst heq1
            simp only [d3, show 96 * N + yOff + (1 + (encodeChunks b k).length) = 96 * N + lenPos by dsimp only [lenPos]; omega,
              Function.update_self]
            rw [List.getD_eq_getElem _ _ (by simp [adjChunk, hbu_eq]; omega),
              List.getElem_append_right (by simp)]
            have hsub : 1 + (encodeChunks b k).length - ((encodeChunks b k).length + 1) = 0 := by omega
            simp [adjChunk, hsub, u]
          · set j' := idx - (1 + (encodeChunks b k).length + 1)
            have hj'_lt : j' < (b u).length := by omega
            have hne1 : 96 * N + yOff + idx ≠ 96 * N + lenPos := by dsimp only [lenPos]; omega
            simp only [d3, Function.update_of_ne hne1]
            have haddr_eq : 96 * N + yOff + idx = 96 * N + (lenPos + 1) + j' := by dsimp only [lenPos, j']; omega
            rw [haddr_eq, hd2_in j' hj'_lt]
            rw [List.getD_eq_getElem _ _ (by simp; exact hj'_lt),
              List.getD_eq_getElem _ _ (by simp [adjChunk, hbu_eq]; omega),
              List.getElem_append_right (by simp; omega)]
            have hsub : idx - ((encodeChunks b k).length + 1) = j' + 1 := by dsimp only [j']; omega
            simp [adjChunk, hsub, u]
      have hd3_mo : ∀ addr, ¬ (96 * N + yOff ≤ addr ∧ addr < 96 * N + yOff + 1 + (encodeChunks b (k + 1)).length) →
          d3 addr = d₀ addr := by
        intro addr ha
        rw [hb_succ] at ha
        simp only [d3, Function.update_of_ne (show addr ≠ 96 * N + lenPos by dsimp only [lenPos]; omega)]
        rw [hd2_out addr (by dsimp only [lenPos]; omega)]
        exact hmo addr (by omega)
      have ha_mon : (encodeChunks a (k + 1)).length ≤ (encodeChunks a n).length := by
        have h := encodeChunks_len_le a (k := k + 1) (by omega)
        rw [encode_eq_cons_chunks, List.length_cons] at h; omega
      obtain ⟨g₁, d₁, tR, htR, hExR, hg1YL, hg1Low, hd1In, hd1Out⟩ :=
        ih (k + 1) gj d3 (by omega) hgj_S1 (by simp [gj]) hgj_YL hgj_low hd3_mem hd3_mo
      have hgj_Z : gj R_ZERO = 0 := by rw [hgj_low R_ZERO (by decide) (by decide), hZ]
      refine ⟨g₁, d₁, 1 + (2 + (1 + (1 + (1 + (1 + (1 + (1 + (tin + (2 + 1))))))))) + 1 + tR,
        by omega, fun coins τ₀ => execs_whileLt_step hlt_loop hgj_Z (hbody coins (τ₀ + 1)) (hExR coins _),
        hg1YL, hg1Low, hd1In, hd1Out⟩
  obtain ⟨g₁, d₁, tL, htL, hExL, hg1YL, hg1Low, hd1In, hd1Out⟩ :=
    hgo n 0 g4 d1 (by omega) (by simp [g4, g3, encodeChunks_zero]) (by simp [g4])
      (by simp [g4, g3, g2, encodeChunks_zero])
      (fun r hr hne => by
        simp [g4, g3, g2, g1, ne_lt_S1 R_S2 hr, ne_lt_S1 R_S1 hr, ne_lt_S1 R_ADDR hr, hne])
      (fun idx hidx => by
        simp only [encodeChunks_zero, List.length_nil, Nat.add_zero] at hidx
        have h0 : idx = 0 := by omega
        subst h0; simp [d1])
      (fun addr ha => by
        simp only [encodeChunks_zero, List.length_nil, Nat.add_zero] at ha
        simp [d1, show addr ≠ 96 * N + yOff by omega])
  have hEncN : (encodeChunks a n).length ≤ N := by
    have := encode_eq_cons_chunks a
    have hlen : N = 1 + (encodeChunks a n).length := by dsimp only [N]; rw [this, List.length_cons]; omega
    omega
  refine ⟨g₁, d₁, 2 + (1 + (1 + (1 + tL))), by omega,
    fun coins τ₀ => execs_seq (e1 coins τ₀) (execs_seq (e2 coins _) (execs_seq (e3 coins _)
      (execs_seq (e4 coins _) (hExL coins _)))),
    hg1YL, hg1Low, hd1In, hd1Out⟩

private def stmtBuildY (B : ℕ) : Stmt :=
  seqList [
    setZero R_YLEN,
    stmtEncodeFiltered true R_B1 R_TH1 R_B2 R_TH2,
    stmtEncodeFiltered true R_B2 R_TH2 R_B3 R_TH3,
    stmtEncodeFiltered false R_B3 R_TH3 R_B1 R_TH1,
    .instr (.op .add R_S1 R_YLEN R_TWO),
    stmtClog R_S2 R_S3 R_S1,
    .instr (.const R_S3 B),
    .instr (.op .mul R_S2 R_S2 R_S3),
    .instr (.op .shl R_MODP R_ONE R_S2)
  ]

private lemma stmtBuildY_spec {n B : ℕ} (hB : 1 ≤ B) (a : Fin n → List (Fin n))
    (hnN : n < (encode a).length)
    (z : RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1))
    (c1 c2 c3 : Fin 32) (j1 j2 j3 : Fin (Nat.clog 2 (n + 1) + 1))
    {g₀ d₀ : ℕ → ℕ}
    (hBase : BaseRegs n (encode a).length (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 ((encode a).length + 2) + 4) g₀)
    (hB1 : g₀ R_B1 = c1.val * n) (hB2 : g₀ R_B2 = (32 + c2.val) * n) (hB3 : g₀ R_B3 = (64 + c3.val) * n)
    (hTH1 : g₀ R_TH1 = 2 ^ j1.val) (hTH2 : g₀ R_TH2 = 2 ^ j2.val) (hTH3 : g₀ R_TH3 = 2 ^ j3.val)
    (hMemZ : ∀ (c : Fin 32) (u : Fin n),
      d₀ (c.val * n + u.val) = (z.1 c u).val ∧
      d₀ ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
      d₀ ((64 + c.val) * n + u.val) = (z.2.2 c u).val) :
    let N := (encode a).length
    let c_x := Nat.clog 2 (N + 2)
    let l_x := c_x + 4
    let w_q := D_of B * c_x
    let m1 : Fin n → Bool := fun u => decide ((z.1 c1 u).val < 2 ^ j1.val)
    let m2 : Fin n → Bool := fun u => decide ((z.2.1 c2 u).val < 2 ^ j2.val)
    let m3 : Fin n → Bool := fun u => decide ((z.2.2 c3 u).val < 2 ^ j3.val)
    let y :=
      encode (fun u => (a u).filter fun v => m1 u && m2 v && decide (u < v)) ++
      encode (fun u => (a u).filter fun v => m2 u && m3 v && decide (u < v)) ++
      encode (fun u => (a u).filter fun v => m3 u && m1 v && decide (v < u))
    ∃ g₁ d₁ dt, dt ≤ 60 * N + 10 * l_x + 50 ∧
      (∀ coins τ₀, Execs (compile (stmtBuildY B)) w_q (encode a) coins τ₀ g₀ d₀ g₁ d₁ dt) ∧
      g₁ R_YLEN = y.length ∧
      g₁ R_MODP = 2 ^ (B * Nat.clog 2 (y.length + 2)) ∧
      (∀ r < R_S1, r ≠ R_YLEN → r ≠ R_MODP → g₁ r = g₀ r) ∧
      (∀ idx < y.length, d₁ (96 * N + idx) = y.getD idx 0) ∧
      (∀ addr, ¬ (96 * N ≤ addr ∧ addr < 96 * N + y.length) → d₁ addr = d₀ addr) := by
  intro N c_x l_x w_q m1 m2 m3 y
  set L := Nat.clog 2 (n + 1) + 1
  obtain ⟨hcx2, hlx6, hL1, hL_lt, hN_pow, hB_lt, h2L_lt, hM_lt, _, hbig⟩ := word_bounds (N := N) hB hnN
  change 2 ≤ c_x at hcx2
  change 6 ≤ l_x at hlx6
  change 1 ≤ L at hL1
  change L < l_x at hL_lt
  change N + 2 ≤ 2 ^ c_x at hN_pow
  change B < 2 ^ w_q at hB_lt
  change 100 * N + ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) < 2 ^ w_q at hbig
  have h100N : 100 * N < 2 ^ w_q := by omega
  have hB1le : g₀ R_B1 + n ≤ 96 * n := by
    rw [hB1]; have := c1.isLt
    calc c1.val * n + n = (c1.val + 1) * n := by ring
      _ ≤ 96 * n := Nat.mul_le_mul_right n (by omega)
  have hB2le : g₀ R_B2 + n ≤ 96 * n := by
    rw [hB2]; have := c2.isLt
    calc (32 + c2.val) * n + n = (32 + c2.val + 1) * n := by ring
      _ ≤ 96 * n := Nat.mul_le_mul_right n (by omega)
  have hB3le : g₀ R_B3 + n ≤ 96 * n := by
    rw [hB3]; have := c3.isLt
    calc (64 + c3.val) * n + n = (64 + c3.val + 1) * n := by ring
      _ ≤ 96 * n := Nat.mul_le_mul_right n (by omega)
  -- Step 0: setZero R_YLEN
  set g1 := Function.update g₀ R_YLEN 0
  have s0 : ∀ coins τ, Execs (compile (setZero R_YLEN)) w_q (encode a) coins τ g₀ d₀ g1 d₀ 1 :=
    fun coins τ => execs_setZero (r := R_YLEN) (w := w_q) (τ₀ := τ) (x := encode a) (coins := coins)
      (g := g₀) (d := d₀) (by omega)
  have hg1_low : ∀ r < R_S1, r ≠ R_YLEN → g1 r = g₀ r := fun r _ hne => Function.update_of_ne hne _ _
  have hBase1 : BaseRegs n N L l_x g1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg1_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.2)
  set y1 := encode (fun u => (a u).filter fun v => m1 u && m2 v && decide (u < v))
  set y2 := encode (fun u => (a u).filter fun v => m2 u && m3 v && decide (u < v))
  set y3 := encode (fun u => (a u).filter fun v => m3 u && m1 v && decide (v < u))
  have hy1_le : y1.length ≤ N := encode_filter_len_le a _
  have hy2_le : y2.length ≤ N := encode_filter_len_le a _
  have hy3_le : y3.length ≤ N := encode_filter_len_le a _
  -- Step 1: encode y1
  obtain ⟨g2, d1, t1, ht1, s1, hg2YL, hg2Low, hd1In, hd1Out⟩ :=
    stmtEncodeFiltered_spec a true R_B1 R_TH1 R_B2 R_TH2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (yOff := 0) (g₀ := g1) (d₀ := d₀) hBase1 hnN h100N
      (by simp [g1, hB1le]) (by simp [g1, hB2le]) (by omega) (by simp [g1])
  have hy1_eq : encode (fun u => (a u).filter fun v =>
      decide (d₀ (g1 R_B1 + u.val) < g1 R_TH1) && decide (d₀ (g1 R_B2 + v.val) < g1 R_TH2) &&
      (if true then decide (u < v) else decide (v < u))) = y1 := by
    congr 1; funext u; apply List.filter_congr; intro v _
    simp only [g1, Function.update_of_ne (by decide : R_B1 ≠ R_YLEN),
      Function.update_of_ne (by decide : R_B2 ≠ R_YLEN),
      Function.update_of_ne (by decide : R_TH1 ≠ R_YLEN),
      Function.update_of_ne (by decide : R_TH2 ≠ R_YLEN),
      hB1, hB2, hTH1, hTH2, (hMemZ c1 u).1, (hMemZ c2 v).2.1, ↓reduceIte, m1, m2]
  rw [hy1_eq] at hg2YL hd1In hd1Out
  simp only [Nat.zero_add, Nat.add_zero] at hg2YL hd1In hd1Out
  have hg2_low : ∀ r < R_S1, r ≠ R_YLEN → g2 r = g₀ r := fun r hr hne => by
    rw [hg2Low r hr hne, hg1_low r hr hne]
  have hBase2 : BaseRegs n N L l_x g2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg2_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.2)
  have hd1_arr : ∀ addr < 96 * n, d1 addr = d₀ addr := fun addr ha => hd1Out addr (by omega)
  -- Step 2: encode y2
  obtain ⟨g3, d2, t2, ht2, s2, hg3YL, hg3Low, hd2In, hd2Out⟩ :=
    stmtEncodeFiltered_spec a true R_B2 R_TH2 R_B3 R_TH3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (yOff := y1.length) (g₀ := g2) (d₀ := d1) hBase2 hnN h100N
      (by rw [hg2_low R_B2 (by decide) (by decide)]; exact hB2le)
      (by rw [hg2_low R_B3 (by decide) (by decide)]; exact hB3le)
      (by omega) hg2YL
  have hy2_eq : encode (fun u => (a u).filter fun v =>
      decide (d1 (g2 R_B2 + u.val) < g2 R_TH2) && decide (d1 (g2 R_B3 + v.val) < g2 R_TH3) &&
      (if true then decide (u < v) else decide (v < u))) = y2 := by
    congr 1; funext u; apply List.filter_congr; intro v _
    rw [hg2_low R_B2 (by decide) (by decide), hg2_low R_B3 (by decide) (by decide),
      hg2_low R_TH2 (by decide) (by decide), hg2_low R_TH3 (by decide) (by decide)]
    rw [hd1_arr _ (by have := u.isLt; omega), hd1_arr _ (by have := v.isLt; omega),
      hB2, hB3, hTH2, hTH3, (hMemZ c2 u).2.1, (hMemZ c3 v).2.2]
    simp [m2, m3]
  rw [hy2_eq] at hg3YL hd2In hd2Out
  have hg3_low : ∀ r < R_S1, r ≠ R_YLEN → g3 r = g₀ r := fun r hr hne => by
    rw [hg3Low r hr hne, hg2_low r hr hne]
  have hBase3 : BaseRegs n N L l_x g3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg3_low _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.2)
  have hd2_arr : ∀ addr < 96 * n, d2 addr = d₀ addr := fun addr ha => by
    rw [hd2Out addr (by omega)]; exact hd1_arr addr ha
  -- Step 3: encode y3
  obtain ⟨g4, d3, t3, ht3, s3, hg4YL, hg4Low, hd3In, hd3Out⟩ :=
    stmtEncodeFiltered_spec a false R_B3 R_TH3 R_B1 R_TH1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (yOff := y1.length + y2.length) (g₀ := g3) (d₀ := d2) hBase3 hnN h100N
      (by rw [hg3_low R_B3 (by decide) (by decide)]; exact hB3le)
      (by rw [hg3_low R_B1 (by decide) (by decide)]; exact hB1le)
      (by omega) hg3YL
  have hy3_eq : encode (fun u => (a u).filter fun v =>
      decide (d2 (g3 R_B3 + u.val) < g3 R_TH3) && decide (d2 (g3 R_B1 + v.val) < g3 R_TH1) &&
      (if false then decide (u < v) else decide (v < u))) = y3 := by
    congr 1; funext u; apply List.filter_congr; intro v _
    rw [hg3_low R_B3 (by decide) (by decide), hg3_low R_B1 (by decide) (by decide),
      hg3_low R_TH3 (by decide) (by decide), hg3_low R_TH1 (by decide) (by decide)]
    rw [hd2_arr _ (by have := u.isLt; omega), hd2_arr _ (by have := v.isLt; omega),
      hB3, hB1, hTH3, hTH1, (hMemZ c3 u).2.2, (hMemZ c1 v).1]
    simp [m3, m1]
  rw [hy3_eq] at hg4YL hd3In hd3Out
  have hy_len : y.length = y1.length + y2.length + y3.length := by simp [y, y1, y2, y3]; omega
  rw [← hy_len] at hg4YL
  have hN_eq : (encode a).length = N := rfl
  rw [hN_eq] at ht1 ht2 ht3 hd1In hd1Out hd2In hd2Out hd3In hd3Out
  have hg4_low : ∀ r < R_S1, r ≠ R_YLEN → g4 r = g₀ r := fun r hr hne => by
    rw [hg4Low r hr hne, hg3_low r hr hne]
  -- Step 4..8: compute R_MODP = 2 ^ (B * Nat.clog 2 (y.length + 2))
  have hy_le3N : y.length ≤ 3 * N := by omega
  obtain ⟨hcy1, hcy_le⟩ := clog_y_le (N := N) (by omega) hy_le3N
  set c_y := Nat.clog 2 (y.length + 2)
  set w_p := B * c_y
  have hwp_le : w_p ≤ 2 * B * c_x := by
    have : c_y ≤ 2 * c_x := by omega
    calc B * c_y ≤ B * (2 * c_x) := Nat.mul_le_mul_left B this
      _ = 2 * B * c_x := by ring
  have h2cy_lt : 2 * 2 ^ c_y < 2 ^ w_q := by
    have h1 : 2 * 2 ^ c_y = 2 ^ (c_y + 1) := by rw [pow_succ]; ring
    have h2 : 40 * c_x ≤ w_q := Nat.mul_le_mul_right c_x (by dsimp only [D_of]; omega)
    rw [h1]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hwp_lt : w_p < 2 ^ w_q := by
    have h1 : w_p < 2 ^ w_p := Nat.lt_two_pow_self
    have h2 : w_p ≤ w_q := by
      have : 2 * B * c_x ≤ w_q := by
        have : 2 * B ≤ D_of B := by dsimp only [D_of]; omega
        calc 2 * B * c_x ≤ D_of B * c_x := Nat.mul_le_mul_right c_x this
          _ = w_q := rfl
      omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  have h2wp_lt : 2 ^ w_p < 2 ^ w_q := by
    apply Nat.pow_lt_pow_right (by omega)
    have h1 : 2 * B * c_x + 40 * c_x = w_q := by dsimp only [w_q, D_of]; ring
    omega
  set g5 := Function.update g4 R_S1 (y.length + 2)
  have s4 : ∀ coins τ, Execs (compile (.instr (.op .add R_S1 R_YLEN R_TWO))) w_q (encode a) coins τ g4 d3 g5 d3 1 :=
    fun coins τ => by
      have h2' : g4 R_TWO = 2 := by rw [hg4_low R_TWO (by decide) (by decide)]; exact hBase.2.2.2.1
      have h := execs_add (dst := R_S1) (r₁ := R_YLEN) (r₂ := R_TWO) (w := w_q) (τ₀ := τ)
        (x := encode a) (coins := coins) (g := g4) (d := d3) (by rw [hg4YL, h2']; omega)
      simpa [hg4YL, h2', g5] using h
  -- stmtClog R_S2 R_S3 R_S1 (independent of coins!)
  have s5_all : ∃ g6, (∀ coins τ, Execs (compile (stmtClog R_S2 R_S3 R_S1)) w_q (encode a) coins τ g5 d3 g6 d3 (4 * c_y + 4)) ∧
      g6 R_S2 = c_y ∧ (∀ r, r ≠ R_S2 → r ≠ R_S3 → g6 r = g5 r) := by
    have hZ5 : g5 R_ZERO = 0 := by
      simp only [g5, Function.update_of_ne (by decide : R_ZERO ≠ R_S1)]
      rw [hg4_low R_ZERO (by decide) (by decide)]; exact hBase.2.2.2.2.1
    have hO5 : g5 R_ONE = 1 := by
      simp only [g5, Function.update_of_ne (by decide : R_ONE ≠ R_S1)]
      rw [hg4_low R_ONE (by decide) (by decide)]; exact hBase.2.2.1
    have hS1_5 : g5 R_S1 = y.length + 2 := by simp [g5]
    obtain ⟨g6, hEx0, hS2_6, hS3_6, hOth6⟩ :=
      stmtClog_spec (rDst := R_S2) (rPow := R_S3) (rVal := R_S1) (w := w_q) (τ₀ := 0)
        (x := encode a) (coins := fun _ => false) (g₀ := g5) (d₀ := d3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hZ5 hO5 (by rw [hS1_5]; exact h2cy_lt)
    rw [hS1_5] at hEx0 hS2_6 hS3_6
    refine ⟨g6, fun coins τ => ?_, hS2_6, hOth6⟩
    obtain ⟨g6', hEx', hS2', hS3', hOth'⟩ :=
      stmtClog_spec (rDst := R_S2) (rPow := R_S3) (rVal := R_S1) (w := w_q) (τ₀ := τ)
        (x := encode a) (coins := coins) (g₀ := g5) (d₀ := d3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hZ5 hO5 (by rw [hS1_5]; exact h2cy_lt)
    rw [hS1_5] at hEx' hS2' hS3'
    have hgeq : g6' = g6 := by
      funext r
      by_cases h2 : r = R_S2
      · subst h2; rw [hS2', hS2_6]
      · by_cases h3 : r = R_S3
        · subst h3; rw [hS3', hS3_6]
        · rw [hOth' r h2 h3, hOth6 r h2 h3]
    rw [hgeq] at hEx'; exact hEx'
  obtain ⟨g6, s5, hg6_S2, hg6_oth⟩ := s5_all
  set g7 := Function.update g6 R_S3 B
  have s6 : ∀ coins τ, Execs (compile (.instr (.const R_S3 B))) w_q (encode a) coins τ g6 d3 g7 d3 1 :=
    fun coins τ => execs_const (dst := R_S3) (v := B) (w := w_q) (τ₀ := τ) (x := encode a) (coins := coins)
      (g := g6) (d := d3) hB_lt
  set g8 := Function.update g7 R_S2 w_p
  have s7 : ∀ coins τ, Execs (compile (.instr (.op .mul R_S2 R_S2 R_S3))) w_q (encode a) coins τ g7 d3 g8 d3 1 :=
    fun coins τ => by
      have h := execs_mul (dst := R_S2) (r₁ := R_S2) (r₂ := R_S3) (w := w_q) (τ₀ := τ)
        (x := encode a) (coins := coins) (g := g7) (d := d3) (by simp [g7, hg6_S2, show c_y * B = w_p by dsimp only [w_p]; ring, hwp_lt])
      simpa [g7, g8, hg6_S2, show c_y * B = w_p by dsimp only [w_p]; ring] using h
  set g9 := Function.update g8 R_MODP (2 ^ w_p)
  have hg8_ONE : g8 R_ONE = 1 := by
    simp only [g8, g7, Function.update_of_ne (by decide : R_ONE ≠ R_S2),
      Function.update_of_ne (by decide : R_ONE ≠ R_S3)]
    rw [hg6_oth R_ONE (by decide) (by decide)]
    simp only [g5, Function.update_of_ne (by decide : R_ONE ≠ R_S1)]
    rw [hg4_low R_ONE (by decide) (by decide)]; exact hBase.2.2.1
  have s8 : ∀ coins τ, Execs (compile (.instr (.op .shl R_MODP R_ONE R_S2))) w_q (encode a) coins τ g8 d3 g9 d3 1 :=
    fun coins τ => by
      have hshl : 1 <<< w_p = 2 ^ w_p := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hS2 : g8 R_S2 = w_p := by simp [g8]
      have h := execs_shl (dst := R_MODP) (r₁ := R_ONE) (r₂ := R_S2) (w := w_q) (τ₀ := τ)
        (x := encode a) (coins := coins) (g := g8) (d := d3) (by rw [hg8_ONE, hS2, hshl]; exact h2wp_lt)
      rw [hg8_ONE, hS2, hshl] at h; exact h
  refine ⟨g9, d3, 1 + (t1 + (t2 + (t3 + (1 + ((4 * c_y + 4) + (1 + (1 + 1))))))), by omega,
    fun coins τ₀ => by
      unfold stmtBuildY seqList
      exact execs_seq (s0 coins τ₀) (execs_seq (s1 coins _) (execs_seq (s2 coins _) (execs_seq (s3 coins _)
        (execs_seq (s4 coins _) (execs_seq (s5 coins _) (execs_seq (s6 coins _)
          (execs_seq (s7 coins _) (s8 coins _)))))))),
    ?_, by simp [g9], ?_, ?_, ?_⟩
  · simp only [g9, g8, g7, Function.update_of_ne (by decide : R_YLEN ≠ R_MODP),
      Function.update_of_ne (by decide : R_YLEN ≠ R_S2),
      Function.update_of_ne (by decide : R_YLEN ≠ R_S3)]
    rw [hg6_oth R_YLEN (by decide) (by decide)]
    simp only [g5, Function.update_of_ne (by decide : R_YLEN ≠ R_S1), hg4YL]
  · intro r hr hyl hmod
    simp only [g9, g8, g7, Function.update_of_ne hmod,
      Function.update_of_ne (ne_lt_S1 R_S2 hr),
      Function.update_of_ne (ne_lt_S1 R_S3 hr)]
    rw [hg6_oth r (ne_lt_S1 R_S2 hr) (ne_lt_S1 R_S3 hr)]
    simp only [g5, Function.update_of_ne (ne_lt_S1 R_S1 hr)]
    exact hg4_low r hr hyl
  · intro idx hidx
    rw [hy_len] at hidx
    have hy_eq : y = (y1 ++ y2) ++ y3 := rfl
    by_cases h1 : idx < y1.length
    · rw [hd3Out _ (by omega), hd2Out _ (by omega), hd1In idx h1]
      rw [hy_eq, List.append_assoc]
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left h1]
    · by_cases h2 : idx < y1.length + y2.length
      · rw [hd3Out _ (by omega)]
        have haddr : 96 * N + idx = 96 * N + y1.length + (idx - y1.length) := by omega
        rw [haddr, hd2In (idx - y1.length) (by omega)]
        rw [hy_eq]
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      · have haddr : 96 * N + idx = 96 * N + (y1.length + y2.length) + (idx - (y1.length + y2.length)) := by omega
        rw [haddr, hd3In (idx - (y1.length + y2.length)) (by omega)]
        rw [hy_eq]
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        congr 1; simp
  · intro addr ha
    rw [hy_len] at ha
    rw [hd3Out addr (by omega), hd2Out addr (by omega), hd1Out addr (by omega)]

/-! ### 4.5 Phase 2b (`stmtRepLoop`): Adaptive Repetition, Exact Binomial Law, and Chebyshev -/

private lemma bitAvg_prefix_ge {m : ℕ}
    (stop : (Fin m → Bool) → ℕ) (hstop_le : ∀ r, stop r ≤ m)
    (hpref : ∀ r₁ r₂, (∀ i : Fin m, i.val < stop r₁ → r₁ i = r₂ i) → stop r₂ = stop r₁)
    (F : (Fin m → Bool) → ℝ) (val : (Fin m → Bool) → ℝ)
    (hval_pref : ∀ r₁ r₂, (∀ i : Fin m, i.val < stop r₁ → r₁ i = r₂ i) → val r₂ = val r₁)
    (hcont : ∀ r₀ : Fin m → Bool,
      val r₀ ≤ bitAvg (m - stop r₀) (fun suf =>
        F (fun idx => if h : idx.val < stop r₀ then r₀ idx
          else suf ⟨idx.val - stop r₀, by have := hstop_le r₀; omega⟩))) :
    bitAvg m val ≤ bitAvg m F := by
  let out : (Fin m → Bool) → (Fin m → Bool) := fun r i => if i.val < stop r then r i else false
  let cont : (Fin m → Bool) → (k : ℕ) → (Fin (m - k) → Bool) → ℝ := fun pre k suf =>
    if hk : k ≤ m then
      F (fun idx => if h : idx.val < k then pre idx else suf ⟨idx.val - k, by omega⟩)
    else 0
  have h1 := bitAvg_stopping_ge (α := Fin m → Bool) stop hstop_le out
    (fun r₁ r₂ hag => by
      have hs := hpref r₁ r₂ hag
      refine ⟨hs, ?_⟩
      funext i
      simp only [out, hs]
      split_ifs with hi
      · exact (hag i hi).symm
      · rfl)
    cont val
    (fun pre k hk ⟨r₀, hsk, hor⟩ => by
      subst hsk
      have hagree : ∀ i : Fin m, i.val < stop r₀ → r₀ i = out r₀ i := fun i hi => by simp [out, hi]
      have hveq : val pre = val r₀ := by rw [← hor]; exact hval_pref r₀ (out r₀) hagree
      rw [hveq]
      have hceq : cont pre (stop r₀) = fun suf =>
          F (fun idx => if h : idx.val < stop r₀ then r₀ idx
            else suf ⟨idx.val - stop r₀, by have := hstop_le r₀; omega⟩) := by
        funext suf
        simp only [cont, hk, ↓reduceDIte]
        congr 1; funext idx
        split_ifs with hi
        · rw [← hor]; simp [out, hi]
        · rfl
      rw [hceq]
      exact hcont r₀)
  have hLHS : bitAvg m (fun r => val (out r)) = bitAvg m val := by
    congr 1; funext r
    exact hval_pref r (out r) (fun i hi => by simp [out, hi])
  have hRHS : bitAvg m (fun r => cont (out r) (stop r)
      (fun j => r ⟨stop r + j.val, by have := hstop_le r; omega⟩)) = bitAvg m F := by
    congr 1; funext r
    simp only [cont, hstop_le r, ↓reduceDIte]
    congr 1; funext idx
    split_ifs with hi
    · simp [out, hi]
    · congr 1; ext; dsimp only; omega
  rw [hLHS, hRHS] at h1
  exact h1

private lemma bitAvg_prefix_eq {m : ℕ}
    (stop : (Fin m → Bool) → ℕ) (hstop_le : ∀ r, stop r ≤ m)
    (hpref : ∀ r₁ r₂, (∀ i : Fin m, i.val < stop r₁ → r₁ i = r₂ i) → stop r₂ = stop r₁)
    (F : (Fin m → Bool) → ℝ) (val : (Fin m → Bool) → ℝ)
    (hval_pref : ∀ r₁ r₂, (∀ i : Fin m, i.val < stop r₁ → r₁ i = r₂ i) → val r₂ = val r₁)
    (hcont : ∀ r₀ : Fin m → Bool,
      bitAvg (m - stop r₀) (fun suf =>
        F (fun idx => if h : idx.val < stop r₀ then r₀ idx
          else suf ⟨idx.val - stop r₀, by have := hstop_le r₀; omega⟩)) = val r₀) :
    bitAvg m F = bitAvg m val := by
  apply le_antisymm
  · have h := bitAvg_prefix_ge stop hstop_le hpref (fun r => -F r) (fun r => -val r)
      (fun r₁ r₂ hag => by rw [hval_pref r₁ r₂ hag])
      (fun r₀ => by
        have hneg : bitAvg (m - stop r₀) (fun suf => -F (fun idx => if h : idx.val < stop r₀ then r₀ idx
            else suf ⟨idx.val - stop r₀, by have := hstop_le r₀; omega⟩)) =
            -bitAvg (m - stop r₀) (fun suf => F (fun idx => if h : idx.val < stop r₀ then r₀ idx
              else suf ⟨idx.val - stop r₀, by have := hstop_le r₀; omega⟩)) := by
          unfold bitAvg; simp [Finset.sum_neg_distrib, neg_div]
        rw [hneg, hcont r₀])
    have hL : bitAvg m (fun r => -val r) = -bitAvg m val := by
      unfold bitAvg; simp [Finset.sum_neg_distrib, neg_div]
    have hR : bitAvg m (fun r => -F r) = -bitAvg m F := by
      unfold bitAvg; simp [Finset.sum_neg_distrib, neg_div]
    linarith
  · exact bitAvg_prefix_ge stop hstop_le hpref F val hval_pref (fun r₀ => le_of_eq (hcont r₀).symm)

private lemma run_coin_eq {p : Program} {w : ℕ} {y : List ℕ} {c₁ c₂ : ℕ → Bool} :
    ∀ m s, (∀ i, s.time ≤ i → i < s.time + m → c₁ i = c₂ i) →
      run p w y c₁ m s = run p w y c₂ m s := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro s hc
    simp only [run]
    have hstep : step p w y c₁ s = step p w y c₂ s := by
      unfold step
      cases p[s.pc]? with
      | none => rfl
      | some instr =>
        cases instr <;> try rfl
        simp [hc s.time (le_refl _) (by omega)]
    rw [hstep]
    cases hs : step p w y c₂ s with
    | inl b => rfl
    | inr s' =>
      have ht' : s'.time = s.time + 1 := step_time_eq hs
      exact ih s' (fun i h1 h2 => hc i (by omega) (by omega))

private lemma execs_time_shift {P : Program} {w : ℕ} {x : List ℕ}
    {c₁ c₂ : ℕ → Bool} {τ₁ τ₂ : ℕ} {g₀ d₀ g₁ d₁ : ℕ → ℕ} {dt : ℕ}
    (hEx : Execs P w x c₁ τ₁ g₀ d₀ g₁ d₁ dt)
    (hcoin : ∀ i < dt, c₁ (τ₁ + i) = c₂ (τ₂ + i)) :
    Execs P w x c₂ τ₂ g₀ d₀ g₁ d₁ dt := by
  obtain ⟨f, hf0, hfe, hstep⟩ := hEx
  have htime : ∀ i ≤ dt, (f i).time = τ₁ + i := by
    intro i
    induction i with
    | zero => intro _; rw [hf0]; simp
    | succ i ih =>
      intro hi
      have hst := (hstep i (by omega)).2
      have := step_time_eq hst
      rw [this, ih (by omega)]; omega
  let f' : ℕ → State := fun i => ⟨τ₂ + i, (f i).pc, (f i).reg, (f i).mem⟩
  refine ⟨f', ?_, ?_, ?_⟩
  · simp [f', hf0]
  · simp [f', hfe]
  · intro i hi
    obtain ⟨hpc, hst⟩ := hstep i hi
    refine ⟨hpc, ?_⟩
    have hti := htime i (by omega)
    have hti1 := htime (i + 1) (by omega)
    unfold step at hst ⊢
    dsimp only [f'] at ⊢
    cases hget : P[(f i).pc]? with
    | none => rw [hget] at hst; simp at hst
    | some instr =>
      rw [hget] at hst
      cases instr with
      | halt b => simp at hst
      | const d v =>
        simp only [Sum.inr.injEq] at hst ⊢; rw [← hst]; simp only [State.mk.injEq, and_true]; omega
      | op o d a b =>
        simp only [Sum.inr.injEq] at hst ⊢; rw [← hst]; simp only [State.mk.injEq, and_true]; omega
      | load d a =>
        simp only [Sum.inr.injEq] at hst ⊢; rw [← hst]; simp only [State.mk.injEq, and_true]; omega
      | store a v =>
        simp only [Sum.inr.injEq] at hst ⊢; rw [← hst]; simp only [State.mk.injEq, and_true]; omega
      | input d a =>
        simp only [Sum.inr.injEq] at hst ⊢; rw [← hst]; simp only [State.mk.injEq, and_true]; omega
      | random d =>
        simp only [Sum.inr.injEq] at hst ⊢
        rw [← hst, hti, hcoin i hi]
        simp only [State.mk.injEq, and_true]; omega
      | jumpIfZero a l =>
        simp only [Sum.inr.injEq] at hst ⊢; rw [← hst]; simp only [State.mk.injEq, and_true]; omega
      | jumpIfLt a b l =>
        simp only [Sum.inr.injEq] at hst ⊢; rw [← hst]; simp only [State.mk.injEq, and_true]; omega

private def stmtRepBody (p : Program) : Stmt :=
  seqList [
    resetPRegs p,
    .raw (simProg p),
    .instr (.op .add R_VOTES R_VOTES R_PRES),
    .instr (.op .add R_PBASE R_PBASE R_MODP),
    incReg R_REP
  ]

private def stmtRepWhile (p : Program) : Stmt :=
  .whileLt R_REP R_M (stmtRepBody p)

private def stmtRepLoop (p : Program) : Stmt :=
  seqList [
    setZero R_REP,
    setZero R_VOTES,
    stmtRepWhile p,
    .ifLt R_HALF R_VOTES (copyReg R_ANS R_ONE) .skip
  ]

private abbrev repStepCap (p : Program) (T : ℕ → ℕ) (N : ℕ) : ℕ :=
  regCount p + 5 * T (3 * N) + 10

private abbrev repLoopCap (p : Program) (T : ℕ → ℕ) (N l_x : ℕ) : ℕ :=
  M_val l_x * repStepCap p T N + 10

private lemma binAvg_congr {m : ℕ} {p : ℝ} {f g : ℕ → ℝ} (h : ∀ k ≤ m, f k = g k) :
    binAvg m p f = binAvg m p g := by
  induction m generalizing f g with
  | zero => exact h 0 (le_refl 0)
  | succ m ih =>
    simp only [binAvg]
    rw [ih (fun k hk => h (k + 1) (by omega)), ih (fun k hk => h k (by omega))]

private lemma binAvg_complement (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    binAvg m (1 - p) (fun k => f (m - k)) = binAvg m p f := by
  induction m generalizing f with
  | zero => simp [binAvg]
  | succ m ih =>
    simp only [binAvg]
    have h1 : binAvg m (1 - p) (fun k => f (m + 1 - (k + 1))) = binAvg m p f := by
      simpa [Nat.succ_sub_succ_eq_sub] using ih f
    have h2 : binAvg m (1 - p) (fun k => f (m + 1 - k)) = binAvg m p (fun k => f (k + 1)) := by
      have hcg : binAvg m (1 - p) (fun k => f (m + 1 - k)) =
          binAvg m (1 - p) (fun k => f (m - k + 1)) :=
        binAvg_congr (fun k hk => by congr 1; omega)
      rw [hcg]; exact ih (fun k => f (k + 1))
    rw [h1, h2]; ring

private lemma stmtRepBody_spec {p : Program} {B n N : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (hnN : n < N) {x y : List ℕ}
    (hyLen : y.length ≤ 3 * N) (hHalts : ∀ r : Fin (T y.length) → Bool,
      (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome)
    {base rep votes : ℕ} {g₀ d₀ : ℕ → ℕ}
    (hBase : BaseRegs n N (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 (N + 2) + 4) g₀)
    (hYL : g₀ R_YLEN = y.length)
    (hMOD : g₀ R_MODP = 2 ^ (B * Nat.clog 2 (y.length + 2)))
    (hPB : g₀ R_PBASE = base)
    (hRep : g₀ R_REP = rep) (hRepLt : rep < M_val (Nat.clog 2 (N + 2) + 4))
    (hVotes : g₀ R_VOTES = votes) (hVotesLe : votes ≤ rep)
    (hYdisj : 96 * N + y.length ≤ base)
    (hPbase : base + 2 ^ (B * Nat.clog 2 (y.length + 2)) < 2 ^ (D_of B * Nat.clog 2 (N + 2)))
    (hYmem : ∀ i < y.length, d₀ (96 * N + i) = y.getD i 0)
    (hPmem : ∀ a < 2 ^ (B * Nat.clog 2 (y.length + 2)), d₀ (base + a) = 0)
    (coins : ℕ → Bool) (τ₀ : ℕ) :
    let w_p := B * Nat.clog 2 (y.length + 2)
    let w_q := D_of B * Nat.clog 2 (N + 2)
    let r_p : Fin (T y.length) → Bool := fun i => coins (τ₀ + regCount p + 5 * i.val)
    let b_p : Bool := (run p w_p y (coinsOf r_p) (T y.length) (init y.length)).get (hHalts r_p)
    ∃ g₁ d₁ dt, dt ≤ regCount p + 5 * T (3 * N) + 5 ∧
      Execs (compile (stmtRepBody p)) w_q x coins τ₀ g₀ d₀ g₁ d₁ dt ∧
      g₁ R_REP = rep + 1 ∧
      g₁ R_VOTES = votes + b_p.toNat ∧
      g₁ R_PBASE = base + 2 ^ w_p ∧
      (∀ r < P_OFF, r ≠ R_REP → r ≠ R_VOTES → r ≠ R_PBASE → r ≠ R_PRES →
        r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → g₁ r = g₀ r) ∧
      (∀ addr, ¬ (base ≤ addr ∧ addr < base + 2 ^ w_p) → d₁ addr = d₀ addr) := by
  intro w_p w_q r_p b_p
  set c_x := Nat.clog 2 (N + 2)
  set l_x := c_x + 4
  set L := Nat.clog 2 (n + 1) + 1
  obtain ⟨hcx2, hlx6, hL1, hL_lt, hN_pow, _, _, hM_lt, _, hbig⟩ := word_bounds (N := N) hB hnN
  change 2 ≤ c_x at hcx2
  change M_val l_x < 2 ^ w_q at hM_lt
  change 100 * N + ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) < 2 ^ w_q at hbig
  obtain ⟨hcy1, hcy_le⟩ := clog_y_le (N := N) (by omega) hyLen
  have hwp1 : 1 ≤ w_p := Nat.mul_pos (by omega) (by omega)
  have hwp_le : w_p ≤ 2 * B * c_x := by
    have : Nat.clog 2 (y.length + 2) ≤ 2 * c_x := by omega
    calc B * Nat.clog 2 (y.length + 2) ≤ B * (2 * c_x) := Nat.mul_le_mul_left B this
      _ = 2 * B * c_x := by ring
  have hwpq : w_p ≤ w_q := by
    have : 2 * B * c_x + 40 * c_x = w_q := by dsimp only [w_q, D_of]; ring
    omega
  have h2wp : 2 * 2 ^ w_p < 2 ^ w_q := by
    have h1 : 2 * 2 ^ w_p = 2 ^ (w_p + 1) := by rw [pow_succ]; ring
    have h2 : 2 * B * c_x + 40 * c_x = w_q := by dsimp only [w_q, D_of]; ring
    rw [h1]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hylen_lt : y.length < 2 ^ w_p := by
    have h1 : y.length + 2 ≤ 2 ^ Nat.clog 2 (y.length + 2) := Nat.le_pow_clog (by omega) _
    have h2 : Nat.clog 2 (y.length + 2) ≤ w_p := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : 2 ^ Nat.clog 2 (y.length + 2) ≤ 2 ^ w_p := Nat.pow_le_pow_right (by omega) h2
    omega
  have hylen_wq : y.length < 2 ^ w_q := by omega
  -- 1. resetPRegs p
  obtain ⟨g1, s1, h1Low, h1P⟩ := resetPRegs_spec (p := p) (w := w_q) (τ₀ := τ₀) (x := x)
    (coins := coins) (g₀ := g₀) (d₀ := d₀) hBase.2.2.2.2.1 (by rw [hYL]; exact hylen_wq)
  rw [hYL] at h1P
  -- 2. simProg p
  have hrun_eq : run p w_p y (fun m => coins (τ₀ + regCount p + 5 * m)) (T y.length) (init y.length) = some b_p := by
    have hceq : run p w_p y (fun m => coins (τ₀ + regCount p + 5 * m)) (T y.length) (init y.length) =
        run p w_p y (coinsOf r_p) (T y.length) (init y.length) := by
      apply run_coin_eq
      intro i _ hi
      simp only [init, Nat.zero_add] at hi
      simp [coinsOf, r_p, hi]
    rw [hceq]
    exact (Option.some_get (hHalts r_p)).symm
  obtain ⟨g2, d2, dts, hdts, s2, h2Res, h2Low, h2Mem⟩ :=
    simProg_spec hwp1 hwpq h2wp (x := x) (coins := coins) (τ₀ := τ₀ + regCount p)
      (g₀ := g1) (d₀ := d₀) hylen_lt
      (by rw [h1Low R_ZERO (by decide)]; exact hBase.2.2.2.2.1)
      (by rw [h1Low R_YLEN (by decide)]; exact hYL)
      (by rw [h1Low R_MODP (by decide)]; exact hMOD)
      (by rw [h1Low R_YBUF (by decide), hBase.2.2.2.2.2.2.2.2.2.2.1]; omega)
      (by rw [h1Low R_YBUF (by decide), h1Low R_PBASE (by decide), hBase.2.2.2.2.2.2.2.2.2.2.1, hPB]; exact hYdisj)
      (by rw [h1Low R_PBASE (by decide), hPB]; exact hPbase)
      (fun i hi => by rw [h1Low R_YBUF (by decide), hBase.2.2.2.2.2.2.2.2.2.2.1]; exact hYmem i hi)
      h1P
      (fun a ha => by rw [h1Low R_PBASE (by decide), hPB]; exact hPmem a ha)
      hrun_eq
  rw [h1Low R_PBASE (by decide), hPB] at h2Mem
  have h2_low : ∀ r < P_OFF, r ≠ R_PRES → r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → g2 r = g₀ r :=
    fun r hr h1' h2' h3' h4' => by rw [h2Low r hr h1' h2' h3' h4', h1Low r hr]
  -- 3. add R_VOTES R_VOTES R_PRES
  have h2V : g2 R_VOTES = votes := by rw [h2_low R_VOTES (by decide) (by decide) (by decide) (by decide) (by decide), hVotes]
  have hb_le : b_p.toNat ≤ 1 := by cases b_p <;> decide
  set g3 := Function.update g2 R_VOTES (votes + b_p.toNat)
  have s3 := execs_add (dst := R_VOTES) (r₁ := R_VOTES) (r₂ := R_PRES) (w := w_q)
    (τ₀ := τ₀ + regCount p + dts) (x := x) (coins := coins) (g := g2) (d := d2) (by rw [h2V, h2Res]; omega)
  rw [h2V, h2Res] at s3
  -- 4. add R_PBASE R_PBASE R_MODP
  have h3PB : g3 R_PBASE = base := by
    simp only [g3, Function.update_of_ne (by decide : R_PBASE ≠ R_VOTES)]
    rw [h2_low R_PBASE (by decide) (by decide) (by decide) (by decide) (by decide), hPB]
  have h3MOD : g3 R_MODP = 2 ^ w_p := by
    simp only [g3, Function.update_of_ne (by decide : R_MODP ≠ R_VOTES)]
    rw [h2_low R_MODP (by decide) (by decide) (by decide) (by decide) (by decide), hMOD]
  set g4 := Function.update g3 R_PBASE (base + 2 ^ w_p)
  have s4 := execs_add (dst := R_PBASE) (r₁ := R_PBASE) (r₂ := R_MODP) (w := w_q)
    (τ₀ := τ₀ + regCount p + dts + 1) (x := x) (coins := coins) (g := g3) (d := d2)
    (by rw [h3PB, h3MOD]; exact hPbase)
  rw [h3PB, h3MOD] at s4
  -- 5. incReg R_REP
  have h4ONE : g4 R_ONE = 1 := by
    simp only [g4, g3, Function.update_of_ne (by decide : R_ONE ≠ R_PBASE),
      Function.update_of_ne (by decide : R_ONE ≠ R_VOTES)]
    rw [h2_low R_ONE (by decide) (by decide) (by decide) (by decide) (by decide), hBase.2.2.1]
  have h4REP : g4 R_REP = rep := by
    simp only [g4, g3, Function.update_of_ne (by decide : R_REP ≠ R_PBASE),
      Function.update_of_ne (by decide : R_REP ≠ R_VOTES)]
    rw [h2_low R_REP (by decide) (by decide) (by decide) (by decide) (by decide), hRep]
  set g5 := Function.update g4 R_REP (rep + 1)
  have s5 := execs_incReg (r := R_REP) (w := w_q) (τ₀ := τ₀ + regCount p + dts + 2)
    (x := x) (coins := coins) (g := g4) (d := d2) h4ONE (by rw [h4REP]; omega)
  rw [h4REP] at s5
  have hTy_le : T y.length ≤ T (3 * N) := hMono hyLen
  have hEx : Execs (compile (stmtRepBody p)) w_q x coins τ₀ g₀ d₀ g5 d2 (regCount p + (dts + (1 + (1 + 1)))) := by
    unfold stmtRepBody seqList
    exact execs_seq s1 (execs_seq (by simpa [compile] using s2) (execs_seq s3 (execs_seq s4 s5)))
  refine ⟨g5, d2, regCount p + (dts + (1 + (1 + 1))), by omega, hEx,
    by simp [g5], by simp [g5, g4, g3], by simp [g5, g4], ?_, h2Mem⟩
  intro r hr hrep' hvot' hpb' hpr' ht1' ht2' ht3'
  simp only [g5, g4, g3, Function.update_of_ne hrep', Function.update_of_ne hpb', Function.update_of_ne hvot']
  exact h2_low r hr hpr' ht1' ht2' ht3'

private lemma stmtRepWhile_exec {p : Program} {B n N : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (hnN : n < N) {x y : List ℕ}
    (hyLen : y.length ≤ 3 * N) (hHalts : ∀ r : Fin (T y.length) → Bool,
      (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome) :
    ∀ rem rep votes base (g₀ d₀ : ℕ → ℕ) (coins : ℕ → Bool) (τ₀ : ℕ),
      let w_p := B * Nat.clog 2 (y.length + 2)
      let w_q := D_of B * Nat.clog 2 (N + 2)
      rep + rem = M_val (Nat.clog 2 (N + 2) + 4) →
      votes ≤ rep →
      BaseRegs n N (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 (N + 2) + 4) g₀ →
      g₀ R_YLEN = y.length →
      g₀ R_MODP = 2 ^ w_p →
      g₀ R_PBASE = base →
      g₀ R_REP = rep →
      g₀ R_VOTES = votes →
      96 * N + y.length ≤ base →
      base + rem * 2 ^ w_p < 2 ^ w_q →
      (∀ i < y.length, d₀ (96 * N + i) = y.getD i 0) →
      (∀ a, base ≤ a → d₀ a = 0) →
      ∃ g₁ d₁ dt, dt ≤ rem * repStepCap p T N + 2 ∧
        Execs (compile (stmtRepWhile p)) w_q x coins τ₀ g₀ d₀ g₁ d₁ dt ∧
        g₁ R_REP = M_val (Nat.clog 2 (N + 2) + 4) ∧
        g₁ R_PBASE = base + rem * 2 ^ w_p ∧
        votes ≤ g₁ R_VOTES ∧ g₁ R_VOTES ≤ votes + rem ∧
        (∀ r < P_OFF, r ≠ R_REP → r ≠ R_VOTES → r ≠ R_PBASE → r ≠ R_PRES →
          r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → g₁ r = g₀ r) ∧
        (∀ addr, ¬ (base ≤ addr ∧ addr < base + rem * 2 ^ w_p) → d₁ addr = d₀ addr) := by
  intro rem
  induction rem with
  | zero =>
    intro rep votes base g₀ d₀ coins τ₀ w_p w_q hrr hvr hBase _ _ hPB hRep hVotes _ _ _ _
    have hge : g₀ R_M ≤ g₀ R_REP := by rw [hBase.2.2.2.2.2.2.2.2.2.1, hRep]; omega
    exact ⟨g₀, d₀, 2, by omega, execs_whileLt_exit hge hBase.2.2.2.2.1, by omega, by simpa using hPB,
      by omega, by omega, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    intro rep votes base g₀ d₀ coins τ₀ w_p w_q hrr hvr hBase hYL hMOD hPB hRep hVotes hYdisj hPbase hYmem hPmem
    have hlt : g₀ R_REP < g₀ R_M := by rw [hRep, hBase.2.2.2.2.2.2.2.2.2.1]; omega
    have hPb1 : base + 2 ^ w_p < 2 ^ w_q := by
      have : (rem + 1) * 2 ^ w_p = rem * 2 ^ w_p + 2 ^ w_p := by ring
      omega
    obtain ⟨ga, da, dta, hdta, hExA, haRep, haVotes, haPB, haLow, haMem⟩ :=
      stmtRepBody_spec hB hMono hnN hyLen hHalts hBase hYL hMOD hPB hRep (by omega) hVotes hvr
        hYdisj hPb1 hYmem (fun a _ => hPmem (base + a) (by omega)) coins (τ₀ + 1)
    change ga R_PBASE = base + 2 ^ w_p at haPB
    change ∀ addr, ¬ (base ≤ addr ∧ addr < base + 2 ^ w_p) → da addr = d₀ addr at haMem
    set b1 := (run p w_p y (coinsOf (fun i : Fin (T y.length) => coins (τ₀ + 1 + regCount p + 5 * i.val)))
        (T y.length) (init y.length)).get (hHalts _)
    change ga R_VOTES = votes + b1.toNat at haVotes
    have hBaseA : BaseRegs n N (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 (N + 2) + 4) ga := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.2)
    have hb1_le : b1.toNat ≤ 1 := by cases b1 <;> decide
    have hPbase' : base + 2 ^ w_p + rem * 2 ^ w_p < 2 ^ w_q := by
      have : base + (rem + 1) * 2 ^ w_p = base + 2 ^ w_p + rem * 2 ^ w_p := by ring
      omega
    obtain ⟨g₁, d₁, dtr, hdtr, hExR, h1Rep, h1PB, h1Vlo, h1Vhi, h1Low, h1Mem⟩ :=
      ih (rep + 1) (ga R_VOTES) (base + 2 ^ w_p) ga da coins (τ₀ + (1 + dta + 1))
        (by omega) (by rw [haVotes]; omega) hBaseA
        (by rw [haLow R_YLEN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hYL])
        (by rw [haLow R_MODP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMOD])
        haPB haRep rfl (by omega) hPbase'
        (fun i hi => by rw [haMem _ (by omega)]; exact hYmem i hi)
        (fun a ha => by rw [haMem a (by omega)]; exact hPmem a (by omega))
    change g₁ R_PBASE = base + 2 ^ w_p + rem * 2 ^ w_p at h1PB
    change ∀ addr, ¬ (base + 2 ^ w_p ≤ addr ∧ addr < base + 2 ^ w_p + rem * 2 ^ w_p) → d₁ addr = da addr at h1Mem
    refine ⟨g₁, d₁, 1 + dta + 1 + dtr, ?_,
      execs_whileLt_step hlt hBaseA.2.2.2.2.1 hExA hExR,
      h1Rep, ?_, ?_, ?_, ?_, ?_⟩
    · have : (rem + 1) * repStepCap p T N = rem * repStepCap p T N + repStepCap p T N := by ring
      dsimp only [repStepCap] at this hdtr ⊢; omega
    · rw [h1PB]; ring
    · rw [haVotes] at h1Vlo; omega
    · rw [haVotes] at h1Vhi; omega
    · intro r hr h1' h2' h3' h4' h5' h6' h7'
      rw [h1Low r hr h1' h2' h3' h4' h5' h6' h7', haLow r hr h1' h2' h3' h4' h5' h6' h7']
    · intro addr ha
      have hspan : base + (rem + 1) * 2 ^ w_p = base + 2 ^ w_p + rem * 2 ^ w_p := by ring
      rw [h1Mem addr (by omega), haMem addr (by omega)]

private lemma stmtRepWhile_binom {p : Program} {B n N : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (hnN : n < N) {x y : List ℕ}
    (hyLen : y.length ≤ 3 * N) (hHalts : ∀ r : Fin (T y.length) → Bool,
      (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome) :
    let w_p := B * Nat.clog 2 (y.length + 2)
    let w_q := D_of B * Nat.clog 2 (N + 2)
    let p_y : ℝ := ((Finset.univ.filter fun r : Fin (T y.length) → Bool =>
      run p w_p y (coinsOf r) (T y.length) (init y.length) = some true).card : ℝ) / (2 : ℝ) ^ (T y.length)
    ∀ rem rep votes base (g₀ d₀ : ℕ → ℕ) (m : ℕ) (F : ℕ → ℝ) (outV : (Fin m → Bool) → ℕ),
      rep + rem = M_val (Nat.clog 2 (N + 2) + 4) →
      votes ≤ rep →
      rem * repStepCap p T N + 2 ≤ m →
      BaseRegs n N (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 (N + 2) + 4) g₀ →
      g₀ R_YLEN = y.length →
      g₀ R_MODP = 2 ^ w_p →
      g₀ R_PBASE = base →
      g₀ R_REP = rep →
      g₀ R_VOTES = votes →
      96 * N + y.length ≤ base →
      base + rem * 2 ^ w_p < 2 ^ w_q →
      (∀ i < y.length, d₀ (96 * N + i) = y.getD i 0) →
      (∀ a, base ≤ a → d₀ a = 0) →
      (∀ r : Fin m → Bool, ∃ g₁ d₁ dt,
        Execs (compile (stmtRepWhile p)) w_q x (coinsOf r) 0 g₀ d₀ g₁ d₁ dt ∧ outV r = g₁ R_VOTES) →
      bitAvg m (fun r => F (outV r)) = binAvg rem p_y (fun k => F (votes + k)) := by
  intro w_p w_q p_y rem
  induction rem with
  | zero =>
    intro rep votes base g₀ d₀ m F outV hrr _ _ hBase _ _ _ hRep hVotes _ _ _ _ hout
    have hge : g₀ R_M ≤ g₀ R_REP := by rw [hBase.2.2.2.2.2.2.2.2.2.1, hRep]; omega
    have hEq : ∀ r : Fin m → Bool, outV r = votes := fun r => by
      obtain ⟨g₁, d₁, dt, hEx, hov⟩ := hout r
      have h0 := execs_whileLt_exit (a := R_REP) (b := R_M) (body := stmtRepBody p)
        (w := w_q) (x := x) (coins := coinsOf r) (τ₀ := 0) (g := g₀) (d := d₀) hge hBase.2.2.2.2.1
      obtain ⟨_, hg, _⟩ := execs_det hEx h0
      rw [hov, hg, hVotes]
    simp only [hEq, binAvg, Nat.add_zero]
    exact bitAvg_const m (F votes)
  | succ rem ih =>
    intro rep votes base g₀ d₀ m F outV hrr hvr hm hBase hYL hMOD hPB hRep hVotes hYdisj hPbase hYmem hPmem hout
    have hlt : g₀ R_REP < g₀ R_M := by rw [hRep, hBase.2.2.2.2.2.2.2.2.2.1]; omega
    have hPb1 : base + 2 ^ w_p < 2 ^ w_q := by
      have : (rem + 1) * 2 ^ w_p = rem * 2 ^ w_p + 2 ^ w_p := by ring
      omega
    have hstep_all : ∀ r : Fin m → Bool,
        ∃ ga da dta, dta ≤ regCount p + 5 * T (3 * N) + 5 ∧
          Execs (compile (stmtRepBody p)) w_q x (coinsOf r) 1 g₀ d₀ ga da dta ∧
          ga R_REP = rep + 1 ∧
          ga R_VOTES = votes + ((run p w_p y (coinsOf fun i : Fin (T y.length) => coinsOf r (1 + regCount p + 5 * i.val))
            (T y.length) (init y.length)).get (hHalts _)).toNat ∧
          ga R_PBASE = base + 2 ^ w_p ∧
          (∀ reg < P_OFF, reg ≠ R_REP → reg ≠ R_VOTES → reg ≠ R_PBASE → reg ≠ R_PRES →
            reg ≠ R_PTMP1 → reg ≠ R_PTMP2 → reg ≠ R_PTMP3 → ga reg = g₀ reg) ∧
          (∀ addr, ¬ (base ≤ addr ∧ addr < base + 2 ^ w_p) → da addr = d₀ addr) :=
      fun r => stmtRepBody_spec hB hMono hnN hyLen hHalts hBase hYL hMOD hPB hRep (by omega) hVotes hvr
        hYdisj hPb1 hYmem (fun a _ => hPmem (base + a) (by omega)) (coinsOf r) 1
    let stop : (Fin m → Bool) → ℕ := fun r => 1 + (hstep_all r).choose_spec.choose_spec.choose + 1
    have hstop_cap : ∀ r, stop r ≤ repStepCap p T N := fun r => by
      have h := (hstep_all r).choose_spec.choose_spec.choose_spec.1
      dsimp only [stop, repStepCap]; omega
    have hstop_le : ∀ r, stop r ≤ m := fun r => by
      have h1 := hstop_cap r
      have h2 : (rem + 1) * repStepCap p T N = rem * repStepCap p T N + repStepCap p T N := by ring
      omega
    let bBit : (Fin m → Bool) → Bool := fun r =>
      (run p w_p y (coinsOf fun i : Fin (T y.length) => coinsOf r (1 + regCount p + 5 * i.val))
        (T y.length) (init y.length)).get (hHalts _)
    have hstep_pref : ∀ r₁ r₂ : Fin m → Bool,
        (∀ i : Fin m, i.val < stop r₁ → r₁ i = r₂ i) →
        stop r₂ = stop r₁ ∧ bBit r₂ = bBit r₁ := by
      intro r₁ r₂ hag
      set ga₁ := (hstep_all r₁).choose
      set da₁ := (hstep_all r₁).choose_spec.choose
      set dta₁ := (hstep_all r₁).choose_spec.choose_spec.choose
      have hs₁ := (hstep_all r₁).choose_spec.choose_spec.choose_spec
      set ga₂ := (hstep_all r₂).choose
      set da₂ := (hstep_all r₂).choose_spec.choose
      set dta₂ := (hstep_all r₂).choose_spec.choose_spec.choose
      have hs₂ := (hstep_all r₂).choose_spec.choose_spec.choose_spec
      have hshift : Execs (compile (stmtRepBody p)) w_q x (coinsOf r₂) 1 g₀ d₀ ga₁ da₁ dta₁ := by
        refine execs_coin_indep (fun j hj => ?_) hs₁.2.1
        have hjlt : 1 + j < stop r₁ := by dsimp only [stop, dta₁]; omega
        have hjm : 1 + j < m := lt_of_lt_of_le hjlt (hstop_le r₁)
        simp only [coinsOf, hjm, ↓reduceDIte]
        exact hag ⟨1 + j, hjm⟩ hjlt
      obtain ⟨hdt_eq, hg_eq, _⟩ := execs_det hs₂.2.1 hshift
      refine ⟨by dsimp only [stop]; omega, ?_⟩
      have hv_eq : ga₂ R_VOTES = ga₁ R_VOTES := congrFun hg_eq R_VOTES
      have h1v := hs₁.2.2.2.1
      have h2v := hs₂.2.2.2.1
      change ga₁ R_VOTES = votes + (bBit r₁).toNat at h1v
      change ga₂ R_VOTES = votes + (bBit r₂).toNat at h2v
      rw [h1v, h2v] at hv_eq
      have htn : (bBit r₂).toNat = (bBit r₁).toNat := by omega
      cases h1 : bBit r₁ <;> cases h2 : bBit r₂ <;> rw [h1, h2] at htn <;> simp at htn ⊢
    let val : (Fin m → Bool) → ℝ := fun r =>
      binAvg rem p_y (fun k => F (votes + (bBit r).toNat + k))
    have hprefix := bitAvg_prefix_eq stop hstop_le (fun r₁ r₂ hag => (hstep_pref r₁ r₂ hag).1)
      (fun r => F (outV r)) val
      (fun r₁ r₂ hag => by dsimp only [val]; rw [(hstep_pref r₁ r₂ hag).2])
      (fun r₀ => by
        set ga := (hstep_all r₀).choose
        set da := (hstep_all r₀).choose_spec.choose
        set dta := (hstep_all r₀).choose_spec.choose_spec.choose
        rcases (hstep_all r₀).choose_spec.choose_spec.choose_spec with
          ⟨hdta, hExA, haRep, haVotes, haPB, haLow, haMem⟩
        change ga R_REP = rep + 1 at haRep
        change ga R_VOTES = votes + (bBit r₀).toNat at haVotes
        change ga R_PBASE = base + 2 ^ w_p at haPB
        change ∀ reg < P_OFF, reg ≠ R_REP → reg ≠ R_VOTES → reg ≠ R_PBASE → reg ≠ R_PRES →
          reg ≠ R_PTMP1 → reg ≠ R_PTMP2 → reg ≠ R_PTMP3 → ga reg = g₀ reg at haLow
        change ∀ addr, ¬ (base ≤ addr ∧ addr < base + 2 ^ w_p) → da addr = d₀ addr at haMem
        have hBaseA : BaseRegs n N (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 (N + 2) + 4) ga := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.1)
            | (rw [haLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.2)
        have hm' : rem * repStepCap p T N + 2 ≤ m - stop r₀ := by
          have h1 := hstop_cap r₀
          have h2 : (rem + 1) * repStepCap p T N = rem * repStepCap p T N + repStepCap p T N := by ring
          omega
        have hbv : votes + (bBit r₀).toNat ≤ rep + 1 := by
          have : (bBit r₀).toNat ≤ 1 := by cases bBit r₀ <;> decide
          omega
        have hPbase' : base + 2 ^ w_p + rem * 2 ^ w_p < 2 ^ w_q := by
          have : base + (rem + 1) * 2 ^ w_p = base + 2 ^ w_p + rem * 2 ^ w_p := by ring
          omega
        let glue : (Fin (m - stop r₀) → Bool) → (Fin m → Bool) := fun suf idx =>
          if h : idx.val < stop r₀ then r₀ idx else suf ⟨idx.val - stop r₀, by have := hstop_le r₀; omega⟩
        exact ih (rep + 1) (votes + (bBit r₀).toNat) (base + 2 ^ w_p) ga da (m - stop r₀) F
          (fun suf => outV (glue suf)) (by omega) hbv hm' hBaseA
          (by rw [haLow R_YLEN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hYL])
          (by rw [haLow R_MODP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMOD])
          haPB haRep haVotes (by omega) hPbase'
          (fun i hi => by rw [haMem _ (by omega)]; exact hYmem i hi)
          (fun a ha => by rw [haMem a (by omega)]; exact hPmem a (by omega))
          (fun suf => by
            obtain ⟨g₁, d₁, dtR, hdtR, hExR, _, _, _, _, _, _⟩ :=
              stmtRepWhile_exec hB hMono hnN hyLen hHalts rem (rep + 1) (votes + (bBit r₀).toNat)
                (base + 2 ^ w_p) ga da (coinsOf suf) 0 (by omega) hbv hBaseA
                (by rw [haLow R_YLEN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hYL])
                (by rw [haLow R_MODP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMOD])
                haPB haRep haVotes (by omega) hPbase'
                (fun i hi => by rw [haMem _ (by omega)]; exact hYmem i hi)
                (fun a ha => by rw [haMem a (by omega)]; exact hPmem a (by omega))
            have hExA_gl : Execs (compile (stmtRepBody p)) w_q x (coinsOf (glue suf)) 1 g₀ d₀ ga da dta := by
              refine execs_coin_indep (fun j hj => ?_) hExA
              have hjlt : 1 + j < stop r₀ := by dsimp only [stop, dta]; omega
              have hjm : 1 + j < m := lt_of_lt_of_le hjlt (hstop_le r₀)
              simp [coinsOf, glue, hjm, hjlt]
            have hExR_gl : Execs (compile (stmtRepWhile p)) w_q x (coinsOf (glue suf)) (0 + (1 + dta + 1)) ga da g₁ d₁ dtR := by
              apply execs_time_shift hExR
              intro j hj
              have hjlt : j < m - stop r₀ := by omega
              have hsumlt : stop r₀ + j < m := by omega
              simp only [Nat.zero_add, coinsOf, hjlt, ↓reduceDIte]
              have hcond : 1 + dta + 1 + j < m := hsumlt
              rw [dif_pos hcond]
              dsimp only [glue]
              rw [dif_neg (by dsimp only [stop, dta]; omega)]
              congr 1; ext; dsimp only [stop, dta]; omega
            have hExFull := execs_whileLt_step hlt hBaseA.2.2.2.2.1 hExA_gl hExR_gl
            obtain ⟨g₁', d₁', dt', hEx', hov'⟩ := hout (glue suf)
            obtain ⟨_, hg_eq, _⟩ := execs_det hEx' hExFull
            exact ⟨g₁, d₁, dtR, hExR, by rw [hov', hg_eq]⟩))
    rw [hprefix]
    -- Evaluate bitAvg m val using bitAvg_inj_marginal
    set A1 : ℝ := binAvg rem p_y (fun k => F (votes + 1 + k))
    set A0 : ℝ := binAvg rem p_y (fun k => F (votes + k))
    let ι : Fin (T y.length) ↪ Fin m :=
      { toFun := fun i => ⟨1 + regCount p + 5 * i.val, by
          have hi := i.isLt
          have hT : T y.length ≤ T (3 * N) := hMono hyLen
          have h2 : (rem + 1) * repStepCap p T N = rem * repStepCap p T N + repStepCap p T N := by ring
          dsimp only [repStepCap] at h2 hm
          omega⟩
        inj' := fun i₁ i₂ h => by ext; have := congrArg Fin.val h; dsimp only at this; omega }
    have hval_eq : ∀ r : Fin m → Bool,
        val r = (fun s : Fin (T y.length) → Bool =>
          if run p w_p y (coinsOf s) (T y.length) (init y.length) = some true then A1 else A0) (fun i => r (ι i)) := by
      intro r
      have harg : (fun i : Fin (T y.length) => coinsOf r (1 + regCount p + 5 * i.val)) = (fun i => r (ι i)) := by
        funext i
        have hlt_i : 1 + regCount p + 5 * i.val < m := (ι i).isLt
        simp only [coinsOf, hlt_i, ↓reduceDIte]; rfl
      dsimp only [val, bBit, A1, A0]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hHalts (fun i => r (ι i)))
      have hget_eq : (run p w_p y (coinsOf fun i : Fin (T y.length) => coinsOf r (1 + regCount p + 5 * i.val))
          (T y.length) (init y.length)).get (hHalts _) = b := by
        rw [← Option.some_inj, Option.some_get, harg, hb]
      rw [hget_eq, hb]
      cases b <;> simp
    have hmarg := bitAvg_inj_marginal ι (fun s : Fin (T y.length) → Bool =>
      if run p w_p y (coinsOf s) (T y.length) (init y.length) = some true then A1 else A0)
    rw [show bitAvg m val = bitAvg m (fun r => (fun s : Fin (T y.length) → Bool =>
        if run p w_p y (coinsOf s) (T y.length) (init y.length) = some true then A1 else A0) (fun i => r (ι i))) by
      congr 1; funext r; exact hval_eq r, hmarg]
    -- Compute bitAvg (T y.length) (if H y s = some true then A1 else A0) = p_y * A1 + (1 - p_y) * A0
    have hlin : bitAvg (T y.length) (fun s =>
        if run p w_p y (coinsOf s) (T y.length) (init y.length) = some true then A1 else A0) =
        p_y * A1 + (1 - p_y) * A0 := by
      have hdecomp : ∀ s : Fin (T y.length) → Bool,
          (if run p w_p y (coinsOf s) (T y.length) (init y.length) = some true then A1 else A0) =
          (A1 - A0) * (if run p w_p y (coinsOf s) (T y.length) (init y.length) = some true then (1 : ℝ) else 0) + A0 := by
        intro s; split_ifs <;> ring
      simp only [hdecomp]
      unfold bitAvg
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        Finset.sum_boole, add_div, mul_div_assoc]
      have hpos : (2 : ℝ) ^ T y.length ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ A0 hpos]
      dsimp only [p_y]; ring
    rw [hlin]
    simp only [binAvg, A1, A0]
    have hshift : (fun k => F (votes + 1 + k)) = (fun k => F (votes + (k + 1))) := by
      funext k; congr 1; omega
    rw [hshift]

private lemma stmtRepLoop_spec {p : Program} {B n N : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (hnN : n < N) {x y : List ℕ}
    (hyLen : y.length ≤ 3 * N) (hHalts : ∀ r : Fin (T y.length) → Bool,
      (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome)
    {base : ℕ} {g₀ d₀ : ℕ → ℕ}
    (hBase : BaseRegs n N (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 (N + 2) + 4) g₀)
    (hYL : g₀ R_YLEN = y.length)
    (hMOD : g₀ R_MODP = 2 ^ (B * Nat.clog 2 (y.length + 2)))
    (hPB : g₀ R_PBASE = base)
    (hAns01 : g₀ R_ANS = 0 ∨ g₀ R_ANS = 1)
    (hYdisj : 96 * N + y.length ≤ base)
    (hPbase : base + M_val (Nat.clog 2 (N + 2) + 4) * 2 ^ (B * Nat.clog 2 (y.length + 2)) <
      2 ^ (D_of B * Nat.clog 2 (N + 2)))
    (hYmem : ∀ i < y.length, d₀ (96 * N + i) = y.getD i 0)
    (hPmem : ∀ a, base ≤ a → d₀ a = 0)
    (coins : ℕ → Bool) (τ₀ : ℕ) :
    let l_x := Nat.clog 2 (N + 2) + 4
    let w_p := B * Nat.clog 2 (y.length + 2)
    let w_q := D_of B * Nat.clog 2 (N + 2)
    ∃ g₁ d₁ dt, dt ≤ repLoopCap p T N l_x ∧
      Execs (compile (stmtRepLoop p)) w_q x coins τ₀ g₀ d₀ g₁ d₁ dt ∧
      g₁ R_PBASE = base + M_val l_x * 2 ^ w_p ∧
      (g₁ R_ANS = 0 ∨ g₁ R_ANS = 1) ∧
      (g₀ R_ANS = 1 → g₁ R_ANS = 1) ∧
      (g₁ R_ANS = if g₀ R_ANS = 1 ∨ HALF_val l_x < g₁ R_VOTES then 1 else 0) ∧
      (∀ r < P_OFF, r ≠ R_ANS → r ≠ R_REP → r ≠ R_VOTES → r ≠ R_PBASE → r ≠ R_PRES →
        r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → g₁ r = g₀ r) ∧
      (∀ addr, ¬ (base ≤ addr ∧ addr < base + M_val l_x * 2 ^ w_p) → d₁ addr = d₀ addr) := by
  intro l_x w_p w_q
  have hwpos : 0 < 2 ^ w_q := by positivity
  have h1lt : 1 < 2 ^ w_q := by
    have hc2 : 2 ≤ Nat.clog 2 (N + 2) := (word_bounds hB hnN).1
    have hw1 : 1 ≤ w_q := by
      have : 40 * Nat.clog 2 (N + 2) ≤ w_q := Nat.mul_le_mul_right _ (by dsimp only [D_of]; omega)
      omega
    have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw1
    omega
  have s1 := execs_setZero (r := R_REP) (w := w_q) (τ₀ := τ₀) (x := x) (coins := coins) (g := g₀) (d := d₀) hwpos
  set g1 := Function.update g₀ R_REP 0
  have s2 := execs_setZero (r := R_VOTES) (w := w_q) (τ₀ := τ₀ + 1) (x := x) (coins := coins) (g := g1) (d := d₀) hwpos
  set g2 := Function.update g1 R_VOTES 0
  have hg2_eq : ∀ r, r ≠ R_REP → r ≠ R_VOTES → g2 r = g₀ r := fun r h1 h2 => by simp [g2, g1, h1, h2]
  have hBase2 : BaseRegs n N (Nat.clog 2 (n + 1) + 1) l_x g2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.2)
  obtain ⟨g3, d3, dtw, hdtw, s3, _, h3PB, _, _, h3Low, h3Mem⟩ :=
    stmtRepWhile_exec hB hMono hnN hyLen hHalts (M_val l_x) 0 0 base g2 d₀ coins (τ₀ + 2)
      (Nat.zero_add _) (le_refl 0) hBase2 (by rw [hg2_eq R_YLEN (by decide) (by decide), hYL])
      (by rw [hg2_eq R_MODP (by decide) (by decide), hMOD])
      (by rw [hg2_eq R_PBASE (by decide) (by decide), hPB])
      (by simp [g2, g1]) (by simp [g2]) hYdisj hPbase hYmem hPmem
  change g3 R_PBASE = base + M_val l_x * 2 ^ w_p at h3PB
  change ∀ addr, ¬ (base ≤ addr ∧ addr < base + M_val l_x * 2 ^ w_p) → d3 addr = d₀ addr at h3Mem
  have h3_low : ∀ r < P_OFF, r ≠ R_REP → r ≠ R_VOTES → r ≠ R_PBASE → r ≠ R_PRES →
      r ≠ R_PTMP1 → r ≠ R_PTMP2 → r ≠ R_PTMP3 → g3 r = g₀ r :=
    fun r hr h1 h2 h3 h4 h5 h6 h7 => by rw [h3Low r hr h1 h2 h3 h4 h5 h6 h7, hg2_eq r h1 h2]
  have h3Z : g3 R_ZERO = 0 := by rw [h3_low R_ZERO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBase.2.2.2.2.1]
  have h3ONE : g3 R_ONE = 1 := by rw [h3_low R_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBase.2.2.1]
  have h3HALF : g3 R_HALF = HALF_val l_x := by rw [h3_low R_HALF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBase.2.2.2.2.2.2.2.2.1]
  have h3ANS : g3 R_ANS = g₀ R_ANS := h3_low R_ANS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases hmaj : HALF_val l_x < g3 R_VOTES
  · set g4 := Function.update g3 R_ANS 1
    have s4 : Execs (compile (.ifLt R_HALF R_VOTES (copyReg R_ANS R_ONE) .skip)) w_q x coins (τ₀ + 2 + dtw) g3 d3 g4 d3 2 := by
      have hc := execs_copyReg (dst := R_ANS) (src := R_ONE) (w := w_q) (τ₀ := τ₀ + 2 + dtw + 1)
        (x := x) (coins := coins) (g := g3) (d := d3) h3Z (by rw [h3ONE]; exact h1lt)
      rw [h3ONE] at hc
      exact execs_ifLt_true (by rw [h3HALF]; exact hmaj) hc
    have hEx : Execs (compile (stmtRepLoop p)) w_q x coins τ₀ g₀ d₀ g4 d3 (1 + (1 + (dtw + 2))) := by
      unfold stmtRepLoop seqList
      exact execs_seq s1 (execs_seq s2 (execs_seq s3 s4))
    refine ⟨g4, d3, 1 + (1 + (dtw + 2)), by dsimp only [repLoopCap]; omega, hEx,
      by simp [g4, h3PB], Or.inr (by simp [g4]), fun _ => by simp [g4],
      by simp [g4, hmaj], fun r hr hans h1 h2 h3 h4 h5 h6 h7 => by
        simp only [g4, Function.update_of_ne hans]; exact h3_low r hr h1 h2 h3 h4 h5 h6 h7, h3Mem⟩
  · have s4 : Execs (compile (.ifLt R_HALF R_VOTES (copyReg R_ANS R_ONE) .skip)) w_q x coins (τ₀ + 2 + dtw) g3 d3 g3 d3 2 :=
      execs_ifLt_false (by rw [h3HALF]; omega) h3Z (execs_skip w_q x coins _ g3 d3)
    have hEx : Execs (compile (stmtRepLoop p)) w_q x coins τ₀ g₀ d₀ g3 d3 (1 + (1 + (dtw + 2))) := by
      unfold stmtRepLoop seqList
      exact execs_seq s1 (execs_seq s2 (execs_seq s3 s4))
    refine ⟨g3, d3, 1 + (1 + (dtw + 2)), by dsimp only [repLoopCap]; omega, hEx,
      h3PB, by rw [h3ANS]; exact hAns01, fun h => by rw [h3ANS, h], ?_,
      fun r hr _ h1 h2 h3 h4 h5 h6 h7 => h3_low r hr h1 h2 h3 h4 h5 h6 h7, h3Mem⟩
    rw [h3ANS]; rcases hAns01 with h0 | h1
    · simp [h0, hmaj]
    · simp [h1, hmaj]

private lemma chebyshev_maj_bound {L l_x l_y : ℕ} {p_y : ℝ} {b : Bool}
    (hL1 : 1 ≤ L) (hL_lt : L < l_x) (hly1 : 1 ≤ l_y) (hly_le : l_y ≤ 2 * l_x)
    (hp0 : 0 ≤ p_y) (hp1 : p_y ≤ 1)
    (hbias : 1 / 2 + 1 / (2 * (l_y : ℝ)) ≤ if b then p_y else 1 - p_y) :
    1 - 1 / (16 * ((32 * L) ^ 3 : ℝ)) ≤
      binAvg (M_val l_x) p_y (fun k => if (if HALF_val l_x < k then 1 else 0) = b.toNat then (1 : ℝ) else 0) := by
  set M := M_val l_x
  set H := HALF_val l_x
  set δ : ℝ := 1 / (4 * (l_x : ℝ))
  have hlx1 : 1 ≤ l_x := by omega
  have hδpos : 0 < δ := by dsimp only [δ]; positivity
  have hMpos : 0 < M := by dsimp only [M, M_val]; exact Nat.add_pos_right _ (by decide)
  have hcheb_le : 1 / (4 * (M : ℝ) * δ ^ 2) ≤ 1 / (16 * ((32 * L) ^ 3 : ℝ)) := by
    have hNtri_le : (32 * L) ^ 3 ≤ 2 ^ 15 * l_x ^ 3 := by
      calc (32 * L) ^ 3 ≤ (32 * l_x) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 (le_of_lt hL_lt)) 3
        _ = 2 ^ 15 * l_x ^ 3 := by ring
    have h64 : 64 * l_x ^ 2 * (32 * L) ^ 3 ≤ M := by
      have hmul : 64 * l_x ^ 2 * (32 * L) ^ 3 ≤ 2 * HALF_val l_x := by
        unfold HALF_val
        calc 64 * l_x ^ 2 * (32 * L) ^ 3 ≤ 64 * l_x ^ 2 * (2 ^ 15 * l_x ^ 3) :=
              Nat.mul_le_mul_left _ hNtri_le
          _ = 2 * (2 ^ 20 * l_x ^ 5) := by ring
      change 64 * l_x ^ 2 * (32 * L) ^ 3 ≤ 2 * HALF_val l_x + 1
      omega
    have h64R : 64 * (l_x : ℝ) ^ 2 * ((32 * L) ^ 3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h64
    have hlx_pos : (0 : ℝ) < (l_x : ℝ) := by positivity
    have hNtri_pos : (0 : ℝ) < ((32 * L) ^ 3 : ℝ) := by positivity
    have hden_eq : 4 * (M : ℝ) * δ ^ 2 = (M : ℝ) / (4 * (l_x : ℝ) ^ 2) := by
      dsimp only [δ]; field_simp
    rw [hden_eq, one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hδ_le_ly : δ ≤ 1 / (2 * (l_y : ℝ)) := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlyR : (l_y : ℝ) ≤ 2 * (l_x : ℝ) := by exact_mod_cast hly_le
    linarith
  cases b with
  | true =>
    simp only [↓reduceIte] at hbias
    have hp_ge : 1 / 2 + δ ≤ p_y := by linarith
    have hbad := binAvg_chebyshev hMpos hp0 hp1 hδpos hp_ge
    have hsum1 : binAvg M p_y (fun k => if (if H < k then 1 else 0) = 1 then (1 : ℝ) else 0) +
        binAvg M p_y (fun k => if 2 * k ≤ M then (1 : ℝ) else 0) = 1 := by
      rw [← binAvg_add]
      have hpt : (fun k => (if (if H < k then 1 else 0) = 1 then (1 : ℝ) else 0) +
          (if 2 * k ≤ M then (1 : ℝ) else 0)) = fun _ => 1 := by
        funext k; dsimp only [M, M_val, H]
        by_cases h : HALF_val l_x < k
        · have h2 : ¬ 2 * k ≤ 2 * HALF_val l_x + 1 := by omega
          simp [h, h2]
        · have h2 : 2 * k ≤ 2 * HALF_val l_x + 1 := by omega
          simp [h, h2]
      rw [hpt, binAvg_const]
    change 1 - 1 / (16 * ((32 * L) ^ 3 : ℝ)) ≤
      binAvg M p_y (fun k => if (if H < k then 1 else 0) = 1 then (1 : ℝ) else 0)
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hbias
    have hq_ge : 1 / 2 + δ ≤ 1 - p_y := by linarith
    have hbad := binAvg_chebyshev hMpos (by linarith) (by linarith) hδpos hq_ge
    have hbad_p : binAvg M p_y (fun k => if H < k then (1 : ℝ) else 0) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
      have heq : binAvg M p_y (fun k => if H < k then (1 : ℝ) else 0) =
          binAvg M (1 - p_y) (fun k => if 2 * k ≤ M then (1 : ℝ) else 0) := by
        rw [← binAvg_complement M (1 - p_y) (fun k => if 2 * k ≤ M then (1 : ℝ) else 0)]
        rw [show 1 - (1 - p_y) = p_y by ring]
        apply binAvg_congr; intro k hk
        have hk' : k ≤ 2 * HALF_val l_x + 1 := hk
        dsimp only [M, M_val, H]
        by_cases h : HALF_val l_x < k
        · have h2 : 2 * (2 * HALF_val l_x + 1 - k) ≤ 2 * HALF_val l_x + 1 := by omega
          simp [h, h2]
        · have h2 : ¬ 2 * (2 * HALF_val l_x + 1 - k) ≤ 2 * HALF_val l_x + 1 := by omega
          simp [h, h2]
      rw [heq]; exact hbad
    have hsum1 : binAvg M p_y (fun k => if (if H < k then 1 else 0) = 0 then (1 : ℝ) else 0) +
        binAvg M p_y (fun k => if H < k then (1 : ℝ) else 0) = 1 := by
      rw [← binAvg_add]
      have hpt : (fun k => (if (if H < k then 1 else 0) = 0 then (1 : ℝ) else 0) +
          (if H < k then (1 : ℝ) else 0)) = fun _ => 1 := by
        funext k; by_cases h : H < k <;> simp [h]
      rw [hpt, binAvg_const]
    change 1 - 1 / (16 * ((32 * L) ^ 3 : ℝ)) ≤
      binAvg M p_y (fun k => if (if H < k then 1 else 0) = 0 then (1 : ℝ) else 0)
    linarith

private lemma stmtRepLoop_prob {p : Program} {B n N : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (hnN : n < N) {x y : List ℕ}
    (hyLen : y.length ≤ 3 * N) (hHalts : ∀ r : Fin (T y.length) → Bool,
      (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome)
    {base m : ℕ} {g₀ d₀ : ℕ → ℕ}
    (hm : repLoopCap p T N (Nat.clog 2 (N + 2) + 4) ≤ m)
    (hBase : BaseRegs n N (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 (N + 2) + 4) g₀)
    (hYL : g₀ R_YLEN = y.length)
    (hMOD : g₀ R_MODP = 2 ^ (B * Nat.clog 2 (y.length + 2)))
    (hPB : g₀ R_PBASE = base)
    (hAns0 : g₀ R_ANS = 0)
    (hYdisj : 96 * N + y.length ≤ base)
    (hPbase : base + M_val (Nat.clog 2 (N + 2) + 4) * 2 ^ (B * Nat.clog 2 (y.length + 2)) <
      2 ^ (D_of B * Nat.clog 2 (N + 2)))
    (hYmem : ∀ i < y.length, d₀ (96 * N + i) = y.getD i 0)
    (hPmem : ∀ a, base ≤ a → d₀ a = 0)
    (outAns : (Fin m → Bool) → ℕ)
    (hout : ∀ r : Fin m → Bool, ∃ g₁ d₁ dt,
      Execs (compile (stmtRepLoop p)) (D_of B * Nat.clog 2 (N + 2)) x (coinsOf r) 0 g₀ d₀ g₁ d₁ dt ∧
      outAns r = g₁ R_ANS)
    (b : Bool)
    (hBias : let l_y := Nat.clog 2 (y.length + 2) + 4
      (l_y + 1) * 2 ^ (T y.length) ≤ 2 * l_y *
        (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
          run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length) = some b).card) :
    let L := Nat.clog 2 (n + 1) + 1
    1 - 1 / (16 * ((32 * L) ^ 3 : ℝ)) ≤
      bitAvg m (fun r => if outAns r = b.toNat then (1 : ℝ) else 0) := by
  intro L
  set c_x := Nat.clog 2 (N + 2)
  set l_x := c_x + 4
  set w_p := B * Nat.clog 2 (y.length + 2)
  set w_q := D_of B * c_x
  set l_y := Nat.clog 2 (y.length + 2) + 4
  set M := M_val l_x
  set H := HALF_val l_x
  set p_y : ℝ := ((Finset.univ.filter fun r : Fin (T y.length) → Bool =>
    run p w_p y (coinsOf r) (T y.length) (init y.length) = some true).card : ℝ) / (2 : ℝ) ^ (T y.length)
  obtain ⟨hcx2, hlx6, hL1, hL_lt, _, _, _, _, _, _⟩ := word_bounds (N := N) hB hnN
  change 2 ≤ c_x at hcx2
  change 6 ≤ l_x at hlx6
  change 1 ≤ L at hL1
  change L < l_x at hL_lt
  obtain ⟨hcy1, hcy_le⟩ := clog_y_le (N := N) (by omega) hyLen
  have hly_le : l_y ≤ 2 * l_x := by dsimp only [l_y, l_x, c_x]; omega
  -- Connect outAns to votes after stmtRepWhile starting at τ = 2
  set g1 := Function.update g₀ R_REP 0
  set g2 := Function.update g1 R_VOTES 0
  have hg2_eq : ∀ r, r ≠ R_REP → r ≠ R_VOTES → g2 r = g₀ r := fun r h1 h2 => by simp [g2, g1, h1, h2]
  have hBase2 : BaseRegs n N L l_x g2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg2_eq _ (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.2)
  have hm2 : M * repStepCap p T N + 2 ≤ m - 2 := by dsimp only [repLoopCap, M] at hm ⊢; omega
  -- Drop first 2 coins (setZero R_REP; setZero R_VOTES) using bitAvg_prefix_eq with constant stop = 2
  have hdrop2 : ∀ r₀ : Fin m → Bool,
      bitAvg (m - 2) (fun suf =>
        if outAns (fun idx => if h : idx.val < 2 then r₀ idx else suf ⟨idx.val - 2, by omega⟩) = b.toNat
        then (1 : ℝ) else 0) =
      binAvg M p_y (fun k => if (if H < k then 1 else 0) = b.toNat then (1 : ℝ) else 0) := by
    intro r₀
    let glue : (Fin (m - 2) → Bool) → (Fin m → Bool) := fun suf idx =>
      if h : idx.val < 2 then r₀ idx else suf ⟨idx.val - 2, by omega⟩
    have hwhile_all : ∀ suf : Fin (m - 2) → Bool,
        ∃ g3 d3 dtw, dtw ≤ M * repStepCap p T N + 2 ∧
          Execs (compile (stmtRepWhile p)) w_q x (coinsOf suf) 0 g2 d₀ g3 d3 dtw ∧
          outAns (glue suf) = if H < g3 R_VOTES then 1 else 0 := by
      intro suf
      obtain ⟨g3, d3, dtw, hdtw, hExW, _, _, _, _, h3Low, _⟩ :=
        stmtRepWhile_exec hB hMono hnN hyLen hHalts M 0 0 base g2 d₀ (coinsOf suf) 0
          (Nat.zero_add _) (le_refl 0) hBase2 (by rw [hg2_eq R_YLEN (by decide) (by decide), hYL])
          (by rw [hg2_eq R_MODP (by decide) (by decide), hMOD])
          (by rw [hg2_eq R_PBASE (by decide) (by decide), hPB])
          (by simp [g2, g1]) (by simp [g2]) hYdisj hPbase hYmem hPmem
      refine ⟨g3, d3, dtw, hdtw, hExW, ?_⟩
      have hExW_shift : Execs (compile (stmtRepWhile p)) w_q x (coinsOf (glue suf)) 2 g2 d₀ g3 d3 dtw := by
        apply execs_time_shift hExW
        intro j hj
        have hjlt : j < m - 2 := by omega
        have h2j : 2 + j < m := by omega
        simp only [Nat.zero_add, coinsOf, hjlt, h2j, ↓reduceDIte]
        dsimp only [glue]
        rw [dif_neg (by omega)]
        congr 1; ext; dsimp only; omega
      have h1lt : 1 < 2 ^ w_q := by
        have h1 : 40 * c_x ≤ w_q := Nat.mul_le_mul_right c_x (by dsimp only [D_of]; omega)
        have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ w_q by omega)
        omega
      have s1 := execs_setZero (r := R_REP) (w := w_q) (τ₀ := 0) (x := x) (coins := coinsOf (glue suf))
        (g := g₀) (d := d₀) (Nat.two_pow_pos _)
      have s2 := execs_setZero (r := R_VOTES) (w := w_q) (τ₀ := 1) (x := x) (coins := coinsOf (glue suf))
        (g := g1) (d := d₀) (Nat.two_pow_pos _)
      have h3Z : g3 R_ZERO = 0 := by rw [h3Low R_ZERO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg2_eq R_ZERO (by decide) (by decide), hBase.2.2.2.2.1]
      have h3ONE : g3 R_ONE = 1 := by rw [h3Low R_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg2_eq R_ONE (by decide) (by decide), hBase.2.2.1]
      have h3HALF : g3 R_HALF = H := by rw [h3Low R_HALF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg2_eq R_HALF (by decide) (by decide), hBase.2.2.2.2.2.2.2.2.1]
      have h3ANS : g3 R_ANS = 0 := by rw [h3Low R_ANS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg2_eq R_ANS (by decide) (by decide), hAns0]
      obtain ⟨gFin, dFin, dtFin, hExFin, hOutEq⟩ := hout (glue suf)
      by_cases hmaj : H < g3 R_VOTES
      · have s4 : Execs (compile (.ifLt R_HALF R_VOTES (copyReg R_ANS R_ONE) .skip)) w_q x (coinsOf (glue suf))
            (2 + dtw) g3 d3 (Function.update g3 R_ANS 1) d3 2 := by
          have hc := execs_copyReg (dst := R_ANS) (src := R_ONE) (w := w_q) (τ₀ := 2 + dtw + 1)
            (x := x) (coins := coinsOf (glue suf)) (g := g3) (d := d3) h3Z (by rw [h3ONE]; exact h1lt)
          rw [h3ONE] at hc; exact execs_ifLt_true (by rw [h3HALF]; exact hmaj) hc
        have hExFull : Execs (compile (stmtRepLoop p)) w_q x (coinsOf (glue suf)) 0 g₀ d₀
            (Function.update g3 R_ANS 1) d3 (1 + (1 + (dtw + 2))) := by
          unfold stmtRepLoop seqList; exact execs_seq s1 (execs_seq s2 (execs_seq hExW_shift s4))
        obtain ⟨_, hg_eq, _⟩ := execs_det hExFin hExFull
        rw [hOutEq, hg_eq]; simp [hmaj]
      · have s4 : Execs (compile (.ifLt R_HALF R_VOTES (copyReg R_ANS R_ONE) .skip)) w_q x (coinsOf (glue suf))
            (2 + dtw) g3 d3 g3 d3 2 :=
          execs_ifLt_false (by rw [h3HALF]; omega) h3Z (execs_skip w_q x (coinsOf (glue suf)) _ g3 d3)
        have hExFull : Execs (compile (stmtRepLoop p)) w_q x (coinsOf (glue suf)) 0 g₀ d₀
            g3 d3 (1 + (1 + (dtw + 2))) := by
          unfold stmtRepLoop seqList; exact execs_seq s1 (execs_seq s2 (execs_seq hExW_shift s4))
        obtain ⟨_, hg_eq, _⟩ := execs_det hExFin hExFull
        rw [hOutEq, hg_eq, h3ANS]; simp [hmaj]
    let outV : (Fin (m - 2) → Bool) → ℕ := fun suf => (hwhile_all suf).choose R_VOTES
    have hEqF : (fun suf : Fin (m - 2) → Bool =>
        if outAns (glue suf) = b.toNat then (1 : ℝ) else 0) =
        fun suf => (fun k => if (if H < k then 1 else 0) = b.toNat then (1 : ℝ) else 0) (outV suf) := by
      funext suf
      have hs := (hwhile_all suf).choose_spec.choose_spec.choose_spec.2.2
      rw [hs]
    rw [hEqF]
    simpa only [Nat.zero_add] using
      stmtRepWhile_binom hB hMono hnN hyLen hHalts M 0 0 base g2 d₀ (m - 2)
        (fun k => if (if H < k then 1 else 0) = b.toNat then (1 : ℝ) else 0) outV
        (Nat.zero_add _) (le_refl 0) hm2 hBase2 (by rw [hg2_eq R_YLEN (by decide) (by decide), hYL])
        (by rw [hg2_eq R_MODP (by decide) (by decide), hMOD])
        (by rw [hg2_eq R_PBASE (by decide) (by decide), hPB])
        (by simp [g2, g1]) (by simp [g2]) hYdisj hPbase hYmem hPmem
        (fun suf => ⟨(hwhile_all suf).choose, (hwhile_all suf).choose_spec.choose,
          (hwhile_all suf).choose_spec.choose_spec.choose,
          (hwhile_all suf).choose_spec.choose_spec.choose_spec.2.1, rfl⟩)
  have havg_eq : bitAvg m (fun r => if outAns r = b.toNat then (1 : ℝ) else 0) =
      binAvg M p_y (fun k => if (if H < k then 1 else 0) = b.toNat then (1 : ℝ) else 0) := by
    have h := bitAvg_prefix_eq (m := m) (fun _ => 2) (fun _ => by omega) (fun _ _ _ => rfl)
      (fun r => if outAns r = b.toNat then (1 : ℝ) else 0)
      (fun _ => binAvg M p_y (fun k => if (if H < k then 1 else 0) = b.toNat then (1 : ℝ) else 0))
      (fun _ _ _ => rfl) hdrop2
    rw [h, bitAvg_const]
  rw [havg_eq]
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (T y.length) := pow_pos (by norm_num) _
  have hly_pos : (0 : ℝ) < (l_y : ℝ) := Nat.cast_pos.mpr (by dsimp only [l_y]; omega)
  have h2ly_pos : (0 : ℝ) < 2 * (l_y : ℝ) := by linarith
  have hp0 : 0 ≤ p_y := div_nonneg (Nat.cast_nonneg _) (le_of_lt h2pow_pos)
  have hp1 : p_y ≤ 1 := by
    dsimp only [p_y]
    rw [div_le_one h2pow_pos]
    have hcard : (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
        run p w_p y (coinsOf r) (T y.length) (init y.length) = some true).card ≤ 2 ^ (T y.length) := by
      calc _ ≤ (Finset.univ : Finset (Fin (T y.length) → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ T y.length := by simp
    exact_mod_cast hcard
  apply chebyshev_maj_bound hL1 hL_lt (by dsimp only [l_y]; omega) hly_le hp0 hp1
  cases b with
  | true =>
    simp only [↓reduceIte]
    have hbiasR : ((l_y : ℝ) + 1) * (2 : ℝ) ^ (T y.length) ≤
        2 * (l_y : ℝ) * ((Finset.univ.filter fun r : Fin (T y.length) → Bool =>
          run p w_p y (coinsOf r) (T y.length) (init y.length) = some true).card : ℝ) := by
      exact_mod_cast hBias
    dsimp only [p_y]
    rw [show (1 : ℝ) / 2 + 1 / (2 * (l_y : ℝ)) = ((l_y : ℝ) + 1) / (2 * (l_y : ℝ)) by field_simp]
    rw [div_le_div_iff₀ h2ly_pos h2pow_pos]
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    set q_y : ℝ := ((Finset.univ.filter fun r : Fin (T y.length) → Bool =>
      run p w_p y (coinsOf r) (T y.length) (init y.length) = some false).card : ℝ) / (2 : ℝ) ^ (T y.length)
    have hq_eq : q_y = 1 - p_y := by
      have hpart : (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
            run p w_p y (coinsOf r) (T y.length) (init y.length) = some true).card +
          (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
            run p w_p y (coinsOf r) (T y.length) (init y.length) = some false).card = 2 ^ (T y.length) := by
        rw [← Finset.card_union_of_disjoint]
        · have huniv : (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
              run p w_p y (coinsOf r) (T y.length) (init y.length) = some true) ∪
            (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
              run p w_p y (coinsOf r) (T y.length) (init y.length) = some false) = Finset.univ := by
            ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases hr : run p w_p y (coinsOf r) (T y.length) (init y.length) with
            | none => exact absurd hr (Option.isSome_iff_ne_none.mp (hHalts r))
            | some b => cases b <;> simp
          rw [huniv]; simp
        · rw [Finset.disjoint_left]; intro r h1 h2
          simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hpartR : ((Finset.univ.filter fun r : Fin (T y.length) → Bool =>
            run p w_p y (coinsOf r) (T y.length) (init y.length) = some true).card : ℝ) +
          ((Finset.univ.filter fun r : Fin (T y.length) → Bool =>
            run p w_p y (coinsOf r) (T y.length) (init y.length) = some false).card : ℝ) = (2 : ℝ) ^ (T y.length) := by
        exact_mod_cast hpart
      dsimp only [q_y, p_y]; field_simp [ne_of_gt h2pow_pos]; linarith
    have hbiasR : ((l_y : ℝ) + 1) * (2 : ℝ) ^ (T y.length) ≤
        2 * (l_y : ℝ) * ((Finset.univ.filter fun r : Fin (T y.length) → Bool =>
          run p w_p y (coinsOf r) (T y.length) (init y.length) = some false).card : ℝ) := by
      exact_mod_cast hBias
    rw [← hq_eq]
    dsimp only [q_y]
    rw [show (1 : ℝ) / 2 + 1 / (2 * (l_y : ℝ)) = ((l_y : ℝ) + 1) / (2 * (l_y : ℝ)) by field_simp]
    rw [div_le_div_iff₀ h2ly_pos h2pow_pos]
    linarith

/-! ### 4.6 Phase 2c (`stmtTripleLoop`) and Phase 3 (`stmtFinish`) -/

private def decodeTriple (L : ℕ) (hL : 1 ≤ L) (idx : ℕ) (_hidx : idx < (32 * L) ^ 3) :
    Fin 32 × Fin L × Fin 32 × Fin L × Fin 32 × Fin L :=
  have hLpos : 0 < L := by omega
  let j3 := idx % L
  let q1 := idx / L
  let c3 := q1 % 32
  let q2 := q1 / 32
  let j2 := q2 % L
  let q3 := q2 / L
  let c2 := q3 % 32
  let q4 := q3 / 32
  let j1 := q4 % L
  let q5 := q4 / L
  let c1 := q5 % 32
  (⟨c1, Nat.mod_lt _ (by decide)⟩, ⟨j1, Nat.mod_lt _ hLpos⟩,
   ⟨c2, Nat.mod_lt _ (by decide)⟩, ⟨j2, Nat.mod_lt _ hLpos⟩,
   ⟨c3, Nat.mod_lt _ (by decide)⟩, ⟨j3, Nat.mod_lt _ hLpos⟩)

private lemma decodeTriple_surj {L : ℕ} (hL : 1 ≤ L)
    (c1 c2 c3 : Fin 32) (j1 j2 j3 : Fin L) :
    ∃ idx, ∃ (hidx : idx < (32 * L) ^ 3),
      decodeTriple L hL idx hidx = (c1, j1, c2, j2, c3, j3) := by
  have hLpos : 0 < L := by omega
  set a1 := c1.val * L + j1.val
  set a2 := a1 * 32 + c2.val
  set a3 := a2 * L + j2.val
  set a4 := a3 * 32 + c3.val
  set idx := a4 * L + j3.val
  have ha1 : a1 < 32 * L := by
    have := c1.isLt; have := j1.isLt
    calc c1.val * L + j1.val < c1.val * L + L := by omega
      _ = (c1.val + 1) * L := by ring
      _ ≤ 32 * L := Nat.mul_le_mul_right L (by omega)
  have ha2 : a2 < 32 * L * 32 := by
    have := c2.isLt
    calc a1 * 32 + c2.val < a1 * 32 + 32 := by omega
      _ = (a1 + 1) * 32 := by ring
      _ ≤ 32 * L * 32 := Nat.mul_le_mul_right 32 (by omega)
  have ha3 : a3 < 32 * L * 32 * L := by
    have := j2.isLt
    calc a2 * L + j2.val < a2 * L + L := by omega
      _ = (a2 + 1) * L := by ring
      _ ≤ 32 * L * 32 * L := Nat.mul_le_mul_right L (by omega)
  have ha4 : a4 < 32 * L * 32 * L * 32 := by
    have := c3.isLt
    calc a3 * 32 + c3.val < a3 * 32 + 32 := by omega
      _ = (a3 + 1) * 32 := by ring
      _ ≤ 32 * L * 32 * L * 32 := Nat.mul_le_mul_right 32 (by omega)
  have hidx : idx < (32 * L) ^ 3 := by
    have := j3.isLt
    calc a4 * L + j3.val < a4 * L + L := by omega
      _ = (a4 + 1) * L := by ring
      _ ≤ 32 * L * 32 * L * 32 * L := Nat.mul_le_mul_right L (by omega)
      _ = (32 * L) ^ 3 := by ring
  refine ⟨idx, hidx, ?_⟩
  have hm0 : idx % L = j3.val := by
    dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j3.isLt]
  have hd0 : idx / L = a4 := by
    dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt j3.isLt, Nat.add_zero]
  have hm1 : a4 % 32 = c3.val := by
    dsimp only [a4]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c3.isLt]
  have hd1 : a4 / 32 = a3 := by
    dsimp only [a4]; rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt c3.isLt, Nat.add_zero]
  have hm2 : a3 % L = j2.val := by
    dsimp only [a3]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j2.isLt]
  have hd2 : a3 / L = a2 := by
    dsimp only [a3]; rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt j2.isLt, Nat.add_zero]
  have hm3 : a2 % 32 = c2.val := by
    dsimp only [a2]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c2.isLt]
  have hd3 : a2 / 32 = a1 := by
    dsimp only [a2]; rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt c2.isLt, Nat.add_zero]
  have hm4 : a1 % L = j1.val := by
    dsimp only [a1]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j1.isLt]
  have hd4 : a1 / L = c1.val := by
    dsimp only [a1]; rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt j1.isLt, Nat.add_zero]
  have hm5 : c1.val % 32 = c1.val := Nat.mod_eq_of_lt c1.isLt
  unfold decodeTriple
  simp only [hm0, hd0, hm1, hd1, hm2, hd2, hm3, hd3, hm4, hd4, hm5, Fin.eta]

private def stmtDecodeA : Stmt :=
  seqList [
    copyReg R_S1 R_C1,
    .instr (.op .mod R_J3 R_S1 R_L),
    .instr (.op .div R_S1 R_S1 R_L),
    .instr (.op .mod R_C3 R_S1 R_32),
    .instr (.op .div R_S1 R_S1 R_32),
    .instr (.op .mod R_J2 R_S1 R_L),
    .instr (.op .div R_S1 R_S1 R_L),
    .instr (.op .mod R_C2 R_S1 R_32),
    .instr (.op .div R_S1 R_S1 R_32),
    .instr (.op .mod R_S2 R_S1 R_L),
    .instr (.op .div R_S1 R_S1 R_L),
    .instr (.op .mod R_S3 R_S1 R_32)
  ]

private def stmtDecodeB : Stmt :=
  seqList [
    .instr (.op .shl R_TH1 R_ONE R_S2),
    .instr (.op .shl R_TH2 R_ONE R_J2),
    .instr (.op .shl R_TH3 R_ONE R_J3),
    .instr (.op .mul R_B1 R_S3 R_N),
    .instr (.op .add R_S4 R_32 R_C2),
    .instr (.op .mul R_B2 R_S4 R_N),
    .instr (.const R_S4 64),
    .instr (.op .add R_S4 R_S4 R_C3),
    .instr (.op .mul R_B3 R_S4 R_N)
  ]

private def stmtDecodeTriple : Stmt := .seq stmtDecodeA stmtDecodeB

private lemma stmtDecodeTriple_spec {n N B idx : ℕ} (hB : 1 ≤ B) (hnN : n < N)
    {g₀ d₀ : ℕ → ℕ}
    (hBase : BaseRegs n N (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 (N + 2) + 4) g₀)
    (hC1 : g₀ R_C1 = idx) (hidx : idx < (32 * (Nat.clog 2 (n + 1) + 1)) ^ 3) :
    let L := Nat.clog 2 (n + 1) + 1
    let w_q := D_of B * Nat.clog 2 (N + 2)
    let hL1 : 1 ≤ L := by omega
    let t := decodeTriple L hL1 idx hidx
    ∃ g₁, (∀ coins τ₀, Execs (compile stmtDecodeTriple) w_q x coins τ₀ g₀ d₀ g₁ d₀ 21) ∧
      g₁ R_TH1 = 2 ^ t.2.1.val ∧ g₁ R_TH2 = 2 ^ t.2.2.2.1.val ∧ g₁ R_TH3 = 2 ^ t.2.2.2.2.2.val ∧
      g₁ R_B1 = t.1.val * n ∧ g₁ R_B2 = (32 + t.2.2.1.val) * n ∧ g₁ R_B3 = (64 + t.2.2.2.2.1.val) * n ∧
      (∀ r < R_S1, r ≠ R_C2 → r ≠ R_J2 → r ≠ R_C3 → r ≠ R_J3 →
        r ≠ R_TH1 → r ≠ R_TH2 → r ≠ R_TH3 → r ≠ R_B1 → r ≠ R_B2 → r ≠ R_B3 → g₁ r = g₀ r) := by
  intro L w_q hL1 t
  obtain ⟨_, _, _, _, _, _, h2L_lt, _, hNtri_lt, hbig⟩ := word_bounds (N := N) hB hnN
  change 2 ^ L < 2 ^ w_q at h2L_lt
  change (32 * L) ^ 3 < 2 ^ w_q at hNtri_lt
  change 100 * N + ((32 * L) ^ 3 * M_val (Nat.clog 2 (N + 2) + 4) + 4) * 2 ^ (2 * B * Nat.clog 2 (N + 2)) < 2 ^ w_q at hbig
  change idx < (32 * L) ^ 3 at hidx
  have h100N : 100 * N < 2 ^ w_q := by omega
  rcases hBase with ⟨_, hN, h1, _, hZ, _, _, hL, _, _, _, h32⟩
  set j3 := idx % L
  set q1 := idx / L
  set c3 := q1 % 32
  set q2 := q1 / 32
  set j2 := q2 % L
  set q3 := q2 / L
  set c2 := q3 % 32
  set q4 := q3 / 32
  set j1 := q4 % L
  set q5 := q4 / L
  set c1 := q5 % 32
  -- Block A: 12 instructions
  set g1 := Function.update g₀ R_S1 idx
  set g2 := Function.update g1 R_J3 j3
  set g3 := Function.update g2 R_S1 q1
  set g4 := Function.update g3 R_C3 c3
  set g5 := Function.update g4 R_S1 q2
  set g6 := Function.update g5 R_J2 j2
  set g7 := Function.update g6 R_S1 q3
  set g8 := Function.update g7 R_C2 c2
  set g9 := Function.update g8 R_S1 q4
  set g10 := Function.update g9 R_S2 j1
  set g11 := Function.update g10 R_S1 q5
  set g12 := Function.update g11 R_S3 c1
  have h12_eq : ∀ r, r ≠ R_S1 → r ≠ R_S2 → r ≠ R_S3 → r ≠ R_C2 → r ≠ R_J2 → r ≠ R_C3 → r ≠ R_J3 → g12 r = g₀ r :=
    fun r r1 r2 r3 rc2 rj2 rc3 rj3 => by
      simp [g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, r1, r2, r3, rc2, rj2, rc3, rj3]
  have h12_J3 : g12 R_J3 = j3 := by simp [g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2]
  have h12_C3 : g12 R_C3 = c3 := by simp [g12, g11, g10, g9, g8, g7, g6, g5, g4]
  have h12_J2 : g12 R_J2 = j2 := by simp [g12, g11, g10, g9, g8, g7, g6]
  have h12_C2 : g12 R_C2 = c2 := by simp [g12, g11, g10, g9, g8]
  have h12_S2 : g12 R_S2 = j1 := by simp [g12, g11, g10]
  have h12_S3 : g12 R_S3 = c1 := by simp [g12]
  have hExA : ∀ coins τ, Execs (compile stmtDecodeA) w_q x coins τ g₀ d₀ g12 d₀ 12 := fun coins τ => by
    have s1 := execs_copyReg (dst := R_S1) (src := R_C1) (w := w_q) (τ₀ := τ) (x := x) (coins := coins)
      (g := g₀) (d := d₀) hZ (by rw [hC1]; omega)
    rw [hC1] at s1
    have s2 : Execs (compile (.instr (.op .mod R_J3 R_S1 R_L))) w_q x coins (τ + 1) g1 d₀ g2 d₀ 1 := by
      simpa [g1, g2, hL, j3] using execs_mod (dst := R_J3) (r₁ := R_S1) (r₂ := R_L) (w := w_q) (τ₀ := τ + 1) (x := x) (coins := coins) (g := g1) (d := d₀)
    have s3 : Execs (compile (.instr (.op .div R_S1 R_S1 R_L))) w_q x coins (τ + 2) g2 d₀ g3 d₀ 1 := by
      simpa [g2, g1, g3, hL, q1] using execs_div (dst := R_S1) (r₁ := R_S1) (r₂ := R_L) (w := w_q) (τ₀ := τ + 2) (x := x) (coins := coins) (g := g2) (d := d₀)
    have s4 : Execs (compile (.instr (.op .mod R_C3 R_S1 R_32))) w_q x coins (τ + 3) g3 d₀ g4 d₀ 1 := by
      simpa [g3, g2, g1, g4, h32, c3] using execs_mod (dst := R_C3) (r₁ := R_S1) (r₂ := R_32) (w := w_q) (τ₀ := τ + 3) (x := x) (coins := coins) (g := g3) (d := d₀)
    have s5 : Execs (compile (.instr (.op .div R_S1 R_S1 R_32))) w_q x coins (τ + 4) g4 d₀ g5 d₀ 1 := by
      simpa [g4, g3, g2, g1, g5, h32, q2] using execs_div (dst := R_S1) (r₁ := R_S1) (r₂ := R_32) (w := w_q) (τ₀ := τ + 4) (x := x) (coins := coins) (g := g4) (d := d₀)
    have s6 : Execs (compile (.instr (.op .mod R_J2 R_S1 R_L))) w_q x coins (τ + 5) g5 d₀ g6 d₀ 1 := by
      simpa [g5, g4, g3, g2, g1, g6, hL, j2] using execs_mod (dst := R_J2) (r₁ := R_S1) (r₂ := R_L) (w := w_q) (τ₀ := τ + 5) (x := x) (coins := coins) (g := g5) (d := d₀)
    have s7 : Execs (compile (.instr (.op .div R_S1 R_S1 R_L))) w_q x coins (τ + 6) g6 d₀ g7 d₀ 1 := by
      simpa [g6, g5, g4, g3, g2, g1, g7, hL, q3] using execs_div (dst := R_S1) (r₁ := R_S1) (r₂ := R_L) (w := w_q) (τ₀ := τ + 6) (x := x) (coins := coins) (g := g6) (d := d₀)
    have s8 : Execs (compile (.instr (.op .mod R_C2 R_S1 R_32))) w_q x coins (τ + 7) g7 d₀ g8 d₀ 1 := by
      simpa [g7, g6, g5, g4, g3, g2, g1, g8, h32, c2] using execs_mod (dst := R_C2) (r₁ := R_S1) (r₂ := R_32) (w := w_q) (τ₀ := τ + 7) (x := x) (coins := coins) (g := g7) (d := d₀)
    have s9 : Execs (compile (.instr (.op .div R_S1 R_S1 R_32))) w_q x coins (τ + 8) g8 d₀ g9 d₀ 1 := by
      simpa [g8, g7, g6, g5, g4, g3, g2, g1, g9, h32, q4] using execs_div (dst := R_S1) (r₁ := R_S1) (r₂ := R_32) (w := w_q) (τ₀ := τ + 8) (x := x) (coins := coins) (g := g8) (d := d₀)
    have s10 : Execs (compile (.instr (.op .mod R_S2 R_S1 R_L))) w_q x coins (τ + 9) g9 d₀ g10 d₀ 1 := by
      simpa [g9, g8, g7, g6, g5, g4, g3, g2, g1, g10, hL, j1] using execs_mod (dst := R_S2) (r₁ := R_S1) (r₂ := R_L) (w := w_q) (τ₀ := τ + 9) (x := x) (coins := coins) (g := g9) (d := d₀)
    have s11 : Execs (compile (.instr (.op .div R_S1 R_S1 R_L))) w_q x coins (τ + 10) g10 d₀ g11 d₀ 1 := by
      simpa [g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g11, hL, q5] using execs_div (dst := R_S1) (r₁ := R_S1) (r₂ := R_L) (w := w_q) (τ₀ := τ + 10) (x := x) (coins := coins) (g := g10) (d := d₀)
    have s12 : Execs (compile (.instr (.op .mod R_S3 R_S1 R_32))) w_q x coins (τ + 11) g11 d₀ g12 d₀ 1 := by
      simpa [g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g12, h32, c1] using execs_mod (dst := R_S3) (r₁ := R_S1) (r₂ := R_32) (w := w_q) (τ₀ := τ + 11) (x := x) (coins := coins) (g := g11) (d := d₀)
    unfold stmtDecodeA seqList
    exact execs_seq s1 (execs_seq s2 (execs_seq s3 (execs_seq s4 (execs_seq s5 (execs_seq s6
      (execs_seq s7 (execs_seq s8 (execs_seq s9 (execs_seq s10 (execs_seq s11 s12))))))))))
  -- Block B: 9 instructions
  have hj1_lt : j1 < L := Nat.mod_lt _ (by omega)
  have hj2_lt : j2 < L := Nat.mod_lt _ (by omega)
  have hj3_lt : j3 < L := Nat.mod_lt _ (by omega)
  have hc1_lt : c1 < 32 := Nat.mod_lt _ (by decide)
  have hc2_lt : c2 < 32 := Nat.mod_lt _ (by decide)
  have hc3_lt : c3 < 32 := Nat.mod_lt _ (by decide)
  have hpj1 : 2 ^ j1 < 2 ^ w_q := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (le_of_lt hj1_lt)) h2L_lt
  have hpj2 : 2 ^ j2 < 2 ^ w_q := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (le_of_lt hj2_lt)) h2L_lt
  have hpj3 : 2 ^ j3 < 2 ^ w_q := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (le_of_lt hj3_lt)) h2L_lt
  have hB1_lt : c1 * n < 2 ^ w_q := by
    have : c1 * n ≤ 32 * N := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hB2_lt : (32 + c2) * n < 2 ^ w_q := by
    have : (32 + c2) * n ≤ 64 * N := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hB3_lt : (64 + c3) * n < 2 ^ w_q := by
    have : (64 + c3) * n ≤ 96 * N := Nat.mul_le_mul (by omega) (by omega)
    omega
  set g13 := Function.update g12 R_TH1 (2 ^ j1)
  set g14 := Function.update g13 R_TH2 (2 ^ j2)
  set g15 := Function.update g14 R_TH3 (2 ^ j3)
  set g16 := Function.update g15 R_B1 (c1 * n)
  set g17 := Function.update g16 R_S4 (32 + c2)
  set g18 := Function.update g17 R_B2 ((32 + c2) * n)
  set g19 := Function.update g18 R_S4 64
  set g20 := Function.update g19 R_S4 (64 + c3)
  set g21 := Function.update g20 R_B3 ((64 + c3) * n)
  have hExB : ∀ coins τ, Execs (compile stmtDecodeB) w_q x coins τ g12 d₀ g21 d₀ 9 := fun coins τ => by
    have h12_1 : g12 R_ONE = 1 := by rw [h12_eq R_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1]
    have h12_N : g12 R_N = n := by rw [h12_eq R_N (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN]
    have h12_32 : g12 R_32 = 32 := by rw [h12_eq R_32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h32]
    have s1 : Execs (compile (.instr (.op .shl R_TH1 R_ONE R_S2))) w_q x coins τ g12 d₀ g13 d₀ 1 := by
      have hshl : 1 <<< j1 = 2 ^ j1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h := execs_shl (dst := R_TH1) (r₁ := R_ONE) (r₂ := R_S2) (w := w_q) (τ₀ := τ) (x := x) (coins := coins)
        (g := g12) (d := d₀) (by rw [h12_1, h12_S2, hshl]; exact hpj1)
      rw [h12_1, h12_S2, hshl] at h; exact h
    have s2 : Execs (compile (.instr (.op .shl R_TH2 R_ONE R_J2))) w_q x coins (τ + 1) g13 d₀ g14 d₀ 1 := by
      have hshl : 1 <<< j2 = 2 ^ j2 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h := execs_shl (dst := R_TH2) (r₁ := R_ONE) (r₂ := R_J2) (w := w_q) (τ₀ := τ + 1) (x := x) (coins := coins)
        (g := g13) (d := d₀) (by simp only [g13, Function.update_of_ne (by decide : R_ONE ≠ R_TH1), Function.update_of_ne (by decide : R_J2 ≠ R_TH1), h12_1, h12_J2, hshl]; exact hpj2)
      simpa only [g13, Function.update_of_ne (by decide : R_ONE ≠ R_TH1), Function.update_of_ne (by decide : R_J2 ≠ R_TH1), h12_1, h12_J2, hshl] using h
    have s3 : Execs (compile (.instr (.op .shl R_TH3 R_ONE R_J3))) w_q x coins (τ + 2) g14 d₀ g15 d₀ 1 := by
      have hshl : 1 <<< j3 = 2 ^ j3 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h := execs_shl (dst := R_TH3) (r₁ := R_ONE) (r₂ := R_J3) (w := w_q) (τ₀ := τ + 2) (x := x) (coins := coins)
        (g := g14) (d := d₀) (by simp only [g14, g13, Function.update_of_ne (by decide : R_ONE ≠ R_TH2), Function.update_of_ne (by decide : R_ONE ≠ R_TH1), Function.update_of_ne (by decide : R_J3 ≠ R_TH2), Function.update_of_ne (by decide : R_J3 ≠ R_TH1), h12_1, h12_J3, hshl]; exact hpj3)
      simpa only [g14, g13, Function.update_of_ne (by decide : R_ONE ≠ R_TH2), Function.update_of_ne (by decide : R_ONE ≠ R_TH1), Function.update_of_ne (by decide : R_J3 ≠ R_TH2), Function.update_of_ne (by decide : R_J3 ≠ R_TH1), h12_1, h12_J3, hshl] using h
    have s4 : Execs (compile (.instr (.op .mul R_B1 R_S3 R_N))) w_q x coins (τ + 3) g15 d₀ g16 d₀ 1 := by
      have h := execs_mul (dst := R_B1) (r₁ := R_S3) (r₂ := R_N) (w := w_q) (τ₀ := τ + 3) (x := x) (coins := coins)
        (g := g15) (d := d₀) (by simp [g15, g14, g13, h12_S3, h12_N, hB1_lt])
      simpa [g15, g14, g13, g16, h12_S3, h12_N] using h
    have s5 : Execs (compile (.instr (.op .add R_S4 R_32 R_C2))) w_q x coins (τ + 4) g16 d₀ g17 d₀ 1 := by
      have h := execs_add (dst := R_S4) (r₁ := R_32) (r₂ := R_C2) (w := w_q) (τ₀ := τ + 4) (x := x) (coins := coins)
        (g := g16) (d := d₀) (by simp [g16, g15, g14, g13, h12_32, h12_C2]; omega)
      simpa [g16, g15, g14, g13, g17, h12_32, h12_C2] using h
    have s6 : Execs (compile (.instr (.op .mul R_B2 R_S4 R_N))) w_q x coins (τ + 5) g17 d₀ g18 d₀ 1 := by
      have h := execs_mul (dst := R_B2) (r₁ := R_S4) (r₂ := R_N) (w := w_q) (τ₀ := τ + 5) (x := x) (coins := coins)
        (g := g17) (d := d₀) (by simp [g17, g16, g15, g14, g13, h12_N, hB2_lt])
      simpa [g17, g16, g15, g14, g13, g18, h12_N] using h
    have s7 : Execs (compile (.instr (.const R_S4 64))) w_q x coins (τ + 6) g18 d₀ g19 d₀ 1 :=
      execs_const (dst := R_S4) (v := 64) (w := w_q) (τ₀ := τ + 6) (x := x) (coins := coins) (g := g18) (d := d₀) (by omega)
    have s8 : Execs (compile (.instr (.op .add R_S4 R_S4 R_C3))) w_q x coins (τ + 7) g19 d₀ g20 d₀ 1 := by
      have h := execs_add (dst := R_S4) (r₁ := R_S4) (r₂ := R_C3) (w := w_q) (τ₀ := τ + 7) (x := x) (coins := coins)
        (g := g19) (d := d₀) (by simp [g19, g18, g17, g16, g15, g14, g13, h12_C3]; omega)
      simpa [g19, g18, g17, g16, g15, g14, g13, g20, h12_C3] using h
    have s9 : Execs (compile (.instr (.op .mul R_B3 R_S4 R_N))) w_q x coins (τ + 8) g20 d₀ g21 d₀ 1 := by
      have h := execs_mul (dst := R_B3) (r₁ := R_S4) (r₂ := R_N) (w := w_q) (τ₀ := τ + 8) (x := x) (coins := coins)
        (g := g20) (d := d₀) (by simp [g20, g19, g18, g17, g16, g15, g14, g13, h12_N, hB3_lt])
      simpa [g20, g19, g18, g17, g16, g15, g14, g13, g21, h12_N] using h
    unfold stmtDecodeB seqList
    exact execs_seq s1 (execs_seq s2 (execs_seq s3 (execs_seq s4 (execs_seq s5 (execs_seq s6
      (execs_seq s7 (execs_seq s8 s9)))))))
  refine ⟨g21, fun coins τ₀ => by unfold stmtDecodeTriple; exact execs_seq (hExA coins τ₀) (hExB coins (τ₀ + 12)),
    by simp [g21, g20, g19, g18, g17, g16, g15, g14, g13, t, decodeTriple, j1, q4, q3, q2, q1],
    by simp [g21, g20, g19, g18, g17, g16, g15, g14, t, decodeTriple, j2, q2, q1],
    by simp [g21, g20, g19, g18, g17, g16, g15, t, decodeTriple, j3],
    by simp [g21, g20, g19, g18, g17, g16, t, decodeTriple, c1, q5, q4, q3, q2, q1],
    by simp [g21, g20, g19, g18, t, decodeTriple, c2, q3, q2, q1],
    by simp [g21, t, decodeTriple, c3, q1], ?_⟩
  intro r hr rc2 rj2 rc3 rj3 rt1 rt2 rt3 rb1 rb2 rb3
  simp only [g21, g20, g19, g18, g17, g16, g15, g14, g13,
    Function.update_of_ne rb3, Function.update_of_ne rb2, Function.update_of_ne rb1,
    Function.update_of_ne rt3, Function.update_of_ne rt2, Function.update_of_ne rt1,
    Function.update_of_ne (ne_lt_S1 R_S4 hr)]
  exact h12_eq r (ne_lt_S1 R_S1 hr) (ne_lt_S1 R_S2 hr) (ne_lt_S1 R_S3 hr) rc2 rj2 rc3 rj3

private def stmtTripleBody (p : Program) (B : ℕ) : Stmt :=
  .seq (.seq stmtDecodeTriple (stmtBuildY B)) (.seq (stmtRepLoop p) (incReg R_C1))

private def stmtTripleWhile (p : Program) (B : ℕ) : Stmt :=
  .whileLt R_C1 R_J1 (stmtTripleBody p B)

private def stmtTripleLoop (p : Program) (B : ℕ) : Stmt :=
  seqList [
    .instr (.op .mul R_S1 R_32 R_L),
    .instr (.op .mul R_J1 R_S1 R_S1),
    .instr (.op .mul R_J1 R_J1 R_S1),
    setZero R_C1,
    stmtTripleWhile p B
  ]

private def stmtFinish : Stmt :=
  .ifZero R_ANS (.halt false) (.halt true)

private lemma stmtFinish_spec {w τ₀ : ℕ} {x : List ℕ} {coins : ℕ → Bool} {g d : ℕ → ℕ}
    (h01 : g R_ANS = 0 ∨ g R_ANS = 1) :
    Halts (compile stmtFinish) w x coins τ₀ g d (decide (g R_ANS = 1)) 1 := by
  unfold stmtFinish
  rcases h01 with h0 | h1
  · rw [h0]; simp only [Nat.zero_ne_one, decide_false]
    exact halts_ifZero_true h0 (halts_halt false w x coins (τ₀ + 1) g d)
  · rw [h1]; simp only [decide_true]
    exact halts_ifZero_false (by rw [h1]; omega) (halts_halt true w x coins (τ₀ + 1) g d)

private abbrev tripleStepCap (p : Program) (T : ℕ → ℕ) (N l_x : ℕ) : ℕ :=
  60 * N + 10 * l_x + repLoopCap p T N l_x + 80

private def yOfTriple {n : ℕ} (a : Fin n → List (Fin n))
    (z : RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1))
    (idx : ℕ) (hidx : idx < (32 * (Nat.clog 2 (n + 1) + 1)) ^ 3) : List ℕ :=
  let t := decodeTriple (Nat.clog 2 (n + 1) + 1) (by omega) idx hidx
  let m1 : Fin n → Bool := fun u => decide ((z.1 t.1 u).val < 2 ^ t.2.1.val)
  let m2 : Fin n → Bool := fun u => decide ((z.2.1 t.2.2.1 u).val < 2 ^ t.2.2.2.1.val)
  let m3 : Fin n → Bool := fun u => decide ((z.2.2 t.2.2.2.2.1 u).val < 2 ^ t.2.2.2.2.2.val)
  encode (fun u => (a u).filter fun v => m1 u && m2 v && decide (u < v)) ++
  encode (fun u => (a u).filter fun v => m2 u && m3 v && decide (u < v)) ++
  encode (fun u => (a u).filter fun v => m3 u && m1 v && decide (v < u))

private lemma stmtTripleBody_spec {p : Program} {B n : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (a : Fin n → List (Fin n)) (hnN : n < (encode a).length)
    (z : RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1))
    (hy3N : ∀ i j k : Fin n → Bool,
      (encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))).length ≤ 3 * (encode a).length)
    (hHaltsAll : ∀ (i j k : Fin n → Bool),
      let y := encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))
      ∀ r : Fin (T y.length) → Bool,
        (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome)
    {idx base : ℕ} (hidx : idx < (32 * (Nat.clog 2 (n + 1) + 1)) ^ 3)
    {g₀ d₀ : ℕ → ℕ}
    (hBase : BaseRegs n (encode a).length (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 ((encode a).length + 2) + 4) g₀)
    (hC1 : g₀ R_C1 = idx) (hJ1 : g₀ R_J1 = (32 * (Nat.clog 2 (n + 1) + 1)) ^ 3)
    (hPB : g₀ R_PBASE = base) (hAns01 : g₀ R_ANS = 0 ∨ g₀ R_ANS = 1)
    (hBaseLo : 100 * (encode a).length ≤ base)
    (hBaseHi : base + M_val (Nat.clog 2 ((encode a).length + 2) + 4) * 2 ^ (2 * B * Nat.clog 2 ((encode a).length + 2)) <
      2 ^ (D_of B * Nat.clog 2 ((encode a).length + 2)))
    (hMemZ : ∀ (c : Fin 32) (u : Fin n),
      d₀ (c.val * n + u.val) = (z.1 c u).val ∧
      d₀ ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
      d₀ ((64 + c.val) * n + u.val) = (z.2.2 c u).val)
    (hPmem : ∀ addr, base ≤ addr → d₀ addr = 0) :
    let N := (encode a).length
    let c_x := Nat.clog 2 (N + 2)
    let l_x := c_x + 4
    let w_q := D_of B * c_x
    let y := yOfTriple a z idx hidx
    let w_p := B * Nat.clog 2 (y.length + 2)
    ∃ (gPre dPre : ℕ → ℕ) (tPre : ℕ), tPre ≤ 60 * N + 10 * l_x + 71 ∧
      (∀ coins τ₀, Execs (compile (.seq stmtDecodeTriple (stmtBuildY B))) w_q (encode a) coins τ₀ g₀ d₀ gPre dPre tPre) ∧
      BaseRegs n N (Nat.clog 2 (n + 1) + 1) l_x gPre ∧
      gPre R_YLEN = y.length ∧ gPre R_MODP = 2 ^ w_p ∧ gPre R_PBASE = base ∧ gPre R_ANS = g₀ R_ANS ∧
      gPre R_C1 = idx ∧ gPre R_J1 = (32 * (Nat.clog 2 (n + 1) + 1)) ^ 3 ∧
      (∀ i < y.length, dPre (96 * N + i) = y.getD i 0) ∧
      (∀ c u, dPre (c.val * n + u.val) = (z.1 c u).val ∧
        dPre ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
        dPre ((64 + c.val) * n + u.val) = (z.2.2 c u).val) ∧
      (∀ addr, base ≤ addr → dPre addr = 0) ∧
      (∀ coins τ₀, ∃ g₁ d₁ dt, dt + 2 ≤ tripleStepCap p T N l_x ∧
        Execs (compile (stmtTripleBody p B)) w_q (encode a) coins τ₀ g₀ d₀ g₁ d₁ dt ∧
        BaseRegs n N (Nat.clog 2 (n + 1) + 1) l_x g₁ ∧
        g₁ R_C1 = idx + 1 ∧ g₁ R_J1 = (32 * (Nat.clog 2 (n + 1) + 1)) ^ 3 ∧
        g₁ R_PBASE = base + M_val l_x * 2 ^ w_p ∧
        g₁ R_PBASE ≤ base + M_val l_x * 2 ^ (2 * B * c_x) ∧
        (g₁ R_ANS = 0 ∨ g₁ R_ANS = 1) ∧ (g₀ R_ANS = 1 → g₁ R_ANS = 1) ∧
        (∀ c u, d₁ (c.val * n + u.val) = (z.1 c u).val ∧
          d₁ ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
          d₁ ((64 + c.val) * n + u.val) = (z.2.2 c u).val) ∧
        (∀ addr, g₁ R_PBASE ≤ addr → d₁ addr = 0)) := by
  intro N c_x l_x w_q y w_p
  let L := Nat.clog 2 (n + 1) + 1
  have hN_eq : (encode a).length = N := rfl
  obtain ⟨hcx2, _, hL1, _, _, _, _, _, hNtri_lt, _⟩ := word_bounds (N := N) hB hnN
  change 2 ≤ c_x at hcx2
  change (32 * L) ^ 3 < 2 ^ w_q at hNtri_lt
  -- 1. stmtDecodeTriple
  obtain ⟨gA, hExA, hTH1, hTH2, hTH3, hB1, hB2, hB3, hALow⟩ :=
    stmtDecodeTriple_spec (x := encode a) hB hnN hBase hC1 hidx
  have hBaseA : BaseRegs n N L l_x gA := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hALow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase.2.2.2.2.2.2.2.2.2.2.2)
  -- 2. stmtBuildY B
  let t := decodeTriple (Nat.clog 2 (n + 1) + 1) (by omega) idx hidx
  obtain ⟨gPre, dPre, tB, htB, hExB, hPreYL, hPreMOD, hPreLow, hPreY, hPreOut⟩ :=
    stmtBuildY_spec hB a hnN z t.1 t.2.2.1 t.2.2.2.2.1 t.2.1 t.2.2.2.1 t.2.2.2.2.2
      hBaseA hB1 hB2 hB3 hTH1 hTH2 hTH3 hMemZ
  have hy_def : y = encode (fun u => (a u).filter fun v =>
      (fun u => decide ((z.1 t.1 u).val < 2 ^ t.2.1.val)) u &&
      (fun u => decide ((z.2.1 t.2.2.1 u).val < 2 ^ t.2.2.2.1.val)) v && decide (u < v)) ++
    encode (fun u => (a u).filter fun v =>
      (fun u => decide ((z.2.1 t.2.2.1 u).val < 2 ^ t.2.2.2.1.val)) u &&
      (fun u => decide ((z.2.2 t.2.2.2.2.1 u).val < 2 ^ t.2.2.2.2.2.val)) v && decide (u < v)) ++
    encode (fun u => (a u).filter fun v =>
      (fun u => decide ((z.2.2 t.2.2.2.2.1 u).val < 2 ^ t.2.2.2.2.2.val)) u &&
      (fun u => decide ((z.1 t.1 u).val < 2 ^ t.2.1.val)) v && decide (v < u)) := rfl
  have hyLen : y.length ≤ 3 * N := hy3N _ _ _
  have hHaltsY : ∀ r : Fin (T y.length) → Bool,
      (run p w_p y (coinsOf r) (T y.length) (init y.length)).isSome := hHaltsAll _ _ _
  have hPre_low : ∀ r < R_S1, r ≠ R_YLEN → r ≠ R_MODP → r ≠ R_C2 → r ≠ R_J2 → r ≠ R_C3 → r ≠ R_J3 →
      r ≠ R_TH1 → r ≠ R_TH2 → r ≠ R_TH3 → r ≠ R_B1 → r ≠ R_B2 → r ≠ R_B3 → gPre r = g₀ r :=
    fun r hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
      rw [hPreLow r hr h1 h2, hALow r hr h3 h4 h5 h6 h7 h8 h9 h10 h11 h12]
  have hBasePre : BaseRegs n N L l_x gPre := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.2.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.2.2.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.2.2.2.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.2.2.2.2.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.2.2.2.2.2.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.2.2.2.2.2.2.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hPreLow _ (by decide) (by decide) (by decide)]; exact hBaseA.2.2.2.2.2.2.2.2.2.2.2)
  have hPrePB : gPre R_PBASE = base := by
    rw [hPre_low R_PBASE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPB]
  have hPreANS : gPre R_ANS = g₀ R_ANS :=
    hPre_low R_ANS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hPreC1 : gPre R_C1 = idx := by
    rw [hPre_low R_C1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hC1]
  have hPreJ1 : gPre R_J1 = (32 * L) ^ 3 := by
    rw [hPre_low R_J1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hJ1]
  have hPreMemZ : ∀ c u, dPre (c.val * n + u.val) = (z.1 c u).val ∧
      dPre ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
      dPre ((64 + c.val) * n + u.val) = (z.2.2 c u).val := by
    intro c u
    have hc := c.isLt; have hu := u.isLt
    have h0 : c.val * n + u.val < 96 * N := by
      have : c.val * n + u.val < (c.val + 1) * n := by ring_nf; omega
      have : (c.val + 1) * n ≤ 96 * N := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h1 : (32 + c.val) * n + u.val < 96 * N := by
      have : (32 + c.val) * n + u.val < (32 + c.val + 1) * n := by ring_nf; omega
      have : (32 + c.val + 1) * n ≤ 96 * N := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h2 : (64 + c.val) * n + u.val < 96 * N := by
      have : (64 + c.val) * n + u.val < (64 + c.val + 1) * n := by ring_nf; omega
      have : (64 + c.val + 1) * n ≤ 96 * N := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact ⟨by rw [hPreOut _ (by omega)]; exact (hMemZ c u).1,
           by rw [hPreOut _ (by omega)]; exact (hMemZ c u).2.1,
           by rw [hPreOut _ (by omega)]; exact (hMemZ c u).2.2⟩
  have hBaseLo' : 100 * N ≤ base := hBaseLo
  have hBaseHi' : base + M_val l_x * 2 ^ (2 * B * c_x) < 2 ^ w_q := hBaseHi
  have hidx' : idx < (32 * L) ^ 3 := hidx
  have hPrePmem : ∀ addr, base ≤ addr → dPre addr = 0 := fun addr ha => by
    rw [hPreOut addr (by rw [← hy_def]; omega)]; exact hPmem addr ha
  have hwp_le : w_p ≤ 2 * B * c_x := by
    obtain ⟨_, hcy_le⟩ := clog_y_le (N := N) (by omega) hyLen
    have : Nat.clog 2 (y.length + 2) ≤ 2 * c_x := by omega
    calc B * Nat.clog 2 (y.length + 2) ≤ B * (2 * c_x) := Nat.mul_le_mul_left B this
      _ = 2 * B * c_x := by ring
  have h2wp_le : 2 ^ w_p ≤ 2 ^ (2 * B * c_x) := Nat.pow_le_pow_right (by omega) hwp_le
  have hPbase_wp : base + M_val l_x * 2 ^ w_p < 2 ^ w_q := by
    have : M_val l_x * 2 ^ w_p ≤ M_val l_x * 2 ^ (2 * B * c_x) := Nat.mul_le_mul_left _ h2wp_le
    omega
  refine ⟨gPre, dPre, 21 + tB, by change tB ≤ 60 * N + 10 * l_x + 50 at htB; omega,
    fun coins τ₀ => execs_seq (hExA coins τ₀) (hExB coins (τ₀ + 21)),
    hBasePre, hPreYL, hPreMOD, hPrePB, hPreANS, hPreC1, hPreJ1, hPreY, hPreMemZ, hPrePmem, ?_⟩
  intro coins τ₀
  obtain ⟨gR, dR, dtR, hdtR, hExR, hRPB, hRAns01, hRAns1, _, hRLow, hRMem⟩ :=
    stmtRepLoop_spec hB hMono hnN hyLen hHaltsY hBasePre hPreYL hPreMOD hPrePB
      (by rw [hPreANS]; exact hAns01) (by omega) hPbase_wp hPreY hPrePmem coins (τ₀ + (21 + tB))
  have hR_ONE : gR R_ONE = 1 := by
    rw [hRLow R_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBasePre.2.2.1]
  have hR_C1 : gR R_C1 = idx := by
    rw [hRLow R_C1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPreC1]
  set g1 := Function.update gR R_C1 (idx + 1)
  have hg1_eq : ∀ r, r ≠ R_C1 → g1 r = gR r := fun r hr => Function.update_of_ne hr _ _
  have hExInc : Execs (compile (incReg R_C1)) w_q (encode a) coins (τ₀ + (21 + tB) + dtR) gR dR g1 dR 1 := by
    have h := execs_incReg (r := R_C1) (w := w_q) (τ₀ := τ₀ + (21 + tB) + dtR) (x := encode a)
      (coins := coins) (g := gR) (d := dR) hR_ONE (by rw [hR_C1]; omega)
    rw [hR_C1] at h; exact h
  have hExBody : Execs (compile (stmtTripleBody p B)) w_q (encode a) coins τ₀ g₀ d₀ g1 dR ((21 + tB) + (dtR + 1)) := by
    unfold stmtTripleBody
    exact execs_seq (execs_seq (hExA coins τ₀) (hExB coins (τ₀ + 21)))
      (execs_seq hExR hExInc)
  have hBase1 : BaseRegs n N L l_x g1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.2.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.2.2.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.2.2.2.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.2.2.2.2.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.2.2.2.2.2.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hg1_eq _ (by decide), hRLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBasePre.2.2.2.2.2.2.2.2.2.2.2)
  have h1PB : g1 R_PBASE = base + M_val l_x * 2 ^ w_p := by rw [hg1_eq R_PBASE (by decide), hRPB]
  refine ⟨g1, dR, (21 + tB) + (dtR + 1), by
      dsimp only [tripleStepCap]
      change tB ≤ 60 * N + 10 * l_x + 50 at htB
      change dtR ≤ repLoopCap p T N l_x at hdtR
      omega,
    hExBody, hBase1,
    by simp [g1], by rw [hg1_eq R_J1 (by decide), hRLow R_J1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPreJ1],
    h1PB, by rw [h1PB]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h2wp_le) base,
    by rw [hg1_eq R_ANS (by decide)]; exact hRAns01, fun h => by rw [hg1_eq R_ANS (by decide)]; exact hRAns1 (by rw [hPreANS, h]),
    fun c u => by
      have hc := c.isLt; have hu := u.isLt
      have h0 : c.val * n + u.val < 96 * N := by
        have : c.val * n + u.val < (c.val + 1) * n := by ring_nf; omega
        have : (c.val + 1) * n ≤ 96 * N := Nat.mul_le_mul (by omega) (by omega); omega
      have h1 : (32 + c.val) * n + u.val < 96 * N := by
        have : (32 + c.val) * n + u.val < (32 + c.val + 1) * n := by ring_nf; omega
        have : (32 + c.val + 1) * n ≤ 96 * N := Nat.mul_le_mul (by omega) (by omega); omega
      have h2 : (64 + c.val) * n + u.val < 96 * N := by
        have : (64 + c.val) * n + u.val < (64 + c.val + 1) * n := by ring_nf; omega
        have : (64 + c.val + 1) * n ≤ 96 * N := Nat.mul_le_mul (by omega) (by omega); omega
      exact ⟨by rw [hRMem _ (by omega)]; exact (hPreMemZ c u).1,
             by rw [hRMem _ (by omega)]; exact (hPreMemZ c u).2.1,
             by rw [hRMem _ (by omega)]; exact (hPreMemZ c u).2.2⟩,
    fun addr ha => by
      rw [h1PB] at ha
      rw [hRMem addr (fun ⟨_, hlt⟩ => not_lt_of_ge ha hlt)]
      exact hPrePmem addr (by omega)⟩

private lemma stmtTripleWhile_exec {p : Program} {B n : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (a : Fin n → List (Fin n)) (hnN : n < (encode a).length)
    (z : RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1))
    (hy3N : ∀ i j k : Fin n → Bool,
      (encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))).length ≤ 3 * (encode a).length)
    (hHaltsAll : ∀ (i j k : Fin n → Bool),
      let y := encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))
      ∀ r : Fin (T y.length) → Bool,
        (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome) :
    let N := (encode a).length
    let c_x := Nat.clog 2 (N + 2)
    let l_x := c_x + 4
    let L := Nat.clog 2 (n + 1) + 1
    let w_q := D_of B * c_x
    ∀ rem idx base (g₀ d₀ : ℕ → ℕ) (coins : ℕ → Bool) (τ₀ : ℕ),
      idx + rem = (32 * L) ^ 3 →
      BaseRegs n N L l_x g₀ →
      g₀ R_C1 = idx → g₀ R_J1 = (32 * L) ^ 3 → g₀ R_PBASE = base →
      (g₀ R_ANS = 0 ∨ g₀ R_ANS = 1) →
      100 * N ≤ base →
      base + rem * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q →
      (∀ (c : Fin 32) (u : Fin n),
        d₀ (c.val * n + u.val) = (z.1 c u).val ∧
        d₀ ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
        d₀ ((64 + c.val) * n + u.val) = (z.2.2 c u).val) →
      (∀ addr, base ≤ addr → d₀ addr = 0) →
      ∃ g₁ d₁ dt, dt ≤ rem * tripleStepCap p T N l_x + 2 ∧
        Execs (compile (stmtTripleWhile p B)) w_q (encode a) coins τ₀ g₀ d₀ g₁ d₁ dt ∧
        (g₁ R_ANS = 0 ∨ g₁ R_ANS = 1) ∧ (g₀ R_ANS = 1 → g₁ R_ANS = 1) := by
  intro N c_x l_x L w_q rem
  induction rem with
  | zero =>
    intro idx base g₀ d₀ coins τ₀ hir hBase hC1 hJ1 _ hAns01 _ _ _ _
    have hge : g₀ R_J1 ≤ g₀ R_C1 := by omega
    exact ⟨g₀, d₀, 2, by omega, execs_whileLt_exit hge hBase.2.2.2.2.1, hAns01, fun h => h⟩
  | succ rem ih =>
    intro idx base g₀ d₀ coins τ₀ hir hBase hC1 hJ1 hPB hAns01 hBLo hBHi hMemZ hPmem
    have hidx : idx < (32 * L) ^ 3 := by omega
    have hlt : g₀ R_C1 < g₀ R_J1 := by omega
    have hB1 : base + M_val l_x * 2 ^ (2 * B * c_x) < 2 ^ w_q := by
      have hsp : (rem + 1) * (M_val l_x * 2 ^ (2 * B * c_x)) =
          rem * (M_val l_x * 2 ^ (2 * B * c_x)) + M_val l_x * 2 ^ (2 * B * c_x) := by ring
      omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBody⟩ :=
      stmtTripleBody_spec hB hMono a hnN z hy3N hHaltsAll hidx hBase hC1 hJ1 hPB hAns01 hBLo hB1 hMemZ hPmem
    obtain ⟨ga, da, dta, hdta, hExA, hBaseA, haC1, haJ1, haPB, haPBle, haAns01, haAns1, haMemZ, haPmem⟩ :=
      hBody coins (τ₀ + 1)
    change dta + 2 ≤ tripleStepCap p T N l_x at hdta
    change ga R_PBASE ≤ base + M_val l_x * 2 ^ (2 * B * c_x) at haPBle
    have hBHi' : ga R_PBASE + rem * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q := by
      have hsp : (rem + 1) * (M_val l_x * 2 ^ (2 * B * c_x)) =
          M_val l_x * 2 ^ (2 * B * c_x) + rem * (M_val l_x * 2 ^ (2 * B * c_x)) := by ring
      omega
    obtain ⟨g₁, d₁, dtr, hdtr, hExR, h1Ans01, h1Ans1⟩ :=
      ih (idx + 1) (ga R_PBASE) ga da coins (τ₀ + (1 + dta + 1)) (by omega) hBaseA
        haC1 haJ1 rfl haAns01 (by rw [haPB]; omega) hBHi' haMemZ haPmem
    refine ⟨g₁, d₁, 1 + dta + 1 + dtr, ?_,
      execs_whileLt_step hlt hBaseA.2.2.2.2.1 hExA hExR, h1Ans01, fun h => h1Ans1 (haAns1 h)⟩
    have : (rem + 1) * tripleStepCap p T N l_x =
        tripleStepCap p T N l_x + rem * tripleStepCap p T N l_x := by ring
    omega

private lemma stmtTripleBody_prob {p : Program} {B n : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (a : Fin n → List (Fin n)) (hnN : n < (encode a).length)
    (z : RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1))
    (hy3N : ∀ i j k : Fin n → Bool,
      (encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))).length ≤ 3 * (encode a).length)
    (hHaltsAll : ∀ (i j k : Fin n → Bool),
      let y := encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))
      ∀ r : Fin (T y.length) → Bool,
        (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome)
    {idx base m : ℕ} (hidx : idx < (32 * (Nat.clog 2 (n + 1) + 1)) ^ 3)
    {g₀ d₀ : ℕ → ℕ}
    (hm : tripleStepCap p T (encode a).length (Nat.clog 2 ((encode a).length + 2) + 4) ≤ m)
    (hBase : BaseRegs n (encode a).length (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 ((encode a).length + 2) + 4) g₀)
    (hC1 : g₀ R_C1 = idx) (hJ1 : g₀ R_J1 = (32 * (Nat.clog 2 (n + 1) + 1)) ^ 3)
    (hPB : g₀ R_PBASE = base) (hAns0 : g₀ R_ANS = 0)
    (hBaseLo : 100 * (encode a).length ≤ base)
    (hBaseHi : base + M_val (Nat.clog 2 ((encode a).length + 2) + 4) * 2 ^ (2 * B * Nat.clog 2 ((encode a).length + 2)) <
      2 ^ (D_of B * Nat.clog 2 ((encode a).length + 2)))
    (hMemZ : ∀ (c : Fin 32) (u : Fin n),
      d₀ (c.val * n + u.val) = (z.1 c u).val ∧
      d₀ ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
      d₀ ((64 + c.val) * n + u.val) = (z.2.2 c u).val)
    (hPmem : ∀ addr, base ≤ addr → d₀ addr = 0)
    (outAns : (Fin m → Bool) → ℕ)
    (hout : ∀ r : Fin m → Bool, ∃ g₁ d₁ dt,
      Execs (compile (stmtTripleBody p B)) (D_of B * Nat.clog 2 ((encode a).length + 2)) (encode a) (coinsOf r) 1 g₀ d₀ g₁ d₁ dt ∧
      outAns r = g₁ R_ANS)
    (b : Bool)
    (hBias : let y := yOfTriple a z idx hidx
      let l_y := Nat.clog 2 (y.length + 2) + 4
      (l_y + 1) * 2 ^ (T y.length) ≤ 2 * l_y *
        (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
          run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length) = some b).card) :
    let L := Nat.clog 2 (n + 1) + 1
    1 - 1 / (16 * ((32 * L) ^ 3 : ℝ)) ≤
      bitAvg m (fun r => if outAns r = b.toNat then (1 : ℝ) else 0) := by
  intro L
  set N := (encode a).length
  set c_x := Nat.clog 2 (N + 2)
  set l_x := c_x + 4
  set w_q := D_of B * c_x
  set y := yOfTriple a z idx hidx
  set w_p := B * Nat.clog 2 (y.length + 2)
  have hN_eq : (encode a).length = N := rfl
  obtain ⟨gPre, dPre, tPre, htPre, hExPre, hBasePre, hPreYL, hPreMOD, hPrePB, hPreANS,
      hPreC1, hPreJ1, hPreY, hPreMemZ, hPrePmem, _⟩ :=
    stmtTripleBody_spec hB hMono a hnN z hy3N hHaltsAll hidx hBase hC1 hJ1 hPB (Or.inl hAns0) hBaseLo hBaseHi hMemZ hPmem
  change tPre ≤ 60 * N + 10 * l_x + 71 at htPre
  change tripleStepCap p T N l_x ≤ m at hm
  have hyLen : y.length ≤ 3 * N := hy3N _ _ _
  have hHaltsY : ∀ r : Fin (T y.length) → Bool,
      (run p w_p y (coinsOf r) (T y.length) (init y.length)).isSome := hHaltsAll _ _ _
  have hwp_le : w_p ≤ 2 * B * c_x := by
    have hcx2 : 2 ≤ c_x := (word_bounds hB hnN).1
    obtain ⟨_, hcy_le⟩ := clog_y_le (N := N) (by omega) hyLen
    have : Nat.clog 2 (y.length + 2) ≤ 2 * c_x := by omega
    calc B * Nat.clog 2 (y.length + 2) ≤ B * (2 * c_x) := Nat.mul_le_mul_left B this
      _ = 2 * B * c_x := by ring
  have hPbase_wp : base + M_val l_x * 2 ^ w_p < 2 ^ w_q := by
    have h1 : 2 ^ w_p ≤ 2 ^ (2 * B * c_x) := Nat.pow_le_pow_right (by omega) hwp_le
    have h2 : M_val l_x * 2 ^ w_p ≤ M_val l_x * 2 ^ (2 * B * c_x) := Nat.mul_le_mul_left _ h1
    omega
  have hstop_le : 1 + tPre ≤ m := by dsimp only [tripleStepCap] at hm; omega
  have hm' : repLoopCap p T N l_x ≤ m - (1 + tPre) := by dsimp only [tripleStepCap] at hm; omega
  have hNtri_lt : (32 * L) ^ 3 < 2 ^ w_q := (word_bounds (N := N) hB hnN).2.2.2.2.2.2.2.2.1
  have hstep := bitAvg_prefix_ge (fun _ : Fin m → Bool => 1 + tPre) (fun _ => hstop_le) (fun _ _ _ => rfl)
    (fun r => if outAns r = b.toNat then (1 : ℝ) else 0)
    (fun _ => 1 - 1 / (16 * ((32 * L) ^ 3 : ℝ))) (fun _ _ _ => rfl) (fun r₀ => by
      let glue : (Fin (m - (1 + tPre)) → Bool) → (Fin m → Bool) := fun suf idx' =>
        if h : idx'.val < 1 + tPre then r₀ idx' else suf ⟨idx'.val - (1 + tPre), by omega⟩
      apply stmtRepLoop_prob (x := encode a) hB hMono hnN hyLen hHaltsY hm' hBasePre hPreYL hPreMOD hPrePB
        (by rw [hPreANS, hAns0]) (by omega) hPbase_wp hPreY hPrePmem
        (fun suf => outAns (glue suf)) ?_ b hBias
      intro suf
      obtain ⟨gR, dR, dtR, hdtR, hExR, _, _, _, _, hRLow, _⟩ :=
        stmtRepLoop_spec hB hMono hnN hyLen hHaltsY hBasePre hPreYL hPreMOD hPrePB
          (Or.inl (by rw [hPreANS, hAns0])) (by omega) hPbase_wp hPreY hPrePmem (coinsOf suf) 0
      refine ⟨gR, dR, dtR, hExR, ?_⟩
      have hExR_gl : Execs (compile (stmtRepLoop p)) w_q (encode a) (coinsOf (glue suf)) (1 + tPre) gPre dPre gR dR dtR := by
        apply execs_time_shift hExR
        intro j hj
        change dtR ≤ repLoopCap p T N l_x at hdtR
        have hjlt : j < m - (1 + tPre) := by omega
        have hsum : 1 + tPre + j < m := by omega
        simp only [Nat.zero_add, coinsOf, hjlt, hsum, ↓reduceDIte]
        dsimp only [glue]
        rw [dif_neg (by omega)]
        exact congrArg suf (Fin.ext (Nat.add_sub_cancel_left (1 + tPre) j).symm)
      have hR_ONE : gR R_ONE = 1 := by
        rw [hRLow R_ONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBasePre.2.2.1]
      have hR_C1 : gR R_C1 = idx := by
        rw [hRLow R_C1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPreC1]
      have hExInc := execs_incReg (r := R_C1) (w := w_q) (τ₀ := 1 + tPre + dtR) (x := encode a)
        (coins := coinsOf (glue suf)) (g := gR) (d := dR) hR_ONE (by
          have hidx' : idx < (32 * L) ^ 3 := hidx
          rw [hR_C1]; omega)
      have hExBody : Execs (compile (stmtTripleBody p B)) w_q (encode a) (coinsOf (glue suf)) 1 g₀ d₀
          (Function.update gR R_C1 (gR R_C1 + 1)) dR (tPre + (dtR + 1)) := by
        unfold stmtTripleBody
        exact execs_seq (hExPre (coinsOf (glue suf)) 1) (execs_seq hExR_gl hExInc)
      obtain ⟨gFin, dFin, dtFin, hExFin, hOutEq⟩ := hout (glue suf)
      obtain ⟨_, hg_eq, _⟩ := execs_det hExFin hExBody
      rw [hOutEq, hg_eq]; simp)
  rw [bitAvg_const] at hstep; exact hstep

private lemma stmtTripleWhile_prob_true {p : Program} {B n : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (a : Fin n → List (Fin n)) (hnN : n < (encode a).length)
    (z : RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1))
    (hy3N : ∀ i j k : Fin n → Bool,
      (encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))).length ≤ 3 * (encode a).length)
    (hHaltsAll : ∀ (i j k : Fin n → Bool),
      let y := encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))
      ∀ r : Fin (T y.length) → Bool,
        (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome) :
    let N := (encode a).length
    let c_x := Nat.clog 2 (N + 2)
    let l_x := c_x + 4
    let L := Nat.clog 2 (n + 1) + 1
    let w_q := D_of B * c_x
    ∀ rem idx base (g₀ d₀ : ℕ → ℕ) (m : ℕ) (outAns : (Fin m → Bool) → ℕ),
      idx + rem = (32 * L) ^ 3 →
      rem * tripleStepCap p T N l_x + 2 ≤ m →
      BaseRegs n N L l_x g₀ →
      g₀ R_C1 = idx → g₀ R_J1 = (32 * L) ^ 3 → g₀ R_PBASE = base →
      (g₀ R_ANS = 0 ∨ g₀ R_ANS = 1) →
      100 * N ≤ base →
      base + rem * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q →
      (∀ (c : Fin 32) (u : Fin n),
        d₀ (c.val * n + u.val) = (z.1 c u).val ∧
        d₀ ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
        d₀ ((64 + c.val) * n + u.val) = (z.2.2 c u).val) →
      (∀ addr, base ≤ addr → d₀ addr = 0) →
      (∀ r : Fin m → Bool, ∃ g₁ d₁ dt,
        Execs (compile (stmtTripleWhile p B)) w_q (encode a) (coinsOf r) 0 g₀ d₀ g₁ d₁ dt ∧
        outAns r = g₁ R_ANS) →
      (g₀ R_ANS = 1 ∨ ∃ (idx' : ℕ) (hidx' : idx' < (32 * L) ^ 3), idx ≤ idx' ∧
        let y := yOfTriple a z idx' hidx'
        let l_y := Nat.clog 2 (y.length + 2) + 4
        (l_y + 1) * 2 ^ (T y.length) ≤ 2 * l_y *
          (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
            run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length) = some true).card) →
      (15 / 16 : ℝ) ≤ bitAvg m (fun r => if outAns r = 1 then (1 : ℝ) else 0) := by
  intro N c_x l_x L w_q rem
  induction rem with
  | zero =>
    intro idx base g₀ d₀ m outAns hir _ hBase hC1 hJ1 _ _ _ _ _ _ hout hCond
    have h1 : g₀ R_ANS = 1 := by
      rcases hCond with h | ⟨idx', hidx', hle, _⟩
      · exact h
      · omega
    have hAll : ∀ r : Fin m → Bool, outAns r = 1 := fun r => by
      obtain ⟨g₁, d₁, dt, hEx, hOut⟩ := hout r
      have h0 := execs_whileLt_exit (a := R_C1) (b := R_J1) (body := stmtTripleBody p B)
        (w := w_q) (x := encode a) (coins := coinsOf r) (τ₀ := 0) (g := g₀) (d := d₀) (by omega) hBase.2.2.2.2.1
      obtain ⟨_, hg, _⟩ := execs_det hEx h0
      rw [hOut, hg, h1]
    simp only [hAll, ↓reduceIte]
    rw [bitAvg_const]; norm_num
  | succ rem ih =>
    intro idx base g₀ d₀ m outAns hir hm hBase hC1 hJ1 hPB hAns01 hBLo hBHi hMemZ hPmem hout hCond
    by_cases hAlready : g₀ R_ANS = 1
    · have hAll : ∀ r : Fin m → Bool, outAns r = 1 := fun r => by
        obtain ⟨g₁, d₁, dt, _, hEx, _, hA1⟩ :=
          stmtTripleWhile_exec hB hMono a hnN z hy3N hHaltsAll (rem + 1) idx base g₀ d₀ (coinsOf r) 0
            hir hBase hC1 hJ1 hPB hAns01 hBLo hBHi hMemZ hPmem
        obtain ⟨g₁', d₁', dt', hEx', hOut⟩ := hout r
        obtain ⟨_, hg, _⟩ := execs_det hEx' hEx
        rw [hOut, hg]; exact hA1 hAlready
      simp only [hAll, ↓reduceIte]
      rw [bitAvg_const]; norm_num
    · have hAns0 : g₀ R_ANS = 0 := by rcases hAns01 with h0 | h1; exact h0; exact absurd h1 hAlready
      obtain ⟨idx', hidx', hle, hBias⟩ : ∃ (idx' : ℕ) (hidx' : idx' < (32 * L) ^ 3), idx ≤ idx' ∧
          let y := yOfTriple a z idx' hidx'
          let l_y := Nat.clog 2 (y.length + 2) + 4
          (l_y + 1) * 2 ^ (T y.length) ≤ 2 * l_y *
            (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
              run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length) = some true).card := by
        rcases hCond with h | h; exact absurd h hAlready; exact h
      have hidx : idx < (32 * L) ^ 3 := by omega
      have hlt : g₀ R_C1 < g₀ R_J1 := by omega
      have hB1 : base + M_val l_x * 2 ^ (2 * B * c_x) < 2 ^ w_q := by
        have hsp : (rem + 1) * (M_val l_x * 2 ^ (2 * B * c_x)) =
            rem * (M_val l_x * 2 ^ (2 * B * c_x)) + M_val l_x * 2 ^ (2 * B * c_x) := by ring
        omega
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBodyAll⟩ :=
        stmtTripleBody_spec hB hMono a hnN z hy3N hHaltsAll hidx hBase hC1 hJ1 hPB (Or.inl hAns0) hBLo hB1 hMemZ hPmem
      let stepRes := fun r : Fin m → Bool => hBodyAll (coinsOf r) 1
      let stop : (Fin m → Bool) → ℕ := fun r => 1 + (stepRes r).choose_spec.choose_spec.choose + 1
      have hstop_cap : ∀ r, stop r ≤ tripleStepCap p T N l_x := fun r => by
        have h := (stepRes r).choose_spec.choose_spec.choose_spec.1
        change (stepRes r).choose_spec.choose_spec.choose + 2 ≤ tripleStepCap p T N l_x at h
        dsimp only [stop]; omega
      have hstop_le : ∀ r, stop r ≤ m := fun r => by
        have h1 := hstop_cap r
        have h2 : (rem + 1) * tripleStepCap p T N l_x =
            tripleStepCap p T N l_x + rem * tripleStepCap p T N l_x := by ring
        omega
      let bodyAns : (Fin m → Bool) → ℕ := fun r => (stepRes r).choose R_ANS
      have hstep_pref : ∀ r₁ r₂ : Fin m → Bool,
          (∀ i : Fin m, i.val < stop r₁ → r₁ i = r₂ i) →
          stop r₂ = stop r₁ ∧ bodyAns r₂ = bodyAns r₁ := by
        intro r₁ r₂ hag
        set ga₁ := (stepRes r₁).choose
        set da₁ := (stepRes r₁).choose_spec.choose
        set dta₁ := (stepRes r₁).choose_spec.choose_spec.choose
        have hs₁ := (stepRes r₁).choose_spec.choose_spec.choose_spec
        set ga₂ := (stepRes r₂).choose
        set da₂ := (stepRes r₂).choose_spec.choose
        set dta₂ := (stepRes r₂).choose_spec.choose_spec.choose
        have hs₂ := (stepRes r₂).choose_spec.choose_spec.choose_spec
        have hshift : Execs (compile (stmtTripleBody p B)) w_q (encode a) (coinsOf r₂) 1 g₀ d₀ ga₁ da₁ dta₁ := by
          refine execs_coin_indep (fun j hj => ?_) hs₁.2.1
          have hjlt : 1 + j < stop r₁ := by dsimp only [stop, dta₁]; omega
          have hjm : 1 + j < m := lt_of_lt_of_le hjlt (hstop_le r₁)
          simp only [coinsOf, hjm, ↓reduceDIte]
          exact hag ⟨1 + j, hjm⟩ hjlt
        obtain ⟨hdt_eq, hg_eq, _⟩ := execs_det hs₂.2.1 hshift
        exact ⟨by dsimp only [stop]; omega, congrFun hg_eq R_ANS⟩
      -- Helper to connect glue suf to remaining while loop
      have hGlue : ∀ (r₀ : Fin m → Bool) (suf : Fin (m - stop r₀) → Bool),
          let ga := (stepRes r₀).choose
          let da := (stepRes r₀).choose_spec.choose
          let glue : Fin m → Bool := fun i =>
            if h : i.val < stop r₀ then r₀ i else suf ⟨i.val - stop r₀, by have := hstop_le r₀; omega⟩
          ∃ g₁ d₁ dtR, Execs (compile (stmtTripleWhile p B)) w_q (encode a) (coinsOf suf) 0 ga da g₁ d₁ dtR ∧
            outAns glue = g₁ R_ANS := by
        intro r₀ suf
        set ga := (stepRes r₀).choose
        set da := (stepRes r₀).choose_spec.choose
        set dta := (stepRes r₀).choose_spec.choose_spec.choose
        rcases (stepRes r₀).choose_spec.choose_spec.choose_spec with
          ⟨hdta, hExA, hBaseA, haC1, haJ1, haPB, haPBle, haAns01, _, haMemZ, haPmem⟩
        change ga R_PBASE ≤ base + M_val l_x * 2 ^ (2 * B * c_x) at haPBle
        change ga R_PBASE = base + M_val l_x * 2 ^ (B * Nat.clog 2 ((yOfTriple a z idx hidx).length + 2)) at haPB
        let glue : Fin m → Bool := fun i =>
          if h : i.val < stop r₀ then r₀ i else suf ⟨i.val - stop r₀, by have := hstop_le r₀; omega⟩
        have hBHi' : ga R_PBASE + rem * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q := by
          have hsp : (rem + 1) * (M_val l_x * 2 ^ (2 * B * c_x)) =
              M_val l_x * 2 ^ (2 * B * c_x) + rem * (M_val l_x * 2 ^ (2 * B * c_x)) := by ring
          omega
        obtain ⟨g₁, d₁, dtR, hdtR, hExR, _, _⟩ :=
          stmtTripleWhile_exec hB hMono a hnN z hy3N hHaltsAll rem (idx + 1) (ga R_PBASE) ga da (coinsOf suf) 0
            (by rw [Nat.add_right_comm]; exact hir) hBaseA haC1 haJ1 rfl haAns01 (by rw [haPB]; omega) hBHi' haMemZ haPmem
        have hm' : rem * tripleStepCap p T N l_x + 2 ≤ m - stop r₀ := by
          have h1 := hstop_cap r₀
          have h2 : (rem + 1) * tripleStepCap p T N l_x =
              tripleStepCap p T N l_x + rem * tripleStepCap p T N l_x := by ring
          omega
        have hExA_gl : Execs (compile (stmtTripleBody p B)) w_q (encode a) (coinsOf glue) 1 g₀ d₀ ga da dta := by
          refine execs_coin_indep (fun j hj => ?_) hExA
          have hjlt : 1 + j < stop r₀ := by dsimp only [stop, dta]; omega
          have hjm : 1 + j < m := lt_of_lt_of_le hjlt (hstop_le r₀)
          simp [coinsOf, glue, hjm, hjlt]
        have hExR_gl : Execs (compile (stmtTripleWhile p B)) w_q (encode a) (coinsOf glue) (0 + (1 + dta + 1)) ga da g₁ d₁ dtR := by
          apply execs_time_shift hExR
          intro j hj
          change dtR ≤ rem * tripleStepCap p T N l_x + 2 at hdtR
          have hjlt : j < m - stop r₀ := by omega
          have hcond : 1 + dta + 1 + j < m := by dsimp only [stop, dta] at hjlt ⊢; omega
          simp only [Nat.zero_add, coinsOf, hjlt, ↓reduceDIte]
          rw [dif_pos hcond]
          dsimp only [glue]
          rw [dif_neg (by dsimp only [stop, dta]; omega)]
          congr 1; ext; dsimp only [stop, dta]; omega
        have hExFull := execs_whileLt_step hlt hBaseA.2.2.2.2.1 hExA_gl hExR_gl
        obtain ⟨g₁', d₁', dt', hEx', hOut'⟩ := hout glue
        obtain ⟨_, hg_eq, _⟩ := execs_det hEx' hExFull
        exact ⟨g₁, d₁, dtR, hExR, by rw [hOut', hg_eq]⟩
      by_cases hHit : idx' = idx
      · -- Witness is the CURRENT triple idx!
        subst hHit
        let val : (Fin m → Bool) → ℝ := fun r => if bodyAns r = 1 then (1 : ℝ) else 0
        have hge := bitAvg_prefix_ge stop hstop_le (fun r₁ r₂ hag => (hstep_pref r₁ r₂ hag).1)
          (fun r => if outAns r = 1 then (1 : ℝ) else 0) val
          (fun r₁ r₂ hag => by dsimp only [val]; rw [(hstep_pref r₁ r₂ hag).2])
          (fun r₀ => by
            dsimp only [val]
            split_ifs with hba
            · set ga := (stepRes r₀).choose
              set da := (stepRes r₀).choose_spec.choose
              rcases (stepRes r₀).choose_spec.choose_spec.choose_spec with
                ⟨_, _, hBaseA, haC1, haJ1, haPB, haPBle, haAns01, _, haMemZ, haPmem⟩
              change ga R_PBASE ≤ base + M_val l_x * 2 ^ (2 * B * c_x) at haPBle
              change ga R_PBASE = base + M_val l_x * 2 ^ (B * Nat.clog 2 ((yOfTriple a z idx' hidx).length + 2)) at haPB
              have hBHi' : ga R_PBASE + rem * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q := by
                have hsp : (rem + 1) * (M_val l_x * 2 ^ (2 * B * c_x)) =
                    M_val l_x * 2 ^ (2 * B * c_x) + rem * (M_val l_x * 2 ^ (2 * B * c_x)) := by ring
                omega
              have h1all : ∀ suf : Fin (m - stop r₀) → Bool,
                  outAns (fun i => if h : i.val < stop r₀ then r₀ i else suf ⟨i.val - stop r₀, by have := hstop_le r₀; omega⟩) = 1 := by
                intro suf
                obtain ⟨g₁, d₁, dtR, hExR, hOutEq⟩ := hGlue r₀ suf
                obtain ⟨g₁', d₁', dtR', _, hExR', _, hA1⟩ :=
                  stmtTripleWhile_exec hB hMono a hnN z hy3N hHaltsAll rem (idx' + 1) (ga R_PBASE) ga da (coinsOf suf) 0
                    (by rw [Nat.add_right_comm]; exact hir) hBaseA haC1 haJ1 rfl haAns01 (by rw [haPB]; omega) hBHi' haMemZ haPmem
                obtain ⟨_, hg_eq, _⟩ := execs_det hExR hExR'
                rw [hOutEq, hg_eq]; exact hA1 hba
              simp only [h1all, ↓reduceIte, bitAvg_const, le_refl]
            · unfold bitAvg; apply div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (pow_nonneg (by norm_num) _))
        have hbody_ge := stmtTripleBody_prob hB hMono a hnN z hy3N hHaltsAll hidx' (by
            change tripleStepCap p T N l_x ≤ m
            have h2 : (rem + 1) * tripleStepCap p T N l_x =
                tripleStepCap p T N l_x + rem * tripleStepCap p T N l_x := by ring
            omega) hBase hC1 hJ1 hPB hAns0 hBLo hB1 hMemZ hPmem bodyAns
          (fun r => ⟨(stepRes r).choose, (stepRes r).choose_spec.choose,
            (stepRes r).choose_spec.choose_spec.choose,
            (stepRes r).choose_spec.choose_spec.choose_spec.2.1, rfl⟩) true hBias
        have hNtri_ge1 : (1 : ℝ) ≤ ((32 * L) ^ 3 : ℝ) := by
          have : 1 ≤ (32 * L) ^ 3 := Nat.one_le_pow _ _ (by dsimp only [L]; omega)
          exact_mod_cast this
        have h1516 : (15 / 16 : ℝ) ≤ 1 - 1 / (16 * ((32 * L) ^ 3 : ℝ)) := by
          have hposd : (0 : ℝ) < 16 * ((32 * L) ^ 3 : ℝ) := by linarith
          have h1 : 1 / (16 * ((32 * L) ^ 3 : ℝ)) ≤ 1 / 16 := by
            rw [div_le_div_iff₀ hposd (by norm_num)]; linarith
          linarith
        exact le_trans h1516 (le_trans hbody_ge hge)
      · -- Witness is STRICTLY LATER (idx + 1 ≤ idx')!
        have hge := bitAvg_prefix_ge stop hstop_le (fun r₁ r₂ hag => (hstep_pref r₁ r₂ hag).1)
          (fun r => if outAns r = 1 then (1 : ℝ) else 0) (fun _ => (15 / 16 : ℝ)) (fun _ _ _ => rfl)
          (fun r₀ => by
            set ga := (stepRes r₀).choose
            set da := (stepRes r₀).choose_spec.choose
            rcases (stepRes r₀).choose_spec.choose_spec.choose_spec with
              ⟨_, _, hBaseA, haC1, haJ1, haPB, haPBle, haAns01, _, haMemZ, haPmem⟩
            change ga R_PBASE ≤ base + M_val l_x * 2 ^ (2 * B * c_x) at haPBle
            change ga R_PBASE = base + M_val l_x * 2 ^ (B * Nat.clog 2 ((yOfTriple a z idx hidx).length + 2)) at haPB
            have hm' : rem * tripleStepCap p T N l_x + 2 ≤ m - stop r₀ := by
              have h1 := hstop_cap r₀
              have h2 : (rem + 1) * tripleStepCap p T N l_x =
                  tripleStepCap p T N l_x + rem * tripleStepCap p T N l_x := by ring
              omega
            have hBHi' : ga R_PBASE + rem * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q := by
              have hsp : (rem + 1) * (M_val l_x * 2 ^ (2 * B * c_x)) =
                  M_val l_x * 2 ^ (2 * B * c_x) + rem * (M_val l_x * 2 ^ (2 * B * c_x)) := by ring
              omega
            exact ih (idx + 1) (ga R_PBASE) ga da (m - stop r₀)
              (fun suf => outAns (fun i => if h : i.val < stop r₀ then r₀ i else suf ⟨i.val - stop r₀, by have := hstop_le r₀; omega⟩))
              (by rw [Nat.add_right_comm]; exact hir) hm' hBaseA haC1 haJ1 rfl haAns01 (by rw [haPB]; omega) hBHi' haMemZ haPmem
              (hGlue r₀) (Or.inr ⟨idx', hidx', by omega, hBias⟩))
        rw [bitAvg_const] at hge; exact hge

private lemma false_step_arith {rem L : ℕ} (hL1 : 1 ≤ L) (hrem : rem ≤ (32 * L) ^ 3) :
    let C : ℝ := 1 - (rem : ℝ) / (16 * ((32 * L) ^ 3 : ℝ))
    0 ≤ C ∧
    1 - ((rem + 1 : ℕ) : ℝ) / (16 * ((32 * L) ^ 3 : ℝ)) ≤
      C * (1 - 1 / (16 * ((32 * L) ^ 3 : ℝ))) := by
  intro C
  have hNpos : (0 : ℝ) < ((32 * L) ^ 3 : ℝ) := by positivity
  have hrem_le : (rem : ℝ) ≤ ((32 * L) ^ 3 : ℝ) := by exact_mod_cast hrem
  refine ⟨?_, ?_⟩
  · dsimp only [C]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  · set u : ℝ := (rem : ℝ) / (16 * ((32 * L) ^ 3 : ℝ))
    set v : ℝ := 1 / (16 * ((32 * L) ^ 3 : ℝ))
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have hv : 0 ≤ v := by dsimp only [v]; positivity
    have hCeq : C = 1 - u := rfl
    have hsum : ((rem + 1 : ℕ) : ℝ) / (16 * ((32 * L) ^ 3 : ℝ)) = u + v := by
      dsimp only [u, v]; push_cast; ring
    rw [hCeq, hsum]; nlinarith

private lemma stmtTripleWhile_prob_false {p : Program} {B n : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (a : Fin n → List (Fin n)) (hnN : n < (encode a).length)
    (z : RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1) × RType n (Nat.clog 2 (n + 1) + 1))
    (hy3N : ∀ i j k : Fin n → Bool,
      (encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))).length ≤ 3 * (encode a).length)
    (hHaltsAll : ∀ (i j k : Fin n → Bool),
      let y := encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))
      ∀ r : Fin (T y.length) → Bool,
        (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome) :
    let N := (encode a).length
    let c_x := Nat.clog 2 (N + 2)
    let l_x := c_x + 4
    let L := Nat.clog 2 (n + 1) + 1
    let w_q := D_of B * c_x
    ∀ rem idx base (g₀ d₀ : ℕ → ℕ) (m : ℕ) (outAns : (Fin m → Bool) → ℕ),
      idx + rem = (32 * L) ^ 3 →
      rem * tripleStepCap p T N l_x + 2 ≤ m →
      BaseRegs n N L l_x g₀ →
      g₀ R_C1 = idx → g₀ R_J1 = (32 * L) ^ 3 → g₀ R_PBASE = base →
      g₀ R_ANS = 0 →
      100 * N ≤ base →
      base + rem * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q →
      (∀ (c : Fin 32) (u : Fin n),
        d₀ (c.val * n + u.val) = (z.1 c u).val ∧
        d₀ ((32 + c.val) * n + u.val) = (z.2.1 c u).val ∧
        d₀ ((64 + c.val) * n + u.val) = (z.2.2 c u).val) →
      (∀ addr, base ≤ addr → d₀ addr = 0) →
      (∀ r : Fin m → Bool, ∃ g₁ d₁ dt,
        Execs (compile (stmtTripleWhile p B)) w_q (encode a) (coinsOf r) 0 g₀ d₀ g₁ d₁ dt ∧
        outAns r = g₁ R_ANS) →
      (∀ (idx' : ℕ) (hidx' : idx' < (32 * L) ^ 3), idx ≤ idx' →
        let y := yOfTriple a z idx' hidx'
        let l_y := Nat.clog 2 (y.length + 2) + 4
        (l_y + 1) * 2 ^ (T y.length) ≤ 2 * l_y *
          (Finset.univ.filter fun r : Fin (T y.length) → Bool =>
            run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length) = some false).card) →
      1 - (rem : ℝ) / (16 * ((32 * L) ^ 3 : ℝ)) ≤ bitAvg m (fun r => if outAns r = 0 then (1 : ℝ) else 0) := by
  intro N c_x l_x L w_q rem
  induction rem with
  | zero =>
    intro idx base g₀ d₀ m outAns hir _ hBase hC1 hJ1 _ hAns0 _ _ _ _ hout _
    have hAll : ∀ r : Fin m → Bool, outAns r = 0 := fun r => by
      obtain ⟨g₁, d₁, dt, hEx, hOut⟩ := hout r
      have h0 := execs_whileLt_exit (a := R_C1) (b := R_J1) (body := stmtTripleBody p B)
        (w := w_q) (x := encode a) (coins := coinsOf r) (τ₀ := 0) (g := g₀) (d := d₀) (by omega) hBase.2.2.2.2.1
      obtain ⟨_, hg, _⟩ := execs_det hEx h0
      rw [hOut, hg, hAns0]
    simp only [hAll, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero]
    rw [bitAvg_const]
  | succ rem ih =>
    intro idx base g₀ d₀ m outAns hir hm hBase hC1 hJ1 hPB hAns0 hBLo hBHi hMemZ hPmem hout hAllBias
    have hidx : idx < (32 * L) ^ 3 := by omega
    have hlt : g₀ R_C1 < g₀ R_J1 := by omega
    have hB1 : base + M_val l_x * 2 ^ (2 * B * c_x) < 2 ^ w_q := by
      have hsp : (rem + 1) * (M_val l_x * 2 ^ (2 * B * c_x)) =
          rem * (M_val l_x * 2 ^ (2 * B * c_x)) + M_val l_x * 2 ^ (2 * B * c_x) := by ring
      omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBodyAll⟩ :=
      stmtTripleBody_spec hB hMono a hnN z hy3N hHaltsAll hidx hBase hC1 hJ1 hPB (Or.inl hAns0) hBLo hB1 hMemZ hPmem
    let stepRes := fun r : Fin m → Bool => hBodyAll (coinsOf r) 1
    let stop : (Fin m → Bool) → ℕ := fun r => 1 + (stepRes r).choose_spec.choose_spec.choose + 1
    have hstop_cap : ∀ r, stop r ≤ tripleStepCap p T N l_x := fun r => by
      have h := (stepRes r).choose_spec.choose_spec.choose_spec.1
      change (stepRes r).choose_spec.choose_spec.choose + 2 ≤ tripleStepCap p T N l_x at h
      dsimp only [stop]; omega
    have hstop_le : ∀ r, stop r ≤ m := fun r => by
      have h1 := hstop_cap r
      have h2 : (rem + 1) * tripleStepCap p T N l_x =
          tripleStepCap p T N l_x + rem * tripleStepCap p T N l_x := by ring
      omega
    let bodyAns : (Fin m → Bool) → ℕ := fun r => (stepRes r).choose R_ANS
    have hstep_pref : ∀ r₁ r₂ : Fin m → Bool,
        (∀ i : Fin m, i.val < stop r₁ → r₁ i = r₂ i) →
        stop r₂ = stop r₁ ∧ bodyAns r₂ = bodyAns r₁ := by
      intro r₁ r₂ hag
      set ga₁ := (stepRes r₁).choose
      set da₁ := (stepRes r₁).choose_spec.choose
      set dta₁ := (stepRes r₁).choose_spec.choose_spec.choose
      have hs₁ := (stepRes r₁).choose_spec.choose_spec.choose_spec
      set ga₂ := (stepRes r₂).choose
      set da₂ := (stepRes r₂).choose_spec.choose
      set dta₂ := (stepRes r₂).choose_spec.choose_spec.choose
      have hs₂ := (stepRes r₂).choose_spec.choose_spec.choose_spec
      have hshift : Execs (compile (stmtTripleBody p B)) w_q (encode a) (coinsOf r₂) 1 g₀ d₀ ga₁ da₁ dta₁ := by
        refine execs_coin_indep (fun j hj => ?_) hs₁.2.1
        have hjlt : 1 + j < stop r₁ := by dsimp only [stop, dta₁]; omega
        have hjm : 1 + j < m := lt_of_lt_of_le hjlt (hstop_le r₁)
        simp only [coinsOf, hjm, ↓reduceDIte]
        exact hag ⟨1 + j, hjm⟩ hjlt
      obtain ⟨hdt_eq, hg_eq, _⟩ := execs_det hs₂.2.1 hshift
      exact ⟨by dsimp only [stop]; omega, congrFun hg_eq R_ANS⟩
    set C : ℝ := 1 - (rem : ℝ) / (16 * ((32 * L) ^ 3 : ℝ))
    let val : (Fin m → Bool) → ℝ := fun r => if bodyAns r = 0 then C else 0
    have hge := bitAvg_prefix_ge stop hstop_le (fun r₁ r₂ hag => (hstep_pref r₁ r₂ hag).1)
      (fun r => if outAns r = 0 then (1 : ℝ) else 0) val
      (fun r₁ r₂ hag => by dsimp only [val]; rw [(hstep_pref r₁ r₂ hag).2])
      (fun r₀ => by
        dsimp only [val]
        split_ifs with hba
        · set ga := (stepRes r₀).choose
          set da := (stepRes r₀).choose_spec.choose
          set dta := (stepRes r₀).choose_spec.choose_spec.choose
          rcases (stepRes r₀).choose_spec.choose_spec.choose_spec with
            ⟨hdta, hExA, hBaseA, haC1, haJ1, haPB, haPBle, haAns01, _, haMemZ, haPmem⟩
          change ga R_PBASE ≤ base + M_val l_x * 2 ^ (2 * B * c_x) at haPBle
          change ga R_PBASE = base + M_val l_x * 2 ^ (B * Nat.clog 2 ((yOfTriple a z idx hidx).length + 2)) at haPB
          have hm' : rem * tripleStepCap p T N l_x + 2 ≤ m - stop r₀ := by
            have h1 := hstop_cap r₀
            have h2 : (rem + 1) * tripleStepCap p T N l_x =
                tripleStepCap p T N l_x + rem * tripleStepCap p T N l_x := by ring
            omega
          have hBHi' : ga R_PBASE + rem * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q := by
            have hsp : (rem + 1) * (M_val l_x * 2 ^ (2 * B * c_x)) =
                M_val l_x * 2 ^ (2 * B * c_x) + rem * (M_val l_x * 2 ^ (2 * B * c_x)) := by ring
            omega
          exact ih (idx + 1) (ga R_PBASE) ga da (m - stop r₀)
            (fun suf => outAns (fun i => if h : i.val < stop r₀ then r₀ i else suf ⟨i.val - stop r₀, by have := hstop_le r₀; omega⟩))
            (by rw [Nat.add_right_comm]; exact hir) hm' hBaseA haC1 haJ1 rfl hba (by rw [haPB]; omega) hBHi' haMemZ haPmem
            (fun suf => by
              let glue : Fin m → Bool := fun i =>
                if h : i.val < stop r₀ then r₀ i else suf ⟨i.val - stop r₀, by have := hstop_le r₀; omega⟩
              obtain ⟨g₁, d₁, dtR, hdtR, hExR, _, _⟩ :=
                stmtTripleWhile_exec hB hMono a hnN z hy3N hHaltsAll rem (idx + 1) (ga R_PBASE) ga da (coinsOf suf) 0
                  (by rw [Nat.add_right_comm]; exact hir) hBaseA haC1 haJ1 rfl (Or.inl hba) (by rw [haPB]; omega) hBHi' haMemZ haPmem
              change dtR ≤ rem * tripleStepCap p T N l_x + 2 at hdtR
              have hExA_gl : Execs (compile (stmtTripleBody p B)) w_q (encode a) (coinsOf glue) 1 g₀ d₀ ga da dta := by
                refine execs_coin_indep (fun j hj => ?_) hExA
                have hjlt : 1 + j < stop r₀ := by dsimp only [stop, dta]; omega
                have hjm : 1 + j < m := lt_of_lt_of_le hjlt (hstop_le r₀)
                simp [coinsOf, glue, hjm, hjlt]
              have hExR_gl : Execs (compile (stmtTripleWhile p B)) w_q (encode a) (coinsOf glue) (0 + (1 + dta + 1)) ga da g₁ d₁ dtR := by
                apply execs_time_shift hExR
                intro j hj
                have hjlt : j < m - stop r₀ := by omega
                have hcond : 1 + dta + 1 + j < m := by dsimp only [stop, dta] at hjlt ⊢; omega
                simp only [Nat.zero_add, coinsOf, hjlt, ↓reduceDIte]
                rw [dif_pos hcond]
                dsimp only [glue]
                rw [dif_neg (by dsimp only [stop, dta]; omega)]
                congr 1; ext; dsimp only [stop, dta]; omega
              have hExFull := execs_whileLt_step hlt hBaseA.2.2.2.2.1 hExA_gl hExR_gl
              obtain ⟨g₁', d₁', dt', hEx', hOut'⟩ := hout glue
              obtain ⟨_, hg_eq, _⟩ := execs_det hEx' hExFull
              exact ⟨g₁, d₁, dtR, hExR, by rw [hOut', hg_eq]⟩)
            (fun idx' hidx' hle' => hAllBias idx' hidx' (by omega))
        · unfold bitAvg; apply div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (pow_nonneg (by norm_num) _))
    have hbody_ge := stmtTripleBody_prob hB hMono a hnN z hy3N hHaltsAll hidx (by
        change tripleStepCap p T N l_x ≤ m
        have h2 : (rem + 1) * tripleStepCap p T N l_x =
            tripleStepCap p T N l_x + rem * tripleStepCap p T N l_x := by ring
        omega) hBase hC1 hJ1 hPB hAns0 hBLo hB1 hMemZ hPmem bodyAns
      (fun r => ⟨(stepRes r).choose, (stepRes r).choose_spec.choose,
        (stepRes r).choose_spec.choose_spec.choose,
        (stepRes r).choose_spec.choose_spec.choose_spec.2.1, rfl⟩) false (hAllBias idx hidx (le_refl _))
    have hval_mul : bitAvg m val = C * bitAvg m (fun r => if bodyAns r = 0 then (1 : ℝ) else 0) := by
      unfold bitAvg
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro r _
      dsimp only [val]; split_ifs <;> ring
    obtain ⟨hC_nn, hprod_ge⟩ := false_step_arith (rem := rem) (L := L) (by dsimp only [L]; omega) (by omega)
    have hbody_ge' : 1 - 1 / (16 * ((32 * L) ^ 3 : ℝ)) ≤
        bitAvg m (fun r => if bodyAns r = 0 then (1 : ℝ) else 0) := hbody_ge
    calc
      1 - ((rem + 1 : ℕ) : ℝ) / (16 * ((32 * L) ^ 3 : ℝ))
          ≤ C * (1 - 1 / (16 * ((32 * L) ^ 3 : ℝ))) := hprod_ge
      _ ≤ C * bitAvg m (fun r => if bodyAns r = 0 then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hbody_ge' hC_nn
      _ = bitAvg m val := hval_mul.symm
      _ ≤ bitAvg m (fun r => if outAns r = 0 then (1 : ℝ) else 0) := hge

/-! ## Part 5: Full Program Assembly, Total Time Bound, and `OMA.solution` -/

private def fullStmt (p : Program) (B : ℕ) : Stmt :=
  .seq stmtInit (.seq stmtSampleR (.seq (stmtTripleLoop p B) stmtFinish))

private lemma total_time_le {p : Program} {B n N : ℕ} {T : ℕ → ℕ} (hB : 1 ≤ B) (hnN : n < N) :
    let c_x := Nat.clog 2 (N + 2)
    let l_x := c_x + 4
    let L := Nat.clog 2 (n + 1) + 1
    tInit n N + tSample n L + 4 + ((32 * L) ^ 3 * tripleStepCap p T N l_x + 2) + 2 ≤
      K_of p * (T (3 * N) + N + 2) * l_x ^ 10 := by
  intro c_x l_x L
  obtain ⟨hcx2, hlx6, hL1, hL_lt, _, _, _, _, _, _⟩ := word_bounds (N := N) hB hnN
  change 2 ≤ c_x at hcx2
  change 6 ≤ l_x at hlx6
  change 1 ≤ L at hL1
  change L < l_x at hL_lt
  set R := regCount p + 60
  set S := T (3 * N) + N + 2
  have hR60 : 60 ≤ R := by dsimp only [R]; omega
  have hS3 : 3 ≤ S := by dsimp only [S]; omega
  have hlx_pow : l_x ^ 8 ≤ l_x ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlx5_pos : 1 ≤ l_x ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hNtri_le : (32 * L) ^ 3 ≤ 2 ^ 15 * l_x ^ 3 := by
    calc (32 * L) ^ 3 ≤ (32 * l_x) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 (le_of_lt hL_lt)) 3
      _ = 2 ^ 15 * l_x ^ 3 := by ring
  have hM_le : M_val l_x ≤ 2 ^ 22 * l_x ^ 5 := by
    have : 1 ≤ 2 ^ 21 * l_x ^ 5 := Nat.mul_pos (by positivity) hlx5_pos
    have h1 : M_val l_x = 2 ^ 21 * l_x ^ 5 + 1 := by dsimp only [M_val, HALF_val]; ring
    have h2 : 2 ^ 21 * l_x ^ 5 + 2 ^ 21 * l_x ^ 5 = 2 ^ 22 * l_x ^ 5 := by ring
    omega
  have hrepStep_le : repStepCap p T N ≤ R * S := by
    dsimp only [repStepCap, R, S]
    have h1 : regCount p ≤ regCount p * (T (3 * N) + N + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 5 * T (3 * N) + 10 ≤ 60 * (T (3 * N) + N + 2) := by omega
    have h3 : (regCount p + 60) * (T (3 * N) + N + 2) =
        regCount p * (T (3 * N) + N + 2) + 60 * (T (3 * N) + N + 2) := by ring
    omega
  have htripStep_le : tripleStepCap p T N l_x ≤ 2 ^ 23 * R * S * l_x ^ 5 := by
    dsimp only [tripleStepCap, repLoopCap]
    have h1 : M_val l_x * repStepCap p T N ≤ (2 ^ 22 * l_x ^ 5) * (R * S) :=
      Nat.mul_le_mul hM_le hrepStep_le
    have h2 : 60 * N + 10 * l_x + 10 + 80 ≤ 2 ^ 22 * R * S * l_x ^ 5 := by
      have ha : 60 * N + 90 ≤ 60 * S := by dsimp only [S]; omega
      have hb : 60 * S ≤ R * S := Nat.mul_le_mul_right S hR60
      have hc : R * S ≤ R * S * l_x ^ 5 := Nat.le_mul_of_pos_right _ hlx5_pos
      have hd : 10 * l_x ≤ 10 * l_x ^ 5 := Nat.mul_le_mul_left 10 (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ l_x) (by omega : 1 ≤ 5))
      have he : 10 * l_x ^ 5 ≤ R * S * l_x ^ 5 := Nat.mul_le_mul_right _ (by nlinarith)
      have hf : 2 * (R * S * l_x ^ 5) ≤ 2 ^ 22 * (R * S * l_x ^ 5) := Nat.mul_le_mul_right _ (by decide)
      have hg : 2 ^ 22 * (R * S * l_x ^ 5) = 2 ^ 22 * R * S * l_x ^ 5 := by ring
      omega
    have h3 : (2 ^ 22 * l_x ^ 5) * (R * S) + 2 ^ 22 * R * S * l_x ^ 5 = 2 ^ 23 * R * S * l_x ^ 5 := by ring
    omega
  have hMain : (32 * L) ^ 3 * tripleStepCap p T N l_x ≤ 2 ^ 38 * R * S * l_x ^ 8 := by
    calc (32 * L) ^ 3 * tripleStepCap p T N l_x
        ≤ (2 ^ 15 * l_x ^ 3) * (2 ^ 23 * R * S * l_x ^ 5) := Nat.mul_le_mul hNtri_le htripStep_le
      _ = 2 ^ 38 * R * S * l_x ^ 8 := by ring
  have hPre : tInit n N + tSample n L + 8 ≤ 2 ^ 38 * R * S * l_x ^ 8 := by
    have h1 : tInit n N ≤ 8 * l_x + 32 := by dsimp only [tInit]; omega
    have h2 : tSample n L ≤ 96 * N * (6 * l_x + 8) + 5 := by
      dsimp only [tSample]
      have : 96 * n * (6 * L + 8) ≤ 96 * N * (6 * l_x + 8) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h3 : 96 * N * (6 * l_x + 8) ≤ 96 * S * (8 * l_x) := by
      have : 6 * l_x + 8 ≤ 8 * l_x := by omega
      exact Nat.mul_le_mul (by dsimp only [S]; omega) this
    have h4 : tInit n N + tSample n L + 8 ≤ 1000 * S * l_x := by
      have : 96 * S * (8 * l_x) = 768 * S * l_x := by ring
      have : 8 * l_x + 32 + 5 + 8 ≤ 232 * S * l_x := by nlinarith
      have : 768 * S * l_x + 232 * S * l_x = 1000 * S * l_x := by ring
      omega
    have h5 : 1000 * S * l_x ≤ 2 ^ 38 * R * S * l_x ^ 8 := by
      have ha : 1000 ≤ 2 ^ 38 * R := by
        have : 1000 ≤ 2 ^ 38 := by decide
        have : 2 ^ 38 ≤ 2 ^ 38 * R := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hb : l_x ≤ l_x ^ 8 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ l_x) (by omega : 1 ≤ 8)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right S ha) hb
    exact le_trans h4 h5
  calc tInit n N + tSample n L + 4 + ((32 * L) ^ 3 * tripleStepCap p T N l_x + 2) + 2
      = (tInit n N + tSample n L + 8) + (32 * L) ^ 3 * tripleStepCap p T N l_x := by omega
    _ ≤ 2 ^ 38 * R * S * l_x ^ 8 + 2 ^ 38 * R * S * l_x ^ 8 := Nat.add_le_add hPre hMain
    _ = 2 ^ 39 * R * S * l_x ^ 8 := by ring
    _ ≤ 2 ^ 40 * R * S * l_x ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right S (Nat.mul_le_mul_right R (by decide))) hlx_pow
    _ = K_of p * (T (3 * N) + N + 2) * l_x ^ 10 := by rfl

private lemma stmtTripleSetup_spec {n N B : ℕ} (hB : 1 ≤ B) (hnN : n < N) {x : List ℕ}
    {g₀ d₀ : ℕ → ℕ}
    (hBase : BaseRegs n N (Nat.clog 2 (n + 1) + 1) (Nat.clog 2 (N + 2) + 4) g₀) :
    let L := Nat.clog 2 (n + 1) + 1
    let w_q := D_of B * Nat.clog 2 (N + 2)
    ∃ g₁, (∀ coins τ₀, Execs (compile (seqList [
        .instr (.op .mul R_S1 R_32 R_L),
        .instr (.op .mul R_J1 R_S1 R_S1),
        .instr (.op .mul R_J1 R_J1 R_S1),
        setZero R_C1])) w_q x coins τ₀ g₀ d₀ g₁ d₀ 4) ∧
      g₁ R_C1 = 0 ∧ g₁ R_J1 = (32 * L) ^ 3 ∧
      (∀ r, r ≠ R_S1 → r ≠ R_J1 → r ≠ R_C1 → g₁ r = g₀ r) := by
  intro L w_q
  obtain ⟨_, _, hL1, _, _, _, _, _, hNtri_lt, _⟩ := word_bounds (N := N) hB hnN
  change 1 ≤ L at hL1
  change (32 * L) ^ 3 < 2 ^ w_q at hNtri_lt
  have h1lt : 32 * L < 2 ^ w_q := by
    have : 32 * L ≤ (32 * L) ^ 3 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 32 * L) (by omega : 1 ≤ 3)
    omega
  have h2lt : (32 * L) ^ 2 < 2 ^ w_q := by
    have : (32 * L) ^ 2 ≤ (32 * L) ^ 3 := Nat.pow_le_pow_right (by omega : 1 ≤ 32 * L) (by omega : 2 ≤ 3)
    omega
  set g1 := Function.update g₀ R_S1 (32 * L)
  set g2 := Function.update g1 R_J1 ((32 * L) ^ 2)
  set g3 := Function.update g2 R_J1 ((32 * L) ^ 3)
  set g4 := Function.update g3 R_C1 0
  refine ⟨g4, fun coins τ₀ => ?_, by simp [g4], by simp [g4, g3], fun r r1 r2 r3 => by simp [g4, g3, g2, g1, r1, r2, r3]⟩
  have s1 : Execs (compile (.instr (.op .mul R_S1 R_32 R_L))) w_q x coins τ₀ g₀ d₀ g1 d₀ 1 := by
    have h := execs_mul (dst := R_S1) (r₁ := R_32) (r₂ := R_L) (w := w_q) (τ₀ := τ₀) (x := x)
      (coins := coins) (g := g₀) (d := d₀) (by rw [hBase.2.2.2.2.2.2.2.2.2.2.2, hBase.2.2.2.2.2.2.2.1]; exact h1lt)
    rw [hBase.2.2.2.2.2.2.2.2.2.2.2, hBase.2.2.2.2.2.2.2.1] at h; exact h
  have s2 : Execs (compile (.instr (.op .mul R_J1 R_S1 R_S1))) w_q x coins (τ₀ + 1) g1 d₀ g2 d₀ 1 := by
    have h := execs_mul (dst := R_J1) (r₁ := R_S1) (r₂ := R_S1) (w := w_q) (τ₀ := τ₀ + 1) (x := x)
      (coins := coins) (g := g1) (d := d₀) (by simp only [g1, Function.update_self]; rw [← pow_two]; exact h2lt)
    simpa [g1, g2, pow_two] using h
  have s3 : Execs (compile (.instr (.op .mul R_J1 R_J1 R_S1))) w_q x coins (τ₀ + 2) g2 d₀ g3 d₀ 1 := by
    have h := execs_mul (dst := R_J1) (r₁ := R_J1) (r₂ := R_S1) (w := w_q) (τ₀ := τ₀ + 2) (x := x)
      (coins := coins) (g := g2) (d := d₀) (by
        simp only [g2, g1, Function.update_self, Function.update_of_ne (by decide : R_S1 ≠ R_J1)]
        rw [show (32 * L) ^ 2 * (32 * L) = (32 * L) ^ 3 by ring]; exact hNtri_lt)
    simpa [g2, g1, g3, show (32 * L) ^ 2 * (32 * L) = (32 * L) ^ 3 by ring] using h
  have s4 : Execs (compile (setZero R_C1)) w_q x coins (τ₀ + 3) g3 d₀ g4 d₀ 1 :=
    execs_setZero (r := R_C1) (w := w_q) (τ₀ := τ₀ + 3) (x := x) (coins := coins) (g := g3) (d := d₀) (by omega)
  unfold seqList
  exact execs_seq s1 (execs_seq s2 (execs_seq s3 s4))

private lemma fullStmt_run_spec {p : Program} {B n : ℕ} {T : ℕ → ℕ}
    (hB : 1 ≤ B) (hMono : Monotone T) (a : Fin n → List (Fin n)) (hnN : n < (encode a).length)
    (hy3N : ∀ i j k : Fin n → Bool,
      (encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
       encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))).length ≤ 3 * (encode a).length)
    (hHaltsAll : ∀ (i j k : Fin n → Bool),
      let y := encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
               encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))
      ∀ r : Fin (T y.length) → Bool,
        (run p (B * Nat.clog 2 (y.length + 2)) y (coinsOf r) (T y.length) (init y.length)).isSome) :
    let x := encode a
    let N := x.length
    let L := Nat.clog 2 (n + 1) + 1
    let c_x := Nat.clog 2 (N + 2)
    let l_x := c_x + 4
    let w_q := D_of B * c_x
    let t := K_of p * (T (3 * N) + N + 2) * l_x ^ 10
    let τ₁ := tInit n N + tSample n L + 4
    let hL1 : 1 ≤ L := by omega
    let hTot : τ₁ + ((32 * L) ^ 3 * tripleStepCap p T N l_x + 2) + 2 ≤ t := total_time_le hB hnN
    let ι_s : Fin (96 * n * L) ↪ Fin t :=
      { toFun := fun k => ⟨tInit n N + (sampleCoinEmb n L hL1 k).val, by
          have := (sampleCoinEmb n L hL1 k).isLt; dsimp only [τ₁] at hTot; omega⟩
        inj' := fun k₁ k₂ h => by
          apply (sampleCoinEmb n L hL1).injective
          ext; have := congrArg Fin.val h; dsimp only at this; omega }
    let zOf : (Fin t → Bool) → RType n L × RType n L × RType n L :=
      fun r => decodeZ n L (fun k => r (ι_s k))
    ∀ r : Fin t → Bool,
      ∃ gS dS gW dW dtW,
        Execs (compile (.seq stmtInit (.seq stmtSampleR (seqList [
          .instr (.op .mul R_S1 R_32 R_L), .instr (.op .mul R_J1 R_S1 R_S1),
          .instr (.op .mul R_J1 R_J1 R_S1), setZero R_C1]))))
          w_q x (coinsOf r) 0 (init N).reg (init N).mem gS dS τ₁ ∧
        BaseRegs n N L l_x gS ∧
        gS R_C1 = 0 ∧ gS R_J1 = (32 * L) ^ 3 ∧ gS R_PBASE = 100 * N ∧ gS R_ANS = 0 ∧
        (∀ (c : Fin 32) (u : Fin n),
          dS (c.val * n + u.val) = ((zOf r).1 c u).val ∧
          dS ((32 + c.val) * n + u.val) = ((zOf r).2.1 c u).val ∧
          dS ((64 + c.val) * n + u.val) = ((zOf r).2.2 c u).val) ∧
        (∀ addr, 100 * N ≤ addr → dS addr = 0) ∧
        dtW ≤ (32 * L) ^ 3 * tripleStepCap p T N l_x + 2 ∧
        Execs (compile (stmtTripleWhile p B)) w_q x (coinsOf r) τ₁ gS dS gW dW dtW ∧
        (gW R_ANS = 0 ∨ gW R_ANS = 1) ∧
        run (compile (fullStmt p B)) w_q x (coinsOf r) t (init N) = some (decide (gW R_ANS = 1)) := by
  intro x N L c_x l_x w_q t τ₁ hL1 hTot ι_s zOf r
  obtain ⟨hcx2, hlx6, _, hL_lt, _, _, h2L_lt, _, hNtri_lt, hbig⟩ := word_bounds (N := N) hB hnN
  change 2 ≤ c_x at hcx2
  change 6 ≤ l_x at hlx6
  change L < l_x at hL_lt
  change 2 ^ L < 2 ^ w_q at h2L_lt
  change (32 * L) ^ 3 < 2 ^ w_q at hNtri_lt
  change 100 * N + ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) < 2 ^ w_q at hbig
  have h96N : 96 * N < 2 ^ w_q := by omega
  have hBHi0 : 100 * N + (32 * L) ^ 3 * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q := by
    have : (32 * L) ^ 3 * (M_val l_x * 2 ^ (2 * B * c_x)) =
        ((32 * L) ^ 3 * M_val l_x) * 2 ^ (2 * B * c_x) := by ring
    have : ((32 * L) ^ 3 * M_val l_x) * 2 ^ (2 * B * c_x) ≤
        ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨g1, hEx1, hBase1, hAns1, hPB1⟩ := stmtInit_spec hB a hnN (coinsOf r)
  obtain ⟨g2, d2, hEx2, hOth2, hMem2, hHi2⟩ :=
    stmtSampleR_spec (x := x) (coins := coinsOf r) (τ₀ := tInit n N) (d₀ := fun _ => 0) hBase1 hnN hL1 h96N h2L_lt
  have hBase2 : BaseRegs n N L l_x g2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.2.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.2.2.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.2.2.2.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.2.2.2.2.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.2.2.2.2.2.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.2.2.2.2.2.2.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hOth2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBase1.2.2.2.2.2.2.2.2.2.2.2)
  obtain ⟨g3, hEx3, hC1_3, hJ1_3, hOth3⟩ := stmtTripleSetup_spec (x := x) hB hnN hBase2 (d₀ := d2)
  have hBase3 : BaseRegs n N L l_x g3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.2.2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.2.2.2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.2.2.2.2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.2.2.2.2.2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hOth3 _ (by decide) (by decide) (by decide)]; exact hBase2.2.2.2.2.2.2.2.2.2.2.2)
  have hPB3 : g3 R_PBASE = 100 * N := by
    rw [hOth3 R_PBASE (by decide) (by decide) (by decide), hOth2 R_PBASE (by decide) (by decide) (by decide) (by decide) (by decide), hPB1]
  have hAns3 : g3 R_ANS = 0 := by
    rw [hOth3 R_ANS (by decide) (by decide) (by decide), hOth2 R_ANS (by decide) (by decide) (by decide) (by decide) (by decide), hAns1]
  have hbits_eq : (fun k : Fin (96 * n * L) => coinsOf r (tInit n N + (sampleCoinEmb n L hL1 k).val)) =
      (fun k => r (ι_s k)) := by
    funext k
    have hlt : tInit n N + (sampleCoinEmb n L hL1 k).val < t := (ι_s k).isLt
    simp only [coinsOf, hlt, ↓reduceDIte]; rfl
  have hMem3 : ∀ (c : Fin 32) (u : Fin n),
      d2 (c.val * n + u.val) = ((zOf r).1 c u).val ∧
      d2 ((32 + c.val) * n + u.val) = ((zOf r).2.1 c u).val ∧
      d2 ((64 + c.val) * n + u.val) = ((zOf r).2.2 c u).val := fun c u => by
    have hm := hMem2 c u; dsimp only [zOf]; rw [← hbits_eq]; exact hm
  have hHi3 : ∀ addr, 100 * N ≤ addr → d2 addr = 0 := fun addr ha => hHi2 addr (by change n < N at hnN; omega)
  have hEx123 : Execs (compile (.seq stmtInit (.seq stmtSampleR (seqList [
      .instr (.op .mul R_S1 R_32 R_L), .instr (.op .mul R_J1 R_S1 R_S1),
      .instr (.op .mul R_J1 R_J1 R_S1), setZero R_C1]))))
      w_q x (coinsOf r) 0 (init N).reg (init N).mem g3 d2 τ₁ := by
    have ht_eq : tInit n N + (tSample n L + 4) = τ₁ := by dsimp only [τ₁]; omega
    rw [← ht_eq]
    exact execs_seq hEx1 (execs_seq (by simpa only [Nat.zero_add] using hEx2)
      (by simpa only [Nat.zero_add] using hEx3 (coinsOf r) (tInit n N + tSample n L)))
  obtain ⟨gW, dW, dtW, hdtW, hExW, hWAns01, _⟩ :=
    stmtTripleWhile_exec hB hMono a hnN (zOf r) hy3N hHaltsAll ((32 * L) ^ 3) 0 (100 * N)
      g3 d2 (coinsOf r) τ₁ (Nat.zero_add _) hBase3 hC1_3 hJ1_3 hPB3 (Or.inl hAns3) (le_refl _) hBHi0 hMem3 hHi3
  change dtW ≤ (32 * L) ^ 3 * tripleStepCap p T N l_x + 2 at hdtW
  have hExTrip : Execs (compile (stmtTripleLoop p B)) w_q x (coinsOf r) (tInit n N + tSample n L) g2 d2 gW dW (4 + dtW) := by
    have h1lt : 32 * L < 2 ^ w_q := by
      have : 32 * L ≤ (32 * L) ^ 3 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 32 * L) (by omega : 1 ≤ 3)
      omega
    have h2lt : (32 * L) ^ 2 < 2 ^ w_q := by
      have : (32 * L) ^ 2 ≤ (32 * L) ^ 3 := Nat.pow_le_pow_right (by omega : 1 ≤ 32 * L) (by omega : 2 ≤ 3)
      omega
    set ga1 := Function.update g2 R_S1 (32 * L)
    set ga2 := Function.update ga1 R_J1 ((32 * L) ^ 2)
    set ga3 := Function.update ga2 R_J1 ((32 * L) ^ 3)
    set ga4 := Function.update ga3 R_C1 0
    have h2_32 : g2 R_32 = 32 := hBase2.2.2.2.2.2.2.2.2.2.2.2
    have h2_L : g2 R_L = L := hBase2.2.2.2.2.2.2.2.1
    have e1 : Execs (compile (.instr (.op .mul R_S1 R_32 R_L))) w_q x (coinsOf r) (tInit n N + tSample n L) g2 d2 ga1 d2 1 := by
      have h := execs_mul (dst := R_S1) (r₁ := R_32) (r₂ := R_L) (w := w_q) (τ₀ := tInit n N + tSample n L)
        (x := x) (coins := coinsOf r) (g := g2) (d := d2) (by rw [h2_32, h2_L]; exact h1lt)
      rw [h2_32, h2_L] at h; exact h
    have e2 : Execs (compile (.instr (.op .mul R_J1 R_S1 R_S1))) w_q x (coinsOf r) (tInit n N + tSample n L + 1) ga1 d2 ga2 d2 1 := by
      have h := execs_mul (dst := R_J1) (r₁ := R_S1) (r₂ := R_S1) (w := w_q) (τ₀ := tInit n N + tSample n L + 1)
        (x := x) (coins := coinsOf r) (g := ga1) (d := d2) (by simp only [ga1, Function.update_self]; rw [← pow_two]; exact h2lt)
      simpa [ga1, ga2, pow_two] using h
    have e3 : Execs (compile (.instr (.op .mul R_J1 R_J1 R_S1))) w_q x (coinsOf r) (tInit n N + tSample n L + 2) ga2 d2 ga3 d2 1 := by
      have h := execs_mul (dst := R_J1) (r₁ := R_J1) (r₂ := R_S1) (w := w_q) (τ₀ := tInit n N + tSample n L + 2)
        (x := x) (coins := coinsOf r) (g := ga2) (d := d2) (by
          simp only [ga2, ga1, Function.update_self, Function.update_of_ne (by decide : R_S1 ≠ R_J1)]
          rw [show (32 * L) ^ 2 * (32 * L) = (32 * L) ^ 3 by ring]; exact hNtri_lt)
      simpa [ga2, ga1, ga3, show (32 * L) ^ 2 * (32 * L) = (32 * L) ^ 3 by ring] using h
    have e4 : Execs (compile (setZero R_C1)) w_q x (coinsOf r) (tInit n N + tSample n L + 3) ga3 d2 ga4 d2 1 :=
      execs_setZero (r := R_C1) (w := w_q) (τ₀ := tInit n N + tSample n L + 3) (x := x) (coins := coinsOf r) (g := ga3) (d := d2) (by omega)
    have hga4 : ga4 = g3 := by
      have h1234 := execs_seq e1 (execs_seq e2 (execs_seq e3 e4))
      obtain ⟨_, hgeq, _⟩ := execs_det h1234 (hEx3 (coinsOf r) (tInit n N + tSample n L))
      exact hgeq
    rw [hga4] at e4
    have hExAll := execs_seq e1 (execs_seq e2 (execs_seq e3 (execs_seq e4 (by simpa only [τ₁, Nat.add_assoc] using hExW))))
    have hteq : 1 + (1 + (1 + (1 + dtW))) = 4 + dtW := by omega
    rw [hteq] at hExAll
    exact hExAll
  have hHaltFin : Halts (compile stmtFinish) w_q x (coinsOf r) (tInit n N + (tSample n L + (4 + dtW))) gW dW (decide (gW R_ANS = 1)) 1 :=
    stmtFinish_spec hWAns01
  have hHaltFull : Halts (compile (fullStmt p B)) w_q x (coinsOf r) 0 (init N).reg (init N).mem
      (decide (gW R_ANS = 1)) (tInit n N + (tSample n L + ((4 + dtW) + 1))) := by
    unfold fullStmt
    exact halts_seq_right hEx1 (halts_seq_right (by simpa only [Nat.zero_add] using hEx2)
      (halts_seq_right (by simpa only [Nat.zero_add] using hExTrip) (by simpa only [Nat.zero_add, Nat.add_assoc] using hHaltFin)))
  exact ⟨g3, d2, gW, dW, dtW, hEx123, hBase3, hC1_3, hJ1_3, hPB3, hAns3, hMem3, hHi3, hdtW, hExW, hWAns01,
    halts_to_run (by dsimp only [τ₁] at hTot; omega) hHaltFull⟩

end OMA.ETriangleH2

theorem OMA.solution : OMA.R_e_triangle_almost_linear_R1.H2 := by
  open OMA.S_e_triangle_almost_linear OMA.R_e_triangle_almost_linear_R1 OMA.ETriangleH2 in
  intro p B T hB hMono
  refine ⟨compile (fullStmt p B), D_of B, K_of p, by dsimp only [D_of]; omega, ?_⟩
  intro n a _hValid x L M R F g H A hnN hy3N hHaltsAll t V
  set N := x.length
  set c_x := Nat.clog 2 (N + 2)
  set l_x := c_x + 4
  set w_q := D_of B * c_x
  obtain ⟨hcx2, hlx6, hL1, hL_lt, _, _, _, _, _, hbig⟩ := word_bounds (N := N) hB hnN
  change 2 ≤ c_x at hcx2
  change 6 ≤ l_x at hlx6
  change 1 ≤ L at hL1
  change L < l_x at hL_lt
  change 100 * N + ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) < 2 ^ w_q at hbig
  have hBHi0 : 100 * N + (32 * L) ^ 3 * (M_val l_x * 2 ^ (2 * B * c_x)) < 2 ^ w_q := by
    have : (32 * L) ^ 3 * (M_val l_x * 2 ^ (2 * B * c_x)) =
        ((32 * L) ^ 3 * M_val l_x) * 2 ^ (2 * B * c_x) := by ring
    have : ((32 * L) ^ 3 * M_val l_x) * 2 ^ (2 * B * c_x) ≤
        ((32 * L) ^ 3 * M_val l_x + 4) * 2 ^ (2 * B * c_x) := Nat.mul_le_mul_right _ (by omega)
    omega
  set τ₁ := tInit n N + tSample n L + 4
  have hTotTime : τ₁ + ((32 * L) ^ 3 * tripleStepCap p T N l_x + 2) + 2 ≤ t := total_time_le hB hnN
  let ι_s : Fin (96 * n * L) ↪ Fin t :=
    { toFun := fun k => ⟨tInit n N + (sampleCoinEmb n L hL1 k).val, by
        have := (sampleCoinEmb n L hL1 k).isLt; dsimp only [τ₁] at hTotTime; omega⟩
      inj' := fun k₁ k₂ h => by
        apply (sampleCoinEmb n L hL1).injective
        ext; have := congrArg Fin.val h; dsimp only at this; omega }
  let zOf : (Fin t → Bool) → R × R × R := fun r => decodeZ n L (fun k => r (ι_s k))
  have hRun : ∀ r : Fin t → Bool,
      ∃ gS dS gW dW dtW,
        Execs (compile (.seq stmtInit (.seq stmtSampleR (seqList [
          .instr (.op .mul R_S1 R_32 R_L), .instr (.op .mul R_J1 R_S1 R_S1),
          .instr (.op .mul R_J1 R_J1 R_S1), setZero R_C1]))))
          w_q x (coinsOf r) 0 (init N).reg (init N).mem gS dS τ₁ ∧
        BaseRegs n N L l_x gS ∧
        gS R_C1 = 0 ∧ gS R_J1 = (32 * L) ^ 3 ∧ gS R_PBASE = 100 * N ∧ gS R_ANS = 0 ∧
        (∀ (c : Fin 32) (u : Fin n),
          dS (c.val * n + u.val) = ((zOf r).1 c u).val ∧
          dS ((32 + c.val) * n + u.val) = ((zOf r).2.1 c u).val ∧
          dS ((64 + c.val) * n + u.val) = ((zOf r).2.2 c u).val) ∧
        (∀ addr, 100 * N ≤ addr → dS addr = 0) ∧
        dtW ≤ (32 * L) ^ 3 * tripleStepCap p T N l_x + 2 ∧
        Execs (compile (stmtTripleWhile p B)) w_q x (coinsOf r) τ₁ gS dS gW dW dtW ∧
        (gW R_ANS = 0 ∨ gW R_ANS = 1) ∧
        V r = some (decide (gW R_ANS = 1)) :=
    fullStmt_run_spec hB hMono a hnN hy3N hHaltsAll
  refine ⟨fun r => by obtain ⟨_, _, gW, _, _, _, _, _, _, _, _, _, _, _, _, _, hV⟩ := hRun r; rw [hV]; rfl, ?_⟩
  intro b G
  have hτ₁_le : τ₁ ≤ t := by omega
  have hStep1 : bitAvg t (fun r => if G (zOf r) then (15 / 16 : ℝ) else 0) ≤
      bitAvg t (fun r => if V r = some b then (1 : ℝ) else 0) := by
    refine bitAvg_prefix_ge (fun _ => τ₁) (fun _ => hτ₁_le) (fun _ _ _ => rfl)
      (fun r => if V r = some b then (1 : ℝ) else 0)
      (fun r => if G (zOf r) then (15 / 16 : ℝ) else 0)
      (fun r₁ r₂ hag => by
        have hz : zOf r₂ = zOf r₁ := by
          dsimp only [zOf]; congr 1; funext k
          have hklt : tInit n N + (sampleCoinEmb n L hL1 k).val < τ₁ := by
            have := (sampleCoinEmb n L hL1 k).isLt; dsimp only [τ₁]; omega
          exact (hag (ι_s k) hklt).symm
        rw [hz])
      (fun r₀ => by
        split_ifs with hG0
        · obtain ⟨gS, dS, _, _, _, hExPre0, hBaseS, hC1S, hJ1S, hPBS, hAnsS, hMemS, hHiS, _, _, _, _⟩ := hRun r₀
          let glue : (Fin (t - τ₁) → Bool) → (Fin t → Bool) := fun suf idx =>
            if h : idx.val < τ₁ then r₀ idx else suf ⟨idx.val - τ₁, by omega⟩
          have hGlueOut : ∀ suf : Fin (t - τ₁) → Bool,
              ∃ gW dW dtW,
                Execs (compile (stmtTripleWhile p B)) w_q x (coinsOf suf) 0 gS dS gW dW dtW ∧
                (gW R_ANS = 0 ∨ gW R_ANS = 1) ∧
                V (glue suf) = some (decide (gW R_ANS = 1)) := by
            intro suf
            obtain ⟨gW, dW, dtW, hdtW, hExW, hWAns01, _⟩ :=
              stmtTripleWhile_exec hB hMono a hnN (zOf r₀) hy3N hHaltsAll ((32 * L) ^ 3) 0 (100 * N)
                gS dS (coinsOf suf) 0 (Nat.zero_add _) hBaseS hC1S hJ1S hPBS (Or.inl hAnsS) (le_refl _) hBHi0 hMemS hHiS
            refine ⟨gW, dW, dtW, hExW, hWAns01, ?_⟩
            have hPre_gl : Execs (compile (.seq stmtInit (.seq stmtSampleR (seqList [
                .instr (.op .mul R_S1 R_32 R_L), .instr (.op .mul R_J1 R_S1 R_S1),
                .instr (.op .mul R_J1 R_J1 R_S1), setZero R_C1]))))
                w_q x (coinsOf (glue suf)) 0 (init N).reg (init N).mem gS dS τ₁ := by
              refine execs_coin_indep (fun j hj => ?_) hExPre0
              have hjt : j < t := lt_of_lt_of_le hj hτ₁_le
              simp [coinsOf, glue, hjt, hj]
            obtain ⟨gS', dS', gW', dW', dtW', hExPre', _, _, _, _, _, _, _, _, hExW', _, hV'⟩ := hRun (glue suf)
            obtain ⟨_, hg_eq, hd_eq⟩ := execs_det hExPre' hPre_gl
            have hExW'' : Execs (compile (stmtTripleWhile p B)) w_q x (coinsOf (glue suf)) τ₁ gS dS gW' dW' dtW' := by
              rw [← hg_eq, ← hd_eq]; exact hExW'
            have hExW_shift : Execs (compile (stmtTripleWhile p B)) w_q x (coinsOf (glue suf)) τ₁ gS dS gW dW dtW := by
              apply execs_time_shift hExW
              intro j hj
              change dtW ≤ (32 * L) ^ 3 * tripleStepCap p T N l_x + 2 at hdtW
              have hjlt : j < t - τ₁ := by omega
              have hsum : τ₁ + j < t := by omega
              simp only [Nat.zero_add, coinsOf, hjlt, hsum, ↓reduceDIte]
              dsimp only [glue]; rw [dif_neg (by omega)]
              exact congrArg suf (Fin.ext (Nat.add_sub_cancel_left τ₁ j).symm)
            obtain ⟨_, hgw_eq, _⟩ := execs_det hExW'' hExW_shift
            rw [hV', hgw_eq]
          let outAns : (Fin (t - τ₁) → Bool) → ℕ := fun suf => (hGlueOut suf).choose R_ANS
          have hIndEq : (fun suf : Fin (t - τ₁) → Bool => if V (glue suf) = some b then (1 : ℝ) else 0) =
              fun suf => if outAns suf = b.toNat then (1 : ℝ) else 0 := by
            funext suf
            obtain ⟨_, h01, hVeq⟩ := (hGlueOut suf).choose_spec.choose_spec.choose_spec
            rw [hVeq]
            dsimp only [outAns]
            rcases h01 with h0 | h1
            · cases b <;> simp [h0]
            · cases b <;> simp [h1]
          rw [hIndEq]
          have hm_rem : (32 * L) ^ 3 * tripleStepCap p T N l_x + 2 ≤ t - τ₁ := by omega
          cases b with
          | true =>
            dsimp only [G] at hG0
            simp only [↓reduceIte] at hG0
            obtain ⟨i, j, k, ⟨c1, j1, rfl⟩, ⟨c2, j2, rfl⟩, ⟨c3, j3, rfl⟩, hA⟩ := hG0
            obtain ⟨idx', hidx', hdec⟩ := decodeTriple_surj hL1 c1 c2 c3 j1 j2 j3
            have hy_eq : yOfTriple a (zOf r₀) idx' hidx' = g (fun b => decide (((zOf r₀).1 c1 b).val < 2 ^ j1.val))
                (fun b => decide (((zOf r₀).2.1 c2 b).val < 2 ^ j2.val))
                (fun b => decide (((zOf r₀).2.2 c3 b).val < 2 ^ j3.val)) := by
              unfold yOfTriple; rw [hdec]
            exact stmtTripleWhile_prob_true hB hMono a hnN (zOf r₀) hy3N hHaltsAll
              ((32 * L) ^ 3) 0 (100 * N) gS dS (t - τ₁) outAns (Nat.zero_add _) hm_rem
              hBaseS hC1S hJ1S hPBS (Or.inl hAnsS) (le_refl _) hBHi0 hMemS hHiS
              (fun suf => ⟨(hGlueOut suf).choose, (hGlueOut suf).choose_spec.choose,
                (hGlueOut suf).choose_spec.choose_spec.choose,
                (hGlueOut suf).choose_spec.choose_spec.choose_spec.1, rfl⟩)
              (Or.inr ⟨idx', hidx', Nat.zero_le _, by rw [hy_eq]; exact hA⟩)
          | false =>
            dsimp only [G] at hG0
            simp only [Bool.false_eq_true, ↓reduceIte] at hG0
            have hprob := stmtTripleWhile_prob_false hB hMono a hnN (zOf r₀) hy3N hHaltsAll
              ((32 * L) ^ 3) 0 (100 * N) gS dS (t - τ₁) outAns (Nat.zero_add _) hm_rem
              hBaseS hC1S hJ1S hPBS hAnsS (le_refl _) hBHi0 hMemS hHiS
              (fun suf => ⟨(hGlueOut suf).choose, (hGlueOut suf).choose_spec.choose,
                (hGlueOut suf).choose_spec.choose_spec.choose,
                (hGlueOut suf).choose_spec.choose_spec.choose_spec.1, rfl⟩)
              (fun idx' hidx' _ => hG0 _ _ _)
            have hNtri_pos : (0 : ℝ) < ((32 * L) ^ 3 : ℝ) :=
              pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))) 3
            have hNtri_ne : ((32 * L) ^ 3 : ℝ) ≠ 0 := ne_of_gt hNtri_pos
            have h1516 : 1 - (((32 * L) ^ 3 : ℕ) : ℝ) / (16 * ((32 * L) ^ 3 : ℝ)) = 15 / 16 := by
              push_cast; field_simp [hNtri_ne]; norm_num
            rw [h1516] at hprob
            exact hprob
        · unfold bitAvg; apply div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (pow_nonneg (by norm_num) _))
  -- Step 2: Evaluate LHS using bitAvg_inj_marginal + decodeZ_bijective
  have hLHS : bitAvg t (fun r => if G (zOf r) then (15 / 16 : ℝ) else 0) =
      (15 / 16 : ℝ) * ((@Finset.filter _ G (Classical.decPred _) Finset.univ).card : ℝ) /
        (Fintype.card (R × R × R) : ℝ) := by
    have hmarg := bitAvg_inj_marginal ι_s (fun bits => if G (decodeZ n L bits) then (15 / 16 : ℝ) else 0)
    change bitAvg t (fun r => (fun bits => if G (decodeZ n L bits) then (15 / 16 : ℝ) else 0) (fun k => r (ι_s k))) = _
    rw [hmarg]
    unfold bitAvg
    let eZ : (Fin (96 * n * L) → Bool) ≃ (R × R × R) := Equiv.ofBijective (decodeZ n L) (decodeZ_bijective n L hL1)
    have hsum : ∑ bits : Fin (96 * n * L) → Bool, (if G (decodeZ n L bits) then (15 / 16 : ℝ) else 0) =
        (15 / 16 : ℝ) * ((@Finset.filter _ G (Classical.decPred _) Finset.univ).card : ℝ) := by
      have h1 : ∑ bits : Fin (96 * n * L) → Bool, (if G (decodeZ n L bits) then (15 / 16 : ℝ) else 0) =
          ∑ z : R × R × R, (if G z then (15 / 16 : ℝ) else 0) :=
        Fintype.sum_equiv eZ _ _ (fun _ => rfl)
      rw [h1]
      trans (∑ _z ∈ @Finset.filter _ G (Classical.decPred _) Finset.univ, (15 / 16 : ℝ))
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro z _
        by_cases hG : G z
        · rw [if_pos hG, if_pos hG]
        · rw [if_neg hG, if_neg hG]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard : (2 : ℝ) ^ (96 * n * L) = (Fintype.card (R × R × R) : ℝ) := by
      have hc : Fintype.card (Fin (96 * n * L) → Bool) = Fintype.card (R × R × R) := Fintype.card_congr eZ
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
      exact_mod_cast hc
    rw [hsum, hcard]
  have hRHS : bitAvg t (fun r => if V r = some b then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun r : Fin t → Bool => V r = some b).card : ℝ) / (2 : ℝ) ^ t :=
    bitAvg_indicator t (fun r => V r = some b)
  rw [hLHS, hRHS] at hStep1
  have hRpos : (0 : ℝ) < (Fintype.card (R × R × R) : ℝ) := by
    have : 0 < Fintype.card (R × R × R) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, R]
      exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (Nat.two_pow_pos _)))
        (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (Nat.two_pow_pos _))) (Nat.pow_pos (Nat.pow_pos (Nat.two_pow_pos _))))
    exact_mod_cast this
  have h2tpos : (0 : ℝ) < (2 : ℝ) ^ t := pow_pos (by norm_num) _
  have hineqR : (15 : ℝ) * ((@Finset.filter _ G (Classical.decPred _) Finset.univ).card : ℝ) * (2 : ℝ) ^ t ≤
      (16 : ℝ) * (Fintype.card (R × R × R) : ℝ) *
        ((Finset.univ.filter fun r : Fin t → Bool => V r = some b).card : ℝ) := by
    have h1 := (div_le_div_iff₀ hRpos h2tpos).mp hStep1
    linarith
  exact_mod_cast hineqR

