import OMAReductions.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-
# Front-End Two-Endpoint Linear Wave Identity & Slope Split for `ComplexityTheory.P_ne_NP.R20.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1` (no linear-time
`FinTM2` with `c.time.natDegree = 1` decides Hypergraph 2-Colorability) by establishing:
1. **Two-Endpoint Linear Wave Identity (`poly_eval_linear_eq`, `poly_linear_wave_eq`):**
   every degree-1 polynomial `q : Polynomial ℕ` is uniquely determined by its two endpoint values
   (`q.eval n = q.coeff 1 * n + q.coeff 0`) and satisfies the zero-curvature discrete wave
   equation `q.eval (n + 2) + q.eval n = 2 * q.eval (n + 1)` with `1 ≤ q.coeff 1`.
2. **Front-End `FinTM2` Stack-Drain Lower Bound (`linear_tm2_pop_bound_pos`,
   `linear_tm2_drain_ineq`):** using the universal per-step pop bound `finTM2PopBound c.tm`,
   proves unconditionally that `0 < finTM2PopBound c.tm` and that for every input `x : List Bool`,
   `3 * x.length ≤ 1 + (3 * c.time.coeff 1 * x.length + c.time.coeff 0) * finTM2PopBound c.tm`.
3. **Slope Split (`main`):** splits remaining linear-time deciders cleanly between:
   - `H1`: unit-slope linear-time `FinTM2` deciders (`c.time.natDegree = 1 ∧ c.time.coeff 1 = 1`),
   - `H2`: higher-slope linear-time `FinTM2` deciders (`c.time.natDegree = 1 ∧ 2 ≤ c.time.coeff 1`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open ComplexityTheory BitstringEncoding Turing

/- #### Part 1: Two-Endpoint Linear Wave Characterization (`c.time.natDegree = 1`) -/

private lemma mem_support_le_natDegree {q : Polynomial ℕ} {e : ℕ} (he : e ∈ q.support) :
    e ≤ q.natDegree := by
  have hmax : (e : WithBot ℕ) ≤ q.degree := Finset.le_max he
  unfold Polynomial.natDegree
  cases hdeg : q.degree with
  | bot =>
    rw [hdeg] at hmax
    exact False.elim (not_le_of_gt (WithBot.bot_lt_coe e) hmax)
  | coe m =>
    rw [hdeg] at hmax
    exact WithBot.coe_le_coe.mp hmax

private lemma poly_eval_linear_eq {q : Polynomial ℕ} (hd : q.natDegree = 1) (n : ℕ) :
    q.eval n = q.coeff 1 * n + q.coeff 0 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  have hsub : q.support ⊆ ({0, 1} : Finset ℕ) := by
    intro e he
    have hle : e ≤ 1 := hd ▸ mem_support_le_natDegree he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum : (∑ e ∈ q.support, q.coeff e * n ^ e) =
      ∑ e ∈ ({0, 1} : Finset ℕ), q.coeff e * n ^ e :=
    Finset.sum_subset hsub fun e _ hne => by
      rw [Polynomial.mem_support_iff] at hne
      push_neg at hne
      rw [hne, zero_mul]
  rw [hsum]
  simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), add_comm]

private lemma poly_linear_wave_eq {q : Polynomial ℕ} (hd : q.natDegree = 1) (n : ℕ) :
    q.eval (n + 2) + q.eval n = 2 * q.eval (n + 1) := by
  rw [poly_eval_linear_eq hd, poly_eval_linear_eq hd, poly_eval_linear_eq hd]
  ring

private lemma linear_coeff_one_pos {q : Polynomial ℕ} (hd : q.natDegree = 1) :
    1 ≤ q.coeff 1 := by
  have hne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hd
    cases hd
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [Polynomial.leadingCoeff, hd] at hlc
  omega

/- #### Part 2: Front-End `FinTM2` Stack-Drain Lower Bound -/

private def stmtPopDepth {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPopDepth q
  | .peek _ _ q => stmtPopDepth q
  | .pop _ _ q => stmtPopDepth q + 1
  | .load _ q => stmtPopDepth q
  | .branch _ q₁ q₂ => max (stmtPopDepth q₁) (stmtPopDepth q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k₀ : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    (S k₀).length ≤ ((TM2.stepAux q v S).stk k₀).length + stmtPopDepth q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · rw [Function.update_of_ne (Ne.symm hk)] at h
      exact h
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · rw [Function.update_of_ne (Ne.symm hk)] at h
      omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtPopDepth]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPopDepth]
    cases hf : f v
    · simp only [cond_false]
      have h := ih₂ v S
      have hle : stmtPopDepth q₂ ≤ max (stmtPopDepth q₁) (stmtPopDepth q₂) := le_max_right _ _
      omega
    · simp only [cond_true]
      have h := ih₁ v S
      have hle : stmtPopDepth q₁ ≤ max (stmtPopDepth q₁) (stmtPopDepth q₂) := le_max_left _ _
      omega
  | goto f =>
    simp only [TM2.stepAux, stmtPopDepth, add_zero, le_refl]
  | halt =>
    simp only [TM2.stepAux, stmtPopDepth, add_zero, le_refl]

private noncomputable def finTM2PopBound (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l : tm.Λ => stmtPopDepth (tm.m l))

private lemma tm2_step_stk_length (tm : FinTM2) (cfg cfg' : tm.Cfg)
    (hstep : tm.step cfg = some cfg') :
    (cfg.stk tm.k₀).length ≤ (cfg'.stk tm.k₀).length + finTM2PopBound tm := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at hstep
    | some lbl =>
      change some (TM2.stepAux (tm.m lbl) v S) = some cfg' at hstep
      injection hstep with hstep
      rw [← hstep]
      have h1 := stepAux_stk_length tm.k₀ (tm.m lbl) v S
      have h2 : stmtPopDepth (tm.m lbl) ≤ finTM2PopBound tm := by
        unfold finTM2PopBound
        exact Finset.le_sup (f := fun l : tm.Λ => stmtPopDepth (tm.m l))
          (@Finset.mem_univ tm.Λ tm.ΛFin lbl)
      dsimp only
      omega

private lemma tm2_steps_stk_length (tm : FinTM2) :
    ∀ (m : ℕ) (cfg cfg' : tm.Cfg),
      (flip bind tm.step)^[m] (some cfg) = some cfg' →
      (cfg.stk tm.k₀).length ≤ (cfg'.stk tm.k₀).length + m * finTM2PopBound tm
  | 0, cfg, cfg', h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | m + 1, cfg, cfg', h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[m] (tm.step cfg) = some cfg' at h
    cases h1 : tm.step cfg with
    | none =>
      rw [h1] at h
      have hnone : ∀ n : ℕ, (flip bind tm.step)^[n] none = none := fun n => by
        induction n with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hnone] at h
      cases h
    | some cfg₁ =>
      rw [h1] at h
      have hs1 := tm2_step_stk_length tm cfg cfg₁ h1
      have hsm := tm2_steps_stk_length tm m cfg₁ cfg' h
      have hmul : (m + 1) * finTM2PopBound tm = m * finTM2PopBound tm + finTM2PopBound tm := by
        ring
      omega

private lemma haltList_stk_length_le_one (tm : FinTM2) (b : Bool)
    (out : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) :
    ((Turing.haltList tm (List.map out.invFun [b])).stk k).length ≤ 1 := by
  dsimp only [Turing.haltList]
  by_cases h : k = tm.k₁
  · subst h
    simp
  · rw [dif_neg h]
    simp

private lemma bitEncode_list_bool_length (x : List Bool) :
    (BitstringEncoding.bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change (delimit [b] ++ BitstringEncoding.bitEncode xs).length = 3 * (xs.length + 1)
    have hd : (delimit [b]).length = 3 := rfl
    rw [List.length_append, hd, ih]
    omega

private lemma linear_tm2_drain_ineq (L : DecisionProblem)
    (c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (hdeg : c.time.natDegree = 1) (x : List Bool) :
    3 * x.length ≤ 1 + (3 * c.time.coeff 1 * x.length + c.time.coeff 0) * finTM2PopBound c.tm := by
  obtain ⟨⟨m, hmeval⟩, hmle⟩ := c.outputsFun x
  have hlen := tm2_steps_stk_length c.tm m _ _ hmeval
  have hinit_len : ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x))).stk
      c.tm.k₀).length = 3 * x.length := by
    dsimp only [Turing.initList]
    rw [dif_pos rfl]
    simp [bitEncode_list_bool_length]
  have hhalt_len := haltList_stk_length_le_one c.tm (L x) c.outputAlphabet c.tm.k₀
  have hm_bound : m ≤ 3 * c.time.coeff 1 * x.length + c.time.coeff 0 := by
    have hlin := poly_eval_linear_eq hdeg
      ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length
    have henc : ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length =
        3 * x.length := bitEncode_list_bool_length x
    have h1 : m ≤ c.time.eval
        ((BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode x).length :=
      hmle
    rw [hlin, henc] at h1
    calc m ≤ c.time.coeff 1 * (3 * x.length) + c.time.coeff 0 := h1
      _ = 3 * c.time.coeff 1 * x.length + c.time.coeff 0 := by ring
  have hmul : m * finTM2PopBound c.tm ≤
      (3 * c.time.coeff 1 * x.length + c.time.coeff 0) * finTM2PopBound c.tm :=
    Nat.mul_le_mul_right (finTM2PopBound c.tm) hm_bound
  change ((Turing.initList c.tm
      (List.map c.inputAlphabet.invFun (BitstringEncoding.bitEncode x))).stk c.tm.k₀).length ≤
    ((Turing.haltList c.tm
      (List.map c.outputAlphabet.invFun [L x])).stk c.tm.k₀).length + m * finTM2PopBound c.tm at hlen
  omega

private lemma linear_tm2_pop_bound_pos (L : DecisionProblem)
    (c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L)
    (hdeg : c.time.natDegree = 1) : 1 ≤ finTM2PopBound c.tm := by
  have hd := linear_tm2_drain_ineq L c hdeg [true]
  by_contra h0
  push_neg at h0
  have hz : finTM2PopBound c.tm = 0 := by omega
  rw [hz] at hd
  simp at hd

/-- No unit-slope linear-time `FinTM2` (`c.time.natDegree = 1 ∧ c.time.coeff 1 = 1`) decides
Hypergraph 2-Colorability. -/
def H1 : Prop :=
  ¬ ∃ c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
      (fun x : List Bool =>
        match undelimit x with
        | none => false
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List (List ℕ))) with
          | none => false
          | some es =>
            let n := nBits.length
            @decide (0 < n ∧
              (∀ e ∈ es, ∀ v ∈ e, v < n) ∧
              ∃ col : Fin n → Bool, ∀ e ∈ es,
                (∃ v ∈ e, ∃ hv : v < n, col ⟨v, hv⟩ = true) ∧
                (∃ v ∈ e, ∃ hv : v < n, col ⟨v, hv⟩ = false))
              (Classical.propDecidable _)),
    c.time.natDegree = 1 ∧ c.time.coeff 1 = 1

/-- No higher-slope linear-time `FinTM2` (`c.time.natDegree = 1 ∧ 2 ≤ c.time.coeff 1`) decides
Hypergraph 2-Colorability. -/
def H2 : Prop :=
  ¬ ∃ c : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
      (fun x : List Bool =>
        match undelimit x with
        | none => false
        | some (nBits, rest) =>
          match (bitDecode rest : Option (List (List ℕ))) with
          | none => false
          | some es =>
            let n := nBits.length
            @decide (0 < n ∧
              (∀ e ∈ es, ∀ v ∈ e, v < n) ∧
              ∃ col : Fin n → Bool, ∀ e ∈ es,
                (∃ v ∈ e, ∃ hv : v < n, col ⟨v, hv⟩ = true) ∧
                (∃ v ∈ e, ∃ hv : v < n, col ⟨v, hv⟩ = false))
              (Classical.propDecidable _)),
    c.time.natDegree = 1 ∧ 2 ≤ c.time.coeff 1

/-- Main reduction theorem: establishes the two-endpoint linear wave identity and front-end
stack-drain lower bound (`0 < finTM2PopBound c.tm`), then splits linear-time deciders
(`1 ≤ c.time.coeff 1`) into unit-slope (`H1`) and higher-slope (`H2`) regimes. -/
theorem main : H1 → H2 →
    OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro h₁ h₂ ⟨c, hdeg⟩
  have _hwave : ∀ n, c.time.eval (n + 2) + c.time.eval n = 2 * c.time.eval (n + 1) :=
    poly_linear_wave_eq hdeg
  have _hpop : 1 ≤ finTM2PopBound c.tm := linear_tm2_pop_bound_pos _ c hdeg
  have hpos : 1 ≤ c.time.coeff 1 := linear_coeff_one_pos hdeg
  by_cases ha1 : c.time.coeff 1 = 1
  · exact h₁ ⟨c, hdeg, ha1⟩
  · exact h₂ ⟨c, hdeg, by omega⟩

end OMA.R_ComplexityTheory_P_ne_NP_R20_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
