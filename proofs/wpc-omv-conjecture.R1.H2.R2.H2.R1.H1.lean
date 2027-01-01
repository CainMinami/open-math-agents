import OMAReductions.R_wpc_omv_conjecture_R1_H2_R2_H2_R1
import Mathlib

/-!
Normalizing the observable initial state for a fixed horizon.

Every register stays below `2 ^ w` during a run (all writes are reduced mod `2 ^ w`), so `load`
and `store` only ever touch memory at indices below `2 ^ w`, and the output buffer is only
inspected below `n`.  `randBit` consumes at most one fresh random bit per step, so a run of `b`
steps only reads random bits at indices `randPos, ..., randPos + b - 1`.  Hence a state and its
normalized version (memory below `2 ^ w`, output buffer below `n`, the `T` random bits starting at
`s.randPos`, and `randPos = 0`) evolve in lockstep for `T` steps: they halt together and agree on
the output buffer below `n`.
-/

open OMA.S_wpc_omv_conjecture Finset
open scoped Classical

namespace Aux

private lemma upd_lt {R w : ℕ} {f : Fin R → ℕ} (hf : ∀ i, f i < 2 ^ w) (dst : Fin R) (val : ℕ) :
    ∀ i, Function.update f dst (val % 2 ^ w) i < 2 ^ w := by
  have hw : 0 < 2 ^ w := by positivity
  intro i
  by_cases h : i = dst
  · subst h
    simp [Nat.mod_lt _ hw]
  · rw [Function.update_of_ne h]
    exact hf i

private lemma step_agree (alg : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vOpt : Option (Fin n → Bool)) (r1 r2 : ℕ → Bool) (off : ℕ)
    {st1 st2 : State alg.numRegs}
    (hpc : st1.pc = st2.pc) (hreg : st1.reg = st2.reg) (hhalt : st1.halted = st2.halted)
    (hmem : ∀ i < 2 ^ w, st1.mem i = st2.mem i)
    (hout : ∀ i < n, st1.outBuf i = st2.outBuf i)
    (hpos : st1.randPos = st2.randPos + off)
    (hstr : r1 (st2.randPos + off) = r2 st2.randPos)
    (hlt : ∀ i, st1.reg i < 2 ^ w) :
    (step alg w n M vOpt r1 st1).pc = (step alg w n M vOpt r2 st2).pc ∧
    (step alg w n M vOpt r1 st1).reg = (step alg w n M vOpt r2 st2).reg ∧
    (step alg w n M vOpt r1 st1).halted = (step alg w n M vOpt r2 st2).halted ∧
    (∀ i < 2 ^ w, (step alg w n M vOpt r1 st1).mem i = (step alg w n M vOpt r2 st2).mem i) ∧
    (∀ i < n, (step alg w n M vOpt r1 st1).outBuf i = (step alg w n M vOpt r2 st2).outBuf i) ∧
    (step alg w n M vOpt r1 st1).randPos = (step alg w n M vOpt r2 st2).randPos + off ∧
    (∀ i, (step alg w n M vOpt r1 st1).reg i < 2 ^ w) := by
  by_cases hh : st1.halted = true
  · have hh2 : st2.halted = true := by rw [← hhalt]; exact hh
    simp only [step, hh, hh2]
    exact ⟨hpc, hreg, hhalt, hmem, hout, hpos, hlt⟩
  · have hh0 : st1.halted = false := by cases hv : st1.halted <;> simp_all
    have hh0' : st2.halted = false := by rw [← hhalt]; exact hh0
    by_cases hpcb : st1.pc < alg.progLen
    · have hpcb2 : st2.pc < alg.progLen := by rw [← hpc]; exact hpcb
      have hidx : (⟨st2.pc, hpcb2⟩ : Fin alg.progLen) = ⟨st1.pc, hpcb⟩ := Fin.ext hpc.symm
      simp only [step, hh0, hh0', Bool.false_eq_true, if_false, dif_pos hpcb, dif_pos hpcb2, hidx]
      cases hinstr : alg.prog ⟨st1.pc, hpcb⟩ with
      | const dst val =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst val⟩
      | mov dst src =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | add dst a b =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | sub dst a b =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | mul dst a b =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | div dst a b =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | bitAnd dst a b =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | bitOr dst a b =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | bitXor dst a b =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | bitNot dst a =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | shl dst a b =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | shr dst a b =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | load dst addr =>
        simp only [hinstr]
        refine ⟨by simp [hpc], ?_, by simp [hhalt], fun i hi => by simp [hmem i hi],
          fun i hi => by simp [hout i hi], by simp [hpos], upd_lt hlt dst _⟩
        have hb : st2.reg addr < 2 ^ w := hreg ▸ hlt addr
        simp only [hreg, hmem _ hb]
      | store addr src =>
        simp only [hinstr]
        refine ⟨by simp [hpc], by simp only [hreg], by simp [hhalt], ?_,
          fun i hi => by simp [hout i hi], by simp [hpos], hlt⟩
        intro i hi
        rw [hreg]
        by_cases h : st2.reg addr = i
        · subst h; simp
        · rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne (Ne.symm h)]
          exact hmem i hi
      | jnz cond target =>
        simp only [hinstr]
        exact ⟨by simp [hreg, hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], hlt⟩
      | randBit dst =>
        simp only [hinstr]
        refine ⟨by simp [hpc], ?_, by simp [hhalt], fun i hi => by simp [hmem i hi],
          fun i hi => by simp [hout i hi], by omega, upd_lt hlt dst _⟩
        simp only [hreg, hpos, hstr]
      | readMat dst row col =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | readVec dst idx =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], upd_lt hlt dst _⟩
      | writeOut idx val =>
        simp only [hinstr]
        refine ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], ?_, by simp [hpos], hlt⟩
        intro i hi
        rw [hreg]
        by_cases h : st2.reg idx = i
        · subst h; simp
        · rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne (Ne.symm h)]
          exact hout i hi
      | halt =>
        simp only [hinstr]
        exact ⟨by simp [hpc], by simp only [hreg], by simp [hhalt],
          fun i hi => by simp [hmem i hi], fun i hi => by simp [hout i hi],
          by simp [hpos], hlt⟩
    · have hpcb2 : ¬ st2.pc < alg.progLen := by rw [← hpc]; exact hpcb
      simp only [step, hh0, hh0', Bool.false_eq_true, if_false, dif_neg hpcb, dif_neg hpcb2]
      exact ⟨hpc, hreg, by simp [hhalt], hmem, hout, hpos, hlt⟩


private lemma step_randPos_le (alg : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vOpt : Option (Fin n → Bool)) (r : ℕ → Bool) (st : State alg.numRegs) :
    (step alg w n M vOpt r st).randPos ≤ st.randPos + 1 := by
  unfold step
  by_cases hh : st.halted = true
  · simp only [hh, if_pos]
    exact Nat.le_succ _
  · have hh0 : st.halted = false := by cases h : st.halted <;> simp_all
    simp only [hh0, Bool.false_eq_true, if_false]
    by_cases hp : st.pc < alg.progLen
    · simp only [dif_pos hp]
      cases hinstr : alg.prog ⟨st.pc, hp⟩ <;> simp [hinstr]
    · simp only [dif_neg hp]
      exact Nat.le_succ _

lemma runPhase_agree (alg : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vOpt : Option (Fin n → Bool)) (r1 r2 : ℕ → Bool) (off T : ℕ)
    (hstream : ∀ i, i < T → r1 (i + off) = r2 i) :
    ∀ (b : ℕ) (st1 st2 : State alg.numRegs), b ≤ T →
      st1.pc = st2.pc → st1.reg = st2.reg → st1.halted = st2.halted →
      (∀ i < 2 ^ w, st1.mem i = st2.mem i) → (∀ i < n, st1.outBuf i = st2.outBuf i) →
      st1.randPos = st2.randPos + off → st2.randPos + b ≤ T →
      (∀ i, st1.reg i < 2 ^ w) →
      (runPhase alg w n M vOpt r1 b st1).1.pc = (runPhase alg w n M vOpt r2 b st2).1.pc ∧
      (runPhase alg w n M vOpt r1 b st1).1.reg = (runPhase alg w n M vOpt r2 b st2).1.reg ∧
      (runPhase alg w n M vOpt r1 b st1).1.halted = (runPhase alg w n M vOpt r2 b st2).1.halted ∧
      (∀ i < 2 ^ w, (runPhase alg w n M vOpt r1 b st1).1.mem i =
        (runPhase alg w n M vOpt r2 b st2).1.mem i) ∧
      (∀ i < n, (runPhase alg w n M vOpt r1 b st1).1.outBuf i =
        (runPhase alg w n M vOpt r2 b st2).1.outBuf i) := by
  intro b
  induction b with
  | zero =>
    intro st1 st2 _ hpc hreg hhalt hmem hout hpos hbud hlt
    exact ⟨hpc, hreg, hhalt, hmem, hout⟩
  | succ b ih =>
    intro st1 st2 hb hpc hreg hhalt hmem hout hpos hbud hlt
    simp only [runPhase]
    by_cases hh : st1.halted = true
    · have hh2 : st2.halted = true := by rw [← hhalt]; exact hh
      simp only [hh, hh2, if_pos]
      exact ⟨hpc, hreg, by simp [hh, hh2], hmem, hout⟩
    · have hh0 : st1.halted = false := by cases hv : st1.halted <;> simp_all
      have hh0' : st2.halted = false := by rw [← hhalt]; exact hh0
      simp only [hh0, hh0', Bool.false_eq_true, if_false]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        step_agree alg w n M vOpt r1 r2 off hpc hreg hhalt hmem hout hpos
          (hstream st2.randPos (by omega)) hlt
      have hb2 : (step alg w n M vOpt r2 st2).randPos + b ≤ T := by
        have := step_randPos_le alg w n M vOpt r2 st2
        omega
      exact ih _ _ (by omega) h1 h2 h3 h4 h5 h6 hb2 h7

end Aux

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro a n w T B M s r hreg hmem hsup
  obtain ⟨U, hU, hzero⟩ := hsup
  let d1 : Fin a.numRegs → Fin (2 ^ w) := fun i => ⟨s.reg i, hreg i⟩
  let d2 : Fin (2 ^ w) → Fin (2 ^ w) := fun i => ⟨s.mem i.val, hmem i.val⟩
  let d3 : Fin n → Bool := fun i => s.outBuf i.val
  let d4 : Fin T → Bool := fun i => r (s.randPos + i.val)
  refine ⟨(d1, d2, d3, d4), ?_, ?_⟩
  · -- validity of the advice record
    have hsub : (univ.filter fun i : Fin (2 ^ w) => (d2 i).val ≠ 0) ⊆
        (univ.filter fun i : Fin (2 ^ w) => i.val ∈ U) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_contra hmemU
      exact hi (hzero i.val hmemU)
    have hinj : ((univ.filter fun i : Fin (2 ^ w) => i.val ∈ U).image Fin.val).card =
        (univ.filter fun i : Fin (2 ^ w) => i.val ∈ U).card :=
      card_image_of_injective _ Fin.val_injective
    have hsub2 : (univ.filter fun i : Fin (2 ^ w) => i.val ∈ U).image Fin.val ⊆ U := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp hi).2
    calc (univ.filter fun i : Fin (2 ^ w) => (d2 i).val ≠ 0).card
        ≤ (univ.filter fun i : Fin (2 ^ w) => i.val ∈ U).card := card_le_card hsub
      _ = ((univ.filter fun i : Fin (2 ^ w) => i.val ∈ U).image Fin.val).card := hinj.symm
      _ ≤ U.card := card_le_card hsub2
      _ ≤ B := hU
  · -- every input on which the original run succeeds is also handled by the record
    intro x z hz hzo
    dsimp only []
    let r2 : ℕ → Bool := fun i => if hi : i < T then d4 ⟨i, hi⟩ else false
    have hstream : ∀ i, i < T → r (i + s.randPos) = r2 i := by
      intro i hi
      simp only [r2, d4, hi, dif_pos]
      rw [Nat.add_comm]
    have hkey := Aux.runPhase_agree a w n M (some x) r r2 s.randPos T hstream T
      { s with pc := a.roundEntry, halted := false }
      { pc := a.roundEntry, reg := fun i => (d1 i).val,
        mem := fun i => if hi : i < 2 ^ w then (d2 ⟨i, hi⟩).val else 0,
        outBuf := fun i => if hi : i < n then d3 ⟨i, hi⟩ else false,
        randPos := 0, halted := false }
      (le_refl T) rfl rfl rfl
      (by intro i hi; simp only [hi, dif_pos]; rfl)
      (by intro i hi; simp only [hi, dif_pos]; rfl)
      (by simp) (by simp) (fun i => hreg i)
    obtain ⟨_, _, hh, _, ho⟩ := hkey
    exact ⟨hh ▸ hz, by
      funext i
      exact (ho i.val i.isLt).symm.trans (congrFun hzo i)⟩
