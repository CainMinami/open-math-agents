import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1_H3_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H3.R1
-- Credit: @NotoriousPyro
-- Adapts the circuit projection rewiring proof from:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H1.lean (Apache-2.0, @NotoriousPyro)

/-!
# Abstract Circuit Projection Rewiring Lemma (`R2.H3.R3.H1.R1.H2.R1.H3.R1.H2`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1_H3_R1.H2`: composing a valid
`m`-input Boolean circuit `d` with any bit-projection `spec : Fin m → Option (Fin n ⊕ Bool)`
(`0 < n`) yields a valid `n`-input circuit `d'` with `d'.1.length ≤ d.1.length + 2`.
We prepend two constant gates (`false` at wire `n`, `true` at wire `n + 1`, reading input
wire `0` via `0 < n`), remap input wires `k < m` according to `spec`, and shift gate wires
`m + i` to `n + 2 + i`.
-/

namespace Hyp2ColH2Proof

private def step (w : List Bool) (g : (Bool → Bool → Bool) × ℕ × ℕ) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

private def sig (n m : ℕ) (spec : Fin m → Option (Fin n ⊕ Bool)) (k : ℕ) : ℕ :=
  if h : k < m then
    match spec ⟨k, h⟩ with
    | some (Sum.inl j) => j.val
    | some (Sum.inr b) => if b then n + 1 else n
    | none => n
  else k - m + (n + 2)

private theorem sig_bound (n m : ℕ) (spec : Fin m → Option (Fin n ⊕ Bool)) (L k : ℕ)
    (hk : k < m + L) :
    sig n m spec k < n + 2 + L := by
  unfold sig
  split_ifs with h
  · cases hsp : spec ⟨k, h⟩ with
    | none => simp; omega
    | some v =>
      cases v with
      | inl j => have := j.isLt; simp; omega
      | inr b => cases b <;> simp <;> omega
  · omega

private theorem len_fold : ∀ (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (w : List Bool),
    (gs.foldl step w).length = w.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro w; simp
  | cons g gs ih =>
    intro w
    rw [List.foldl_cons, ih]
    simp [step]
    omega

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1_H3_R1.H2 := by
  intro n m hn spec d hd
  let τ : (Bool → Bool → Bool) × ℕ × ℕ → (Bool → Bool → Bool) × ℕ × ℕ :=
    fun g => (g.1, sig n m spec g.2.1, sig n m spec g.2.2)
  refine ⟨((fun _ _ => false, 0, 0) :: (fun _ _ => true, 0, 0) :: d.1.map τ, sig n m spec d.2),
    ⟨?_, ?_⟩, by simp, ?_⟩
  · have := sig_bound n m spec d.1.length d.2 hd.1
    simp only [List.length_cons, List.length_map]
    omega
  · intro i hi
    dsimp only
    match i, hi with
    | 0, _ => simp only [List.getElem_cons_zero]; omega
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
    | i + 2, hi =>
      simp only [List.length_cons, List.length_map] at hi
      have hdi := hd.2 i (by omega)
      dsimp only at hdi
      simp only [List.getElem_cons_succ, List.getElem_map, τ]
      have h1 := sig_bound n m spec i _ hdi.1
      have h2 := sig_bound n m spec i _ hdi.2
      constructor <;> omega
  · intro y hy
    let e : List Bool := List.ofFn fun i : Fin m =>
      match spec i with
      | some (Sum.inl j) => y[j.val]?.getD false
      | some (Sum.inr b) => b
      | none => false
    have he_len : e.length = m := List.length_ofFn
    have inv : ∀ gs : List ((Bool → Bool → Bool) × ℕ × ℕ),
        (∀ i (hi : i < gs.length), gs[i].2.1 < m + i ∧ gs[i].2.2 < m + i) →
        ∀ k < m + gs.length, (gs.foldl step e)[k]?.getD false =
          ((gs.map τ).foldl step (y ++ [false, true]))[sig n m spec k]?.getD false := by
      intro gs
      induction gs using List.reverseRecOn with
      | nil =>
        intro _ k hk
        simp only [List.length_nil, Nat.add_zero] at hk
        simp only [List.foldl_nil, List.map_nil]
        have he_at : e[k]?.getD false =
            match spec ⟨k, hk⟩ with
            | some (Sum.inl j) => y[j.val]?.getD false
            | some (Sum.inr b) => b
            | none => false := by
          have hlt : k < e.length := by rw [he_len]; exact hk
          rw [List.getElem?_eq_getElem hlt]
          simp [e]
        rw [he_at]
        unfold sig
        rw [dif_pos hk]
        cases hsp : spec ⟨k, hk⟩ with
        | none => simp [hy]
        | some v =>
          cases v with
          | inl j =>
            have hj := j.isLt
            simp [List.getElem?_append_left, hy, hj]
          | inr b =>
            cases b <;> simp [hy]
      | append_singleton gs g ih =>
        intro hv k hk
        have hv' : ∀ i (hi : i < gs.length), gs[i].2.1 < m + i ∧ gs[i].2.2 < m + i := by
          intro i hi
          have := hv i (by simp; omega)
          rwa [List.getElem_append_left hi] at this
        have hg : g.2.1 < m + gs.length ∧ g.2.2 < m + gs.length := by
          simpa using hv gs.length (by simp)
        have ih' := ih hv'
        have lc := len_fold gs e
        have ld := len_fold (gs.map τ) (y ++ [false, true])
        rw [he_len] at lc
        simp only [List.length_append, hy, List.length_cons, List.length_nil, List.length_map] at ld
        simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        set Wc := gs.foldl step e
        set Wd := (gs.map τ).foldl step (y ++ [false, true])
        have hval : g.1 (Wc[g.2.1]?.getD false) (Wc[g.2.2]?.getD false) =
            (τ g).1 (Wd[(τ g).2.1]?.getD false) (Wd[(τ g).2.2]?.getD false) := by
          simp only [τ]
          rw [ih' _ hg.1, ih' _ hg.2]
        simp only [List.length_append, List.length_cons, List.length_nil] at hk
        unfold step
        rcases Nat.lt_or_ge k (m + gs.length) with hlt | hge
        · have hs := sig_bound n m spec gs.length k hlt
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          exact ih' k hlt
        · have hkeq : k = m + gs.length := by omega
          have hsk : sig n m spec k = Wd.length := by
            unfold sig
            rw [dif_neg (by omega), ld]
            omega
          rw [hsk, List.getElem?_append_right (by omega), List.getElem?_append_right le_rfl]
          have : k - Wc.length = 0 := by omega
          rw [this, Nat.sub_self]
          simpa using hval
    have h0 : List.foldl step y ((fun _ _ => false, 0, 0) :: (fun _ _ => true, 0, 0) :: d.1.map τ)
        = (d.1.map τ).foldl step (y ++ [false, true]) := by
      simp [step]
    show (List.foldl step y _)[sig n m spec d.2]?.getD false = (d.1.foldl step e)[d.2]?.getD false
    rw [h0]
    exact (inv d.1 (fun i hi => hd.2 i hi) d.2 hd.1).symm

end Hyp2ColH2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1_H3_R1.H2 :=
  Hyp2ColH2Proof.h2_main
