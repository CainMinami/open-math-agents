import OMAReductions.R_mo_338415_R1

-- Credit: @djinyus
-- Source: https://mathoverflow.net/questions/338415 (Grahl's sequence, CC BY-SA 4.0)
/-
Count coincidences modulo every integer q in [B,2B). Each exact
coincidence contributes B. A nonzero discrepancy d contributes at
most d/B because the quotients d/q are distinct positive integers.
This gives a quantitative lifting inequality for arbitrary finite data.
The two estimates below would force at least TWO different long lags.
-/

namespace OMA.R_mo_338415_R1_H2_R1
open Finset OMA.S_mo_338415

private theorem nonzero_count (B d : ℕ) (hb : 0 < B) (hd : d ≠ 0) :
    ((Ico B (2*B)).filter fun q => q ∣ d).card ≤ d / B := by
  have bound : ((Ico B (2*B)).filter fun q => q ∣ d).card ≤ (Icc 1 (d/B)).card := by
    apply card_le_card_of_injOn (fun q => d / q)
    · intro q hq
      obtain ⟨h,div⟩ := mem_filter.mp hq
      have l := (mem_Ico.mp h).1
      refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) div) (by omega), ?_⟩
      exact (Nat.le_div_iff_mul_le hb).mpr
        ((Nat.mul_le_mul_left _ l).trans (Nat.div_mul_le_self d q))
    · intro q hq r hr he
      obtain ⟨h,dq⟩ := mem_filter.mp hq
      obtain ⟨_,dr⟩ := mem_filter.mp hr
      have l := (mem_Ico.mp h).1
      have pos : 0 < d / q := Nat.div_pos (Nat.le_of_dvd (by omega) dq) (by omega)
      change d / q = d / r at he
      apply Nat.eq_of_mul_eq_mul_left pos
      exact (Nat.div_mul_cancel dq).trans (by rw [he, Nat.div_mul_cancel dr])
  simpa using bound

theorem lift_count (B : ℕ) (hb : 0 < B) (S : Finset ℕ) (d : ℕ → ℕ) :
    (∑ q ∈ Ico B (2*B), (S.filter fun i => q ∣ d i).card) ≤
      B * (S.filter fun i => d i = 0).card + ∑ i ∈ S, d i / B := by
  have swap : (∑ q ∈ Ico B (2*B), (S.filter fun i => q ∣ d i).card) =
      ∑ i ∈ S, ((Ico B (2*B)).filter fun q => q ∣ d i).card := by
    have f (T : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
        (T.filter p).card = ∑ i ∈ T, if p i then 1 else 0 := by simp
    simp only [f]
    rw [sum_comm]
  rw [swap]
  have zeros : B * (S.filter fun i => d i = 0).card =
      ∑ i ∈ S, if d i = 0 then B else 0 := by
    rw [← sum_filter]
    simp [Nat.mul_comm]
  rw [zeros, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : d i = 0
  · simp [h, show 2*B-B=B by omega]
  · simpa [h] using nonzero_count B (d i) hb h

/-- Average at least two modular matches when a short blocker occurs. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    (∃ i j : ℕ, i < j ∧ j ≤ i + 2 ∧ n+i=2*j ∧ 1 < a j ∧ a i+1=2*a j) →
    let B := n / 16 + 1
    let S := (Icc 3 (n/2)).filter fun k => 1 < a (n-k)
    let d := fun k => Nat.dist (a (n-2*k)+1) (2*a (n-k))
    2*B ≤ ∑ q ∈ Ico B (2*B), (S.filter fun k => q ∣ d k).card

/-- An independent tail estimate on large deviations at all endpoints. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    let B := n / 16 + 1
    let S := (Icc 3 (n/2)).filter fun k => 1 < a (n-k)
    let d := fun k => Nat.dist (a (n-2*k)+1) (2*a (n-k))
    (∑ k ∈ S, d k / B) < B

theorem two_lags (h₁ : H1) (h₂ : H2) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    (∃ i j : ℕ, i < j ∧ j ≤ i + 2 ∧ n+i=2*j ∧ 1 < a j ∧ a i+1=2*a j) →
    2 ≤ ((Icc 3 (n/2)).filter fun k =>
      1 < a (n-k) ∧ a (n-2*k)+1=2*a (n-k)).card := by
  obtain ⟨L,hL⟩ := h₁
  obtain ⟨R,hR⟩ := h₂
  refine ⟨max L R, ?_⟩
  intro n hn hs
  let B := n / 16 + 1
  let S := (Icc 3 (n/2)).filter fun k => 1 < a (n-k)
  let d := fun k => Nat.dist (a (n-2*k)+1) (2*a (n-k))
  have lo : 2*B ≤ ∑ q ∈ Ico B (2*B), (S.filter fun k => q ∣ d k).card :=
    hL n (by omega) hs
  have hi : (∑ k ∈ S, d k / B) < B := hR n (by omega)
  have bound := lo.trans (lift_count B (by omega) S d)
  have two : 2 ≤ (S.filter fun k => d k = 0).card := by
    by_contra! h
    have := Nat.mul_le_mul_left B (show (S.filter fun k => d k = 0).card ≤ 1 by omega)
    rw [Nat.mul_one] at this
    omega
  apply two.trans
  apply card_le_card
  intro k hk
  obtain ⟨hm,hd⟩ := mem_filter.mp hk
  obtain ⟨hk,ha⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hk,ha,by unfold d Nat.dist at hd; omega⟩

theorem main : H1 → H2 → OMA.R_mo_338415_R1.H2 := by
  intro h₁ h₂
  obtain ⟨M,hM⟩ := two_lags h₁ h₂
  refine ⟨M, ?_⟩
  intro n hn hs
  obtain ⟨k,hk⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hM n hn hs))
  obtain ⟨hm,hk₁,hk₂⟩ := mem_filter.mp hk
  obtain ⟨_,_⟩ := mem_Icc.mp hm
  exact ⟨n-2*k,n-k,by omega,by omega,hk₁,hk₂⟩

end OMA.R_mo_338415_R1_H2_R1
