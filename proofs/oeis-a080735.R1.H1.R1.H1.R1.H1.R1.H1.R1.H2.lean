import OMAReductions.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset Filter Topology

private lemma upperMean80735 (F : ℕ → ℝ) (a b : ℝ) (ab : a < b)
    (h : ∀ᶠ n : ℕ in atTop, (F (n+1)-F n)/(2*(n:ℝ)+1) < a) :
    ∀ᶠ n : ℕ in atTop, F n/(n:ℝ)^2 < b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let D := F N - a*(N:ℝ)^2
  have bound (n : ℕ) (hn : N ≤ n) : F n ≤ a*(n:ℝ)^2 + D := by
    induction n,hn using Nat.le_induction with
    | base => unfold D; linarith
    | succ n hn ih =>
      have up := (div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ)+1)).mp (hN n hn)
      push_cast
      linarith
  have sq : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => D/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sq
  filter_upwards [small.eventually (gt_mem_nhds (sub_pos.mpr ab)),
      eventually_ge_atTop N,eventually_gt_atTop 0] with n h hn pos
  have pp : 0 < (n:ℝ)^2 := by positivity
  change D / (n:ℝ)^2 < b-a at h
  rw [div_lt_iff₀ pp] at h ⊢
  linarith [bound n hn]

theorem OMA.solution : OMA.R_oeis_a080735_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro F L h
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,ab,bl⟩ := exists_between ha
    have hn : ∀ᶠ n : ℕ in atTop, (-F (n+1) - -F n)/(2*(n:ℝ)+1) < -b := by
      filter_upwards [h.eventually (lt_mem_nhds bl)] with n hn
      rw [show -F (n+1) - -F n = -(F (n+1)-F n) by ring,neg_div]
      exact neg_lt_neg hn
    simpa only [neg_div,neg_lt_neg_iff] using
      upperMean80735 (fun n => -F n) (-b) (-a) (neg_lt_neg ab) hn
  · intro b hb
    obtain ⟨a,la,ab⟩ := exists_between hb
    exact upperMean80735 F a b ab (h.eventually (gt_mem_nhds la))

