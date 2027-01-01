import OMAReductions.R_oeis_a389677_R2
import Mathlib

/-!
A389677, single-modulus estimate from #426519 by @MonMothma1ABY.
Zero is excluded for all samples once the stride is sufficiently large:
the supporting prime would have to equal the modulus. Thus the relevant
histogram has q-1 cells. Its uncentered second moment counts ordered
pairs with equal residue, including pairs on the diagonal.

Source https://oeis.org/A389677. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a389677_R2_H1_R1
open Filter Finset OMA.S_oeis_a389677

def H1 : Prop := ∀ q : ℕ, q.Prime → ∀ᶠ m : ℕ in atTop, q ∣ m → ∀ j : ℕ,
  ((range (8 ^ (m * (j + 1)) + 1)).sup fun y => m * (j + 1) * Nat.primeCounting y - y) % q ≠ 0

def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
  ∀ q : ℕ, L ≤ q → q.Prime → ∀ᶠ m : ℕ in atTop, q ∣ m → ∀ᶠ N : ℕ in atTop,
    let C (t : ℕ) := ∑ j ∈ range N,
      if ((range (8 ^ (m * (j + 1)) + 1)).sup fun y =>
        m * (j + 1) * Nat.primeCounting y - y) % q = t then (1 : ℝ) else 0
    ((q : ℝ)-1)^2 * (∑ t ∈ Ico 1 q, (C t)^2) ≤ ((q : ℝ)-1 + ε^2) * (N : ℝ)^2

open OMA.R_oeis_a389677_R2 in
theorem no_zero : OMA.R_oeis_a389677_R2_H1_R1.H1 := by
  intro q hq
  obtain ⟨X, hx⟩ := eventually_atTop.mp counting_tail
  filter_upwards [eventually_ge_atTop (prime (q+1) + prime 1 + X + 1)] with m hm
  intro hqm j he
  let d := m * (j+1)
  have hmd : m ≤ d := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨n, contact, _⟩ := first_support d
  have hn := late_contact (N := q) (by omega) contact
  have tail (x : ℕ) (h : 8^d < x) : d * Nat.primeCounting x ≤ x := by
    have hu : d < 8^d := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) d)
    exact hx x (by omega) d h
  have divides : q ∣ prime n + 0 :=
    dual_shift (by omega) tail contact (dvd_mul_of_dvd_left hqm _) he
  rw [add_zero] at divides
  have hp : Nat.Prime (prime n) := Nat.prime_nth_prime _
  have bound : n - 1 + 2 ≤ prime n := Nat.add_two_le_nth_prime _
  have hq1 := hq.one_lt
  rcases hp.eq_one_or_self_of_dvd q divides with h | h <;> omega

lemma frequency {q N t : ℕ} (ht : t ∈ Ico 1 q) (f : ℕ → ℕ)
    (hf : ∀ j, f j ∈ Ico 1 q) (ε : ℝ) (he : 0 < ε) :
    let C (i : ℕ) := ∑ j ∈ range N, if f j = i then (1 : ℝ) else 0
    ((q : ℝ)-1)^2 * (∑ i ∈ Ico 1 q, (C i)^2) ≤ ((q : ℝ)-1 + ε^2) * (N : ℝ)^2 →
      (1-ε) * N * (1 / (q : ℝ)) ≤ C t := by
  intro C h
  have hq : 1 ≤ q := (mem_Ico.mp ht).1.trans (mem_Ico.mp ht).2.le
  let u := (q : ℝ)-1
  have mass : (∑ i ∈ Ico 1 q, C i) = N := by
    unfold C
    rw [sum_comm]
    simp [hf]
  have size : ((Ico 1 q).card : ℝ) = u := by
    rw [Nat.card_Ico, Nat.cast_sub hq, Nat.cast_one]
  have centered : (∑ i ∈ Ico 1 q, (u * C i - N)^2) =
      u^2 * (∑ i ∈ Ico 1 q, (C i)^2) - u * (N : ℝ)^2 := by
    calc
      _ = ∑ i ∈ Ico 1 q, (u^2 * (C i)^2 - (2*u*N) * C i + (N : ℝ)^2) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, mass,
          sum_const, nsmul_eq_mul, size]
        ring
  have one : (u * C t - N)^2 ≤ ∑ i ∈ Ico 1 q, (u * C i - N)^2 :=
    single_le_sum (f := fun i => (u * C i - N)^2) (fun _ _ => sq_nonneg _) ht
  change u^2 * (∑ i ∈ Ico 1 q, (C i)^2) ≤ (u + ε^2) * (N : ℝ)^2 at h
  have dev : (u * C t - N)^2 ≤ (ε * N)^2 := by linarith only [one, centered, h]
  have lb : -(ε * N) ≤ u * C t - N := by
    by_contra! hbad
    have hp : 0 ≤ ε * N := by positivity
    have p := mul_pos (show 0 < -(ε * N) - (u * C t - N) by linarith only [hbad])
      (show 0 < -(ε * N) - (u * C t - N) + 2 * (ε * N) by linarith only [hbad, hp])
    linarith only [p, dev]
  have ct : 0 ≤ C t := sum_nonneg fun _ _ => by split <;> norm_num
  have qp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [← mul_div_assoc, mul_one]
  apply (div_le_iff₀ qp).mpr
  unfold u at lb
  linarith only [lb, ct]

theorem main : H1 → H2 → OMA.R_oeis_a389677_R2.H1 := by
  intro avoid moment t ht ε he
  obtain ⟨L, hL⟩ := moment ε he
  refine ⟨max L (t+1), ?_⟩
  intro q hl hq
  have h := hL q ((le_max_left _ _).trans hl) hq
  have tq : t < q := (le_max_right _ _).trans hl
  filter_upwards [h, avoid q hq] with m hm ha
  intro hqm
  filter_upwards [hm hqm] with N hN
  let f (j : ℕ) := ((range (8 ^ (m * (j + 1)) + 1)).sup fun y =>
    m * (j + 1) * Nat.primeCounting y - y) % q
  have hf (j : ℕ) : f j ∈ Ico 1 q :=
    mem_Ico.mpr ⟨Nat.pos_of_ne_zero (ha hqm j), Nat.mod_lt _ hq.pos⟩
  exact frequency (N := N) (t := t) (mem_Ico.mpr ⟨ht, tq⟩) f hf ε he hN

end OMA.R_oeis_a389677_R2_H1_R1
