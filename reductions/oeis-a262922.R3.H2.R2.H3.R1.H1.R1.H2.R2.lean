import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1
import Mathlib

/-! Transfer the period comparison to strict growth. -/

namespace OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2

open OMA.S_oeis_a262922

private lemma rises {e : ℕ → ℕ} {K t : ℕ} (ht : 0 < t)
    (grow : ∀ k ≥ K, 2*k ≤ e k)
    (per : ∀ k ≥ K, (e (k+t+t) ≤ e (k+t) ↔ e (k+t) ≤ e k)) :
    ∀ k ≥ K, e k < e (k+t) := by
  intro k hk
  by_contra! h
  have aux : ∀ i : ℕ, e (k+t*i+t) ≤ e (k+t*i) ∧ e (k+t*i) ≤ e k := by
    intro i
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ⟨(per (k+t*i) (by omega)).mpr ih.1, ih.1.trans ih.2⟩
  have h0 := (aux (e k+1)).2
  have h1 := grow (k+t*(e k+1)) (by omega)
  have h2 := Nat.mul_le_mul_right (e k+1) (show 1 ≤ t by omega)
  omega



def H1 : Prop :=
  ∀ (R K t : ℕ) (e b g : ℕ → ℕ), 0 < t →
    (∀ i ≥ K, 2*i ≤ e i ∧ e i < e (i+t)) →
    (∀ i ≥ K, e (i+1) = b i + 2*i+3+R) →
    (∀ i ≥ K, (g i = 1 ∧ b i = e i + 2*i+2+R ∧ g (i+1) ≠ 1 ∧ b (i+t) ≤ b i) ∨
      (2 ≤ g i ∧ e i = g i * b i)) →
    (∀ A : ℕ, ∃ B : ℕ, ∀ i ≥ B, A * g i < b i) →
    ∀ L : ℕ, ∃ m ≥ K, ∀ i, m ≤ i → i ≤ m+L → 2 ≤ g i ∧ g (i+t) = g i ∧ e (i+t) ≤ e i + 40*(L+2)*t


/-- In a sufficiently long block, contraction and integrality turn the bounded
increments into an exact affine law on an arbitrarily long subinterval. -/
def H2 : Prop :=
  ∀ (R K t : ℕ) (e b g : ℕ → ℕ), 0 < t →
    (∀ i ≥ K, e i < e (i+t)) →
    (∀ i ≥ K, e (i+1) = b i + 2*i+3+R) →
    (∀ i ≥ K, 2 ≤ g i → e i = g i * b i) →
    (∀ L : ℕ, ∃ m ≥ K, ∀ i, m ≤ i → i ≤ m+L →
      2 ≤ g i ∧ g (i+t) = g i ∧ e (i+t) ≤ e i + 40*(L+2)*t) →
    ∀ L : ℕ, ∃ m ≥ K, ∀ i, m ≤ i → i ≤ m+L →
      2 ≤ g i ∧ g (i+t) = g i ∧ e (i+t+t) + e i = 2*e (i+t)

/-- At odd terms the quotient eventually dominates every fixed multiple of the preceding gcd.
For a route to this estimate, look for prime factors much larger than the square root
in a short arithmetic progression of earlier moduli congruent modulo the half-period. -/
def H3 : Prop :=
  ∀ (R u M t : ℕ), 4 ≤ R → 0 < u → 0 < t →
    (∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1) →
    (∀ k ≥ M+1, sequence R u (2*k) < sequence R u (2*(k+t))) →
    ∀ A : ℕ, ∃ B : ℕ, ∀ i ≥ B,
      A * (sequence R u (2*i)).gcd (2*i+2) < sequence R u (2*i+1)

/-- Exclude arbitrarily long stretches with a periodic word of nontrivial even
divisors and only additions on the odd steps. -/
def H4 : Prop :=
  ∀ (R u M t : ℕ), 4 ≤ R → 0 < u → 0 < t →
    (∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1) →
    (∀ L : ℕ, ∃ m ≥ M+1, ∀ i, m ≤ i → i ≤ m+L →
      2 ≤ (sequence R u (2*i)).gcd (2*i+2) ∧
        (sequence R u (2*(i+t))).gcd (2*(i+t)+2) = (sequence R u (2*i)).gcd (2*i+2) ∧
        sequence R u (2*(i+t+t)) + sequence R u (2*i) = 2*sequence R u (2*(i+t))) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 R u T N M hr hu hT hEven hNM per ev od _
  obtain ⟨t, rfl⟩ := hEven
  let e := fun k => sequence R u (2*k)
  let b := fun k => sequence R u (2*k+1)
  let g := fun k => (e k).gcd (2*k+2)
  have add : ∀ k ≥ M, e (k+1) = b k + 2*k+3+R := by
    intro k hk
    dsimp [e,b]
    rw [show 2*(k+1) = 2*k+1+1 by omega,
        OMA.S_oeis_a262922.sequence.eq_2 R u (2*k+1), if_pos (od k hk)]
    omega
  have grow : ∀ k ≥ M+1, 2*k ≤ e k := by
    intro k hk
    have h := add (k-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    omega
  have inc : ∀ k ≥ M+1, e k < e (k+t) := by
    apply rises (by omega) grow
    intro k hk
    have hh := per (2*(k-1)+1) (by omega)
    rw [show 2*(k-1)+1+(t+t) = 2*(k+t-1)+1 by omega,
        od (k+t-1) (by omega), od (k-1) (by omega)] at hh
    rw [show 2*(k+t-1)+1+1+(t+t) = 2*(k+t+t) by omega,
        show 2*(k+t-1)+1+1 = 2*(k+t) by omega,
        show 2*(k-1)+1+1+(t+t) = 2*(k+t) by omega,
        show 2*(k-1)+1+1 = 2*k by omega] at hh
    simpa only [ne_eq, not_true_eq_false, false_or] using hh
  apply h4 R u M t hr hu (by omega) od
  suffices hstep : (∀ i ≥ M+1, (g i = 1 ∧ b i = e i + 2*i+2+R ∧ g (i+1) ≠ 1 ∧ b (i+t) ≤ b i) ∨
      (2 ≤ g i ∧ e i = g i * b i)) by
    have res := h1 R (M+1) t e b g (by omega) (fun i hi => ⟨grow i hi, inc i hi⟩)
      (fun i hi => add i (by omega)) hstep (h3 R u M t hr hu (by omega) od inc)
    refine h2 R (M+1) t e b g (by omega) inc (fun i hi => add i (by omega)) ?_ res
    intro i hi hg
    exact ((hstep i hi).resolve_left (by intro h; omega)).2
  intro k hk
  by_cases h : g k = 1
  · left
    have x : b k = e k + 2*k+2+R := by
      dsimp [b]
      rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2*k), if_pos h]
      dsimp [e]
      omega
    have no2 : ¬ 2 ∣ e k := by
      intro he
      have hd : 2 ∣ g k := Nat.dvd_gcd he (by omega)
      omega
    have y := add k (by omega)
    have hd : 2 ∣ g (k+1) := Nat.dvd_gcd (by omega : 2 ∣ e (k+1)) (by omega)
    refine ⟨h, x, by omega, ?_⟩
    dsimp [b]
    rw [show 2*(k+t)+1 = 2*k+1+(t+t) by omega]
    exact (ev k (by omega)).resolve_left (not_not.mpr h)
  · right
    have hp : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
    refine ⟨by omega, ?_⟩
    change _ = _ * sequence R u (2*k+1)
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2*k), if_neg h]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

end OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2
