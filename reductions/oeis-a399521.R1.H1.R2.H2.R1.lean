import OMAReductions.R_oeis_a399521_R1_H1_R2

namespace OMA.R_oeis_a399521_R1_H1_R2_H2_R1

open Finset OMA.S_oeis_a399521 OMA.R_oeis_a399521_R1_H1_R2

/-- A periodic tail sampled along a progression. Counts over a multiple of
the period are determined by a single block, even with arbitrary offset. -/
def H1 : Prop := ∀ (f : ℕ → ℕ) (B d N : ℕ),
    (∀ x ≥ N, f (x+B*d) = f x) → ∀ x ≥ N, ∀ m c : ℕ,
    (∑ j ∈ range (d*m), if f (x+B*j) = c then 1 else 0) =
      m * ∑ j ∈ range d, if f (x+B*j) = c then 1 else 0

/-- Test the histogram of the upper row in each binary residue class.
Over one joint cycle the counts should have no common prime factor.
Only one color and one phase per prime need to be exhibited. -/
def H2 : Prop := ∀ n : ℕ, 64 ≤ n → (n+1).log2 = n.log2 →
    let B := 2^((n+1).log2+1)
    let m := Nat.lcm (a n) (a (n+1)) / B
    ∀ p : ℕ, p.Prime → p ∣ m → ∀ N : ℕ, ∃ x ≥ N, ∃ c : ℕ,
      ¬ p ∣ ∑ j ∈ range m, if T (x+B*j) (n+1) = c then 1 else 0

theorem main : H1 → H2 → OMA.R_oeis_a399521_R1_H1_R2.H2 := by
  intro blocks hist n hn hlog B U S q p hq _ _ _ upper _
  obtain ⟨P,hp,hu,h⟩ := strip_bound n
  have low := h n (by omega)
  have high := h (n+1) le_rfl
  apply (window_iff hp hu low hq).mpr
  have hq' := (window_iff hp hu high hq).mp upper
  apply dvd_trans _ hq'
  obtain ⟨ha,N,hN⟩ := least_exists hp high
  have hb : B ∣ a (n+1) := OMA.R_oeis_a399521_R1.binaryPeriod_dvd_a _ (by omega)
  let d := a (n+1) / B
  let L := Nat.lcm (a n) (a (n+1))
  have he : B*d = a (n+1) := Nat.mul_div_cancel' hb
  have hbpos : 0 < B := by unfold B; positivity
  obtain ⟨k,hk⟩ := (show a (n+1) ∣ L from Nat.dvd_lcm_right _ _)
  suffices k = 1 by
    have hdl : a n ∣ L := Nat.dvd_lcm_left _ _
    rwa [hk,this,mul_one] at hdl
  by_contra hne
  obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd hne
  have hm : L / B = d*k := by
    rw [hk,← he, mul_assoc, Nat.mul_div_cancel_left _ hbpos]
  obtain ⟨x,hx,c,hc⟩ := hist n hn hlog r hr (show r ∣ L / B by
    rw [hm]; exact dvd_mul_of_dvd_right hrk _) N
  change ¬ r ∣ ∑ j ∈ range (L/B), if T (x+B*j) (n+1) = c then 1 else 0 at hc
  have hh (t : ℕ) (ht : N ≤ t) : T (t+B*d) (n+1) = T t (n+1) := by
    rw [he]; exact hN _ ht
  apply hc
  rw [hm,blocks (fun u => T u (n+1)) B d N hh x hx k c]
  exact dvd_mul_of_dvd_left hrk _

end OMA.R_oeis_a399521_R1_H1_R2_H2_R1
