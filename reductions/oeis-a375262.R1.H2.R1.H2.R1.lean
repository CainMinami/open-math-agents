import OMAReductions.R_oeis_a375262_R1_H2_R1
import Mathlib

/-!
# Separating prime coordinates outside {2,3,5,7}

Credit: @TheBeems. Source: https://oeis.org/A375262 and
https://mathoverflow.net/questions/476578 (squarefree variant).

H1 only concerns a fixed rank-four group. H2 concerns one outside
prime at a time, with either sign and no prescribed exact value.
The cutoff for the next factor is chosen after seeing the support
of the previous one. Both arithmetic assertions remain open.
-/

namespace OMA.R_oeis_a375262_R1_H2_R1_H2_R1

private def unit4 (x : ℚ) : Prop :=
  ∃ a b c d : ℤ, x = (2:ℚ)^a * 3^b * 5^c * 7^d

private def valP (s : Finset ℕ) : ℚ :=
  ∏ q ∈ s, (((q : ℚ) + 1) / ((q : ℚ) - 1))

private def above (B : ℕ) (s : Finset ℕ) : Prop :=
  ∀ q ∈ s, q.Prime ∧ B ≤ q

private def liftable (x : ℚ) : Prop :=
  ∀ (e : ℚ), 1 < e → ∀ B : ℕ, ∃ s : Finset ℕ,
    above B s ∧ 1 ≤ valP s ∧ valP s < e ∧ unit4 (x / valP s)

private theorem unit_mul {x y : ℚ} (hx : unit4 x) (hy : unit4 y) : unit4 (x*y) := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  obtain ⟨i,j,k,l,rfl⟩ := hy
  refine ⟨a+i,b+j,c+k,d+l,?_⟩
  rw [zpow_add₀ (by norm_num : (2:ℚ) ≠ 0), zpow_add₀ (by norm_num : (3:ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (5:ℚ) ≠ 0), zpow_add₀ (by norm_num : (7:ℚ) ≠ 0)]
  ring

private theorem trivial_lift {x : ℚ} (hx : unit4 x) : liftable x := by
  intro e he B
  refine ⟨∅, by simp [above], by simp [valP], by simpa [valP] using he, ?_⟩
  simpa [valP] using hx

private theorem join {B : ℕ} {s t : Finset ℕ} (hs : above B s)
    (ht : above (max B (s.sup id + 1)) t) :
    above B (s ∪ t) ∧ valP (s ∪ t) = valP s * valP t := by
  have hb (q : ℕ) (hq : q ∈ t) := max_le_iff.mp (ht q hq).2
  constructor
  · intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact hs q h
    · exact ⟨(ht q h).1, (hb q h).1⟩
  · have hd : Disjoint s t := by
      apply Finset.disjoint_left.mpr
      intro q hq h
      have hle : q ≤ s.sup id := Finset.le_sup (f := id) hq
      have := (hb q h).2
      omega
    unfold valP
    rw [Finset.prod_union hd]

private theorem lift_mul (x y : ℚ) (hx : liftable x) (hy : liftable y) :
    liftable (x*y) := by
  intro e he B
  obtain ⟨s, hs, ha, hb, hu⟩ := hx e he B
  have hp : 0 < valP s := by linarith
  obtain ⟨t, ht, hc, hd, hv⟩ := hy (e / valP s) ((one_lt_div hp).mpr hb)
    (max B (s.sup id + 1))
  obtain ⟨hf, hg⟩ := join hs ht
  refine ⟨s ∪ t, hf, ?_⟩
  rw [hg]
  refine ⟨one_le_mul_of_one_le_of_one_le ha hc, ?_, ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hp).mp hd
  · rw [show x*y / (valP s * valP t) = (x / valP s)*(y / valP t) by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring]
    exact unit_mul hu hv

private theorem positive_rat_of_primes (W : ℚ → Prop) (hone : W 1)
    (hmul : ∀ x y : ℚ, W x → W y → W (x * y))
    (hprime : ∀ p : ℕ, p.Prime → W (p : ℚ) ∧ W ((p : ℚ)⁻¹))
    (r : ℚ) (hr : 0 < r) : W r := by
  have hList (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
      W (l.prod : ℚ) ∧ W ((l.prod : ℚ)⁻¹) := by
    induction l with
    | nil => simpa using And.intro hone hone
    | cons p l ih =>
      obtain ⟨hp, hpi⟩ := hprime p (hl p (by simp))
      obtain ⟨ht, hti⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
      simpa only [List.prod_cons, Nat.cast_mul, mul_inv_rev] using
        And.intro (hmul _ _ hp ht) (hmul _ _ hti hpi)
  have hNat (n : ℕ) (hn : n ≠ 0) : W (n : ℚ) ∧ W ((n : ℚ)⁻¹) := by
    simpa only [Nat.prod_primeFactorsList hn] using
      hList n.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr.le
  have hn : r.num.natAbs ≠ 0 := by
    intro hz
    have hzero : r.num = 0 := by
      simpa [hz] using (Int.natAbs_of_nonneg hnum).symm
    exact hr.ne' (Rat.zero_iff_num_zero.mpr hzero)
  have hcast : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
  have hw := hmul _ _ (hNat _ hn).1 (hNat _ r.den_ne_zero).2
  rw [hcast, ← div_eq_mul_inv, Rat.num_div_den] at hw
  exact hw

/-- Exact small four-prime units on arbitrary tails. -/
def H1 : Prop :=
  ∀ u : ℚ, unit4 u → 1 < u → u < 101/100 → ∀ B : ℕ,
    ∃ t : Finset ℕ, above B t ∧ u = valP t

/-- Each individual signed prime coordinate occurs on arbitrary tails
with products arbitrarily close to 1, modulo four-prime units.
For primes in the basis the empty product suffices. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → liftable (p : ℚ) ∧ liftable ((p : ℚ)⁻¹)

theorem main : H1 → H2 → OMA.R_oeis_a375262_R1_H2_R1.H2 := by
  intro hcore hprime P hP _ r hr hrP
  have hOne : liftable 1 := trivial_lift ⟨0,0,0,0, by norm_num⟩
  have hw := positive_rat_of_primes liftable hOne lift_mul hprime r (by linarith)
  obtain ⟨s, hs, ha, hb, hu⟩ := hw r hr P
  have hp : 0 < valP s := by linarith
  have hc : (300:ℚ) < P := by exact_mod_cast hP
  have hr' : r < 101/100 := by
    apply hrP.trans
    apply (div_lt_iff₀ (by linarith : 0 < (P:ℚ)-1)).mpr
    linarith
  have hsmall : r / valP s < 101/100 := by
    apply (div_lt_iff₀ hp).mpr
    linarith
  obtain ⟨t, ht, he⟩ := hcore _ hu ((one_lt_div hp).mpr hb) hsmall
    (max P (s.sup id + 1))
  obtain ⟨hf, hg⟩ := join hs ht
  refine ⟨s ∪ t, hf, ?_⟩
  change r = valP (s ∪ t)
  rw [hg, mul_comm, ← he, div_mul_cancel₀ _ hp.ne']

end OMA.R_oeis_a375262_R1_H2_R1_H2_R1
