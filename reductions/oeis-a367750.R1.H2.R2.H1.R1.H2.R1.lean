import OMAReductions.R_oeis_a367750_R1_H2_R2_H1_R1

/-!
All positive multiples of six are reached by the walk. If such a
multiple follows a prime q, it must be divisible by q and at most q^2.
This excludes prime predecessors for sufficiently large values supported
on the primes below p.

It therefore suffices to find one such value whose predecessor avoids p.
At that pair the selector for the least unused multiple must be p.
The remaining condition concerns divisibility of predecessors only.
-/

namespace OMA.R_oeis_a367750_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a367750 (terms lnm a)
open OMA.R_oeis_a367750_R1_H2_R2

/-- Occurrence of multiples of six with an upper bound after a prime. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → 6 ∣ N →
    ∃ k : ℕ, (terms k).headD 0 = N ∧
      (((terms k).tail.headD 0).Prime →
        (terms k).tail.headD 0 ∣ N ∧ N ≤ (terms k).tail.headD 0 * (terms k).tail.headD 0)

/-- Some large number with precisely the smaller primes as factors
never immediately follows a multiple of p. -/
def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime →
    ∃ N : ℕ, p*p < N ∧ (∀ q : ℕ, q.Prime → (q ∣ N ↔ q < p)) ∧
      ∀ k : ℕ, (terms k).headD 0 = N → ¬ p ∣ (terms k).tail.headD 0

lemma novel_eq {p : ℕ} (hp : p.Prime) {l : List ℕ} (h : p ∉ l) : lnm l p = p := by
  have hs := least_novel_spec l hp.pos
  exact le_antisymm (Nat.sInf_le (s := {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l})
    (show p ∈ {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l} from ⟨hp.pos, dvd_refl _, h⟩))
    (Nat.le_of_dvd hs.1 hs.2.1)

lemma choose_here {p i j : ℕ} (hp : p.Prime) (hi : ¬p ∣ i)
    (hj : ∀ q : ℕ, q.Prime → (q ∣ j ↔ q < p)) :
    sInf {q : ℕ | q.Prime ∧ ¬q ∣ i*j} = p := by
  let S := {q : ℕ | q.Prime ∧ ¬q ∣ i*j}
  have hm : p ∈ S := ⟨hp, fun h =>
    (hp.dvd_mul.mp h).elim hi (fun h' => (lt_irrefl p) ((hj p hp).mp h'))⟩
  obtain ⟨hq, hn⟩ := Nat.sInf_mem (show S.Nonempty from ⟨p,hm⟩)
  exact le_antisymm (Nat.sInf_le hm)
    (le_of_not_gt fun hl => hn (dvd_mul_of_dvd_right ((hj _ hq).mpr hl) _))

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 p hb hp
  obtain ⟨N,hN,hfac,hpred⟩ := h2 p hb hp
  have htwo := (hfac 2 Nat.prime_two).mpr (by omega)
  have hthree := (hfac 3 Nat.prime_three).mpr (by omega)
  obtain ⟨k,hk,hcap⟩ := h1 N (by omega) (by omega)
  by_cases hm : p ∈ terms k
  · obtain ⟨i, hi, _, ha⟩ := mem_terms_iff.mp hm
    exact ⟨i, hi, ha⟩
  have hi : ¬ ((terms k).tail.headD 0).Prime := by
    intro h
    obtain ⟨hd,hsq⟩ := hcap h
    have lt := (hfac _ h).mp hd
    exact hN.not_ge (hsq.trans (Nat.mul_le_mul lt.le lt.le))
  have hj : ¬ ((terms k).headD 0).Prime := by
    rw [hk]
    intro h
    have he := ((Nat.dvd_prime h).mp htwo).resolve_left (by decide)
    exact (by omega : False)
  have hq := choose_here hp (hpred k hk) (j := (terms k).headD 0) (by rw [hk]; exact hfac)
  refine ⟨k+3, by omega, ?_⟩
  rw [next_eq_a]
  simp only [OMA.S_oeis_a367750.next, hi, hj, false_and, if_false, hq, novel_eq hp hm]

end OMA.R_oeis_a367750_R1_H2_R2_H1_R1_H2_R1