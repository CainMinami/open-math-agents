import OMAReductions.R_oeis_a097588_R1_H2_R1
import Mathlib

/-!
For each prime p in the band, a finite certificate supplies at least
34 distinct prime offsets surviving division by all primes through
35001. For any remaining composite M-q, its least prime divisor r is
above that cutoff. The quotient is odd, so q is recoverable from r
as p+(M-p-r) mod 2r with the remainder taken before adding p.
The last problem compares the number of such large divisors with
the size of the sifted set.
-/

namespace OMA.R_oeis_a097588_R1_H2_R1_H3_R2

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p ≤ 10000 →
    34 ≤ ((Ico (p+1) (8*p)).filter (fun q =>
      q.Prime ∧ (primorial p-q).Coprime (primorial 35001))).card

def H2 : Prop :=
  ∀ M p q r : ℕ, p < q → q-p < 2*r → q ≤ M → Odd (M-q) → r ∣ M-q →
    p+(M-p-r)%(2*r) = q

def H3 : Prop :=
  ∀ p q : ℕ, 1000 < p → p ≤ 10000 → q.Prime → p < q → q < 8*p →
    (primorial p-q).Coprime (primorial 35001) → ¬ (primorial p-q).Prime →
    let M := primorial p
    let r := (M-q).minFac
    q ≤ M ∧ Odd (M-q) ∧ r.Prime ∧ 35001 < r ∧ r^2 ≤ M-q ∧ q-p < 2*r

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p ≤ 10000 →
    let M := primorial p
    let S := ((Ico (p+1) (8*p)).filter (fun q =>
      q.Prime ∧ (primorial p-q).Coprime (primorial 35001)))
    34 ≤ S.card →
    ((Icc 35002 M.sqrt).filter (fun r =>
      let q := p+(M-p-r)%(2*r)
      r.Prime ∧ q ∈ S ∧ r^2 ≤ M-q ∧ (M-q).minFac = r)).card < S.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a097588_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 p hp hlo hhi
  let M := primorial p
  let S := ((Ico (p+1) (8*p)).filter (fun q =>
      q.Prime ∧ (primorial p-q).Coprime (primorial 35001)))
  let R := ((Icc 35002 M.sqrt).filter (fun r =>
      let q := p+(M-p-r)%(2*r)
      r.Prime ∧ q ∈ S ∧ r^2 ≤ M-q ∧ (M-q).minFac = r))
  have hlt : R.card < S.card := h4 p hp hlo hhi (h1 p hp hlo hhi)
  have hex : ∃ q ∈ S, (M-q).Prime := by
    by_contra! hno
    let inv := fun r : ℕ => p+(M-p-r)%(2*r)
    have hsub : S ⊆ R.image inv := by
      intro q hq
      obtain ⟨hI,hprime,hc⟩ := mem_filter.mp hq
      obtain ⟨hpq,hw⟩ := mem_Ico.mp hI
      let r := (M-q).minFac
      obtain ⟨hM,ho,hr,hgt,hsq,hgap⟩ := h3 p q hlo hhi hprime hpq hw hc (hno q hq)
      have he : inv r = q := h2 M p q r hpq hgap hM ho (Nat.minFac_dvd _)
      have hle : r ≤ M.sqrt := Nat.le_sqrt.mpr
        (by rw [← pow_two]; exact hsq.trans (Nat.sub_le _ _))
      refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨hgt,hle⟩,?_⟩,he⟩
      change r.Prime ∧ inv r ∈ S ∧ r^2 ≤ M-inv r ∧ (M-inv r).minFac = r
      rw [he]
      exact ⟨hr,hq,hsq,rfl⟩
    exact hlt.not_ge ((card_le_card hsub).trans card_image_le)
  obtain ⟨q,hq,hprime⟩ := hex
  obtain ⟨hI,hqp,_⟩ := mem_filter.mp hq
  obtain ⟨hgt,hw⟩ := mem_Ico.mp hI
  refine ⟨q,hqp.one_lt,hw,hqp,hgt,?_⟩
  intro r hr _ hsq hd
  rcases hprime.eq_one_or_self_of_dvd r hd with he|he
  · exact hr.ne_one he
  · change r = primorial p-q at he
    have := hr.two_le
    nlinarith

end OMA.R_oeis_a097588_R1_H2_R1_H3_R2
