import OMAReductions.R_oeis_a163846_R1_H2_R1

/-!
# Class changes in Sun's graph

The residue argument works for every admissible pair about a prime center.
If the reflected prime is not 3, the three nonzero residues must agree.
The two small centers 5 and 7 have the exceptional edges 5 → 7 and 7 → 11.
-/

-- Step oeis-a163846.R1.H2.R1.H1
-- Credit: @sashaMSU
-- Source: the reflection criterion in the parent reduction by @thatoneguy006

open OMA.S_oeis_a163846

private lemma reflected {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (big : 3 < p) (pq : p < q) (hr : (2*p-q).Prime) :
    (¬ (C p ↔ C q) ↔ 7 < p ∧ q + 3 = 2*p) := by
  have pm := hp.eq_one_or_self_of_dvd 3
  have qm := hq.eq_one_or_self_of_dvd 3
  have rm := hr.eq_one_or_self_of_dvd 3
  have po := hp.eq_one_or_self_of_dvd 2
  have qo := hq.eq_one_or_self_of_dvd 2
  have low := hr.two_le
  unfold C
  omega

theorem OMA.solution : OMA.R_oeis_a163846_R1_H2_R1.H1 := by
  rintro p q ⟨hp, hq, big, qbig, _⟩ eq
  let S := {r : ℕ | r.Prime ∧ p < r ∧ r < 2*p ∧ (2*p-r).Prime}
  change sInf S = q at eq
  have nonempty : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at eq
    omega
  have h : q ∈ S := eq ▸ Nat.sInf_mem nonempty
  exact reflected hp hq big h.2.1 h.2.2.2

