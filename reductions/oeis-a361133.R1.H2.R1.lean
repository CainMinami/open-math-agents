import OMAReductions.R_oeis_a361133_R1
import Mathlib

-- Reduction oeis-a361133.R1.H2.R1 of step oeis-a361133.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_oeis_a361133_R1_H2_R1

-- Source: https://oeis.org/A361133, David James Sycamore.
-- We use the first-multiple and greedy comparison results of the parent
-- reduction (https://github.com/lefttosolve2/open-math-agents/pull/295310).
open OMA.S_oeis_a361133 OMA.R_oeis_a361133_R1

/-- A weak consequence of the prime number theorem: the relative gap
below 2*3^k can be made arbitrarily small. -/
def H1 : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ k p : ℕ, p.Prime ∧ p < 2*3^k ∧
    D * (2*3^k - p) < 2*3^k

/-- Selector estimate only at record ratios, and only for odd numbers
whose part prime to three is composite. A single sufficiently large
selection on a prime from that part suffices. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ j < n+3, a j ≠ v) ∧
      AllowedByDivisibility (a n) (a (n+1)) (a (n+2)) v} (a (n+3))) →
    ∃ L : ℕ, ∀ k q i : ℕ, L < q → q.Prime → 3^k < q → q < 2*3^k →
      (∀ e ≤ k, ∀ p : ℕ, p.Prime → 3^e*p < 2*3^k → 3^e*p ≤ q) →
      (∀ j < i, ¬ q ∣ a j) → q ∣ a i →
      ∀ e u : ℕ, ¬ 2 ∣ u → ¬ 3 ∣ u → 1 < u → ¬ u.Prime →
        q < 3^e*u → 3^e*u < 2*3^k →
          ∃ p n : ℕ, p ∣ u ∧ n+3 < i ∧
            IsGreatest {d : ℕ | InPrimeDifference (a n) (a (n+2)) d} p ∧
            3 * (2*3^k) ≤ a (n+3)

/-- First crossing of a relative threshold. Every prime at an earlier
scale, even after multiplying up to this scale, falls below the record. -/
theorem record_prime (h : H1) (B : ℕ) :
    ∃ k q : ℕ, B < q ∧ q.Prime ∧ 3^k < q ∧ q < 2*3^k ∧
      ∀ e ≤ k, ∀ p : ℕ, p.Prime → 3^e*p < 2*3^k → 3^e*p ≤ q := by
  classical
  let D := B+2
  have hD : 2 ≤ D := by omega
  let good := fun k : ℕ => ∃ p : ℕ, p.Prime ∧ p < 2*3^k ∧ D*(2*3^k-p) < 2*3^k
  have hex : ∃ k, good k := h D hD
  let k := Nat.find hex
  obtain ⟨r,hr,hlt,hgap⟩ : good k := Nat.find_spec hex
  let R := 2*3^k
  change r < R at hlt
  change D*(R-r) < R at hgap
  have hb : B < r := by
    have hg := Nat.mul_le_mul_left (B+1) (show 1 ≤ R-r by omega)
    dsimp [D] at hgap
    nlinarith [Nat.sub_add_cancel hlt.le]
  have hhalf : 3^k < r := by
    have hu := lt_of_le_of_lt (Nat.mul_le_mul_right _ hD) hgap
    dsimp [R] at hu
    omega
  let q := Nat.findGreatest Nat.Prime (R-1)
  have hrq : r ≤ q := Nat.le_findGreatest (by omega) hr
  have hq : q.Prime := Nat.findGreatest_spec (by omega : r ≤ R-1) hr
  have hqr : q < R := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  refine ⟨k,q,hb.trans_le hrq,hq,hhalf.trans_le hrq,hqr,?_⟩
  intro e he p hp hm
  change 3^e*p < R at hm
  by_cases hz : e = 0
  · subst e
    simp only [pow_zero, one_mul] at hm ⊢
    exact Nat.le_findGreatest (by omega) hp
  have hscale : R = 3^e*(2*3^(k-e)) := by
    dsimp [R]
    rw [show 3^k = 3^e*3^(k-e) by rw [← pow_add, Nat.add_sub_of_le he]]
    ring
  have hn := Nat.find_min hex (by omega : k-e < k)
  have hs : p < 2*3^(k-e) := Nat.lt_of_mul_lt_mul_left (hm.trans_eq hscale)
  have hlarge : 2*3^(k-e) ≤ D*(2*3^(k-e)-p) :=
    le_of_not_gt fun ht => hn ⟨p,hp,hs,ht⟩
  have hs' : R ≤ D*(R-3^e*p) := by
    calc
      R = 3^e*(2*3^(k-e)) := hscale
      _ ≤ 3^e*(D*(2*3^(k-e)-p)) := Nat.mul_le_mul_left _ hlarge
      _ = D*(R-3^e*p) := by rw [mul_left_comm, Nat.mul_sub, ← hscale]
  by_contra! hh
  have hd : R-3^e*p ≤ R-r := by omega
  exact hgap.not_ge (hs'.trans (Nat.mul_le_mul_left D hd))

/-- Classification inside a record gap, independent of the greedy rule. -/
lemma gap_factor {k q m : ℕ} (hl : 3^k < q)
    (rec : ∀ e ≤ k, ∀ p : ℕ, p.Prime → 3^e*p < 2*3^k → 3^e*p ≤ q)
    (hm : q < m) (hR : m < 2*3^k) (ho : ¬ 2 ∣ m) :
    ∃ e u : ℕ, m = 3^e*u ∧ ¬ 2 ∣ u ∧ ¬ 3 ∣ u ∧ 1 < u ∧ ¬ u.Prime := by
  obtain ⟨e,u,h3,hmu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) 3 (by decide)
  have hu : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega] at hmu
    omega
  have he : e ≤ k := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (show k+1 ≤ e by omega)
    rw [pow_succ] at hpow
    have := Nat.mul_le_mul_left (3^e) hu
    nlinarith
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) he
  refine ⟨e,u,hmu,fun hd => ho (hmu ▸ dvd_mul_of_dvd_right hd _),h3,?_,?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_left (3^e) h
    omega
  · intro hp
    rw [hmu] at hm hR
    exact hm.not_ge (rec e he u hp hR)

theorem main : H1 → H2 → OMA.R_oeis_a361133_R1.H2 := by
  intro near select a h0 h1 h2 rule B
  obtain ⟨L,hs⟩ := select a h0 h1 h2 rule
  obtain ⟨k,q,hb,hq,hlo,hhi,record⟩ := record_prime near (B+L)
  obtain ⟨_,_,_,_,starts,_⟩ := firstMultiples
  obtain ⟨i,⟨_,fresh⟩,hit⟩ := starts (a := a) ⟨h0,h1,h2,rule⟩ hq
  refine ⟨i,q,2*3^k,by omega,hq,fresh,hit,hhi,by omega,dvd_mul_right _ _,?_,?_,?_⟩
  · intro p hp hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)
  · intro p hl hr hp
    have := record 0 (by omega) p hp (by simpa using hr)
    simp at this
    omega
  · intro m hm hr ho
    obtain ⟨e,u,hmu,hu,h3,hu1,huP⟩ := gap_factor hlo record hm hr ho
    rw [hmu] at hm hr ⊢
    obtain ⟨p,n,hpu,hni,ht,ha⟩ :=
      hs k q i (by omega) hq hlo hhi record fresh hit e u hu h3 hu1 huP hm hr
    obtain ⟨_,_,_,_,_,triggered,_,exhaust,_⟩ := greedyRules
    have trigger := triggered (a := a) (n := n) ⟨h0,h1,h2,rule⟩ ht
    have hdiv : p ∣ 3*(3^e*u) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpu _) _
    have hpos : 0 < 3*(3^e*u) := by positivity
    obtain ⟨j,hj,hval⟩ := exhaust trigger hpos hdiv (by omega)
    exact ⟨j,hj.trans hni,hval⟩

end OMA.R_oeis_a361133_R1_H2_R1
