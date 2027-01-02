import OMAReductions.R_OeisA219838_conjecture_1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @parton69
-- Source: https://oeis.org/A219838 (first conjecture)
-- Credit: Formal Conjectures, @johnbeard (initial split), @thread3d (#254425).
-- The quotient test below is Bolton Bailey's lucas_primality in Mathlib.
-- For x = 2313, the predecessor of the candidate factors over primes ≤ 2003.

namespace OMA.Partition219838

private abbrev N : ℕ := 53497216203163119346681
private def fs : List ℕ := [2,2,2,3,3,5,7,17,19,41,97,127,257,449,563,2003]

private def binary : ℕ → ℕ → ZMod N
  | 0, _ => 1
  | t+1, e =>
    let v := binary t (e / 2)
    if e % 2 = 0 then v * v else v * v * 13

private lemma correct (t e : ℕ) (h : e < 2^t) :
    binary t e = (13 : ZMod N)^e := by
  induction t generalizing e with
  | zero =>
    have : e = 0 := by rw [pow_zero] at h; omega
    subst e
    simp [binary]
  | succ t ih =>
    rw [pow_succ] at h
    have hh := ih (e / 2) (by omega)
    simp only [binary, hh]
    split
    · rw [← sq, ← pow_mul, show e / 2 * 2 = e by omega]
    · rw [← sq, ← pow_mul, ← pow_succ, show e / 2 * 2 + 1 = e by omega]

private lemma divides (q : ℕ) (hq : q.Prime) (l : List ℕ)
    (hp : ∀ p ∈ l, Nat.Prime p) (h : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one (by simpa using h))).elim
  | cons a l ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | hl
    · have hpa := hp a (by simp)
      have := ((Nat.dvd_prime hpa).mp ha).resolve_left hq.ne_one
      simp [this]
    · exact List.mem_cons_of_mem _ (ih (fun p h' => hp p (List.mem_cons_of_mem _ h')) hl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem primeN : N.Prime := by
  have hn : N - 1 < 2^80 := by decide
  apply lucas_primality N (13 : ZMod N)
  · rw [← correct 80 _ hn]
    decide +kernel
  · intro q hq hd
    have he : N - 1 = fs.prod := by decide +kernel
    rw [he] at hd
    have pf : fs.all (fun p => decide p.Prime) = true := by decide +kernel
    have hm := divides q hq fs (fun p h => of_decide_eq_true (List.all_eq_true.mp pf p h)) hd
    have check : fs.all (fun r => decide (binary 80 ((N-1)/r) ≠ 1)) = true := by
      decide +kernel
    rw [← correct 80 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]
    exact of_decide_eq_true (List.all_eq_true.mp check q hm)

end OMA.Partition219838

theorem OMA.solution : OMA.R_OeisA219838_conjecture_1_R1_H2_R1.H1 := by
  intro n _ hn
  subst n
  unfold OeisA219838.a
  apply Finset.card_pos.mpr
  refine ⟨2313, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩⟩
  exact OMA.Partition219838.primeN
