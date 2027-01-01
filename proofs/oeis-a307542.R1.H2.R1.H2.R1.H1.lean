import OMAReductions.R_oeis_a307542_R1_H2_R1_H2_R1
import Mathlib

/-! The range `64298 < k ≤ 150000` with `k % 4 = 2`: some prime `q ≤ 331` with `q*q+q ≤ k`
has `k - q` prime. Primality of `k - q ∈ (388, 388^2]` is certified by `gcd(k - q, 388!) = 1`. -/

namespace OMA.P_oeis_a307542_R1_H2_R1_H2_R1_H1

private def F : ℕ := 4508682207753085903306433095182947384031911722872773944144168426789581674916713222766845680150131175990871151619741578051622271350584364635781884459337703308884590093075542792536690283704510529596689533150255000646753825273395055671615807101586393017842603926344426533999683062739037112515392935176769528279887056656321650011751023417742351612345569870308452578243122891095523828109480537322839465934195060371812071007357278365718033587732199274968356002458167997078605984690816456275489189990414145867207137427762243504437957646256891050509554139496991998950599655588875355813425796557011882046417526490961284300574794868633912494090300987235370709763394180164543582093925243307632163499819218453334513392028088257115673129351469207299660185600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem F_eq : Nat.factorial 388 = F := by decide +kernel

private theorem prime_of_gcd {q : ℕ} (hlo : 388 < q) (hhi : q ≤ 388^2)
    (hg : Nat.gcd q F = 1) : q.Prime := by
  by_contra hq
  have hm := Nat.minFac_prime (show q ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hq
  have hle : q.minFac ≤ 388 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have hd : q.minFac ∣ Nat.gcd q F :=
    Nat.dvd_gcd (Nat.minFac_dvd q) (F_eq ▸ Nat.dvd_factorial hm.pos hle)
  rw [hg] at hd
  exact hm.one_lt.ne' (Nat.dvd_one.mp hd)

private def L : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331]

private theorem L_prime : ∀ q ∈ L, q.Prime ∧ q ≤ 331 := by decide +kernel

private def chk (k : ℕ) : Bool :=
  L.any fun q => decide (q*q+q ≤ k) && Nat.gcd (k-q) F == 1

private def sweep : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, j => chk (4*j+2) && sweep f (j+1)

private theorem sweep_ok : ∀ f j, sweep f j = true → ∀ i, j ≤ i → i < j+f → chk (4*i+2) = true := by
  intro f
  induction f with
  | zero => intro j _ i h1 h2; omega
  | succ f ih =>
    intro j h i h1 h2
    simp only [sweep, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · exact e ▸ h.1
    · exact ih (j+1) h.2 i (by omega) (by omega)

set_option maxRecDepth 100000 in
private theorem checked : sweep 21425 16075 = true := by decide +kernel

end OMA.P_oeis_a307542_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a307542_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a307542_R1_H2_R1_H2_R1.H1 := by
  intro k hk hle h4 _
  obtain ⟨i, rfl⟩ : ∃ i, k = 4*i+2 := ⟨k/4, by omega⟩
  have hc := sweep_ok 21425 16075 checked i (by omega) (by omega)
  obtain ⟨q, hqL, hg⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨hqp, hq⟩ := L_prime q hqL
  exact ⟨q, hqp, prime_of_gcd (by omega) (by norm_num; omega) hg.2, hg.1⟩
