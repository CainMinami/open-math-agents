import OMAReductions.R_oeis_a282459_R1_H2_R1_H2_R1_H2_R1

namespace OMA.OddQuotient6

-- The congruence and oddness leave only 112 quotients, spaced by 14.
def check (x : ℕ) : Bool :=
  [53,41,23,47,59].any fun d => (List.range 35).any fun j =>
    1 < d && d < x - 2^(j+1) && (x - 2^(j+1)) % d == 0

lemma table : ((List.range 112).all fun i => check (43730115*(1585+14*i))) = true := by
  decide +kernel

lemma sound {x : ℕ} (h : check x = true) :
    ∃ k : ℕ, 0 < k ∧ 2^k < x ∧ 1 < x - 2^k ∧ ¬ Nat.Prime (x - 2^k) := by
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
  refine ⟨j+1,by omega,by omega,by omega,?_⟩
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hj.2) with h1 | h2 <;> omega

end OMA.OddQuotient6

open OMA.OddQuotient6 in
theorem OMA.solution : OMA.R_oeis_a282459_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hdiv hr
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hdiv
  have hm : (2*n+1)%14 = 13 := by
    clear hq hdiv
    omega
  rw [hq,Nat.mul_mod] at hm
  change (9*(q%14))%14 = 13 at hm
  have ha : 1572 ≤ q := by
    by_contra! h
    have hlo : 34359739387 ≤ n := hl
    have huq : q ≤ 1571 := Nat.le_of_lt_succ h
    linarith only [hq,hlo,huq]
  have hb : q ≤ 3142 := by
    by_contra! h
    have hhi : 3143 ≤ q := h
    linarith only [hq,hu,hhi]
  rw [hq]
  clear hl hu hr hdiv hq n
  have hres : q % 14 = 3 := by
    have sm : q%14 < 14 := Nat.mod_lt _ (by decide)
    have key : ∀ i : Fin 14, 9*i.val%14 = 13 → i.val = 3 := by decide
    exact key ⟨_,sm⟩ hm
  clear hm
  have eq : q = 1585+14*((q-1585)/14) := by omega
  rw [eq]
  exact sound (List.all_eq_true.mp table ((q-1585)/14) (List.mem_range.mpr (by omega)))
