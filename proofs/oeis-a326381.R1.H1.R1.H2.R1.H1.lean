import OMAReductions.R_oeis_a326381_R1_H1_R1_H2_R1

/-! For the prime case of @RicoMinovo's formulation, two-digit
repdigits are excluded by divisibility. Only small bases remain. -/
namespace SmallBases
open Finset OMA.S_oeis_a326381

def count (p : ℕ) :=
  ((Icc 2 24).filter fun b => (Nat.digits b p).toFinset.card = 1).card

section
local instance (priority := 2000) (p : ℕ) : Decidable p.Prime := Nat.decidablePrime' p

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem cert : ∀ i : Fin 300, (301+i.val).Prime → count (301+i.val) ≠ 2 := by
  decide +kernel
end

theorem short (p : ℕ) (hl : 300 < p) (hu : p ≤ 600) (hp : p.Prime) :
    beta p = count p := by
  unfold beta count
  congr 1
  ext b
  simp only [mem_filter, mem_Icc]
  refine ⟨fun ⟨⟨a,c⟩,h⟩ => ⟨⟨a,?_⟩,h⟩,fun ⟨⟨a,c⟩,h⟩ => ⟨⟨a,by omega⟩,h⟩⟩
  by_contra! hbig
  have pos : 0 < p / b := Nat.div_pos (by omega) (by omega)
  have lt : p / b < b := (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
  rw [Nat.digits_eq_cons_digits_div a hp.ne_zero, Nat.digits_of_lt b _ pos.ne' lt] at h
  have eq : p % b = p / b := by
    by_contra ne
    simp [card_pair ne] at h
  have dv : b+1 ∣ p := by
    refine ⟨p/b,?_⟩
    have e := Nat.mod_add_div p b
    rw [eq] at e
    rw [add_mul, one_mul, add_comm]
    exact e.symm
  rcases (Nat.dvd_prime hp).mp dv with e | e <;> omega

end SmallBases

open SmallBases in
theorem OMA.solution : OMA.R_oeis_a326381_R1_H1_R1_H2_R1.H1 := by
  rintro p hl hu ⟨hp,_,h⟩
  have hc := cert ⟨p-301, by omega⟩
  dsimp only at hc
  rw [show 301+(p-301) = p by omega] at hc
  rw [short p hl hu hp, hp.divisors, Finset.card_pair hp.ne_one.symm] at h
  norm_num at h
  exact (hc hp (by exact_mod_cast h)).elim


