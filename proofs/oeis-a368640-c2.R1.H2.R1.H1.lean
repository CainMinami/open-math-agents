import OMAReductions.R_oeis_a368640_c2_R1_H2_R1

namespace SieveHoles

private theorem new_residue {M b i p : ℕ} (hm : 0 < M) (hb : 0 < b)
    (hp : p.Prime) (hlt : M < p) : ∃ t : ℕ, p < b+M*t ∧ p ∣ b+M*t+i := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (M : ZMod p) ≠ 0 := fun h =>
    (not_le.mpr hlt) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let z := (-((b : ZMod p)+i))/M
  refine ⟨z.val+p, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_left (z.val+p) hm
    omega
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_self, add_zero]
    unfold z
    rw [mul_comm (M : ZMod p), div_mul_cancel₀ _ nz]
    ring

private theorem sieve (S : Finset ℕ) (N : ℕ) (init : ∀ j ∈ S, j ≤ N ∧ (3+j).Coprime 6)
    (F : Finset ℕ) (hF : ∀ i ∈ F, i ≤ N ∧ i ∉ S) :
    ∃ M b : ℕ, 0 < M ∧ 6 ∣ M ∧ 0 < b ∧ (∀ j ∈ S, (b+j).Coprime M) ∧
      ∀ k : ℕ, ∀ i ∈ F, ¬Nat.Prime (b+M*k+i) := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨6,3,by decide,dvd_refl _,by decide,fun j hj => (init j hj).2, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨hi,his⟩ := hF i (Finset.mem_insert_self ..)
    obtain ⟨M,b,hm,h6,hb,hc,old⟩ := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    obtain ⟨p,hlarge,hp⟩ := Nat.exists_infinite_primes (N+M+1)
    obtain ⟨t,ht,hd⟩ := new_residue (i := i) hm hb hp (by omega)
    refine ⟨M*p,b+M*t,Nat.mul_pos hm hp.pos,dvd_mul_of_dvd_left h6 p,by omega,?_,?_⟩
    · intro j hj
      apply Nat.Coprime.mul_right
      · rw [show b+M*t+j = b+j+M*t by omega,Nat.coprime_add_mul_left_left]
        exact hc j hj
      · rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
        intro he
        have hcast : (j : ZMod p) = (i : ZMod p) := by
          apply add_left_cancel (a := ((b+M*t : ℕ) : ZMod p))
          rw [← Nat.cast_add,← Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr he,
            (ZMod.natCast_eq_zero_iff _ _).mpr hd]
        have hjN := (init j hj).1
        have ji := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast).eq_of_lt_of_lt
          (by omega) (by omega)
        exact his (ji ▸ hj)
    · intro k j hj
      rcases Finset.mem_insert.mp hj with e | h
      · subst j
        intro hprime
        have dd : p ∣ b+M*t+M*p*k+i := by
          rw [show b+M*t+M*p*k+i = b+M*t+i+M*p*k by omega]
          exact dvd_add hd (dvd_mul_of_dvd_left (dvd_mul_left p M) k)
        have := (Nat.prime_dvd_prime_iff_eq hp hprime).mp dd
        omega
      · rw [show b+M*t+M*p*k+j = b+M*(t+p*k)+j by ring]
        exact old _ _ h

end SieveHoles

theorem OMA.solution : OMA.R_oeis_a368640_c2_R1_H2_R1.H1 := by
  intro S N init
  let F := Finset.range (N+1) \ S
  have spec (i : ℕ) : i ∈ F ↔ i ≤ N ∧ i ∉ S := by simp [F]
  obtain ⟨M,b,hm,h6,hb,hc,hf⟩ := SieveHoles.sieve S N init F (fun i hi => (spec i).mp hi)
  exact ⟨M,b,hm,h6,hb,hc,fun k i hi hs => hf k i ((spec i).mpr ⟨hi,hs⟩)⟩
