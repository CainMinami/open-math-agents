import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace TripleProduct

/-- Each extraction of a prime costs one factor of B and halves the size bound. -/
lemma smooth {B : ℕ} (k m : ℕ) (h0 : 0 < m) (hm : m ≤ 2^k)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ B) : m ∣ B^k := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero] at hm ⊢
    exact (show m = 1 by omega) ▸ dvd_refl _
  | succ k ih =>
    by_cases h1 : m = 1
    · simp [h1]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hb := h p hp hd
    obtain ⟨r,rfl⟩ := hd
    rw [pow_succ'] at hm ⊢
    have hr : r ≤ 2^k := by
      have := (Nat.mul_le_mul_right r hp.two_le).trans hm
      omega
    exact mul_dvd_mul hb (ih r (Nat.pos_of_mul_pos_left h0) hr
      (fun q hq hqr => h q hq (hqr.trans (dvd_mul_left r p))))

set_option maxHeartbeats 2000000 in
lemma check : ∀ i : Fin 742, let m := (743+i.val).descFactorial 3
    0 < m ∧ m ≤ 2^32 ∧ ¬m ∣ 2310^32 := by
  decide +kernel

end TripleProduct

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _ hf
  have hc := TripleProduct.check ⟨n-743, by omega⟩
  dsimp only at hc
  rw [show 743+(n-743) = n by omega] at hc
  refine hc.2.2 (TripleProduct.smooth 32 _ hc.1 hc.2.1 ?_)
  intro p hp hd
  have hlt : p < 13 := by
    by_contra! h
    have := (Nat.factorial_le h).trans ((Nat.le_of_dvd hc.1 (hf p hp hd)).trans hc.2.1)
    exact (by decide : ¬ Nat.factorial 13 ≤ 2^32) this
  interval_cases p <;> first | decide | exact absurd hp (by decide)


