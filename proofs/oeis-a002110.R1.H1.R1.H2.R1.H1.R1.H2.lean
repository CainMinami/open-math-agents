import OMAReductions.R_oeis_a002110_R1_H1_R1_H2_R1_H1_R1
import Mathlib

private theorem force_offsets (K m a : ℕ) (hm : 0 < m) (hc : a.Coprime m)
    (L : ℕ) (hL : L ≤ m * K) :
    ∃ A B : ℕ, 0 < A ∧ m ∣ A ∧ B ≡ a [MOD m] ∧
      (∀ i ≤ K, (B + m * i).Coprime A) ∧
      ∀ h ≤ L, ¬ m ∣ h → ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B + h := by
  induction L with
  | zero =>
    refine ⟨m,a,hm,dvd_rfl,Nat.ModEq.rfl,?_,?_⟩
    · intro i _
      have he : a + m * i ≡ a [MOD m] := by
        simp
      rw [Nat.coprime_iff_gcd_eq_one, he.gcd_eq]
      exact hc
    · intro h hh hn
      exact (hn (by simp [show h = 0 by omega])).elim
  | succ L ih =>
    obtain ⟨A,B,hA,hmA,hB,hcop,hold⟩ := ih (by omega)
    by_cases hd : m ∣ L+1
    · refine ⟨A,B,hA,hmA,hB,hcop,?_⟩
      intro h hh hn
      exact hold h (by by_contra! hlt; exact hn ((show h = L+1 by omega).symm ▸ hd)) hn
    obtain ⟨u, hu, hp⟩ := Nat.exists_infinite_primes (A + m*K + 1)
    have hco : A.Coprime u := (hp.coprime_iff_not_dvd.mpr
      (fun d => (show A < u by omega).not_ge (Nat.le_of_dvd hA d))).symm
    obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder hco B (u-(L+1))
    have hu' : u ∣ x + (L+1) := by
      apply ((hy.add_right (L+1)).dvd_iff dvd_rfl).mpr
      simpa only [Nat.sub_add_cancel (show L+1 ≤ u by omega)] using (dvd_refl u)
    refine ⟨A*u,x,Nat.mul_pos hA hp.pos,hmA.trans (dvd_mul_right _ _),
      (hx.of_dvd hmA).trans hB,?_,?_⟩
    · intro i hi
      refine Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩
      · rw [Nat.coprime_iff_gcd_eq_one, (hx.add_right (m*i)).gcd_eq]
        exact hcop i hi
      · apply Nat.Coprime.symm
        apply hp.coprime_iff_not_dvd.mpr
        intro ht
        have he : m*i ≡ L+1 [MOD u] := by
          exact Nat.ModEq.add_left_cancel' x
            ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hu').symm)
        have hi' := Nat.mul_le_mul_left m hi
        have he' : m*i = L+1 := by
          change (m*i) % u = (L+1) % u at he
          rwa [Nat.mod_eq_of_lt (show m*i < u by omega), Nat.mod_eq_of_lt (by omega)] at he
        exact hd (he' ▸ dvd_mul_right m i)
    · intro h hh hn
      rcases Nat.eq_or_lt_of_le hh with rfl | hl
      · exact ⟨u,hp,dvd_mul_left _ _,hu'⟩
      obtain ⟨r,hr,hrA,hrB⟩ := hold h (by omega) hn
      exact ⟨r,hr,dvd_mul_of_dvd_left hrA _,((hx.add_right h).dvd_iff hrA).mpr hrB⟩

theorem OMA.solution : OMA.R_oeis_a002110_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro K m a hm hc
  obtain ⟨A,B,hA,hmA,hB,hcop,hcover⟩ := force_offsets K m a hm hc (m*K) le_rfl
  let C := B + A * 2
  have he : C ≡ B [MOD A] := by
    simp [C, Nat.ModEq, Nat.add_mod]
  refine ⟨A,C,hA,hmA,(he.of_dvd hmA).trans hB,?_,?_⟩
  · intro i hi
    rw [Nat.coprime_iff_gcd_eq_one, (he.add_right (m*i)).gcd_eq]
    exact hcop i hi
  intro t h hh hp
  by_contra hn
  obtain ⟨r,hr,hrA,hrB⟩ := hcover h hh hn
  have hdiv : r ∣ A*t + C + h := by
    rw [Nat.add_assoc]
    exact dvd_add (dvd_mul_of_dvd_left hrA _) (((he.add_right h).dvd_iff hrA).mpr hrB)
  have hrle := Nat.le_of_dvd hA hrA
  have hlt : r < A*t + C + h := by unfold C; omega
  exact (Nat.prime_def_lt'.mp hp).2 _ hr.two_le hlt hdiv
