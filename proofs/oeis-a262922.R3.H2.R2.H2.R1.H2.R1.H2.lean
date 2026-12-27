import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1


open OMA.S_oeis_a262922 in
private theorem recurrence_step262922 (R u n : ℕ) :
    sequence R u (n + 1) =
      if (sequence R u n).gcd (n + 2) = 1 then sequence R u n + (n + 2) + R
      else sequence R u n / (sequence R u n).gcd (n + 2) := by
  rfl

/-!
A262922, period-four split by @Deathtr0yer. The two possible positions
of the exceptional even step are treated by the same argument. The common
lemmas are shared with
sibling oeis-a262922.R3.H2.R2.H2.R1.H3.R1.H2 by the same contributor.
Each file specializes them to the indexing of its own branch.
-/

namespace A262922Four

open OMA.S_oeis_a262922

/-- After three additions the next division must use an even gcd.
The growth condition allows the post-division value to fall by at most
seven. A division by two then forces another division by two, and when
these are excluded the same argument applies to four. -/
theorem obstruction (R M c : ℕ) (g b : ℕ → ℕ) (hr : 4 ≤ R) (hc : c = 0 ∨ c = 2)
    (step : ∀ k ≥ M, 2 ∣ g k ∧ 0 < g k ∧ g k ∣ 4*k+c+6 ∧
      g k * b (k+1) + 6 = b k + 3*(4*k+c+6) + 3*R ∧ b k < b (k+1)+8)
    (often : ∀ K ≥ M, ∃ k ≥ K, 3 ≤ g k) : False := by
  let L := M+10*R+200
  have large (k : ℕ) (hk : L ≤ k) : 4 ≤ g k := by
    obtain ⟨he,hp,_,_,_⟩ := step k (by omega)
    by_contra! h
    have hg : g k = 2 := by omega
    obtain ⟨j,hj,hg'⟩ := often k (by omega)
    have all : ∀ i ≥ k, g i = 2 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hg
      | succ i hi ih =>
        obtain ⟨_,_,_,ha,_⟩ := step i (by omega)
        rw [ih] at ha
        obtain ⟨he',hp',_,hb,hc'⟩ := step (i+1) (by omega)
        by_contra bad
        have h4 : 4 ≤ g (i+1) := by omega
        have hh := Nat.mul_le_mul_right (b (i+1+1)) h4
        omega
    have := all j hj
    omega
  have bigger (k : ℕ) (hk : L ≤ k) : 6 ≤ g k := by
    have := large k hk
    have hd := (step k (by omega)).1
    by_contra! h
    have hg : g k = 4 := by omega
    have all : ∀ i ≥ k, g i = 4 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hg
      | succ i hi ih =>
        obtain ⟨_,_,_,ha,_⟩ := step i (by omega)
        rw [ih] at ha
        obtain ⟨he',_,_,hb,hc'⟩ := step (i+1) (by omega)
        have := large (i+1) (by omega)
        by_contra bad
        have h6 : 6 ≤ g (i+1) := by omega
        have hh := Nat.mul_le_mul_right (b (i+1+1)) h6
        omega
    -- A constant divisor four would contract a nonzero integer by four each time.
    let w (i : ℕ) : ℤ := 3*(b i : ℤ)-12*i-3*c-3*R+4
    have dec (i : ℕ) (hi : k ≤ i) : (w (i+1)).natAbs < (w i).natAbs := by
      have ha := (step i (by omega)).2.2.2.1
      rw [all i hi] at ha
      have hw : w i = 4*w (i+1) := by dsimp [w]; omega
      have hn : w (i+1) ≠ 0 := by dsimp [w]; omega
      omega
    have weak (j : ℕ) : (w (k+j)).natAbs + j ≤ (w k).natAbs := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hh := dec (k+j) (by omega)
        rw [Nat.add_assoc] at hh
        omega
    have := weak ((w k).natAbs+1)
    omega
  -- Pick a division at index 2p or 4p for a large prime p.
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (6*L+10*R+500)
  have pick : ∃ k ≥ L, 4*k+c+6 = 2*p ∨ 4*k+c+6 = 4*p := by
    obtain ⟨j,hj⟩ := hpr.odd_of_ne_two (by omega)
    rcases hc with rfl|rfl
    · exact ⟨j-1, by omega, Or.inl (by omega)⟩
    · exact ⟨p-2, by omega, Or.inr (by omega)⟩
  obtain ⟨k,hk,hkp⟩ := pick
  have hg := bigger k hk
  obtain ⟨_,_,hd,ha,hb⟩ := step k (by omega)
  have hg' : p ∣ g k := by
    by_contra bad
    have hco := (hpr.coprime_iff_not_dvd.mpr bad).symm
    rcases hkp with hh|hh <;> rw [hh] at hd
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hco.dvd_of_dvd_mul_right hd)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 4) (hco.dvd_of_dvd_mul_right hd)
      omega
  have hdiv : p ∣ b k + 3*R - 6 := by
    have h1 := hg'.trans (dvd_mul_right (g k) (b (k+1)))
    have h2 : p ∣ 4*k+c+6 := hg'.trans hd
    rw [show b k + 3*R - 6 = g k * b (k+1) - 3*(4*k+c+6) by omega]
    exact Nat.dvd_sub h1 (h2.mul_left _)
  have h3 := Nat.le_of_dvd (by omega : 0 < b k + 3*R - 6) hdiv
  have h4 := Nat.le_of_dvd (by omega : 0 < g k) hg'
  have h5 := Nat.mul_le_mul_right (b (k+1)) h4
  have h6 : 30 ≤ b (k+1) := by omega
  have h7 := Nat.mul_le_mul_right (b (k+1)) (show 2 ≤ p by omega)
  have h8 := Nat.mul_le_mul_left p h6
  omega

theorem triples (R u M c : ℕ) (hr : 4 ≤ R) (hc : c = 0 ∨ c = 2)
    (first : ∀ k ≥ M, (sequence R u (4*k+c+1)).gcd (4*k+c+3) = 1)
    (middle : ∀ k ≥ M, (sequence R u (4*k+c+2)).gcd (4*k+c+4) = 1 ∧
      sequence R u (4*k+c+3) < sequence R u (4*k+c+7))
    (last : ∀ k ≥ M, (sequence R u (4*k+c+3)).gcd (4*k+c+5) = 1)
    (often : ∀ K ≥ M, ∃ k ≥ K, 3 ≤ (sequence R u (4*k+c+4)).gcd (4*k+c+6)) :
    False := by
  let b := fun k => sequence R u (4*k+c+1)
  let g := fun k => (sequence R u (4*k+c+4)).gcd (4*k+c+6)
  have add (n : ℕ) (h : (sequence R u n).gcd (n+2) = 1) :
      sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [recurrence_step262922 R u n, if_pos h]
  have two (k : ℕ) (hk : M ≤ k) :
      sequence R u (4*k+c+3) = b k + (4*k+c+3) + R + (4*k+c+4) + R := by
    rw [add _ (middle k hk).1, add _ (first k hk)]
  refine obstruction R M c g b hr hc ?_ often
  intro k hk
  have ha : sequence R u (4*k+c+2) = b k + (4*k+c+3) + R := add _ (first k hk)
  have hb := two k hk
  have hd : sequence R u (4*k+c+4) = sequence R u (4*k+c+3) + (4*k+c+5) + R :=
    add _ (last k hk)
  have he : 2 ∣ g k := by
    apply Nat.dvd_gcd
    · by_contra bad
      have hh := Nat.dvd_gcd (by omega : 2 ∣ sequence R u (4*k+c+2))
        (by omega : 2 ∣ 4*k+c+4)
      rw [(middle k hk).1] at hh
      omega
    · omega
  have hp : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg : sequence R u (4*k+c+5) = sequence R u (4*k+c+4) / g k := by
    rw [recurrence_step262922 R u (4*k+c+4), if_neg]
    · exact show g k ≠ 1 by omega
  refine ⟨he,hp,Nat.gcd_dvd_right _ _,?_,?_⟩
  · have eq : b (k+1) = sequence R u (4*k+c+5) := by
      dsimp [b]
      rw [show 4*(k+1)+c+1=4*k+c+5 by omega]
    have div : g k ∣ sequence R u (4*k+c+4) := Nat.gcd_dvd_left _ _
    rw [eq,hg,Nat.mul_div_cancel' div]
    omega
  · have hi := (middle k hk).2
    have hh := two (k+1) (by omega)
    rw [show 4*(k+1)+c+3 = 4*k+c+7 by omega] at hh
    omega

end A262922Four

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro R u N M hr _ hM _ alt odd often
  refine A262922Four.triples R u M 2 hr (Or.inr rfl) ?_ ?_ ?_ ?_
  · intro k hk
    simpa only [show 2*(2*k+1)+1=4*k+2+1 by omega, show 2*(2*k+1)+3=4*k+2+3 by omega]
      using odd (2*k+1) (by omega)
  · intro k hk
    simpa only [show 4*(k+1)=4*k+4 by omega, show 4*k+4+2=4*k+2+4 by omega,
      show 4*k+4+1=4*k+2+3 by omega, show 4*k+4+5=4*k+2+7 by omega]
      using (alt (k+1) (by omega)).1
  · intro k hk
    simpa only [show 2*(2*k+2)+1=4*k+2+3 by omega, show 2*(2*k+2)+3=4*k+2+5 by omega]
      using odd (2*k+2) (by omega)
  · intro K hK
    obtain ⟨j,hj,hg⟩ := often (K+1) (by omega)
    refine ⟨j-1, by omega, ?_⟩
    rwa [show 4*(j-1)+2+4=4*j+2 by omega, show 4*(j-1)+2+6=4*j+4 by omega]
