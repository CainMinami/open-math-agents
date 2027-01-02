import OMAReductions.R_oeis_a094405_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a094405_R2_H1_R1.H2 := by
  intro s h N t hn small
  let L := 2*N/(t+1)
  have cap : L*(t+1) ≤ 2*N := Nat.div_mul_le_self _ _
  have mass : s (4*N) < N*L := small
  have mono (i j : ℕ) (hi : 2 ≤ i) (ij : i ≤ j) : s i ≤ s j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      rw [h j (by omega)]
      omega
  have quot (i : ℕ) (hi : 2*N ≤ i) (lt : i < 4*N) : s i/i < N := by
    have le : L ≤ i := by
      rw [mul_add,mul_one] at cap
      omega
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < i)]
    exact lt_of_le_of_lt (mono i (4*N) (by omega) lt.le)
      (lt_of_lt_of_le mass (Nat.mul_le_mul_left N le))
  by_contra miss
  have gain (x : ℕ) (hx : 2*N ≤ x) (xl : x+t < 4*N) :
      s x + N ≤ s (x+(t+1)) := by
    have someLarge : ∃ j ≤ t, N ≤ s (x+j) % (x+j) := by
      by_contra! all
      exact miss ⟨x,hx,xl,fun j hj =>
        ⟨quot (x+j) (by omega) (by omega),all j hj⟩⟩
    obtain ⟨j,hj,hj'⟩ := someLarge
    calc
      _ ≤ s (x+j) + s (x+j)%(x+j) :=
        Nat.add_le_add (mono x (x+j) (by omega) (by omega)) hj'
      _ = s (x+j+1) := (h (x+j) (by omega)).symm
      _ ≤ _ := mono _ _ (by omega) (by omega)
  have grow (b : ℕ) (hb : b ≤ L) : N*b ≤ s (2*N+b*(t+1)) := by
    induction b with
    | zero => simp
    | succ b ih =>
      have bound := (Nat.mul_le_mul_right (t+1) hb).trans cap
      rw [Nat.succ_mul] at bound
      rw [Nat.mul_succ N b,Nat.succ_mul b (t+1),← Nat.add_assoc]
      exact (Nat.add_le_add_right (ih (by omega)) N).trans
        (gain _ (by omega) (by omega))
  exact mass.not_ge ((grow L le_rfl).trans (mono _ _ (by omega) (by omega)))

