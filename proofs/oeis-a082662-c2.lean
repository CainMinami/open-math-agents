import OMAStatements.S_oeis_a082662_c2

open OMA.S_oeis_a082662_c2

private theorem fits (k x : ℕ) :
    leg k x * (leg k x + 1 + 2*x) ≤ 2*k := by
  unfold leg
  exact Nat.findGreatest_spec (P := fun j => j * (j+1+2*x) ≤ 2*k) (Nat.zero_le k) (by simp)

private theorem legExact {k x j : ℕ}
    (h : j * (j+1+2*x) ≤ 2*k) (hn : 2*k < (j+1)*(j+1+1+2*x)) :
    leg k x = j := by
  have hj : j ≤ k := by nlinarith [Nat.mul_le_mul_left j (Nat.le_add_right (j+1) (2*x))]
  apply le_antisymm
  · by_contra! e
    exact (not_le.mpr hn) (le_trans (Nat.mul_le_mul e (by omega)) (fits k x))
  · unfold leg
    exact Nat.le_findGreatest hj h

private theorem nonnegChange {m s j : ℕ} (hs : s < 2 * 2^m)
    (hj : j * (j+1) ≤ 2*(2^m*s)) : 0 ≤ change (2^m*s) j := by
  unfold change
  split
  · rename_i he
    split
    · rename_i bad
      obtain ⟨d, rfl⟩ := he
      rw [← two_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at bad
      obtain ⟨⟨q, hq⟩, hn⟩ := bad
      have ho : Odd q := by
        by_contra hh
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hh
        exact hn ⟨r, by rw [hq, hr]; ring⟩
      have hd : 2^m ∣ d :=
        ((Nat.coprime_two_left.mpr ho).pow_left m).dvd_of_dvd_mul_right ⟨s, hq.symm⟩
      have dp : 0 < d := by
        by_contra! hz
        have : d = 0 := by omega
        exact hn ⟨q, by rw [hq, this]; simp⟩
      have hle := Nat.le_of_dvd dp hd
      nlinarith [Nat.mul_lt_mul_of_pos_left hs (by positivity : 0 < 2 * 2^m),
        Nat.mul_self_le_mul_self (show 2*2^m ≤ d+d by omega)]
    · exact le_rfl
  · split <;> norm_num

private theorem inward {m s : ℕ} (hs : s < 2 * 2^m)
    {x y : ℤ} (h : x.natAbs ≤ y.natAbs) :
    width (2^m*s) y ≤ width (2^m*s) x := by
  let k := 2^m*s
  have hl : leg k y.natAbs ≤ leg k x.natAbs := by
    have hb : leg k y.natAbs ≤ k := Nat.findGreatest_le _
    exact Nat.le_findGreatest hb (le_trans (Nat.mul_le_mul_left _ (by omega)) (fits k y.natAbs))
  let f := fun i => change k (i+1)
  have aux : ∀ b : ℕ, leg k y.natAbs ≤ b → b ≤ leg k x.natAbs →
      ∑ i ∈ Finset.range (leg k y.natAbs), f i ≤ ∑ i ∈ Finset.range b, f i := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih =>
      intro hu
      rw [Finset.sum_range_succ]
      apply le_add_of_le_of_nonneg (ih (by omega))
      apply nonnegChange hs
      exact le_trans (Nat.mul_le_mul hu (by omega)) (fits k x.natAbs)
  exact aux _ hl le_rfl

private theorem noDrop {k x : ℕ} (hx : x+1 < k) (hu : unimodal k) :
    width k (↑(x+1 : ℕ)) ≤ width k (↑x) := by
  obtain ⟨p, _, left, right⟩ := hu
  by_cases hp : p ≤ 0
  · exact right _ _ (by omega) (by omega) (by omega) (by omega)
  · have e := left (-(↑(x+1 : ℕ))) (-↑x) (by omega) (by omega) (by omega) (by omega)
    simpa only [width, Int.natAbs_neg] using e

private theorem obstruction {a s : ℕ} (ha : 0 < a) (ho : Odd s)
    (hs : 2*a ≤ s) (hu : unimodal (a*s)) : False := by
  obtain ⟨t, ht⟩ := ho
  let x := t-a
  let b := 2*a-1
  have eb : b+1 = 2*a := by unfold b; omega
  have es : s = b+1+1+2*x := by unfold x; omega
  have eq : 2*(a*s) = (b+1)*(b+1+1+2*x) := by
    calc
      _ = (2*a)*s := by ring
      _ = _ := by rw [← eb, ← es]
  have h₁ : leg (a*s) x = b+1 := legExact eq.ge (by nlinarith)
  have h₂ : leg (a*s) (x+1) = b := legExact (by nlinarith) (by nlinarith)
  have bound : x+1 < a*s := by
    have := Nat.mul_le_mul_right s ha
    nlinarith
  have drop := noDrop bound hu
  simp only [width, Int.natAbs_natCast, h₁, h₂, Finset.sum_range_succ] at drop
  have hn : ¬ 2*a ∣ a*s := by
    rw [mul_comm 2 a]
    intro h
    exact (Nat.not_even_iff_odd.mpr (show Odd s from ⟨t, ht⟩))
      (even_iff_two_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left ha h))
  have hc : change (a*s) (b+1) = -1 := by
    rw [eb]
    simp [change, hn, dvd_mul_right]
  rw [hc] at drop
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a082662_c2.main := by
  intro m s ho
  have sp : 0 < s := by obtain ⟨t, ht⟩ := ho; omega
  rw [sq, ← mul_assoc, mul_lt_mul_iff_left₀ sp]
  constructor
  · intro hs
    refine ⟨0, by simp; positivity, ?_, ?_⟩
    · intro x y _ _ hxy hy
      exact inward hs (by omega)
    · intro x y _ _ hx hxy
      exact inward hs (by omega)
  · intro hu
    by_contra! hs
    exact obstruction (by positivity) ho hs hu
