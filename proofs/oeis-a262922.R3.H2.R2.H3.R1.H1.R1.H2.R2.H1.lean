import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2
import Mathlib

/-! Bounded increments on a block force the integer quotients to repeat. -/

private lemma quiet {t L K C : ℕ} {e : ℕ → ℕ}
    (ht : 0 < t)
    (upper : ∀ k ≥ K, e k ≤ 20*k+C)
    (inc : ∀ k ≥ K, e k < e (k+t)) :
    ∃ m ≥ K, ∀ i, m ≤ i → i ≤ m+L →
      e (i+t) ≤ e i + 40*(L+1)*t := by
  let E := fun n => ∑ j ∈ Finset.range t, e (n+j)
  have slide (n : ℕ) : E (n+1) + e n = E n + e (n+t) := by
    have h := Finset.sum_range_succ' (fun j => e (n+j)) t
    rw [Finset.sum_range_succ] at h
    dsimp [E]
    simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h.symm
  have mono : ∀ i ≥ K, ∀ j ≥ i, E i ≤ E j := by
    intro i hi j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have := slide j
      have := inc j (by omega)
      omega
  by_contra! hn
  have fast : ∀ a, ∃ j, K ≤ j ∧ j ≤ K+(L+1)*a ∧ 40*(L+1)*t*a ≤ E j := by
    intro a
    induction a with
    | zero => exact ⟨K, le_rfl, by simp, by simp⟩
    | succ a ih =>
      obtain ⟨j,hj,hj',h0⟩ := ih
      obtain ⟨i,hi,hi',h1⟩ := hn j hj
      have h2 := mono j hj i hi
      have h3 := slide i
      refine ⟨i+1, by omega, ?_, ?_⟩ <;> rw [Nat.mul_succ] <;> omega
  let a := 100*(K+t+C+1)
  obtain ⟨j,hj,hj',h0⟩ := fast a
  have ub : E j ≤ t * (20*(j+t)+C) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range t, (20*(j+t)+C) := by
        apply Finset.sum_le_sum
        intro i hi
        have h1 := Finset.mem_range.mp hi
        have := upper (j+i) (by omega)
        omega
      _ = _ := by simp
  have h1 : 20*(j+t)+C < 40*(L+1)*a := by
    have ha : 100*(K+t+C+1) ≤ (L+1)*a := by
      change a ≤ _
      exact Nat.le_mul_of_pos_left a (by omega)
    linarith
  exact (Nat.not_lt_of_ge (h0.trans ub)) (by
    rw [show 40*(L+1)*t*a = t*(40*(L+1)*a) by ring]
    exact Nat.mul_lt_mul_of_pos_left h1 ht)

private lemma rigid {a b g a' b' g' V : ℕ}
    (h : a = g*b) (h' : a' = g'*b')
    (ha : a < a') (ha' : a' ≤ a + V)
    (hb : b ≤ b' + V) (hb' : b' ≤ b + V)
    (bg : (2*V+1)*g < b) (bg' : (2*V+1)*g' < b')
    (hg : 2 ≤ g) (hg' : 2 ≤ g') : g' = g := by
  rw [Nat.add_mul, one_mul, Nat.mul_assoc] at bg bg'
  have z := Nat.mul_le_mul_left V hg
  have z' := Nat.mul_le_mul_left V hg'
  rcases lt_trichotomy g' g with hl | hl | hl
  · have x := Nat.mul_le_mul_right b (show g'+1 ≤ g by omega)
    have y := Nat.mul_le_mul_right g' hb'
    rw [Nat.add_mul, one_mul] at x
    rw [Nat.add_mul, Nat.mul_comm b' g', Nat.mul_comm b g'] at y
    omega
  · exact hl
  · have x := Nat.mul_le_mul_right b' (show g+1 ≤ g' by omega)
    have y := Nat.mul_le_mul_right g hb
    rw [Nat.add_mul, one_mul] at x
    rw [Nat.add_mul, Nat.mul_comm b g, Nat.mul_comm b' g] at y
    omega

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2.H1 := by
  intro R K t e b g ht hlow hn hs hratio L
  let C := e K + 10*R + 20
  have hC : C = e K + 10*R + 20 := rfl
  have upper : ∀ i ≥ K, e i ≤ 20*i+C ∧ (g i = 1 → e i + 2*R+5 ≤ 14*i+C) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have h := hn i hi
      rcases hs i hi with h' | h'
      · have ht' := ih.2 h'.1
        exact ⟨by omega, fun hh => False.elim (h'.2.2.1 hh)⟩
      · have hm := Nat.mul_le_mul_right (b i) h'.1
        rw [← h'.2] at hm
        omega
  let V := 40*(L+2)*t + 2*t
  have hv : V = 40*(L+2)*t + 2*t := rfl
  obtain ⟨B,hB⟩ := hratio (2*V+1)
  obtain ⟨m,hm,slow⟩ := quiet (L := L+1) (K := K+B+10*V+1) (C := C)
    ht (fun i hi => (upper i (by omega)).1) (fun i hi => (hlow i (by omega)).2)
  refine ⟨m, by omega, ?_⟩
  intro i hi hi'
  have a := (hlow i (by omega)).2
  have a' := slow i hi (by omega)
  have h := (hlow (i+1) (by omega)).2
  have h' := slow (i+1) (by omega) (by omega)
  have u := hn i (by omega)
  have v := hn (i+t) (by omega)
  rw [show i+t+1 = i+1+t by omega] at v
  change e (i+t) ≤ e i + 40*(L+2)*t at a'
  change e (i+1+t) ≤ e (i+1) + 40*(L+2)*t at h'
  rcases hs i (by omega) with x | x <;> rcases hs (i+t) (by omega) with y | y
  · omega
  · have hx := Nat.mul_le_mul_right (b (i+t)) y.1
    rw [← y.2] at hx
    omega
  · have hx := Nat.mul_le_mul_right (b i) x.1
    rw [← x.2] at hx
    omega
  · exact ⟨x.1, rigid x.2 y.2 a (by omega) (by omega) (by omega)
      (hB i (by omega)) (hB (i+t) (by omega)) x.1 y.1, a'⟩
