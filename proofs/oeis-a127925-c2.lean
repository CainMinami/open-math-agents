import OMAStatements.S_oeis_a127925_c2
import Mathlib

namespace PfA127925
open OMA.S_oeis_a127925_c2

theorem pi_succ (n : ℕ) : Nat.primeCounting (n+1) = Nat.primeCounting n + if (n+1).Prime then 1 else 0 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]

theorem pi_le_succ (n : ℕ) : Nat.primeCounting n ≤ Nat.primeCounting (n+1) ∧ Nat.primeCounting (n+1) ≤ Nat.primeCounting n + 1 := by
  rw [pi_succ]; split_ifs <;> omega

theorem pi_prime (j : ℕ) (hj : 1 ≤ j) : Nat.primeCounting (prime j) = j := by
  unfold prime
  have h := Nat.primeCounting'_nth_eq (j-1)
  have hp := Nat.prime_nth_prime (j-1)
  unfold Nat.primeCounting
  unfold Nat.primeCounting' at *
  rw [Nat.count_succ, h, if_pos hp]; omega

theorem prime_pi_le (x : ℕ) (h : 1 ≤ Nat.primeCounting x) : prime (Nat.primeCounting x) ≤ x := by
  unfold prime
  have := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := x+1) (k := Nat.primeCounting x - 1) (by
    show _ < Nat.primeCounting x
    omega)
  omega

theorem prime_lt (i j : ℕ) (hi : 1 ≤ i) (h : i < j) : prime i < prime j :=
  (Nat.nth_lt_nth Nat.infinite_setOf_prime).2 (by omega)

theorem prime_le (i j : ℕ) (hi : 1 ≤ i) (h : i ≤ j) : prime i ≤ prime j :=
  (Nat.nth_le_nth Nat.infinite_setOf_prime).2 (by omega)

theorem pi_mono {a b : ℕ} (h : a ≤ b) : Nat.primeCounting a ≤ Nat.primeCounting b := Nat.monotone_primeCounting h

theorem pi_pred (k : ℕ) (hk : 1 ≤ k) : Nat.primeCounting k = Nat.primeCounting (k-1) + if k.Prime then 1 else 0 := by
  have := pi_succ (k-1)
  rwa [show k-1+1 = k by omega] at this

theorem p1 (k : ℕ) (hk : 1 < k) : IsTerm k ↔ ∀ m : ℕ, 0 < m → m < k →
      Nat.primeCounting (k - m) + Nat.primeCounting (k + m) < 2 * Nat.primeCounting k := by
  have h0 := pi_pred k (by omega)
  constructor
  · rintro ⟨hp, h2, H⟩ m hm hmk
    rw [if_pos hp] at h0
    have h1 : Nat.primeCounting (k-m) ≤ Nat.primeCounting (k-1) := pi_mono (by omega)
    have hK : 2 ≤ Nat.primeCounting k := by
      have h3 : Nat.primeCounting 3 = 2 := by decide
      have := pi_mono (show 3 ≤ k by omega)
      omega
    by_contra hge
    push Not at hge
    rcases Nat.eq_zero_or_pos (Nat.primeCounting (k-m)) with hz | hz
    · have a := H (Nat.primeCounting k - 1) (by omega) (by omega)
      rw [show Nat.primeCounting k - (Nat.primeCounting k - 1) = 1 by omega] at a
      have e1 : prime 1 = 2 := by simp [prime, Nat.nth_prime_zero_eq_two]
      have b := prime_pi_le (k+m) (by omega)
      have c := prime_lt (Nat.primeCounting k + (Nat.primeCounting k - 1)) (Nat.primeCounting (k+m)) (by omega) (by omega)
      omega
    · have a := H (Nat.primeCounting k - Nat.primeCounting (k-m)) (by omega) (by omega)
      rw [show Nat.primeCounting k - (Nat.primeCounting k - Nat.primeCounting (k-m)) = Nat.primeCounting (k-m) by omega] at a
      have b := prime_pi_le (k+m) (by omega)
      have b' := prime_pi_le (k-m) hz
      have c := prime_le (Nat.primeCounting k + (Nat.primeCounting k - Nat.primeCounting (k-m))) (Nat.primeCounting (k+m)) (by omega) (by omega)
      omega
  · intro H
    have h1 := H 1 (by omega) hk
    have h3 := (pi_le_succ k).1
    have hp : k.Prime := by
      by_contra hn
      rw [if_neg hn] at h0; omega
    have h2 : 2 < k := by
      rcases Nat.lt_or_ge 2 k with h | h
      · exact h
      · have : k = 2 := by omega
        subst this
        exact absurd h1 (by decide)
    refine ⟨hp, h2, fun i hi hiK => ?_⟩
    by_contra hge
    push Not at hge
    have a := pi_prime (Nat.primeCounting k - i) (by omega)
    have b := pi_prime (Nat.primeCounting k + i) (by omega)
    have c := prime_lt (Nat.primeCounting k - i) (Nat.primeCounting k) (by omega) (by omega)
    have d := prime_pi_le k (by omega)
    have e : 0 < prime (Nat.primeCounting k - i) := (Nat.prime_nth_prime _).pos
    have f := H (k - prime (Nat.primeCounting k - i)) (by omega) (by omega)
    rw [show k - (k - prime (Nat.primeCounting k - i)) = prime (Nat.primeCounting k - i) by omega, a] at f
    have g := pi_mono (show prime (Nat.primeCounting k + i) ≤ k + (k - prime (Nat.primeCounting k - i)) by omega)
    omega

theorem p2 (k : ℕ) (hp : k.Prime) : IsTerm k ↔ ¬ HasSolution k := by
  have hk := hp.one_lt
  rw [p1 k hk]
  constructor
  · rintro H ⟨m, h1, h2, h3⟩
    have := H m h1 h2; omega
  · intro H m hm
    have h2 : 2 < k := by
      rcases Nat.lt_or_ge 2 k with h | h
      · exact h
      · have : k = 2 := by omega
        subst this
        exact absurd ⟨1, by decide, by decide, by decide⟩ H
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have h0 := pi_pred k (by omega)
      rw [if_pos hp] at h0
      have h1 := pi_succ k
      rw [if_neg (by
        intro h
        rcases hp.eq_two_or_odd with a | a
        · omega
        · rcases h.eq_two_or_odd with b | b <;> omega)] at h1
      show Nat.primeCounting (k-1) + Nat.primeCounting (k+1) < _
      omega
    | succ m hm ih =>
      intro hmk
      have a := ih (by omega)
      have b := (pi_le_succ (k+m)).2
      have c : Nat.primeCounting (k-(m+1)) ≤ Nat.primeCounting (k-m) := pi_mono (by omega)
      have d : 2 * Nat.primeCounting k ≠ Nat.primeCounting (k-(m+1)) + Nat.primeCounting (k+(m+1)) :=
        fun h => H ⟨m+1, by omega, hmk, h⟩
      rw [show k+(m+1) = k+m+1 by ring] at *
      omega

theorem p3 (k : ℕ) (hk : 1 < k) (h1 : ¬ k.Prime) (h2 : ¬ (k+1).Prime) : HasSolution k ∧ ¬ IsTerm k := by
  refine ⟨⟨1, by omega, hk, ?_⟩, fun h => h1 h.1⟩
  have a := pi_pred k (by omega)
  have b := pi_succ k
  rw [if_neg h1] at a
  rw [if_neg h2] at b
  omega

theorem p5 (k : ℕ) (hk : 1 < k) (H : Nat.primeCounting (2*k) ≤ 2 * Nat.primeCounting k) : IsTerm k ↔ ¬ HasSolution k := by
  by_cases hp : k.Prime
  · exact p2 k hp
  by_cases hp1 : (k+1).Prime
  · refine ⟨fun h => absurd h.1 hp, fun hn => ?_⟩
    exfalso
    have key : ∀ m, 1 ≤ m → m < k → 2 * Nat.primeCounting k < Nat.primeCounting (k-m) + Nat.primeCounting (k+m) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro _
        have a := pi_pred k (by omega)
        have b := pi_succ k
        rw [if_neg hp] at a
        rw [if_pos hp1] at b
        omega
      | succ m hm ih =>
        intro hmk
        have a := ih (by omega)
        have b := (pi_le_succ (k-(m+1))).2
        rw [show k-(m+1)+1 = k-m by omega] at b
        have c : Nat.primeCounting (k+m) ≤ Nat.primeCounting (k+(m+1)) := pi_mono (by omega)
        have d : 2 * Nat.primeCounting k ≠ Nat.primeCounting (k-(m+1)) + Nat.primeCounting (k+(m+1)) :=
          fun h => hn ⟨m+1, by omega, hmk, h⟩
        omega
    have a := key (k-1) (by omega) (by omega)
    rw [show k-(k-1) = 1 by omega, Nat.primeCounting_one] at a
    have b := pi_mono (show k+(k-1) ≤ 2*k by omega)
    omega
  · have := p3 k hk hp hp1
    exact ⟨fun h => absurd h this.2, fun h => absurd this.1 h⟩

theorem p4 : OrdowskiConjecture ↔ ∀ k : ℕ, 1 < k → ¬ k.Prime → HasSolution k := by
  constructor
  · intro H k hk hp
    by_contra h
    exact hp ((H k hk).2 h).1
  · intro H k hk
    by_cases hp : k.Prime
    · exact p2 k hp
    · exact ⟨fun h => absurd h.1 hp, fun h => absurd (H k hk hp) h⟩

end PfA127925

theorem OMA.solution : type_of% @OMA.S_oeis_a127925_c2.main :=
  ⟨PfA127925.p1, PfA127925.p2, PfA127925.p3, PfA127925.p4, PfA127925.p5,
    fun H k hk => PfA127925.p5 k hk (H k hk)⟩
