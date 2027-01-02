import OMAStatements.S_mo_374689_c2
import Mathlib

/-!
Proof of mo-374689-c2. Source of the argument: Uwe Stroinski, https://mathoverflow.net/a/391207
(Cassini identity at the rank of apparition: F_(a-1)^2 = (-1)^a modulo k, then apply the character).
The existence of the rank of apparition for k > 0 is the usual pigeonhole argument on pairs of
consecutive Fibonacci residues.
-/

namespace OMA.P374689
open OMA.S_mo_374689_c2


lemma fibcast (R : Type*) [CommRing R] (n : ℕ) :
    (Nat.fib (n + 2) : R) = (Nat.fib n : R) + (Nat.fib (n + 1) : R) := by
  rw [Nat.fib_add_two]; push_cast; rfl

lemma cassini (R : Type*) [CommRing R] (n : ℕ) :
    (Nat.fib n : R) * (Nat.fib (n + 2) : R) - (Nat.fib (n + 1) : R) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h3 := fibcast R (n + 1)
    have h2 := fibcast R n
    rw [pow_succ]
    linear_combination (Nat.fib (n + 1) : R) * h3 - (Nat.fib (n + 2) : R) * h2 - ih

/-- The pair of consecutive Fibonacci residues. -/
def fp (k : ℕ) (n : ℕ) : ZMod k × ZMod k := ((Nat.fib n : ZMod k), (Nat.fib (n + 1) : ZMod k))

lemma fp_back (k : ℕ) : ∀ i d : ℕ, fp k i = fp k (i + d) → (Nat.fib d : ZMod k) = 0 := by
  intro i
  induction i with
  | zero =>
    intro d h
    have h1 := congrArg Prod.fst h
    simp only [fp, Nat.zero_add, Nat.fib_zero, Nat.cast_zero] at h1
    exact h1.symm
  | succ i ih =>
    intro d h
    apply ih
    have h1 : (Nat.fib (i + 1) : ZMod k) = (Nat.fib (i + 1 + d) : ZMod k) := congrArg Prod.fst h
    have h2 : (Nat.fib (i + 1 + 1) : ZMod k) = (Nat.fib (i + 1 + d + 1) : ZMod k) := congrArg Prod.snd h
    have e1 : (Nat.fib (i + 1 + 1) : ZMod k) = (Nat.fib i : ZMod k) + (Nat.fib (i + 1) : ZMod k) :=
      fibcast _ i
    have e2 : (Nat.fib (i + 1 + d + 1) : ZMod k)
        = (Nat.fib (i + d) : ZMod k) + (Nat.fib (i + d + 1) : ZMod k) := by
      rw [show i + 1 + d + 1 = (i + d) + 2 by ring]; exact fibcast _ (i + d)
    have e3 : i + 1 + d = i + d + 1 := by ring
    rw [e3] at h1
    refine Prod.ext ?_ ?_
    · show (Nat.fib i : ZMod k) = (Nat.fib (i + d) : ZMod k)
      linear_combination h2 - e1 + e2 - h1
    · exact h1

lemma exists_dvd_fib (k : ℕ) (hk : 0 < k) : ∃ n, 0 < n ∧ k ∣ Nat.fib n := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fp k)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine ⟨d + 1, Nat.succ_pos d, ?_⟩
    have := fp_back k i (d + 1) (by rw [hf]; congr 1)
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine ⟨d + 1, Nat.succ_pos d, ?_⟩
    have := fp_back k j (d + 1) (by rw [← hf]; congr 1)
    exact (ZMod.natCast_eq_zero_iff _ _).mp this

lemma rank_spec (k : ℕ) (hk : 0 < k) :
    0 < rankOfApparition k ∧ k ∣ Nat.fib (rankOfApparition k) := by
  have h : (sInf {n : ℕ | 0 < n ∧ k ∣ Nat.fib n}) ∈ {n : ℕ | 0 < n ∧ k ∣ Nat.fib n} :=
    Nat.sInf_mem (exists_dvd_fib k hk)
  exact h

lemma sq_fib_pred (k n : ℕ) (hd : k ∣ Nat.fib (n + 1)) :
    (Nat.fib n : ZMod k) ^ 2 = (-1) ^ (n + 1) := by
  have h0 : (Nat.fib (n + 1) : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hc := cassini (ZMod k) n
  have h2 := fibcast (ZMod k) n
  rw [h2, h0] at hc
  linear_combination hc

lemma chi_neg_one_ne_zero {k : ℕ} (χ : DirichletCharacter ℂ k) : χ (-1) ≠ 0 := by
  intro h
  have h1 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  rw [h] at h1
  simp at h1

lemma key {k : ℕ} (χ : DirichletCharacter ℂ k) (hχ : χ (-1) ≠ 1) (x : ZMod k) (hx : x ^ 2 = -1) :
    χ x ≠ 0 ∧ χ x ≠ 1 := by
  have h : χ x ^ 2 = χ (-1) := by rw [← map_pow, hx]
  constructor
  · intro h0
    rw [h0] at h
    exact chi_neg_one_ne_zero χ (by rw [← h]; simp)
  · intro h1
    rw [h1] at h
    exact hχ (by rw [← h]; simp)

end OMA.P374689

open OMA.P374689 OMA.S_mo_374689_c2

theorem OMA.solution : type_of% @OMA.S_mo_374689_c2.main := by
  refine ⟨?_, ?_⟩
  · intro k χ hk hodd hχ
    obtain ⟨hpos, hdvd⟩ := rank_spec k hk
    obtain ⟨n, hn⟩ : ∃ n, rankOfApparition k = n + 1 := ⟨rankOfApparition k - 1, by omega⟩
    rw [hn] at hodd hdvd ⊢
    rw [Nat.add_sub_cancel]
    have hsq := sq_fib_pred k n hdvd
    rw [hodd.neg_one_pow] at hsq
    exact key χ hχ _ hsq
  · intro p χ hp hχ
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hpos, hdvd⟩ := rank_spec p hp.pos
    obtain ⟨n, hn⟩ : ∃ n, rankOfApparition p = n + 1 := ⟨rankOfApparition p - 1, by omega⟩
    rw [hn] at hdvd ⊢
    have hsq := sq_fib_pred p n hdvd
    rcases Nat.even_or_odd (n + 1) with he | ho
    · rw [he.neg_one_pow, pow_two] at hsq
      rcases mul_self_eq_one_iff.mp hsq with h1 | h1
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
          rcases n with _ | m
          · simp at he
          · exact ⟨m, rfl⟩
        have h0 : (Nat.fib (m + 1 + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        have e := fibcast (ZMod p) m
        have hm : (Nat.fib m : ZMod p) = -1 := by
          linear_combination h0 - e - h1
        refine ⟨m, Or.inr rfl, ?_⟩
        rw [hm]
        exact ⟨chi_neg_one_ne_zero χ, hχ⟩
      · refine ⟨n, Or.inl rfl, ?_⟩
        rw [h1]
        exact ⟨chi_neg_one_ne_zero χ, hχ⟩
    · rw [ho.neg_one_pow] at hsq
      exact ⟨n, Or.inl rfl, key χ hχ _ hsq⟩
