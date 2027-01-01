import OMAReductions.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1
import Mathlib

private def pm (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | t+1, a, d =>
    if d = 0 then 1 else
      (pm n t (a*a%n) (d/2) * (if d%2=1 then a else 1)) % n

private lemma pm_spec (n t a d : ℕ) (hd : d < 2^t) :
    (pm n t a d : ZMod n) = (a : ZMod n)^d := by
  induction t generalizing a d with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [this,pm]
  | succ t ih =>
    rw [pow_succ] at hd
    by_cases hz : d = 0
    · simp [hz,pm]
    rw [pm, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega),
        ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
    split
    · rw [← pow_succ, show 2*(d/2)+1 = d by omega]
    · rw [Nat.cast_one,mul_one,show 2*(d/2) = d by omega]

private lemma by_order (n t a : ℕ) (l : List ℕ)
    (lo : 1 < n) (bd : n < 2^t)
    (f : l.prod = n-1) (p : ∀ q ∈ l, Nat.Prime q)
    (e : pm n t a (n-1) = 1)
    (go : ∀ q ∈ l, pm n t a ((n-1)/q) % n ≠ 1) : Nat.Prime n := by
  apply lucas_primality n (a : ZMod n)
  · rw [← pm_spec n t a _ (by omega),e,Nat.cast_one]
  intro q hq dv eq
  rw [← f] at dv
  obtain ⟨u,hu,d⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp dv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (p _ hu)).mp d
  have le := Nat.div_le_self (n-1) q
  rw [← pm_spec n t a _ (by omega),← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt lo] at eq
  exact go _ hu eq

private lemma pr2 : Nat.Prime 2 := by decide +kernel

private lemma pr29 : Nat.Prime 29 := by decide +kernel

private lemma pr433 : Nat.Prime 433 := by decide +kernel

private lemma pr3 : Nat.Prime 3 := by decide +kernel

private lemma pr7 : Nat.Prime 7 := by decide +kernel

private lemma pr13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 4000 in
private lemma pr547 : Nat.Prime 547 := by
  refine by_order 547 10 2 [2, 3, 7, 13] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr13
  · decide +kernel

private lemma pr5 : Nat.Prime 5 := by decide +kernel

private lemma pr281 : Nat.Prime 281 := by decide +kernel

set_option maxRecDepth 4000 in
private lemma pr563 : Nat.Prime 563 := by
  refine by_order 563 10 2 [2, 281] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact pr2
    · exact pr281
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr11261 : Nat.Prime 11261 := by
  refine by_order 11261 14 2 [2, 2, 5, 563] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr2
    · exact pr5
    · exact pr563
  · decide +kernel

private lemma pr103 : Nat.Prime 103 := by decide +kernel

private lemma pr11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 4000 in
private lemma pr3851 : Nat.Prime 3851 := by
  refine by_order 3851 12 2 [2, 5, 5, 7, 11] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr5
    · exact pr5
    · exact pr7
    · exact pr11
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr7703 : Nat.Prime 7703 := by
  refine by_order 7703 13 5 [2, 3851] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact pr2
    · exact pr3851
  · decide +kernel

private lemma pr17 : Nat.Prime 17 := by decide +kernel

private lemma pr277 : Nat.Prime 277 := by decide +kernel

set_option maxRecDepth 4000 in
private lemma pr9419 : Nat.Prime 9419 := by
  refine by_order 9419 14 2 [2, 17, 277] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pr2
    · exact pr17
    · exact pr277
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr18839 : Nat.Prime 18839 := by
  refine by_order 18839 15 7 [2, 9419] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact pr2
    · exact pr9419
  · decide +kernel

private lemma pr127 : Nat.Prime 127 := by decide +kernel

set_option maxRecDepth 4000 in
private lemma pr509 : Nat.Prime 509 := by
  refine by_order 509 9 2 [2, 2, 127] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pr2
    · exact pr2
    · exact pr127
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr1019 : Nat.Prime 1019 := by
  refine by_order 1019 10 2 [2, 509] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact pr2
    · exact pr509
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr531919 : Nat.Prime 531919 := by
  refine by_order 531919 20 3 [2, 3, 3, 29, 1019] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr3
    · exact pr29
    · exact pr1019
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr11702219 : Nat.Prime 11702219 := by
  refine by_order 11702219 24 2 [2, 11, 531919] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pr2
    · exact pr11
    · exact pr531919
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr349826887262086139 : Nat.Prime 349826887262086139 := by
  refine by_order 349826887262086139 59 2 [2, 103, 7703, 18839, 11702219] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr103
    · exact pr7703
    · exact pr18839
    · exact pr11702219
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr54116956037952111668959660883 : Nat.Prime 54116956037952111668959660883 := by
  refine by_order 54116956037952111668959660883 96 2 [2, 29, 433, 547, 11261, 349826887262086139] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr29
    · exact pr433
    · exact pr547
    · exact pr11261
    · exact pr349826887262086139
  · decide +kernel

private lemma pr59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 4000 in
private lemma pr1237 : Nat.Prime 1237 := by
  refine by_order 1237 11 2 [2, 2, 3, 103] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr2
    · exact pr3
    · exact pr103
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr346361 : Nat.Prime 346361 := by
  refine by_order 346361 19 6 [2, 2, 2, 5, 7, 1237] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr2
    · exact pr2
    · exact pr5
    · exact pr7
    · exact pr1237
  · decide +kernel

private lemma pr47 : Nat.Prime 47 := by decide +kernel

private lemma pr71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 4000 in
private lemma pr6959 : Nat.Prime 6959 := by
  refine by_order 6959 13 7 [2, 7, 7, 71] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr7
    · exact pr7
    · exact pr71
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr167017 : Nat.Prime 167017 := by
  refine by_order 167017 18 5 [2, 2, 2, 3, 6959] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr2
    · exact pr2
    · exact pr3
    · exact pr6959
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr668069 : Nat.Prime 668069 := by
  refine by_order 668069 20 2 [2, 2, 167017] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pr2
    · exact pr2
    · exact pr167017
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr2072350039 : Nat.Prime 2072350039 := by
  refine by_order 2072350039 31 3 [2, 3, 11, 47, 668069] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr47
    · exact pr668069
  · decide +kernel

set_option maxRecDepth 4000 in
private lemma pr30491346729331195921 : Nat.Prime 30491346729331195921 := by
  refine by_order 30491346729331195921 65 14 [2, 2, 2, 2, 3, 3, 5, 59, 346361, 2072350039] (by decide) (by decide) (by decide) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr2
    · exact pr2
    · exact pr2
    · exact pr3
    · exact pr3
    · exact pr5
    · exact pr59
    · exact pr346361
    · exact pr2072350039
  · decide +kernel


theorem OMA.solution : OMA.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact ⟨pr54116956037952111668959660883,pr30491346729331195921⟩
