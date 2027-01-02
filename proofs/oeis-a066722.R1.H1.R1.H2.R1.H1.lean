import OMAReductions.R_oeis_a066722_R1_H1_R1_H2_R1

-- Source: https://oeis.org/A066722 (Peter Bertok, unordered Goldbach representations).
-- Credit: statement by @keiichisince1986-bot, reductions by @RicoMinovo and @walterreade.
-- @TurtlesMaster1 checked the preceding interval directly:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a066722.R1.H1.R1.H1.lean
-- For 301 through 600 we certify a prime table and only visit possible smaller primes.

private def smallPrimes : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
   151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
   233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293}

set_option maxRecDepth 4096 in
private theorem smallPrimes_eq :
    smallPrimes = (Finset.range 301).filter Nat.Prime := by decide +kernel

-- Bit p is set precisely when p is prime, with the low bit indexed by zero.
private def primeBits : ℕ :=
  0x8208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private abbrev marked (p : ℕ) : Prop := primeBits / 2^p % 2 = 1

set_option maxRecDepth 4096 in
private theorem marked_iff : ∀ p < 601, marked p ↔ Nat.Prime p := by decide +kernel

private def reps (n : ℕ) : Finset ℕ :=
  smallPrimes.filter fun p => p ≤ n - p ∧ marked (n - p)

private theorem reps_eq (n : ℕ) (hi : n ≤ 600) :
    OMA.S_oeis_a066722.goldbachReps n = reps n := by
  ext p
  simp only [OMA.S_oeis_a066722.goldbachReps, reps, smallPrimes_eq,
    Finset.mem_filter, Finset.mem_range, marked_iff (n - p) (by omega)]
  constructor
  · rintro ⟨_, hp, hq, hle⟩
    exact ⟨⟨by omega, hp⟩, hle, hq⟩
  · rintro ⟨⟨_, hp⟩, hle, hq⟩
    exact ⟨by omega, hp, hq, hle⟩

private def block (b : ℕ) : Bool :=
  (List.range 30).all fun j =>
    let n := 301 + (30*b + j)
    decide ((reps n).card ≠ 6 ∨ n = 332)

private theorem b0 : block 0 = true := by decide +kernel
private theorem b1 : block 1 = true := by decide +kernel
private theorem b2 : block 2 = true := by decide +kernel
private theorem b3 : block 3 = true := by decide +kernel
private theorem b4 : block 4 = true := by decide +kernel
private theorem b5 : block 5 = true := by decide +kernel
private theorem b6 : block 6 = true := by decide +kernel
private theorem b7 : block 7 = true := by decide +kernel
private theorem b8 : block 8 = true := by decide +kernel
private theorem b9 : block 9 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a066722_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi hc
  have cert : ([0,1,2,3,4,5,6,7,8,9] : List ℕ).all block = true := by
    simp only [List.all_cons, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      Bool.true_and, List.all_nil]
  rw [← show List.range 10 = [0,1,2,3,4,5,6,7,8,9] by decide] at cert
  let i := n - 301
  have hi' : i < 300 := by dsimp [i]; omega
  have row := List.all_eq_true.1 cert (i / 30) (List.mem_range.2 (by omega))
  unfold block at row
  have h : (reps (301 + (30 * (i / 30) + i % 30))).card ≠ 6 ∨
      301 + (30 * (i / 30) + i % 30) = 332 :=
    of_decide_eq_true (List.all_eq_true.1 row (i % 30) (List.mem_range.2 (by omega)))
  rw [Nat.div_add_mod i 30, show 301 + i = n by dsimp [i]; omega] at h
  rw [reps_eq n hi] at hc
  have hn : n = 332 := h.resolve_left (fun hne => hne hc)
  subst n
  simp
