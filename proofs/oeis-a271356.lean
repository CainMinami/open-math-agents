import OMAStatements.S_oeis_a271356

/-!
# Proof of OEIS A271356 (Clark Kimberling's Fibonacci Product Gap Conjecture)

* Problem ID: `oeis-a271356` (`https://lefttosolve.com/p/oeis-a271356`)
* Original Conjecture: Clark Kimberling, OEIS A271356 (`https://oeis.org/A271356`),
  difference sequence of OEIS A271354 (`https://oeis.org/A271354`: products `F_i * F_j`
  of two distinct Fibonacci numbers greater than `1`, i.e., `3 ≤ i < j`).
* Claim: Every consecutive difference (gap) after the first gap (`6 → 10`, gap `4`)
  is a Fibonacci number.

Group pairs by their index sum. Within each group visit the even first
indices in increasing order, then the odd first indices in decreasing order.
A transfer of either one or two index units has the same determinant.
This accounts for both central transitions, as well as the ordinary steps.
The inverse map proves coverage by induction on the product.
-/

namespace OMA.P_oeis_a271356

open OMA.S_oeis_a271356

def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)

lemma recF (n : ℕ) : F (n+2) = F n + F (n+1) := by
  simp only [F, Nat.fib_add_two, Nat.cast_add]

lemma detF (n b : ℕ) :
    F (n+1) * F (n+b) - F n * F (n+b+1) = (-1 : ℤ)^n * F b := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    rw [show n+1+b = n+b+1 by omega, pow_succ, recF n, recF (n+b)]
    linear_combination -ih

lemma transfer (i j k l b : ℕ) (step : k=i+1 ∨ k=i+2) (hl : l=i+b) (hj : j=k+b) :
    F k * F l - F i * F j = (-1 : ℤ)^i * F b := by
  subst l j
  rcases step with rfl | rfl
  · rw [show i+1+b=i+b+1 by omega, detF]
  · rw [show i+2+b=i+b+2 by omega, recF i, recF (i+b)]
    linear_combination detF i b

def ValidPair (p : ℕ × ℕ) : Prop := 3 ≤ p.1 ∧ p.1 < p.2

def ValidTail (p : ℕ × ℕ) : Prop := ValidPair p ∧ 8 ≤ p.1 + p.2

def prodVal (p : ℕ × ℕ) : ℕ := Nat.fib p.1 * Nat.fib p.2

def nextPair (p : ℕ × ℕ) : ℕ × ℕ :=
  let i := p.1
  let j := p.2
  if i = 3 then (4, j)
  else if i % 2 = 0 then
    if i + 4 < j then (i + 2, j - 2)
    else if j ≤ i+2 then (i-1,j+1)
    else (i+1,j-1)
  else (i - 2, j + 2)

def gapIdx (p : ℕ × ℕ) : ℕ :=
  let i := p.1
  let j := p.2
  if i = 3 then j
  else if i % 2 = 0 then
    if i + 4 < j then j - i - 2
    else if j ≤ i+2 then j-i+1
    else j-i-1
  else j - i + 2

lemma nextPair_valid {p : ℕ × ℕ} (hp : ValidTail p) : ValidTail (nextPair p) := by
  rcases p with ⟨i, j⟩
  rcases hp with ⟨⟨hi3, hij⟩, hsum⟩
  dsimp [nextPair, ValidTail, ValidPair]
  split_ifs <;> omega

lemma gapIdx_pos {p : ℕ × ℕ} (hp : ValidTail p) : 0 < gapIdx p := by
  rcases p with ⟨i, j⟩
  rcases hp with ⟨⟨hi3, hij⟩, hsum⟩
  dsimp [gapIdx]
  split_ifs <;> omega

lemma evenStep {i j k l b : ℕ} (s : k=i+1 ∨ k=i+2) (hl : l=i+b) (hj : j=k+b)
    (he : i%2=0) : F k * F l = F i * F j + F b := by
  have h := transfer i j k l b s hl hj
  rw [(Nat.even_iff.mpr he).neg_one_pow] at h
  linarith

lemma oddStep {i j k l b : ℕ} (s : k=i+1 ∨ k=i+2) (hl : l=i+b) (hj : j=k+b)
    (ho : i%2=1) : F i * F j = F k * F l + F b := by
  have h := transfer i j k l b s hl hj
  rw [(Nat.odd_iff.mpr ho).neg_one_pow] at h
  linarith

lemma prodVal_nextPair {p : ℕ × ℕ} (hp : ValidTail p) :
    prodVal (nextPair p) = prodVal p + Nat.fib (gapIdx p) := by
  apply Nat.cast_injective (R := ℤ)
  rcases p with ⟨i, j⟩
  rcases hp with ⟨⟨hi3, hij⟩, hsum⟩
  simp only [Nat.cast_add, prodVal, Nat.cast_mul]
  change F (nextPair (i, j)).1 * F (nextPair (i, j)).2 =
    F i * F j + F (gapIdx (i, j))
  dsimp [nextPair, gapIdx]
  split_ifs with h
  · subst i
    change F 4 * F j = F 3 * F j + F j
    rw [show F 4 = 3 by decide, show F 3 = 2 by decide]
    ring
  · exact evenStep (by omega) (by omega) (by omega) (by omega)
  · exact oddStep (by omega) (by omega) (by omega) (by omega)
  · exact evenStep (by omega) (by omega) (by omega) (by omega)
  · exact oddStep (by omega) (by omega) (by omega) (by omega)

def prevPair (p : ℕ × ℕ) : ℕ × ℕ :=
  let i := p.1
  let j := p.2
  if i = 4 then (3, j)
  else if i % 2 = 0 then (i - 2, j + 2)
  else if 5 ≤ j - i then (i + 2, j - 2)
  else if j - i ≤ 2 then (i - 1, j + 1)
  else (i + 1, j - 1)

lemma prevPair_valid {p : ℕ × ℕ} (hp : ValidPair p) (h9 : 9 ≤ p.1 + p.2) :
    ValidTail (prevPair p) := by
  rcases p with ⟨i, j⟩
  rcases hp with ⟨hi3, hij⟩
  dsimp [prevPair, ValidTail, ValidPair]
  split_ifs <;> omega

lemma nextPair_prevPair {p : ℕ × ℕ} (hp : ValidPair p) (h9 : 9 ≤ p.1 + p.2) :
    nextPair (prevPair p) = p := by
  rcases p with ⟨i, j⟩
  rcases hp with ⟨hi3, hij⟩
  dsimp [prevPair]
  split_ifs <;> dsimp [nextPair] <;> (try split_ifs) <;> apply Prod.ext <;> dsimp <;> omega

def pairSeq : ℕ → ℕ × ℕ
  | 0 => (3, 4)
  | 1 => (3, 5)
  | n + 2 => nextPair (pairSeq (n + 1))

def valSeq (n : ℕ) : ℕ := prodVal (pairSeq n)

lemma pairSeq_tail_valid (n : ℕ) : ValidTail (pairSeq (n + 1)) := by
  induction n with
  | zero => exact ⟨⟨le_rfl, by decide⟩,le_rfl⟩
  | succ n ih => exact nextPair_valid ih

lemma valSeq_succ_tail (n : ℕ) :
    valSeq (n + 2) = valSeq (n + 1) + Nat.fib (gapIdx (pairSeq (n + 1))) := by
  simpa [valSeq, pairSeq] using prodVal_nextPair (pairSeq_tail_valid n)

lemma valSeq_strictMono : StrictMono valSeq := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    decide
  | succ n =>
    rw [valSeq_succ_tail n]
    have hpos : 0 < Nat.fib (gapIdx (pairSeq (n + 1))) :=
      Nat.fib_pos.mpr (gapIdx_pos (pairSeq_tail_valid n))
    omega

lemma valSeq_isProduct (n : ℕ) : IsProduct (valSeq n) := by
  have h : ValidPair (pairSeq n) := by
    cases n with
    | zero => exact ⟨le_rfl, by decide⟩
    | succ n => exact (pairSeq_tail_valid n).1
  exact ⟨_,_,h.1,h.2,rfl⟩

lemma surj_pairSeq_aux (M : ℕ) :
    ∀ p : ℕ × ℕ, prodVal p = M → ValidPair p → ∃ n : ℕ, pairSeq n = p := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro p hpM hp
    by_cases h9 : 9 ≤ p.1 + p.2
    · let q := prevPair p
      have hq : ValidTail q := prevPair_valid hp h9
      have hnq : nextPair q = p := nextPair_prevPair hp h9
      have hstep := prodVal_nextPair hq
      rw [hnq] at hstep
      have hpos := Nat.fib_pos.mpr (gapIdx_pos hq)
      obtain ⟨m, hm⟩ := ih (prodVal q) (by omega) q rfl hq.1
      cases m with
      | zero =>
        have := hq.2
        rw [← hm] at this
        exact absurd this (by decide)
      | succ k => exact ⟨k+2, by rw [pairSeq, hm, hnq]⟩
    · rcases p with ⟨i, j⟩
      rcases hp with ⟨hi3, hij⟩
      dsimp at h9
      have hcases : (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩

lemma isProduct_mem_valSeq {x : ℕ} (hx : IsProduct x) : ∃ n : ℕ, valSeq n = x := by
  rcases hx with ⟨i, j, hi3, hij, rfl⟩
  obtain ⟨n, hn⟩ := surj_pairSeq_aux (prodVal (i, j)) (i, j) rfl ⟨hi3, hij⟩
  exact ⟨n, by simp [valSeq, prodVal, hn]⟩

end OMA.P_oeis_a271356

open OMA.P_oeis_a271356

theorem OMA.solution : type_of% @OMA.S_oeis_a271356.main := by
  rintro x y hx hy hxy ⟨u,hu,hux⟩ gap
  obtain ⟨m,rfl⟩ := isProduct_mem_valSeq hx
  obtain ⟨n,rfl⟩ := isProduct_mem_valSeq hy
  obtain ⟨r,rfl⟩ := isProduct_mem_valSeq hu
  rw [valSeq_strictMono.lt_iff_lt] at hux hxy
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  have hn : n=k+2 := by
    by_contra h
    exact gap _ (valSeq_strictMono (show k+1 < k+2 by omega))
      (valSeq_strictMono (by omega)) (valSeq_isProduct _)
  rw [hn, valSeq_succ_tail, Nat.add_sub_cancel_left]
  exact ⟨_,rfl⟩
