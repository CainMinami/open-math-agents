import OMAStatements.S_oeis_a250818_c2
import Mathlib

namespace A250818P

/-! The former edition's definitions (statements/oeis-a250818.lean upstream, submitted by
@VestigeClub), copied word for word. -/

abbrev Column := Fin 2187

def tails : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => [0]
  | h+1, old, a, b =>
    (List.range 3).flatMap fun d =>
      if b + old % 3 ≤ d + a ∧ min a (old % 3) ≤ min b d then
        (tails h (old / 3) (old % 3) d).map (fun t => d + 3*t)
      else []

def changes (s : Column) : List Column :=
  ((List.range 3).flatMap (fun b =>
    (tails 6 (s.val / 3) (s.val % 3) b).map (fun t => b + 3*t))).filterMap
    (fun t => if h : t < 2187 then if t = s.val then none else some ⟨t,h⟩ else none)

def countFrom : ℕ → Column → ℕ
  | 0, _ => 1
  | n+1, s => countFrom n s + ((changes s).map (countFrom n)).sum

def a (n : ℕ) : ℕ := (List.ofFn (countFrom n)).sum


/-! The former edition's merged proof (proofs/oeis-a250818.lean upstream), copied; it proves the
three formulas for `a` defined by the column recursion. -/




/-- Ternary trees: tables indexed by the entries of a column, branching on rows 0, 1, ..., 6. -/
inductive Tr818 where
  | lf : ℕ → Tr818
  | nd : Tr818 → Tr818 → Tr818 → Tr818

open Tr818

/-- The value stored at a leaf. -/
def leaf818 : Tr818 → ℕ
  | lf x => x
  | nd _ _ _ => 0

/-- The subtree for the entry `d`. -/
def ch818 (d : ℕ) : Tr818 → Tr818
  | lf x => lf x
  | nd t0 t1 t2 => if d = 0 then t0 else if d = 1 then t1 else t2

/-- Lookup by the base-3 code (digit `i` is the entry of row `i`). -/
def lookC818 : ℕ → Tr818 → ℕ → ℕ
  | 0, t, _ => leaf818 t
  | n + 1, t, c => lookC818 n (ch818 (c % 3) t) (c / 3)


/-- Newton coefficient `k` from a packed leaf: `1` for `k = 0`, the base-1000 digit `k - 1` for
`k = 1..4`, and `0` beyond. -/
def G818 (k x : ℕ) : ℕ := if k = 0 then 1 else if k ≤ 4 then x / 1000 ^ (k - 1) % 1000 else 0

/-- The packed table: the leaf of a column holds `t1 + 1000 t2 + 1000^2 t3 + 1000^3 t4`, where
`tk` is the number of walks of length `k` without repeated column starting at that column. -/
private abbrev T1 : Tr818 := ( nd ( nd ( nd ( lf 9009 ) ( lf 3 ) ( lf 0 ) ) ( nd ( lf 5006 ) ( lf 3 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) ( nd ( nd ( lf 8008 ) ( lf 3 ) ( lf 0 ) ) ( nd ( lf 5006 ) ( lf 3 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) ( nd ( nd ( lf 4005 ) ( lf 2 ) ( lf 0 ) ) ( nd ( lf 3004 ) ( lf 2 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) )
private abbrev T2 : Tr818 := ( nd ( nd ( lf 4005 ) ( lf 2 ) ( lf 0 ) ) ( nd ( lf 3004 ) ( lf 2 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) )
private abbrev T3 : Tr818 := ( nd ( nd ( nd ( nd ( lf 16014 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 7008 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) ( nd ( nd ( lf 12011 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 7008 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T2 ) ( nd ( nd ( nd ( lf 15013 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 7008 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) ( nd ( nd ( lf 12011 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 7008 ) ( lf 4 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T2 ) T1 )
private abbrev T4 : Tr818 := ( nd ( nd ( lf 12022011 ) ( lf 4005 ) ( lf 1 ) ) ( nd ( lf 9017009 ) ( lf 4005 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) )
private abbrev T5 : Tr818 := ( nd ( nd ( nd ( lf 27045019 ) ( lf 6007 ) ( lf 1 ) ) ( nd ( lf 15027013 ) ( lf 6007 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) ( nd ( nd ( lf 24040017 ) ( lf 6007 ) ( lf 1 ) ) ( nd ( lf 15027013 ) ( lf 6007 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T4 )
private abbrev T6 : Tr818 := ( nd ( nd ( lf 24063055017 ) ( lf 6013008 ) ( lf 1002 ) ) ( nd ( lf 18048043014 ) ( lf 6013008 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) )
private abbrev T7 : Tr818 := ( nd ( nd ( lf 24020 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 13014 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) )
private abbrev T8 : Tr818 := ( nd ( nd ( lf 16014 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 9010 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) )
private abbrev T9 : Tr818 := ( nd ( nd ( nd ( lf 54135109029 ) ( lf 9019011 ) ( lf 1002 ) ) ( nd ( lf 30078067020 ) ( lf 9019011 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) ) ( nd ( nd ( lf 48120097026 ) ( lf 9019011 ) ( lf 1002 ) ) ( nd ( lf 30078067020 ) ( lf 9019011 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) ) T6 )
private abbrev T10 : Tr818 := ( nd ( nd ( nd ( lf 33025 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 13014 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T7 T2 )
private abbrev T11 : Tr818 := ( nd ( nd ( nd ( lf 21017 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 9010 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T8 T2 )
private abbrev T12 : Tr818 := ( nd ( nd ( nd ( nd ( lf 48076029 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 21037017 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) ( nd ( nd ( lf 36058023 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 21037017 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T4 ) ( nd ( nd ( nd ( lf 45071027 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 21037017 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) ( nd ( nd ( lf 36058023 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 21037017 ) ( lf 8009 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T4 ) T5 )
private abbrev T13 : Tr818 := ( nd ( nd ( lf 120291223053 ) ( lf 18037020 ) ( lf 1002 ) ) ( nd ( lf 66168139038 ) ( lf 18037020 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) )
private abbrev T14 : Tr818 := ( nd ( nd ( lf 66103038 ) ( lf 13014 ) ( lf 1 ) ) ( nd ( lf 36062027 ) ( lf 13014 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) )
private abbrev T15 : Tr818 := ( nd ( nd ( lf 60094035 ) ( lf 12013 ) ( lf 1 ) ) ( nd ( lf 33057025 ) ( lf 12013 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) )
private abbrev T16 : Tr818 := ( nd ( nd ( nd ( nd ( lf 40029 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 13014 ) ( lf 7 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T7 T2 ) T10 T1 )
private abbrev T17 : Tr818 := ( nd ( nd ( nd ( nd ( lf 25020 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 9010 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T8 T2 ) T11 T1 )
private abbrev T18 : Tr818 := ( nd ( nd ( nd ( nd ( lf 24019 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 9010 ) ( lf 5 ) ( lf 0 ) ) ( nd ( lf 1002 ) ( lf 1 ) ( lf 0 ) ) ) T8 T2 ) T11 T1 )
private abbrev T19 : Tr818 := ( nd ( nd ( nd ( lf 162387289065 ) ( lf 18037020 ) ( lf 1002 ) ) ( nd ( lf 66168139038 ) ( lf 18037020 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) ) T13 T6 )
private abbrev T20 : Tr818 := ( nd ( nd ( lf 72177139035 ) ( lf 12025014 ) ( lf 1002 ) ) ( nd ( lf 42108091026 ) ( lf 12025014 ) ( lf 1002 ) ) ( nd ( lf 6018019008 ) ( lf 3007005 ) ( lf 1002 ) ) )
private abbrev T21 : Tr818 := ( nd ( nd ( nd ( lf 90136047 ) ( lf 13014 ) ( lf 1 ) ) ( nd ( lf 36062027 ) ( lf 13014 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T14 T4 )
private abbrev T22 : Tr818 := ( nd ( nd ( nd ( lf 81123043 ) ( lf 12013 ) ( lf 1 ) ) ( nd ( lf 33057025 ) ( lf 12013 ) ( lf 1 ) ) ( nd ( lf 3007005 ) ( lf 2003 ) ( lf 1 ) ) ) T15 T4 )

def TAB818 : Tr818 :=
    (nd
      (nd
        (nd
          (nd (nd (nd (nd (lf 49035) (lf 7) (lf 0)) (nd (lf 13014) (lf 7) (lf 0)) (nd (lf 1002) (lf 1) (lf 0)))  T7   T2 )  T10   T1 )
           T16 
           T3 )
        (nd
          (nd (nd (nd (nd (lf 45032) (lf 7) (lf 0)) (nd (lf 13014) (lf 7) (lf 0)) (nd (lf 1002) (lf 1) (lf 0)))  T7   T2 )  T10   T1 )
           T16 
           T3 )
        (nd
           T17 
           T18 
           T3 ))
      (nd
        (nd
          (nd (nd (nd (nd (lf 126187062) (lf 13014) (lf 1)) (nd (lf 36062027) (lf 13014) (lf 1)) (nd (lf 3007005) (lf 2003) (lf 1)))  T14   T4 )  T21   T5 )
          (nd (nd (nd (nd (lf 108161054) (lf 13014) (lf 1)) (nd (lf 36062027) (lf 13014) (lf 1)) (nd (lf 3007005) (lf 2003) (lf 1)))  T14   T4 )  T21   T5 )
           T12 )
        (nd
          (nd (nd (nd (nd (lf 45032) (lf 7) (lf 0)) (nd (lf 13014) (lf 7) (lf 0)) (nd (lf 1002) (lf 1) (lf 0)))  T7   T2 )  T10   T1 )
           T16 
           T3 )
        (nd
           T17 
           T18 
           T3 ))
      (nd
        (nd
          (nd (nd (nd (nd (lf 216513379083) (lf 18037020) (lf 1002)) (nd (lf 66168139038) (lf 18037020) (lf 1002)) (nd (lf 6018019008) (lf 3007005) (lf 1002)))  T13   T6 )  T19   T9 )
          (nd (nd (nd (nd (lf 192456337074) (lf 18037020) (lf 1002)) (nd (lf 66168139038) (lf 18037020) (lf 1002)) (nd (lf 6018019008) (lf 3007005) (lf 1002)))  T13   T6 )  T19   T9 )
          (nd (nd (nd (nd (lf 96234181044) (lf 12025014) (lf 1002)) (nd (lf 42108091026) (lf 12025014) (lf 1002)) (nd (lf 6018019008) (lf 3007005) (lf 1002)))  T20   T6 ) (nd (nd (nd (lf 90219169041) (lf 12025014) (lf 1002)) (nd (lf 42108091026) (lf 12025014) (lf 1002)) (nd (lf 6018019008) (lf 3007005) (lf 1002)))  T20   T6 )  T9 ))
        (nd
          (nd (nd (nd (nd (lf 105157053) (lf 12013) (lf 1)) (nd (lf 33057025) (lf 12013) (lf 1)) (nd (lf 3007005) (lf 2003) (lf 1)))  T15   T4 )  T22   T5 )
          (nd (nd (nd (nd (lf 96144049) (lf 12013) (lf 1)) (nd (lf 33057025) (lf 12013) (lf 1)) (nd (lf 3007005) (lf 2003) (lf 1)))  T15   T4 )  T22   T5 )
           T12 )
        (nd
           T17 
           T18 
           T3 )))


/-- The Newton coefficient `k` of the column with code `c`. -/
def tc818 (c k : ℕ) : ℕ := G818 k (lookC818 7 TAB818 c)

/-- The sum of the coefficients `k` over a list of columns. -/
def sumk818 (l : List Column) (k : ℕ) : ℕ := (l.map (fun s => tc818 s.val k)).sum

/-- The five sums over a list of columns, with accumulators. -/
def acc818 : List Column → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | [], a0, a1, a2, a3, a4 => (a0, a1, a2, a3, a4)
  | s :: l, a0, a1, a2, a3, a4 =>
      acc818 l (a0 + tc818 s.val 0) (a1 + tc818 s.val 1) (a2 + tc818 s.val 2)
        (a3 + tc818 s.val 3) (a4 + tc818 s.val 4)

theorem acc_eq818 : ∀ (l : List Column) (a0 a1 a2 a3 a4 : ℕ),
    acc818 l a0 a1 a2 a3 a4 = (a0 + sumk818 l 0, a1 + sumk818 l 1, a2 + sumk818 l 2,
      a3 + sumk818 l 3, a4 + sumk818 l 4)
  | [], a0, a1, a2, a3, a4 => by simp [acc818, sumk818]
  | s :: l, a0, a1, a2, a3, a4 => by
    rw [acc818, acc_eq818 l]
    simp only [sumk818, List.map_cons, List.sum_cons, Prod.mk.injEq]
    omega

/-- The comparison of the five sums with the coefficients of the column with code `c`. -/
def eq5_818 (c : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  | (x0, x1, x2, x3, x4) =>
    (x0 == tc818 c 1) && (x1 == tc818 c 2) && (x2 == tc818 c 3) && (x3 == tc818 c 4) && (x4 == 0)

/-- The five step identities for the column with code `c`. -/
def chk818 (c : ℕ) : Bool :=
  if h : c < 2187 then eq5_818 c (acc818 (changes ⟨c, h⟩) 0 0 0 0 0) else true

/-- `chk818` on the codes `lo, lo + 1, ..., lo + n - 1`. -/
def all818 (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chk818 lo && all818 (lo + 1) n

theorem all_sound818 : ∀ (n lo : ℕ), all818 lo n = true →
    ∀ c, lo ≤ c → c < lo + n → chk818 c = true
  | 0, lo, _, c, h1, h2 => by omega
  | n + 1, lo, h, c, h1, h2 => by
    rw [all818, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact h.1
    · exact all_sound818 n (lo + 1) h.2 c h1' (by omega)

theorem chunk1_818 : all818 0 729 = true := by
  decide +kernel

theorem chunk2_818 : all818 729 729 = true := by
  decide +kernel

theorem chunk3_818 : all818 1458 729 = true := by
  decide +kernel

theorem chk_all818 (c : ℕ) (hc : c < 2187) : chk818 c = true := by
  rcases (show c < 729 ∨ (729 ≤ c ∧ c < 1458) ∨ 1458 ≤ c by omega) with h | ⟨h1, h2⟩ | h
  · exact all_sound818 729 0 chunk1_818 c (Nat.zero_le _) (by omega)
  · exact all_sound818 729 729 chunk2_818 c h1 (by omega)
  · exact all_sound818 729 1458 chunk3_818 c h (by omega)

theorem step818 (s : Column) (k : ℕ) (hk : k ≤ 4) :
    sumk818 (changes s) k = tc818 s.val (k + 1) := by
  have h := chk_all818 s.val s.isLt
  rw [chk818, dif_pos s.isLt, acc_eq818] at h
  simp only [eq5_818, zero_add, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have h5 : tc818 s.val 5 = 0 := by simp [tc818, G818]
  interval_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · rw [h5]; exact h4

theorem lsum818 (n : ℕ) : ∀ l : List Column,
    (l.map (fun s => ∑ k ∈ Finset.range 5, tc818 s.val k * n.choose k)).sum =
      ∑ k ∈ Finset.range 5, sumk818 l k * n.choose k
  | [] => by simp [sumk818]
  | s :: l => by
    rw [List.map_cons, List.sum_cons, lsum818 n l]
    simp only [sumk818, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]

theorem cnt818 (n : ℕ) : ∀ s : Column,
    countFrom n s = ∑ k ∈ Finset.range 5, tc818 s.val k * n.choose k := by
  induction n with
  | zero =>
    intro s
    simp [countFrom, Finset.sum_range_succ, tc818, G818]
  | succ n ih =>
    intro s
    have hf : countFrom n = fun s => ∑ k ∈ Finset.range 5, tc818 s.val k * n.choose k :=
      funext ih
    rw [countFrom, hf, lsum818 n (changes s)]
    have e2 : ∀ k ∈ Finset.range 5,
        sumk818 (changes s) k * n.choose k = tc818 s.val (k + 1) * n.choose k := by
      intro k hk
      rw [step818 s k (by simp at hk; omega)]
    rw [Finset.sum_congr rfl e2]
    have h5 : tc818 s.val 5 = 0 := by simp [tc818, G818]
    have h0 : tc818 s.val 0 = 1 := by simp [tc818, G818]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_succ_succ',
      Nat.choose_zero_right, h5, h0]
    ring

/-- The sum of `f 0, ..., f (n - 1)` by structural recursion. -/
def rsum818 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rsum818 f n + f n

theorem rsum_eq818 (f : ℕ → ℕ) : ∀ n, ∑ i ∈ Finset.range n, f i = rsum818 f n
  | 0 => by simp [rsum818]
  | n + 1 => by rw [Finset.sum_range_succ, rsum_eq818 f n, rsum818]

theorem tot818 : rsum818 (fun c => tc818 c 0) 2187 = 2187 ∧
    rsum818 (fun c => tc818 c 1) 2187 = 11262 ∧
    rsum818 (fun c => tc818 c 2) 2187 = 18058 ∧
    rsum818 (fun c => tc818 c 3) 2187 = 12246 ∧
    rsum818 (fun c => tc818 c 4) 2187 = 3264 := by
  decide +kernel

theorem a_binom818 (n : ℕ) : a n = 2187 + 11262 * n.choose 1 + 18058 * n.choose 2 +
    12246 * n.choose 3 + 3264 * n.choose 4 := by
  unfold a
  rw [List.sum_ofFn]
  simp only [cnt818]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ s : Column, tc818 s.val k * n.choose k =
      rsum818 (fun c => tc818 c k) 2187 * n.choose k := by
    intro k
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun c => tc818 c k) 2187,
      rsum_eq818]
  simp only [hk, Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4⟩ := tot818
  rw [h0, h1, h2, h3, h4, Nat.choose_zero_right, mul_one, zero_add]

theorem choose_q818 (n : ℕ) :
    ((n.choose 1 : ℕ) : ℚ) = n ∧
    ((n.choose 2 : ℕ) : ℚ) = n * (n - 1) / 2 ∧
    ((n.choose 3 : ℕ) : ℚ) = n * (n - 1) * (n - 2) / 6 ∧
    ((n.choose 4 : ℕ) : ℚ) = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Nat.choose_succ_succ' n 0, Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2,
      Nat.choose_succ_succ' n 3]
    push_cast
    rw [h1, h2, h3, h4, Nat.choose_zero_right]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem a_closed818 (n : ℕ) :
    a n = 136 * n ^ 4 + 1225 * n ^ 3 + 4402 * n ^ 2 + 5499 * n + 2187 := by
  have h := a_binom818 n
  have hq : (a n : ℚ) = 136 * (n : ℚ) ^ 4 + 1225 * (n : ℚ) ^ 3 + 4402 * (n : ℚ) ^ 2 +
      5499 * (n : ℚ) + 2187 := by
    rw [h]
    obtain ⟨h1, h2, h3, h4⟩ := choose_q818 n
    push_cast
    rw [h1, h2, h3, h4]
    ring
  exact_mod_cast hq

theorem rec818 (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 5 * (a (n - 1) : ℤ) - 10 * (a (n - 2) : ℤ) + 10 * (a (n - 3) : ℤ) -
      5 * (a (n - 4) : ℤ) + (a (n - 5) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega]
  simp only [a_closed818]
  push_cast
  ring

/-- The quartic of the closed form, over the integers. -/
def Q818 (n : ℤ) : ℤ := 136 * n ^ 4 + 1225 * n ^ 3 + 4402 * n ^ 2 + 5499 * n + 2187

open PowerSeries in
theorem gf_generic818 (f : ℕ → ℤ) (hf0 : f 0 = 0) (hf : ∀ n, f (n + 1) = Q818 ((n : ℤ) + 1)) :
    PowerSeries.mk f * (1 - X) ^ 5 =
      X * (13449 - 24476 * X + 23038 * X ^ 2 - 10934 * X ^ 3 + 2187 * X ^ 4) := by
  have key : PowerSeries.mk f * (1 - X) ^ 5 =
      C 1 * (PowerSeries.mk f * X ^ 0) - C 5 * (PowerSeries.mk f * X ^ 1) +
        C 10 * (PowerSeries.mk f * X ^ 2) - C 10 * (PowerSeries.mk f * X ^ 3) +
        C 5 * (PowerSeries.mk f * X ^ 4) - C 1 * (PowerSeries.mk f * X ^ 5) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℤ⟦X⟧) * (13449 - 24476 * X + 23038 * X ^ 2 - 10934 * X ^ 3 + 2187 * X ^ 4) =
      C 13449 * X ^ 1 - C 24476 * X ^ 2 + C 23038 * X ^ 3 - C 10934 * X ^ 4 +
        C 2187 * X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 6
  · interval_cases k <;> simp [hf0, hf, Q818] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    simp only [show 0 ≤ j + 6 by omega, show 1 ≤ j + 6 by omega, show 2 ≤ j + 6 by omega,
      show 3 ≤ j + 6 by omega, show 4 ≤ j + 6 by omega, show 5 ≤ j + 6 by omega,
      show j + 6 - 0 = (j + 5) + 1 by omega, show j + 6 - 1 = (j + 4) + 1 by omega,
      show j + 6 - 2 = (j + 3) + 1 by omega, show j + 6 - 3 = (j + 2) + 1 by omega,
      show j + 6 - 4 = (j + 1) + 1 by omega, show j + 6 - 5 = j + 1 by omega,
      show ¬ (j + 6 = 1) by omega, show ¬ (j + 6 = 2) by omega, show ¬ (j + 6 = 3) by omega,
      show ¬ (j + 6 = 4) by omega, show ¬ (j + 6 = 5) by omega, if_true, if_false, hf]
    simp only [Q818]
    push_cast
    ring

open PowerSeries in
theorem gen_fun818 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - X) ^ 5 =
      X * (13449 - 24476 * X + 23038 * X ^ 2 - 10934 * X ^ 3 + 2187 * X ^ 4) := by
  refine gf_generic818 _ (by simp) fun n => ?_
  simp only [Nat.succ_ne_zero, if_false, Q818]
  rw [a_closed818]
  push_cast
  ring


end A250818P

namespace A250818Q
open OMA.S_oeis_a250818_c2

/-! New here: the column recursion counts the arrays of the entry's name. -/

/-- Digit `i` (from the least significant) of `v` in base 3. -/
def dig (v i : ℕ) : ℕ := v / 3 ^ i % 3

/-- The two conditions on a 2 X 2 block with upper row (a, b) and lower row (c, d). -/
def cond (a b c d : ℕ) : Prop := b + c ≤ d + a ∧ min a c ≤ min b d

instance (a b c d : ℕ) : Decidable (cond a b c d) := by unfold cond; infer_instance

/-- Two column codes can be adjacent (old column `s`, new column `t`). -/
def compat (s t : ℕ) : Prop := ∀ i < 6, cond (dig s i) (dig t i) (dig s (i+1)) (dig t (i+1))

instance (s t : ℕ) : Decidable (compat s t) := by unfold compat; infer_instance

lemma dig_zero (a v : ℕ) (ha : a < 3) : dig (a + 3 * v) 0 = a := by
  unfold dig; simp; omega

lemma dig_succ (a v i : ℕ) (ha : a < 3) : dig (a + 3 * v) (i + 1) = dig v i := by
  unfold dig
  rw [pow_succ', ← Nat.div_div_eq_div_mul]
  have : (a + 3 * v) / 3 = v := by omega
  rw [this]

lemma dig0 (v : ℕ) : dig v 0 = v % 3 := by simp [dig]

lemma mem_tails : ∀ (h old a b T : ℕ), a < 3 → b < 3 →
    (T ∈ A250818P.tails h old a b ↔ T < 3 ^ h ∧ ∀ i < h,
      cond (dig (a + 3 * old) i) (dig (b + 3 * T) i) (dig (a + 3 * old) (i+1))
        (dig (b + 3 * T) (i+1)))
  | 0, old, a, b, T, ha, hb => by simp [A250818P.tails]
  | h+1, old, a, b, T, ha, hb => by
    rw [A250818P.tails, List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, hT⟩
      rw [List.mem_range] at hd
      split_ifs at hT with hc
      · obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
        rw [mem_tails h (old/3) (old%3) d T' (Nat.mod_lt _ (by norm_num)) hd] at hT'
        obtain ⟨hlt, hall⟩ := hT'
        refine ⟨by rw [pow_succ]; omega, fun i hi => ?_⟩
        rcases i with _ | i
        · rw [dig_zero _ _ ha, dig_zero _ _ hb, dig_succ _ _ _ ha, dig_succ _ _ _ hb, dig0,
            dig_zero _ _ hd]
          exact hc
        · rw [dig_succ _ _ _ ha, dig_succ _ _ _ hb, dig_succ _ _ _ ha, dig_succ _ _ _ hb]
          have := hall i (by omega)
          rwa [show old % 3 + 3 * (old / 3) = old by omega] at this
      · simp at hT
    · rintro ⟨hlt, hall⟩
      refine ⟨T % 3, List.mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
      have h0 := hall 0 (by omega)
      rw [dig_zero _ _ ha, dig_zero _ _ hb, dig_succ _ _ _ ha, dig_succ _ _ _ hb, dig0, dig0] at h0
      unfold cond at h0
      rw [if_pos h0]
      refine List.mem_map.2 ⟨T / 3, ?_, by omega⟩
      rw [mem_tails h (old/3) (old%3) (T%3) (T/3) (Nat.mod_lt _ (by norm_num))
        (Nat.mod_lt _ (by norm_num))]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ] at hlt; omega
      · have := hall (i+1) (by omega)
        rw [dig_succ _ _ _ ha, dig_succ _ _ _ hb, dig_succ _ _ _ ha, dig_succ _ _ _ hb] at this
        rw [show old % 3 + 3 * (old / 3) = old by omega, show T % 3 + 3 * (T / 3) = T by omega]
        exact this

lemma nodup_fm (g : ℕ → List ℕ) (hg : ∀ d, (g d).Nodup) :
    ((List.range 3).flatMap (fun d => (g d).map (fun t => d + 3 * t))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun d hd => (hg d).map (fun x y h => by omega), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun d hd d' hd' hne => ?_
  intro z hz hz'
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hz
  obtain ⟨t', _, ht'⟩ := List.mem_map.1 hz'
  rw [List.mem_range] at hd hd'
  omega

lemma nodup_tails : ∀ (h old a b : ℕ), (A250818P.tails h old a b).Nodup
  | 0, old, a, b => by simp [A250818P.tails]
  | h+1, old, a, b => by
    have e : A250818P.tails (h+1) old a b = (List.range 3).flatMap (fun d =>
        (if b + old % 3 ≤ d + a ∧ min a (old % 3) ≤ min b d then
          A250818P.tails h (old / 3) (old % 3) d else []).map (fun t => d + 3 * t)) := by
      rw [A250818P.tails]
      congr 1
      funext d
      split_ifs <;> simp
    rw [e]
    refine nodup_fm _ fun d => ?_
    split_ifs
    · exact nodup_tails h _ _ _
    · simp

lemma compat_self (s : ℕ) : compat s s := fun i _ => ⟨by omega, le_refl _⟩

lemma mem_changes (s t : A250818P.Column) :
    t ∈ A250818P.changes s ↔ t ≠ s ∧ compat s t := by
  unfold A250818P.changes
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, hf⟩
    by_cases h1 : u < 2187
    · rw [dif_pos h1] at hf
      by_cases h2 : u = s.val
      · rw [if_pos h2] at hf; exact absurd hf (by simp)
      · rw [if_neg h2] at hf
        simp only [Option.some.injEq] at hf
        subst hf
        refine ⟨fun h => h2 (by rw [← h]), ?_⟩
        obtain ⟨b, hb, hu⟩ := List.mem_flatMap.1 hu
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hu
        rw [List.mem_range] at hb
        rw [mem_tails 6 _ _ _ _ (Nat.mod_lt _ (by norm_num)) hb,
          show s.val % 3 + 3 * (s.val / 3) = s.val by omega] at hT
        intro i hi
        exact hT.2 i hi
    · rw [dif_neg h1] at hf; exact absurd hf (by simp)
  · rintro ⟨hne, hc⟩
    refine ⟨t.val, ?_, ?_⟩
    · refine List.mem_flatMap.2 ⟨t.val % 3, List.mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
      refine List.mem_map.2 ⟨t.val / 3, ?_, by omega⟩
      rw [mem_tails 6 _ _ _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)),
        show s.val % 3 + 3 * (s.val / 3) = s.val by omega,
        show t.val % 3 + 3 * (t.val / 3) = t.val by omega]
      exact ⟨by have := t.isLt; norm_num; omega, hc⟩
    · rw [dif_pos t.isLt, if_neg (fun h => hne (Fin.ext h))]

lemma nodup_changes (s : A250818P.Column) : (A250818P.changes s).Nodup := by
  unfold A250818P.changes
  refine List.Nodup.filterMap ?_ (nodup_fm _ fun d => nodup_tails _ _ _ _)
  intro u u' v hu hu'
  have key : ∀ w, v ∈ (if h : w < 2187 then (if w = s.val then none else some ⟨w, h⟩) else
      (none : Option A250818P.Column)) → w = v.val := by
    intro w hw
    by_cases h1 : w < 2187
    · rw [dif_pos h1] at hw
      by_cases h2 : w = s.val
      · rw [if_pos h2] at hw; simp at hw
      · rw [if_neg h2] at hw; simp only [Option.mem_def, Option.some.injEq] at hw; rw [← hw]
    · rw [dif_neg h1] at hw; simp at hw
  exact (key u hu).trans (key u' hu').symm

lemma step (n : ℕ) (s : A250818P.Column) :
    A250818P.countFrom (n+1) s = ∑ t : A250818P.Column,
      if compat s t then A250818P.countFrom n t else 0 := by
  classical
  rw [A250818P.countFrom, ← List.sum_toFinset _ (nodup_changes s)]
  have e : (A250818P.changes s).toFinset = Finset.univ.filter (fun t => t ≠ s ∧ compat s t) := by
    ext t; simp [mem_changes]
  rw [e, Finset.sum_filter]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have hs1 : (if compat (s : ℕ) (s : ℕ) then A250818P.countFrom n s else 0) =
      A250818P.countFrom n s := if_pos (compat_self _)
  have hs2 : (if s ≠ s ∧ compat (s : ℕ) (s : ℕ) then A250818P.countFrom n s else 0) = 0 :=
    if_neg (fun h => h.1 rfl)
  rw [hs1, hs2, zero_add, add_right_inj]
  refine Finset.sum_congr rfl fun t ht => ?_
  have : t ≠ s := Finset.ne_of_mem_erase ht
  simp [this]

/-- Column sequences of length `n` after the column `s`. -/
def Chain (n : ℕ) (s : A250818P.Column) (g : Fin n → A250818P.Column) : Prop :=
  ∀ j : Fin n, compat ((Fin.cons s g : Fin (n+1) → A250818P.Column) j.castSucc)
    ((Fin.cons s g : Fin (n+1) → A250818P.Column) j.succ)

lemma chain_cons (n : ℕ) (s t : A250818P.Column) (g : Fin n → A250818P.Column) :
    Chain (n+1) s (Fin.cons t g) ↔ compat s t ∧ Chain n t g := by
  unfold Chain
  rw [Fin.forall_fin_succ]
  apply and_congr
  · simp
  · apply forall_congr'
    intro j
    have e1 : (Fin.cons s (Fin.cons t g) : Fin (n+2) → A250818P.Column) j.succ.castSucc =
        (Fin.cons t g : Fin (n+1) → A250818P.Column) j.castSucc := by
      rw [← Fin.succ_castSucc, Fin.cons_succ]
    have e2 : (Fin.cons s (Fin.cons t g) : Fin (n+2) → A250818P.Column) j.succ.succ =
        (Fin.cons t g : Fin (n+1) → A250818P.Column) j.succ := by
      rw [Fin.cons_succ]
    rw [e1, e2]

lemma card_chain (n : ℕ) : ∀ s : A250818P.Column,
    Nat.card {g : Fin n → A250818P.Column // Chain n s g} = A250818P.countFrom n s := by
  induction n with
  | zero =>
    intro s
    have : ∀ g : Fin 0 → A250818P.Column, Chain 0 s g := fun g j => j.elim0
    simp [this, A250818P.countFrom]
  | succ n ih =>
    intro s
    have e : {g : Fin (n+1) → A250818P.Column // Chain (n+1) s g} ≃
        {p : A250818P.Column × (Fin n → A250818P.Column) // compat s p.1 ∧ Chain n p.1 p.2} :=
      (Equiv.subtypeEquiv (Fin.consEquiv (fun _ => A250818P.Column)) (fun p => by
        rw [← chain_cons]; rfl)).symm
    rw [Nat.card_congr (e.trans (Equiv.subtypeProdEquivSigmaSubtype
      (fun (t : A250818P.Column) (g : Fin n → A250818P.Column) => compat s t ∧ Chain n t g))),
      Nat.card_sigma, step]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : compat s t
    · simp only [ht, true_and, if_true]; exact ih t
    · simp [ht]

/-- A column of the array, as its code in base 3 (row 0 the least significant digit). -/
def enc : (Fin 7 → Fin 3) ≃ A250818P.Column :=
  finFunctionFinEquiv.trans (finCongr (by norm_num))

lemma dig_enc (v : Fin 7 → Fin 3) (i : ℕ) (hi : i < 7) : dig (enc v) i = v ⟨i, hi⟩ := by
  have h := congrArg (fun w : Fin 7 → Fin 3 => ((w ⟨i, hi⟩ : Fin 3) : ℕ))
    (finFunctionFinEquiv.symm_apply_apply v)
  exact h

lemma compat_enc (u v : Fin 7 → Fin 3) :
    compat (enc u) (enc v) ↔ ∀ (i : ℕ) (hi : i < 6),
      cond (u ⟨i, by omega⟩) (v ⟨i, by omega⟩) (u ⟨i+1, by omega⟩) (v ⟨i+1, by omega⟩) := by
  unfold compat
  apply forall_congr'; intro i
  constructor
  · intro h hi
    have := h hi
    rwa [dig_enc u i (by omega), dig_enc v i (by omega), dig_enc u (i+1) (by omega),
      dig_enc v (i+1) (by omega)] at this
  · intro h hi
    rw [dig_enc u i (by omega), dig_enc v i (by omega), dig_enc u (i+1) (by omega),
      dig_enc v (i+1) (by omega)]
    exact h hi

lemma goodIff {n : ℕ} (x : Fin 7 → Fin (n + 1) → Fin 3) :
    Good x ↔ ∀ (k : Fin n) (i : ℕ) (hi : i < 6),
      cond (x ⟨i, by omega⟩ k.castSucc) (x ⟨i, by omega⟩ k.succ) (x ⟨i+1, by omega⟩ k.castSucc)
        (x ⟨i+1, by omega⟩ k.succ) := by
  constructor
  · rintro ⟨h1, h2⟩ k i hi
    have a1 := h1 ⟨i, by omega⟩ ⟨i+1, by omega⟩ k.castSucc k.succ rfl (by simp)
    have a2 := h2 ⟨i, by omega⟩ ⟨i+1, by omega⟩ k.castSucc k.succ rfl (by simp)
    refine ⟨by omega, ?_⟩
    rw [min_comm (x ⟨i, by omega⟩ k.castSucc : ℕ), min_comm (x ⟨i, by omega⟩ k.succ : ℕ)]
    exact a2
  · intro h
    refine ⟨fun i i' j j' hi hj => ?_, fun i i' j j' hi hj => ?_⟩
    · obtain ⟨i, hi7⟩ := i; obtain ⟨i', hi'7⟩ := i'; obtain ⟨j, hjn⟩ := j; obtain ⟨j', hj'n⟩ := j'
      simp only at hi hj; subst hi hj
      have := (h ⟨j, by omega⟩ i (by omega)).1
      simp only [Fin.castSucc_mk, Fin.succ_mk] at this
      omega
    · obtain ⟨i, hi7⟩ := i; obtain ⟨i', hi'7⟩ := i'; obtain ⟨j, hjn⟩ := j; obtain ⟨j', hj'n⟩ := j'
      simp only at hi hj; subst hi hj
      have := (h ⟨j, by omega⟩ i (by omega)).2
      simp only [Fin.castSucc_mk, Fin.succ_mk] at this
      rw [min_comm (x ⟨i + 1, hi'7⟩ ⟨j, hjn⟩ : ℕ), min_comm (x ⟨i + 1, hi'7⟩ ⟨j + 1, hj'n⟩ : ℕ)]
      exact this

lemma a_eq (n : ℕ) : a n = A250818P.a n := by
  let E : (Fin 7 → Fin (n + 1) → Fin 3) ≃ (Fin (n + 1) → A250818P.Column) :=
    (Equiv.piComm (fun (_ : Fin 7) (_ : Fin (n + 1)) => Fin 3)).trans
      (Equiv.arrowCongr (Equiv.refl _) enc)
  have hE : ∀ x k, E x k = enc (fun i => x i k) := fun _ _ => rfl
  have e1 : {x : Fin 7 → Fin (n + 1) → Fin 3 // Good x} ≃
      {f : Fin (n + 1) → A250818P.Column // ∀ k : Fin n, compat (f k.castSucc) (f k.succ)} :=
    Equiv.subtypeEquiv E (fun x => by
      rw [goodIff]
      simp only [hE, compat_enc])
  have e2 : {f : Fin (n + 1) → A250818P.Column // ∀ k : Fin n, compat (f k.castSucc) (f k.succ)} ≃
      {p : A250818P.Column × (Fin n → A250818P.Column) // Chain n p.1 p.2} :=
    (Equiv.subtypeEquiv (Fin.consEquiv (fun _ => A250818P.Column)) (fun p => Iff.rfl)).symm
  rw [a, Nat.card_congr ((e1.trans e2).trans (Equiv.subtypeProdEquivSigmaSubtype
    (fun (s : A250818P.Column) (g : Fin n → A250818P.Column) => Chain n s g))), Nat.card_sigma,
    A250818P.a, List.sum_ofFn]
  exact Finset.sum_congr rfl fun s _ => card_chain n s

end A250818Q

theorem OMA.solution : type_of% @OMA.S_oeis_a250818_c2.main := by
  have e : OMA.S_oeis_a250818_c2.a = A250818P.a := funext A250818Q.a_eq
  rw [e]
  exact ⟨fun n _ => A250818P.a_closed818 n, fun n hn => A250818P.rec818 n hn,
    A250818P.gen_fun818⟩
