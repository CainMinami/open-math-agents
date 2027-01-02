import OMAStatements.S_oeis_a250859_c2
import Mathlib

/-!
Proof for the corrected statement of OEIS A250859 (eight-row arrays).

The layered sum `aL n` from the parent proof satisfies the sextic, the recurrence and the
generating function. The generic row-by-row bijection (from the seven-row sibling) shows that
the arrays counted by the statement are exactly counted by `aL n`.
-/

namespace OMA.P_oeis_a250859_c2

def stepOK (s t : ℕ) : Bool :=
  decide (t%4 + s/4 ≤ t/4 + s%4 ∧ min (s%4) (s/4) ≤ min (t%4) (t/4))

def topWays : ℕ → ℕ → ℕ → ℚ
  | 0, s, e => if s/4 = e then 1 else 0
  | n+1, s, e => ∑ t ∈ Finset.range 16, if stepOK s t then topWays n t e else 0

def extras : ℕ → ℕ → ℚ
  | 0, w => if w = 0 then 1 else 0
  | n+1, w => ∑ j ∈ Finset.range (w+1), extras n (w-j)

def layer (n : ℕ) : ℕ → ℕ → ℚ
  | 0, u => ∑ s ∈ Finset.range 16, topWays n s (s/4+u)
  | h+1, u => ((4-u : ℕ) : ℚ) * ∑ v ∈ Finset.range (u+1), layer n h v * extras n (u-v)

def aL (n : ℕ) : ℚ := ∑ u ∈ Finset.range 4, layer n 6 u

section PartOne

open PowerSeries Finset

/-- Binomial-basis coefficients `cf s e i` of `n ↦ topWays n s e`. -/
def cfT : List (List (List ℕ)) := [[[1], [0, 2], [0, 3, 4], [0, 4, 12, 8], [], [], []], [[1, 1], [0, 3, 3], [0, 4, 11, 7], [0, 4, 21, 31, 14], [], [], []], [[1, 2, 1], [0, 4, 8, 4], [0, 4, 18, 24, 10], [0, 4, 28, 64, 60, 20], [], [], []], [[1, 3, 3, 1], [0, 4, 12, 12, 4], [0, 4, 22, 42, 34, 10], [0, 4, 32, 92, 124, 80, 20], [], [], []], [[], [1], [0, 2], [0, 3, 4], [], [], []], [[], [1], [0, 2], [0, 3, 4], [], [], []], [[], [1, 1], [0, 3, 3], [0, 3, 9, 6], [], [], []], [[], [1, 2, 1], [0, 3, 6, 3], [0, 3, 12, 15, 6], [], [], []], [[], [], [1], [0, 2], [], [], []], [[], [], [1], [0, 2], [], [], []], [[], [], [1], [0, 2], [], [], []], [[], [], [1, 1], [0, 2, 2], [], [], []], [[], [], [], [1], [], [], []], [[], [], [], [1], [], [], []], [[], [], [], [1], [], [], []], [[], [], [], [1], [], [], []]]

def cf (s e i : ℕ) : ℕ := ((cfT.getD s []).getD e []).getD i 0

theorem cf_base : ∀ s < 16, ∀ e < 7, cf s e 0 = (if s / 4 = e then 1 else 0) ∧ cf s e 7 = 0 := by
  decide +kernel

theorem cf_step : ∀ s < 16, ∀ e < 7, ∀ i < 7,
    (∑ t ∈ range 16, if stepOK s t then cf t e i else 0) = cf s e i + cf s e (i + 1) := by
  decide +kernel

theorem shift (f : ℕ → ℚ) (n : ℕ) : ∀ D : ℕ,
    (∑ i ∈ range (D + 1), f i * ((n + 1).choose i : ℚ)) + f (D + 1) * (n.choose D : ℚ) =
      ∑ i ∈ range (D + 1), (f i + f (i + 1)) * (n.choose i : ℚ)
  | 0 => by simp
  | D + 1 => by
    have h := shift f n D
    rw [sum_range_succ, sum_range_succ (fun i => (f i + f (i + 1)) * (n.choose i : ℚ)), ← h,
      Nat.choose_succ_succ']
    push_cast; ring

theorem top_eq (n : ℕ) : ∀ s e, s < 16 → e < 7 →
    topWays n s e = ∑ i ∈ range 7, (cf s e i : ℚ) * (n.choose i : ℚ) := by
  induction n with
  | zero =>
    intro s e hs he
    rw [sum_range_succ']
    simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, sum_const_zero, zero_add,
      Nat.choose_self, Nat.cast_one, mul_one]
    rw [(cf_base s hs e he).1, topWays]
    split_ifs <;> simp
  | succ n ih =>
    intro s e hs he
    rw [topWays]
    have h1 : ∀ t ∈ range 16, (if stepOK s t then topWays n t e else 0) =
        ∑ i ∈ range 7, (if stepOK s t then (cf t e i : ℚ) else 0) * (n.choose i : ℚ) := by
      intro t ht
      rw [ih t e (mem_range.1 ht) he]
      split_ifs <;> simp
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ i ∈ range 7,
        (∑ t ∈ range 16, (if stepOK s t then (cf t e i : ℚ) else 0) * (n.choose i : ℚ)) =
          ((cf s e i : ℚ) + (cf s e (i + 1) : ℚ)) * (n.choose i : ℚ) := by
      intro i hi
      rw [← sum_mul]
      congr 1
      have h := congrArg (Nat.cast : ℕ → ℚ) (cf_step s hs e he i (mem_range.1 hi))
      push_cast at h
      exact h
    rw [sum_congr rfl h2]
    have hs' := shift (fun i => (cf s e i : ℚ)) n 6
    rw [← hs', (cf_base s hs e he).2]
    simp

theorem ch (n : ℕ) : (n.choose 0 : ℚ) = 1 ∧ (n.choose 1 : ℚ) = n ∧
    (n.choose 2 : ℚ) = n * (n - 1) / 2 ∧ (n.choose 3 : ℚ) = n * (n - 1) * (n - 2) / 6 ∧
    (n.choose 4 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) / 24 ∧
    (n.choose 5 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 ∧
    (n.choose 6 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast; simp
    · rw [Nat.choose_succ_succ' n 1]; push_cast; rw [h1, h2]; ring
    · rw [Nat.choose_succ_succ' n 2]; push_cast; rw [h2, h3]; ring
    · rw [Nat.choose_succ_succ' n 3]; push_cast; rw [h3, h4]; ring
    · rw [Nat.choose_succ_succ' n 4]; push_cast; rw [h4, h5]; ring
    · rw [Nat.choose_succ_succ' n 5]; push_cast; rw [h5, h6]; ring

theorem ex_eq (n : ℕ) : extras n 0 = 1 ∧ extras n 1 = n ∧ extras n 2 = n * (n + 1) / 2 ∧
    extras n 3 = n * (n + 1) * (n + 2) / 6 := by
  induction n with
  | zero => simp [extras]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [extras, sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self,
        show (1 : ℕ) - 1 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl,
        show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
        show (3 : ℕ) - 3 = 0 from rfl, h0, h1, h2, h3] <;> push_cast <;> ring

/-- Column sums of the coefficient table for the first layer. -/
def gtab : List (List ℕ) := [[16, 10, 5, 1, 0, 0, 0], [0, 31, 34, 19, 4, 0, 0], [0, 27, 84, 94, 50, 10, 0], [0, 16, 93, 195, 198, 100, 20]]

def gg (u i : ℕ) : ℕ := (gtab.getD u []).getD i 0

theorem gg_eq : ∀ u < 4, ∀ i < 7, (∑ s ∈ range 16, cf s (s / 4 + u) i) = gg u i := by
  decide +kernel

theorem lay0 (n u : ℕ) (hu : u < 4) : layer n 0 u =
    ∑ i ∈ range 7, (gg u i : ℚ) * (n.choose i : ℚ) := by
  rw [layer]
  have h1 : ∀ s ∈ range 16, topWays n s (s / 4 + u) =
      ∑ i ∈ range 7, (cf s (s / 4 + u) i : ℚ) * (n.choose i : ℚ) := by
    intro s hs
    have := mem_range.1 hs
    exact top_eq n s _ this (by omega)
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← sum_mul, ← gg_eq u hu i (mem_range.1 hi)]
  push_cast
  rfl

theorem L0_0 (n : ℕ) : layer n 0 0 = (16:ℚ) + (47/6:ℚ)*(n:ℚ)^1 + (2:ℚ)*(n:ℚ)^2 + (1/6:ℚ)*(n:ℚ)^3 := by
  rw [lay0 n 0 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ch n
  simp only [sum_range_succ, sum_range_zero, gg, gtab, List.getD_cons_succ, List.getD_cons_zero, c0, c1, c2, c3, c4, c5, c6]
  push_cast; ring

theorem L0_1 (n : ℕ) : layer n 0 1 = (58/3:ℚ)*(n:ℚ)^1 + (28/3:ℚ)*(n:ℚ)^2 + (13/6:ℚ)*(n:ℚ)^3 + (1/6:ℚ)*(n:ℚ)^4 := by
  rw [lay0 n 1 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ch n
  simp only [sum_range_succ, sum_range_zero, gg, gtab, List.getD_cons_succ, List.getD_cons_zero, c0, c1, c2, c3, c4, c5, c6]
  push_cast; ring

theorem L0_2 (n : ℕ) : layer n 0 2 = (35/6:ℚ)*(n:ℚ)^1 + (55/4:ℚ)*(n:ℚ)^2 + (73/12:ℚ)*(n:ℚ)^3 + (5/4:ℚ)*(n:ℚ)^4 + (1/12:ℚ)*(n:ℚ)^5 := by
  rw [lay0 n 2 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ch n
  simp only [sum_range_succ, sum_range_zero, gg, gtab, List.getD_cons_succ, List.getD_cons_zero, c0, c1, c2, c3, c4, c5, c6]
  push_cast; ring

theorem L0_3 (n : ℕ) : layer n 0 3 = (5/3:ℚ)*(n:ℚ)^1 + (205/36:ℚ)*(n:ℚ)^2 + (71/12:ℚ)*(n:ℚ)^3 + (41/18:ℚ)*(n:ℚ)^4 + (5/12:ℚ)*(n:ℚ)^5 + (1/36:ℚ)*(n:ℚ)^6 := by
  rw [lay0 n 3 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ch n
  simp only [sum_range_succ, sum_range_zero, gg, gtab, List.getD_cons_succ, List.getD_cons_zero, c0, c1, c2, c3, c4, c5, c6]
  push_cast; ring

theorem L1_0 (n : ℕ) : layer n 1 0 = (64:ℚ) + (94/3:ℚ)*(n:ℚ)^1 + (8:ℚ)*(n:ℚ)^2 + (2/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L0_0 n]
  push_cast; ring

theorem L1_1 (n : ℕ) : layer n 1 1 = (106:ℚ)*(n:ℚ)^1 + (103/2:ℚ)*(n:ℚ)^2 + (25/2:ℚ)*(n:ℚ)^3 + (1:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L0_0 n, L0_1 n]
  push_cast; ring

theorem L1_2 (n : ℕ) : layer n 1 2 = (83/3:ℚ)*(n:ℚ)^1 + (90:ℚ)*(n:ℚ)^2 + (122/3:ℚ)*(n:ℚ)^3 + (9:ℚ)*(n:ℚ)^4 + (2/3:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L0_0 n, L0_1 n, L0_2 n]
  push_cast; ring

theorem L1_3 (n : ℕ) : layer n 1 3 = (7:ℚ)*(n:ℚ)^1 + (1145/36:ℚ)*(n:ℚ)^2 + (165/4:ℚ)*(n:ℚ)^3 + (593/36:ℚ)*(n:ℚ)^4 + (13/4:ℚ)*(n:ℚ)^5 + (2/9:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L0_0 n, L0_1 n, L0_2 n, L0_3 n]
  push_cast; ring

theorem L2_0 (n : ℕ) : layer n 2 0 = (256:ℚ) + (376/3:ℚ)*(n:ℚ)^1 + (32:ℚ)*(n:ℚ)^2 + (8/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L1_0 n]
  push_cast; ring

theorem L2_1 (n : ℕ) : layer n 2 1 = (510:ℚ)*(n:ℚ)^1 + (497/2:ℚ)*(n:ℚ)^2 + (123/2:ℚ)*(n:ℚ)^3 + (5:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L1_0 n, L1_1 n]
  push_cast; ring

theorem L2_2 (n : ℕ) : layer n 2 2 = (358/3:ℚ)*(n:ℚ)^1 + (1462/3:ℚ)*(n:ℚ)^2 + (671/3:ℚ)*(n:ℚ)^3 + (155/3:ℚ)*(n:ℚ)^4 + (4:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L1_0 n, L1_1 n, L1_2 n]
  push_cast; ring

theorem L2_3 (n : ℕ) : layer n 2 3 = (85/3:ℚ)*(n:ℚ)^1 + (1859/12:ℚ)*(n:ℚ)^2 + (239:ℚ)*(n:ℚ)^3 + (1183/12:ℚ)*(n:ℚ)^4 + (62/3:ℚ)*(n:ℚ)^5 + (3/2:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L1_0 n, L1_1 n, L1_2 n, L1_3 n]
  push_cast; ring

theorem L3_0 (n : ℕ) : layer n 3 0 = (1024:ℚ) + (1504/3:ℚ)*(n:ℚ)^1 + (128:ℚ)*(n:ℚ)^2 + (32/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L2_0 n]
  push_cast; ring

theorem L3_1 (n : ℕ) : layer n 3 1 = (2298:ℚ)*(n:ℚ)^1 + (2243/2:ℚ)*(n:ℚ)^2 + (561/2:ℚ)*(n:ℚ)^3 + (23:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L2_0 n, L2_1 n]
  push_cast; ring

theorem L3_2 (n : ℕ) : layer n 3 2 = (1484/3:ℚ)*(n:ℚ)^1 + (2376:ℚ)*(n:ℚ)^2 + (3305/3:ℚ)*(n:ℚ)^3 + (261:ℚ)*(n:ℚ)^4 + (62/3:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L2_0 n, L2_1 n, L2_2 n]
  push_cast; ring

theorem L3_3 (n : ℕ) : layer n 3 3 = (341/3:ℚ)*(n:ℚ)^1 + (25165/36:ℚ)*(n:ℚ)^2 + (14659/12:ℚ)*(n:ℚ)^3 + (18541/36:ℚ)*(n:ℚ)^4 + (449/4:ℚ)*(n:ℚ)^5 + (76/9:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L2_0 n, L2_1 n, L2_2 n, L2_3 n]
  push_cast; ring

theorem L4_0 (n : ℕ) : layer n 4 0 = (4096:ℚ) + (6016/3:ℚ)*(n:ℚ)^1 + (512:ℚ)*(n:ℚ)^2 + (128/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L3_0 n]
  push_cast; ring

theorem L4_1 (n : ℕ) : layer n 4 1 = (9966:ℚ)*(n:ℚ)^1 + (9737/2:ℚ)*(n:ℚ)^2 + (2451/2:ℚ)*(n:ℚ)^3 + (101:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L3_0 n, L3_1 n]
  push_cast; ring

theorem L4_2 (n : ℕ) : layer n 4 2 = (6040/3:ℚ)*(n:ℚ)^1 + (32620/3:ℚ)*(n:ℚ)^2 + (15227/3:ℚ)*(n:ℚ)^3 + (3665/3:ℚ)*(n:ℚ)^4 + (98:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L3_0 n, L3_1 n, L3_2 n]
  push_cast; ring

theorem L4_3 (n : ℕ) : layer n 4 3 = (455:ℚ)*(n:ℚ)^1 + (108785/36:ℚ)*(n:ℚ)^2 + (17314/3:ℚ)*(n:ℚ)^3 + (88877/36:ℚ)*(n:ℚ)^4 + (1655/3:ℚ)*(n:ℚ)^5 + (763/18:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L3_0 n, L3_1 n, L3_2 n, L3_3 n]
  push_cast; ring

theorem L5_0 (n : ℕ) : layer n 5 0 = (16384:ℚ) + (24064/3:ℚ)*(n:ℚ)^1 + (2048:ℚ)*(n:ℚ)^2 + (512/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L4_0 n]
  push_cast; ring

theorem L5_1 (n : ℕ) : layer n 5 1 = (42186:ℚ)*(n:ℚ)^1 + (41243/2:ℚ)*(n:ℚ)^2 + (10425/2:ℚ)*(n:ℚ)^3 + (431:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L4_0 n, L4_1 n]
  push_cast; ring

theorem L5_2 (n : ℕ) : layer n 5 2 = (24368/3:ℚ)*(n:ℚ)^1 + (47780:ℚ)*(n:ℚ)^2 + (67217/3:ℚ)*(n:ℚ)^3 + (5449:ℚ)*(n:ℚ)^4 + (1322/3:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L4_0 n, L4_1 n, L4_2 n]
  push_cast; ring

theorem L5_3 (n : ℕ) : layer n 5 3 = (5461/3:ℚ)*(n:ℚ)^1 + (152815/12:ℚ)*(n:ℚ)^2 + (311015/12:ℚ)*(n:ℚ)^3 + (134351/12:ℚ)*(n:ℚ)^4 + (10173/4:ℚ)*(n:ℚ)^5 + (198:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L4_0 n, L4_1 n, L4_2 n, L4_3 n]
  push_cast; ring

theorem L6_0 (n : ℕ) : layer n 6 0 = (65536:ℚ) + (96256/3:ℚ)*(n:ℚ)^1 + (8192:ℚ)*(n:ℚ)^2 + (2048/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L5_0 n]
  push_cast; ring

theorem L6_1 (n : ℕ) : layer n 6 1 = (175710:ℚ)*(n:ℚ)^1 + (171857/2:ℚ)*(n:ℚ)^2 + (43563/2:ℚ)*(n:ℚ)^3 + (1805:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L5_0 n, L5_1 n]
  push_cast; ring

theorem L6_2 (n : ℕ) : layer n 6 2 = (97888/3:ℚ)*(n:ℚ)^1 + (613012/3:ℚ)*(n:ℚ)^2 + (288371/3:ℚ)*(n:ℚ)^3 + (70625/3:ℚ)*(n:ℚ)^4 + (1914:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L5_0 n, L5_1 n, L5_2 n]
  push_cast; ring

theorem L6_3 (n : ℕ) : layer n 6 3 = (21845/3:ℚ)*(n:ℚ)^1 + (1901377/36:ℚ)*(n:ℚ)^2 + (337577/3:ℚ)*(n:ℚ)^3 + (1761709/36:ℚ)*(n:ℚ)^4 + (33722/3:ℚ)*(n:ℚ)^5 + (15887/18:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L5_0 n, L5_1 n, L5_2 n, L5_3 n]
  push_cast; ring

theorem closed (n : ℕ) : aL n = (65536:ℚ) + (743119/3:ℚ)*(n:ℚ)^1 + (12645859/36:ℚ)*(n:ℚ)^2 + (462227/2:ℚ)*(n:ℚ)^3 + (2674189/36:ℚ)*(n:ℚ)^4 + (39464/3:ℚ)*(n:ℚ)^5 + (15887/18:ℚ)*(n:ℚ)^6 := by
  simp only [aL, sum_range_succ, sum_range_zero, L6_0 n, L6_1 n, L6_2 n, L6_3 n]
  ring

theorem values : aL 1 = 983950 ∧ aL 2 = 5480917 ∧ aL 3 = 20067117 ∧ aL 4 = 57570016 ∧ aL 5 = 140301126 ∧ aL 6 = 303858745 ∧ aL 7 = 601566177 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [closed] <;> norm_num

theorem den_rec (m : ℕ) : (1:ℚ) * aL (m + 8) + (-7:ℚ) * aL (m + 7) + (21:ℚ) * aL (m + 6) + (-35:ℚ) * aL (m + 5) + (35:ℚ) * aL (m + 4) + (-21:ℚ) * aL (m + 3) + (7:ℚ) * aL (m + 2) + (-1:ℚ) * aL (m + 1) = 0 := by
  rw [closed (m + 8), closed (m + 7), closed (m + 6), closed (m + 5), closed (m + 4), closed (m + 3), closed (m + 2), closed (m + 1)]
  push_cast; ring

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else aL n) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X * (983950 - 1406733*PowerSeries.X + 2363648*PowerSeries.X^2 - 2238796*PowerSeries.X^3 + 1326626*PowerSeries.X^4 - 458751*PowerSeries.X^5 + 65536*PowerSeries.X^6) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else aL n) with hA
  have e1 : A * (1 - X) ^ 7 = C (1 : ℚ) * (A * X ^ 0) + C (-7 : ℚ) * (A * X ^ 1) + C (21 : ℚ) * (A * X ^ 2) + C (-35 : ℚ) * (A * X ^ 3) + C (35 : ℚ) * (A * X ^ 4) + C (-21 : ℚ) * (A * X ^ 5) + C (7 : ℚ) * (A * X ^ 6) + C (-1 : ℚ) * (A * X ^ 7) := by
    simp only [map_intCast, map_natCast, map_ofNat, map_neg, map_one, map_zero]; ring
  have e2 : (X * (983950 - 1406733*X + 2363648*X^2 - 2238796*X^3 + 1326626*X^4 - 458751*X^5 + 65536*X^6) : ℚ⟦X⟧) = X ^ 0 * C (0 : ℚ) + X ^ 1 * C (983950 : ℚ) + X ^ 2 * C (-1406733 : ℚ) + X ^ 3 * C (2363648 : ℚ) + X ^ 4 * C (-2238796 : ℚ) + X ^ 5 * C (1326626 : ℚ) + X ^ 6 * C (-458751 : ℚ) + X ^ 7 * C (65536 : ℚ) := by
    simp only [map_intCast, map_natCast, map_ofNat, map_neg, map_one, map_zero]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℚ) else aL k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  have v := values
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp_all <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h := den_rec m
    simp only [show m + 8 - 0 = m + 8 by omega, show ¬ m + 8 = 0 by omega, show 0 ≤ m + 8 by omega, show m + 8 - 1 = m + 7 by omega, show ¬ m + 7 = 0 by omega, show 1 ≤ m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show ¬ m + 6 = 0 by omega, show 2 ≤ m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show ¬ m + 5 = 0 by omega, show 3 ≤ m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show ¬ m + 4 = 0 by omega, show 4 ≤ m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show ¬ m + 3 = 0 by omega, show 5 ≤ m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show ¬ m + 2 = 0 by omega, show 6 ≤ m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show ¬ m + 1 = 0 by omega, show 7 ≤ m + 8 by omega, show ¬ m + 8 = 0 by omega, show ¬ m + 8 = 1 by omega, show ¬ m + 8 = 2 by omega, show ¬ m + 8 = 3 by omega, show ¬ m + 8 = 4 by omega, show ¬ m + 8 = 5 by omega, show ¬ m + 8 = 6 by omega, show ¬ m + 8 = 7 by omega, if_true, if_false, Nat.sub_zero, ite_true, ite_false]
    linear_combination h

end PartOne

/-! ### Part 2: Exact combinatorial bijection with `arrayCount n` -/

private lemma pair_cond_implies_mono {a b c d : ℕ}
    (h1 : b + c ≤ d + a) (h2 : min a c ≤ min b d) : c ≤ d := by
  omega

private lemma pair_cond_implies_mono' {a b c d : ℕ}
    (h1 : b + c ≤ d + a) (h2 : min c a ≤ min d b) : c ≤ d := by
  omega

private def colState (a c : Fin 4) : ℕ := a.val + 4 * c.val

private def pairAdjOK (p q : Fin 4 × Fin 4) : Prop :=
  q.1.val + p.2.val ≤ q.2.val + p.1.val ∧ min p.1.val p.2.val ≤ min q.1.val q.2.val

private instance (p q : Fin 4 × Fin 4) : Decidable (pairAdjOK p q) := by
  unfold pairAdjOK; infer_instance

private lemma pairAdjOK_iff_stepOK (p q : Fin 4 × Fin 4) :
    pairAdjOK p q ↔ stepOK (colState p.1 p.2) (colState q.1 q.2) = true := by
  unfold pairAdjOK stepOK colState
  simp only [decide_eq_true_eq]
  have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
  omega

private def validTopSeq (n : ℕ) (x : Fin (n + 1) → Fin 4 × Fin 4) : Prop :=
  ∀ j : Fin n, pairAdjOK (x j.castSucc) (x j.succ)

private instance (n : ℕ) (x : Fin (n + 1) → Fin 4 × Fin 4) : Decidable (validTopSeq n x) := by
  unfold validTopSeq; infer_instance

private def topCount (n s e : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin (n + 1) → Fin 4 × Fin 4 =>
    validTopSeq n x ∧ colState (x 0).1 (x 0).2 = s ∧ (x (Fin.last n)).2.val = e).card

private lemma topCount_eq_topWays (n s e : ℕ) (hs : s < 16) :
    (topCount n s e : ℚ) = topWays n s e := by
  induction n generalizing s with
  | zero =>
    unfold topCount topWays
    let p0 : Fin 4 × Fin 4 := (⟨s % 4, by omega⟩, ⟨s / 4, by omega⟩)
    have hset : (Finset.univ.filter fun x : Fin 1 → Fin 4 × Fin 4 =>
        validTopSeq 0 x ∧ colState (x 0).1 (x 0).2 = s ∧ (x (Fin.last 0)).2.val = e) =
        if s / 4 = e then {fun _ => p0} else ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, validTopSeq, IsEmpty.forall_iff,
        Fin.last_zero]
      split_ifs with he
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hcol, _⟩
          funext j; fin_cases j
          unfold colState at hcol; apply Prod.ext <;> apply Fin.ext <;> dsimp [p0] <;> omega
        · rintro rfl; unfold colState; dsimp [p0]; omega
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hcol, hx⟩; unfold colState at hcol; omega
    rw [hset]; split_ifs <;> simp
  | succ n ih =>
    unfold topWays
    let S := Finset.univ.filter fun x : Fin (n + 2) → Fin 4 × Fin 4 =>
      validTopSeq (n + 1) x ∧ colState (x 0).1 (x 0).2 = s ∧ (x (Fin.last (n + 1))).2.val = e
    let part := fun t : ℕ => S.filter fun x => colState (x 1).1 (x 1).2 = t
    have hsum : S.card = ∑ t ∈ Finset.range 16, (part t).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, part, Finset.mem_filter]
        constructor
        · intro hx
          refine ⟨colState (x 1).1 (x 1).2, ?_, hx, rfl⟩
          unfold colState; have := (x 1).1.isLt; have := (x 1).2.isLt; omega
        · rintro ⟨_, _, hx, _⟩; exact hx
      · intro t1 _ t2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    change (S.card : ℚ) = _
    rw [hsum]; push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    by_cases hok : stepOK s t = true
    · rw [if_pos hok, ← ih t ht]
      congr 1
      let p0 : Fin 4 × Fin 4 := (⟨s % 4, by omega⟩, ⟨s / 4, by omega⟩)
      refine Finset.card_bij (fun x _ => fun j : Fin (n + 1) => x j.succ) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hS, ht1⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hval, _, he⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ht1, he⟩
        intro j; exact hval j.succ
      · intro x hx y hy hEq
        rcases Finset.mem_filter.mp hx with ⟨hSx, _⟩
        rcases Finset.mem_filter.mp hy with ⟨hSy, _⟩
        have hcx := (Finset.mem_filter.mp hSx).2.2.1
        have hcy := (Finset.mem_filter.mp hSy).2.2.1
        funext j
        refine Fin.cases ?_ ?_ j
        · unfold colState at hcx hcy; apply Prod.ext <;> apply Fin.ext <;> omega
        · intro k; exact congrFun hEq k
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨_, hval, hcol1, he⟩
        let x : Fin (n + 2) → Fin 4 × Fin 4 := Fin.cons p0 y
        refine ⟨x, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, he⟩, hcol1⟩
          · intro j
            refine Fin.cases ?_ ?_ j
            · rw [pairAdjOK_iff_stepOK]
              have hp0 : colState p0.1 p0.2 = s := by unfold colState; dsimp [p0]; omega
              simpa [x, hp0, hcol1] using hok
            · intro k; exact hval k
          · simp only [x, Fin.cons_zero, colState, p0]; omega
        · funext k; simp [x]
    · rw [if_neg hok]
      have hemp : part t = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hS, ht1⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hval, hs0, _⟩
        have h0 := (pairAdjOK_iff_stepOK (x 0) (x 1)).mp (hval 0)
        rw [hs0, ht1] at h0
        exact hok h0
      rw [hemp]; simp

private lemma validTopSeq_mono {n : ℕ} {x : Fin (n + 1) → Fin 4 × Fin 4} (h : validTopSeq n x)
    {j₁ j₂ : Fin (n + 1)} (hle : j₁ ≤ j₂) : (x j₁).2.val ≤ (x j₂).2.val := by
  have hstep : ∀ j : Fin n, (x j.castSucc).2.val ≤ (x j.succ).2.val :=
    fun j => pair_cond_implies_mono (h j).1 (h j).2
  have hnat : ∀ k : ℕ, (hk : j₁.val + k < n + 1) → (x j₁).2.val ≤ (x ⟨j₁.val + k, hk⟩).2.val := by
    intro k; induction k with
    | zero => intro _; exact le_refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep ⟨j₁.val + k, by omega⟩
      exact le_trans h1 h2
  have hj := hnat (j₂.val - j₁.val) (by omega)
  have hEq : (⟨j₁.val + (j₂.val - j₁.val), by omega⟩ : Fin (n + 1)) = j₂ := Fin.ext (by dsimp only; omega)
  rwa [hEq] at hj

private lemma layer0_eq_topCard (n u : ℕ) :
    ((Finset.univ.filter fun x : Fin (n + 1) → Fin 4 × Fin 4 =>
      validTopSeq n x ∧ (x (Fin.last n)).2.val - (x 0).2.val = u).card : ℚ) = layer n 0 u := by
  unfold layer
  let S := Finset.univ.filter fun x : Fin (n + 1) → Fin 4 × Fin 4 =>
    validTopSeq n x ∧ (x (Fin.last n)).2.val - (x 0).2.val = u
  let part := fun s : ℕ => Finset.univ.filter fun x : Fin (n + 1) → Fin 4 × Fin 4 =>
    validTopSeq n x ∧ colState (x 0).1 (x 0).2 = s ∧ (x (Fin.last n)).2.val = s / 4 + u
  have hsum : S.card = ∑ s ∈ Finset.range 16, (part s).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, S, part, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, hdiff⟩
        have hle := validTopSeq_mono hv (Fin.zero_le (Fin.last n))
        have hdiv : colState (x 0).1 (x 0).2 / 4 = (x 0).2.val := by
          unfold colState; have := (x 0).1.isLt; omega
        refine ⟨colState (x 0).1 (x 0).2, ?_, hv, rfl, by omega⟩
        unfold colState; have := (x 0).1.isLt; have := (x 0).2.isLt; omega
      · rintro ⟨s, _, hv, hcol, hlast⟩
        have hdiv : s / 4 = (x 0).2.val := by
          rw [← hcol]; unfold colState; have := (x 0).1.isLt; omega
        exact ⟨hv, by omega⟩
    · intro s1 _ s2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1)
  change (S.card : ℚ) = _
  rw [hsum]; push_cast
  refine Finset.sum_congr rfl fun s hs => topCount_eq_topWays n s (s / 4 + u) (Finset.mem_range.mp hs)

/-! ### Part 3: Counting compositions `extras` and adding rows `layer` -/

private def compFinset (n w : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (w + 1)).filter fun e => ∑ j, e j = w

private lemma mem_compFinset (n w : ℕ) (e : Fin n → ℕ) :
    e ∈ compFinset n w ↔ ∑ j, e j = w := by
  simp only [compFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun j => ?_, hsum⟩
    have hle : e j ≤ ∑ i : Fin n, e i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

private lemma compFinset_card (n w : ℕ) : ((compFinset n w).card : ℚ) = extras n w := by
  induction n generalizing w with
  | zero =>
    unfold extras
    by_cases hw : w = 0
    · subst hw
      have hset : compFinset 0 0 = {fun j => j.elim0} := by
        ext e; rw [mem_compFinset]; simp only [Finset.mem_singleton, Finset.univ_eq_empty,
          Finset.sum_empty, true_iff]
        funext j; exact j.elim0
      simp [hset]
    · have hset : compFinset 0 w = ∅ := by
        ext e; rw [mem_compFinset]; simp [Ne.symm hw]
      simp [hset, hw]
  | succ n ih =>
    unfold extras
    let part := fun j : ℕ => (compFinset (n + 1) w).filter fun e => e 0 = j
    have hsum : (compFinset (n + 1) w).card = ∑ j ∈ Finset.range (w + 1), (part j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_biUnion, Finset.mem_range, part, Finset.mem_filter]
        constructor
        · intro he
          have hs := (mem_compFinset _ _ e).mp he
          have hle : e 0 ≤ ∑ i, e i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
          exact ⟨e 0, by omega, he, rfl⟩
        · rintro ⟨_, _, he, _⟩; exact he
      · intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum]; push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← ih (w - j)]; congr 1
    refine Finset.card_bij (fun e _ => fun k : Fin n => e k.succ) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hmem, h0⟩
      rw [mem_compFinset] at hmem ⊢
      rw [Fin.sum_univ_succ, h0] at hmem; omega
    · intro e1 he1 e2 he2 hEq
      funext i
      refine Fin.cases ?_ (fun k => congrFun hEq k) i
      exact (Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm
    · intro f hf
      rw [mem_compFinset] at hf
      refine ⟨Fin.cons j f, Finset.mem_filter.mpr ⟨(mem_compFinset _ _ _).mpr ?_, by simp⟩, ?_⟩
      · rw [Fin.sum_univ_succ]; simp [hf]; omega
      · funext k; simp

private def rowValid (n : ℕ) (r r' : Fin (n + 1) → Fin 4) : Prop :=
  (∀ j : Fin n, (r j.succ).val + (r' j.castSucc).val ≤ (r' j.succ).val + (r j.castSucc).val) ∧
  (∀ j : Fin n, min (r' j.castSucc).val (r j.castSucc).val ≤ min (r' j.succ).val (r j.succ).val)

private instance (n : ℕ) (r r' : Fin (n + 1) → Fin 4) : Decidable (rowValid n r r') := by
  unfold rowValid; infer_instance

private lemma next_row_card (n : ℕ) (r : Fin (n + 1) → Fin 4)
    (hrmono : ∀ j : Fin n, (r j.castSucc).val ≤ (r j.succ).val) (u : ℕ) (hu : u < 4) :
    let v := (r (Fin.last n)).val - (r 0).val
    ((Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
        rowValid n r r' ∧ (r' (Fin.last n)).val - (r' 0).val = u).card : ℚ) =
      if v ≤ u then ((4 - u : ℕ) : ℚ) * extras n (u - v) else 0 := by
  intro v
  have hrmono_le : ∀ {j₁ j₂ : Fin (n + 1)}, j₁ ≤ j₂ → (r j₁).val ≤ (r j₂).val := by
    intro j₁ j₂ hle
    have hnat : ∀ k : ℕ, (hk : j₁.val + k < n + 1) → (r j₁).val ≤ (r ⟨j₁.val + k, hk⟩).val := by
      intro k; induction k with
      | zero => intro _; exact le_refl _
      | succ k ih =>
        intro hk
        exact le_trans (ih (by omega)) (hrmono ⟨j₁.val + k, by omega⟩)
    have hj := hnat (j₂.val - j₁.val) (by omega)
    have hEq : (⟨j₁.val + (j₂.val - j₁.val), by omega⟩ : Fin (n + 1)) = j₂ := Fin.ext (by dsimp only; omega)
    rwa [hEq] at hj
  have hsum_mono : ∀ (f : Fin (n + 1) → Fin 4),
      (∀ j : Fin n, (f j.castSucc).val ≤ (f j.succ).val) →
      ∑ j : Fin n, ((f j.succ).val - (f j.castSucc).val) = (f (Fin.last n)).val - (f 0).val := by
    intro f hfm
    have ht : ∀ m : ℕ, (hm : m ≤ n) →
        ∑ j : Fin m, ((f ⟨j.val + 1, by omega⟩).val - (f ⟨j.val, by omega⟩).val) =
          (f ⟨m, by omega⟩).val - (f 0).val := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (by omega)
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hprev]
        have h0 : (f 0).val ≤ (f ⟨m, by omega⟩).val := by
          have hk : ∀ k : ℕ, (hk : k ≤ m) → (f 0).val ≤ (f ⟨k, by omega⟩).val := by
            intro k; induction k with
            | zero => intro _; exact le_refl _
            | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (hfm ⟨k, by omega⟩)
          exact hk m (le_refl m)
        have hs := hfm ⟨m, by omega⟩
        dsimp at hs ⊢; omega
    have hfin : ∑ j : Fin n, ((f ⟨j.val + 1, by omega⟩).val - (f ⟨j.val, by omega⟩).val) =
        (f (Fin.last n)).val - (f 0).val := ht n (le_refl n)
    rw [← hfin]; rfl
  have hsum_r : ∑ j : Fin n, ((r j.succ).val - (r j.castSucc).val) = v := hsum_mono r hrmono
  let S := Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
    rowValid n r r' ∧ (r' (Fin.last n)).val - (r' 0).val = u
  by_cases hvu : v ≤ u
  · rw [if_pos hvu, ← compFinset_card n (u - v)]
    change (S.card : ℚ) = ((4 - u : ℕ) : ℚ) * ((compFinset n (u - v)).card : ℚ)
    have hprod : ((Finset.range (4 - u)) ×ˢ compFinset n (u - v)).card =
        (4 - u) * (compFinset n (u - v)).card := by
      rw [Finset.card_product, Finset.card_range]
    have hbij : S.card = ((Finset.range (4 - u)) ×ˢ compFinset n (u - v)).card := by
      refine Finset.card_bij
        (fun r' _ => ((r' 0).val, fun j : Fin n =>
          ((r' j.succ).val - (r' j.castSucc).val) - ((r j.succ).val - (r j.castSucc).val)))
        ?_ ?_ ?_
      · intro r' hr'
        rcases Finset.mem_filter.mp hr' with ⟨_, ⟨h1, h2⟩, hlast⟩
        have hr'm : ∀ j : Fin n, (r' j.castSucc).val ≤ (r' j.succ).val :=
          fun j => pair_cond_implies_mono' (h1 j) (h2 j)
        have hsum_r' : ∑ j : Fin n, ((r' j.succ).val - (r' j.castSucc).val) = u := by
          rw [hsum_mono r' hr'm, hlast]
        have hr'0_le : (r' 0).val ≤ (r' (Fin.last n)).val := by
          have h0 : ∀ k : ℕ, (hk : k ≤ n) → (r' 0).val ≤ (r' ⟨k, by omega⟩).val := by
            intro k; induction k with
            | zero => intro _; exact le_refl _
            | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (hr'm ⟨k, by omega⟩)
          simpa [Fin.last] using h0 n (le_refl n)
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := (r' (Fin.last n)).isLt; omega),
          (mem_compFinset _ _ _).mpr ?_⟩
        have hadd : ∑ j : Fin n,
            (((r' j.succ).val - (r' j.castSucc).val) - ((r j.succ).val - (r j.castSucc).val)) +
            ∑ j : Fin n, ((r j.succ).val - (r j.castSucc).val) =
            ∑ j : Fin n, ((r' j.succ).val - (r' j.castSucc).val) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := h1 j; have := hrmono j; have := hr'm j; omega
        rw [hsum_r, hsum_r'] at hadd
        dsimp only
        omega
      · intro a ha b hb hEq
        have hd : (a 0).val = (b 0).val := congrArg Prod.fst hEq
        have he : ∀ j : Fin n,
            ((a j.succ).val - (a j.castSucc).val) - ((r j.succ).val - (r j.castSucc).val) =
            ((b j.succ).val - (b j.castSucc).val) - ((r j.succ).val - (r j.castSucc).val) :=
          fun j => congrFun (congrArg Prod.snd hEq) j
        have ham := fun j : Fin n => pair_cond_implies_mono' ((Finset.mem_filter.mp ha).2.1.1 j) ((Finset.mem_filter.mp ha).2.1.2 j)
        have hbm := fun j : Fin n => pair_cond_implies_mono' ((Finset.mem_filter.mp hb).2.1.1 j) ((Finset.mem_filter.mp hb).2.1.2 j)
        have hval : ∀ k : ℕ, (hk : k < n + 1) → (a ⟨k, hk⟩).val = (b ⟨k, hk⟩).val := by
          intro k; induction k with
          | zero => intro _; exact hd
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have h2 := he ⟨k, by omega⟩
            have ha1 := (Finset.mem_filter.mp ha).2.1.1 ⟨k, by omega⟩
            have hb1 := (Finset.mem_filter.mp hb).2.1.1 ⟨k, by omega⟩
            have hr1 := hrmono ⟨k, by omega⟩
            have ham1 := ham ⟨k, by omega⟩
            have hbm1 := hbm ⟨k, by omega⟩
            dsimp at h2 ha1 hb1 hr1 ham1 hbm1; omega
        funext j; exact Fin.ext (hval j.val j.isLt)
      · rintro ⟨d, e⟩ hde
        rcases Finset.mem_product.mp hde with ⟨hd, he⟩
        rw [Finset.mem_range] at hd
        rw [mem_compFinset] at he
        let f : Fin (n + 1) → ℕ := fun k =>
          d + ((r k).val - (r 0).val) + ∑ j : Fin n, if j.val < k.val then e j else 0
        have hf_bound : ∀ k : Fin (n + 1), f k < 4 := by
          intro k
          have hrk : (r k).val - (r 0).val ≤ v := by
            have h1 := hrmono_le (Fin.le_last k)
            have h2 := hrmono_le (Fin.zero_le k)
            omega
          have hse : ∑ j : Fin n, (if j.val < k.val then e j else 0) ≤ u - v := by
            calc ∑ j : Fin n, (if j.val < k.val then e j else 0)
                ≤ ∑ j : Fin n, e j := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
              _ = u - v := he
          dsimp [f]; omega
        let r' : Fin (n + 1) → Fin 4 := fun k => ⟨f k, hf_bound k⟩
        have hstep_f : ∀ j : Fin n,
            f j.succ = f j.castSucc + ((r j.succ).val - (r j.castSucc).val) + e j := by
          intro j
          have hsum_step : (∑ i : Fin n, if i.val < j.val + 1 then e i else 0) =
              (∑ i : Fin n, if i.val < j.val then e i else 0) + e j := by
            have hpt : ∀ i : Fin n,
                (if i.val < j.val + 1 then e i else 0) =
                  (if i.val < j.val then e i else 0) + (if i = j then e j else 0) := by
              intro i
              by_cases hij : i = j
              · subst hij; simp
              · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
                simp [hij]; split_ifs <;> omega
            rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
          have hr0 := hrmono_le (Fin.zero_le j.castSucc)
          have hr1 := hrmono j
          dsimp [f]; rw [hsum_step]; omega
        refine ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro j
          have hsf := hstep_f j
          have hr1 := hrmono j
          change (r j.succ).val + f j.castSucc ≤ f j.succ + (r j.castSucc).val
          omega
        · intro j
          have hsf := hstep_f j
          have hr1 := hrmono j
          dsimp [r']; omega
        · have hf0 : f 0 = d := by simp [f]
          have hfl : f (Fin.last n) = d + u := by
            dsimp [f]; simp only [show ∀ j : Fin n, j.val < n from fun j => j.isLt,
              ↓reduceIte, he]
            change d + v + (u - v) = d + u; omega
          change f (Fin.last n) - f 0 = u; omega
        · apply Prod.ext
          · simp [r', f]
          · funext j
            have hsf := hstep_f j
            have hr1 := hrmono j
            dsimp [r']; omega
    rw [hbij, hprod]; push_cast; rfl
  · rw [if_neg hvu]
    have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r' hr'
      rcases Finset.mem_filter.mp hr' with ⟨_, ⟨h1, h2⟩, hlast⟩
      have hdiff_le : ∀ j : Fin n,
          (r j.succ).val - (r j.castSucc).val ≤ (r' j.succ).val - (r' j.castSucc).val := by
        intro j; have := h1 j; have := hrmono j; have := pair_cond_implies_mono' (h1 j) (h2 j); omega
      have hr'm : ∀ j : Fin n, (r' j.castSucc).val ≤ (r' j.succ).val :=
        fun j => pair_cond_implies_mono' (h1 j) (h2 j)
      have hsum_r' : ∑ j : Fin n, ((r' j.succ).val - (r' j.castSucc).val) = u := by
        rw [hsum_mono r' hr'm, hlast]
      have hle : v ≤ u := by
        rw [← hsum_r, ← hsum_r']
        exact Finset.sum_le_sum fun j _ => hdiff_le j
      exact hvu hle
    change (S.card : ℚ) = 0
    rw [hemp]; simp

private def validPrefix (h n : ℕ) (x : Fin (h + 2) → Fin (n + 1) → Fin 4) : Prop :=
  ∀ i : Fin (h + 1), rowValid n (x i.castSucc) (x i.succ)

private instance (h n : ℕ) (x : Fin (h + 2) → Fin (n + 1) → Fin 4) : Decidable (validPrefix h n x) := by
  unfold validPrefix; infer_instance

private lemma validPrefix_bottom_mono {h n : ℕ} {x : Fin (h + 2) → Fin (n + 1) → Fin 4}
    (hx : validPrefix h n x) (j : Fin n) :
    (x (Fin.last (h + 1)) j.castSucc).val ≤ (x (Fin.last (h + 1)) j.succ).val := by
  have hi := hx (Fin.last h)
  exact pair_cond_implies_mono' (hi.1 j) (hi.2 j)

private lemma layer_eq_prefixCard (n h u : ℕ) (hu : u < 4) :
    ((Finset.univ.filter fun x : Fin (h + 2) → Fin (n + 1) → Fin 4 =>
      validPrefix h n x ∧
        (x (Fin.last (h + 1)) (Fin.last n)).val - (x (Fin.last (h + 1)) 0).val = u).card : ℚ) =
      layer n h u := by
  induction h generalizing u with
  | zero =>
    rw [← layer0_eq_topCard n u]; congr 1
    refine Finset.card_bij
      (fun x _ => fun j : Fin (n + 1) => (x 0 j, x 1 j)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hvp, hd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hd⟩
      intro j; exact ⟨(hvp 0).1 j, by rw [Nat.min_comm, Nat.min_comm (x 0 j.succ).val]; exact (hvp 0).2 j⟩
    · intro x _ y _ hEq
      funext i j
      fin_cases i
      · exact congrArg Prod.fst (congrFun hEq j)
      · exact congrArg Prod.snd (congrFun hEq j)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hv, hd⟩
      let x : Fin 2 → Fin (n + 1) → Fin 4 := fun i j => if i = 0 then (p j).1 else (p j).2
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hd⟩, ?_⟩
      · intro i; fin_cases i
        exact ⟨fun j => (hv j).1, fun j => by
          dsimp [x]; rw [Nat.min_comm, Nat.min_comm (p j.succ).2.val]; exact (hv j).2⟩
      · funext j; simp [x]
  | succ h ih =>
    unfold layer
    let S := Finset.univ.filter fun x : Fin (h + 3) → Fin (n + 1) → Fin 4 =>
      validPrefix (h + 1) n x ∧
        (x (Fin.last (h + 2)) (Fin.last n)).val - (x (Fin.last (h + 2)) 0).val = u
    let P := fun v : ℕ => Finset.univ.filter fun x : Fin (h + 2) → Fin (n + 1) → Fin 4 =>
      validPrefix h n x ∧
        (x (Fin.last (h + 1)) (Fin.last n)).val - (x (Fin.last (h + 1)) 0).val = v
    let F := fun v : ℕ => (P v).sigma fun x =>
      Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
        rowValid n (x (Fin.last (h + 1))) r' ∧ (r' (Fin.last n)).val - (r' 0).val = u
    have hsum : (S.card : ℚ) = ∑ v ∈ Finset.range (u + 1), ((F v).card : ℚ) := by
      have hnat : S.card = ∑ v ∈ Finset.range (u + 1), (F v).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun x _ => ⟨(x (Fin.last (h + 1)).castSucc (Fin.last n)).val -
              (x (Fin.last (h + 1)).castSucc 0).val,
            ⟨fun i => x i.castSucc, x (Fin.last (h + 2))⟩⟩)
          ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hvp, hlast⟩
          have hmono_b := validPrefix_bottom_mono (show validPrefix h n (fun i => x i.castSucc) from fun i => hvp i.castSucc)
          have hlast_v := hvp (Fin.last (h + 1))
          have hdiff_le : (x (Fin.last (h + 1)).castSucc (Fin.last n)).val -
              (x (Fin.last (h + 1)).castSucc 0).val ≤ u := by
            have hrm := fun j : Fin n => hmono_b j
            have hr'm := fun j : Fin n => pair_cond_implies_mono' (hlast_v.1 j) (hlast_v.2 j)
            have hstep : ∀ m : ℕ, (hm : m ≤ n) →
                (x (Fin.last (h + 1)).castSucc ⟨m, by omega⟩).val -
                  (x (Fin.last (h + 1)).castSucc 0).val ≤
                (x (Fin.last (h + 2)) ⟨m, by omega⟩).val - (x (Fin.last (h + 2)) 0).val := by
              intro m; induction m with
              | zero => intro _; simp
              | succ m ihm =>
                intro hm
                have h1 := ihm (by omega)
                have h2 := hlast_v.1 ⟨m, by omega⟩
                have h3 := hrm ⟨m, by omega⟩
                have h4 := hr'm ⟨m, by omega⟩
                have hls : (Fin.last (h + 1)).succ = Fin.last (h + 2) := Fin.succ_last (h + 1)
                rw [hls] at h2 h4
                have hm0 : (x (Fin.last (h + 1)).castSucc 0).val ≤
                    (x (Fin.last (h + 1)).castSucc ⟨m, by omega⟩).val := by
                  have h0 : ∀ k : ℕ, (hk : k ≤ m) → (x (Fin.last (h + 1)).castSucc 0).val ≤
                      (x (Fin.last (h + 1)).castSucc ⟨k, by omega⟩).val := by
                    intro k; induction k with
                    | zero => intro _; exact le_refl _
                    | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (hrm ⟨k, by omega⟩)
                  exact h0 m (le_refl m)
                have hm0' : (x (Fin.last (h + 2)) 0).val ≤ (x (Fin.last (h + 2)) ⟨m, by omega⟩).val := by
                  have h0 : ∀ k : ℕ, (hk : k ≤ m) → (x (Fin.last (h + 2)) 0).val ≤ (x (Fin.last (h + 2)) ⟨k, by omega⟩).val := by
                    intro k; induction k with
                    | zero => intro _; exact le_refl _
                    | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (hr'm ⟨k, by omega⟩)
                  exact h0 m (le_refl m)
                dsimp at h2 h3 h4 ⊢; omega
            have hfin := hstep n (le_refl n)
            rw [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl, hlast] at hfin
            exact hfin
          refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hvp i.castSucc, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_v, hlast⟩⟩
        · intro x _ y _ hEq
          have hpair : (⟨fun i => x i.castSucc, x (Fin.last (h + 2))⟩ :
              Σ _ : Fin (h + 2) → Fin (n + 1) → Fin 4, Fin (n + 1) → Fin 4) =
              ⟨fun i => y i.castSucc, y (Fin.last (h + 2))⟩ :=
            eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
          have hp := Sigma.mk.inj_iff.mp hpair
          funext i
          refine Fin.lastCases (eq_of_heq hp.2) (fun k => congrFun hp.1 k) i
        · rintro ⟨v, x, r'⟩ hmem
          rcases Finset.mem_sigma.mp hmem with ⟨_, hs⟩
          rcases Finset.mem_sigma.mp hs with ⟨hx, hr'⟩
          rcases Finset.mem_filter.mp hx with ⟨_, hvp, hv⟩
          rcases Finset.mem_filter.mp hr' with ⟨_, hrv, hlast⟩
          let y : Fin (h + 3) → Fin (n + 1) → Fin 4 := Fin.snoc x r'
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa [y] using hlast⟩, ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · rw [show y (Fin.last (h + 1)).castSucc = x (Fin.last (h + 1)) from Fin.snoc_castSucc _ _ _,
                show y (Fin.last (h + 1)).succ = r' from by rw [Fin.succ_last]; exact Fin.snoc_last _ _]
              exact hrv
            · intro k
              rw [show y k.castSucc.castSucc = x k.castSucc from Fin.snoc_castSucc _ _ _,
                show y k.castSucc.succ = x k.succ from by rw [Fin.succ_castSucc]; exact Fin.snoc_castSucc _ _ _]
              exact hvp k
          · refine Sigma.ext (by simpa [y] using hv) (heq_of_eq ?_)
            simp [y, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hnat]; push_cast; rfl
    change (S.card : ℚ) = _
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_range] at hv
    have hcard_F : ((F v).card : ℚ) =
        ∑ x ∈ P v, ((Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
          rowValid n (x (Fin.last (h + 1))) r' ∧ (r' (Fin.last n)).val - (r' 0).val = u).card : ℚ) := by
      unfold F; rw [Finset.card_sigma]; push_cast; rfl
    rw [hcard_F]
    have hterm : ∀ x ∈ P v,
        ((Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
          rowValid n (x (Fin.last (h + 1))) r' ∧ (r' (Fin.last n)).val - (r' 0).val = u).card : ℚ) =
          ((4 - u : ℕ) : ℚ) * extras n (u - v) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hvp, hxv⟩
      have hnr := next_row_card n (x (Fin.last (h + 1))) (validPrefix_bottom_mono hvp) u hu
      dsimp only at hnr
      rw [hxv, if_pos (by omega)] at hnr
      exact hnr
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ih v (by omega)]
    ring
/-! ### Part 4: The statement's array count equals the layered sum -/

theorem valid_iff (n : ℕ) (x : Fin 8 → Fin (n + 1) → Fin 4) :
    OMA.S_oeis_a250859_c2.valid x ↔ validPrefix 6 n x := by
  unfold OMA.S_oeis_a250859_c2.valid OMA.S_oeis_a250859_c2.fits OMA.S_oeis_a250859_c2.block
    validPrefix rowValid
  constructor
  · intro h i
    refine ⟨fun j => (h i j).1, fun j => ?_⟩
    have h2 := (h i j).2
    rw [Nat.min_comm (x i.succ j.castSucc).val, Nat.min_comm (x i.succ j.succ).val]
    exact h2
  · intro h i j
    refine ⟨(h i).1 j, ?_⟩
    have h2 := (h i).2 j
    rw [Nat.min_comm (x i.castSucc j.castSucc).val, Nat.min_comm (x i.castSucc j.succ).val]
    exact h2

theorem card_eq (n : ℕ) : OMA.S_oeis_a250859_c2.a n = aL n := by
  unfold OMA.S_oeis_a250859_c2.a aL
  rw [Nat.card_congr (Equiv.subtypeEquivRight (valid_iff n)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  let S := Finset.univ.filter fun x : Fin 8 → Fin (n + 1) → Fin 4 => validPrefix 6 n x
  let P := fun u : ℕ => Finset.univ.filter fun x : Fin 8 → Fin (n + 1) → Fin 4 =>
    validPrefix 6 n x ∧ (x (Fin.last 7) (Fin.last n)).val - (x (Fin.last 7) 0).val = u
  have hsum : S.card = ∑ u ∈ Finset.range 4, (P u).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, S, P, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hv
        have := (x (Fin.last 7) (Fin.last n)).isLt
        exact ⟨(x (Fin.last 7) (Fin.last n)).val - (x (Fin.last 7) 0).val, by omega, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  change (S.card : ℚ) = _
  rw [hsum]; push_cast
  exact Finset.sum_congr rfl fun u hu => layer_eq_prefixCard n 6 u (Finset.mem_range.mp hu)

theorem main_proof : type_of% @OMA.S_oeis_a250859_c2.main := by
  have hf : OMA.S_oeis_a250859_c2.a = aL := funext card_eq
  rw [hf]
  refine ⟨fun n _ => ?_, fun n hn => ?_, gf⟩
  · rw [closed]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    simp only [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega,
      show k + 8 - 3 = k + 5 by omega, show k + 8 - 4 = k + 4 by omega,
      show k + 8 - 5 = k + 3 by omega, show k + 8 - 6 = k + 2 by omega,
      show k + 8 - 7 = k + 1 by omega]
    linear_combination den_rec k

end OMA.P_oeis_a250859_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a250859_c2.main :=
  OMA.P_oeis_a250859_c2.main_proof
