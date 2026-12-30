import OMAStatements.S_oeis_a285666_c2
import Mathlib

-- Credit: @TataSatyaPratheek
-- Proof (own; the run-length idea is also sketched in review issue #301060). Write a word as
-- 0^{r_0} 1 0^{r_1} 1 ... 0^{r_k} 1 0^t. From the first iterate on, r_0 = 2, every other run
-- lies in {1, 2, 3} and t < 3. The pass maps 0^r 1 to 001010, 0010, 0010010 for r = 2, 1, 3;
-- each image ends with one 0 that joins the next image, so the runs after the first become
-- 1 followed by τ(runs), where τ 1 = 3, τ 2 = 3 1, τ 3 = 3 2, plus a run 3 when t = 2, and t
-- becomes t + 1 mod 3. The counts (a, b, c) of runs 1, 2, 3 then go to (b + 1, c, a + b + c + [t = 2]),
-- the length is 3 + 2a + 3b + 4c + t, and three such steps give the Tribonacci recurrence.

namespace W83a285666

open OMA.S_oeis_a285666_c2

/-- A run of zeros closed by a one. -/
def seg (r : ℕ) : List Bool := List.replicate r false ++ [true]

/-- Encoding of a list of run lengths. -/
def enc : List ℕ → List Bool
  | [] => []
  | r :: rs => seg r ++ enc rs

def tau : ℕ → List ℕ
  | 1 => [3]
  | 2 => [3, 1]
  | _ => [3, 2]

@[simp] theorem tau_one : tau 1 = [3] := rfl
@[simp] theorem tau_two : tau 2 = [3, 1] := rfl
@[simp] theorem tau_three : tau 3 = [3, 2] := rfl

def taus : List ℕ → List ℕ
  | [] => []
  | r :: rs => tau r ++ taus rs

theorem enc_append (u v : List ℕ) : enc (u ++ v) = enc u ++ enc v := by
  induction u with
  | nil => simp [enc]
  | cons r u ih => simp [enc, ih]

def Good (rs : List ℕ) : Prop := ∀ r ∈ rs, r = 1 ∨ r = 2 ∨ r = 3

theorem good_tau (r : ℕ) : Good (tau r) := by
  unfold Good tau
  split <;> simp

theorem good_taus : ∀ rs : List ℕ, Good (taus rs)
  | [] => by simp [Good, taus]
  | r :: rs => by
    intro x hx
    simp only [taus, List.mem_append] at hx
    rcases hx with hx | hx
    · exact good_tau r x hx
    · exact good_taus rs x hx

/-- One run and the rest of the word: the pass treats them separately. -/
theorem scan_seg (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 3) (v : List Bool) :
    false :: scan (seg r ++ v) = enc (tau r) ++ false :: scan v := by
  rcases hr with rfl | rfl | rfl <;> rfl

theorem scan_tail (t : ℕ) (ht : t < 3) :
    false :: scan (List.replicate t false) =
      enc (if t = 2 then [3] else []) ++ List.replicate ((t + 1) % 3) false := by
  interval_cases t <;> rfl

theorem scan_runs (t : ℕ) (ht : t < 3) :
    ∀ rs : List ℕ, Good rs →
      false :: scan (enc rs ++ List.replicate t false) =
        enc (taus rs ++ (if t = 2 then [3] else [])) ++ List.replicate ((t + 1) % 3) false
  | [], _ => by simpa [enc, taus] using scan_tail t ht
  | r :: rs, h => by
    have hr : r = 1 ∨ r = 2 ∨ r = 3 := h r (by simp)
    have hrs : Good rs := fun x hx => h x (by simp [hx])
    calc false :: scan (enc (r :: rs) ++ List.replicate t false)
        = false :: scan (seg r ++ (enc rs ++ List.replicate t false)) := by
          simp only [enc, List.append_assoc]
      _ = enc (tau r) ++ false :: scan (enc rs ++ List.replicate t false) := scan_seg r hr _
      _ = enc (tau r) ++ (enc (taus rs ++ (if t = 2 then [3] else [])) ++
            List.replicate ((t + 1) % 3) false) := by rw [scan_runs t ht rs hrs]
      _ = enc (taus (r :: rs) ++ (if t = 2 then [3] else [])) ++
            List.replicate ((t + 1) % 3) false := by
          simp only [taus, enc_append, List.append_assoc]

/-- The state of the iterate `n + 1`: the runs after the leading run 2, and the trailing zeros. -/
def st : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | n + 1 => (1 :: (taus (st n).1 ++ (if (st n).2 = 2 then [3] else [])), ((st n).2 + 1) % 3)

theorem st_good : ∀ n, Good (st n).1 ∧ (st n).2 < 3
  | 0 => by simp [st, Good]
  | n + 1 => by
    refine ⟨?_, by simp only [st]; omega⟩
    intro x hx
    simp only [st, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · omega
    · exact good_taus _ x hx
    · split at hx <;> simp_all

theorem word_succ : ∀ n, word (n + 1) = enc (2 :: (st n).1) ++ List.replicate (st n).2 false
  | 0 => rfl
  | n + 1 => by
    obtain ⟨hg, ht⟩ := st_good n
    have h := scan_runs (st n).2 ht (st n).1 hg
    show scan (word (n + 1)) = _
    rw [word_succ n]
    have e : scan (enc (2 :: (st n).1) ++ List.replicate (st n).2 false) =
        [false, false, true, false, true] ++
          (false :: scan (enc (st n).1 ++ List.replicate (st n).2 false)) := rfl
    rw [e, h]
    rfl

/-! ### Counting -/

def cnt (rs : List ℕ) : ℕ × ℕ × ℕ := (rs.count 1, rs.count 2, rs.count 3)

theorem len_enc : ∀ rs : List ℕ, Good rs →
    (enc rs).length = 2 * rs.count 1 + 3 * rs.count 2 + 4 * rs.count 3
  | [], _ => by simp [enc]
  | r :: rs, h => by
    have hr : r = 1 ∨ r = 2 ∨ r = 3 := h r (by simp)
    have ih := len_enc rs (fun x hx => h x (by simp [hx]))
    rcases hr with rfl | rfl | rfl <;> simp [enc, seg, ih, List.count_cons] <;> omega

theorem count_taus : ∀ rs : List ℕ, Good rs →
    (taus rs).count 1 = rs.count 2 ∧ (taus rs).count 2 = rs.count 3 ∧
      (taus rs).count 3 = rs.count 1 + rs.count 2 + rs.count 3
  | [], _ => by simp [taus]
  | r :: rs, h => by
    have hr : r = 1 ∨ r = 2 ∨ r = 3 := h r (by simp)
    have ih := count_taus rs (fun x hx => h x (by simp [hx]))
    rcases hr with rfl | rfl | rfl <;> simp [taus, tau, List.count_cons, List.count_append, ih] <;>
      omega

def A (n : ℕ) : ℕ := (st n).1.count 1
def B (n : ℕ) : ℕ := (st n).1.count 2
def C (n : ℕ) : ℕ := (st n).1.count 3
def T (n : ℕ) : ℕ := (st n).2

theorem step_counts (n : ℕ) :
    A (n + 1) = B n + 1 ∧ B (n + 1) = C n ∧
      C (n + 1) = A n + B n + C n + (if T n = 2 then 1 else 0) ∧ T (n + 1) = (T n + 1) % 3 := by
  obtain ⟨h1, h2, h3⟩ := count_taus (st n).1 (st_good n).1
  by_cases hT : (st n).2 = 2 <;>
    simp [A, B, C, T, st, hT, List.count_cons, List.count_append, h1, h2, h3] <;> omega

theorem len_succ (n : ℕ) : (word (n + 1)).length = 3 + 2 * A n + 3 * B n + 4 * C n + T n := by
  rw [word_succ n]
  have := len_enc _ (st_good n).1
  simp only [enc, seg, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, this, A, B, C, T]
  omega

theorem trib (n : ℕ) :
    (word (n + 4)).length = (word (n + 3)).length + (word (n + 2)).length +
      (word (n + 1)).length := by
  have l4 : (word (n + 4)).length =
      3 + 2 * A (n + 3) + 3 * B (n + 3) + 4 * C (n + 3) + T (n + 3) := len_succ (n + 3)
  have l3 : (word (n + 3)).length =
      3 + 2 * A (n + 2) + 3 * B (n + 2) + 4 * C (n + 2) + T (n + 2) := len_succ (n + 2)
  have l2 : (word (n + 2)).length =
      3 + 2 * A (n + 1) + 3 * B (n + 1) + 4 * C (n + 1) + T (n + 1) := len_succ (n + 1)
  have l1 : (word (n + 1)).length = 3 + 2 * A n + 3 * B n + 4 * C n + T n := len_succ n
  obtain ⟨a1, b1, c1, t1⟩ := step_counts n
  have s2 : A (n + 2) = B (n + 1) + 1 ∧ B (n + 2) = C (n + 1) ∧
      C (n + 2) = A (n + 1) + B (n + 1) + C (n + 1) + (if T (n + 1) = 2 then 1 else 0) ∧
      T (n + 2) = (T (n + 1) + 1) % 3 := step_counts (n + 1)
  have s3 : A (n + 3) = B (n + 2) + 1 ∧ B (n + 3) = C (n + 2) ∧
      C (n + 3) = A (n + 2) + B (n + 2) + C (n + 2) + (if T (n + 2) = 2 then 1 else 0) ∧
      T (n + 3) = (T (n + 2) + 1) % 3 := step_counts (n + 2)
  obtain ⟨a2, b2, c2, t2⟩ := s2
  obtain ⟨a3, b3, c3, t3⟩ := s3
  have ht : T n < 3 := (st_good n).2
  rw [l4, l3, l2, l1]
  split_ifs at c1 c2 c3 <;> omega

theorem a_rec (m : ℕ) : A001590 (m + 3) = A001590 (m + 2) + A001590 (m + 1) + A001590 m := rfl

theorem len_eq : ∀ n : ℕ, 1 ≤ n → (word n).length = A001590 (n + 4)
  | 0, h => absurd h (by omega)
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | n + 4, _ => by
    have h : A001590 (n + 4 + 4) =
        A001590 (n + 3 + 4) + A001590 (n + 2 + 4) + A001590 (n + 1 + 4) := a_rec (n + 5)
    rw [trib n, len_eq (n + 3) (by omega), len_eq (n + 2) (by omega),
      len_eq (n + 1) (by omega), h]

end W83a285666

theorem OMA.solution : type_of% @OMA.S_oeis_a285666_c2.main := W83a285666.len_eq
