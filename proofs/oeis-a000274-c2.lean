import OMAStatements.S_oeis_a000274_c2
import Mathlib

/-!
# Proof for `oeis-a000274-c2`

Credit: the first conjunct follows the parent proof of the floor formula (upstream
`proofs/oeis-a000274.lean`, for the statement by @justusklocke-cloud): its final reduction
(`floor_thm`) and its derangement-sum computation (`der_sum`) are copied. Its Taylor bound is
replaced by `Real.exp_bound` at `x = -1` with two more terms, which fixes the sign of
`n!/e - D n`. The formula itself is Corollary 3 of Sela Fried's note on A000274.

Scope: the second conjunct counts the permutations. Write `s n k` for the number of permutations
of `1..n` with `k` successions. Inserting `n+1` into one of the `n+1` slots of a permutation of
`1..n` with `j` successions gives `j - 1` successions in the `j` slots inside a succession, `j + 1`
in the slot right after `n`, and `j` in the other `n - j` slots; every permutation of `1..n+1`
arises once. This gives `s (n+1) k = (k+1) s n (k+1) + s n (k-1) + (n-k) s n k`, and by induction
`s (N+1) k = choose N k * R (N-k)` with `R` the A000255 recursion
`R (m+2) = (m+2) R (m+1) + (m+1) R m`, `R 0 = R 1 = 1`. Finally `D (M+2) = (M+1) R M`.

Earlier work: the insertion argument and the formula `choose (n-1) k * A000255 (n-1-k)` for
permutations with `k` successions are classical (Roselle 1968; see the A000274 and A000255
entries); no Lean proof of them is known to us.
-/

namespace OMA.P_oeis_a000274_c2

open Real Set

theorem der_sum (n : ℕ) : (numDerangements n : ℝ) / n.factorial =
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / k.factorial := by
  rw [← Int.cast_natCast, numDerangements_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le h]
  push_cast [Nat.factorial_dvd_factorial h]
  field

theorem floor_derangements (n : ℕ) :
    ⌊(n.factorial : ℝ) / exp 1⌋ = (numDerangements n : ℤ) - if Even n then 1 else 0 := by
  have hy : (n.factorial : ℝ) / exp 1 = n.factorial * exp (-1) := by
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [hy]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.factorial_zero, Nat.cast_one, one_mul, numDerangements_zero]
    rw [if_pos ⟨0, rfl⟩, sub_self, Int.floor_eq_zero_iff]
    exact ⟨(exp_pos _).le, exp_lt_one_iff.2 (by norm_num)⟩
  have hb := Real.exp_bound (x := -1) (by norm_num) (n := n + 2) (by omega)
  rw [Finset.sum_range_succ, ← der_sum n] at hb
  simp only [abs_neg, abs_one, one_pow, one_mul] at hb
  set f : ℝ := (n.factorial : ℝ) with hf
  have hfpos : 0 < f := by positivity
  set D : ℝ := (numDerangements n : ℝ) with hD
  set Z : ℝ := f * exp (-1) with hZ
  set s : ℝ := (-1 : ℝ) ^ (n + 1) with hs
  have hf1 : ((n + 1).factorial : ℝ) = (n + 1) * f := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ((n + 2).factorial : ℝ) = (n + 2) * ((n + 1) * f) := by
    rw [Nat.factorial_succ (n + 1), Nat.cast_mul, hf1]; push_cast; ring
  rw [hf1, hf2] at hb
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  set Q : ℝ := (n + 2) * ((n + 1) * f) * (n + 2) with hQ
  have hQpos : 0 < Q := by positivity
  have hX : (exp (-1) - (D / f + s / ((n + 1) * f))) * Q = (n + 2) ^ 2 * ((n + 1) * (Z - D) - s) := by
    rw [hQ, hZ]
    field_simp
    ring
  have hB : ((((n + 2).succ : ℕ) : ℝ) / ((n + 2) * ((n + 1) * f) * ((n + 2 : ℕ) : ℝ))) * Q =
      n + 3 := by
    rw [hQ]
    push_cast
    field_simp
    ring
  obtain ⟨hlo, hhi⟩ := abs_le.1 hb
  have hlo' := mul_le_mul_of_nonneg_right hlo hQpos.le
  have hhi' := mul_le_mul_of_nonneg_right hhi hQpos.le
  rw [hX, neg_mul, hB] at hlo'
  rw [hX, hB] at hhi'
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (n : ℝ) + 3 < (n + 2) ^ 2 := by nlinarith
  have hc2 : (n : ℝ) + 3 < n * (n + 2) ^ 2 := by nlinarith
  have hcp : (0 : ℝ) < (n + 2) ^ 2 * (n + 1) := by positivity
  have hcnn : (0 : ℝ) ≤ (n + 2) ^ 2 := by positivity
  rw [Int.floor_eq_iff]
  rcases Nat.even_or_odd n with he | ho
  · have hs' : s = -1 := by rw [hs, pow_succ, he.neg_one_pow]; ring
    rw [hs'] at hlo' hhi'
    rw [if_pos he]
    push_cast
    rw [← hD]
    constructor
    · by_contra h
      rw [not_le] at h
      have h1 := mul_le_mul_of_nonneg_left (show Z - D ≤ -1 by linarith) hn1.le
      have hx : (n + 1) * (Z - D) - -1 ≤ -(n : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left hx hcnn
      linarith
    · by_contra h
      rw [not_lt] at h
      have h1 := mul_nonneg hn1.le (show (0 : ℝ) ≤ Z - D by linarith)
      have hx : (1 : ℝ) ≤ (n + 1) * (Z - D) - -1 := by linarith
      have := mul_le_mul_of_nonneg_left hx hcnn
      linarith
  · have hs' : s = 1 := by rw [hs, pow_succ, ho.neg_one_pow]; ring
    rw [hs'] at hlo' hhi'
    rw [if_neg (Nat.not_even_iff_odd.2 ho)]
    push_cast
    rw [← hD]
    constructor
    · by_contra h
      rw [not_le] at h
      have h1 := mul_nonpos_of_nonneg_of_nonpos hn1.le (show Z - D ≤ 0 by linarith)
      have hx : (n + 1) * (Z - D) - 1 ≤ -1 := by linarith
      have := mul_le_mul_of_nonneg_left hx hcnn
      linarith
    · by_contra h
      rw [not_lt] at h
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Z - D by linarith) hn1.le
      have hx : (n : ℝ) ≤ (n + 1) * (Z - D) - 1 := by linarith
      have := mul_le_mul_of_nonneg_left hx hcnn
      linarith

theorem floor_thm : ∀ n : ℕ, 2 ≤ n →
    OMA.S_oeis_a000274_c2.a n =
      ((Int.floor ((n.factorial : ℝ) / Real.exp 1) -
        Int.floor (((n - 1).factorial : ℝ) / Real.exp 1) : ℤ) : ℚ) / 2 := by
  rintro (_|k) hn
  · omega
  unfold OMA.S_oeis_a000274_c2.a
  rw [Nat.succ_sub_one, floor_derangements, floor_derangements, numDerangements_succ]
  rcases Nat.even_or_odd k with he | he <;> simp [he, he.neg_one_pow, Nat.not_even_iff_odd.2] <;> ring

open OMA.S_oeis_a000274_c2 Finset

/-- Insert `m` into slot `p` of a list (slot `0` is the front). -/
def ins (m : ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => m :: l
  | _ + 1, [] => [m]
  | p + 1, x :: t => x :: ins m p t

/-- `1` when slot `p` lies inside a succession of `l`. -/
def gap : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | 1, [] => 0
  | 1, [_] => 0
  | 1, x :: y :: _ => if y = x + 1 then 1 else 0
  | _ + 2, [] => 0
  | p + 2, _ :: t => gap (p + 1) t

/-- `1` when slot `p` comes right after an entry `x` with `x + 1 = m`. -/
def aft (m : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | 1, x :: _ => if x + 1 = m then 1 else 0
  | p + 2, _ :: t => aft m (p + 1) t

theorem succs_cons_big (m : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < m) :
    succs (m :: l) = succs l := by
  cases l with
  | nil => simp [succs]
  | cons y t =>
    have hy : y < m := hl y (by simp)
    have : ¬ y = m + 1 := by omega
    simp [succs, this]

theorem ins_succs (m : ℕ) (l : List ℕ) : ∀ p, p ≤ l.length → (∀ x ∈ l, x < m) →
    succs (ins m p l) + gap p l = succs l + aft m p l := by
  induction l with
  | nil =>
    intro p hp _
    have : p = 0 := by simpa using hp
    subst this
    simp [ins, succs, gap, aft]
  | cons x t ih =>
    intro p hp hl
    cases p with
    | zero =>
      simp only [ins, gap, aft]
      rw [succs_cons_big m _ hl]
    | succ p =>
      cases p with
      | zero =>
        have ht : ∀ y ∈ t, y < m := fun y hy => hl y (by simp [hy])
        show succs (x :: m :: t) + gap 1 (x :: t) = succs (x :: t) + aft m 1 (x :: t)
        have e : succs (x :: m :: t) = (if m = x + 1 then 1 else 0) + succs t := by
          show (if m = x + 1 then 1 else 0) + succs (m :: t) = _
          rw [succs_cons_big m t ht]
        rw [e]
        cases t with
        | nil =>
          simp only [gap, aft, succs]
          split_ifs <;> omega
        | cons y u =>
          simp only [gap, aft, succs]
          split_ifs <;> omega
      | succ p =>
        cases t with
        | nil => simp at hp
        | cons y u =>
          have ht : ∀ z ∈ y :: u, z < m := fun z hz => hl z (by simp [hz])
          have hp' : p + 1 ≤ (y :: u).length := by simp at hp ⊢; omega
          have h := ih (p + 1) hp' ht
          have e1 : ins m (p + 1 + 1) (x :: y :: u) = x :: y :: ins m p u := rfl
          have e2 : ins m (p + 1) (y :: u) = y :: ins m p u := rfl
          rw [e2] at h
          rw [e1]
          show (if y = x + 1 then 1 else 0) + succs (y :: ins m p u) + gap (p + 1) (y :: u) =
            (if y = x + 1 then 1 else 0) + succs (y :: u) + aft m (p + 1) (y :: u)
          omega

theorem gap_aft_le (m : ℕ) (l : List ℕ) : ∀ p, (∀ x ∈ l, x < m) → gap p l + aft m p l ≤ 1 := by
  induction l with
  | nil => intro p _; rcases p with _ | _ | p <;> simp [gap, aft]
  | cons x t ih =>
    intro p hl
    have ht : ∀ y ∈ t, y < m := fun y hy => hl y (by simp [hy])
    cases p with
    | zero => simp [gap, aft]
    | succ p =>
      cases p with
      | zero =>
        cases t with
        | nil => simp only [gap, aft]; split_ifs <;> omega
        | cons y u =>
          have hy : y < m := ht y (by simp)
          simp only [gap, aft]
          split_ifs <;> omega
      | succ p =>
        simp only [gap, aft]
        exact ih (p + 1) ht

theorem sum_gap (l : List ℕ) : ∑ p ∈ range (l.length + 1), gap p l = succs l := by
  induction l with
  | nil => simp [gap, succs]
  | cons x t ih =>
    rw [List.length_cons, sum_range_succ', sum_range_succ']
    have h2 : ∀ p ∈ range t.length, gap (p + 1 + 1) (x :: t) = gap (p + 1) t := by
      intro p _; rfl
    rw [sum_congr rfl h2]
    rw [sum_range_succ'] at ih
    have h0 : gap 0 t = 0 := by cases t <;> rfl
    rw [h0, add_zero] at ih
    rw [ih]
    cases t with
    | nil => simp [gap, succs]
    | cons y u =>
      show _ + (if y = x + 1 then 1 else 0) + 0 = (if y = x + 1 then 1 else 0) + succs (y :: u)
      omega

theorem sum_aft (m : ℕ) (l : List ℕ) :
    ∑ p ∈ range (l.length + 1), aft m p l = l.countP (fun x => x + 1 = m) := by
  induction l with
  | nil => simp [aft]
  | cons x t ih =>
    rw [List.length_cons, sum_range_succ', sum_range_succ']
    have h2 : ∀ p ∈ range t.length, aft m (p + 1 + 1) (x :: t) = aft m (p + 1) t := by
      intro p _; rfl
    rw [sum_congr rfl h2]
    rw [sum_range_succ'] at ih
    have h0 : aft m 0 t = 0 := by cases t <;> rfl
    rw [h0, add_zero] at ih
    rw [ih, List.countP_cons]
    show _ + (if x + 1 = m then 1 else 0) + 0 = _
    simp

theorem ins_perm (m : ℕ) : ∀ (p : ℕ) (l : List ℕ), (ins m p l).Perm (m :: l)
  | 0, l => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | p + 1, x :: t => ((ins_perm m p t).cons x).trans (List.Perm.swap m x t)

theorem ins_erase (m : ℕ) : ∀ (p : ℕ) (l : List ℕ), m ∉ l → (ins m p l).erase m = l
  | 0, l, _ => List.erase_cons_head m l
  | _ + 1, [], _ => by simp [ins]
  | p + 1, x :: t, h => by
    have hx : x ≠ m := fun e => h (by simp [e])
    have ht : m ∉ t := fun e => h (by simp [e])
    show (x :: ins m p t).erase m = x :: t
    rw [List.erase_cons_tail (by simpa using hx), ins_erase m p t ht]

theorem ins_inj (m : ℕ) (l : List ℕ) (hm : m ∉ l) : ∀ p q, p ≤ l.length → q ≤ l.length →
    ins m p l = ins m q l → p = q := by
  induction l with
  | nil => intro p q hp hq _; simp at hp hq; omega
  | cons x t ih =>
    have hx : x ≠ m := fun e => hm (by simp [e])
    have ht : m ∉ t := fun e => hm (by simp [e])
    intro p q hp hq he
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q => exact absurd (List.cons_eq_cons.1 he).1.symm hx
    | succ p =>
      cases q with
      | zero => exact absurd (List.cons_eq_cons.1 he).1 hx
      | succ q =>
        have := ih ht p q (by simp at hp; omega) (by simp at hq; omega)
          (List.cons_eq_cons.1 he).2
        omega

theorem ins_surj (m : ℕ) : ∀ l : List ℕ, m ∈ l →
    ∃ p, p ≤ (l.erase m).length ∧ ins m p (l.erase m) = l
  | [], h => by simp at h
  | x :: t, h => by
    by_cases hx : x = m
    · subst hx
      exact ⟨0, by simp, by simp [ins]⟩
    · have ht : m ∈ t := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e.symm hx
        · exact e
      obtain ⟨p, hp, he⟩ := ins_surj m t ht
      have e1 : (x :: t).erase m = x :: t.erase m := List.erase_cons_tail (by simpa using hx)
      refine ⟨p + 1, by rw [e1]; simpa using hp, ?_⟩
      rw [e1]
      show x :: ins m p (t.erase m) = x :: t
      rw [he]

/-- Permutations of `1..n`. -/
def PF (n : ℕ) : Finset (List ℕ) := (List.range' 1 n).permutations.toFinset

/-- The number of permutations of `1..n` with `k` successions. -/
def S (n k : ℕ) : ℕ := ((PF n).filter fun l => succs l = k).card

theorem mem_PF (n : ℕ) (l : List ℕ) : l ∈ PF n ↔ l.Perm (List.range' 1 n) := by
  rw [PF, List.mem_toFinset, List.mem_permutations]

theorem range_succ_perm (n : ℕ) : (List.range' 1 (n + 1)).Perm ((n + 1) :: List.range' 1 n) := by
  rw [List.range'_concat, show 1 + 1 * n = n + 1 by omega]
  exact List.perm_append_singleton _ _

theorem lt_of_PF {n : ℕ} {l : List ℕ} (hl : l ∈ PF n) : ∀ x ∈ l, x < n + 1 := by
  intro x hx
  have := ((mem_PF n l).1 hl).mem_iff.1 hx
  rw [List.mem_range'_1] at this
  omega

theorem len_of_PF {n : ℕ} {l : List ℕ} (hl : l ∈ PF n) : l.length = n := by
  rw [((mem_PF n l).1 hl).length_eq, List.length_range']

theorem fib (n : ℕ) (l : List ℕ) (hl : l ∈ PF (n + 1)) (k : ℕ) :
    ((range (n + 2)).filter fun p => succs (ins (n + 2) p l) = k).card =
      (if succs l = k + 1 then 1 else 0) * succs l + (if k = succs l + 1 then 1 else 0) +
        (if k = succs l then 1 else 0) * (n + 1 - succs l) := by
  have hlt := lt_of_PF hl
  have hlen := len_of_PF hl
  have hA : l.countP (fun x => x + 1 = n + 2) = 1 := by
    rw [((mem_PF _ l).1 hl).countP_eq, range_succ_perm n |>.countP_eq, List.countP_cons]
    have : List.countP (fun x => x + 1 = n + 2) (List.range' 1 n) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      rw [List.mem_range'_1] at hx
      simp only [decide_eq_true_eq]
      omega
    rw [this]
    simp
  have hg := sum_gap l
  have ha := sum_aft (n + 2) l
  rw [hA, hlen] at ha
  rw [hlen] at hg
  rw [card_filter]
  have pt : ∀ p ∈ range (n + 2), (if succs (ins (n + 2) p l) = k then 1 else 0) =
      gap p l * (if succs l = k + 1 then 1 else 0) +
        aft (n + 2) p l * (if k = succs l + 1 then 1 else 0) +
        (1 - gap p l - aft (n + 2) p l) * (if k = succs l then 1 else 0) := by
    intro p hp
    rw [Finset.mem_range] at hp
    have E := ins_succs (n + 2) l p (by omega) hlt
    have B := gap_aft_le (n + 2) l p hlt
    rcases (show gap p l = 0 ∨ gap p l = 1 by omega) with h1 | h1 <;>
      rcases (show aft (n + 2) p l = 0 ∨ aft (n + 2) p l = 1 by omega) with h2 | h2 <;>
      rw [h1, h2] at E ⊢ <;> split_ifs <;> omega
  rw [sum_congr rfl pt, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, hg, ha]
  have hsum : ∑ p ∈ range (n + 2), (1 - gap p l - aft (n + 2) p l) = n + 1 - succs l := by
    have h1 : ∑ p ∈ range (n + 2), ((1 - gap p l - aft (n + 2) p l) + gap p l + aft (n + 2) p l)
        = n + 2 := by
      rw [sum_congr rfl (g := fun _ => 1) (fun p _ => by
        have := gap_aft_le (n + 2) l p hlt; omega)]
      simp
    rw [sum_add_distrib, sum_add_distrib, hg, ha] at h1
    omega
  rw [hsum]
  ring

theorem S_succ (n k : ℕ) : S (n + 2) k =
    ∑ l ∈ PF (n + 1), ((range (n + 2)).filter fun p => succs (ins (n + 2) p l) = k).card := by
  have hset : (PF (n + 2)).filter (fun l => succs l = k) = (PF (n + 1)).biUnion fun l =>
      ((range (n + 2)).filter fun p => succs (ins (n + 2) p l) = k).image
        fun p => ins (n + 2) p l := by
    ext l'
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hl', hk⟩
      have hm : n + 2 ∈ l' := ((mem_PF _ l').1 hl').mem_iff.2 (by rw [List.mem_range'_1]; omega)
      obtain ⟨p, hp, he⟩ := ins_surj (n + 2) l' hm
      have hperm : (l'.erase (n + 2)).Perm (List.range' 1 (n + 1)) := by
        have h1 := ((mem_PF _ l').1 hl').erase (n + 2)
        have h2 := (range_succ_perm (n + 1)).erase (n + 2)
        rw [List.erase_cons_head] at h2
        exact h1.trans h2
      have hlen : (l'.erase (n + 2)).length = n + 1 := by
        rw [hperm.length_eq, List.length_range']
      refine ⟨l'.erase (n + 2), (mem_PF _ _).2 hperm, p, ⟨by omega, ?_⟩, he⟩
      rw [he]; exact hk
    · rintro ⟨l, hl, p, ⟨_, hk⟩, rfl⟩
      refine ⟨(mem_PF _ _).2 ?_, hk⟩
      refine (ins_perm _ p l).trans ?_
      refine List.Perm.trans ?_ (range_succ_perm (n + 1)).symm
      exact ((mem_PF _ l).1 hl).cons _
  rw [S, hset, card_biUnion]
  · refine sum_congr rfl fun l hl => ?_
    have hm : n + 2 ∉ l := fun h => by have := lt_of_PF hl _ h; omega
    rw [card_image_of_injOn]
    intro p hp q hq he
    have hp' := (mem_range.1 (mem_filter.1 hp).1)
    have hq' := (mem_range.1 (mem_filter.1 hq).1)
    exact ins_inj (n + 2) l hm p q (by rw [len_of_PF hl]; omega)
      (by rw [len_of_PF hl]; omega) he
  · intro l hl l2 hl2 hll
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hx2
    obtain ⟨p, _, rfl⟩ := mem_image.1 hx
    obtain ⟨q, _, he⟩ := mem_image.1 hx2
    have hm : n + 2 ∉ l := fun h => by have := lt_of_PF hl _ h; omega
    have hm2 : n + 2 ∉ l2 := fun h => by have := lt_of_PF hl2 _ h; omega
    apply hll
    rw [← ins_erase (n + 2) p l hm, ← ins_erase (n + 2) q l2 hm2, he]

theorem S_rec (n k : ℕ) : S (n + 2) k = (k + 1) * S (n + 1) (k + 1) +
    (match k with
      | 0 => 0
      | k' + 1 => S (n + 1) k') + (n + 1 - k) * S (n + 1) k := by
  rw [S_succ, sum_congr rfl fun l hl => fib n l hl k, sum_add_distrib, sum_add_distrib]
  have e1 : ∑ l ∈ PF (n + 1), (if succs l = k + 1 then 1 else 0) * succs l =
      (k + 1) * S (n + 1) (k + 1) := by
    rw [S, card_eq_sum_ones, sum_filter, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h <;> simp [h]
  have e3 : ∑ l ∈ PF (n + 1), (if k = succs l then 1 else 0) * (n + 1 - succs l) =
      (n + 1 - k) * S (n + 1) k := by
    rw [S, card_eq_sum_ones, sum_filter, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : succs l = k
    · rw [if_pos h.symm, if_pos h, h]; ring
    · rw [if_neg (Ne.symm h), if_neg h]; ring
  have e2 : ∑ l ∈ PF (n + 1), (if k = succs l + 1 then 1 else 0) =
      (match k with
        | 0 => 0
        | k' + 1 => S (n + 1) k') := by
    cases k with
    | zero => simp
    | succ k' =>
      show _ = S (n + 1) k'
      rw [S, card_eq_sum_ones, sum_filter]
      refine sum_congr rfl fun l _ => ?_
      by_cases h : succs l = k'
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
  rw [e1, e2, e3]

/-- The A000255 recursion. -/
def R : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 => (m + 2) * R (m + 1) + (m + 1) * R m

theorem alg (N k : ℕ) : (N + 1).choose k * R (N + 1 - k) =
    (k + 1) * (N.choose (k + 1) * R (N - (k + 1))) +
    (match k with
      | 0 => 0
      | k' + 1 => N.choose k' * R (N - k')) + (N + 1 - k) * (N.choose k * R (N - k)) := by
  rcases Nat.lt_or_ge N k with hk | hk
  · rcases Nat.eq_or_lt_of_le hk with e | hlt
    · subst e
      simp [Nat.choose_eq_zero_of_lt, R]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h1 : (N + 1).choose (k' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : N.choose (k' + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h3 : N.choose k' = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h4 : N.choose (k' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2, h3, h4]
  · obtain ⟨m, rfl⟩ : ∃ m, N = k + m := ⟨N - k, by omega⟩
    have hc : (k + m).choose (k + 1) * (k + 1) = (k + m).choose k * m := by
      rw [Nat.choose_succ_right_eq]; congr 1; omega
    have e1 : k + m + 1 - k = m + 1 := by omega
    have e2 : k + m - k = m := by omega
    have e3 : k + m - (k + 1) = m - 1 := by omega
    rw [e1, e2, e3]
    have hR : R (m + 1) = m * R (m - 1) + (m + 1) * R m := by
      cases m with
      | zero => simp [R]
      | succ m' =>
        show (m' + 2) * R (m' + 1) + (m' + 1) * R m' = _
        simp only [Nat.add_sub_cancel]
        ring
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, zero_add, mul_one, one_mul, add_zero] at hc ⊢
      rw [hR, Nat.choose_one_right]
    | succ k' =>
      have e4 : k' + 1 + m - k' = m + 1 := by omega
      show (k' + 1 + m + 1).choose (k' + 1) * R (m + 1) = _ +
        (k' + 1 + m).choose k' * R (k' + 1 + m - k') + _
      rw [e4, Nat.choose_succ_succ' (k' + 1 + m) k']
      have : (k' + 1 + 1) * ((k' + 1 + m).choose (k' + 1 + 1) * R (m - 1)) =
          (k' + 1 + m).choose (k' + 1) * m * R (m - 1) := by
        rw [← hc]; ring
      rw [this, hR]
      ring

theorem PF1 : PF 1 = {[1]} := by
  ext l
  rw [mem_PF, Finset.mem_singleton]
  simp [List.perm_singleton]

theorem PF0 : PF 0 = {[]} := by
  ext l
  rw [mem_PF, Finset.mem_singleton]
  simp

theorem S_closed : ∀ N k, S (N + 1) k = N.choose k * R (N - k) := by
  intro N
  induction N with
  | zero =>
    intro k
    rw [S, PF1]
    cases k with
    | zero =>
      have h1 : succs [1] = 0 := rfl
      rw [Finset.filter_singleton, if_pos h1, Finset.card_singleton]; rfl
    | succ k => simp [succs]
  | succ N ih =>
    intro k
    rw [S_rec, alg]
    cases k with
    | zero => simp only [ih]
    | succ k' => simp only [ih]

theorem D_R : ∀ M, numDerangements (M + 2) = (M + 1) * R M ∧
    numDerangements (M + 3) = (M + 2) * R (M + 1) := by
  intro M
  induction M with
  | zero => constructor <;> decide
  | succ M ih =>
    refine ⟨ih.2, ?_⟩
    rw [numDerangements_add_two, ih.1, ih.2]
    show _ = (M + 1 + 2) * ((M + 2) * R (M + 1) + (M + 1) * R M)
    ring

theorem count_thm (n : ℕ) : ((twoSucc n).ncard : ℚ) = a n := by
  have hset : twoSucc n = ((PF n).filter fun l => succs l = 2 : Finset (List ℕ)) := by
    ext l
    simp [twoSucc, mem_PF]
  rw [hset, Set.ncard_coe_finset]
  show ((S n 2 : ℕ) : ℚ) = a n
  rcases n with _ | N
  · have : S 0 2 = 0 := by simp [S, PF0, succs]
    rw [this, a]; simp
  · rw [S_closed, a]
    rcases N with _ | _ | M
    · simp
    · simp
    · rw [show M + 2 - 2 = M by omega, Nat.add_sub_cancel, (D_R M).1]
      push_cast
      rw [Nat.cast_choose_two]
      push_cast
      ring

theorem edition_thm :
    (∀ n : ℕ, 2 ≤ n →
      a n =
        ((Int.floor ((n.factorial : ℝ) / Real.exp 1) -
          Int.floor (((n - 1).factorial : ℝ) / Real.exp 1) : ℤ) : ℚ) / 2) ∧
    ∀ n : ℕ, ((twoSucc n).ncard : ℚ) = a n :=
  ⟨floor_thm, count_thm⟩

end OMA.P_oeis_a000274_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a000274_c2.main := OMA.P_oeis_a000274_c2.edition_thm
