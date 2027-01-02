import OMAStatements.S_oeis_a309879_c2
import Mathlib

/-!
Proof for A309879: odd parts among the fourth largest parts of the partitions of n into 5 parts, counted on the partitions.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. The count is a sum of the indicator of an odd fourth largest part; `sum_parts5`
re-indexes the sum over the tuples of `parts5 n` as the entry's quadruple sum over l ≤ k ≤ j ≤ i,
with the fifth part n - i - j - k - l; the indicator at (l, k, j, i, _) is k % 2 (`formula`). The count is then the former edition's sequence `P309879.a` (`a_fun`), and the
former edition's proof (on upstream main, proofs/oeis-a309879.lean, by @ivillar and later provers; kept below word for
word inside the namespace `P309879`, with access modifiers dropped, its final theorem renamed `pmain`)
gives the rest for the count.
-/

namespace P309879
/-- A309879: the entry's quadruple sum over the partitions of `n` into 5 parts. -/
def a (n : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc l ((n - l) / 4),
    ∑ j ∈ Finset.Icc k ((n - k - l) / 3), ∑ i ∈ Finset.Icc j ((n - j - k - l) / 2), k % 2
-- Adapted from @Genbox's proof. One relation for all partition lengths
-- suffices to eliminate the auxiliary generating functions.
open PowerSeries Finset

-- Weighted partitions with m parts, lower bound c, and total n.
def N : ℕ → ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | 0,n,_,w => if n=0 then w [] else 0
  | m+1,n,c,w => ∑ j ∈ Icc c (n/(m+1)), N m (n-j) j (fun l => w (j::l))

-- Add a column of height m to the diagram.
lemma shift (m n c : ℕ) (w : List ℕ → ℤ) :
    N m (n+m) (c+1) w = N m n c (fun l => w (l.map Nat.succ)) := by
  induction m generalizing n c w with
  | zero => simp [N]
  | succ m ih =>
    rw [N,N,Nat.add_div_right _ (by omega)]
    apply sum_nbij' (fun j => j-1) (fun j => j+1)
    · intro j h; simp only [mem_Icc] at *; omega
    · intro j h; simp only [mem_Icc] at *; omega
    · intro j h; simp only [mem_Icc] at *; omega
    · simp
    · intro j h
      rw [mem_Icc] at h
      have := Nat.div_le_self n (m+1)
      rw [show n+(m+1)-j=n-(j-1)+m by omega, ← Nat.sub_add_cancel (show 1 ≤ j by omega)]
      simp only [Nat.add_sub_cancel]
      rw [ih]
      rfl

noncomputable def F (m : ℕ) (w : List ℕ → ℤ) : ℤ⟦X⟧ :=
  mk fun n => N m n 1 w

-- Separate the diagrams beginning with a one. In the other class
-- subtract a full column, preserving the number of parts.
lemma splitF (m : ℕ) (w : List ℕ → ℤ) :
    F (m+1) w = X^(m+1) * F (m+1) (fun l => w (l.map Nat.succ)) +
                  X * F m (fun l => w (1::l)) := by
  ext n
  unfold F
  rw [coeff_mk,map_add,coeff_X_pow_mul',coeff_mk]
  cases n with
  | zero => simp [N]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_mk]
    by_cases h : m ≤ n
    · rw [if_pos (by omega), ← shift, Nat.sub_add_cancel (by omega)]
      have e : Icc 1 ((n+1)/(m+1)) = insert 1 (Icc 2 ((n+1)/(m+1))) := by
        have g : 1 ≤ (n+1)/(m+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        ext; simp; omega
      rw [N, N,e,sum_insert (by simp),add_comm]
      rfl
    · rw [if_neg (by omega),zero_add]
      have van (k j : ℕ) (v : List ℕ → ℤ) (hj : j < k) : N k j 1 v = 0 := by
        cases k with
        | zero => omega
        | succ k => simp [N,Nat.div_eq_of_lt hj]
      rw [van _ _ _ (by omega),van _ _ _ (by omega)]

lemma linearF (m : ℕ) (w u v : List ℕ → ℤ) (a b : ℤ)
    (h : ∀ l, l.length=m → w l = a*u l + b*v l) :
    F m w = C a * F m u + C b * F m v := by
  ext n
  simp only [F,map_add,coeff_C_mul,coeff_mk]
  generalize (1:ℕ) = c
  induction m generalizing n c w u v with
  | zero => simp [N]; split <;> simp [h [] rfl]
  | succ m ih =>
    simp only [N,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    apply ih
    intro l hl
    exact h (j::l) (by simp [hl])

noncomputable def P (m : ℕ) := F m (fun _ => 1)

lemma start : P 0 = 1 := by
  ext n; simp only [P,F,coeff_mk,N,coeff_one]

lemma parts (m : ℕ) : P (m+1) = X^(m+1)*P (m+1) + X*P m := splitF m _

lemma lastPart (n c : ℕ) (w : List ℕ → ℤ) :
    N 1 n c w = if c ≤ n then w [n] else 0 := by
  simp only [N]
  by_cases h : c ≤ n
  · rw [sum_eq_single n]
    · simp [h]
    · intro b hb hne
      simp only [mem_Icc] at hb
      simp [show n-b ≠ 0 by omega]
    · simp [h]
  · simp [Icc_eq_empty_of_lt (by omega : n<c),h]

lemma nextPart (m n c : ℕ) (w : List ℕ → ℤ) :
    N (m+2) n c w = ∑ j ∈ Icc c (n/(m+2)), N (m+1) (n-j) j (fun l => w (j::l)) := rfl

def minW (l : List ℕ) : ℤ := ((l.headD 0 % 2 : ℕ):ℤ)
def nextW (l : List ℕ) : ℤ := ((l.getD 1 0 % 2 : ℕ):ℤ)

lemma firstPart :
    F 4 minW = X^4 * (P 4 - F 4 minW) + X * P 3 := by
  have u := linearF 4 (fun l => minW (l.map Nat.succ)) (fun _ => 1) minW 1 (-1) (by
    intro l hl
    match l,hl with
    | x::l,_ => simp [minW]; omega)
  unfold P
  conv_lhs => rw [splitF 3 minW,u]
  simp [minW, sub_eq_add_neg,add_comm]

lemma second :
    F 5 nextW = X^5 * (P 5 - F 5 nextW) + X * F 4 minW := by
  have u := linearF 5 (fun l => nextW (l.map Nat.succ)) (fun _ => 1) nextW 1 (-1) (by
    intro l hl
    match l,hl with
    | x::y::l,_ => simp [nextW]; omega)
  have v : (fun l => nextW (1::l)) = minW := by funext l; cases l <;> simp [nextW,minW]
  unfold P
  conv_lhs => rw [splitF 4 nextW,u,v]
  simp only [map_one,map_neg]
  ring

lemma weightCoeff (n : ℕ) : coeff n (F 5 nextW) = (a n : ℤ) := by
  simp only [F,coeff_mk,a,nextPart,lastPart,Nat.cast_sum,Nat.reduceAdd]
  iterate 4
    refine sum_congr (by ext; simp only [mem_Icc] <;> omega) (fun j hj => ?_)
  simp only [mem_Icc] at *
  rw [if_pos (by omega)]
  simp [nextW] <;> omega

-- Clear the denominator and read off coefficient n.

set_option maxHeartbeats 2000000 in
theorem pmain : ∀ n : ℕ, 22 < n →
    (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5) + a (n - 8)
      - 2 * a (n - 9) + 2 * a (n - 10) - 3 * a (n - 11) + 3 * a (n - 12) - 2 * a (n - 13)
      + 2 * a (n - 14) - a (n - 15) - a (n - 18) + 2 * a (n - 19) - a (n - 20) + a (n - 21)
      - 2 * a (n - 22) + a (n - 23) := by
  intro n hn
  have e : (1-2*X+X^2-X^3+2*X^4-X^5-X^8+2*X^9-2*X^10+3*X^11-3*X^12+2*X^13-2*X^14+X^15+X^18-2*X^19+X^20-X^21+2*X^22-X^23) * (F 5 nextW) = X^5-X^6+X^7-X^8+X^9-X^10+X^11-X^12+X^13 := by
    linear_combination
      (-(X-1)^5*(X+1)*(X^2+1)*(X^4+1)*(X^2+X+1)*(X^4+X^3+X^2+X+1)) * second +
      (X^5*(X-1)^4*(X+1)*(X^2+1)*(X^4+1)*(X^2+X+1)) * parts 4 +
      (-X*(X-1)^5*(X+1)*(X^2+1)*(X^2+X+1)*(X^4+X^3+X^2+X+1)) * firstPart +
      (X^5-X^6-X^7+X^9+X^10-X^11) * parts 3 +
      (X^2-2*X^3+X^4+X^11-2*X^12+X^13) * parts 2 +
      (-X^3*(X-1)*(X^2-X+1)*(X^6-X^3+1)) * parts 1 +
      (X^4*(X^2-X+1)*(X^6-X^3+1)) * parts 0 +
      (X^5*(X^2-X+1)*(X^6-X^3+1)) * start
  have h := congrArg (coeff n) e
  have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℤ⟦X⟧) = C (OfNat.ofNat k : ℤ) :=
    (map_ofNat C k).symm
  have xCoeff (G : ℤ⟦X⟧) : coeff n (X * G) = coeff (n-1) G := by
    simpa only [pow_one,if_pos (show 1 ≤ n by omega)] using coeff_X_pow_mul' G 1 n
  simp (disch := omega) only [add_mul,sub_mul,mul_assoc,one_mul,nc,map_add,map_sub,
    coeff_C_mul,coeff_X_pow_mul',xCoeff,coeff_X_pow,
    if_neg,if_pos,weightCoeff] at h
  linarith

end P309879

namespace Q309879
open Finset OMA.S_oeis_a309879_c2

def fwd5 : ℕ × ℕ × ℕ × ℕ × ℕ → (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ)
  | (x, y, z, w, _) => ⟨x, y, z, w⟩

def bwd5 (m : ℕ) : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ × ℕ × ℕ
  | ⟨l, k, j, i⟩ => (l, k, j, i, m - i - j - k - l)

lemma sum_parts5 {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ × ℕ × ℕ × ℕ → M) :
    ∑ t ∈ parts5 m, g t = ∑ l ∈ Icc 1 (m / 5), ∑ k ∈ Icc l ((m - l) / 4),
      ∑ j ∈ Icc k ((m - k - l) / 3), ∑ i ∈ Icc j ((m - j - k - l) / 2),
        g (l, k, j, i, m - i - j - k - l) := by
  have e1 : ∀ l ∈ Icc 1 (m / 5), ∀ k ∈ Icc l ((m - l) / 4), ∑ j ∈ Icc k ((m - k - l) / 3),
      ∑ i ∈ Icc j ((m - j - k - l) / 2), g (l, k, j, i, m - i - j - k - l) =
      ∑ p ∈ (Icc k ((m - k - l) / 3)).sigma (fun j => Icc j ((m - j - k - l) / 2)),
        g (l, k, p.1, p.2, m - p.2 - p.1 - k - l) := fun l _ k _ => Finset.sum_sigma' _ _ _
  have e2 : ∀ l ∈ Icc 1 (m / 5), ∑ k ∈ Icc l ((m - l) / 4), ∑ j ∈ Icc k ((m - k - l) / 3),
      ∑ i ∈ Icc j ((m - j - k - l) / 2), g (l, k, j, i, m - i - j - k - l) =
      ∑ q ∈ (Icc l ((m - l) / 4)).sigma
          (fun k => (Icc k ((m - k - l) / 3)).sigma (fun j => Icc j ((m - j - k - l) / 2))),
        g (l, q.1, q.2.1, q.2.2, m - q.2.2 - q.2.1 - q.1 - l) := by
    intro l hl
    rw [Finset.sum_congr rfl (e1 l hl), Finset.sum_sigma']
  rw [Finset.sum_congr rfl e2, Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => fwd5 t) (fun p _ => bwd5 m p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [parts5, IsPart5, mem_filter, mem_product, mem_Icc] at h
    simp only [fwd5, mem_sigma, mem_Icc]
    omega
  · rintro ⟨l, k, j, i⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp only [bwd5, parts5, IsPart5, mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [parts5, IsPart5, mem_filter, mem_product, mem_Icc] at h
    simp only [fwd5, bwd5, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨l, k, j, i⟩ h
    rfl
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [parts5, IsPart5, mem_filter, mem_product, mem_Icc] at h
    have : v = m - w - z - y - x := by omega
    subst this
    rfl

lemma formula (n : ℕ) : a n = ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc l ((n - l) / 4),
      ∑ j ∈ Finset.Icc k ((n - k - l) / 3), ∑ i ∈ Finset.Icc j ((n - j - k - l) / 2), k % 2 := by
  unfold a
  rw [Finset.card_filter, sum_parts5]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [fourthLargest]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

lemma a_fun : a = P309879.a := funext fun n => (formula n).trans rfl

end Q309879

theorem OMA.solution : type_of% @OMA.S_oeis_a309879_c2.main := by
  refine ⟨Q309879.formula, ?_⟩
  rw [Q309879.a_fun]
  exact P309879.pmain
