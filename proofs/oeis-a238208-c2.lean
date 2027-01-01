import OMAStatements.S_oeis_a238208_c2
import Mathlib

/-
Proof of the completing edition oeis-a238208-c2. Part (2) is the parent's proof (from the upstream
default branch), copied with credit into the namespace Parent below with its final theorem renamed
gf and its visibility marks dropped. Part (1) is new: partitions with distinct parts are finite sets of
positive integers (parts.toFinset), removing the part 1 leaves a set of parts at least 2 summing to
n - 1, and splitting such sets on their least allowed part gives the recursion of tails (D_split
against tails_split).
-/

namespace OMA.P_oeis_a238208_c2.Parent

open Finset PowerSeries OMA.S_oeis_a238208_c2

theorem coeff_geometric_mul (w d : ℕ) (hw : 0<w) (F : PowerSeries ℤ) :
    coeff d (geometric w * F) =
      ∑ j ∈ range (d+1), if w*j ≤ d then coeff (d-w*j) F else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [geometric, coeff_mk, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun n => n / w) (fun j => w*j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    have hle := mem_range.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self n w).trans_lt hle),
      (Nat.mul_div_cancel' hd).trans_le (by omega)⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_filter.mp hj).2; omega),
      dvd_mul_right w j⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro j _
    exact Nat.mul_div_cancel_left j hw
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

/-- Minimum sum of `r` distinct parts, each at least `l`. -/
def offset (r l : ℕ) := r*l + r.choose 2

theorem offset_step (r l j : ℕ) :
    l+j + offset r (l+j+1) = offset (r+1) l + (r+1)*j := by
  simp [offset, Nat.choose_succ_succ]
  ring


/-- Keeping the staircase monomial inside the series makes both sums run to the same total. -/
theorem tails_shifted (r l total : ℕ) :
    tails r l total = coeff total (factors r * X^(offset r l)) := by
  induction r generalizing l total with
  | zero => simp [tails, factors, offset, PowerSeries.coeff_one]
  | succ r ih =>
    rw [tails, factors, mul_assoc, coeff_geometric_mul _ _ (Nat.zero_lt_succ _)]
    apply sum_congr rfl
    intro j _
    have h := offset_step r l j
    have d : total - (l+j) - offset r (l+j+1) =
        total - ((r+1)*j) - offset (r+1) l := by omega
    simp only [ih, coeff_mul_X_pow', Nat.succ_eq_add_one, d]
    split_ifs <;> first | rfl | omega

theorem final_offset (k : ℕ) :
    offset (2*k) 2 + 1 = (k+1)*(2*k+1) := by
  rcases k with _ | k
  · decide
  · rw [offset, Nat.choose_two_right, show 2*(k+1)-1 = 2*k+1 by omega,
        Nat.mul_assoc 2 (k+1) (2*k+1), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring


theorem gf : ∀ n : ℕ, a n = ∑ k ∈ Finset.range (n+1),
    PowerSeries.coeff n (factors (2*k) * PowerSeries.X^((k+1)*(2*k+1))) := by
  intro n
  cases n with
  | zero => simp [a, coeff_mul_X_pow']
  | succ n =>
    rw [a, if_neg (Nat.succ_ne_zero n), Nat.add_one_sub_one]
    apply sum_congr rfl
    intro k _
    rw [tails_shifted, ← final_offset, pow_succ, ← mul_assoc]
    simp

end OMA.P_oeis_a238208_c2.Parent

namespace OMA.P_oeis_a238208_c2
open Finset OMA.S_oeis_a238208_c2

def D (r l t : ℕ) : ℕ :=
  ((range (t+1)).powerset.filter (fun s => s.card = r ∧ (∀ x ∈ s, l ≤ x) ∧ ∑ x ∈ s, x = t)).card

lemma le_sum {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ ∑ y ∈ s, y :=
  Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx

lemma D_contains (r l t : ℕ) (hl : l ≤ t) :
    ((range (t+1)).powerset.filter (fun s => s.card = r + 1 ∧ (∀ x ∈ s, l ≤ x) ∧
      ∑ x ∈ s, x = t ∧ l ∈ s)).card = D r (l+1) (t - l) := by
  rw [D]
  refine Finset.card_bij' (fun s _ => s.erase l) (fun u _ => insert l u) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_powerset] at hs ⊢
    obtain ⟨-, hc, hge, hsum, hl'⟩ := hs
    have e := Finset.add_sum_erase s (fun y => y) hl'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have := le_sum hx
      rw [mem_range]; omega
    · rw [card_erase_of_mem hl', hc]; rfl
    · intro x hx
      have h1 := hge x (mem_of_mem_erase hx)
      have h2 := ne_of_mem_erase hx
      omega
    · omega
  · intro u hu
    simp only [mem_filter, mem_powerset] at hu ⊢
    obtain ⟨hsub, hc, hge, hsum⟩ := hu
    have hlu : l ∉ u := fun h => by have := hge l h; omega
    refine ⟨?_, ?_, ?_, ?_, mem_insert_self _ _⟩
    · intro x hx
      rw [mem_insert] at hx
      rcases hx with rfl | hx
      · rw [mem_range]; omega
      · have := hsub hx; rw [mem_range] at this ⊢; omega
    · rw [card_insert_of_notMem hlu, hc]
    · intro x hx
      rw [mem_insert] at hx
      rcases hx with rfl | hx
      · exact le_refl _
      · have := hge x hx; omega
    · rw [sum_insert hlu, hsum]; omega
  · intro s hs
    simp only [mem_filter] at hs
    exact insert_erase (hs.2.2).2.2
  · intro u hu
    simp only [mem_filter, mem_powerset] at hu
    have hlu : l ∉ u := fun h => by have := hu.2.2.1 l h; omega
    exact erase_insert hlu

lemma D_split (r l t : ℕ) :
    D (r+1) l t = (if l ≤ t then D r (l+1) (t - l) else 0) + D (r+1) (l+1) t := by
  rw [D, ← card_filter_add_card_filter_not (fun s => l ∈ s), filter_filter, filter_filter]
  congr 1
  · split_ifs with hl
    · rw [← D_contains r l t hl]
      congr 1
      refine filter_congr fun s _ => ?_
      tauto
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro s _ h
      have := le_sum h.2
      omega
  · rw [D]
    congr 1
    refine filter_congr fun s _ => ?_
    constructor
    · rintro ⟨⟨hc, hge, hs⟩, hn⟩
      refine ⟨hc, fun x hx => ?_, hs⟩
      have := hge x hx
      have : x ≠ l := fun e => hn (e ▸ hx)
      omega
    · rintro ⟨hc, hge, hs⟩
      exact ⟨⟨hc, fun x hx => by have := hge x hx; omega, hs⟩,
        fun h => by have := hge l h; omega⟩

lemma D_zero (l t : ℕ) : D 0 l t = if t = 0 then 1 else 0 := by
  rw [D]
  split_ifs with ht
  · subst ht
    rw [card_eq_one]
    refine ⟨∅, ?_⟩
    ext s; simp only [mem_filter, mem_powerset, mem_singleton, card_eq_zero]
    constructor
    · exact fun h => h.2.1
    · rintro rfl; simp
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro s - ⟨hc, -, hs⟩
    rw [card_eq_zero] at hc; subst hc; simp at hs; omega

lemma D_big (r l t : ℕ) (h : t < l) : D (r+1) l t = 0 := by
  rw [D, card_eq_zero, filter_eq_empty_iff]
  rintro s - ⟨hc, hge, hs⟩
  obtain ⟨x, hx⟩ : s.Nonempty := by rw [← card_pos, hc]; omega
  have := hge x hx
  have := le_sum hx
  omega

lemma tails_split (r l t : ℕ) :
    tails (r+1) l t = (if l ≤ t then tails r (l+1) (t - l) else 0) + tails (r+1) (l+1) t := by
  rw [tails, tails, sum_range_succ', sum_range_succ]
  have h0 : ¬ (l + 1 + t ≤ t) := by omega
  rw [if_neg h0, add_zero, add_comm]
  congr 1
  · rw [add_zero]; apply Finset.sum_congr rfl
    intro j _
    rw [show l + (j + 1) = l + 1 + j by omega]

lemma tails_big (r l t : ℕ) (h : t < l) : tails (r+1) l t = 0 := by
  rw [tails]
  refine sum_eq_zero fun j _ => ?_
  rw [if_neg (by omega)]

lemma tails_eq_D (r l t : ℕ) : tails r l t = D r l t := by
  induction r generalizing l t with
  | zero => rw [D_zero, tails]; split_ifs <;> simp
  | succ r ih =>
    obtain ⟨d, hd⟩ : ∃ d, d = t + 1 - l := ⟨_, rfl⟩
    induction d generalizing l with
    | zero => rw [tails_big r l t (by omega), D_big r l t (by omega)]; simp
    | succ d ihd =>
      rw [tails_split, D_split, ihd (l+1) (by omega), ih]
      split_ifs <;> push_cast <;> rfl


/-- The distinct-part partitions of `n` with an odd number of parts, one of them `1`, as sets. -/
def S (n : ℕ) : Finset (Finset ℕ) :=
  (range (n+1)).powerset.filter (fun s => (∀ x ∈ s, 1 ≤ x) ∧ ∑ x ∈ s, x = n ∧ Odd s.card ∧ 1 ∈ s)

lemma count_eq_S (n : ℕ) : count n = (S n).card := by
  rw [count, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun p => ⟨p.1.parts.toFinset, ?_⟩
      invFun := fun s => ⟨⟨s.1.val, fun {i} hi => ?_, ?_⟩, s.1.nodup, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨p, hnd, hodd, h1⟩ := p
    have hv : p.parts.toFinset.val = p.parts := Multiset.Nodup.dedup hnd
    simp only [S, mem_filter, mem_powerset]
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hx
      rw [mem_range]; have := p.le_of_mem_parts hx; omega
    · rw [Multiset.mem_toFinset] at hx; exact p.parts_pos hx
    · rw [Finset.sum, hv, Multiset.map_id', p.parts_sum]
    · rw [Finset.card, hv]; exact hodd
    · rw [Multiset.mem_toFinset]; exact h1
  · have := (mem_filter.1 s.2).2.1 i (by simpa using hi); omega
  · have := (mem_filter.1 s.2).2.2.1
    rw [Finset.sum, Multiset.map_id'] at this; exact this
  · exact ⟨((mem_filter.1 s.2).2.2).2.1, ((mem_filter.1 s.2).2.2).2.2⟩
  · intro p
    apply Subtype.ext
    apply Nat.Partition.ext
    exact Multiset.Nodup.dedup p.2.1
  · intro s
    apply Subtype.ext
    exact Finset.val_toFinset _ |>.trans rfl

lemma S_card (n : ℕ) : (S n).card =
    ∑ k ∈ range (n+1), (if 1 ≤ n then D (2*k) (1+1) (n - 1) else 0) := by
  rw [card_eq_sum_card_fiberwise (f := fun s => s.card / 2) (t := range (n+1))]
  · refine sum_congr rfl fun k _ => ?_
    split_ifs with hn
    · rw [← D_contains (2*k) 1 n hn, S, filter_filter]
      congr 1
      refine filter_congr fun s _ => ?_
      constructor
      · rintro ⟨⟨hge, hs, hodd, h1⟩, hk⟩
        obtain ⟨c, hc⟩ := hodd
        refine ⟨by omega, hge, hs, h1⟩
      · rintro ⟨hc, hge, hs, h1⟩
        exact ⟨⟨hge, hs, ⟨k, by omega⟩, h1⟩, by omega⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro s hs
      rw [S, mem_filter] at hs
      have := le_sum (hs.2.2).2.2
      omega
  · intro s hs
    rw [S, coe_filter] at hs
    have h := card_le_card (mem_powerset.1 hs.1)
    rw [card_range] at h
    simp only [coe_range, Set.mem_Iio]; omega

theorem count_eq_a (n : ℕ) : (count n : ℤ) = a n := by
  rw [count_eq_S, S_card, a]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · rw [if_neg (by omega)]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_pos (show 1 ≤ n by omega), tails_eq_D]

end OMA.P_oeis_a238208_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a238208_c2.main :=
  ⟨OMA.P_oeis_a238208_c2.count_eq_a, OMA.P_oeis_a238208_c2.Parent.gf⟩
