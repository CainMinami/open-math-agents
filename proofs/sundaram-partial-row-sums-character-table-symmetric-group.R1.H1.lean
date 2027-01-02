import OMAReductions.R_sundaram_partial_row_sums_character_table_symmetric_group_R1
import Mathlib

/-!
# Sundaram's conjecture: the row of the sign character

List the partitions of n in increasing lexicographic order of their weakly decreasing part
sequences. The partial sums of (-1)^(n - number of parts) are nonnegative. S. Sundaram, On a
positivity conjecture in the character table of S_n (2019), notes that this would follow from her
conjecture. It is proved for every n in L. Yang, An asymptotic form of Sundaram's conjecture, arXiv
2612.28218 (December 2026), Lemma 6.2 (C4) and Section 9.4. No priority is claimed. The other rows
of the character table are not touched.

The proof below is different from Yang's and was found before his article was consulted. Let A(m, t) be
the signed number of partitions of t with parts at most m. An induction on the largest part shows
that a partial sum at t with parts at most 2r + 2 lies between 0 and
A(2r, t) + A(2r + 1, t + 1), a quantity that does not decrease when r grows.

Proof and Lean text by GPT-6.3 Astra; plan and assembly by Claude Opus 5.6.
-/

section
namespace Sund

open OMA.S_sundaram_partial_row_sums_character_table_symmetric_group (key LexLE)
open Classical

def Good (v : List ℕ) : Prop :=
  v.Pairwise (fun a b => b ≤ a) ∧ ∀ i ∈ v, 0 < i

def Below (v : List ℕ) (m : ℕ) : Prop := ∀ i ∈ v, i ≤ m

theorem good_cons {k : ℕ} {v : List ℕ} :
    Good (k :: v) ↔ 0 < k ∧ Good v ∧ Below v k := by
  simp only [Good, Below, List.pairwise_cons, List.forall_mem_cons]
  tauto

theorem below_cons {k m : ℕ} {v : List ℕ} (h : Good (k :: v)) :
    Below (k :: v) m ↔ k ≤ m :=
  ⟨fun b => b k List.mem_cons_self, fun e => List.forall_mem_cons.mpr
    ⟨e, fun i hi => ((good_cons.mp h).2.2 i hi).trans e⟩⟩

theorem good_zero {v : List ℕ} (g : Good v) (h : Below v 0) : v = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun i hi => (g.2 i hi).not_ge (h i hi)

theorem parts_key {n : ℕ} (p : Nat.Partition n) :
    (key p : Multiset ℕ) = p.parts := by
  rw [key, Multiset.coe_reverse, Multiset.sort_eq]

theorem key_inj {n : ℕ} : Function.Injective (key (n := n)) := fun p q h =>
  Nat.Partition.ext (by rw [← parts_key p, ← parts_key q, h])

theorem good_key {n : ℕ} (p : Nat.Partition n) : Good (key p) :=
  ⟨List.pairwise_reverse.mpr (Multiset.pairwise_sort _ _),
    fun i hi => p.parts_pos (by rwa [← parts_key])⟩

theorem sum_key {n : ℕ} (p : Nat.Partition n) : (key p).sum = n := by
  rw [← Multiset.sum_coe, parts_key, p.parts_sum]

theorem exists_key {n : ℕ} {v : List ℕ} (g : Good v) (s : v.sum = n) :
    ∃ p : Nat.Partition n, key p = v :=
  ⟨⟨v, fun hi => g.2 _ hi, s⟩,
    (Multiset.coe_eq_coe.mp (parts_key _)).eq_of_pairwise' (good_key _).1 g.1⟩

noncomputable def pool (t : ℤ) : Finset (List ℕ) :=
  (Finset.univ.image (key (n := t.toNat))).filter fun v => (v.sum : ℤ) = t

theorem mem_pool {v : List ℕ} {t : ℤ} :
    v ∈ pool t ↔ Good v ∧ (v.sum : ℤ) = t := by
  rw [pool, Finset.mem_filter, Finset.mem_image]
  refine and_congr_left fun e => ⟨?_, fun g => ?_⟩
  · rintro ⟨p, -, rfl⟩
    exact good_key p
  · obtain ⟨p, h⟩ := exists_key (n := t.toNat) g (by omega)
    exact ⟨p, Finset.mem_univ _, h⟩

noncomputable def block (m : ℕ) (t : ℤ) : Finset (List ℕ) :=
  (pool t).filter fun v => Below v m

def Before (v w : List ℕ) : Prop := v = w ∨ List.Lex (· < ·) v w

noncomputable def cut (w : List ℕ) : Finset (List ℕ) :=
  (pool w.sum).filter fun v => Before v w

theorem mem_block {m : ℕ} {t : ℤ} {v : List ℕ} :
    v ∈ block m t ↔ Good v ∧ (v.sum : ℤ) = t ∧ Below v m := by
  rw [block, Finset.mem_filter, mem_pool, and_assoc]

theorem before_cons {j k : ℕ} {u v : List ℕ} :
    Before (j :: u) (k :: v) ↔ j < k ∨ j = k ∧ Before u v := by
  simp only [Before, List.cons.injEq, List.cons_lex_cons_iff]
  tauto

theorem before_below {u v : List ℕ} {m : ℕ} (g : Good u) (e : Before u v)
    (b : Below v m) : Below u m := by
  cases u with
  | nil => exact fun _ => nofun
  | cons i u =>
    rw [below_cons g]
    cases v with
    | nil => simp [Before] at e
    | cons j v =>
      have := b j List.mem_cons_self
      rcases before_cons.mp e with h | h <;> omega

theorem pool_split (m : ℕ) (t : ℤ) (Q R : List ℕ → Prop) [DecidablePred Q] [DecidablePred R]
    (h0 : Q []) (h : ∀ j u, Good (j :: u) → (Q (j :: u) ↔ j ≤ m ∨ j = m+1 ∧ R u))
    (b : ∀ u, Good u → R u → Below u (m+1)) :
    (pool t).filter Q =
      block m t ∪ ((pool (t - (m+1))).filter R).image (List.cons (m+1)) := by
  ext w
  rw [Finset.mem_union, Finset.mem_filter, mem_block, Finset.mem_image, mem_pool]
  cases w with
  | nil => simp [h0, Below]
  | cons j u =>
    constructor
    · rintro ⟨⟨g, s⟩, q⟩
      rcases (h j u g).mp q with hj | ⟨rfl, r⟩
      · exact Or.inl ⟨g, s, (below_cons g).mpr hj⟩
      · rw [List.sum_cons, Nat.cast_add] at s
        exact Or.inr ⟨u, Finset.mem_filter.mpr
          ⟨mem_pool.mpr ⟨(good_cons.mp g).2.1, by omega⟩, r⟩, rfl⟩
    · rintro (⟨g, s, c⟩ | ⟨x, hx, e⟩)
      · exact ⟨⟨g, s⟩, (h j u g).mpr (Or.inl ((below_cons g).mp c))⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        rw [Finset.mem_filter, mem_pool] at hx
        obtain ⟨⟨gx, s⟩, q⟩ := hx
        have g := good_cons.mpr ⟨Nat.succ_pos m, gx, b _ gx q⟩
        exact ⟨⟨g, by rw [List.sum_cons]; omega⟩, (h _ _ g).mpr (Or.inr ⟨rfl, q⟩)⟩

def wt (u : List ℕ) : ℤ := (-1) ^ (u.sum + u.length)

theorem sum_split (m : ℕ) (t : ℤ) (s : Finset (List ℕ)) :
    ∑ u ∈ block m t ∪ s.image (List.cons (m+1)), wt u =
      (∑ u ∈ block m t, wt u) + (-1) ^ m * ∑ u ∈ s, wt u := by
  rw [Finset.sum_union, Finset.sum_image List.cons_injective.injOn, Finset.mul_sum]
  · refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
    simp only [wt, List.sum_cons, List.length_cons]
    ring
  · refine Finset.disjoint_left.mpr fun u h hu => ?_
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu
    exact Nat.not_succ_le_self m ((mem_block.mp h).2.2 _ List.mem_cons_self)

noncomputable def A (m : ℕ) (t : ℤ) : ℤ := ∑ v ∈ block m t, wt v

noncomputable def P (w : List ℕ) : ℤ := ∑ v ∈ cut w, wt v

theorem A_step (m : ℕ) (t : ℤ) :
    A (m+1) t = A m t + (-1) ^ m * A (m+1) (t - (m+1)) := by
  have e : block (m+1) t = block m t ∪ (block (m+1) (t - (m+1))).image (List.cons (m+1)) :=
    pool_split m t _ _ (fun _ => nofun)
      (fun j u g => by
        rw [below_cons g]
        exact ⟨fun e => e.lt_or_eq.imp Nat.le_of_lt_succ
          fun e => ⟨e, e ▸ (good_cons.mp g).2.2⟩,
          fun e => e.elim Nat.le_succ_of_le fun e => e.1.le⟩)
      fun _ _ => id
  unfold A
  rw [e, sum_split]

theorem P_step {m : ℕ} {v : List ℕ} (g : Good ((m+1) :: v)) :
    P ((m+1) :: v) = A m ↑((m+1) :: v).sum + (-1) ^ m * P v := by
  have e : (((m+1) :: v).sum : ℤ) - (m+1) = v.sum := by simp
  unfold A P
  rw [← sum_split, cut, cut, ← e]
  exact congrArg (∑ u ∈ ·, wt u) (pool_split m _ _ _ (Or.inr List.Lex.nil)
    (fun _ _ _ => by rw [before_cons, Nat.lt_succ_iff])
    fun _ h q => before_below h q (good_cons.mp g).2.2)

theorem A_negative (m : ℕ) : ∀ t < 0, A m t = 0 := fun t ht =>
  Finset.sum_eq_zero fun v h => by
    have := (mem_block.mp h).2.1
    omega

theorem pool_zero : pool 0 = {[]} := by
  ext v
  rw [mem_pool, Finset.mem_singleton]
  refine ⟨fun ⟨g, s⟩ => good_zero g fun i hi => ?_, fun h => h ▸ ⟨⟨.nil, fun _ => nofun⟩, rfl⟩⟩
  have := List.le_sum_of_mem hi
  omega

theorem A_zero (m : ℕ) : A m 0 = 1 := by
  simp [A, block, pool_zero, Finset.filter_singleton, Below, wt]

theorem P_nil : P [] = 1 := by
  simp [P, cut, pool_zero, Finset.filter_singleton, Before, wt]

theorem P_key {n : ℕ} (p : Nat.Partition n) :
    P (key p) = ∑ q ∈ Finset.univ.filter (fun q => LexLE q p),
      (-1 : ℤ) ^ (n - q.parts.card) := by
  have e : cut (key p) =
      (Finset.univ.filter (fun q => LexLE q p)).image key := by
    ext v
    rw [cut, Finset.mem_filter, mem_pool, Finset.mem_image]
    constructor
    · rintro ⟨⟨g, s⟩, h⟩
      obtain ⟨q, rfl⟩ := exists_key g ((Nat.cast_inj.mp s).trans (sum_key p))
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.imp (key_inj ·) id⟩, rfl⟩
    · rintro ⟨q, h, rfl⟩
      exact ⟨⟨good_key q, by rw [sum_key, sum_key]⟩,
        (Finset.mem_filter.mp h).2.imp (congrArg key) id⟩
  rw [P, e, Finset.sum_image key_inj.injOn]
  refine Finset.sum_congr rfl fun q _ => neg_one_pow_congr ?_
  have h := (List.length_le_sum_of_one_le _ (good_key q).2).trans_eq (sum_key q)
  rw [← parts_key, Multiset.coe_card, sum_key, Nat.even_add, Nat.even_sub h]

def sh (s : ℤ) (c : ℕ) (f : ℤ → ℤ) (t : ℤ) : ℤ := f t + s * f (t - c)

def strip (r l : ℕ) (f : ℤ → ℤ) : ℤ → ℤ :=
  (List.range' (r+1) l).foldr (fun i => sh (-1) (2*i)) f

theorem strip_sh (s : ℤ) (c r l : ℕ) (f : ℤ → ℤ) : strip r l (sh s c f) = sh s c (strip r l f) :=
  List.foldr_hom (sh s c) fun _ _ => by
    funext t
    simp only [sh, sub_right_comm t]
    ring

theorem strip_succ (r l : ℕ) (f : ℤ → ℤ) :
    strip r (l+1) f = strip r l (sh (-1) (2*(r+l+1)) f) := by
  rw [strip, List.range'_1_concat, List.foldr_append, add_right_comm]
  rfl

theorem sh_zero {f : ℤ → ℤ} (z : ∀ t < 0, f t = 0) (s : ℤ) (c : ℕ) : ∀ t < 0, sh s c f t = 0 :=
  fun t ht => by simp [sh, z t ht, z (t - c) (by omega)]

theorem recover {b : ℕ} (hb : 0 < b) {g : ℤ → ℤ} (z : ∀ t < 0, g t = 0)
    (h : ∀ t, 0 ≤ sh (-1) b g t) (t : ℤ) : 0 ≤ g t := by
  rcases lt_or_ge t 0 with ht | ht
  · exact (z t ht).ge
  have e := h t
  have := recover hb z h (t - b)
  rw [sh] at e
  omega
termination_by (t+1).toNat

theorem recover_strip (r l : ℕ) {f : ℤ → ℤ} (z : ∀ t < 0, f t = 0)
    (h : ∀ t, 0 ≤ strip r l f t) : ∀ t, 0 ≤ f t := by
  induction l generalizing f with
  | zero => exact h
  | succ l ih =>
    rw [strip_succ] at h
    exact recover (by omega) z (ih (sh_zero z _ _) h)

theorem diff_top (m : ℕ) : sh (-1) (2*(m+1)) (A (m+1)) = sh ((-1) ^ m) (m+1) (A m) := by
  funext t
  have h := A_step m (t - (m+1))
  rw [show t - (m+1) - (m+1) = t - ((2*(m+1) : ℕ) : ℤ) by omega] at h
  have e : (-1 : ℤ) ^ m * (-1) ^ m = 1 := by simp [← mul_pow]
  simp only [sh, Nat.cast_add_one]
  linear_combination A_step m t + (-1) ^ m * h + A (m+1) (t - (2*(m+1) : ℕ)) * e

theorem strip_odd (r : ℕ) (h : ∀ t, 0 ≤ strip r r (A (2*r)) t) (t : ℤ) :
    0 ≤ strip r (r+1) (A (2*r+1)) t := by
  rw [strip_succ, show 2*(r+r+1) = 2*(2*r+1) by ring, diff_top, strip_sh,
    (even_two_mul r).neg_one_pow]
  simpa [sh] using add_nonneg (h t) (h (t - (2*r+1)))

theorem strip_even (r : ℕ) : ∀ t, 0 ≤ strip r r (A (2*r)) t := by
  induction r with
  | zero =>
    change ∀ t, 0 ≤ ∑ v ∈ block 0 t, wt v
    exact fun t => Finset.sum_nonneg fun v h => by
      simp [good_zero (mem_block.mp h).1 (mem_block.mp h).2.2, wt]
  | succ r ih =>
    rw [strip_succ, show 2*(r+1+r+1) = 2*(2*r+1+1) by ring, show 2*(r+1) = 2*r+1+1 by ring,
      diff_top, strip_sh, (odd_two_mul_add_one r).neg_one_pow]
    exact strip_odd r ih

theorem A_even_nonneg (r : ℕ) : ∀ t, 0 ≤ A (2*r) t :=
  recover_strip r r (A_negative _) (strip_even r)

theorem A_odd_nonneg (r : ℕ) : ∀ t, 0 ≤ A (2*r+1) t :=
  recover_strip r (r+1) (A_negative _) (strip_odd r (strip_even r))

theorem strip_first (r l m : ℕ) (h : ∀ t, 0 ≤ strip r (l+1) (A m) t) (t : ℤ) :
    A m t ≤ A m (t + (2*r+2)) := by
  have := recover_strip (r+1) l (sh_zero (A_negative m) (-1) (2*r+2))
    (by rw [strip_sh]; exact h) (t + (2*r+2))
  simp [sh] at this
  linarith

theorem shift_odd (r : ℕ) (t : ℤ) : A (2*r+1) t ≤ A (2*r+1) (t + (2*r+2)) :=
  strip_first r r _ (strip_odd r (strip_even r)) t

theorem shift_even (r : ℕ) (t : ℤ) (ht : 0 < t) : A (2*r) t ≤ A (2*r) (t + (2*r+2)) := by
  cases r with
  | zero =>
    refine le_trans (Finset.sum_eq_zero fun v h => ?_).le (A_even_nonneg 0 _)
    obtain ⟨g, s, b⟩ := mem_block.mp h
    simp [good_zero g b] at s
    omega
  | succ r => exact strip_first (r+1) r _ (strip_even (r+1)) t

theorem A_odd (r : ℕ) (t : ℤ) : A (2*r+1) t = A (2*r) t + A (2*r+1) (t - (2*r+1)) := by
  simpa [pow_mul] using A_step (2*r) t

theorem A_even (r : ℕ) (t : ℤ) : A (2*r+2) t = A (2*r+1) t - A (2*r+2) (t - (2*r+2)) := by
  simpa [pow_succ, pow_mul, add_assoc, ← sub_eq_add_neg] using A_step (2*r+1) t

noncomputable def cap (r : ℕ) (t : ℤ) : ℤ := A (2*r) t + A (2*r+1) (t+1)

theorem cap_mono (t : ℤ) : Monotone (cap · t) := by
  refine monotone_nat_of_le_succ fun r => ?_
  have h := add_nonneg (A_even_nonneg (r+1) (t - (4*r+3))) (A_odd_nonneg (r+1) (t - (4*r+5)))
  have e₁ := A_odd r t
  have e₂ := A_even r t
  have e₃ := A_even r (t+1)
  have e₄ := A_odd (r+1) (t+1)
  have e₅ := A_even r (t - (2*r+1))
  have e₆ := A_odd (r+1) (t - (2*r+2))
  push_cast [cap] at e₄ e₆ ⊢
  ring_nf at *
  linarith

theorem odd_le_cap (r : ℕ) (t : ℤ) : A (2*r+1) t ≤ cap r t := by
  have h := shift_odd r (t - (2*r+1))
  rw [show t - (2*r+1) + (2*r+2) = t+1 by ring] at h
  rw [cap, A_odd r t]
  exact add_le_add_right h _

theorem cap_le_shift (r : ℕ) (t : ℤ) (ht : 0 < t) : cap r t ≤ A (2*r+1) (t + (2*r+2)) := by
  rw [cap, A_odd r (t + (2*r+2)), show t + (2*r+2) - (2*r+1) = t+1 by ring]
  exact add_le_add_left (shift_even r t ht) _

theorem row_bounds {w : List ℕ} (g : Good w) :
    0 ≤ P w ∧ ∀ r : ℕ, Below w (2*r+2) → P w ≤ cap r w.sum := by
  induction w with
  | nil =>
    rw [P_nil]
    exact ⟨zero_le_one, fun r _ => A_zero (2*r+1) ▸ odd_le_cap r 0⟩
  | cons k v ih =>
    obtain ⟨hk, gv, b⟩ := good_cons.mp g
    obtain ⟨r, hr⟩ : ∃ r, k = 2*r+1 ∨ k = 2*r+2 := ⟨(k-1)/2, by omega⟩
    obtain ⟨h0, hc⟩ := ih gv
    have u : P v ≤ A (2*r+1) (v.sum + (2*r+2)) := by
      rcases v.sum.eq_zero_or_pos with e | e
      · have s := shift_odd r 0
        rw [A_zero] at s
        rw [e, good_zero gv fun i hi => e ▸ List.le_sum_of_mem hi, P_nil]
        exact s
      · exact (hc r fun i hi => by have := b i hi; omega).trans (cap_le_shift r _ (by omega))
    suffices 0 ≤ P (k :: v) ∧ P (k :: v) ≤ cap r ↑(k :: v).sum from
      ⟨this.1, fun s c => this.2.trans (cap_mono _ (by have := c k List.mem_cons_self; omega))⟩
    rcases hr with rfl | rfl
    · rw [show (v.sum : ℤ) + (2*r+2) = ↑((2*r+1) :: v).sum + 1 by simp; ring] at u
      rw [P_step g, (even_two_mul r).neg_one_pow, cap]
      constructor <;> linarith [A_even_nonneg r ↑((2*r+1) :: v).sum]
    · rw [show (v.sum : ℤ) + (2*r+2) = ↑((2*r+1+1) :: v).sum by simp; ring] at u
      have := odd_le_cap r ↑((2*r+1+1) :: v).sum
      rw [P_step (m := 2*r+1) g, (odd_two_mul_add_one r).neg_one_pow]
      constructor <;> linarith

end Sund
end

/-- The partial sums of the sign over initial segments of the partitions are nonnegative. -/
theorem OMA.solution : OMA.R_sundaram_partial_row_sums_character_table_symmetric_group_R1.H1 :=
  fun _ _ μ => (Sund.row_bounds (Sund.good_key μ)).1.trans_eq (Sund.P_key μ)
