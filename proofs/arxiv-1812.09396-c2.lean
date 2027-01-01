import OMAStatements.S_arxiv_1812_09396_c2
import Mathlib

open Finset

namespace WF

open OMA.S_arxiv_1812_09396_c2



theorem inj (n r : ℕ) (hn : 2 * r + 1 ≤ n) (a b : ℕ) (ha : a < 2 * r + 1) (hb : b < 2 * r + 1)
    (h : ((a : ℕ) : ZMod n) = (b : ZMod n)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

theorem mem_nb (n r : ℕ) (hn : 2 * r + 1 ≤ n) (v w : ZMod n) :
    (w = v ∨ (cyclePower n r).Adj v w) ↔
      ∃ i < 2 * r + 1, w = v - (r : ZMod n) + (i : ZMod n) := by
  rw [cyclePower, SimpleGraph.fromRel_adj]
  constructor
  · rintro (h | ⟨_, ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩⟩)
    · exact ⟨r, by omega, by rw [h]; ring⟩
    · exact ⟨r + j, by omega, by rw [h3]; push_cast; ring⟩
    · exact ⟨r - j, by omega, by rw [h3, Nat.cast_sub h2]; ring⟩
  · rintro ⟨i, hi, rfl⟩
    rcases lt_trichotomy i r with h | h | h
    · right
      refine ⟨fun hh => ?_, Or.inr ⟨r - i, by omega, by omega, ?_⟩⟩
      · have : ((r : ℕ) : ZMod n) = (i : ZMod n) := by linear_combination hh
        have := inj n r hn r i (by omega) hi this; omega
      · rw [Nat.cast_sub h.le]; ring
    · left; subst h; ring
    · right
      refine ⟨fun hh => ?_, Or.inl ⟨i - r, by omega, by omega, ?_⟩⟩
      · have : ((i : ℕ) : ZMod n) = (r : ZMod n) := by linear_combination -hh
        have := inj n r hn i r hi (by omega) this; omega
      · rw [Nat.cast_sub h.le]; ring

theorem hits_eq (n r : ℕ) (hn : 2 * r + 1 ≤ n) (D : Finset (ZMod n)) (v : ZMod n) :
    closedHits (cyclePower n r) D v =
      ((range (2 * r + 1)).filter fun i : ℕ => v - (r : ZMod n) + (i : ZMod n) ∈ D).card := by
  classical
  unfold closedHits
  have : (D.filter fun w => w = v ∨ (cyclePower n r).Adj v w) =
      ((range (2 * r + 1)).filter fun i : ℕ => v - (r : ZMod n) + (i : ZMod n) ∈ D).image
        (fun i : ℕ => v - (r : ZMod n) + (i : ZMod n)) := by
    ext w
    simp only [mem_filter, mem_image, mem_range, mem_nb n r hn]
    constructor
    · rintro ⟨hw, i, hi, rfl⟩; exact ⟨i, ⟨hi, hw⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hw⟩, rfl⟩; exact ⟨hw, i, hi, rfl⟩
  have hinj : Set.InjOn (fun i : ℕ => v - (r : ZMod n) + (i : ZMod n))
      ((range (2 * r + 1)).filter fun i : ℕ => v - (r : ZMod n) + (i : ZMod n) ∈ D) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, mem_filter, mem_range] at ha hb
    exact inj n r hn a b ha.1 hb.1 (by simpa using hab)
  convert (congrArg Finset.card this).trans (card_image_of_injOn hinj) using 2
  congr 1

theorem lower (n r k : ℕ) [NeZero n] (hn : 2 * r + 1 ≤ n) (D : Finset (ZMod n))
    (hD : IsTupleDominating (cyclePower n r) k D) : k * n ≤ D.card * (2 * r + 1) := by
  classical
  have h1 : ∑ v : ZMod n, k ≤ ∑ v : ZMod n, closedHits (cyclePower n r) D v :=
    sum_le_sum fun v _ => hD v
  simp only [sum_const, card_univ, ZMod.card, smul_eq_mul] at h1
  have h2 : ∑ v : ZMod n, closedHits (cyclePower n r) D v = D.card * (2 * r + 1) := by
    simp only [hits_eq n r hn, card_filter]
    rw [sum_comm]
    have : ∀ i ∈ range (2 * r + 1),
        ∑ v : ZMod n, (if v - (r : ZMod n) + (i : ZMod n) ∈ D then 1 else 0) = D.card := by
      intro i _
      rw [Fintype.sum_equiv (Equiv.addRight (-(r : ZMod n) + (i : ZMod n))) _
        (fun v => if v ∈ D then 1 else 0) (fun v => by simp [sub_eq_add_neg, add_assoc])]
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul, mul_comm]
  rw [mul_comm] at h1
  omega

theorem incr (n m : ℤ) (hn : 0 < n) (hm : m ≤ n) (hm0 : 0 ≤ m) (t : ℤ) :
    0 ≤ (t + 1) * m / n - t * m / n ∧ (t + 1) * m / n - t * m / n ≤ 1 := by
  have a1 := Int.ediv_mul_le (t * m) hn.ne'
  have a2 := Int.lt_ediv_add_one_mul_self (t * m) hn
  have b1 := Int.ediv_mul_le ((t + 1) * m) hn.ne'
  have b2 := Int.lt_ediv_add_one_mul_self ((t + 1) * m) hn
  constructor
  · by_contra h
    have : (t + 1) * m / n + 1 ≤ t * m / n := by omega
    nlinarith
  · by_contra h
    have : t * m / n + 2 ≤ (t + 1) * m / n := by omega
    nlinarith

theorem cnt (n m : ℤ) (hn : 0 < n) (hm : m ≤ n) (hm0 : 0 ≤ m) (a : ℤ) (L : ℕ) :
    (((range L).filter fun i : ℕ => (a + i) * m / n < (a + i + 1) * m / n).card : ℤ)
      = (a + L) * m / n - a * m / n := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [range_add_one, filter_insert]
    have h := incr n m hn hm hm0 (a + L)
    split_ifs with hc
    · rw [card_insert_of_notMem (by simp), Nat.cast_add, ih]
      have : (a + L + 1) * m / n - (a + L) * m / n = 1 := by omega
      push_cast; rw [← add_assoc]; linarith
    · rw [ih]
      have : (a + L + 1) * m / n = (a + L) * m / n := by omega
      push_cast; rw [← add_assoc]; linarith

theorem key (n m t : ℤ) (hn : 0 < n) :
    t * m / n < (t + 1) * m / n ↔ (t % n) * m / n < (t % n + 1) * m / n := by
  have e : t = t % n + n * (t / n) := by have := Int.emod_add_ediv_mul t n; linarith
  have f : ∀ s : ℤ, (s + n * (t / n)) * m / n = s * m / n + (t / n) * m := by
    intro s
    rw [show (s + n * (t / n)) * m = s * m + n * ((t / n) * m) by ring,
      Int.add_mul_ediv_left _ _ hn.ne']
  have g1 : t * m / n = (t % n) * m / n + (t / n) * m := by
    conv_lhs => rw [e]
    exact f _
  have g2 : (t + 1) * m / n = (t % n + 1) * m / n + (t / n) * m := by
    conv_lhs => rw [e]
    rw [show t % n + n * (t / n) + 1 = (t % n + 1) + n * (t / n) by ring]
    exact f _
  rw [g1, g2]
  omega

theorem upper (n r k : ℕ) [NeZero n] (hn : 2 * r + 1 ≤ n) (hk : k ≤ 2 * r + 1) :
    ∃ D : Finset (ZMod n), IsTupleDominating (cyclePower n r) k D ∧
      D.card = (k * n + 2 * r) / (2 * r + 1) := by
  classical
  set m := (k * n + 2 * r) / (2 * r + 1) with hmd
  have hmn : m ≤ n := by
    rw [hmd, Nat.div_le_iff_le_mul_add_pred (by omega)]
    have := Nat.mul_le_mul_right n hk
    rw [Nat.mul_comm (2 * r + 1)] at *
    omega
  have hmk : k * n ≤ m * (2 * r + 1) := by
    have := Nat.div_add_mod (k * n + 2 * r) (2 * r + 1)
    have := Nat.mod_lt (k * n + 2 * r) (show 0 < 2 * r + 1 by omega)
    rw [← hmd] at *
    nlinarith
  have hn0 : (0 : ℤ) < n := by have := NeZero.ne n; omega
  set F : ℤ → ℤ := fun t => t * m / n with hF
  let P : ℕ → Prop := fun i => ((i : ℤ) + 1) * m / n < ((i : ℤ) + 1 + 1) * m / n
  let D : Finset (ZMod n) := ((range n).filter fun i : ℕ => (i : ℤ) * m / n < ((i : ℤ) + 1) * m / n).image
    (fun i : ℕ => (i : ZMod n))
  have hmemD : ∀ x : ZMod n, x ∈ D ↔ (x.val : ℤ) * m / n < ((x.val : ℤ) + 1) * m / n := by
    intro x
    simp only [D, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    · intro h
      exact ⟨x.val, ⟨ZMod.val_lt x, h⟩, ZMod.natCast_zmod_val x⟩
  refine ⟨D, fun v => ?_, ?_⟩
  · rw [hits_eq n r hn]
    set a : ℤ := (v.val : ℤ) - r
    have hm : ∀ i : ℕ, v - (r : ZMod n) + (i : ZMod n) ∈ D ↔
        (a + i) * m / n < (a + i + 1) * m / n := by
      intro i
      rw [hmemD]
      have e : v - (r : ZMod n) + (i : ZMod n) = (((a + i : ℤ)) : ZMod n) := by
        simp only [a]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [e]
      have hv : (((a + i : ℤ) : ZMod n).val : ℤ) = (a + i) % n := by
        rw [ZMod.val_intCast]
      rw [hv]
      exact (key n m (a + i) hn0).symm
    have : ((range (2 * r + 1)).filter fun i : ℕ => v - (r : ZMod n) + (i : ZMod n) ∈ D) =
        ((range (2 * r + 1)).filter fun i : ℕ => (a + i) * m / n < (a + i + 1) * m / n) := by
      ext i; simp only [mem_filter, hm]
    rw [this]
    have hc := cnt n m hn0 (by exact_mod_cast hmn) (by positivity) a (2 * r + 1)
    have a1 := Int.ediv_mul_le (a * m) hn0.ne'
    have b2 := Int.lt_ediv_add_one_mul_self ((a + (2 * r + 1 : ℕ)) * m) hn0
    have hmk' : (k : ℤ) * n ≤ m * (2 * r + 1) := by exact_mod_cast hmk
    by_contra hlt
    push Not at hlt
    have : ((a + (2 * r + 1 : ℕ)) * m / n - a * m / n) + 1 ≤ k := by
      have := hc ▸ (show ((((range (2 * r + 1)).filter fun i : ℕ =>
        (a + i) * m / n < (a + i + 1) * m / n).card : ℕ) : ℤ) + 1 ≤ k by exact_mod_cast hlt)
      exact this
    push_cast at b2 this
    nlinarith
  · rw [card_image_of_injOn]
    · have hc := cnt n m hn0 (by exact_mod_cast hmn) (by positivity) 0 n
      simp only [zero_add] at hc
      have g1 : (n : ℤ) * m / n = m := by rw [Int.mul_comm, Int.mul_ediv_cancel _ hn0.ne']
      rw [g1] at hc
      simp at hc
      exact_mod_cast hc
    · intro a ha b hb hab
      rw [Finset.mem_coe, mem_filter, mem_range] at ha hb
      have := (ZMod.natCast_eq_natCast_iff' a b n).1 hab
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this

theorem main :
    ∀ n r k : ℕ, 2 * r + 1 ≤ n →
      (k ≤ 2 * r + 1 → tupleNumber (cyclePower n r) k = (k * n + 2 * r) / (2 * r + 1)) ∧
      (2 * r + 1 < k → ∀ D : Finset (ZMod n), ¬ IsTupleDominating (cyclePower n r) k D) := by
  intro n r k hn
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hk => ?_, fun hk D hD => ?_⟩
  · obtain ⟨D, hD, hc⟩ := upper n r k hn hk
    unfold tupleNumber
    apply le_antisymm (Nat.sInf_le (show (k * n + 2 * r) / (2 * r + 1) ∈
      {c | ∃ D : Finset (ZMod n), IsTupleDominating (cyclePower n r) k D ∧ D.card = c} from ⟨D, hD, hc⟩))
    apply le_csInf (show Set.Nonempty
      {c | ∃ D : Finset (ZMod n), IsTupleDominating (cyclePower n r) k D ∧ D.card = c} from
      ⟨(k * n + 2 * r) / (2 * r + 1), D, hD, hc⟩)
    rintro c ⟨E, hE, rfl⟩
    have := lower n r k hn E hE
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    rw [Nat.mul_comm (#E)] at this
    omega
  · have := hD 0
    rw [hits_eq n r hn] at this
    have := (card_filter_le (range (2 * r + 1)) _).trans_lt' (lt_of_lt_of_le hk this)
    simp at this

end WF

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_09396_c2.main := WF.main
