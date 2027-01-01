import OMAStatements.S_oeis_a254704
import Mathlib

open OMA.S_oeis_a254704 PowerSeries
open Finset hiding mk

def pc (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (Nat.mod (Nat.shiftRight b k) 2) (pc b k)

def cn (b i : ℕ) : ℕ := pc (Nat.shiftRight b i) 5

theorem ct (b i) : cn b i = ∑ t ∈ range 5, (b.testBit (i + t)).toNat := by
  have h : ∀ k, pc (b >>> i) k = ∑ t ∈ range k, (b.testBit (i + t)).toNat := fun k => by
    induction k with
    | zero => rfl
    | succ k h =>
      rw [sum_range_succ, ← h, ← Nat.testBit_shiftRight, Nat.toNat_testBit, ← Nat.shiftRight_eq_div_pow]
      exact Nat.add_comm _ _
  exact h _

def mk2 (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bif f k then Nat.lor (2 ^ k) (mk2 f k) else mk2 f k

theorem mb (f i) : ∀ k, (mk2 f k).testBit i = (decide (i < k) && f i)
  | 0 => by simp [mk2]
  | k + 1 => by
    have := mb f i k
    rw [mk2]
    cases h : f k
    · simp [this]
      grind
    · change (2 ^ k ||| mk2 f k).testBit i = _
      rw [Nat.testBit_or, Nat.testBit_two_pow, this]
      grind

def lo (b : ℕ) : ℕ := mk2 (fun i => decide (True)) 6

def hi (b : ℕ) : ℕ := mk2 (fun i => decide (cn b i = 2)) 6

abbrev T (b c : ℕ) : Prop := b &&& c = b ∧ lo b &&& hi c = 0

theorem tl {b c} : T b c ↔ (∀ i, b.testBit i → c.testBit i) ∧ ∀ i < 6, ¬(True ∧ cn c i = 2) := by
  refine and_congr ⟨fun h i j => ?_, fun h => Nat.eq_of_testBit_eq fun i => ?_⟩ ⟨fun h i j => ?_, fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  · have := congrArg (·.testBit i) h
    simp at this
    grind
  · have := h i
    simp
    grind
  · have := congrArg (·.testBit i) h
    simp only [lo, hi, Nat.testBit_and, mb, j, Nat.zero_testBit] at this
    simpa using this
  · simp only [lo, hi, Nat.testBit_and, mb, Nat.zero_testBit]
    have := h i
    grind

theorem tt {b c} (h : T b c) : T c c := by
  rw [tl] at *
  grind

def F (M : ℕ) : ℕ → ℕ → ℕ
  | 0, b => if T b 1023 then 1 else 0
  | k + 1, b => ∑ c ∈ range M with T b c, F M k c

def lv {n} (x : Fin 10 → Fin (n + 1)) (v : ℕ) : ℕ := Nat.ofBits fun i => decide ((x i).val ≤ v)

theorem lt {n} (x : Fin 10 → Fin (n + 1)) (v i) : (lv x v).testBit i = if h : i < 10 then decide ((x ⟨i, h⟩).val ≤ v) else false := by
  split_ifs with h
  · exact Nat.testBit_ofBits_lt _ _ h
  · exact Nat.testBit_ofBits_ge _ _ (not_lt.1 h)

def S (n b : ℕ) : Finset (Fin 10 → Fin (n + 1)) := {x | T b (lv x 0) ∧ ∀ v < n, T (lv x v) (lv x (v + 1))}

theorem P {M} (o : M = 1024) : ∀ n b, F M n b = #(S n b)
  | 0, b => by
    have h (x : Fin 10 → Fin 1) : lv x 0 = 1023 := by
      rw [Subsingleton.elim x 0]
      decide +kernel
    simp only [F, S, h, Nat.not_lt_zero, false_imp_iff, implies_true, and_true, filter_const]
    split_ifs <;> simp
  | n + 1, b => by
    rw [F, sum_congr rfl fun c h => P o n c, ← card_sigma]
    symm
    have k (x : Fin 10 → Fin (n + 2)) v : lv (fun i => (⟨x i - 1, by lia⟩ : Fin (n + 1))) v = lv x (v + 1) := by
      unfold lv
      congr
      ext i
      simp
    have e {c} {y : Fin 10 → Fin (n + 1)} (h : c < M) : lv (n := n + 1) (fun i => if c.testBit i then 0 else (y i).succ) 0 = c := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [lt]
      by_cases j : i < 10
      · rw [dif_pos j]
        split_ifs <;> simp [*]
      · rw [dif_neg j]
        exact (Nat.testBit_lt_two_pow ((h.trans_eq o).trans_le (show 2 ^ 10 ≤ 2 ^ i from Nat.pow_le_pow_right two_pos (not_lt.1 j)))).symm
    have z {c} {y : Fin 10 → Fin (n + 1)} (h : T c (lv y 0)) (i : Fin 10) (j : c.testBit i) : y i = 0 := by
      have := (tl.1 h).1 i j
      simpa [lt] using this
    have f {c} {y : Fin 10 → Fin (n + 1)} (h : T c (lv y 0)) v : lv (n := n + 1) (fun i => if c.testBit i then 0 else (y i).succ) (v + 1) = lv y v := by
      unfold lv
      congr
      ext i
      have := z h i
      grind
    refine card_nbij' (fun x => ⟨lv x 0, fun i => ⟨x i - 1, by lia⟩⟩) (fun p i => if p.1.testBit i then 0 else (p.2 i).succ) (fun x h => ?_) (fun p h => ?_) (fun x h => ?_) fun p h => ?_
    · simp only [S, coe_sigma, coe_filter, Set.mem_setOf_eq, mem_univ, true_and, Set.mem_sigma_iff, mem_range, k] at h ⊢
      exact ⟨⟨(Nat.ofBits_lt_two_pow _).trans_eq o.symm, h.1⟩, h.2 0 (by lia), fun v i => h.2 _ (by lia)⟩
    · obtain ⟨c, y⟩ := p
      simp only [S, coe_sigma, coe_filter, Set.mem_setOf_eq, mem_univ, true_and, Set.mem_sigma_iff, mem_range] at h ⊢
      rw [e h.1.1]
      refine ⟨h.1.2, fun v i => ?_⟩
      rw [f h.2.1]
      obtain _ | v := v
      · rw [e h.1.1]
        exact h.2.1
      · rw [f h.2.1]
        exact h.2.2 v (by lia)
    · ext i
      simp [lt]
      grind
    · obtain ⟨c, y⟩ := p
      simp only [S, coe_sigma, coe_filter, Set.mem_setOf_eq, mem_univ, true_and, Set.mem_sigma_iff, mem_range] at h
      simp only [e h.1.1]
      congr
      ext i
      have := z h.2.1 i
      grind

theorem R {n w} (y : Fin w → ℕ) (h : ∀ t, y t ≤ n) (k : 2 < w) : (∃ S ∈ (univ : Finset (Fin w)).powersetCard 2, ∃ v < n + 1, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧ (∀ t ∉ S, v ≤ y t) ∧ ∃ t ∉ S, y t = v) ↔ ∀ v < n, #{t | y t ≤ v} ≠ 2 := by
  constructor
  · rintro ⟨S, l, v, _⟩ u _ _
    simp at l
    obtain _ | _ := lt_or_ge u v
    · have := eq_of_subset_of_card_le (s := {t | y t ≤ u}) (t := S) (by intro; grind) (by lia)
      grind
    · have := eq_of_subset_of_card_le (s := S) (t := {t | y t ≤ u}) (by intro; grind) (by lia)
      grind
  · intro l
    obtain ⟨v, f, m, o⟩ : ∃ v ≤ n, 2 < #{t | y t ≤ v} ∧ #{t | y t < v} < 2 := by
      by_contra! z
      have q (v) : v ≤ n → #{t | y t < v} < 2 := by
        induction v with
        | zero => simp
        | succ => grind
      have := z n le_rfl (by simp [h, k])
      have := q n le_rfl
      lia
    obtain ⟨S, p, q, r⟩ := exists_subsuperset_card_eq (s := {t | y t < v}) (t := {t | y t ≤ v}) (by intro; grind) o.le m.le
    obtain ⟨c, _, _⟩ := exists_mem_notMem_of_card_lt_card (o.trans_eq r.symm)
    obtain ⟨d, _, _⟩ := exists_mem_notMem_of_card_lt_card (r.trans_lt m)
    exact ⟨S, by simp [r], v, by grind⟩

theorem cv {n} (x : Fin 10 → Fin (n + 1)) {i} (h : i < 6) (v) : cn (lv x v) i = #{t : Fin 5 | OMA.S_oeis_a254704.get x (i + t) ≤ v} := by
  have k (t : Fin 5) : OMA.S_oeis_a254704.get x (i + t) = x ⟨i + t, by lia⟩ := dif_pos _
  rw [ct, sum_range, card_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [lt, dif_pos (by lia), k]
  split_ifs <;> simp [*]

theorem A (n) : a n = F 1024 n 0 := by
  rw [P rfl, a, S]
  congr 2
  ext x
  have u v i : (lv x v).testBit i → (lv x (v + 1)).testBit i := by
    rw [lt, lt]
    grind
  have o i (h : i < 6) : cn (lv x n) i = 5 := by
    rw [cv x h, filter_true_of_mem fun t _ => by
      rw [OMA.S_oeis_a254704.get]
      grind]
    simp
  have r i (h : i < 6) := Iff.trans (c := ∀ v < n, cn (lv x v) i ≠ 2) (R (n := n) (fun t : Fin 5 => OMA.S_oeis_a254704.get x (i + t)) (fun t => by
    dsimp only [OMA.S_oeis_a254704.get]
    grind) (by simp)) (by simp only [cv x h])
  simp only [good, decide_eq_true_eq, mem_filter, mem_univ, true_and, tl]
  constructor
  · intro h
    refine ⟨⟨by simp, fun i j => ?_⟩, fun v k => ⟨u v, fun i j => ?_⟩⟩
    · have := (r i j).1 (h i j) 0
      have := o i j
      grind
    · have := (r i j).1 (h i j) (v + 1)
      have := o i j
      grind
  · intro h i j
    refine (r i j).2 fun v k => ?_
    have := h.1.2 i j
    obtain _ | v := v
    · grind
    · have := (h.2 v (by lia)).2 i j
      grind

def ad : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: ad p q

def fo (b : ℕ) (t : List (ℕ × ℕ × List ℕ)) : List ℕ := t.foldr (fun e r => bif Nat.beq (Nat.land b e.1) b then bif Nat.beq (Nat.land (lo b) e.2.1) 0 then ad e.2.2 r else r else r) []

def pe (b : ℕ) (t : List (ℕ × ℕ × List ℕ)) : List ℕ := (if T b 1023 then 1 else 0) :: fo b t

def tb : ℕ → List (ℕ × ℕ × List ℕ)
  | 0 => []
  | k + 1 => if lo (1023 - k) &&& hi (1023 - k) = 0 then (1023 - k, hi (1023 - k), pe (1023 - k) (tb k)) :: tb k else tb k

def ev : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: p, n => a + ∑ m ∈ range n, ev p m

theorem ea : ∀ p q n, ev (ad p q) n = ev p n + ev q n
  | [], q, n => by simp [ad, ev]
  | a :: p, [], n => by simp [ad, ev]
  | a :: p, b :: q, n => by
    simp only [ad, ev, ea p q, sum_add_distrib]
    ring

theorem pk {k} (h : k < 1024) (i : ∀ b n, ev (fo b (tb k)) n = ∑ c ∈ Ico (1024 - k) 1024 with T b c, F 1024 n c) (j : lo (1023 - k) &&& hi (1023 - k) = 0) (n) : ev (pe (1023 - k) (tb k)) n = F 1024 n (1023 - k) := by
  simp only [pe, ev, i]
  induction n with
  | zero => simp [F]
  | succ n g =>
    rw [sum_range_succ, ← add_assoc, g, F, show (range 1024).filter (T (1023 - k)) = insert (1023 - k) ((Ico (1024 - k) 1024).filter (T (1023 - k))) by
      ext d
      simp only [mem_filter, mem_insert, mem_range, mem_Ico]
      constructor
      · intro ⟨p, q⟩
        have := q.1 ▸ Nat.and_le_right (n := 1023 - k) (m := d)
        grind
      · rintro (rfl | p)
        · exact ⟨by lia, Nat.and_self _, j⟩
        · grind, sum_insert (by simp; lia)]

theorem fe : ∀ k ≤ 1024, ∀ b n, ev (fo b (tb k)) n = ∑ c ∈ Ico (1024 - k) 1024 with T b c, F 1024 n c
  | 0, _, b, n => by simp [tb, fo, ev]
  | k + 1, h, b, n => by
    have i := fe k (by lia)
    rw [show Ico (1024 - (k + 1)) 1024 = insert (1023 - k) (Ico (1024 - k) 1024) by ext; simp; lia, filter_insert, tb]
    split_ifs with j l l
    · rw [sum_insert (by simp; lia), ← pk (by lia) i j, ← i, ← ea]
      congr 1
      have x : Nat.beq (Nat.land b (1023 - k)) b = true := Nat.beq_eq ▸ l.1
      have y : Nat.beq (Nat.land (lo b) (hi (1023 - k))) 0 = true := Nat.beq_eq ▸ l.2
      simp only [fo, List.foldr, x, y, cond_true]
    · rw [← i]
      congr 1
      have x : ¬(Nat.beq (Nat.land b (1023 - k)) b = true ∧ Nat.beq (Nat.land (lo b) (hi (1023 - k))) 0 = true) := by
        rw [Nat.beq_eq, Nat.beq_eq]
        exact l
      simp only [fo, List.foldr]
      grind
    · exact (j (tt l).2).elim
    · exact i b n

noncomputable def pl : List ℕ → ℚ⟦X⟧
  | [] => 0
  | a :: p => PowerSeries.C (a : ℚ) * (1 - X) ^ p.length + X * pl p

theorem gf : ∀ p, (mk fun n => (ev p n : ℚ)) * (1 - X) ^ p.length = pl p
  | [] => by
    ext
    simp [ev, pl]
  | a :: p => by
    have h : (mk fun n => (ev (a :: p) n : ℚ)) * (1 - X) = PowerSeries.C (a : ℚ) + X * mk fun n => (ev p n : ℚ) := by
      ext (_ | n) <;> simp [ev, mul_sub, coeff_succ_mul_X, sum_range_succ, coeff_C, -map_natCast]
    rw [List.length_cons, pow_succ', ← mul_assoc, h, pl, ← gf p]
    ring

theorem he : pe 0 (tb 1023) = [1, 211, 4119, 24213, 61080, 75480, 45216, 10512] := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a254704.main := by
  have f n : a n = ev [1, 211, 4119, 24213, 61080, 75480, 45216, 10512] n := by rw [A, ← he, ← pk (k := 1023) (by simp) (fe _ (by simp)) (by decide +kernel)]
  have g := gf [1, 211, 4119, 24213, 61080, 75480, 45216, 10512]
  have h : (mk fun n => if n < 1 then 0 else (a n : ℚ)) = (mk fun n => (ev [1, 211, 4119, 24213, 61080, 75480, 45216, 10512] n : ℚ)) - ((1 : ℕ) : ℚ⟦X⟧) := by
    ext (_ | n) <;> simp [f, ev]
  refine (and_iff_left_of_imp fun q n h => ?_).2 ?_
  · ring_nf at q
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := congrArg (coeff (m + 9)) q
    simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_succ_mul_X, coeff_X_pow, coeff_X, coeff_one, ← map_ofNat PowerSeries.C] at this ⊢
    linarith
  · rw [h, sub_mul]
    simp only [pl, map_natCast] at g
    simp at g
    linear_combination (1 - X) ^ 0 * g
