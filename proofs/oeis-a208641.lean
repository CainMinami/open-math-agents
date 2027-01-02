import OMAStatements.S_oeis_a208641

/-!
Proof of Barker's conjectures for OEIS A208641, by a transfer computation over the columns.

A column is a number below 64 (bit `i` is row `i`), and 64 means "no column". `g m p c` counts the
ways to continue the columns `p, c` by `m` more columns. The kernel computes `g 0 .. g 9` on all
pairs and checks there the recurrence of the polynomial x^3 (x - 1)^5 (x - 2); linearity carries it
to all `m`.
-/

namespace OMA.A208641

open OMA.S_oeis_a208641 Finset PowerSeries

/-- Rows of `c` equal to the left neighbour in column `p`. -/
def l (p c : ℕ) : ℕ := bif Nat.ble 64 p then 0 else p ^^^ c ^^^ 63

/-- Rows of `c` equal to the neighbour one row up in column `q`. -/
def r (c q : ℕ) : ℕ := bif Nat.ble 64 q then 0 else (q <<< 1 ^^^ c ^^^ 63) &&& 62

/-- Column `c` is allowed between `p` and `q`. -/
def T (p c q : ℕ) : Bool := Nat.beq (l p c &&& r c c ||| (l p c ||| r c c) &&& r c q) 0

def Lp (p c i : ℕ) : Prop := p < 64 ∧ p.testBit i = c.testBit i

def Rp (c q i : ℕ) : Prop := q < 64 ∧ 0 < i ∧ q.testBit (i - 1) = c.testBit i

lemma T_iff (p c q : ℕ) : T p c q = true ↔
    ∀ i < 6, ¬ (Lp p c i ∧ Rp c c i) ∧ ¬ (Lp p c i ∧ Rp c q i) ∧ ¬ (Rp c c i ∧ Rp c q i) := by
  have b (x : ℕ) : Nat.ble 64 x = !decide (x < 64) := by
    rw [Bool.eq_iff_iff]
    simp
  have e : T p c q = true ↔
      ∀ i, (l p c &&& r c c ||| (l p c ||| r c c) &&& r c q).testBit i = false := by
    rw [T, Nat.beq_eq]
    exact ⟨fun h i => by rw [h, Nat.zero_testBit],
      fun h => Nat.eq_of_testBit_eq fun i => by rw [h, Nat.zero_testBit]⟩
  rw [e]
  refine forall_congr' fun i => ?_
  by_cases hi : i < 6
  · have h3 : Nat.testBit 63 i = true := by interval_cases i <;> rfl
    have h2 : Nat.testBit 62 i = decide (0 < i) := by interval_cases i <;> rfl
    have L : (l p c).testBit i = true ↔ Lp p c i := by
      rw [l, b, Lp]
      by_cases h : p < 64 <;> simp [h, h3] <;> cases p.testBit i <;> cases c.testBit i <;> simp
    have R c q : (r c q).testBit i = true ↔ Rp c q i := by
      rw [r, b, Rp]
      obtain rfl | h0 := i.eq_zero_or_pos
      · by_cases h : q < 64 <;> simp [h]
      · by_cases h : q < 64 <;> simp [h, h0, h2, h3, Nat.one_le_iff_ne_zero, h0.ne'] <;>
          cases q.testBit (i - 1) <;> cases c.testBit i <;> simp
    rw [← Bool.not_eq_true]
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, L, R, hi, true_imp_iff]
    tauto
  · have h2 : Nat.testBit 62 i = false :=
      Nat.testBit_lt_two_pow ((by norm_num : 62 < 2 ^ 6).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    have n c q : (r c q).testBit i = false := by
      unfold r
      cases Nat.ble 64 q <;> simp [h2]
    simp [n, hi]

/-- Columns of an array; row `i` of column `c` is `e c i`. -/
abbrev Y (n : ℕ) := Fin n → Fin 64

def e : Fin 64 ≃ (Fin 6 → Fin 2) := (finFunctionFinEquiv (m := 2) (n := 6)).symm

lemma xb (c d : Fin 64) (i k : Fin 6) : e c i = e d k ↔ c.val.testBit i = d.val.testBit k := by
  have v (c i) : (e c i).val = c.val / 2 ^ i.val % 2 := rfl
  rw [Fin.ext_iff, v, v, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_decide]
  omega

/-- The columns with `p` put in front and 64 behind. -/
def S (p : ℕ) {n : ℕ} (y : Y n) : ℕ → ℕ
  | 0 => p
  | j + 1 => if h : j < n then y ⟨j, h⟩ else 64

abbrev Good (p : ℕ) {n : ℕ} (y : Y n) : Prop :=
  ∀ j < n, T (S p y j) (S p y (j + 1)) (S p y (j + 2)) = true

lemma few {n : ℕ} (y : Y n) : fewEqual (fun i j => e (y j) i) ↔ Good 64 y := by
  unfold fewEqual Good
  rw [forall_comm, Fin.forall_iff]
  refine forall₂_congr fun j hj => ?_
  rw [T_iff, Fin.forall_iff]
  refine forall₂_congr fun i hi => ?_
  have s (k) (hk : k < n) : S 64 y (k + 1) = y ⟨k, hk⟩ := dif_pos hk
  have up (c d : Fin 64) : (∃ i' : Fin 6, i'.val + 1 = i ∧ e d i' = e c ⟨i, hi⟩) ↔ Rp c d i := by
    constructor
    · rintro ⟨i', rfl, h⟩
      exact ⟨d.2, i'.val.succ_pos, (xb ..).1 h⟩
    · rintro ⟨-, h0, h⟩
      exact ⟨⟨i - 1, by omega⟩, Nat.sub_add_cancel h0, (xb ..).2 h⟩
  have hL : eqLeft (fun i j => e (y j) i) ⟨i, hi⟩ ⟨j, hj⟩ ↔ Lp (S 64 y j) (S 64 y (j + 1)) i := by
    rw [s j hj]
    cases j with
    | zero => simp [eqLeft, S, Lp]
    | succ k =>
      rw [s k (by omega)]
      constructor
      · rintro ⟨⟨k', h⟩, h1, h2⟩
        obtain rfl : k' = k := by simpa using h1
        exact ⟨Fin.is_lt _, (xb ..).1 h2⟩
      · exact fun h => ⟨⟨k, by omega⟩, rfl, (xb ..).2 h.2⟩
  have hU : eqUp (fun i j => e (y j) i) ⟨i, hi⟩ ⟨j, hj⟩ ↔ Rp (S 64 y (j + 1)) (S 64 y (j + 1)) i := by
    rw [s j hj]
    exact up _ _
  have hR : eqRightUp (fun i j => e (y j) i) ⟨i, hi⟩ ⟨j, hj⟩ ↔
      Rp (S 64 y (j + 1)) (S 64 y (j + 2)) i := by
    rw [s j hj]
    by_cases h : j + 1 < n
    · rw [s _ h, ← up]
      constructor
      · rintro ⟨i', ⟨j', _⟩, h1, rfl, h3⟩
        exact ⟨i', h1, h3⟩
      · exact fun ⟨i', h1, h3⟩ => ⟨i', ⟨_, h⟩, h1, rfl, h3⟩
    · rw [show S 64 y (j + 2) = 64 from dif_neg h]
      exact iff_of_false (fun ⟨_, j', _, h', _⟩ => h (h' ▸ j'.2)) fun h => lt_irrefl _ h.1
  rw [hL, hU, hR]

lemma ord {m : ℕ} (y : Y (m + 1)) : newInOrder (fun i j => e (y j) i) ↔ (y 0).val % 2 = 0 := by
  have v : e (y 0) 0 = 0 ↔ (y 0).val % 2 = 0 := by
    rw [Fin.ext_iff]
    change (y 0).val / 2 ^ 0 % 2 = 0 ↔ _
    simp
  rw [← v]
  constructor
  · intro h
    by_contra c
    obtain ⟨i', j', h', -⟩ := h 0 0 (Fin.eq_one_of_ne_zero _ c)
    simp at h'
  · intro h i j hij
    refine ⟨0, 0, ?_, h⟩
    by_contra c
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by
      have h := not_or.1 c
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_zero]
      by_contra k
      by_cases h0 : i.val = 0
      · exact h.2 ⟨Fin.ext h0.symm, Nat.pos_of_ne_zero fun h1 => k ⟨h0, h1⟩⟩
      · exact h.1 (Nat.pos_of_ne_zero h0)
    exact absurd (h.symm.trans hij) (by decide)

lemma S_cons (p : ℕ) {m : ℕ} (c : Fin 64) (y : Y m) :
    ∀ j, S p (Fin.cons c y : Y (m + 1)) (j + 1) = S c y j
  | 0 => rfl
  | j + 1 => by
    by_cases h : j < m <;> simp [S, h] <;> rfl

lemma Good_cons (p : ℕ) {m : ℕ} (c : Fin 64) (y : Y m) :
    Good p (Fin.cons c y : Y (m + 1)) ↔ T p c (S c y 1) = true ∧ Good c y := by
  simp only [Good, Nat.forall_lt_succ_left, S_cons]
  rfl

/-! The kernel program. -/

/-- The columns after `p, c`. -/
def N (p c : ℕ) : List ℕ :=
  (List.range (bif Nat.beq (l p c &&& r c c) 0 then 64 else 0)).filter (T p c)

def g : ℕ → ℕ → ℕ → ℕ
  | 0, p, c => bif T p c 64 then 1 else 0
  | m + 1, p, c => ((N p c).map (g m c)).sum

def H (m : ℕ) : ℕ := (((List.range 64).filter fun c => Nat.beq (c % 2) 0).map (g m 64)).sum

abbrev Q (f : ℕ → ℕ) : Prop := f 9 + 20 * f 7 + 25 * f 5 + 2 * f 3 = 7 * f 8 + 30 * f 6 + 11 * f 4

lemma ck : (∀ p < 65, ∀ c < 64, Q fun k => g k p c) ∧
    (List.range 9).map H = [32, 233, 851, 2331, 5572, 12404, 26508, 55260, 113427] := by
  decide +kernel

lemma sm (t : ℕ → Bool) (f : ℕ → ℕ) : ∀ n,
    (((List.range n).filter t).map f).sum = ∑ q : Fin n, if t q then f q else 0
  | 0 => by simp
  | n + 1 => by cases h : t n <;> simp [List.range_succ, sm t f n, Fin.sum_univ_castSucc, h]

lemma cc {m : ℕ} (P : Y (m + 1) → Prop) [DecidablePred P] :
    #{y | P y} = ∑ q, #{y | P (Fin.cons q y : Y (m + 1))} := by
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ => Fin 64).sum_comp, Fintype.sum_prod_type]
  rfl

lemma gG : ∀ (m p : ℕ) (c : Fin 64), #{y : Y m | Good p (Fin.cons c y : Y (m + 1))} = g m p c
  | 0, p, c => by
    simp only [Good_cons]
    cases h : T p c 64 <;> simp [S, g, h, Good]
  | m + 1, p, c => by
    have hN : ((N p c).map (g m c)).sum = ∑ q : Fin 64, if T p c q then g m c q else 0 := by
      cases h : Nat.beq (l p c &&& r c c) 0
      · have n q : T p c q = false := Bool.eq_false_iff.2 fun h' => by
          rw [T, Nat.beq_eq, Nat.or_eq_zero_iff] at h'
          simp [h'.1] at h
        simp [N, h, n]
      · simpa only [N, h, cond_true] using sm (T p c) (g m c) 64
    rw [cc, g, hN]
    refine sum_congr rfl fun q _ => ?_
    have s (y : Y m) : S c (Fin.cons q y : Y (m + 1)) 1 = q := S_cons c q y 0
    simp only [Good_cons p c, s]
    split_ifs with h
    · simpa only [h, true_and] using gG m c q
    · simp [h]

lemma a_H (m : ℕ) : a (m + 1) = H m := by
  have : #{y : Y (m + 1) | (y 0).val % 2 = 0 ∧ Good 64 y} = a (m + 1) :=
    card_equiv ((Equiv.piCongrRight fun _ => e).trans (Equiv.piComm _)) fun y => by
      simp only [mem_filter, mem_univ, true_and]
      exact (and_congr (ord y) (few y)).symm
  rw [← this, cc, H, sm]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : c.val % 2 = 0
  · simpa [h] using gG m 64 c
  · simp [h]

lemma lin (f : ℕ → ℕ → ℕ) : ∀ l : List ℕ, (∀ q ∈ l, Q (f · q)) → Q fun k => (l.map (f k)).sum
  | [], _ => rfl
  | q :: l, h => by
    have h1 := lin f l fun x hx => h x (.tail _ hx)
    have h2 := h q (.head _)
    simp only [Q, List.map_cons, List.sum_cons] at h1 h2 ⊢
    omega

lemma rc : ∀ m, ∀ p < 65, ∀ c < 64, Q fun k => g (m + k) p c
  | 0 => by simpa only [Nat.zero_add] using ck.1
  | m + 1 => fun p _ c hc => by
    have := lin (fun k => g (m + k) c) (N p c) fun q hq => rc m c (by omega) q (by
      have := List.mem_range.1 (List.mem_filter.1 hq).1
      revert this
      cases Nat.beq (l p c &&& r c c) 0 <;> simp)
    simpa only [Q, Nat.add_right_comm m 1, g] using this

lemma ar (m : ℕ) : (a (m + 10) : ℚ) = 7 * a (m + 9) - 20 * a (m + 8) + 30 * a (m + 7) -
    25 * a (m + 6) + 11 * a (m + 5) - 2 * a (m + 4) := by
  have : Q fun k => H (m + k) := lin (fun k => g (m + k) 64) _ fun q hq =>
    rc m 64 (by norm_num) q (List.mem_range.1 (List.mem_filter.1 hq).1)
  simp only [Q, ← a_H, add_assoc, Nat.reduceAdd] at this
  have := congrArg (Nat.cast : ℕ → ℚ) this
  push_cast at this
  linarith

lemma w : a 1 = 32 ∧ a 2 = 233 ∧ a 3 = 851 ∧ a 4 = 2331 ∧ a 5 = 5572 ∧ a 6 = 12404 ∧ a 7 = 26508 ∧
    a 8 = 55260 ∧ a 9 = 113427 := by
  have := (List.map_congr_left fun m _ => a_H m).trans ck.2
  simpa [List.range_succ] using this -- UNSURE: shape of the list after simp

lemma P : ∀ m : ℕ, (a (m + 4) : ℚ) = (792 * (7 * 2 ^ (m + 4) - 10) - 3382 * (m + 4) -
    539 * (m + 4) ^ 2 - 38 * (m + 4) ^ 3 - (m + 4) ^ 4) / 24
  | 0 | 1 | 2 | 3 | 4 | 5 => by norm_num [w]
  | m + 6 => by
    rw [show m + 6 + 4 = m + 10 from rfl, ar, P (m + 5), P (m + 4), P (m + 3), P (m + 2), P (m + 1), P m]
    push_cast
    ring

end OMA.A208641

open OMA.A208641 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a208641.main := by
  refine ⟨(eq_mul_inv_iff_mul_eq (by simp)).2 ?_, fun n hn => ?_⟩
  · set G := S_oeis_a208641.gf with hG
    have e1 : G * ((1 - X) ^ 5 * (1 - 2 * X)) = G - C 7 * (G * X) + C 20 * (G * X * X) -
        C 30 * (G * X * X * X) + C 25 * (G * X * X * X * X) - C 11 * (G * X * X * X * X * X) +
        C 2 * (G * X * X * X * X * X * X) := by
      simp only [map_ofNat]
      ring
    have e2 : (X * (32 + 9 * X - 140 * X ^ 2 + 74 * X ^ 3 + 85 * X ^ 4 - 37 * X ^ 5 - 34 * X ^ 6 +
        4 * X ^ 7 + 8 * X ^ 8) : ℚ⟦X⟧) = X * (C 32 + X * (C 9 + X * (-C 140 + X * (C 74 + X * (C 85 +
        X * (-C 37 + X * (-C 34 + X * (C 4 + X * C 8)))))))) := by
      simp only [map_ofNat]
      ring
    have hc (k) : coeff k G = if k = 0 then 0 else (S_oeis_a208641.a k : ℚ) := coeff_mk ..
    have h0 : constantCoeff G = 0 := by simpa using hc 0
    rw [e1, e2]
    ext n
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    iterate 10 · norm_num [coeff_succ_mul_X, coeff_succ_X_mul, hc, h0, w]
    have := ar n
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_succ_mul_X, coeff_succ_X_mul, coeff_succ_C, hc]
    simp [add_assoc]
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using P m
