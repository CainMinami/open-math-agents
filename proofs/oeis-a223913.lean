import OMAStatements.S_oeis_a223913

-- Based on the transfer table and proof by @ivillar and @amtamaddon.
namespace A223913
open OMA.S_oeis_a223913
open Classical

abbrev Row := Fin 3 → Fin 3
abbrev T := Fin 3 × Fin 3 × Fin 3

def toRow (t : T) : Row := ![t.1, t.2.1, t.2.2]
def ofRow (r : Row) : T := (r 0, r 1, r 2)

theorem toRow_ofRow (r : Row) : toRow (ofRow r) = r := by
  funext i
  fin_cases i <;> rfl

def rowEquiv : Row ≃ T where
  toFun := ofRow
  invFun := toRow
  left_inv := toRow_ofRow
  right_inv := fun _ => rfl

def lineB (t : T) : Bool := !(decide (t.2.1 < t.1) && decide (t.2.1 < t.2.2))

def okB (b : Bool) (v w : T) : Bool :=
  lineB w && (decide (v.1 ≤ w.1) && (decide (v.2.1 ≤ w.2.1) && (decide (v.2.2 ≤ w.2.2) &&
    !(b && decide (v.2.1 < w.1)))))

def flagB (v w : T) : Bool := decide (w.2.1 < v.2.2)

def allT : List T :=
  [(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (0, 2, 0), (1, 2, 0), (2, 2, 0),
   (0, 0, 1), (1, 0, 1), (2, 0, 1), (0, 1, 1), (1, 1, 1), (2, 1, 1), (0, 2, 1), (1, 2, 1), (2, 2, 1),
   (0, 0, 2), (1, 0, 2), (2, 0, 2), (0, 1, 2), (1, 1, 2), (2, 1, 2), (0, 2, 2), (1, 2, 2), (2, 2, 2)]

def cntT : ℕ → Bool → T → ℕ
  | 0, _, _ => 1
  | n + 1, b, v => (allT.map (fun w => if okB b v w then cntT n (flagB v w) w else 0)).sum

theorem sumT (g : T → ℕ) : ∑ t : T, g t = (allT.map g).sum := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, allT, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

instance lineDec : DecidablePred LineOK := fun u => by
  unfold LineOK
  infer_instance

theorem lineT : ∀ t : T, LineOK (toRow t) ↔ lineB t = true := by
  decide

theorem lineOK_iff (w : Row) : LineOK w ↔ lineB (ofRow w) = true := by
  have h := lineT (ofRow w)
  rw [toRow_ofRow] at h
  exact h

theorem blockOK_iff (v w : Row) : BlockOK v w ↔ v 0 ≤ w 0 ∧ v 1 ≤ w 1 ∧ v 2 ≤ w 2 := by
  unfold BlockOK
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

theorem okB_iff (u v w : Row) :
    okB (decide (v 1 < u 2)) (ofRow v) (ofRow w) = true ↔ LineOK w ∧ BlockOK v w ∧ TriOK u v w := by
  rw [lineOK_iff, blockOK_iff]
  unfold okB TriOK
  simp only [ofRow, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ⟨of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4⟩, ?_⟩
    rintro ⟨h6, h7⟩
    rcases h5 with h5 | h5
    · exact h5 h6
    · exact (of_decide_eq_false h5) h7
  · rintro ⟨h1, ⟨h2, h3, h4⟩, h5⟩
    refine ⟨h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4, ?_⟩
    by_cases h6 : v 1 < u 2
    · right
      exact decide_eq_false (fun h7 => h5 ⟨h6, h7⟩)
    · left
      exact h6

/-- Prepending a row. -/
theorem good_cons0 {m : ℕ} (u : Row) (y : Fin m → Row) :
    Good (Fin.cons (α := fun _ => Row) u y) ↔
      LineOK u ∧ (∀ j : Fin m, (j : ℕ) = 0 → BlockOK u (y j)) ∧
        (∀ j l : Fin m, (j : ℕ) = 0 → (l : ℕ) = 1 → TriOK u (y j) (y l)) ∧ Good y := by
  constructor
  · rintro ⟨hl, hb, ht⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hl 0
    · intro j hj
      have h := hb 0 j.succ (by simp [hj])
      simpa using h
    · intro j l hj hl'
      have h := ht 0 j.succ l.succ (by simp [hj]) (by simp [hj, hl'])
      simpa using h
    · intro i
      simpa using hl i.succ
    · intro i j h
      have h' := hb i.succ j.succ (by simp [h])
      simpa using h'
    · intro i j l h1 h2
      have h' := ht i.succ j.succ l.succ (by simp [h1]) (by simp [h2])
      simpa using h'
  · rintro ⟨hu, hb0, ht0, hl, hb, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using hu
      · simpa using hl i'
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro h
      · simp at h
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact hb0 j' (by simpa using h)
      · simp at h
      · simp only [Fin.cons_succ]
        exact hb i' j' (by simpa using h)
    · intro i j l
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        refine Fin.cases ?_ (fun l' => ?_) l <;> intro h1 h2
      · simp at h1
      · simp at h1
      · simp at h2
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact ht0 j' l' (by simpa using h1) (by simp at h1 h2; omega)
      · simp at h1
      · simp at h1
      · simp at h2
      · simp only [Fin.cons_succ]
        exact ht i' j' l' (by simpa using h1) (by simpa using h2)

def zr : Row := fun _ => 0

theorem line_zr : LineOK zr := by
  rw [lineOK_iff]
  rfl

theorem good_cons_z {n : ℕ} (x : Fin n → Row) :
    Good (Fin.cons (α := fun _ => Row) zr x) ↔ Good x := by
  rw [good_cons0]
  constructor
  · intro h
    exact h.2.2.2
  · intro h
    refine ⟨line_zr, ?_, ?_, h⟩
    · intro j _ k
      exact Fin.zero_le _
    · intro j l _ _ hcon
      exact absurd hcon.1 (Fin.not_lt_zero _)

def ext2 (u v : Row) {n : ℕ} (x : Fin n → Row) : Fin (n + 2) → Row :=
  Fin.cons (α := fun _ => Row) u (Fin.cons (α := fun _ => Row) v x)

theorem good_ext2_cons {n : ℕ} (u v w : Row) (x : Fin n → Row) :
    Good (ext2 u v (Fin.cons (α := fun _ => Row) w x)) ↔
      LineOK u ∧ BlockOK u v ∧ TriOK u v w ∧ Good (ext2 v w x) := by
  unfold ext2
  rw [good_cons0]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, ?_, h4⟩
    · simpa using h2 0 rfl
    · simpa using h3 0 1 rfl rfl
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, ?_, h4⟩
    · intro j hj
      have e : j = 0 := Fin.ext hj
      subst e
      simpa using h2
    · intro j l hj hl
      have e : j = 0 := Fin.ext hj
      have e' : l = 1 := Fin.ext hl
      subst e e'
      simpa using h3

theorem good_ext2_head {n : ℕ} (v w : Row) (x : Fin n → Row) (h : Good (ext2 v w x)) :
    LineOK w ∧ BlockOK v w := by
  unfold ext2 at h
  rw [good_cons0] at h
  obtain ⟨_, h2, _, h4⟩ := h
  rw [good_cons0] at h4
  refine ⟨h4.1, ?_⟩
  simpa using h2 0 rfl

theorem good_ext2_nil (u v : Row) (x : Fin 0 → Row) (hu : LineOK u) (hv : LineOK v)
    (hb : BlockOK u v) : Good (ext2 u v x) := by
  unfold ext2
  rw [good_cons0, good_cons0]
  refine ⟨hu, ?_, ?_, hv, ?_, ?_, ?_⟩
  · intro j hj
    have e : j = 0 := Fin.ext hj
    subst e
    simpa using hb
  · intro j l hj hl
    exfalso
    have := l.isLt
    omega
  · intro j
    exact j.elim0
  · intro j
    exact j.elim0
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

def consE (n : ℕ) : (Fin (n + 1) → Row) ≃ Row × (Fin n → Row) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons (α := fun _ => Row) p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by simp

theorem card_ext (n : ℕ) : ∀ (u v : Row), LineOK u → LineOK v → BlockOK u v →
    Fintype.card {x : Fin n → Row // Good (ext2 u v x)} =
      cntT n (decide (v 1 < u 2)) (ofRow v) := by
  induction n with
  | zero =>
    intro u v hu hv hb
    rw [cntT, Fintype.card_eq_one_iff]
    refine ⟨⟨fun i => i.elim0, good_ext2_nil u v _ hu hv hb⟩, ?_⟩
    rintro ⟨x, hx⟩
    apply Subtype.ext
    funext i
    exact i.elim0
  | succ n ih =>
    intro u v hu hv hb
    have e : {x : Fin (n + 1) → Row // Good (ext2 u v x)} ≃
        Σ w : Row, {x' : Fin n → Row // Good (ext2 u v (Fin.cons (α := fun _ => Row) w x'))} :=
      ((consE n).subtypeEquiv (q := fun p : Row × (Fin n → Row) =>
          Good (ext2 u v (Fin.cons (α := fun _ => Row) p.1 p.2)))
        (fun x => by
          show Good (ext2 u v x) ↔
            Good (ext2 u v (Fin.cons (α := fun _ => Row) (x 0) (Fin.tail x)))
          rw [Fin.cons_self_tail])).trans
        (Equiv.subtypeProdEquivSigmaSubtype
          (fun (w : Row) (x' : Fin n → Row) =>
            Good (ext2 u v (Fin.cons (α := fun _ => Row) w x'))))
    rw [Fintype.card_congr e, Fintype.card_sigma, cntT, ← sumT, ← Equiv.sum_comp rowEquiv]
    apply Finset.sum_congr rfl
    intro w _
    show _ = if okB (decide (v 1 < u 2)) (ofRow v) (ofRow w) then
      cntT n (flagB (ofRow v) (ofRow w)) (ofRow w) else 0
    by_cases hok : LineOK w ∧ BlockOK v w ∧ TriOK u v w
    · rw [if_pos ((okB_iff u v w).2 hok)]
      have e2 : {x' : Fin n → Row // Good (ext2 u v (Fin.cons (α := fun _ => Row) w x'))} ≃
          {x' : Fin n → Row // Good (ext2 v w x')} :=
        Equiv.subtypeEquivRight (fun x' => by
          rw [good_ext2_cons]
          exact ⟨fun h => h.2.2.2, fun h => ⟨hu, hb, hok.2.2, h⟩⟩)
      rw [Fintype.card_congr e2, ih v w hv hok.1 hok.2.1]
      rfl
    · rw [if_neg (fun h => hok ((okB_iff u v w).1 h))]
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun x' => ?_⟩
      have h := (good_ext2_cons u v w x'.1).1 x'.2
      have h2 := good_ext2_head v w x'.1 h.2.2.2
      exact hok ⟨h2.1, h2.2, h.2.2.1⟩

theorem a_eq (n : ℕ) : a n = cntT n false (0, 0, 0) := by
  unfold a
  have e : {x : Fin n → Fin 3 → Fin 3 // Good x} ≃ {x : Fin n → Row // Good (ext2 zr zr x)} :=
    Equiv.subtypeEquivRight (fun x => by
      unfold ext2
      rw [good_cons_z, good_cons_z])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    card_ext n zr zr line_zr line_zr (fun j => le_refl _)]
  rfl

def code (t : T) : ℕ := t.1.val + 3 * t.2.1.val + 9 * t.2.2.val

def tab : List (List ℕ) :=
  [[22, 136, 372, 565, 490, 230, 46], [13, 53, 101, 101, 52, 11, 0], [6, 14, 16, 9, 2, 0, 0],
   [17, 81, 172, 188, 105, 24, 0], [11, 36, 51, 34, 9, 0, 0], [5, 9, 7, 2, 0, 0, 0],
   [9, 27, 37, 24, 6, 0, 0], [6, 12, 10, 3, 0, 0, 0], [3, 3, 1, 0, 0, 0, 0],
   [13, 43, 77, 80, 45, 11, 0], [], [],
   [11, 36, 49, 33, 9, 0, 0], [7, 15, 12, 4, 0, 0, 0], [3, 3, 1, 0, 0, 0, 0],
   [6, 12, 10, 3, 0, 0, 0], [4, 5, 2, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0],
   [6, 9, 11, 7, 2, 0, 0], [], [],
   [5, 7, 6, 2, 0, 0, 0], [3, 2, 1, 0, 0, 0, 0], [],
   [3, 3, 1, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0],
   [9, 83, 271, 464, 438, 219, 46], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
   [12, 72, 165, 186, 105, 24, 0], [6, 27, 44, 32, 9, 0, 0], [0, 0, 0, 0, 0, 0, 0],
   [9, 27, 37, 24, 6, 0, 0], [6, 12, 10, 3, 0, 0, 0], [3, 3, 1, 0, 0, 0, 0],
   [6, 28, 65, 76, 45, 11, 0], [], [],
   [8, 33, 48, 33, 9, 0, 0], [4, 12, 11, 4, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
   [6, 12, 10, 3, 0, 0, 0], [4, 5, 2, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0],
   [3, 7, 10, 7, 2, 0, 0], [], [],
   [4, 7, 6, 2, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0], [],
   [3, 3, 1, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]

def c (k : ℕ) (b : Bool) (t : T) : ℕ := (tab.getD (cond b 27 0 + code t) []).getD k 0

set_option maxRecDepth 100000 in
theorem star : ∀ b : Bool, ∀ t : T, lineB t = true → ∀ k : Fin 7,
    (allT.map (fun w => if okB b t w then c k (flagB t w) w else 0)).sum =
      c k b t + c (k + 1) b t := by
  decide

set_option maxRecDepth 100000 in
theorem base : ∀ b : Bool, ∀ t : T, lineB t = true → cntT 1 b t = c 0 b t := by
  decide

theorem c7 : ∀ b : Bool, ∀ t : T, c 7 b t = 0 := by
  decide

theorem okB_line (b : Bool) (v w : T) (h : okB b v w = true) : lineB w = true := by
  unfold okB at h
  simp only [Bool.and_eq_true] at h
  exact h.1

open Finset in
theorem closed (n : ℕ) : ∀ (b : Bool) (t : T), lineB t = true →
    cntT (n + 1) b t = ∑ k ∈ range 7, n.choose k * c k b t := by
  induction n with
  | zero =>
    intro b t ht
    rw [base b t ht]
    simp [sum_range_succ]
  | succ n ih =>
    intro b t ht
    rw [cntT, ← sumT]
    trans ∑ w : T, ∑ k ∈ range 7, n.choose k *
      (if okB b t w then c k (flagB t w) w else 0)
    · apply sum_congr rfl
      intro w _
      by_cases h : okB b t w = true
      · simp only [if_pos h, ih _ _ (okB_line b t w h)]
      · simp [h]
    rw [sum_comm]
    trans ∑ k ∈ range 7, n.choose k * (c k b t + c (k+1) b t)
    · apply sum_congr rfl
      intro k hk
      rw [← mul_sum, sumT, show (allT.map (fun w => if okB b t w then
        c k (flagB t w) w else 0)).sum = _ from star b t ht ⟨k, mem_range.mp hk⟩]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose_succ_succ',
      Nat.choose_zero_right]
    have hz : c (6+1) b t = 0 := c7 b t
    rw [hz]
    ring

theorem a_succ (n : ℕ) : a (n + 1) = 22 + n.choose 1 * 136 + n.choose 2 * 372
    + n.choose 3 * 565 + n.choose 4 * 490 + n.choose 5 * 230 + n.choose 6 * 46 := by
  rw [a_eq, closed n false (0, 0, 0) rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right, one_mul]
  rfl

end A223913

namespace A223913
open OMA.S_oeis_a223913

private def binomialPolynomial (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => binomialPolynomial x k * (x-k)/(k+1)

private theorem choose_as_polynomial (n k : ℕ) :
    (n.choose k : ℚ) = binomialPolynomial n k := by
  induction k with
  | zero => simp [binomialPolynomial]
  | succ k ih =>
    rw [binomialPolynomial, ← ih]
    apply (eq_div_iff (by positivity)).mpr
    by_cases h : k ≤ n
    · have eq := congrArg (fun z : ℕ => (z : ℚ)) (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using eq
    · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
        Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

end A223913

open OMA.S_oeis_a223913 A223913 PowerSeries in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223913.main := by
  have hp : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (23 / 360) * (n : ℚ) ^ 6 + (23 / 40) * (n : ℚ) ^ 5
      + (205 / 72) * (n : ℚ) ^ 4 + (143 / 24) * (n : ℚ) ^ 3 + (364 / 45) * (n : ℚ) ^ 2
      + (82 / 15) * (n : ℚ) - 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [a_succ]
    push_cast
    simp only [choose_as_polynomial]
    norm_num [binomialPolynomial]
    ring
  refine ⟨?_,?_,hp⟩
  · intro n hn
    obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
    qify
    simp (disch := omega) [hp]
    ring
  · unfold G
    rw [eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|_|_|_|_|_|k) <;>
      simp (disch := omega) [←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc,hp] <;>
      norm_num <;> ring


