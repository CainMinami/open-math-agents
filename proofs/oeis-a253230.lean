import OMAStatements.S_oeis_a253230
import Mathlib

/-! Rows are coded by numbers below `2 ^ 8`.  `f n x L` counts the ways to put `n` more rows below
the row `x`, where the first new row is in the list `L`.  `E 8 b p x` lists the rows that fit below the rows `p, x`
(`b = true`: there is no row above `x`).  The recurrence holds for all states that the kernel can reach at level 8
(one computation), and it goes to all larger levels by linearity. -/

namespace OMA.Helpers_a253230
open OMA.S_oeis_a253230 Finset

/-- Evaluates the argument first, so that the kernel sees equal calls as equal terms. -/
def fo {α : Type} (g : ℕ → α) : ℕ → α
  | 0 => g 0
  | k + 1 => g (k + 1)

lemma fo_eq {α : Type} (g : ℕ → α) (n : ℕ) : fo g n = g n := by cases n <;> rfl

/-- The same for a list of numbers. -/
def foL {α : Type} : (List ℕ → α) → List ℕ → α
  | g, [] => g []
  | g, y :: l => fo (fun y => foL (fun l => g (y :: l)) l) y

lemma foL_eq {α : Type} : ∀ (g : List ℕ → α) (l : List ℕ), foL g l = g l
  | _, [] => rfl
  | g, y :: l => by rw [foL, fo_eq, foL_eq]

abbrev K := Fin (2 ^ 8)

def d (x j : ℕ) : ℕ := x / 2 ^ j % 2

/-! The conditions of the statement at column `j`; for digits, `min a b = (a + b) / 2` and `max a b = (a + b + 1) / 2`. -/

def Q (x y j : ℕ) : Bool :=
  Nat.ble ((d x j + d y (j + 1)) / 2 + (d x (j + 2) + d y (j + 1)) / 2)
    ((d x (j + 1) + d y j) / 2 + (d x (j + 1) + d y (j + 2)) / 2)

def T (p r y j : ℕ) : Bool :=
  Nat.ble ((d p j + d r (j + 1) + 1) / 2 + (d r (j + 1) + d y j + 1) / 2)
    ((d r j + d y (j + 1) + 1) / 2 + (d p (j + 1) + d r j + 1) / 2)

/-- The codes `y` of `m` digits that fit below `p, x`, built digit by digit. -/
def E : ℕ → Bool → ℕ → ℕ → List ℕ
  | 0, _, _, _ => [0]
  | m + 1, b, p, x => (fo (fun p => fo (E m b p) (x / 2)) (p / 2)).flatMap fun z =>
      [2 * z, 2 * z + 1].filter fun y => (Nat.ble m 1 || Q x y 0) && (b || (Nat.ble m 0 || T p x y 0))

def f : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, x, L => (L.map (fo fun y => foL (f n y) (E 8 false x y))).sum

def A (n : ℕ) : ℕ := ∑ x : K, fo (fun x => f n x (E 8 true 0 x)) x

def R (n x : ℕ) (L : List ℕ) : Bool :=
  Nat.beq (f (n + 8) x L + 9 * f (n + 6) x L + 2 * f (n + 4) x L) (5 * f (n + 7) x L + 7 * f (n + 5) x L)

lemma ker : ∀ x : K, fo (fun x => ((E 8 true 0 x).map (fo fun y => foL (fun L => cond (R 0 y L) 0 1) (E 8 false x y))).sum) x = 0 := by
  decide +kernel

lemma ker0 : [1, 2, 3, 4, 5, 6, 7, 8].map A = [6740, 9551, 6231, 8216, 11022, 15363, 22656, 35736] := by
  decide +kernel

open Classical

def G (m : ℕ) (b : Bool) (p x y : ℕ) : Prop := (∀ j < m - 2, Q x y j = true) ∧ (b = true ∨ ∀ j < m - 1, T p x y j = true)

lemma all_succ (k m : ℕ) {P P' : ℕ → Prop} (h : ∀ j, P (j + 1) ↔ P' j) :
    (∀ j < m + 1 - k, P j) ↔ (m + 1 ≤ k ∨ P 0) ∧ ∀ j < m - k, P' j := by
  constructor
  · exact fun H => ⟨or_iff_not_imp_left.2 fun _ => H 0 (by omega), fun j _ => (h j).1 (H (j + 1) (by omega))⟩
  · rintro ⟨a, b⟩ (_ | j) _
    · exact a.resolve_left (by omega)
    · exact (h j).2 (b j (by omega))

lemma G_succ (m : ℕ) (b : Bool) (p x y : ℕ) : G (m + 1) b p x y ↔
    ((Nat.ble m 1 || Q x y 0) && (b || (Nat.ble m 0 || T p x y 0))) = true ∧ G m b (p / 2) (x / 2) (y / 2) := by
  have s (x j : ℕ) : d x (j + 1) = d (x / 2) j := by simp only [d, pow_succ', Nat.div_div_eq_div_mul]
  have q (j : ℕ) : Q x y (j + 1) = true ↔ Q (x / 2) (y / 2) j = true := by simp only [Q, s]
  have t (j : ℕ) : T p x y (j + 1) = true ↔ T (p / 2) (x / 2) (y / 2) j = true := by simp only [T, s]
  rw [G, G, all_succ 2 m q, all_succ 1 m t]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.add_le_add_iff_right, show m + 1 ≤ 2 ↔ m ≤ 1 by omega,
    show m + 1 ≤ 1 ↔ m ≤ 0 by omega]
  tauto

lemma sum2 (F : ℕ → ℕ) (n : ℕ) : ∑ y ∈ range (2 * n), F y = ∑ z ∈ range n, (F (2 * z) + F (2 * z + 1)) := by
  induction n with
  | zero => rfl
  | succ n h => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, h, add_assoc]

lemma sum_flat (L : List ℕ) (k : ℕ → List ℕ) (g : ℕ → ℕ) :
    ((L.flatMap k).map g).sum = (L.map fun z => ((k z).map g).sum).sum := by
  induction L <;> simp_all

lemma E_sum : ∀ (m : ℕ) (b : Bool) (p x : ℕ) (g : ℕ → ℕ),
    ((E m b p x).map g).sum = ∑ y ∈ range (2 ^ m), if G m b p x y then g y else 0
  | 0, b, p, x, g => by simp [E, G]
  | m + 1, b, p, x, g => by
    rw [E, fo_eq, fo_eq, sum_flat, E_sum m, pow_succ', sum2]
    refine sum_congr rfl fun z _ => ?_
    simp only [G_succ, show 2 * z / 2 = z by omega, show (2 * z + 1) / 2 = z by omega, List.filter_cons, List.filter_nil]
    by_cases h : G m b (p / 2) (x / 2) z <;> simp only [h, and_true, and_false, if_true, if_false]
    split_ifs <;> simp [add_assoc]

lemma f_succ (n : ℕ) (b : Bool) (p x : ℕ) :
    f (n + 1) x (E 8 b p x) = ∑ y : K, if G 8 b p x y then f n y (E 8 false x y) else 0 := by
  rw [f, E_sum, sum_range]
  simp only [fo_eq, foL_eq]

/-! ### Arrays as sequences of codes -/

def e : K ≃ (Fin 8 → Fin 2) := finFunctionFinEquiv.symm

def V {n : ℕ} (v : Fin (n + 1) → K) : Prop :=
  (∀ i (h : i + 1 < n + 1), ∀ j < 6, Q (v ⟨i, by omega⟩) (v ⟨i + 1, h⟩) j = true) ∧
    ∀ i (h : i + 2 < n + 1), ∀ j < 7, T (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩) (v ⟨i + 2, h⟩) j = true

lemma V_cons {n : ℕ} (x c : K) (w : Fin n → K) :
    V (Fin.cons x (Fin.cons c w : Fin (n + 1) → K) : Fin (n + 2) → K) ↔
      (∀ j < 6, Q x c j = true) ∧ V (Fin.cons c w : Fin (n + 1) → K) ∧ ∀ h : 0 < n, ∀ j < 7, T x c (w ⟨0, h⟩) j = true := by
  constructor
  · rintro ⟨a, b⟩
    have a0 := a 0 (by omega)
    refine ⟨a0, ⟨fun i h => a (i + 1) (by omega), fun i h => b (i + 1) (by omega)⟩, fun h => ?_⟩
    have b0 := b 0 (by omega)
    exact b0
  · rintro ⟨a, ⟨b, c⟩, t⟩
    refine ⟨?_, ?_⟩ <;> rintro (_ | i) h
    exacts [a, b i (by omega), t (by omega), c i (by omega)]

lemma sum_cons {n : ℕ} (g : (Fin (n + 1) → K) → ℕ) :
    ∑ v, g v = ∑ c, ∑ w : Fin n → K, g (Fin.cons c w) :=
  ((Fin.consEquiv fun _ => K).sum_comp g).symm.trans (Fintype.sum_prod_type _)

lemma count (n : ℕ) : ∀ (b : Bool) (p : ℕ) (x : K), f n x (E 8 b p x) = ∑ w : Fin n → K,
    if V (Fin.cons x w : Fin (n + 1) → K) ∧ ∀ h : 0 < n, b = true ∨ ∀ j < 7, T p x (w ⟨0, h⟩) j = true then 1 else 0 := by
  induction n with
  | zero => simp [f, V]
  | succ n ih =>
    intro b p x
    rw [f_succ, sum_cons]
    refine sum_congr rfl fun c _ => ?_
    have g : G 8 b p x c ↔ (∀ j < 6, Q x c j = true) ∧ (b = true ∨ ∀ j < 7, T p x c j = true) := Iff.rfl
    have z (w : Fin n → K) (h : 0 < n + 1) : (Fin.cons c w : Fin (n + 1) → K) ⟨0, h⟩ = c := rfl
    simp only [V_cons, g, z, Nat.succ_pos, forall_true_left]
    split_ifs with a
    · rw [ih]
      simp only [Bool.false_eq_true, false_or]
      exact sum_congr rfl fun w _ => if_congr ⟨fun k => ⟨⟨a.1, k⟩, a.2⟩, fun k => k.1.2⟩ rfl rfl
    · exact (sum_eq_zero fun w _ => if_neg fun h => a ⟨h.1.1, h.2⟩).symm

lemma d_min (x i y j : ℕ) : (d x i + d y j) / 2 = min (d x i) (d y j) := by
  unfold d
  omega

lemma d_max (x i y j : ℕ) : (d x i + d y j + 1) / 2 = max (d x i) (d y j) := by
  unfold d
  omega

lemma a_eq : a = A := by
  funext n
  rw [a, card_filter, ← (Equiv.piCongrRight fun _ => e).sum_comp, sum_cons, A]
  refine sum_congr rfl fun x _ => ?_
  rw [fo_eq, count]
  simp only [true_or, implies_true, and_true]
  refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
  generalize (Fin.cons x w : Fin (n + 1) → K) = v
  have v0 (i j) : ((Equiv.piCongrRight fun _ => e) v i j).val = d (v i) j := rfl
  simp only [v0, V, Q, T, Nat.ble_eq, d_min, d_max]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨fun i h j hj => ?_, fun i h j hj => ?_⟩
    · have := a ⟨i, by omega⟩ ⟨i + 1, h⟩ rfl ⟨j, by omega⟩ ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩ rfl rfl
      dsimp only at this
      omega
    · have := b ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, h⟩ rfl rfl ⟨j, by omega⟩ ⟨j + 1, by omega⟩ rfl
      dsimp only at this
      omega
  · rintro ⟨a, b⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨i, _⟩ i' h ⟨j, _⟩ j' j'' k k'
      dsimp only at h k
      have j2 : j + 2 < 8 := by omega
      have i1 : i + 1 < n + 1 := by omega
      obtain rfl : j'' = ⟨j + 2, j2⟩ := Fin.ext (by dsimp only; omega)
      obtain rfl : j' = ⟨j + 1, Nat.lt_of_succ_lt j2⟩ := Fin.ext k
      obtain rfl : i' = ⟨i + 1, i1⟩ := Fin.ext h
      have := a i (by omega) j (by omega)
      dsimp only
      omega
    · rintro ⟨i, _⟩ i' i'' h h' ⟨j, _⟩ j' k
      dsimp only at h k
      have i2 : i + 2 < n + 1 := by omega
      have j1 : j + 1 < 8 := by omega
      obtain rfl : i'' = ⟨i + 2, i2⟩ := Fin.ext (by dsimp only; omega)
      obtain rfl : i' = ⟨i + 1, Nat.lt_of_succ_lt i2⟩ := Fin.ext h
      obtain rfl : j' = ⟨j + 1, j1⟩ := Fin.ext k
      have := b i (by omega) j (by omega)
      dsimp only
      omega

/-! ### The recurrence -/

lemma R_iff {n x : ℕ} {L : List ℕ} : R n x L = true ↔
    f (n + 8) x L + 9 * f (n + 6) x L + 2 * f (n + 4) x L = 5 * f (n + 7) x L + 7 * f (n + 5) x L := by
  rw [R, Nat.beq_eq]

lemma R_succ {n p x : ℕ} {b : Bool} (h : ∀ y : K, G 8 b p x y → R n y (E 8 false x y) = true) : R (n + 1) x (E 8 b p x) = true := by
  rw [R_iff]
  change f (n + 8 + 1) _ _ + 9 * f (n + 6 + 1) _ _ + 2 * f (n + 4 + 1) _ _ = 5 * f (n + 7 + 1) _ _ + 7 * f (n + 5 + 1) _ _
  simp only [fun k => f_succ k b p x, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with c
  exacts [R_iff.1 (h y c), rfl]

lemma R_all : ∀ (n : ℕ) (x y : K), G 8 true 0 x y → R n y (E 8 false x y) = true
  | 0, x, y, c => by
    have h := ker x
    rw [fo_eq, E_sum, sum_range, sum_eq_zero_iff] at h
    have h := h y (mem_univ _)
    rw [if_pos c, fo_eq, foL_eq] at h
    by_contra k
    rw [Bool.not_eq_true] at k
    rw [k] at h
    exact one_ne_zero h
  | n + 1, _, y, _ => R_succ fun z c => R_all n y z ⟨c.1, .inl rfl⟩

lemma rec_a (n : ℕ) : a (n + 9) + 9 * a (n + 7) + 2 * a (n + 5) = 5 * a (n + 8) + 7 * a (n + 6) := by
  simp only [a_eq, A, fo_eq, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => R_iff.1 (R_succ (R_all n x))

lemma a0 : a 1 = 6740 ∧ a 2 = 9551 ∧ a 3 = 6231 ∧ a 4 = 8216 ∧ a 5 = 11022 ∧ a 6 = 15363 ∧ a 7 = 22656 ∧
    a 8 = 35736 := by
  simpa [a_eq] using ker0

lemma closed : ∀ n, 32 * a (n + 5) = 3 * (25728 + 945 * 2 ^ (n + 5) + 9200 * (n + 5) + 624 * (n + 5) ^ 2)
  | 0 | 1 | 2 | 3 => by simp [a0]
  | n + 4 => by
    have h := rec_a n
    have h0 := closed n
    have h1 := closed (n + 1)
    have h2 := closed (n + 2)
    have h3 := closed (n + 3)
    ring_nf at h h0 h1 h2 h3 ⊢
    omega

end OMA.Helpers_a253230

set_option maxRecDepth 4000 in
open OMA.Helpers_a253230 OMA.S_oeis_a253230 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a253230.main := by
  refine ⟨?_, fun n h => ?_⟩
  · have l (A : ℚ⟦X⟧) : A * ((1 - X) ^ 3 * (1 - 2 * X)) =
        A - C 5 * (A * X ^ 1) + C 9 * (A * X ^ 2) - C 7 * (A * X ^ 3) + C 2 * (A * X ^ 4) := by
      simp only [map_ofNat]
      ring
    have r : (X * (6740 - 24149 * X + 19136 * X ^ 2 + 15840 * X ^ 3 - 27356 * X ^ 4 + 9682 * X ^ 5 - 11 * X ^ 6 +
        X ^ 7) : ℚ⟦X⟧) = C 6740 * X ^ 1 - C 24149 * X ^ 2 + C 19136 * X ^ 3 + C 15840 * X ^ 4 - C 27356 * X ^ 5 +
          C 9682 * X ^ 6 - C 11 * X ^ 7 + C 1 * X ^ 8 := by
      simp only [map_ofNat, map_one]
      ring
    rw [l, r]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    obtain h | ⟨m, rfl⟩ : n < 9 ∨ ∃ m, n = m + 9 := by
      by_cases h : n < 9
      exacts [.inl h, .inr ⟨n - 9, by omega⟩]
    · interval_cases n <;> norm_num [a0]
    · have := congrArg (Nat.cast : ℕ → ℚ) (rec_a m)
      push_cast at this
      simp
      linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := congrArg (Nat.cast : ℕ → ℚ) (closed m)
    push_cast at this ⊢
    linarith
