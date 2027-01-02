import OMAStatements.S_oeis_a251136
import Mathlib

/-! Rows are coded by numbers below `3 ^ 8`.  `f n x` counts the ways to put `n` more rows below the row `x`; `E 8 x`
lists the rows that fit below `x`, built digit by digit.  The kernel checks the recurrence once for every row `x`, and
it goes to all larger `n` by linearity. -/

namespace OMA.Helpers_a251136
open OMA.S_oeis_a251136 Finset

/-- Evaluates the argument first, so that the kernel sees equal calls as equal terms. -/
def fo {α : Type} (g : ℕ → α) : ℕ → α
  | 0 => g 0
  | k + 1 => g (k + 1)

lemma fo_eq {α : Type} (g : ℕ → α) (n : ℕ) : fo g n = g n := by cases n <;> rfl

abbrev K := Fin (3 ^ 8)

def d (x j : ℕ) : ℕ := x / 3 ^ j % 3

/-- The condition on the block of the rows `x`, `y` and the columns `j`, `j + 1`. -/
def Q (x y j : ℕ) : Bool := Nat.ble (d x j + d y (j + 1)) (d x (j + 1)) || Nat.ble (d x j + d y (j + 1)) (d y j)

/-- The codes `y` of `m` digits that fit below `x`. -/
def E : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | m + 1, x => (fo (E m) (x / 3)).flatMap fun z => [3 * z, 3 * z + 1, 3 * z +
      2].filter fun y => Nat.ble m 0 || Q x y 0

def f : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, x => ((E 8 x).map (fo (f n))).sum

/-- The sum of `g` over the numbers below `3 ^ m`. -/
def su : ℕ → (ℕ → ℕ) → ℕ
  | 0, g => g 0
  | m + 1, g => su m fun z => g (3 * z) + g (3 * z + 1) + g (3 * z + 2)

def R (n x : ℕ) : Bool :=
    Nat.beq (f (n + 11) x + 13 * f (n + 9) x + 14 * f (n + 6) x + 2 * f (n + 4) x) (6 * f (n + 10) x +
    10 * f (n + 8) x + 5 * f (n + 7) x + 9 * f (n + 5) x)

lemma ker : su 8 (fo fun x => cond (R 0 x) 0 1) = 0 := by decide +kernel

lemma ker0 : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n => su 8 (fo (f n))) =
    [10033, 19548, 30770, 51679, 82431, 135959, 223663, 380641, 662361, 1191797] := by decide +kernel

lemma sumq (F : ℕ → ℕ) (n : ℕ) : ∑ y ∈ range (3 * n), F y = ∑ z ∈ range n,
    (F (3 * z) + F (3 * z + 1) + F (3 * z + 2)) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, h, sum_range_succ]
    simp only [add_assoc, add_zero]

lemma su_eq : ∀ (m : ℕ) (g : ℕ → ℕ), su m g = ∑ y ∈ range (3 ^ m), g y
  | 0, g => by simp [su]
  | m + 1, g => by rw [su, su_eq m, pow_succ', sumq]

open Classical

def Ok (m x y : ℕ) : Prop := ∀ j < m - 1, Q x y j = true

lemma Ok_succ (m x y : ℕ) : Ok (m + 1) x y ↔ (Nat.ble m 0 || Q x y 0) = true ∧ Ok m (x / 3) (y / 3) := by
  have s (x j : ℕ) : d x (j + 1) = d (x / 3) j := by simp only [d, pow_succ', Nat.div_div_eq_div_mul]
  have q j : Q x y (j + 1) = Q (x / 3) (y / 3) j := by simp only [Q, s]
  simp only [Bool.or_eq_true, Nat.ble_eq]
  constructor
  · intro h
    exact ⟨or_iff_not_imp_left.2 fun _ => h 0 (by omega), fun j _ => q j ▸ h (j + 1) (by omega)⟩
  · rintro ⟨a, b⟩ (_ | j) _
    · exact a.resolve_left (by omega)
    · exact q j ▸ b j (by omega)

lemma sum_flat (L : List ℕ) (k : ℕ → List ℕ) (g : ℕ → ℕ) :
    ((L.flatMap k).map g).sum = (L.map fun z => ((k z).map g).sum).sum := by
  induction L <;> simp_all

lemma sum_filt (L : List ℕ) (q : ℕ → Bool) (g : ℕ → ℕ) :
    ((L.filter q).map g).sum = (L.map fun y => if q y then g y else 0).sum := by
  induction L with
  | nil => rfl
  | cons y l h => by_cases c : q y <;> simp [List.filter_cons, c, h]

lemma E_sum : ∀ (m x : ℕ) (g : ℕ → ℕ), ((E m x).map g).sum = ∑ y ∈ range (3 ^ m), if Ok m x y then g y else 0
  | 0, x, g => by simp [E, Ok]
  | m + 1, x, g => by
    have dv0 (z : ℕ) : (3 * z) / 3 = z := by omega
    have dv1 (z : ℕ) : (3 * z + 1) / 3 = z := by omega
    have dv2 (z : ℕ) : (3 * z + 2) / 3 = z := by omega
    rw [E, fo_eq, sum_flat, E_sum m, pow_succ', sumq]
    refine sum_congr rfl fun z _ => ?_
    simp only [sum_filt, Ok_succ, dv0, dv1, dv2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h : Ok m (x / 3) z <;> simp [h, add_assoc]

lemma f_succ (n x : ℕ) : f (n + 1) x = ∑ y : K, if Ok 8 x y then f n y else 0 := by
  rw [f, E_sum, sum_range]
  simp only [fo_eq]

/-! ### Arrays as sequences of codes -/

def e : K ≃ (Fin 8 → Fin 3) := finFunctionFinEquiv.symm

def V {n : ℕ} (v : Fin (n + 1) → K) : Prop := ∀ i : Fin n, Ok 8 (v i.castSucc) (v i.succ)

lemma V_cons {n : ℕ} (x c : K) (w : Fin n → K) :
    V (Fin.cons x (Fin.cons c w : Fin (n + 1) → K) : Fin (n + 2) → K) ↔ Ok 8 x c ∧
        V (Fin.cons c w : Fin (n + 1) → K) := by
  rw [V, Fin.forall_fin_succ]
  rfl

lemma sum_cons {n : ℕ} (g : (Fin (n + 1) → K) → ℕ) : ∑ v, g v = ∑ c, ∑ w : Fin n → K, g (Fin.cons c w) :=
  ((Fin.consEquiv fun _ => K).sum_comp g).symm.trans (Fintype.sum_prod_type _)

lemma count (n : ℕ) : ∀ x : K, f n x = ∑ w : Fin n → K, if V (Fin.cons x w : Fin (n + 1) → K) then 1 else 0 := by
  induction n with
  | zero => simp [f, V]
  | succ n ih =>
    intro x
    rw [f_succ, sum_cons]
    refine sum_congr rfl fun c _ => ?_
    simp only [V_cons, ih]
    split_ifs with a <;> simp [a]

lemma a_eq (n : ℕ) : a n = ∑ x : K, f n x := by
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← (Equiv.piCongrRight fun _ => e).sum_comp]
  simp only [count]
  rw [← sum_cons fun v => if V v then 1 else 0]
  refine sum_congr rfl fun v _ => if_congr ?_ rfl rfl
  have v0 (i j) : ((Equiv.piCongrRight fun _ => e) v i j).val = d (v i) j := rfl
  simp only [V, Ok, v0, Q, Blk, Bool.or_eq_true, Nat.ble_eq]
  refine forall_congr' fun i => ⟨fun a j h => ?_, fun a j => ?_⟩
  · have := a ⟨j, h⟩
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  · have := a j j.2
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

/-! ### The recurrence -/

lemma R_iff {n x : ℕ} : R n x = true ↔ f (n + 11) x + 13 * f (n + 9) x + 14 * f (n + 6) x + 2 * f (n + 4) x =
    6 * f (n + 10) x + 10 * f (n + 8) x + 5 * f (n + 7) x + 9 * f (n + 5) x := by rw [R, Nat.beq_eq]

lemma R_all : ∀ (n : ℕ) (x : K), R n x = true
  | 0, x => by
    have h := ker
    rw [su_eq, sum_range, sum_eq_zero_iff] at h
    have h := h x (mem_univ _)
    rw [fo_eq] at h
    by_contra k
    rw [Bool.not_eq_true] at k
    rw [k] at h
    exact one_ne_zero h
  | n + 1, x => by
    rw [R_iff]
    change f (n + 11 + 1) x + 13 * f (n + 9 + 1) x + 14 * f (n + 6 + 1) x + 2 * f (n + 4 + 1) x =
        6 * f (n + 10 + 1) x + 10 * f (n + 8 + 1) x + 5 * f (n + 7 + 1) x + 9 * f (n + 5 + 1) x
    simp only [fun k => f_succ k x, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    exacts [R_iff.1 (R_all n y), rfl]

lemma rec_a (n : ℕ) : a (n + 11) + 13 * a (n + 9) + 14 * a (n + 6) + 2 * a (n + 4) = 6 * a (n + 10) +
    10 * a (n + 8) + 5 * a (n + 7) + 9 * a (n + 5) := by
  simp only [a_eq, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => R_iff.1 (R_all n x)

lemma a0 : a 1 = 10033 ∧ a 2 = 19548 ∧ a 3 = 30770 ∧ a 4 = 51679 ∧ a 5 = 82431 ∧ a 6 = 135959 ∧ a 7 = 223663 ∧ a 8 =
    380641 ∧ a 9 = 662361 ∧ a 10 = 1191797 := by
  have k n : su 8 (fo (f n)) = a n := by rw [su_eq, sum_range, a_eq]; simp only [fo_eq]
  simpa [k] using ker0

lemma closed : ∀ n : ℕ, (a (n + 4) : ℚ) =
    (68472 + 6724 * (-1) ^ (n + 4) + 1369 * 2 ^ (3 + (n + 4)) + 34882 * ((n + 4 : ℕ) : ℚ) +
    8827 * ((n + 4 : ℕ) : ℚ) ^ 2 + 1130 * ((n + 4 : ℕ) : ℚ) ^ 3 + 65 * ((n + 4 : ℕ) : ℚ) ^ 4) / 12
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by norm_num [a0]
  | n + 7 => by
    have h := congrArg (Nat.cast : ℕ → ℚ) (rec_a n)
    have h0 := closed n
    have h1 := closed (n + 1)
    have h2 := closed (n + 2)
    have h3 := closed (n + 3)
    have h4 := closed (n + 4)
    have h5 := closed (n + 5)
    have h6 := closed (n + 6)
    push_cast at h h0 h1 h2 h3 h4 h5 h6 ⊢
    linear_combination h + 6 * h6 - 13 * h5 + 10 * h4 + 5 * h3 - 14 * h2 + 9 * h1 - 2 * h0

end OMA.Helpers_a251136

open OMA.Helpers_a251136 OMA.S_oeis_a251136 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a251136.main := by
  refine ⟨fun n h => ?_, ?_, fun n h => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 11 ≤ n by omega)
    have := rec_a m
    simp only [Nat.reduceSubDiff, Nat.add_sub_cancel]
    omega
  · have l (A : ℚ⟦X⟧) : A * ((1 - X) ^ 5 * (1 + X) * (1 - 2 * X)) =
        A - C 6 * (A * X ^ 1) + C 13 * (A * X ^ 2) - C 10 * (A * X ^ 3) - C 5 * (A * X ^ 4) + C 14 * (A * X ^ 5) -
            C 9 * (A * X ^ 6) + C 2 * (A * X ^ 7) := by
      simp only [map_ofNat]
      ring
    have r : (X * (10033 - 40650 * X + 43911 * X ^ 2 + 20853 * X ^ 3 - 73278 * X ^ 4 + 48222 * X ^ 5 - 7753 * X ^ 6 -
        1661 * X ^ 7 + 61 * X ^ 8 + 2 * X ^ 9) : ℚ⟦X⟧) =
        C 10033 * X ^ 1 - C 40650 * X ^ 2 + C 43911 * X ^ 3 + C 20853 * X ^ 4 - C 73278 * X ^ 5 + C 48222 * X ^ 6 -
            C 7753 * X ^ 7 - C 1661 * X ^ 8 + C 61 * X ^ 9 + C 2 * X ^ 10 := by
      simp only [map_ofNat]
      ring
    rw [OMA.S_oeis_a251136.G, eq_mul_inv_iff_mul_eq (by simp), l, r]
    ext n
    simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    obtain h | ⟨m, rfl⟩ : n < 11 ∨ ∃ m, n = m + 11 := by
      by_cases h : n < 11
      exacts [.inl h, .inr ⟨n - 11, by omega⟩]
    · interval_cases n <;> norm_num [a0]
    · have := congrArg (Nat.cast : ℕ → ℚ) (rec_a m)
      push_cast at this
      simp [add_assoc] at this ⊢
      linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
    exact closed m
