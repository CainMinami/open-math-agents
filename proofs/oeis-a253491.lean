import OMAStatements.S_oeis_a253491
import Mathlib

/-! Rows are coded by numbers below `3 ^ 5`.  `f n q x` counts the ways to put `n` more rows below
the row `x`, where the first new row satisfies `q`.  The condition on two rows is `G 5`, the condition
on three rows is `T`.  The recurrence holds for all states that the kernel can reach at level 6
(one computation), and it goes to all larger levels by linearity. -/

namespace OMA.Helpers_a253491
open OMA.S_oeis_a253491 Finset

/-- Evaluates the argument first, so that the kernel sees equal calls as equal terms. -/
def fo {α : Type} (g : ℕ → α) : ℕ → α
  | 0 => g 0
  | k + 1 => g (k + 1)

lemma fo_eq {α : Type} (g : ℕ → α) (n : ℕ) : fo g n = g n := by cases n <;> rfl

abbrev K := Fin (3 ^ 5)

def d (x j : ℕ) : ℕ := x / 3 ^ j % 3

def Q (x y j : ℕ) : Bool :=
  Nat.ble (d x j + d x (j + 2) + 2 * d y (j + 1)) (2 * d x (j + 1) + d y j + d y (j + 2))

/-- The codes `y` of `m` digits that are horizontally compatible with `x`. -/
def E : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | m + 1, x => (fo (E m) (x / 3)).flatMap fun z =>
      [3 * z, 3 * z + 1, 3 * z + 2].filter fun y => Nat.ble m 1 || Q x y 0

def T (p r y : ℕ) : Bool :=
  ([0, 1, 2].all fun j =>
    Nat.ble (d p (j + 1) + d r (j + 2) + d y j) (d p (j + 2) + d r j + d y (j + 1))) &&
  Nat.ble (d p 3 + 2 * d r 4 + d y 3) (d p 4 + 2 * d r 3 + d y 4)

def f : ℕ → (ℕ → Bool) → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, q, x => ((E 5 x).map (fo fun y => if q y then f n (T x y) y else 0)).sum

def A (n : ℕ) : ℕ := ∑ x : K, fo (f n fun _ => true) x

abbrev R (n : ℕ) (q : ℕ → Bool) (x : ℕ) : Prop :=
  f (n + 6) q x + 11 * f (n + 4) q x = 6 * f (n + 5) q x + 6 * f (n + 3) q x

lemma ker : (A 1 = 3639 ∧ A 2 = 5386 ∧ A 3 = 6476 ∧ A 4 = 10477 ∧ A 5 = 19475 ∧ A 6 = 40117) ∧
    ∀ x : K, fo (fun x => ((E 5 x).map (fo fun y => if R 0 (T x y) y then 0 else 1)).sum) x = 0 := by
  decide +kernel

open Classical

def G (m x y : ℕ) : Prop := ∀ j < m - 2, Q x y j = true

lemma G_succ (m x y : ℕ) :
    G (m + 1) x y ↔ (Nat.ble m 1 || Q x y 0) = true ∧ G m (x / 3) (y / 3) := by
  have q j : Q x y (j + 1) = Q (x / 3) (y / 3) j := by
    simp only [Q, d, pow_succ', Nat.div_div_eq_div_mul]
  simp only [Bool.or_eq_true, Nat.ble_eq]
  constructor
  · intro h
    exact ⟨or_iff_not_imp_left.2 fun _ => h 0 (by omega), fun j _ => q j ▸ h (j + 1) (by omega)⟩
  · rintro ⟨a, b⟩ (_ | j) _
    · exact a.resolve_left (by omega)
    · exact q j ▸ b j (by omega)

lemma sum3 (F : ℕ → ℕ) (n : ℕ) :
    ∑ y ∈ range (3 * n), F y = ∑ z ∈ range n, (F (3 * z) + F (3 * z + 1) + F (3 * z + 2)) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, h]
    ring

lemma sum_flat (L : List ℕ) (k : ℕ → List ℕ) (g : ℕ → ℕ) :
    ((L.flatMap k).map g).sum = (L.map fun z => ((k z).map g).sum).sum := by
  induction L <;> simp_all

lemma E_sum : ∀ (m x : ℕ) (g : ℕ → ℕ),
    ((E m x).map g).sum = ∑ y ∈ range (3 ^ m), if G m x y then g y else 0
  | 0, x, g => by simp [E, G]
  | m + 1, x, g => by
    rw [E, fo_eq, sum_flat, E_sum m, pow_succ', sum3]
    refine sum_congr rfl fun z _ => ?_
    simp only [G_succ, show 3 * z / 3 = z by omega, show (3 * z + 1) / 3 = z by omega,
      show (3 * z + 2) / 3 = z by omega, List.filter_cons, List.filter_nil]
    by_cases h : G m (x / 3) z <;> simp only [h, and_true, and_false, if_true, if_false]
    split_ifs <;> simp [add_assoc]

lemma f_succ (n : ℕ) (q : ℕ → Bool) (x : ℕ) :
    f (n + 1) q x = ∑ y : K, if G 5 x y then if q y then f n (T x y) y else 0 else 0 := by
  rw [f, E_sum, sum_range]
  simp only [fo_eq]

/-! ### Arrays as sequences of codes -/

def e : K ≃ (Fin 5 → Fin 3) := finFunctionFinEquiv.symm

def V {n : ℕ} (v : Fin (n + 1) → K) : Prop := IsValid fun i => e (v i)

lemma sd {n : ℕ} (v : Fin (n + 1) → K) (i : Fin n) (j : Fin 4) :
    subblockDiff (fun i => e (v i)) i j =
      (d (v i.castSucc) j : ℤ) + d (v i.succ) (j + 1) - d (v i.castSucc) (j + 1) - d (v i.succ) j :=
  rfl

lemma V_iff {n : ℕ} (v : Fin (n + 1) → K) : V v ↔
    (∀ i (h : i + 1 < n + 1), G 5 (v ⟨i, by omega⟩) (v ⟨i + 1, h⟩)) ∧
    ∀ i (h : i + 2 < n + 1), T (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩) (v ⟨i + 2, h⟩) = true := by
  simp only [V, IsValid, sd, G, Q, T, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.ble_eq,
    Bool.and_true, Fin.val_castSucc, Fin.val_succ]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨fun i h j hj => ?_, fun i h => ?_⟩
    · have := a ⟨i, by omega⟩ ⟨j, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc, Nat.reduceAdd] at this
      omega
    · have b := b ⟨i, by omega⟩ ⟨3, by omega⟩
      have c j (h : j < 3) := c ⟨i, by omega⟩ ⟨j, h⟩
      have c0 := c 0 (by omega)
      have c1 := c 1 (by omega)
      have c2 := c 2 (by omega)
      simp only [Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc, Nat.reduceAdd, zero_add] at b c0 c1 c2 ⊢
      omega
  · rintro ⟨a, b⟩
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨i, hi⟩ ⟨j, hj⟩ <;> simp only [Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc, Nat.reduceAdd]
    · have := a i (by omega) j (by omega)
      omega
    all_goals
      have b := b i (by omega)
      have a0 := a i (by omega) 0 (by omega)
      have a1 := a i (by omega) 1 (by omega)
      have a2 := a i (by omega) 2 (by omega)
      interval_cases j <;> (try simp only [Nat.add_assoc, Nat.reduceAdd, zero_add] at *) <;> omega

lemma V_cons {n : ℕ} (x c : K) (w : Fin n → K) :
    V (Fin.cons x (Fin.cons c w : Fin (n + 1) → K) : Fin (n + 2) → K) ↔
      G 5 x c ∧ V (Fin.cons c w : Fin (n + 1) → K) ∧ ∀ h : 0 < n, T x c (w ⟨0, h⟩) = true := by
  simp only [V_iff]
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

lemma count (n : ℕ) : ∀ (x : K) (q : ℕ → Bool), f n q x = ∑ w : Fin n → K,
    if V (Fin.cons x w : Fin (n + 1) → K) ∧ ∀ h : 0 < n, q (w ⟨0, h⟩) = true then 1 else 0 := by
  induction n with
  | zero => simp [f, V_iff]
  | succ n ih =>
    intro x q
    rw [f_succ, sum_cons]
    refine sum_congr rfl fun c _ => ?_
    simp only [V_cons]
    split_ifs with a b
    · rw [ih]
      simp [a, b]
    all_goals simp [*]

lemma a_eq : a = A := by
  funext n
  rw [a, Fintype.card_subtype, card_filter, ← (Equiv.piCongrRight fun _ => e).sum_comp, sum_cons, A]
  refine sum_congr rfl fun x _ => ?_
  rw [fo_eq, count]
  simp only [eq_self, implies_true, and_true]
  rfl

/-! ### The recurrence -/

lemma R_succ {n x : ℕ} {q : ℕ → Bool} (h : ∀ y : K, G 5 x y → R n (T x y) y) : R (n + 1) q x := by
  change f (n + 6 + 1) q x + 11 * f (n + 4 + 1) q x = 6 * f (n + 5 + 1) q x + 6 * f (n + 3 + 1) q x
  rw [f_succ, f_succ, f_succ, f_succ]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with c
  exacts [h y c, rfl, rfl]

lemma R_all : ∀ (n : ℕ) (x y : K), G 5 x y → R n (T x y) y
  | 0, x, y, c => by
    have h := ker.2 x
    rw [fo_eq, E_sum, sum_range, sum_eq_zero_iff] at h
    have h := h y (mem_univ _)
    by_contra k
    rw [if_pos c, fo_eq, if_neg k] at h
    exact one_ne_zero h
  | n + 1, _, y, _ => R_succ (R_all n y)

lemma rec_a (n : ℕ) : a (n + 7) + 11 * a (n + 5) = 6 * a (n + 6) + 6 * a (n + 4) := by
  simp only [a_eq, A, fo_eq, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => R_succ (R_all n x)

lemma closed : ∀ n, a (n + 4) = 2802 + 397 * 2 ^ (n + 4) + 49 * 3 ^ (n + 3)
  | 0 | 1 | 2 => by simp [a_eq, ker.1]
  | n + 3 => by
    have h := rec_a n
    have h0 := closed n
    have h1 := closed (n + 1)
    have h2 := closed (n + 2)
    ring_nf at h h0 h1 h2 ⊢
    omega

theorem recurrence (n : ℕ) (h : n > 6) :
    (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 11 * (a (n - 2) : ℤ) + 6 * (a (n - 3) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have := rec_a m
  change (a (m + 7) : ℤ) = 6 * a (m + 6) - 11 * a (m + 5) + 6 * a (m + 4)
  omega

open PowerSeries in
theorem gf : ((1 - X) * (1 - 2 * X) * (1 - 3 * X) : PowerSeries ℤ) * PowerSeries.mk aCoeff =
      (X * (3639 - 16448 * X + 14189 * X ^ 2 + 9033 * X ^ 3 - 4467 * X ^ 4 - 342 * X ^ 5) :
        PowerSeries ℤ) := by
  have v := ker.1
  rw [← a_eq] at v
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := v
  set A : PowerSeries ℤ := PowerSeries.mk aCoeff with hA
  have hD : ((1 - X) * (1 - 2 * X) * (1 - 3 * X) : PowerSeries ℤ) * A =
      A - C (6 : ℤ) * (A * X ^ 1) + C (11 : ℤ) * (A * X ^ 2) - C (6 : ℤ) * (A * X ^ 3) := by
    simp only [map_ofNat]; ring
  have hN : (X * (3639 - 16448 * X + 14189 * X ^ 2 + 9033 * X ^ 3 - 4467 * X ^ 4 - 342 * X ^ 5) :
      PowerSeries ℤ) = C (3639 : ℤ) * X ^ 1 - C (16448 : ℤ) * X ^ 2 + C (14189 : ℤ) * X ^ 3 +
        C (9033 : ℤ) * X ^ 4 - C (4467 : ℤ) * X ^ 5 - C (342 : ℤ) * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_C, aCoeff]
  rcases Nat.lt_or_ge k 7 with h | h
  · interval_cases k <;> norm_num only [v1, v2, v3, v4, v5, v6, ite_true, ite_false]
  · have r := recurrence k h
    simp only [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega, show 4 ≤ k by omega,
      show 5 ≤ k by omega, show 6 ≤ k by omega, if_true,
      show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega, show k - 3 ≠ 0 by omega,
      show k - 4 ≠ 0 by omega, show k - 5 ≠ 0 by omega, show k - 6 ≠ 0 by omega, if_false]
    linear_combination r

theorem result : type_of% @OMA.S_oeis_a253491.main :=
  ⟨recurrence, fun n h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact closed m, gf⟩

end OMA.Helpers_a253491

theorem OMA.solution : type_of% @OMA.S_oeis_a253491.main := OMA.Helpers_a253491.result
