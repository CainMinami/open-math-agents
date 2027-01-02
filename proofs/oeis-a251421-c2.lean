import OMAStatements.S_oeis_a251421_c2
import Mathlib

/-!
Proof for A251421 on 0..1 arrays whose triple values (maximum minus twice the median plus the
minimum) can be signed to sum zero.

Credit: completing edition by @pankajarm (former edition by @eliayousf and @Genbox).

Plan. A list with entries in {-1, 0, 1} can be signed to sum zero exactly when it has an even
number of nonzero entries (`reach`, `par`, `signable_iff`). So a(n) is determined by the sum of
(-1)^(number of nonzero triple values) over all arrays of length n + 2. Write T n x y for that sum
over the arrays starting with x, y. It satisfies a transfer recursion (`T_succ`), which gives
T (n+2) = 2 T n (`T_rec`), hence a closed form for the total (`sum_T`) and for a(n) (`a_eq`).
Barker's formulas follow.
-/

namespace Q251421
open OMA.S_oeis_a251421_c2

def cnt (l : List Bool) : ℕ := (((triples l).map tripleValue).map Int.natAbs).sum

def T (n : ℕ) (x y : Bool) : ℤ := ∑ v : Fin n → Bool, (-1) ^ cnt (x :: y :: .ofFn v)

lemma sum_cons (n : ℕ) (f : List Bool → ℤ) :
    ∑ v : Fin (n+1) → Bool, f (.ofFn v) = ∑ b, ∑ v : Fin n → Bool, f (b :: .ofFn v) := by
  simp only [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fin.consEquiv,
    Equiv.coe_fn_mk, List.ofFn_cons]

lemma T_succ (n x y) : T (n+1) x y = ∑ b, (-1) ^ cnt [x, y, b] * T n y b := by
  simp only [T, Finset.mul_sum, ← pow_add]
  rw [sum_cons n fun w => (-1) ^ cnt (x :: y :: w)]
  simp [cnt, triples, add_comm]

lemma T_rec : ∀ n x y, T (n+2) x y = 2 * T n x y
  | 0, x, y => by revert x y; decide
  | n+1, x, y => by
    simp only [T_succ (n+2), T_succ n, T_rec n, Finset.mul_sum, mul_left_comm]

lemma sum_T : ∀ n, ∑ x, ∑ y, T n x y = 4 * (-1) ^ n * 2 ^ (n/2)
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    simp only [T_rec, ← Finset.mul_sum, sum_T n]
    rw [Nat.add_div_right _ two_pos]; ring

lemma reach (v : List ℤ) (hv : ∀ e ∈ v, e = -1 ∨ e = 0 ∨ e = 1) :
    ∃ s : List ℤ, s.length = v.length ∧ (∀ e ∈ s, e = 1 ∨ e = -1) ∧
      (List.zipWith (· * ·) s v).sum = ((v.map Int.natAbs).sum % 2 : ℕ) := by
  induction v with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons x v ih =>
    obtain ⟨s, hl, hs, hsum⟩ := ih fun e he => hv e (.tail _ he)
    have hx := hv x (.head _)
    refine ⟨(if x = 0 then 1 else if (v.map Int.natAbs).sum % 2 = 0 then x else -x) :: s,
      by simpa, List.forall_mem_cons.2 ⟨by split_ifs <;> omega, hs⟩, ?_⟩
    rw [List.zipWith_cons_cons, List.sum_cons, List.map_cons, List.sum_cons, hsum]
    generalize (v.map Int.natAbs).sum = c
    rcases hx with rfl | rfl | rfl <;> split_ifs <;> simp_all <;> omega

lemma par : ∀ v s : List ℤ, s.length = v.length → (∀ e ∈ s, e = 1 ∨ e = -1) →
    (List.zipWith (· * ·) s v).sum % 2 = ((v.map Int.natAbs).sum % 2 : ℕ)
  | [], s, _, _ => by simp
  | x :: v, [], h, _ => by simp at h
  | x :: v, y :: s, h, hs => by
    have := par v s (by simpa using h) fun e he => hs e (.tail _ he)
    have := Int.natAbs_eq x
    rcases hs y (.head _) with rfl | rfl <;> simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons] <;>
      omega

lemma signable_iff (l : List Bool) : Signable ((triples l).map tripleValue) ↔ Even (cnt l) := by
  have hv : ∀ e ∈ (triples l).map tripleValue, e = -1 ∨ e = 0 ∨ e = 1 := by
    simp only [List.mem_map]
    rintro _ ⟨⟨x, y, z⟩, -, rfl⟩
    revert x y z; decide
  rw [Nat.even_iff, cnt]
  constructor
  · rintro ⟨s, hl, hs, h⟩
    have := par _ s hl hs
    omega
  · intro h
    obtain ⟨s, hl, hs, hsum⟩ := reach _ hv
    exact ⟨s, hl, hs, by omega⟩

lemma a_eq (n : ℕ) : (a n : ℤ) = 2 * (2 ^ n + (-1) ^ n * 2 ^ (n/2)) := by
  have e : {l : List Bool | l.length = n+2 ∧ Signable ((triples l).map tripleValue)} =
      List.ofFn '' {v : Fin (n+2) → Bool | Even (cnt (.ofFn v))} := by
    ext l
    refine ⟨fun ⟨h, hl⟩ => ?_, fun ⟨v, hv, e⟩ => e ▸ ⟨List.length_ofFn, (signable_iff _).2 hv⟩⟩
    obtain ⟨v, rfl⟩ : ∃ v : Fin (n+2) → Bool, .ofFn v = l := h ▸ ⟨_, List.ofFn_get l⟩
    exact ⟨v, (signable_iff _).1 hl, rfl⟩
  have h2 : ∑ v : Fin (n+2) → Bool, (-1 : ℤ) ^ cnt (.ofFn v) = ∑ x, ∑ y, T n x y := by
    rw [sum_cons _ fun w => (-1) ^ cnt w]
    exact Fintype.sum_congr _ _ fun x => sum_cons _ fun w => (-1) ^ cnt (x :: w)
  have h3 (m : ℕ) : (-1 : ℤ) ^ m = 2 * (if Even m then 1 else 0) - 1 := by
    rw [neg_one_pow_eq_ite]; split_ifs <;> rfl
  simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  rw [sum_T] at h2
  rw [a, e, Set.ncard_image_of_injective _ List.ofFn_injective, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred]
  push_cast [pow_add] at h2 ⊢
  linarith

end Q251421

theorem OMA.solution : type_of% @OMA.S_oeis_a251421_c2.main := by
  refine ⟨?_, fun n _ h => ?_, fun n _ h => ?_⟩
  · rw [mul_comm]
    ring_nf
    ext (_|_|_|_|n) <;>
      open PowerSeries in
      simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_X, Q251421.a_eq]
    rw [show (n+4)/2 = n/2+2 by omega, show (n+3)/2 = (n+1)/2+1 by omega]
    ring
  · have := Q251421.a_eq n
    rw [(Nat.even_iff.2 h).neg_one_pow] at this
    zify
    linarith
  · have := Q251421.a_eq n
    rw [(Nat.odd_iff.2 h).neg_one_pow] at this
    zify [Nat.pow_le_pow_right two_pos (Nat.div_le_self n 2)]
    linarith
