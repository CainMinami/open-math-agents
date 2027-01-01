import OMAStatements.S_oeis_a163493_c2
import Mathlib

/-
Proof of the completing edition oeis-a163493-c2. Part (2) is the parent's proof (from the upstream
default branch, where it carries the note: Source github.com/lefttosolve2/open-math-agents/blob/
c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a163493.lean, via LTS Wiki), copied with
credit into the namespace Parent below as the theorem rec_a. Part (1) is new: strings are counted
by first letter and by the statistic occ 00 - occ 01 (cA, cB), their series satisfy a linear system
indexed by the integers (SA_eq, SB_eq) whose solution is unique (uniq), and the powers of
U = (1 - X - S)/(2 X^2) solve it (ΨA_eq, ΨB_eq); the total is the entry's series (key).
-/

namespace OMA.P_oeis_a163493_c2.Parent

open OMA.S_oeis_a163493_c2 PowerSeries in
theorem rec_a : ∀ n : ℕ, 6 ≤ n →
      (-(n : ℚ)) * a n + ((n : ℚ) + 2) * a (n - 1) + (3 * (n : ℚ) - 12) * a (n - 2)
        + (-(n : ℚ) + 12) * a (n - 3) + (2 * (n : ℚ) - 18) * a (n - 4)
        + (-12 * (n : ℚ) + 56) * a (n - 5) + (8 * (n : ℚ) - 40) * a (n - 6) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Prove the square identity in the substitution algebra, for the whole radicand.
  have hS : S ^ 2 = R := by
    rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- Eliminate the square root and its derivative before extracting coefficients.
  have key :
      (-4 + 4 * X + 12 * X ^ 2 - 4 * X ^ 3 + 8 * X ^ 4 - 48 * X ^ 5
        + 32 * X ^ 6) * (X * d⁄dX ℚ G) + (12 * X - 24 * X ^ 2 + 36 * X ^ 3 - 40 * X ^ 4
        - 16 * X ^ 5 + 32 * X ^ 6) * G =
      4 * X - 8 * X ^ 2 + 16 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (1 - X - 4 * X ^ 3 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination -X * ((2 - 6 * X ^ 2 - 4 * X ^ 3 - 8 * X ^ 4 + 16 * X ^ 5) * h2 - (2
      - 10 * X - 4 * X ^ 2 - 24 * X ^ 3 + 48 * X ^ 4) * hG + (1 + 2 * X) ^ 2 * (S * h1
      - 2 * d⁄dX ℚ S * hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+6)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a163493_c2.Parent

namespace OMA.P_oeis_a163493_c2
open Finset OMA.S_oeis_a163493_c2

def st (s : List Bool) : ℤ := (occ (false, false) s : ℤ) - occ (false, true) s

lemma occ_cons2 (p : Bool × Bool) (b c : Bool) (r : List Bool) :
    occ p (b :: c :: r) = (if (b, c) = p then 1 else 0) + occ p (c :: r) := by
  simp only [occ, List.tail_cons, List.zip_cons_cons, List.count_cons, beq_iff_eq]
  ring

lemma st_nil : st [] = 0 := rfl
lemma st_single (b : Bool) : st [b] = 0 := rfl
lemma st_ff (r : List Bool) : st (false :: false :: r) = 1 + st (false :: r) := by
  simp only [st, occ_cons2]; simp; ring
lemma st_ft (r : List Bool) : st (false :: true :: r) = -1 + st (true :: r) := by
  simp only [st, occ_cons2]; simp; ring
lemma st_t (c : Bool) (r : List Bool) : st (true :: c :: r) = st (c :: r) := by
  simp only [st, occ_cons2]; simp

def W : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (W n).image (List.cons false) ∪ (W n).image (List.cons true)

lemma mem_W : ∀ (n : ℕ) (s : List Bool), s ∈ W n ↔ s.length = n
  | 0, s => by simp [W, List.length_eq_zero_iff]
  | n + 1, s => by
    rcases s with _ | ⟨b, s⟩
    · simp [W]
    · cases b <;> simp [W, mem_W n]

lemma split3 (T : Finset (List Bool)) (f : List Bool → Prop) [DecidablePred f] :
    #(T.filter f) = #(T.filter (fun r => r.head? = none ∧ f r)) +
      #(T.filter (fun r => r.head? = some false ∧ f r)) +
      #(T.filter (fun r => r.head? = some true ∧ f r)) := by
  rw [← card_filter_add_card_filter_not (s := T.filter f) (fun r => r.head? = none),
    ← card_filter_add_card_filter_not (s := (T.filter f).filter (fun r => ¬ r.head? = none))
      (fun r => r.head? = some false)]
  simp only [filter_filter]
  rw [add_assoc]
  congr 1
  · congr 1; refine filter_congr fun r _ => ?_; tauto
  · congr 1
    · congr 1; refine filter_congr fun r _ => ?_
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨h1, by rw [h2]; simp⟩, h2⟩
    · congr 1; refine filter_congr fun r _ => ?_
      rcases r with _ | ⟨b, r⟩
      · simp
      · cases b <;> simp

noncomputable def cA (n : ℕ) (d : ℤ) : ℕ := #((W n).filter (fun s => s.head? = some false ∧ st s = d))
noncomputable def cB (n : ℕ) (d : ℤ) : ℕ := #((W n).filter (fun s => s.head? = some true ∧ st s = d))

lemma none_part (n : ℕ) (f : List Bool → Prop) [DecidablePred f] :
    #((W n).filter (fun r => r.head? = none ∧ f r)) = if n = 0 ∧ f [] then 1 else 0 := by
  have : (W n).filter (fun r => r.head? = none ∧ f r) = if n = 0 ∧ f [] then {[]} else ∅ := by
    ext r
    simp only [mem_filter, mem_W, List.head?_eq_none_iff]
    split_ifs with h
    · simp only [mem_singleton]
      constructor
      · rintro ⟨-, rfl, -⟩; rfl
      · rintro rfl; exact ⟨by simp [h.1], rfl, h.2⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hl, rfl, hp⟩; exact h ⟨by simpa using hl.symm, hp⟩
  rw [this]; split_ifs <;> simp

lemma cons_filter (n : ℕ) (b : Bool) (f : List Bool → Prop) [DecidablePred f] :
    #((W (n+1)).filter (fun s => s.head? = some b ∧ f s)) = #((W n).filter (fun r => f (b :: r))) := by
  have : (W (n+1)).filter (fun s => s.head? = some b ∧ f s) = ((W n).filter (fun r => f (b :: r))).image (List.cons b) := by
    ext s
    simp only [mem_filter, mem_image, mem_W]
    constructor
    · rintro ⟨hl, hh, hf⟩
      rcases s with _ | ⟨c, r⟩
      · simp at hh
      · simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨r, ⟨by simpa using hl, hf⟩, rfl⟩
    · rintro ⟨r, ⟨hl, hf⟩, rfl⟩
      exact ⟨by simp [hl], rfl, hf⟩
  rw [this, card_image_of_injective _ (fun x y h => List.cons_injective h)]

lemma cA_succ (n : ℕ) (d : ℤ) :
    cA (n+1) d = (if n = 0 ∧ 0 = d then 1 else 0) + cA n (d - 1) + cB n (d + 1) := by
  rw [cA, cons_filter, split3, none_part]
  congr 1
  · congr 1
    rw [cA]; congr 1; refine filter_congr fun r _ => ?_
    rcases r with _ | ⟨c, r⟩
    · simp
    · cases c
      · simp only [List.head?_cons, st_ff, true_and]; omega
      · simp
  · rw [cB]; congr 1; refine filter_congr fun r _ => ?_
    rcases r with _ | ⟨c, r⟩
    · simp
    · cases c
      · simp
      · simp only [List.head?_cons, st_ft, true_and]; omega

lemma cB_succ (n : ℕ) (d : ℤ) :
    cB (n+1) d = (if n = 0 ∧ 0 = d then 1 else 0) + cA n d + cB n d := by
  rw [cB, cons_filter, split3, none_part]
  congr 1
  · congr 1
    rw [cA]; congr 1; refine filter_congr fun r _ => ?_
    rcases r with _ | ⟨c, r⟩
    · simp
    · cases c
      · simp only [List.head?_cons, st_t, true_and]
      · simp
  · rw [cB]; congr 1; refine filter_congr fun r _ => ?_
    rcases r with _ | ⟨c, r⟩
    · simp
    · cases c
      · simp
      · simp only [List.head?_cons, st_t, true_and]

lemma cA_zero (d : ℤ) : cA 0 d = 0 := by simp [cA, W]
lemma cB_zero (d : ℤ) : cB 0 d = 0 := by simp [cB, W]

lemma count_eq (n : ℕ) : count n = (if n = 0 then 1 else 0) + cA n 0 + cB n 0 := by
  have : {s : List Bool | s.length = n ∧ occ (false, false) s = occ (false, true) s} =
      ↑((W n).filter (fun s => st s = 0)) := by
    ext s
    rw [Finset.mem_coe, mem_filter, mem_W]
    simp only [Set.mem_ofPred_eq, st]
    omega
  rw [count, this, Set.ncard_coe_finset, split3, none_part, cA, cB]
  simp [st_nil]

section GF
open PowerSeries

noncomputable def SA (d : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (cA n d : ℚ)
noncomputable def SB (d : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (cB n d : ℚ)
noncomputable def δ (d : ℤ) : ℚ⟦X⟧ := if d = 0 then 1 else 0

lemma coeff_δ (d : ℤ) (n : ℕ) : coeff n (δ d) = if n = 0 ∧ 0 = d then 1 else 0 := by
  unfold δ
  by_cases hd : d = 0
  · subst hd; simp [coeff_one]
  · simp [hd, Ne.symm hd]

lemma SA_eq (d : ℤ) : SA d = X * (δ d + SA (d - 1) + SB (d + 1)) := by
  ext n
  rcases n with _ | n
  · simp [SA, cA_zero]
  · rw [coeff_succ_X_mul]
    simp only [SA, SB, coeff_mk, map_add, coeff_δ, cA_succ]
    push_cast; split_ifs <;> simp

lemma SB_eq (d : ℤ) : SB d = X * (δ d + SA d + SB d) := by
  ext n
  rcases n with _ | n
  · simp [SB, cB_zero]
  · rw [coeff_succ_X_mul]
    simp only [SA, SB, coeff_mk, map_add, coeff_δ, cB_succ]
    push_cast; split_ifs <;> simp

lemma uniq (DA DB : ℤ → ℚ⟦X⟧) (hA : ∀ d, DA d = X * (DA (d - 1) + DB (d + 1)))
    (hB : ∀ d, DB d = X * (DA d + DB d)) : ∀ d, DA d = 0 ∧ DB d = 0 := by
  have hd : ∀ n : ℕ, ∀ d, X ^ n ∣ DA d ∧ X ^ n ∣ DB d := by
    intro n
    induction n with
    | zero => exact fun d => ⟨by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro d
      refine ⟨?_, ?_⟩
      · rw [hA d]; exact xs _ (dvd_add (ih (d - 1)).1 (ih (d + 1)).2)
      · rw [hB d]; exact xs _ (dvd_add (ih d).1 (ih d).2)
  intro d
  constructor
  · ext n; have := (X_pow_dvd_iff.1 (hd (n + 1) d).1) n (by omega); simpa using this
  · ext n; have := (X_pow_dvd_iff.1 (hd (n + 1) d).2) n (by omega); simpa using this

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

lemma S_one : coeff 1 S = -1 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

noncomputable def T : ℚ⟦X⟧ := 1 - X - S
noncomputable def U : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 2) T / 2

lemma X2U : 2 * X ^ 2 * U = 1 - X - S := by
  ext n
  rcases n with _ | _ | n
  · simp [S_const, coeff_X_pow, ← map_ofNat C]
  · rw [mul_assoc, show (2 : ℚ⟦X⟧) = C (2 : ℚ) by simp [← map_ofNat C], coeff_C_mul, coeff_X_pow_mul']
    simp [S_one, coeff_X]
  · rw [show (2 : ℚ⟦X⟧) * X ^ 2 * U = C (2 : ℚ) * (X ^ 2 * U) by simp [← map_ofNat C]; ring,
      coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
    simp only [U, coeff_mk, T, show n + 1 + 1 - 2 = n by omega]
    ring

lemma hq : X ^ 2 * U ^ 2 - (1 - X) * U + X * (1 - X) = 0 := by
  have h4 : (4 * X ^ 2) * (X ^ 2 * U ^ 2 - (1 - X) * U + X * (1 - X)) = 0 := by
    have hs := S_sq
    have hS : S = 1 - X - 2 * X ^ 2 * U := by linear_combination X2U
    rw [hS, R] at hs
    linear_combination hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 2) h'
    simp [← map_ofNat C, coeff_X_pow] at this
  · exact h'

noncomputable def iX : ℚ⟦X⟧ := (1 - X)⁻¹
lemma hX1 : (1 - X) * iX = 1 := PowerSeries.mul_inv_cancel _ (by simp)
noncomputable def Si : ℚ⟦X⟧ := S⁻¹
lemma hS1 : S * Si = 1 := PowerSeries.mul_inv_cancel _ (by simp [S_const])

noncomputable def P : ℚ⟦X⟧ := (X * (1 - X) + X ^ 2 * U) * Si
lemma hP : P * S = X * (1 - X) + X ^ 2 * U := by
  unfold P; linear_combination (X * (1 - X) + X ^ 2 * U) * hS1

noncomputable def V : ℚ⟦X⟧ := X * U * iX
lemma hV : V = X * V ^ 2 + X ^ 2 * iX := by
  unfold V
  linear_combination (-(X * iX ^ 2)) * hq - (X * U * iX - X ^ 2 * iX) * hX1

noncomputable def ΨA (d : ℤ) : ℚ⟦X⟧ :=
  if 0 ≤ d then P * U ^ d.toNat else (1 + P) * V ^ (-d).toNat
noncomputable def ΨB (d : ℤ) : ℚ⟦X⟧ := X * iX * (δ d + ΨA d)

lemma ΨB_eq (d : ℤ) : ΨB d = X * (δ d + ΨA d + ΨB d) := by
  unfold ΨB
  linear_combination (X * (δ d + ΨA d)) * hX1

lemma h0 : P = X * (1 + (1 + P) * V + X * iX * P * U) := by
  unfold V
  linear_combination iX * hP - iX * P * X2U -
    (iX * X ^ 2 * U * (1 + 2 * P) + (P - X - X ^ 2 * U * iX * (1 + 2 * P))) * hX1

lemma ΨA_zero : ΨA 0 = P := by simp [ΨA]
lemma ΨA_pos (k : ℕ) : ΨA ((k : ℤ) + 1) = P * U ^ (k + 1) := by
  rw [ΨA, if_pos (by omega)]; congr 2
lemma ΨA_neg (k : ℕ) : ΨA (-((k : ℤ) + 1)) = (1 + P) * V ^ (k + 1) := by
  rw [ΨA, if_neg (by omega)]; congr 2
lemma δ_ne {d : ℤ} (h : d ≠ 0) : δ d = 0 := by simp [δ, h]
lemma δ_zero : δ 0 = 1 := by simp [δ]

lemma ΨA_eq (d : ℤ) : ΨA d = X * (δ d + ΨA (d - 1) + ΨB (d + 1)) := by
  unfold ΨB
  rcases lt_trichotomy d 0 with hd | hd | hd
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = -((k : ℤ) + 1) := ⟨(-d - 1).toNat, by omega⟩
    subst hk
    rw [δ_ne (by omega), ΨA_neg, show -((k : ℤ) + 1) - 1 = -(((k + 1 : ℕ) : ℤ) + 1) by push_cast; ring,
      ΨA_neg]
    rcases k with _ | k
    · rw [show -(((0 : ℕ) : ℤ) + 1) + 1 = 0 by simp, δ_zero, ΨA_zero]
      linear_combination (1 + P) * hV
    · rw [show -(((k + 1 : ℕ) : ℤ) + 1) + 1 = -((k : ℤ) + 1) by push_cast; ring, δ_ne (by omega),
        ΨA_neg]
      linear_combination (1 + P) * V ^ (k + 1) * hV
  · subst hd
    rw [δ_zero, ΨA_zero, show (0 : ℤ) - 1 = -(((0 : ℕ) : ℤ) + 1) by simp, ΨA_neg,
      show (0 : ℤ) + 1 = ((0 : ℕ) : ℤ) + 1 by simp, δ_ne (by simp), ΨA_pos]
    linear_combination h0
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = (k : ℤ) + 1 := ⟨(d - 1).toNat, by omega⟩
    subst hk
    rw [δ_ne (by omega), ΨA_pos, show (k : ℤ) + 1 + 1 = ((k + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      δ_ne (by omega), ΨA_pos]
    rcases k with _ | k
    · rw [show ((0 : ℕ) : ℤ) + 1 - 1 = 0 by simp, ΨA_zero]
      linear_combination (-(P * iX)) * hq - (P * U - X * P) * hX1
    · rw [show ((k + 1 : ℕ) : ℤ) + 1 - 1 = (k : ℤ) + 1 by push_cast; ring, ΨA_pos]
      linear_combination (-(P * U ^ (k + 1) * iX)) * hq - (P * U ^ (k + 2) - X * P * U ^ (k + 1)) * hX1

lemma SA_eq_Ψ (d : ℤ) : SA d = ΨA d ∧ SB d = ΨB d := by
  have := uniq (fun d => SA d - ΨA d) (fun d => SB d - ΨB d)
    (fun d => by linear_combination SA_eq d - ΨA_eq d)
    (fun d => by linear_combination SB_eq d - ΨB_eq d) d
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

noncomputable def Dn : ℚ⟦X⟧ := 2 - 4 * X + 2 * X ^ 2 - 8 * X ^ 3 + 8 * X ^ 4
noncomputable def Di : ℚ⟦X⟧ := Dn⁻¹
lemma hD1 : Dn * Di = 1 := PowerSeries.mul_inv_cancel _ (by simp [Dn, ← map_ofNat C])

lemma key : (1 + P) * iX = (1 - X - 4 * X ^ 3 + (1 + 2 * X) * S) * Di := by
  have h1 : (1 + P) * S * 2 = (1 - X) * (1 + 2 * X) + S := by
    linear_combination 2 * hP + X2U
  have hS := S_sq
  have e : S * ((1 + P) * iX * Dn - (1 - X - 4 * X ^ 3 + (1 + 2 * X) * S)) = 0 := by
    unfold Dn
    rw [R] at hS
    linear_combination (iX * (1 - 2 * X + X ^ 2 - 4 * X ^ 3 + 4 * X ^ 4)) * h1 +
      (1 - X - 4 * X ^ 3) * ((1 - X) * (1 + 2 * X) + S) * hX1 - (1 + 2 * X) * hS
  have hS0 : S ≠ 0 := fun h => by have := S_const; rw [h] at this; simp at this
  have e2 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hS0)
  calc (1 + P) * iX = (1 + P) * iX * (Dn * Di) := by rw [hD1, mul_one]
    _ = ((1 + P) * iX * Dn) * Di := by ring
    _ = _ := by rw [e2]

theorem count_eq_a (n : ℕ) : (count n : ℚ) = a n := by
  have hT : (1 : ℚ⟦X⟧) + SA 0 + SB 0 = (1 + P) * iX := by
    rw [(SA_eq_Ψ 0).1, (SA_eq_Ψ 0).2]
    rw [ΨB, ΨA_zero, δ_zero]
    linear_combination (-(1 + P)) * hX1
  have := congrArg (coeff n) hT
  have key' := key
  simp only [Di, Dn] at key'
  rw [a, ← key', ← this, count_eq]
  simp only [map_add, coeff_one, SA, SB, coeff_mk]
  push_cast; split_ifs <;> simp

end GF

end OMA.P_oeis_a163493_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a163493_c2.main :=
  ⟨OMA.P_oeis_a163493_c2.count_eq_a, OMA.P_oeis_a163493_c2.Parent.rec_a⟩
