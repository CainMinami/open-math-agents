import OMAStatements.S_oeis_a211278_c2
import Mathlib

/-
Proof of the completing edition oeis-a211278-c2. Part (2) is the parent's proof (from the upstream
default branch, where it carries the note: Source github.com/lefttosolve2/open-math-agents/blob/
c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a211278.lean, via LTS Wiki), copied with
credit into the namespace Parent below as the theorem rec_a. Part (1) is new: words are counted by
first letter and by the statistic occ 11 - occ 23 (cA, cB, cC), their series satisfy a linear
system indexed by the integers (SA_eq, SB_eq, SC_eq) whose solution is unique (uniq), and explicit
series built from powers of two algebraic series u and v solve it (ΨA_eq, ΨB_eq, ΨC_eq); the
total is the entry's series (key). The algebraic identities E1 to E7 and EK are checked after
multiplying by a nonzero polynomial, with certificates computed by computer algebra.
-/

namespace OMA.P_oeis_a211278_c2.Parent

open OMA.S_oeis_a211278_c2 PowerSeries in
theorem rec_a : ∀ n : ℕ, 4 ≤ n →
      (n : ℚ) * a n + (-4 * (n : ℚ)) * a (n - 1) + (2 * (n : ℚ) + 6) * a (n - 2)
        + (4 * (n : ℚ) - 12) * a (n - 3) + (-3 * (n : ℚ) + 6) * a (n - 4) = 0 := by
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
      (4 - 16 * X + 8 * X ^ 2 + 16 * X ^ 3 - 12 * X ^ 4) * (X * d⁄dX ℚ G) + (-16 * X
        + 40 * X ^ 2 - 24 * X ^ 4) * G =
      -4 * X := by
    refine mul_left_cancel₀ (a := (1 - 3 * X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination X * ((2 - 4 * X - 6 * X ^ 2) * h2 - (-2 - 6 * X) * hG + (S * h1
      - 2 * d⁄dX ℚ S * hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+4)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a211278_c2.Parent

namespace OMA.P_oeis_a211278_c2
open Finset OMA.S_oeis_a211278_c2

def st (s : List ℕ) : ℤ := (occ (1, 1) s : ℤ) - occ (2, 3) s

lemma occ_cons2 (p : ℕ × ℕ) (b c : ℕ) (r : List ℕ) :
    occ p (b :: c :: r) = (if (b, c) = p then 1 else 0) + occ p (c :: r) := by
  simp only [occ, List.tail_cons, List.zip_cons_cons, List.count_cons, beq_iff_eq]
  ring

lemma st_nil : st [] = 0 := by simp [st, occ]
lemma st_single (b : ℕ) : st [b] = 0 := by simp [st, occ]
lemma st_11 (r : List ℕ) : st (1 :: 1 :: r) = 1 + st (1 :: r) := by
  simp only [st, occ_cons2]; simp; ring
lemma st_1c (c : ℕ) (r : List ℕ) (hc : c ≠ 1) : st (1 :: c :: r) = st (c :: r) := by
  simp only [st, occ_cons2]; simp [hc]
lemma st_23 (r : List ℕ) : st (2 :: 3 :: r) = -1 + st (3 :: r) := by
  simp only [st, occ_cons2]; simp; ring
lemma st_2c (c : ℕ) (r : List ℕ) (hc : c ≠ 3) : st (2 :: c :: r) = st (c :: r) := by
  simp only [st, occ_cons2]; simp [hc]
lemma st_3c (c : ℕ) (r : List ℕ) : st (3 :: c :: r) = st (c :: r) := by
  simp only [st, occ_cons2]; simp

def W : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (W n).image (List.cons 1) ∪ (W n).image (List.cons 2) ∪ (W n).image (List.cons 3)

lemma mem_W : ∀ (n : ℕ) (s : List ℕ),
    s ∈ W n ↔ s.length = n ∧ ∀ c ∈ s, c = 1 ∨ c = 2 ∨ c = 3
  | 0, s => by
    rcases s with _ | ⟨b, s⟩ <;> simp [W]
  | n + 1, s => by
    rcases s with _ | ⟨b, s⟩
    · simp [W]
    · simp only [W, mem_union, mem_image, mem_W n, List.cons.injEq, List.length_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ((⟨t, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨t, ⟨h1, h2⟩, rfl, rfl⟩) | ⟨t, ⟨h1, h2⟩, rfl, rfl⟩) <;>
          simp_all
      · rintro ⟨hl, hb, hs⟩
        rcases hb with rfl | rfl | rfl
        · left; left; exact ⟨s, ⟨by omega, hs⟩, rfl, rfl⟩
        · left; right; exact ⟨s, ⟨by omega, hs⟩, rfl, rfl⟩
        · right; exact ⟨s, ⟨by omega, hs⟩, rfl, rfl⟩

lemma split4 (n : ℕ) (f : List ℕ → Prop) [DecidablePred f] :
    #((W n).filter f) = #((W n).filter (fun r => r.head? = none ∧ f r)) +
      #((W n).filter (fun r => r.head? = some 1 ∧ f r)) +
      #((W n).filter (fun r => r.head? = some 2 ∧ f r)) +
      #((W n).filter (fun r => r.head? = some 3 ∧ f r)) := by
  have H : ∀ s ∈ (W n).filter f,
      s.head? ∈ ({none, some 1, some 2, some 3} : Finset (Option ℕ)) := by
    intro s hs
    rw [mem_filter, mem_W] at hs
    rcases s with _ | ⟨c, r⟩
    · simp
    · rcases hs.1.2 c (by simp) with rfl | rfl | rfl <;> simp
  have H' : (((W n).filter f : Finset (List ℕ)) : Set (List ℕ)).MapsTo List.head?
      (({none, some 1, some 2, some 3} : Finset (Option ℕ)) : Set (Option ℕ)) := by
    intro s hs; exact H s hs
  rw [card_eq_sum_card_fiberwise H', sum_insert (by simp), sum_insert (by simp),
    sum_insert (by simp), sum_singleton]
  simp only [filter_filter]
  have e : ∀ b : Option ℕ, (W n).filter (fun r => f r ∧ r.head? = b) =
      (W n).filter (fun r => r.head? = b ∧ f r) :=
    fun b => filter_congr (fun r _ => and_comm)
  rw [e, e, e, e]; ring

lemma none_part (n : ℕ) (f : List ℕ → Prop) [DecidablePred f] :
    #((W n).filter (fun r => r.head? = none ∧ f r)) = if n = 0 ∧ f [] then 1 else 0 := by
  have : (W n).filter (fun r => r.head? = none ∧ f r) = if n = 0 ∧ f [] then {[]} else ∅ := by
    ext r
    simp only [mem_filter, mem_W, List.head?_eq_none_iff]
    split_ifs with h
    · simp only [mem_singleton]
      constructor
      · rintro ⟨-, rfl, -⟩; rfl
      · rintro rfl; exact ⟨⟨by simp [h.1], by simp⟩, rfl, h.2⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨⟨hl, -⟩, rfl, hp⟩; exact h ⟨by simpa using hl.symm, hp⟩
  rw [this]; split_ifs <;> simp

lemma cons_filter (n b : ℕ) (hb : b = 1 ∨ b = 2 ∨ b = 3) (f : List ℕ → Prop) [DecidablePred f] :
    #((W (n+1)).filter (fun s => s.head? = some b ∧ f s)) =
      #((W n).filter (fun r => f (b :: r))) := by
  have : (W (n+1)).filter (fun s => s.head? = some b ∧ f s) =
      ((W n).filter (fun r => f (b :: r))).image (List.cons b) := by
    ext s
    simp only [mem_filter, mem_image, mem_W]
    constructor
    · rintro ⟨⟨hl, hc⟩, hh, hf⟩
      rcases s with _ | ⟨c, r⟩
      · simp at hh
      · simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨r, ⟨⟨by simpa using hl, fun x hx => hc x (by simp [hx])⟩, hf⟩, rfl⟩
    · rintro ⟨r, ⟨⟨hl, hc⟩, hf⟩, rfl⟩
      refine ⟨⟨by simp [hl], ?_⟩, rfl, hf⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact hc x hx
  rw [this, card_image_of_injective _ (fun x y h => List.cons_injective h)]

lemma hd_iff (c : ℕ) (P Q : List ℕ → Prop) (H : ∀ r, P (c :: r) ↔ Q (c :: r)) (r : List ℕ) :
    (r.head? = some c ∧ P r) ↔ (r.head? = some c ∧ Q r) := by
  rcases r with _ | ⟨c', r⟩
  · simp
  · simp only [List.head?_cons, Option.some.injEq]
    constructor
    · rintro ⟨rfl, hg⟩; exact ⟨rfl, (H r).1 hg⟩
    · rintro ⟨rfl, hh⟩; exact ⟨rfl, (H r).2 hh⟩

noncomputable def cA (n : ℕ) (d : ℤ) : ℕ := #((W n).filter (fun s => s.head? = some 1 ∧ st s = d))
noncomputable def cB (n : ℕ) (d : ℤ) : ℕ := #((W n).filter (fun s => s.head? = some 2 ∧ st s = d))
noncomputable def cC (n : ℕ) (d : ℤ) : ℕ := #((W n).filter (fun s => s.head? = some 3 ∧ st s = d))

lemma cA_succ (n : ℕ) (d : ℤ) :
    cA (n+1) d = (if n = 0 ∧ 0 = d then 1 else 0) + cA n (d - 1) + cB n d + cC n d := by
  rw [cA, cons_filter n 1 (by simp), split4, none_part, st_single]
  congr 1; congr 1; congr 1
  · rw [cA]; congr 1
    refine filter_congr fun r _ => hd_iff 1 (fun r => st (1 :: r) = d) (fun r => st r = d - 1) (fun r => ?_) r
    rw [st_11]; constructor <;> intro h <;> omega
  · rw [cB]; congr 1
    refine filter_congr fun r _ => hd_iff 2 (fun r => st (1 :: r) = d) (fun r => st r = d) (fun r => ?_) r
    rw [st_1c _ _ (by simp)]
  · rw [cC]; congr 1
    refine filter_congr fun r _ => hd_iff 3 (fun r => st (1 :: r) = d) (fun r => st r = d) (fun r => ?_) r
    rw [st_1c _ _ (by simp)]

lemma cB_succ (n : ℕ) (d : ℤ) :
    cB (n+1) d = (if n = 0 ∧ 0 = d then 1 else 0) + cA n d + cB n d + cC n (d + 1) := by
  rw [cB, cons_filter n 2 (by simp), split4, none_part, st_single]
  congr 1; congr 1; congr 1
  · rw [cA]; congr 1
    refine filter_congr fun r _ => hd_iff 1 (fun r => st (2 :: r) = d) (fun r => st r = d) (fun r => ?_) r
    rw [st_2c _ _ (by simp)]
  · rw [cB]; congr 1
    refine filter_congr fun r _ => hd_iff 2 (fun r => st (2 :: r) = d) (fun r => st r = d) (fun r => ?_) r
    rw [st_2c _ _ (by simp)]
  · rw [cC]; congr 1
    refine filter_congr fun r _ => hd_iff 3 (fun r => st (2 :: r) = d) (fun r => st r = d + 1) (fun r => ?_) r
    rw [st_23]; constructor <;> intro h <;> omega

lemma cC_succ (n : ℕ) (d : ℤ) :
    cC (n+1) d = (if n = 0 ∧ 0 = d then 1 else 0) + cA n d + cB n d + cC n d := by
  rw [cC, cons_filter n 3 (by simp), split4, none_part, st_single]
  congr 1; congr 1; congr 1
  · rw [cA]; congr 1
    refine filter_congr fun r _ => hd_iff 1 (fun r => st (3 :: r) = d) (fun r => st r = d) (fun r => ?_) r
    rw [st_3c]
  · rw [cB]; congr 1
    refine filter_congr fun r _ => hd_iff 2 (fun r => st (3 :: r) = d) (fun r => st r = d) (fun r => ?_) r
    rw [st_3c]
  · rw [cC]; congr 1
    refine filter_congr fun r _ => hd_iff 3 (fun r => st (3 :: r) = d) (fun r => st r = d) (fun r => ?_) r
    rw [st_3c]

lemma cA_zero (d : ℤ) : cA 0 d = 0 := by simp [cA, W]
lemma cB_zero (d : ℤ) : cB 0 d = 0 := by simp [cB, W]
lemma cC_zero (d : ℤ) : cC 0 d = 0 := by simp [cC, W]

lemma count_eq (n : ℕ) : count n = (if n = 0 then 1 else 0) + cA n 0 + cB n 0 + cC n 0 := by
  have : {s : List ℕ | s.length = n ∧ (∀ c ∈ s, c = 1 ∨ c = 2 ∨ c = 3) ∧
      occ (1, 1) s = occ (2, 3) s} = ↑((W n).filter (fun s => st s = 0)) := by
    ext s
    rw [Finset.mem_coe, mem_filter, mem_W]
    simp only [Set.mem_ofPred_eq, st]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by omega⟩
  rw [count, this, Set.ncard_coe_finset, split4, none_part, cA, cB, cC]
  simp [st_nil]

section GF
open PowerSeries

noncomputable def SA (d : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (cA n d : ℚ)
noncomputable def SB (d : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (cB n d : ℚ)
noncomputable def SC (d : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (cC n d : ℚ)
noncomputable def δ (d : ℤ) : ℚ⟦X⟧ := if d = 0 then 1 else 0

lemma coeff_δ (d : ℤ) (n : ℕ) : coeff n (δ d) = if n = 0 ∧ 0 = d then 1 else 0 := by
  unfold δ
  by_cases hd : d = 0
  · subst hd; simp [coeff_one]
  · simp [hd, Ne.symm hd]

lemma SA_eq (d : ℤ) : SA d = X * (δ d + SA (d - 1) + SB d + SC d) := by
  ext n
  rcases n with _ | n
  · simp [SA, cA_zero]
  · rw [coeff_succ_X_mul]
    simp only [SA, SB, SC, coeff_mk, map_add, coeff_δ, cA_succ]
    push_cast; split_ifs <;> simp

lemma SB_eq (d : ℤ) : SB d = X * (δ d + SA d + SB d + SC (d + 1)) := by
  ext n
  rcases n with _ | n
  · simp [SB, cB_zero]
  · rw [coeff_succ_X_mul]
    simp only [SA, SB, SC, coeff_mk, map_add, coeff_δ, cB_succ]
    push_cast; split_ifs <;> simp

lemma SC_eq (d : ℤ) : SC d = X * (δ d + SA d + SB d + SC d) := by
  ext n
  rcases n with _ | n
  · simp [SC, cC_zero]
  · rw [coeff_succ_X_mul]
    simp only [SA, SB, SC, coeff_mk, map_add, coeff_δ, cC_succ]
    push_cast; split_ifs <;> simp

lemma uniq (DA DB DC : ℤ → ℚ⟦X⟧) (hA : ∀ d, DA d = X * (DA (d - 1) + DB d + DC d))
    (hB : ∀ d, DB d = X * (DA d + DB d + DC (d + 1)))
    (hC : ∀ d, DC d = X * (DA d + DB d + DC d)) : ∀ d, DA d = 0 ∧ DB d = 0 ∧ DC d = 0 := by
  have hd : ∀ n : ℕ, ∀ d, X ^ n ∣ DA d ∧ X ^ n ∣ DB d ∧ X ^ n ∣ DC d := by
    intro n
    induction n with
    | zero => exact fun d => ⟨by simp, by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro d
      refine ⟨?_, ?_, ?_⟩
      · rw [hA d]; exact xs _ (dvd_add (dvd_add (ih (d - 1)).1 (ih d).2.1) (ih d).2.2)
      · rw [hB d]; exact xs _ (dvd_add (dvd_add (ih d).1 (ih d).2.1) (ih (d + 1)).2.2)
      · rw [hC d]; exact xs _ (dvd_add (dvd_add (ih d).1 (ih d).2.1) (ih d).2.2)
  intro d
  refine ⟨?_, ?_, ?_⟩
  · ext n; have := (X_pow_dvd_iff.1 (hd (n + 1) d).1) n (by omega); simpa using this
  · ext n; have := (X_pow_dvd_iff.1 (hd (n + 1) d).2.1) n (by omega); simpa using this
  · ext n; have := (X_pow_dvd_iff.1 (hd (n + 1) d).2.2) n (by omega); simpa using this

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

lemma S_two : coeff 2 S = -2 := by
  have h := congrArg (coeff 2) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, S_one, ← map_ofNat C] at h
  linarith

lemma hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2 := by rw [S_sq, R]

noncomputable def Q : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 3) S

lemma hQ : X ^ 3 * Q = S - 1 + X + 2 * X ^ 2 := by
  ext n
  rw [coeff_X_pow_mul']
  rcases n with _ | _ | _ | n
  · simp [S_const]
  · simp [S_one, coeff_X, coeff_X_pow, ← map_ofNat C]
  · simp [S_two, coeff_X, coeff_X_pow, ← map_ofNat C]
  · simp [Q, coeff_X, coeff_X_pow, ← map_ofNat C]

noncomputable def i1 : ℚ⟦X⟧ := (1 + X)⁻¹
lemma hi1 : (1 + X) * i1 = 1 := PowerSeries.mul_inv_cancel _ (by simp)
noncomputable def im : ℚ⟦X⟧ := (1 - X)⁻¹
lemma him : (1 - X) * im = 1 := PowerSeries.mul_inv_cancel _ (by simp)
noncomputable def i3 : ℚ⟦X⟧ := (1 - 3 * X)⁻¹
lemma hi3 : (1 - 3 * X) * i3 = 1 := PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])
noncomputable def hf : ℚ⟦X⟧ := C (1 / 2 : ℚ)
lemma hhf : 2 * hf = 1 := by rw [hf, ← map_ofNat C, ← map_mul]; norm_num

lemma Dne (p q r s t : ℕ) :
    (X : ℚ⟦X⟧) ^ p * (1 + X) ^ q * (1 - X) ^ r * (1 - 3 * X) ^ s * 2 ^ t ≠ 0 := by
  have h1 : (1 + X : ℚ⟦X⟧) ≠ 0 := fun h => by simpa using congrArg constantCoeff h
  have h2 : (1 - X : ℚ⟦X⟧) ≠ 0 := fun h => by simpa using congrArg constantCoeff h
  have h3 : (1 - 3 * X : ℚ⟦X⟧) ≠ 0 := fun h => by
    simpa [← map_ofNat C] using congrArg constantCoeff h
  have h4 : (2 : ℚ⟦X⟧) ≠ 0 := fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ h1)) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)) (pow_ne_zero _ h4)

noncomputable def u : ℚ⟦X⟧ := X * (X - 1) * Q * i1 * hf
noncomputable def v : ℚ⟦X⟧ := -(X ^ 2 * Q * im * hf)
noncomputable def a0 : ℚ⟦X⟧ := S * X * im * i1 * i3
noncomputable def b0 : ℚ⟦X⟧ := -(S * X - S + 6 * X ^ 3 + X ^ 2 - 4 * X + 1) * im * i1 * i3 * hf
noncomputable def bm : ℚ⟦X⟧ := X * (S + 3 * X - 1) * im ^ 2 * i3 * hf
noncomputable def b1 : ℚ⟦X⟧ := X * (2 - 2 * X + Q * (1 - 3 * X + X ^ 2)) * i1 * i3 * hf

lemma E1 : a0 * u = X * (a0 + b1 + X * im * (a0 * u + b1)) := by
  refine mul_left_cancel₀ (Dne 3 2 2 1 1) ?_
  simp only [u, a0, b1]
  linear_combination (2*X^2*hf*i1*i3*(X - 1)^2*(X + 1)^2*(3*X - 1)*(S*X^3*i1*im^2 - S*X^2*i1*im^2 - S*X*i1*im + S*i1*im + X^3*im - 3*X^2*im + X^2 + X*im - 3*X + 1)) * hQ + (2*X^2*i3*(X - 1)^2*(3*X - 1)*(S^2*X^4*hf*i1*im^2 + S^2*X^3*hf*im^2 - S^2*X^2*hf*i1*im^2 - S^2*X^2*hf*i1*im - S^2*X^2*hf*im^2 - S^2*X*hf*im + S^2*hf*i1*im + S^2*hf*im + 2*S*X^6*hf*i1*im^2 + S*X^5*hf*i1*im^2 + 2*S*X^5*hf*im^2 - 3*S*X^4*hf*i1*im^2 - 2*S*X^4*hf*i1*im - S*X^4*hf*im^2 + S*X^4*hf*im + S*X^4*im - S*X^3*hf*i1*im^2 - S*X^3*hf*i1*im - 2*S*X^3*hf*im^2 - 4*S*X^3*hf*im + S*X^3*hf + S*X^3*im + S*X^2*hf*i1*im^2 + 3*S*X^2*hf*i1*im + S*X^2*hf*im^2 - S*X^2*hf*im - 2*S*X^2*hf + S*X*hf*i1*im + 3*S*X*hf*im - 2*S*X*hf - S*hf*i1*im - S*hf*im + S*hf - 3*X^5*hf*im - 5*X^4*hf*im - 3*X^4*hf + 2*X^3*hf*im - 5*X^3*hf + 3*X^2*hf*im + 2*X^2*hf - X*hf*im + 3*X*hf - hf)) * hi1 + (-2*X^2*i3*(X - 1)*(3*X - 1)*(S^2*X^3*hf*im - S^2*X^2*hf*im - S^2*X^2*hf - S^2*X*hf + S^2*hf + 2*S*X^5*hf*im - S*X^4*hf*im - S*X^4*hf + S*X^4 - 2*S*X^3*hf*im - 5*S*X^3*hf + S*X^3 + S*X^2*hf*im + 3*S*X*hf - S*hf - 3*X^5*hf - 5*X^4*hf + 2*X^3*hf + 3*X^2*hf - X*hf)) * him + (-2*X^2*(X - 1)*(S^2*X^2*hf + S^2*X*hf - S^2*hf + 2*S*X^4*hf - S*X^4 + 2*S*X^3*hf - S*X^3 + 3*X^4*hf + 5*X^3*hf - 2*X^2*hf - 3*X*hf + hf)) * hi3 + (-X^2*(X - 1)*(S^2*X^2 + S^2*X - S^2 + 2*S*X^4 + 2*S*X^3 + 3*X^4 + 5*X^3 - 2*X^2 - 3*X + 1)) * hhf + (-X^2*(X - 1)*(X^2 + X - 1)) * hS

lemma E2 : b1 = X * (a0 * u + b1 + X * im * (a0 * u ^ 2 + b1 * u)) := by
  refine mul_left_cancel₀ (Dne 6 3 2 1 2) ?_
  simp only [u, a0, b1]
  linear_combination (4*X^4*hf*i1*i3*(X - 1)^3*(X + 1)^3*(3*X - 1)*(Q*S*X^5*hf*i1^2*im^2 - Q*S*X^4*hf*i1^2*im^2 + Q*X^5*hf*i1*im - 3*Q*X^4*hf*i1*im + Q*X^3*hf*i1*im + S^2*X^2*hf*i1^2*im^2 - S^2*X*hf*i1^2*im^2 + 2*S*X^4*hf*i1^2*im^2 - S*X^3*hf*i1^2*im^2 - 2*S*X^2*hf*i1^2*im^2 + S*X^2*hf*i1*im + S*X^2*i1*im + S*X*hf*i1^2*im^2 - 3*S*X*hf*i1*im + S*hf*i1*im - 3*X^3*hf*i1*im - 2*X^2*hf*i1*im + X^2 + 4*X*hf*i1*im - 3*X - hf*i1*im + 1)) * hQ + (4*X^4*hf*i3*(X - 1)^3*(3*X - 1)*(S^3*X^4*hf*i1^2*im^2 + S^3*X^3*hf*i1^2*im^2 + S^3*X^3*hf*i1*im^2 - S^3*X^2*hf*i1^2*im^2 + S^3*X^2*hf*im^2 - S^3*X*hf*i1^2*im^2 - S^3*X*hf*i1*im^2 - S^3*X*hf*im^2 + 4*S^2*X^6*hf*i1^2*im^2 + 6*S^2*X^5*hf*i1^2*im^2 + 4*S^2*X^5*hf*i1*im^2 - 4*S^2*X^4*hf*i1^2*im^2 + 2*S^2*X^4*hf*i1*im^2 + S^2*X^4*hf*i1*im + 4*S^2*X^4*hf*im^2 + S^2*X^4*i1*im - 8*S^2*X^3*hf*i1^2*im^2 - 6*S^2*X^3*hf*i1*im^2 - S^2*X^3*hf*i1*im - 2*S^2*X^3*hf*im^2 + S^2*X^3*hf*im + 2*S^2*X^3*i1*im + S^2*X^3*im - 2*S^2*X^2*hf*i1*im^2 - 4*S^2*X^2*hf*i1*im - 4*S^2*X^2*hf*im^2 - 2*S^2*X^2*hf*im + S^2*X^2*i1*im + S^2*X^2*im + 2*S^2*X*hf*i1^2*im^2 + 2*S^2*X*hf*i1*im^2 - S^2*X*hf*i1*im + 2*S^2*X*hf*im^2 - 2*S^2*X*hf*im + S^2*hf*i1*im + S^2*hf*im + 4*S*X^8*hf*i1^2*im^2 + 8*S*X^7*hf*i1^2*im^2 + 4*S*X^7*hf*i1*im^2 - 3*S*X^6*hf*i1^2*im^2 + 4*S*X^6*hf*i1*im^2 + 2*S*X^6*hf*i1*im + 4*S*X^6*hf*im^2 + 2*S*X^6*i1*im - 13*S*X^5*hf*i1^2*im^2 - 7*S*X^5*hf*i1*im^2 - 4*S*X^5*hf*i1*im + 2*S*X^5*hf*im + 5*S*X^5*i1*im + 2*S*X^5*im - 2*S*X^4*hf*i1^2*im^2 - 6*S*X^4*hf*i1*im^2 - 18*S*X^4*hf*i1*im - 7*S*X^4*hf*im^2 - 6*S*X^4*hf*im + 3*S*X^4*i1*im + 3*S*X^4*im + S*X^4 + 6*S*X^3*hf*i1^2*im^2 + 4*S*X^3*hf*i1*im^2 - 8*S*X^3*hf*i1*im + S*X^3*hf*im^2 - 12*S*X^3*hf*im - S*X^3*i1*im - S*X^3 + S*X^2*hf*i1^2*im^2 + 2*S*X^2*hf*i1*im^2 + 10*S*X^2*hf*i1*im + 3*S*X^2*hf*im^2 + 4*S*X^2*hf*im - S*X^2*i1*im - S*X^2*im - 4*S*X^2 - S*X*hf*i1^2*im^2 - S*X*hf*i1*im^2 + 4*S*X*hf*i1*im - S*X*hf*im^2 + 6*S*X*hf*im - S*X - 2*S*hf*i1*im - 2*S*hf*im + S - 6*X^7*hf*i1*im - 19*X^6*hf*i1*im - 6*X^6*hf*im - 11*X^5*hf*i1*im - 13*X^5*hf*im - 3*X^5 + 15*X^4*hf*i1*im + 2*X^4*hf*im - 8*X^4 + 12*X^3*hf*i1*im + 13*X^3*hf*im - 3*X^3 - 5*X^2*hf*i1*im - X^2*hf*im + 5*X^2 - 3*X*hf*i1*im - 4*X*hf*im + 2*X + hf*i1*im + hf*im - 1)) * hi1 + (-4*X^4*hf*i3*(X - 1)^2*(3*X - 1)*(S + 2*X^2 + X - 1)*(S^2*X^2*hf*im - S^2*X*hf*im - S^2*X*hf + 2*S*X^4*hf*im - S*X^3*hf*im - S*X^3*hf + S*X^3 - 2*S*X^2*hf*im - 3*S*X^2*hf + S*X^2 + S*X*hf*im - S*X*hf + S*hf - 3*X^4*hf - 5*X^3*hf + 2*X^2*hf + 3*X*hf - hf)) * him + (-4*X^4*hf*(X - 1)^2*(S^3*X*hf + 3*S^2*X^3*hf - S^2*X^3 + 4*S^2*X^2*hf - S^2*X^2 - S^2*hf + 2*S*X^5*hf - S*X^5 + 10*S*X^4*hf - 5*S*X^4 + 9*S*X^3*hf - 3*S*X^3 - 6*S*X^2*hf + 4*S*X^2 - 5*S*X*hf + 2*S*X + 2*S*hf - S + 6*X^6*hf - 3*X^6 + 13*X^5*hf - 5*X^5 - 2*X^4*hf + 5*X^4 - 13*X^3*hf + 8*X^3 + X^2*hf - 3*X^2 + 4*X*hf - 3*X - hf + 1)) * hi3 + (-X^4*(X - 1)^2*(2*S^3*X*hf + S^3*X + 6*S^2*X^3*hf + S^2*X^3 + 8*S^2*X^2*hf + 2*S^2*X^2 - 2*S^2*hf - S^2 + 4*S*X^5*hf + 20*S*X^4*hf + 18*S*X^3*hf + 3*S*X^3 - 12*S*X^2*hf + 2*S*X^2 - 10*S*X*hf - S*X + 4*S*hf + 12*X^6*hf + 26*X^5*hf + 3*X^5 - 4*X^4*hf + 8*X^4 - 26*X^3*hf + 3*X^3 + 2*X^2*hf - 5*X^2 + 8*X*hf - 2*X - 2*hf + 1)) * hhf + (-X^4*(X - 1)^2*(S*X + X^3 + 2*X^2 - 1)) * hS

lemma E3 : a0 * v = X * (a0 * v ^ 2 + bm + X * im * (a0 * v + bm)) := by
  refine mul_left_cancel₀ (Dne 6 1 3 1 2) ?_
  simp only [v, a0, bm]
  linear_combination (-4*S*X^6*hf*i1*i3*im^2*(X - 1)^3*(X + 1)*(3*X - 1)*(Q*X^3*hf*im + S*hf*im + 2*X^2*hf*im - X^2*im + X*hf*im - hf*im + 1)) * hQ + (-4*S*X^6*hf*i3*im^2*(X - 1)^3*(3*X - 1)*(S + 2*X^2 + X - 1)*(S*hf*im + 2*X^2*hf*im - X^2*im + X*hf*im - hf*im + 1)) * hi1 + (4*X^6*hf*i3*(3*X - 1)*(S^3*X^2*hf*im^2 - 2*S^3*X*hf*im^2 - S^3*X*hf*im + S^3*hf*im^2 + S^3*hf*im + S^3*hf + 4*S^2*X^4*hf*im^2 - S^2*X^4*im^2 - 6*S^2*X^3*hf*im^2 - 4*S^2*X^3*hf*im + 2*S^2*X^3*im^2 + S^2*X^3*im - 2*S^2*X^2*hf*im^2 + 2*S^2*X^2*hf*im + 4*S^2*X^2*hf - S^2*X^2*im^2 - S^2*X^2 + 6*S^2*X*hf*im^2 + 4*S^2*X*hf*im + 2*S^2*X*hf - 2*S^2*X*im - S^2*X - 2*S^2*hf*im^2 - 2*S^2*hf*im - 2*S^2*hf + S^2*im + S^2 + 4*S*X^6*hf*im^2 - S*X^6*im^2 - 4*S*X^5*hf*im^2 - 4*S*X^5*hf*im + 2*S*X^5*im^2 + 2*S*X^5*im - 7*S*X^4*hf*im^2 + 4*S*X^4*hf - 2*S*X^4 + 8*S*X^3*hf*im^2 + 7*S*X^3*hf*im + 4*S*X^3*hf - 2*S*X^3*im^2 - 5*S*X^3*im - 2*S*X^3 + 2*S*X^2*hf*im^2 - S*X^2*hf*im - 3*S*X^2*hf + S*X^2*im^2 + S*X^2*im + 3*S*X^2 - 4*S*X*hf*im^2 - 3*S*X*hf*im - 2*S*X*hf + 3*S*X*im + 2*S*X + S*hf*im^2 + S*hf*im + S*hf - S*im - S + 3*X^7*im^2 - 4*X^6*im^2 - 2*X^5*im^2 - 3*X^5*im + 4*X^4*im^2 + X^4*im + 3*X^4 - X^3*im^2 + 3*X^3*im + 2*X^3 - X^2*im - X^2)) * him + (-4*X^6*hf*(S^3*hf + 4*S^2*X^2*hf - S^2*X^2 + 2*S^2*X*hf - S^2*X - 2*S^2*hf + S^2 + 4*S*X^4*hf - 2*S*X^4 + 4*S*X^3*hf - 2*S*X^3 - 3*S*X^2*hf + 3*S*X^2 - 2*S*X*hf + 2*S*X + S*hf - S + 3*X^4 + 2*X^3 - X^2)) * hi3 + (-X^6*(2*S^3*hf + S^3 + 8*S^2*X^2*hf + 2*S^2*X^2 + 4*S^2*X*hf - 4*S^2*hf + 8*S*X^4*hf + 8*S*X^3*hf - 6*S*X^2*hf + 3*S*X^2 - 4*S*X*hf + 2*S*X + 2*S*hf - S + 6*X^4 + 4*X^3 - 2*X^2)) * hhf + (-X^6*(S + 2*X^2)) * hS

lemma E4 : bm * v = X * (a0 * v ^ 2 + bm * v + X * im * (a0 * v + bm)) := by
  refine mul_left_cancel₀ (Dne 6 1 3 1 2) ?_
  simp only [v, a0, bm]
  linear_combination (-4*X^6*hf*i3*im^3*(X - 1)^3*(X + 1)*(3*X - 1)*(Q*S*X^3*hf*i1 + S^2*hf*i1 + 2*S*X^2*hf*i1 - S*X^2*i1 + S*X*hf*i1 - S*X*hf - S*hf*i1 + S*hf - 3*X^2*hf + 4*X*hf - hf)) * hQ + (-4*S*X^6*hf*i3*im^3*(X - 1)^3*(3*X - 1)*(S + 2*X^2 + X - 1)*(S*hf + 2*X^2*hf - X^2 + X*hf - hf)) * hi1 + (4*X^6*hf*i3*(3*X - 1)*(X^2*im^2 - 2*X*im^2 - X*im + im^2 + im + 1)*(S^3*hf + 3*S^2*X^2*hf - S^2*X^2 + 2*S^2*X*hf - S^2*hf + 2*S*X^4*hf - S*X^4 + S*X^2*hf + S*X^2 + 2*S*X*hf - S*hf - 6*X^5*hf + 3*X^5 - X^4*hf + 2*X^4 + 10*X^3*hf - X^3 - 4*X*hf + hf)) * him + (-4*X^6*hf*(S^3*hf + 3*S^2*X^2*hf - S^2*X^2 + 2*S^2*X*hf - S^2*hf + 2*S*X^4*hf - S*X^4 + S*X^2*hf + S*X^2 + 2*S*X*hf - S*hf - 6*X^5*hf + 3*X^5 - X^4*hf + 2*X^4 + 10*X^3*hf - X^3 - 4*X*hf + hf)) * hi3 + (-X^6*(2*S^3*hf + S^3 + 6*S^2*X^2*hf + S^2*X^2 + 4*S^2*X*hf + 2*S^2*X - 2*S^2*hf - S^2 + 4*S*X^4*hf + 2*S*X^2*hf + 3*S*X^2 + 4*S*X*hf + 2*S*X - 2*S*hf - S - 12*X^5*hf - 2*X^4*hf + 3*X^4 + 20*X^3*hf + 8*X^3 - 8*X*hf - 4*X + 2*hf + 1)) * hhf + (-X^6*(S + X^2 + 2*X - 1)) * hS

lemma E5 : bm = X * (a0 * v + bm + X * im * (1 + a0 + b0)) := by
  refine mul_left_cancel₀ (Dne 3 1 2 1 1) ?_
  simp only [v, a0, b0, bm]
  linear_combination (-2*S*X^4*hf*i1*i3*im^2*(X - 1)^2*(X + 1)*(3*X - 1)) * hQ + (-2*X^4*i3*im^2*(X - 1)^2*(3*X - 1)*(S^2*hf + 3*S*X^2*hf - S*X^2 - S*hf + 6*X^4*hf + X^3*hf - 4*X^2*hf + X*hf)) * hi1 + (2*X^4*(3*X - 1)*(S^2*X*hf*i3*im - S^2*hf*i3*im - S^2*hf*i3 + 2*S*X^3*hf*i3*im - S*X^3*i3*im - 2*S*X^2*hf*i3*im - 2*S*X^2*hf*i3 + S*X^2*i3*im + S*X^2*i3 + 6*X^5*hf*i3*im - 8*X^4*hf*i3*im - 6*X^4*hf*i3 - X^3*hf*i3*im + 2*X^3*hf*i3 - X^3 + 7*X^2*hf*i3*im + 3*X^2*hf*i3 - 5*X*hf*i3*im - 4*X*hf*i3 + X + hf*i3*im + hf*i3)) * him + (2*X^4*(S^2*hf + 2*S*X^2*hf - S*X^2 + 6*X^4*hf - 2*X^3*hf - 3*X^2*hf + 4*X*hf - hf)) * hi3 + (X^4*(S^2 + 2*S*X^2 + 6*X^4 - 2*X^3 - 3*X^2 + 4*X - 1)) * hhf + (X^4) * hS

lemma E6 : a0 = X * (1 + a0 * v + b0 + X * im * (1 + a0 + b0)) := by
  refine mul_left_cancel₀ (Dne 3 1 2 1 1) ?_
  simp only [v, a0, b0]
  linear_combination (-2*S*X^4*hf*i1*i3*im^2*(X - 1)^2*(X + 1)*(3*X - 1)) * hQ + (-2*X^4*i3*im*(X - 1)^2*(3*X - 1)*(S^2*hf*im + 3*S*X^2*hf*im - S*X^2*im + S*X*hf - S*hf*im - S*hf + S + 6*X^4*hf*im + X^3*hf*im + 6*X^3*hf - 4*X^2*hf*im + X^2*hf + X*hf*im - 4*X*hf + hf)) * hi1 + (2*X^4*(3*X - 1)*(S^2*X*hf*i3*im - S^2*hf*i3*im - S^2*hf*i3 + 3*S*X^3*hf*i3*im - S*X^3*i3*im - 3*S*X^2*hf*i3*im - 2*S*X^2*hf*i3 + S*X^2*i3*im + S*X^2*i3 - S*X*hf*i3*im - 2*S*X*hf*i3 + S*X*i3 + S*hf*i3*im + 2*S*hf*i3 - S*i3 + 6*X^5*hf*i3*im - 5*X^4*hf*i3*im - 5*X^3*hf*i3*im - 6*X^3*hf*i3 - X^3 + 5*X^2*hf*i3*im - X^2*hf*i3 - X*hf*i3*im + 4*X*hf*i3 + X - hf*i3)) * him + (2*X^4*(S^2*hf + 2*S*X^2*hf - S*X^2 + 2*S*X*hf - S*X - 2*S*hf + S + 6*X^3*hf + X^2*hf - 4*X*hf + hf)) * hi3 + (X^4*(S^2 + 2*S*X^2 + 2*S*X - 2*S + 6*X^3 + X^2 - 4*X + 1)) * hhf + (X^4) * hS

lemma E7 : b0 = X * (1 + a0 + b0 + X * im * (a0 * u + b1)) := by
  refine mul_left_cancel₀ (Dne 3 2 2 1 1) ?_
  simp only [u, a0, b0, b1]
  linear_combination (2*X^3*hf*i1*i3*im*(X - 1)^2*(X + 1)^2*(3*X - 1)*(S*X^2*i1*im - S*X*i1*im + X^2 - 3*X + 1)) * hQ + (2*X^4*i3*im*(X - 1)^2*(3*X - 1)*(S^2*X^2*hf*i1*im + S^2*X*hf*im - S^2*hf*i1*im - S^2*hf*im + 2*S*X^4*hf*i1*im + S*X^3*hf*i1*im + 2*S*X^3*hf*im - 3*S*X^2*hf*i1*im - S*X^2*hf*im + S*X^2 - S*X*hf*i1*im - 2*S*X*hf*im - S*X*hf + S*X + S*hf*i1*im + S*hf*im - S*hf - 6*X^4*hf - 4*X^3*hf + 5*X^2*hf + 2*X*hf - hf)) * hi1 + (-2*X^4*i3*(X - 1)*(3*X - 1)*(S^2*X*hf*im - S^2*hf*im - S^2*hf + 2*S*X^3*hf*im - S*X^2*hf*im - 2*S*X^2*hf + S*X^2 - 2*S*X*hf*im - 2*S*X*hf + S*X + S*hf*im - 6*X^4*hf - 4*X^3*hf + 5*X^2*hf + 2*X*hf - hf)) * him + (-2*X^4*(X - 1)*(S^2*hf + 2*S*X^2*hf - S*X^2 + 2*S*X*hf - S*X + 6*X^4*hf + 4*X^3*hf - 5*X^2*hf - 2*X*hf + hf)) * hi3 + (-X^4*(X - 1)*(S^2 + 2*S*X^2 + 2*S*X + 6*X^4 + 4*X^3 - 5*X^2 - 2*X + 1)) * hhf + (-X^4*(X - 1)) * hS

lemma EK : (1 + a0 + b0) * im * (2 - 10 * X + 14 * X ^ 2 - 6 * X ^ 3) = 1 - 3 * X + S := by
  refine mul_left_cancel₀ (Dne 0 1 2 1 1) ?_
  simp only [a0, b0]
  linear_combination (-4*i3*im^2*(X - 1)^4*(3*X - 1)^2*(S*X*hf - S*X - S*hf + 6*X^3*hf + X^2*hf - 4*X*hf + hf)) * hi1 + (4*(X - 1)^2*(3*X - 1)^2*(S*X^2*hf*i3*im - S*X^2*i3*im - 2*S*X*hf*i3*im - S*X*hf*i3 + S*X*i3*im + S*X*i3 + S*hf*i3*im + S*hf*i3 + 6*X^4*hf*i3*im - 5*X^3*hf*i3*im - 6*X^3*hf*i3 - 5*X^2*hf*i3*im - X^2*hf*i3 - X^2 + 5*X*hf*i3*im + 4*X*hf*i3 - hf*i3*im - hf*i3 + 1)) * him + (4*(X - 1)^2*(3*X - 1)*(S*X*hf - S*X - S*hf + 6*X^3*hf + X^2*hf - 4*X*hf + hf)) * hi3 + (2*(X - 1)^2*(3*X - 1)*(S*X - S + 6*X^3 + X^2 - 4*X + 1)) * hhf

noncomputable def ΨA (d : ℤ) : ℚ⟦X⟧ := if 0 ≤ d then a0 * u ^ d.toNat else a0 * v ^ (-d).toNat
noncomputable def ΨB (d : ℤ) : ℚ⟦X⟧ :=
  if 1 ≤ d then b1 * u ^ (d - 1).toNat else if d = 0 then b0 else bm * v ^ (-d - 1).toNat
noncomputable def ΨC (d : ℤ) : ℚ⟦X⟧ := X * im * (δ d + ΨA d + ΨB d)

lemma ΨC_eq (d : ℤ) : ΨC d = X * (δ d + ΨA d + ΨB d + ΨC d) := by
  unfold ΨC; linear_combination (X * (δ d + ΨA d + ΨB d)) * him

lemma ΨA_zero : ΨA 0 = a0 := by simp [ΨA]
lemma ΨA_nn (k : ℕ) : ΨA (k : ℤ) = a0 * u ^ k := by
  rw [ΨA, if_pos (by omega)]; simp
lemma ΨA_pos (k : ℕ) : ΨA ((k : ℤ) + 1) = a0 * u ^ (k + 1) := by
  rw [ΨA, if_pos (by omega)]; congr 2
lemma ΨA_neg (k : ℕ) : ΨA (-((k : ℤ) + 1)) = a0 * v ^ (k + 1) := by
  rw [ΨA, if_neg (by omega)]; congr 2
lemma ΨB_zero : ΨB 0 = b0 := by simp [ΨB]
lemma ΨB_pos (k : ℕ) : ΨB ((k : ℤ) + 1) = b1 * u ^ k := by
  rw [ΨB, if_pos (by omega)]; congr 2; omega
lemma ΨB_neg (k : ℕ) : ΨB (-((k : ℤ) + 1)) = bm * v ^ k := by
  rw [ΨB, if_neg (by omega), if_neg (by omega)]; congr 2; omega
lemma δ_ne {d : ℤ} (h : d ≠ 0) : δ d = 0 := by simp [δ, h]
lemma δ_zero : δ 0 = 1 := by simp [δ]

lemma ΨA_eq (d : ℤ) : ΨA d = X * (δ d + ΨA (d - 1) + ΨB d + ΨC d) := by
  unfold ΨC
  rcases lt_trichotomy d 0 with hd | hd | hd
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = -((k : ℤ) + 1) := ⟨(-d - 1).toNat, by omega⟩
    subst hk
    rw [δ_ne (by omega), ΨA_neg, ΨB_neg,
      show -((k : ℤ) + 1) - 1 = -(((k + 1 : ℕ) : ℤ) + 1) by push_cast; ring, ΨA_neg]
    linear_combination v ^ k * E3
  · subst hd
    rw [δ_zero, ΨA_zero, ΨB_zero, show (0 : ℤ) - 1 = -(((0 : ℕ) : ℤ) + 1) by simp, ΨA_neg]
    linear_combination E6
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = (k : ℤ) + 1 := ⟨(d - 1).toNat, by omega⟩
    subst hk
    rw [δ_ne (by omega), ΨA_pos, ΨB_pos, show (k : ℤ) + 1 - 1 = (k : ℤ) by ring, ΨA_nn]
    linear_combination u ^ k * E1

lemma ΨB_eq (d : ℤ) : ΨB d = X * (δ d + ΨA d + ΨB d + ΨC (d + 1)) := by
  unfold ΨC
  rcases lt_trichotomy d 0 with hd | hd | hd
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = -((k : ℤ) + 1) := ⟨(-d - 1).toNat, by omega⟩
    subst hk
    rw [δ_ne (by omega), ΨA_neg, ΨB_neg]
    rcases k with _ | k
    · rw [show -(((0 : ℕ) : ℤ) + 1) + 1 = 0 by simp, δ_zero, ΨA_zero, ΨB_zero]
      linear_combination E5
    · rw [show -(((k + 1 : ℕ) : ℤ) + 1) + 1 = -((k : ℤ) + 1) by push_cast; ring,
        δ_ne (by omega), ΨA_neg, ΨB_neg]
      linear_combination v ^ k * E4
  · subst hd
    rw [δ_zero, ΨA_zero, ΨB_zero, show (0 : ℤ) + 1 = ((0 : ℕ) : ℤ) + 1 by simp,
      δ_ne (by simp), ΨA_pos, ΨB_pos]
    linear_combination E7
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = (k : ℤ) + 1 := ⟨(d - 1).toNat, by omega⟩
    subst hk
    rw [δ_ne (by omega), ΨA_pos, ΨB_pos, show (k : ℤ) + 1 + 1 = ((k + 1 : ℕ) : ℤ) + 1 by
      push_cast; ring, δ_ne (by omega), ΨA_pos, ΨB_pos]
    linear_combination u ^ k * E2

lemma SA_eq_Ψ (d : ℤ) : SA d = ΨA d ∧ SB d = ΨB d ∧ SC d = ΨC d := by
  have := uniq (fun d => SA d - ΨA d) (fun d => SB d - ΨB d) (fun d => SC d - ΨC d)
    (fun d => by linear_combination SA_eq d - ΨA_eq d)
    (fun d => by linear_combination SB_eq d - ΨB_eq d)
    (fun d => by linear_combination SC_eq d - ΨC_eq d) d
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2.1, sub_eq_zero.1 this.2.2⟩

noncomputable def Dn : ℚ⟦X⟧ := 2 - 10 * X + 14 * X ^ 2 - 6 * X ^ 3
noncomputable def Di : ℚ⟦X⟧ := Dn⁻¹
lemma hD1 : Dn * Di = 1 := PowerSeries.mul_inv_cancel _ (by simp [Dn, ← map_ofNat C])

lemma key : (1 + a0 + b0) * im = (1 - 3 * X + S) * Di := by
  have e := EK
  calc (1 + a0 + b0) * im = (1 + a0 + b0) * im * (Dn * Di) := by rw [hD1, mul_one]
    _ = ((1 + a0 + b0) * im * (2 - 10 * X + 14 * X ^ 2 - 6 * X ^ 3)) * Di := by
        rw [Dn]; ring
    _ = _ := by rw [e]

theorem count_eq_a (n : ℕ) : (count n : ℚ) = a n := by
  have hT : (1 : ℚ⟦X⟧) + SA 0 + SB 0 + SC 0 = (1 + a0 + b0) * im := by
    rw [(SA_eq_Ψ 0).1, (SA_eq_Ψ 0).2.1, (SA_eq_Ψ 0).2.2, ΨC, ΨA_zero, ΨB_zero, δ_zero]
    linear_combination (-(1 + a0 + b0)) * him
  have := congrArg (coeff n) hT
  have key' := key
  simp only [Di, Dn] at key'
  rw [a, ← key', ← this, count_eq]
  simp only [map_add, coeff_one, SA, SB, SC, coeff_mk]
  push_cast; split_ifs <;> simp

end GF

end OMA.P_oeis_a211278_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a211278_c2.main :=
  ⟨OMA.P_oeis_a211278_c2.count_eq_a, OMA.P_oeis_a211278_c2.Parent.rec_a⟩
