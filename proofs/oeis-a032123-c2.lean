import OMAStatements.S_oeis_a032123_c2
import Mathlib

/-!
Proof for A032123 on reversible strings of 2n beads with n black beads.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. `Lw L` lists the boolean lists of length L; those with r entries true number
binomial(L, r) (`card_words`). `Pw L` lists the palindromes of length L from the outside in
(`mem_Pw`); those of length 2k with r entries true number binomial(k, r / 2) for r even and 0
otherwise (`card_pal_even`). Among the strings of length 2n with n black beads, reversal swaps
those smaller than their reversal with those larger, so 2 a(n) = binomial(2n, n) + (binomial(n,
n/2) if n is even) (`count_formula`, Burnside's lemma for reversal). The central binomial series
B satisfies (1 - 4x) B' = 2 B (`hB`), so B^2 (1 - 4x) has derivative 0 and is 1 (`hBB`); hence
T B = 1 and W E = 1 for the square roots T, W with constant term 1, E = B(x^2) (`TB`, `WE`, since
a power series whose square is 1 and whose constant term is 1 is 1), and 2 G = B + E for the g.f.
G of the count (`G_eq`), which gives van Hoeij's g.f. (`gf`). Mathar's recurrence follows from the
former edition's proof, kept below word for word, applied to T = B⁻¹, W = E⁻¹ and G.
-/

namespace P123
open OMA.S_oeis_a032123_c2

/-- All lists of booleans of length `L`. -/
def Lw : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => (Lw L).image (List.cons false) ∪ (Lw L).image (List.cons true)

lemma mem_Lw : ∀ (L : ℕ) (l : List Bool), l ∈ Lw L ↔ l.length = L
  | 0, l => by simp [Lw, List.length_eq_zero_iff]
  | L + 1, l => by
    simp only [Lw, Finset.mem_union, Finset.mem_image, mem_Lw L]
    constructor
    · rintro (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩) <;> simp [h]
    · intro h
      match l, h with
      | x :: t, h =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        cases x
        · exact Or.inl ⟨t, h, rfl⟩
        · exact Or.inr ⟨t, h, rfl⟩

lemma cf (l : List Bool) : (false :: l).count true = l.count true := by simp [List.count_cons]

lemma ct (l : List Bool) : (true :: l).count true = l.count true + 1 := by simp [List.count_cons]

lemma card_words : ∀ (L r : ℕ), ((Lw L).filter (fun l => l.count true = r)).card = L.choose r
  | 0, 0 => by decide
  | 0, r + 1 => by simp [Lw, Finset.filter_singleton]
  | L + 1, r => by
    rw [Lw, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
      Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective,
      Finset.card_image_of_injective _ List.cons_injective]
    · simp only [cf, ct]
      cases r with
      | zero => simp [card_words L 0]
      | succ r =>
        simp only [Nat.add_right_cancel_iff]
        rw [card_words L (r + 1), card_words L r, Nat.choose_succ_succ' L r]
        ring
    · rw [Finset.disjoint_left]
      intro l h1 h2
      simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
      obtain ⟨⟨t, -, rfl⟩, -⟩ := h1
      obtain ⟨⟨s, -, hs⟩, -⟩ := h2
      simp at hs

/-- The palindromes of length `L`, built from the outside in. -/
def Pw : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false], [true]}
  | L + 2 => (Pw L).image (fun p => false :: (p ++ [false])) ∪
      (Pw L).image (fun p => true :: (p ++ [true]))

lemma mem_Pw : ∀ (L : ℕ) (l : List Bool), l ∈ Pw L ↔ l.length = L ∧ l.reverse = l
  | 0, l => by
    simp only [Pw, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact h
  | 1, l => by
    simp only [Pw, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro ⟨h, -⟩
      match l, h with
      | [x], _ => cases x <;> simp
  | L + 2, l => by
    simp only [Pw, Finset.mem_union, Finset.mem_image, mem_Pw L]
    constructor
    · rintro (⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨p, ⟨h1, h2⟩, rfl⟩) <;> simp [h1, h2]
    · rintro ⟨h1, h2⟩
      match l, h1, h2 with
      | x :: t, h1, h2 =>
        have hne : t ≠ [] := by rintro rfl; simp at h1
        obtain ⟨t', y, rfl⟩ : ∃ t' y, t = t' ++ [y] :=
          ⟨t.dropLast, t.getLast hne, (List.dropLast_append_getLast hne).symm⟩
        · have e : (x :: (t' ++ [y])).reverse = y :: (t'.reverse ++ [x]) := by simp
          rw [e] at h2
          obtain ⟨hyx, h3⟩ := List.cons.inj h2
          subst hyx
          have h4 : t'.reverse = t' := List.append_cancel_right h3
          have h5 : t'.length = L := by simp at h1; omega
          cases y
          · exact Or.inl ⟨t', ⟨h5, h4⟩, rfl⟩
          · exact Or.inr ⟨t', ⟨h5, h4⟩, rfl⟩

lemma wrap_inj (x : Bool) : Function.Injective (fun p : List Bool => x :: (p ++ [x])) := by
  intro p q h
  simp only [List.cons.injEq, true_and] at h
  exact List.append_cancel_right h

lemma wf (p : List Bool) : (false :: (p ++ [false])).count true = p.count true := by
  simp [List.count_cons, List.count_append]

lemma wt (p : List Bool) : (true :: (p ++ [true])).count true = p.count true + 2 := by
  simp [List.count_cons, List.count_append]

lemma card_pal_even : ∀ (k r : ℕ), ((Pw (2 * k)).filter (fun l => l.count true = r)).card =
    if Even r then k.choose (r / 2) else 0
  | 0, r => by
    rcases r with _ | _ | r
    · decide
    · decide
    · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < (r + 2) / 2)]
      simp [Pw, Finset.filter_singleton]
  | k + 1, r => by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Pw, Finset.filter_union,
      Finset.card_union_of_disjoint, Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injective _ (wrap_inj false),
      Finset.card_image_of_injective _ (wrap_inj true)]
    · simp only [wf, wt]
      rcases r with _ | _ | r
      · simp [card_pal_even k 0]
      · simp [card_pal_even k 1]
      · simp only [Nat.add_right_cancel_iff]
        rw [card_pal_even k (r + 2), card_pal_even k r]
        have he : Even (r + 2) ↔ Even r := by
          constructor
          · rintro ⟨c, hc⟩; exact ⟨c - 1, by omega⟩
          · rintro ⟨c, hc⟩; exact ⟨c + 1, by omega⟩
        by_cases hr : Even r
        · rw [if_pos (he.mpr hr), if_pos hr, if_pos (he.mpr hr),
            show (r + 2) / 2 = r / 2 + 1 by omega, Nat.choose_succ_succ' k (r / 2)]
          ring
        · rw [if_neg (fun h => hr (he.mp h)), if_neg hr, if_neg (fun h => hr (he.mp h))]
    · rw [Finset.disjoint_left]
      intro l h1 h2
      simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
      obtain ⟨⟨t, -, rfl⟩, -⟩ := h1
      obtain ⟨⟨s, -, hs⟩, -⟩ := h2
      simp at hs

lemma count_formula (n : ℕ) :
    2 * a n = (2 * n).choose n + if Even n then n.choose (n / 2) else 0 := by
  classical
  set m := 2 * n with hm
  set S := (Lw m).filter (fun l => l.count true = n) with hS
  have hSc : S.card = m.choose n := card_words m n
  have memS : ∀ l, l ∈ S ↔ l.length = m ∧ l.count true = n := by
    intro l; rw [hS, Finset.mem_filter, mem_Lw]
  have hP : (S.filter (fun l => l.reverse = l)).card =
      if Even n then n.choose (n / 2) else 0 := by
    have e : S.filter (fun l => l.reverse = l) =
        (Pw (2 * n)).filter (fun l => l.count true = n) := by
      ext l
      simp only [Finset.mem_filter, memS, mem_Pw]
      tauto
    rw [e, card_pal_even]
  have hrev : ∀ l, l ∈ S → l.reverse ∈ S := by
    intro l hl
    rw [memS] at hl ⊢
    exact ⟨by rw [List.length_reverse]; exact hl.1, by rw [List.count_reverse]; exact hl.2⟩
  have pair : (S.filter (fun l => l < l.reverse)).card =
      (S.filter (fun l => l.reverse < l)).card := by
    apply Finset.card_nbij' List.reverse List.reverse
    · intro l hl
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hl ⊢
      exact ⟨hrev l hl.1, by rw [List.reverse_reverse]; exact hl.2⟩
    · intro l hl
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hl ⊢
      exact ⟨hrev l hl.1, by rw [List.reverse_reverse]; exact hl.2⟩
    · intro l _; exact List.reverse_reverse l
    · intro l _; exact List.reverse_reverse l
  have split1 := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun l : List Bool => l ≤ l.reverse)
  have hle : S.filter (fun l => l ≤ l.reverse) =
      S.filter (fun l => l < l.reverse) ∪ S.filter (fun l => l.reverse = l) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, le_of_lt h2⟩
      · exact ⟨h1, le_of_eq h2.symm⟩
  have hgt : S.filter (fun l => ¬ l ≤ l.reverse) = S.filter (fun l => l.reverse < l) := by
    ext l
    simp only [Finset.mem_filter, not_le]
  have hdisj : Disjoint (S.filter (fun l => l < l.reverse)) (S.filter (fun l => l.reverse = l)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h2.2] at h1
    exact lt_irrefl _ h1.2
  have hcount : a n = (S.filter (fun l => l ≤ l.reverse)).card := by
    have : {l : List Bool | l.length = 2 * n ∧ l.count true = n ∧ l ≤ l.reverse} =
        ↑(S.filter (fun l => l ≤ l.reverse)) := by
      ext l
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, memS, and_assoc]
      exact Iff.rfl
    rw [a, this, Set.ncard_coe_finset]
  rw [hgt, hle, Finset.card_union_of_disjoint hdisj] at split1
  rw [hcount, hle, Finset.card_union_of_disjoint hdisj, ← hSc, ← hP, ← split1, pair]
  ring

/-! ### The former edition's proof of Mathar's recurrence

The following is the former edition's proof (by @ivillar, site PR 24150, shortened by
@Cameron-Lyons, PR 182099, @Ixionnyu, PR 384202, and @czm111111, PR 379880, as merged on main),
stated for any power series G with 2 T W G = W + T. -/

open PowerSeries

noncomputable abbrev D := d⁄dX ℚ

lemma reciprocal (T U R : ℚ⟦X⟧) (i : T*U = 1) (s : T^2 = R) :
    2*R*D U + U*D R = 0 := by
  have h := congrArg D i
  rw [← s]
  simp at h ⊢
  linear_combination 2*T*h

theorem pmain : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X →
    coeff 0 T = 1 →
    W ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 W = 1 →
    2 * T * W * G = W + T →
    coeff 0 G = 1 →
    ∀ n : ℕ, 5 ≤ n →
      (-(n : ℚ) + (n : ℚ) ^ 2) * coeff n G + (-8 + 14 * (n : ℚ) - 6 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (76 - 56 * (n : ℚ) + 8 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-152 + 40 * (n : ℚ) + 8 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (-480 + 304 * (n : ℚ) - 48 * (n : ℚ) ^ 2) * coeff (n - 4) G + (1152 - 544 * (n : ℚ) + 64 * (n : ℚ) ^ 2) * coeff (n - 5) G = 0 := by
  intro T W G s a t b g _ n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  rw [coeff_zero_eq_constantCoeff_apply] at a b
  let U := T⁻¹
  let V := W⁻¹
  have i : T*U = 1 := PowerSeries.mul_inv_cancel _ (by simp [a])
  have j : W*V = 1 := PowerSeries.mul_inv_cancel _ (by simp [b])
  have e : U+V = 2*G := by
    apply mul_left_cancel₀ (show T*W ≠ 0 by
      intro z
      simpa [a,b] using congrArg constantCoeff z)
    linear_combination W*i + T*j - g
  have h := reciprocal T U _ i s
  have l := reciprocal W V _ j t
  have m := congrArg D h
  have p := congrArg D l
  have q : (1-4*X)*(1-4*X^2)*(1-2*X+4*X^2)*(2*D (D (U+V))) +
      (-4-16*X+96*X^2-128*X^3+160*X^4)*(2*D (U+V)) +
      (-4+40*X-32*X^2+32*X^3)*(2*(U+V)) = 0 := by
    simp [← map_ofNat C] at h l m p ⊢
    simp only [map_ofNat] at h l m p ⊢
    linear_combination (1-2*X+4*X^2)*((1-4*X^2)*m+(1-4*X)*p) +
      (2-20*X+16*X^2-16*X^3)*h + (-4-4*X+8*X^2)*l
  have c := congrArg (coeff (k+3)) q
  rcases k with _|_|k <;>
    simp [e, -coeff_zero_eq_constantCoeff, coeff_zero_X_mul, ← map_ofNat C, add_mul, sub_mul, pow_succ,
      mul_assoc, coeff_succ_X_mul, coeff_derivative] at c ⊢ <;>
    linear_combination c/4

open PowerSeries

/-- The central binomial series, 1/sqrt(1 - 4x). -/
noncomputable def B : ℚ⟦X⟧ := PowerSeries.mk fun n => (n.centralBinom : ℚ)

/-- The central binomial series at x^2, 1/sqrt(1 - 4x^2). -/
noncomputable def E : ℚ⟦X⟧ := expand 2 two_ne_zero B

lemma hB : (1 - 4 * X) * d⁄dX ℚ B = 2 * B := by
  have e : (1 - 4 * X) * d⁄dX ℚ B = d⁄dX ℚ B - C (4 : ℚ) * (X * d⁄dX ℚ B) := by
    rw [map_ofNat]; ring
  have e2 : (2 : ℚ⟦X⟧) * B = C (2 : ℚ) * B := by rw [map_ofNat]
  rw [e, e2]
  ext n
  rcases n with _ | n
  · simp [B, coeff_derivative, Nat.centralBinom, coeff_zero_X_mul, -coeff_zero_eq_constantCoeff]
  · rw [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C_mul, coeff_derivative, coeff_derivative]
    simp only [B, coeff_mk]
    have h := Nat.succ_mul_centralBinom_succ (n + 1)
    have h' : ((n + 1 + 1 : ℕ) : ℚ) * ((n + 1 + 1).centralBinom : ℚ) =
        2 * (2 * ((n + 1 : ℕ) : ℚ) + 1) * ((n + 1).centralBinom : ℚ) := by exact_mod_cast h
    push_cast at h' ⊢
    linear_combination h'

lemma D_zero (F : ℚ⟦X⟧) (h : d⁄dX ℚ F = 0) : F = C (coeff 0 F) := by
  ext n
  rcases n with _ | n
  · simp
  · have := congrArg (coeff n) h
    rw [coeff_derivative, map_zero] at this
    rw [coeff_C, if_neg (by omega)]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_right hn

lemma hBB : B ^ 2 * (1 - 4 * X) = 1 := by
  have hd : d⁄dX ℚ (B ^ 2 * (1 - 4 * X)) = 0 := by
    have h1 : d⁄dX ℚ (1 - 4 * X : ℚ⟦X⟧) = -4 := by
      rw [show (1 - 4 * X : ℚ⟦X⟧) = 1 - C (4 : ℚ) * X by rw [map_ofNat], map_sub,
        Derivation.map_one_eq_zero, Derivation.leibniz, derivative_C, derivative_X]
      simp [map_ofNat]
    rw [Derivation.leibniz, Derivation.leibniz_pow, h1]
    simp only [smul_eq_mul]
    linear_combination (2 * B) * hB
  rw [D_zero _ hd]
  simp [B, coeff_zero_eq_constantCoeff]

lemma sqrt_one (P : ℚ⟦X⟧) (h : P ^ 2 = 1) (h0 : coeff 0 P = 1) : P = 1 := by
  have e : (P - 1) * (P + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h1 | h1
  · linear_combination h1
  · exfalso
    have := congrArg (coeff 0) h1
    rw [map_add, h0, coeff_one, if_pos rfl, map_zero] at this
    norm_num at this

lemma coeff0_B : coeff 0 B = 1 := by simp [B]

lemma coeff0_E : coeff 0 E = 1 := by simp [E, coeff_expand, coeff0_B]

lemma TB (T : ℚ⟦X⟧) (hT : T ^ 2 = 1 - 4 * X) (h0 : coeff 0 T = 1) : T * B = 1 := by
  apply sqrt_one
  · rw [mul_pow, hT]; linear_combination hBB
  · rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff, h0, coeff0_B,
      one_mul]

lemma hEE : E ^ 2 * (1 - 4 * X ^ 2) = 1 := by
  have := congrArg (expand 2 two_ne_zero) hBB
  rw [map_mul, map_pow, map_sub, map_one, map_mul, map_ofNat, expand_X] at this
  exact this

lemma WE (W : ℚ⟦X⟧) (hW : W ^ 2 = 1 - 4 * X ^ 2) (h0 : coeff 0 W = 1) : W * E = 1 := by
  apply sqrt_one
  · rw [mul_pow, hW]; linear_combination hEE
  · rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff, h0, coeff0_E,
      one_mul]

lemma G_eq : 2 * PowerSeries.mk (fun n => (a n : ℚ)) = B + E := by
  rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) by rw [map_ofNat]]
  ext n
  rw [coeff_C_mul, coeff_mk, map_add, E, coeff_expand, B, coeff_mk, coeff_mk]
  have h := count_formula n
  have h' : (2 * a n : ℚ) = ((2 * n).choose n : ℚ) + ((if Even n then n.choose (n / 2) else 0 : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [h', Nat.centralBinom_eq_two_mul_choose]
  by_cases hn : Even n
  · rw [if_pos hn, if_pos (even_iff_two_dvd.mp hn), Nat.centralBinom_eq_two_mul_choose,
      Nat.two_mul_div_two_of_even hn]
  · rw [if_neg hn, if_neg (fun h => hn (even_iff_two_dvd.mpr h))]
    simp

lemma gf (T W : ℚ⟦X⟧) (hT : T ^ 2 = 1 - 4 * X) (hT0 : coeff 0 T = 1)
    (hW : W ^ 2 = 1 - 4 * X ^ 2) (hW0 : coeff 0 W = 1) :
    2 * T * W * PowerSeries.mk (fun n => (a n : ℚ)) = W + T := by
  linear_combination (T * W) * G_eq + W * TB T hT hT0 + T * WE W hW hW0

end P123

open P123 OMA.S_oeis_a032123_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a032123_c2.main := by
  refine ⟨fun T W hT hT0 hW hW0 => gf T W hT hT0 hW hW0, fun n hn => ?_⟩
  have hBu : constantCoeff B ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff0_B]; norm_num
  have hEu : constantCoeff E ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff0_E]; norm_num
  have iT : B⁻¹ * B = 1 := PowerSeries.inv_mul_cancel _ hBu
  have iW : E⁻¹ * E = 1 := PowerSeries.inv_mul_cancel _ hEu
  have hT : (B⁻¹) ^ 2 = 1 - 4 * X := by
    linear_combination (-(B⁻¹) ^ 2) * hBB + (1 - 4 * X) * (B⁻¹ * B + 1) * iT
  have hW : (E⁻¹) ^ 2 = 1 - 4 * X ^ 2 := by
    linear_combination (-(E⁻¹) ^ 2) * hEE + (1 - 4 * X ^ 2) * (E⁻¹ * E + 1) * iW
  have hT0 : coeff 0 B⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_inv, ← coeff_zero_eq_constantCoeff, coeff0_B,
      inv_one]
  have hW0 : coeff 0 E⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_inv, ← coeff_zero_eq_constantCoeff, coeff0_E,
      inv_one]
  have hG := gf _ _ hT hT0 hW hW0
  have hG0 : coeff 0 (PowerSeries.mk fun n => (a n : ℚ)) = 1 := by
    rw [coeff_mk]
    have := count_formula 0
    simp at this
    have h1 : a 0 = 1 := by omega
    rw [h1]; norm_num
  have := pmain _ _ _ hT hT0 hW hW0 hG hG0 n hn
  simpa only [coeff_mk] using this
