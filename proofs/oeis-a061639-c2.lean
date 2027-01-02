import OMAStatements.S_oeis_a061639_c2
import Mathlib

-- Source: https://oeis.org/A061639
-- Credit: R. J. Mathar; Goulden and Jackson; Paul Barry; Peter Bala
-- Credit: completing edition by @pankajarm; former edition by @vivanpoddar and @romechenko
-- Credit: @faddat

namespace OMA.P_oeis_a061639_c2
open OMA.S_oeis_a061639_c2 OMA.S_oeis_a061639_c2.OTree PowerSeries
open Classical

noncomputable def forests : ℕ → Finset (List OTree)
  | 0 => {[]}
  | n + 1 => (Finset.range (n + 1)).attach.biUnion fun k =>
      ((forests k.1) ×ˢ (forests (n - k.1))).image fun p => node p.1 :: p.2
termination_by n => n
decreasing_by
  all_goals
    have := Finset.mem_range.1 k.2
    omega

lemma mem_forests (n : ℕ) (l : List OTree) : l ∈ forests n ↔ fEdges l = n := by
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases n with
    | zero =>
      cases l with
      | nil => simp [forests, fEdges]
      | cons t l => simp [forests, fEdges]
    | succ n =>
      rw [forests]
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨k, hk⟩, c, l', ⟨hc, hl⟩, rfl⟩
        have := Finset.mem_range.1 hk
        rw [ih k (by omega)] at hc
        rw [ih (n - k) (by omega)] at hl
        simp [fEdges, edges]; omega
      · intro h
        cases l with
        | nil => simp [fEdges] at h
        | cons t l' =>
          obtain ⟨c⟩ := t
          simp [fEdges, edges] at h
          refine ⟨⟨fEdges c, Finset.mem_range.2 (by omega)⟩, c, l', ⟨?_, ?_⟩, rfl⟩
          · exact (ih (fEdges c) (by omega) c).2 rfl
          · exact (ih (n - fEdges c) (by omega) l').2 (by omega)

lemma sum_forests_succ {R : Type*} [AddCommMonoid R] (g : List OTree → R) (n : ℕ) :
    ∑ l ∈ forests (n + 1), g l =
      ∑ k ∈ Finset.range (n + 1), ∑ c ∈ forests k, ∑ l ∈ forests (n - k), g (node c :: l) := by
  rw [forests, Finset.sum_biUnion]
  · rw [← Finset.sum_attach (Finset.range (n + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_image, Finset.sum_product]
    rintro ⟨c1, l1⟩ _ ⟨c2, l2⟩ _ h
    simp only [List.cons.injEq, node.injEq] at h
    rw [h.1, h.2]
  · intro k1 _ k2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at h1 h2
    obtain ⟨c1, l1, ⟨hc1, _⟩, rfl⟩ := h1
    obtain ⟨c2, l2, ⟨hc2, _⟩, he⟩ := h2
    simp only [List.cons.injEq, node.injEq] at he
    rw [he.1, mem_forests] at hc2
    rw [mem_forests] at hc1
    exact hne (Subtype.ext (hc1.symm.trans hc2))

lemma ncard_trees (n : ℕ) (Q : OTree → Prop) :
    Set.ncard {t : OTree | t.edges = n ∧ Q t} = ∑ c ∈ forests n, if Q (node c) then 1 else 0 := by
  have : {t : OTree | t.edges = n ∧ Q t} = ↑(((forests n).filter fun c => Q (node c)).image node) := by
    ext t
    obtain ⟨c⟩ := t
    simp [edges, mem_forests]
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun x y h => by cases h; rfl),
    Finset.card_filter]

lemma nil_mem_forests (n : ℕ) : [] ∈ forests n ↔ n = 0 := by
  rw [mem_forests]; simp [fEdges, eq_comm]

lemma sum_single (f : List OTree → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (if l = [] then f c else 0) = ∑ c ∈ forests n, f c := by
  have h1 : ∀ k ∈ Finset.range (n + 1), (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (if l = [] then f c else 0)) = if k = n then ∑ c ∈ forests k, f c else 0 := by
    intro k hk
    have := Finset.mem_range.1 hk
    simp only [Finset.sum_ite_eq', nil_mem_forests]
    by_cases h : k = n
    · simp [h]
    · have : n - k ≠ 0 := by omega
      simp [h, this]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range (n + 1)) n,
    if_pos (Finset.self_mem_range_succ n)]

noncomputable def ind (p : Prop) : ℚ := if p then 1 else 0

noncomputable def Fg (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (FEvery NoOneOne c)
noncomputable def Tg (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (Every NoOneOne (node c))
noncomputable def Bg (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (Every NoOneOne (node c) ∧ c.length = 1)
noncomputable def Eg (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (FEvery NoOneOne c ∧ ¬ NoOneOne c)

lemma ind_and_not (p q : Prop) : ind p = ind (q ∧ p) + ind (p ∧ ¬ q) := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma Fg_zero : Fg 0 = 1 := by
  rw [Fg, forests, Finset.sum_singleton, ind, if_pos]
  simp [FEvery]

lemma Fg_succ (n : ℕ) : Fg (n + 1) = ∑ k ∈ Finset.range (n + 1), Tg k * Fg (n - k) := by
  rw [Fg, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Tg, Fg, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [FEvery]
  unfold ind
  split_ifs <;> simp_all

lemma Tg_eq (n : ℕ) : Tg n = Fg n - Eg n := by
  rw [Tg, Fg, Eg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Every]
  rw [ind_and_not (FEvery NoOneOne c) (NoOneOne c)]
  ring

lemma NoOneOne_cons (t : OTree) (l : List OTree) :
    ¬ NoOneOne (t :: l) ↔ l = [] ∧ outdeg t = 1 := by
  cases l <;> simp [NoOneOne]

lemma Eg_zero : Eg 0 = 0 := by
  simp [Eg, forests, ind, FEvery, NoOneOne]

lemma Eg_succ (n : ℕ) : Eg (n + 1) = Bg n := by
  rw [Eg, sum_forests_succ, Bg, ← sum_single]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [FEvery, NoOneOne_cons, outdeg]
  by_cases hl : l = []
  · subst hl; simp [ind, FEvery]
  · simp [ind, hl]

lemma Bg_zero : Bg 0 = 0 := by simp [Bg, forests, ind]

lemma Bg_succ (n : ℕ) : Bg (n + 1) = Tg n - Bg n := by
  rw [Bg, sum_forests_succ, Tg, Bg, ← Finset.sum_sub_distrib, ← sum_single]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = []
  · subst hl
    simp only [Every, FEvery]
    have e : NoOneOne [node c] ↔ ¬ c.length = 1 := by simp [NoOneOne, outdeg]
    rw [e]
    unfold ind
    by_cases h1 : c.length = 1 <;> by_cases h2 : NoOneOne c ∧ FEvery NoOneOne c <;>
      simp [h1, h2]
  · simp only [if_neg hl, ind]
    rw [if_neg]
    rintro ⟨_, h⟩
    cases l with
    | nil => exact hl rfl
    | cons _ _ => simp at h

lemma a_zero : (a 0 : ℚ) = 0 := by
  have : {t : OTree | t.edges = 0 ∧ ∃ s : OTree, t = node [s] ∧ s.Every NoOneOne} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro h ⟨s, rfl, _⟩
    simp [edges, fEdges] at h
  simp [a, this]

lemma a_succ (n : ℕ) : (a (n + 1) : ℚ) = Tg n := by
  have : {t : OTree | t.edges = n + 1 ∧ ∃ s : OTree, t = node [s] ∧ s.Every NoOneOne} =
      (fun s => node [s]) '' {s : OTree | s.edges = n ∧ s.Every NoOneOne} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h, s, rfl, hs⟩
      simp [edges, fEdges] at h
      exact ⟨s, ⟨by omega, hs⟩, rfl⟩
    · rintro ⟨s, ⟨h, hs⟩, rfl⟩
      exact ⟨by simp [edges, fEdges, h], s, rfl, hs⟩
  rw [a, this, Set.ncard_image_of_injective _ (fun x y h => by
      simp only [node.injEq, List.cons.injEq, and_true] at h; exact h),
    ncard_trees n (fun s => s.Every NoOneOne), Tg]
  simp [ind]

lemma mk_conv (f g h : ℕ → ℚ) (h0 : h 0 = 1)
    (hs : ∀ n, h (n + 1) = ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) :
    PowerSeries.mk h = 1 + X * (PowerSeries.mk f * PowerSeries.mk g) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    exact hs n

lemma mk_shift (f h : ℕ → ℚ) (h0 : h 0 = 0) (hs : ∀ n, h (n + 1) = f n) :
    PowerSeries.mk h = X * PowerSeries.mk f := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [h0]
  | succ n => rw [coeff_succ_X_mul]; simp only [coeff_mk]; exact hs n

noncomputable def Fs : ℚ⟦X⟧ := PowerSeries.mk Fg
noncomputable def As : ℚ⟦X⟧ := PowerSeries.mk Tg
noncomputable def Bs : ℚ⟦X⟧ := PowerSeries.mk Bg
noncomputable def Es : ℚ⟦X⟧ := PowerSeries.mk Eg

lemma Fs_eq : Fs = 1 + X * (As * Fs) := mk_conv _ _ _ Fg_zero Fg_succ
lemma Es_eq : Es = X * Bs := mk_shift _ _ Eg_zero Eg_succ
lemma Bs_eq : Bs = X * (As - Bs) := by
  have h1 := mk_shift (fun n => Tg n - Bg n) Bg Bg_zero Bg_succ
  have h2 : PowerSeries.mk (fun n => Tg n - Bg n) = As - Bs := by
    ext n; simp [As, Bs]
  rwa [h2] at h1
lemma As_eq : As = Fs - Es := by
  ext n; simp [As, Fs, Es, Tg_eq]

lemma key : (1 + X + X ^ 2) * As * (1 - X * As) = 1 + X := by
  have hA := As_eq
  rw [Es_eq] at hA
  linear_combination (1 + X) * (1 - X * As) * hA + (1 + X) * Fs_eq - X * (1 - X * As) * Bs_eq

theorem hR1 : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])

theorem S_sq : S ^ 2 = R := by
  rw [S, ← coe_substAlgHom hR1, ← map_pow, sq, ← PowerSeries.binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

theorem S_const : constantCoeff S = 1 := by
  have h0 : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by simp
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have h1 := constantCoeff_subst_eq_zero hc _ h0
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) = S - 1 := by
    rw [S, ← coe_substAlgHom hR1, map_sub, map_one]
  rwa [h2, map_sub, map_one, sub_eq_zero] at h1

lemma S_eq : S = 1 + X + X ^ 2 - 2 * (1 + X + X ^ 2) * X * As := by
  have h2 : (S - (1 + X + X ^ 2 - 2 * (1 + X + X ^ 2) * X * As)) *
      (S + (1 + X + X ^ 2 - 2 * (1 + X + X ^ 2) * X * As)) = 0 := by
    have hs := S_sq
    rw [R] at hs
    linear_combination hs + (4 * X * (1 + X + X ^ 2)) * key
  rcases mul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg constantCoeff h
    simp [S_const] at this

lemma gf : X * As = (1 + X + X ^ 2 - S) * (2 + 2 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹ := by
  have hu : (2 + 2 * X + 2 * X ^ 2 : PowerSeries ℚ) * (2 + 2 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      simp only [map_add, map_mul, map_pow, constantCoeff_X]
      rw [map_ofNat]
      norm_num)
  rw [S_eq]
  linear_combination (-(X * As)) * hu

lemma count_gf (n : ℕ) :
    (a n : ℚ) = coeff n ((1 + X + X ^ 2 - S) * (2 + 2 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹) := by
  rw [← gf]
  cases n with
  | zero => rw [a_zero]; simp
  | succ n => rw [a_succ, coeff_succ_X_mul, As, coeff_mk]

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem former_rec : ∀ n : ℕ, 4 ≤ n →
    (n : ℚ) * (a n : ℚ) + (-2 * (n : ℚ) + 4) * (a (n - 1) : ℚ) + (-5 * (n : ℚ) + 14) * (a (n - 2) : ℚ)
      + (-6 * (n : ℚ) + 18) * (a (n - 3) : ℚ) + (-3 * (n : ℚ) + 12) * (a (n - 4) : ℚ) = 0 := by
  have s : S ^ 2 = R := S_sq
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  simp only [count_gf]
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      -C 4 * D A + C 8 * D A * X + C 20 * D A * X ^ 2 + C 24 * D A * X ^ 3 + C 12 * D A * X ^ 4
        - C 8 * A - C 16 * A * X =
      -C 4 - C 8 * X := by
    refine mul_left_cancel₀ (a := (1 + X + X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    have h := ode S (-1)
      (A * (2 + 2 * X + 2 * X ^ 2) - (1 + X + X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination -1 / 4 * c

end OMA.P_oeis_a061639_c2

open OMA.P_oeis_a061639_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a061639_c2.main :=
  ⟨count_gf, former_rec⟩
