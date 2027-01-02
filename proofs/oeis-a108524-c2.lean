import OMAStatements.S_oeis_a108524_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A108524 (ordered trees with n generators).

Plan. With `edges` the number of edges, edges t + 2 <= 2 gen t, so the trees with n generators
are among the finitely many trees with at most 2n edges (`forests`, lists of trees with a given
number of edges), and `Tf n`, `Lf m` are the finite sets of trees with n generators and of lists
of trees with m generators in all. Removing the first tree of a list gives L = 1 + A L for their
numbers, and sorting trees and lists by the number of children of the root (0, 1 or at least 2)
gives A = x + x A + M and L = 1 + A + M. Hence x (1 - A^2) = A (1 - 2A) (the reversion in the
entry), so Q = 1 - (4 - 2x) A is the square root of 1 - 8x + 4x^2, which gives the g.f. The
recurrence is the former proof applied to the same series.
-/

namespace OMA.P_oeis_a108524_c2
open OMA.S_oeis_a108524_c2 OMA.S_oeis_a108524_c2.OTree PowerSeries
open Classical

mutual
def edges : OTree → ℕ
  | node c => fEdges c
def fEdges : List OTree → ℕ
  | [] => 0
  | t :: l => edges t + 1 + fEdges l
end


noncomputable def forests : ℕ → Finset (List OTree)
  | 0 => {[]}
  | n + 1 => (Finset.range (n + 1)).attach.biUnion fun k =>
      ((forests k.1) ×ˢ (forests (n - k.1))).image fun p => OTree.node p.1 :: p.2
termination_by n => n
decreasing_by
  all_goals
    have := Finset.mem_range.1 k.2
    omega

lemma forests_zero : forests 0 = {[]} := by rw [forests]

lemma forests_succ (n : ℕ) : forests (n + 1) = (Finset.range (n + 1)).attach.biUnion fun k =>
      ((forests k.1) ×ˢ (forests (n - k.1))).image fun p => OTree.node p.1 :: p.2 := by
  rw [forests]

lemma fEdges_nil : fEdges [] = 0 := by simp [fEdges]
lemma fEdges_cons (t : OTree) (l : List OTree) : fEdges (t :: l) = edges t + 1 + fEdges l := by
  simp [fEdges]
lemma edges_node (c : List OTree) : edges (node c) = fEdges c := by simp [edges]

lemma mem_forests (n : ℕ) (l : List OTree) : l ∈ forests n ↔ fEdges l = n := by
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases n with
    | zero =>
      rw [forests_zero, Finset.mem_singleton]
      cases l with
      | nil => simp [fEdges_nil]
      | cons t l => simp [fEdges_cons]
    | succ n =>
      rw [forests_succ]
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨k, hk⟩, c, l', ⟨hc, hl⟩, rfl⟩
        have hk' := Finset.mem_range.1 hk
        rw [ih k (by omega)] at hc
        rw [ih (n - k) (by omega)] at hl
        rw [fEdges_cons, edges_node]
        omega
      · intro h
        cases l with
        | nil => simp [fEdges_nil] at h
        | cons t l' =>
          obtain ⟨c⟩ := t
          rw [fEdges_cons, edges_node] at h
          refine ⟨⟨fEdges c, Finset.mem_range.2 (by omega)⟩, c, l', ⟨?_, ?_⟩, rfl⟩
          · exact (ih (fEdges c) (by omega) c).2 rfl
          · exact (ih (n - fEdges c) (by omega) l').2 (by omega)


/-! ## Bounds -/

mutual
theorem tb : ∀ t : OTree, edges t + 2 ≤ 2 * gen t
  | node [] => by simp [edges, fEdges, gen]
  | node [t] => by
      have := tb t
      simp only [edges, fEdges, gen]
      omega
  | node (t :: u :: l) => by
      have := lb (t :: u :: l)
      simp only [edges, gen, List.length_cons] at this ⊢
      omega
theorem lb : ∀ l : List OTree, fEdges l + l.length ≤ 2 * fGen l
  | [] => by simp [fEdges, fGen]
  | t :: l => by
      have := tb t
      have := lb l
      simp only [fEdges, fGen, List.length_cons]
      omega
end

lemma gen_pos (t : OTree) : 1 ≤ gen t := by have := tb t; omega

lemma gen_node_big (c : List OTree) (h : 2 ≤ c.length) : gen (node c) = fGen c := by
  match c, h with
  | t :: u :: l, _ => simp [gen]

/-! ## Finite sets by the number of generators -/

noncomputable def TU (N : ℕ) : Finset OTree :=
  (Finset.range (N + 1)).biUnion fun e => (forests e).image node
noncomputable def LU (N : ℕ) : Finset (List OTree) := (Finset.range (N + 1)).biUnion forests

lemma mem_TU (N : ℕ) (t : OTree) : t ∈ TU N ↔ edges t ≤ N := by
  obtain ⟨c⟩ := t
  simp only [TU, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_forests,
    OTree.node.injEq, exists_eq_right, edges_node]
  constructor
  · rintro ⟨e, he, rfl⟩; omega
  · intro h; exact ⟨fEdges c, by omega, rfl⟩

lemma mem_LU (N : ℕ) (l : List OTree) : l ∈ LU N ↔ fEdges l ≤ N := by
  simp only [LU, Finset.mem_biUnion, Finset.mem_range, mem_forests]
  constructor
  · rintro ⟨e, he, rfl⟩; omega
  · intro h; exact ⟨fEdges l, by omega, rfl⟩

noncomputable def Tf (n : ℕ) : Finset OTree := (TU (2 * n)).filter fun t => gen t = n
noncomputable def Lf (m : ℕ) : Finset (List OTree) := (LU (2 * m)).filter fun l => fGen l = m
noncomputable def Mf (m : ℕ) : Finset (List OTree) := (Lf m).filter fun l => 2 ≤ l.length

lemma mem_Tf (n : ℕ) (t : OTree) : t ∈ Tf n ↔ gen t = n := by
  rw [Tf, Finset.mem_filter, mem_TU]
  have := tb t
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

lemma mem_Lf (m : ℕ) (l : List OTree) : l ∈ Lf m ↔ fGen l = m := by
  rw [Lf, Finset.mem_filter, mem_LU]
  have := lb l
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

lemma mem_Mf (m : ℕ) (l : List OTree) : l ∈ Mf m ↔ fGen l = m ∧ 2 ≤ l.length := by
  rw [Mf, Finset.mem_filter, mem_Lf]

noncomputable def Tc (n : ℕ) : ℚ := (Tf n).card
noncomputable def Lc (n : ℕ) : ℚ := (Lf n).card
noncomputable def Mc (n : ℕ) : ℚ := (Mf n).card

lemma Tf_zero : Tf 0 = ∅ := by
  ext t; simp only [mem_Tf, Finset.notMem_empty, iff_false]; have := gen_pos t; omega

lemma Tc_zero : Tc 0 = 0 := by simp [Tc, Tf_zero]

lemma Lf_zero : Lf 0 = {[]} := by
  ext l
  rw [mem_Lf, Finset.mem_singleton]
  cases l with
  | nil => simp [fGen]
  | cons t l => have := gen_pos t; simp [fGen]; omega

lemma Lc_zero : Lc 0 = 1 := by simp [Lc, Lf_zero]

/-! ## Removing the first tree of a list -/

lemma Lf_succ (m : ℕ) : Lf (m + 1) = (Finset.range (m + 1)).biUnion fun k =>
    ((Tf (k + 1)) ×ˢ (Lf (m - k))).image fun p => p.1 :: p.2 := by
  ext c
  simp only [mem_Lf, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product,
    mem_Tf, Prod.exists]
  constructor
  · intro h
    cases c with
    | nil => simp [fGen] at h
    | cons t l =>
      have := gen_pos t
      simp only [fGen] at h
      exact ⟨gen t - 1, by omega, t, l, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨k, hk, t, l, ⟨ht, hl⟩, rfl⟩
    simp only [fGen]
    omega

lemma Lc_succ (m : ℕ) : Lc (m + 1) = ∑ k ∈ Finset.range (m + 1), Tc (k + 1) * Lc (m - k) := by
  rw [Lc, Lf_succ, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_image_of_injective _ (fun p q h => by
      injection h with h1 h2; exact Prod.ext h1 h2), Finset.card_product]
    push_cast
    rfl
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_image, Finset.mem_product, mem_Tf, Prod.exists] at h1 h2
    obtain ⟨t, l, ⟨ht, _⟩, rfl⟩ := h1
    obtain ⟨t', l', ⟨ht', _⟩, he⟩ := h2
    injection he with e1 e2
    subst e1
    omega

/-! ## Sorting by the number of children of the root -/

def nch : OTree → ℕ
  | node c => c.length

lemma nch_node (c : List OTree) : nch (node c) = c.length := rfl

lemma card_split {α : Type*} (s : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    (s.card : ℚ) = (s.filter fun x => p x).card + (s.filter fun x => ¬ p x ∧ q x).card
      + (s.filter fun x => ¬ p x ∧ ¬ q x).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (fun x => p x)
  have h2 := Finset.card_filter_add_card_filter_not (s := s.filter fun x => ¬ p x)
    (fun x => q x)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  rw [← h1, ← h2]
  push_cast
  ring

lemma Lc_split (n : ℕ) : Lc n = (if n = 0 then 1 else 0) + Tc n + Mc n := by
  rw [Lc, card_split (Lf n) (fun l => l.length = 0) (fun l => l.length = 1)]
  have e1 : (Lf n).filter (fun l => l.length = 0) = if n = 0 then {[]} else ∅ := by
    ext l
    rw [Finset.mem_filter, mem_Lf]
    split_ifs with h
    · subst h
      rw [Finset.mem_singleton]
      constructor
      · exact fun h => List.length_eq_zero_iff.1 h.2
      · rintro rfl; exact ⟨by simp [fGen], rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro h2 h3
      rw [List.length_eq_zero_iff.1 h3] at h2
      simp [fGen] at h2
      omega
  have e2 : (Lf n).filter (fun l => ¬ l.length = 0 ∧ l.length = 1) = (Tf n).image fun t => [t] := by
    ext l
    rw [Finset.mem_filter, mem_Lf, Finset.mem_image]
    constructor
    · rintro ⟨h, -, h1⟩
      match l, h1 with
      | [t], _ => exact ⟨t, (mem_Tf _ _).2 (by simpa [fGen] using h), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rw [mem_Tf] at ht
      exact ⟨by simp [fGen, ht], by simp, rfl⟩
  have e3 : (Lf n).filter (fun l => ¬ l.length = 0 ∧ ¬ l.length = 1) = Mf n := by
    ext l
    rw [Finset.mem_filter, mem_Mf, mem_Lf]
    constructor
    · rintro ⟨h, h0, h1⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, h2⟩
      exact ⟨h, by omega, by omega⟩
  rw [e1, e2, e3, Finset.card_image_of_injective _ (fun a b h => by injection h), Tc, Mc]
  split_ifs <;> simp

lemma Tc_split (n : ℕ) : Tc n = (if n = 1 then 1 else 0) + Tc (n - 1) + Mc n := by
  rw [Tc, card_split (Tf n) (fun t => nch t = 0) (fun t => nch t = 1)]
  have e1 : (Tf n).filter (fun t => nch t = 0) = if n = 1 then {node []} else ∅ := by
    ext t
    obtain ⟨c⟩ := t
    rw [Finset.mem_filter, mem_Tf, nch_node]
    split_ifs with h
    · subst h
      rw [Finset.mem_singleton, OTree.node.injEq]
      constructor
      · exact fun h => List.length_eq_zero_iff.1 h.2
      · rintro rfl; exact ⟨by simp [gen], rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro h2 h3
      rw [List.length_eq_zero_iff.1 h3] at h2
      simp [gen] at h2
      omega
  have e2 : (Tf n).filter (fun t => ¬ nch t = 0 ∧ nch t = 1) =
      (Tf (n - 1)).image fun t => node [t] := by
    ext t
    obtain ⟨c⟩ := t
    rw [Finset.mem_filter, mem_Tf, nch_node, Finset.mem_image]
    constructor
    · rintro ⟨h, -, h1⟩
      match c, h1 with
      | [s], _ =>
        simp only [gen] at h
        exact ⟨s, (mem_Tf _ _).2 (by omega), rfl⟩
    · rintro ⟨s, hs, he⟩
      rw [mem_Tf] at hs
      injection he with he
      subst he
      have := gen_pos s
      refine ⟨?_, by simp, by simp⟩
      simp only [gen]
      have : 1 ≤ n := by
        by_contra h0
        have : n = 0 := by omega
        subst this
        omega
      omega
  have e3 : (Tf n).filter (fun t => ¬ nch t = 0 ∧ ¬ nch t = 1) = (Mf n).image node := by
    ext t
    obtain ⟨c⟩ := t
    rw [Finset.mem_filter, mem_Tf, nch_node, Finset.mem_image]
    constructor
    · rintro ⟨h, h0, h1⟩
      have h2 : 2 ≤ c.length := by omega
      exact ⟨c, (mem_Mf _ _).2 ⟨by rw [← gen_node_big c h2]; exact h, h2⟩, rfl⟩
    · rintro ⟨c', hc', he⟩
      injection he with he
      subst he
      rw [mem_Mf] at hc'
      exact ⟨by rw [gen_node_big c' hc'.2]; exact hc'.1, by omega, by omega⟩
  rw [e1, e2, e3, Finset.card_image_of_injective _ (fun a b h => by injection h with h1; injection h1),
    Finset.card_image_of_injective _ (fun a b h => by injection h), Tc, Mc]
  split_ifs <;> simp

/-! ## The series -/

noncomputable def As : ℚ⟦X⟧ := PowerSeries.mk Tc
noncomputable def Ls : ℚ⟦X⟧ := PowerSeries.mk Lc
noncomputable def Ms : ℚ⟦X⟧ := PowerSeries.mk Mc

lemma L_eq : Ls = 1 + As * Ls := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | m
  · simp [Ls, As, Lc_zero, Tc_zero]
  · rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [Ls, As, coeff_mk, Tc_zero, zero_mul, add_zero]
    rw [Lc_succ]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    congr 2
    omega

lemma A_eq : As = X + X * As + Ms := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add, map_add, As, Ms, coeff_mk, coeff_mk, Tc_split n, coeff_X]
  rcases n with _ | n
  · simp [Tc_zero]
  · rw [coeff_succ_X_mul, coeff_mk, show n + 1 - 1 = n by omega]

lemma L_split : Ls = 1 + As + Ms := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add, map_add, Ls, As, Ms, coeff_mk, coeff_mk, coeff_mk, Lc_split n, coeff_one]

lemma rev : X * (1 - As ^ 2) = As * (1 - 2 * As) := by
  have hL := L_eq
  have hA := A_eq
  have hS := L_split
  linear_combination (1 - As) * hS - hL - (1 - As) * hA

lemma root_unique (Q : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 8 * X + 4 * X ^ 2) (hc : constantCoeff Q = 1) :
    Q = 1 - (4 - 2 * X) * As := by
  have hr := rev
  have h2 : (Q - (1 - (4 - 2 * X) * As)) * (Q + (1 - (4 - 2 * X) * As)) = 0 := by
    linear_combination hQ - 4 * (2 - X) * hr
  have hA0 : constantCoeff As = 0 := by simp [As, Tc_zero]
  rcases mul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg constantCoeff h
    simp [hc, hA0] at this

lemma a_eq (n : ℕ) : (a n : ℚ) = Tc n := by
  have hs : {t : OTree | t.gen = n} = ↑(Tf n) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_Tf]
  rw [a, hs, Set.ncard_coe_finset, Tc]

/-! ## The series of the former edition -/

noncomputable def R : PowerSeries ℚ := 1 - 8 * X + 4 * X ^ 2
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

noncomputable def aP (n : ℕ) : ℚ := coeff n ((1 - S) * (4 - 2 * X : PowerSeries ℚ)⁻¹)

theorem hR1 : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])

theorem S_sq : S ^ 2 = R := by
  have h : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    have h12 : (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [h12, PowerSeries.binomialSeries_nat, pow_one]
  unfold S
  rw [← coe_substAlgHom hR1, ← map_pow, h, map_add, map_one, substAlgHom_X]
  ring

theorem S_const : constantCoeff S = 1 := by
  have h0 : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by simp
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have h1 := constantCoeff_subst_eq_zero (a := (R - 1 : ℚ⟦X⟧)) hc _ h0
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) = S - 1 := by
    unfold S
    rw [← coe_substAlgHom hR1, map_sub, map_one]
  rw [h2] at h1
  have h3 : constantCoeff (S - 1) = 0 := h1
  rw [map_sub, map_one, sub_eq_zero] at h3
  exact h3

lemma aP_eq (n : ℕ) : aP n = Tc n := by
  have hu : (4 - 2 * X : PowerSeries ℚ) * (4 - 2 * X : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      simp only [map_sub, map_mul, constantCoeff_X]
      rw [map_ofNat]; norm_num)
  have hS := root_unique S (by rw [S_sq, R]) S_const
  rw [aP, show (1 - S) = (4 - 2 * X) * As by rw [hS]; ring, mul_comm (4 - 2 * X : ℚ⟦X⟧) As,
    mul_assoc, hu, mul_one, As, coeff_mk]

/-! ## The former proof of the recurrence, for the coefficients of the series -/

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem former_rec : ∀ n : ℕ, 4 ≤ n →
    (2 * (n : ℚ)) * aP n + (-17 * (n : ℚ) + 24) * aP (n - 1)
      + (16 * (n : ℚ) - 36) * aP (n - 2) + (-4 * (n : ℚ) + 12) * aP (n - 3) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold aP
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q : -C 8 * D A + C 68 * D A * X - C 64 * D A * X ^ 2 + C 16 * D A * X ^ 3 - C 28 * A + C 16 * A * X =
      -C 8 + C 8 * X := by
    have h := ode S (-1) (A * (4 - 2 * X) - (1)) (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 3)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination -1 / 4 * c

end OMA.P_oeis_a108524_c2

open OMA.P_oeis_a108524_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a108524_c2.main := by
  have hmk : PowerSeries.mk (fun n => (OMA.S_oeis_a108524_c2.a n : ℚ)) = As := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, a_eq, As, PowerSeries.coeff_mk]
  refine ⟨fun Q hQ hc => ?_, fun n hn => ?_⟩
  · rw [hmk, root_unique Q hQ hc]
    ring
  · have h := former_rec n hn
    simp only [aP_eq, ← a_eq] at h
    exact h
