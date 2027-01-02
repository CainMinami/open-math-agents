import OMAStatements.S_oeis_a228197_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A228197 (ordered trees with bicolored boundary
edges).

Plan. `forests n` is the finite set of lists of ordered trees with n edges in all; a tree with n
edges is `node c` for a unique such list c. Removing the first tree of a list gives, with C the
number of lists, L and Rt the sums of 2^(leftmost path) and 2^(rightmost path) and B the sum of
2^(boundary edges): C = 1 + x C^2, L = 1 + 2x L C, Rt = 1 + x (2 Rt - C + C Rt) and
B = 1 + x (2 B - 2 L + 2 L Rt). With S = 1 - 2x C one gets L S = Rt S = 1, and then
B (1 - 6x + 8x^2) = 1 - 2x - 2x S. The recurrence is the former proof applied to these
coefficients.
-/

namespace OMA.P_oeis_a228197_c2
open OMA.S_oeis_a228197_c2 OMA.S_oeis_a228197_c2.OTree PowerSeries
open Classical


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

lemma sum_forests_succ {R : Type*} [AddCommMonoid R] (g : List OTree → R) (n : ℕ) :
    ∑ l ∈ forests (n + 1), g l =
      ∑ k ∈ Finset.range (n + 1), ∑ c ∈ forests k, ∑ l ∈ forests (n - k), g (node c :: l) := by
  rw [forests_succ, Finset.sum_biUnion]
  · rw [← Finset.sum_attach (Finset.range (n + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_image, Finset.sum_product]
    rintro ⟨c1, l1⟩ _ ⟨c2, l2⟩ _ h
    simp only [List.cons.injEq, OTree.node.injEq] at h
    rw [h.1, h.2]
  · intro k1 _ k2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at h1 h2
    obtain ⟨c1, l1, ⟨hc1, _⟩, rfl⟩ := h1
    obtain ⟨c2, l2, ⟨hc2, _⟩, he⟩ := h2
    simp only [List.cons.injEq, OTree.node.injEq] at he
    rw [he.1, mem_forests] at hc2
    rw [mem_forests] at hc1
    exact hne (Subtype.ext (hc1.symm.trans hc2))

/-- The trees with `n` edges whose root's children satisfy `Q` are counted by the forests. -/
lemma ncard_trees (n : ℕ) (Q : OTree → Prop) :
    Set.ncard {t : OTree | t.edges = n ∧ Q t} = ∑ c ∈ forests n, if Q (node c) then 1 else 0 := by
  have : {t : OTree | t.edges = n ∧ Q t} = ↑(((forests n).filter fun c => Q (node c)).image node) := by
    ext t
    obtain ⟨c⟩ := t
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image,
      Set.mem_ofPred_eq, OTree.node.injEq, exists_eq_right, edges_node, mem_forests]
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun x y h => by cases h; rfl),
    Finset.card_filter]


lemma nil_mem_forests (n : ℕ) : [] ∈ forests n ↔ n = 0 := by
  rw [mem_forests, fEdges_nil]; exact eq_comm

lemma sum_single (f : List OTree → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (if l = [] then f c else 0) = ∑ c ∈ forests n, f c := by
  have h1 : ∀ k ∈ Finset.range (n + 1), (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (if l = [] then f c else 0)) = if k = n then ∑ c ∈ forests k, f c else 0 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    simp only [Finset.sum_ite_eq', nil_mem_forests]
    by_cases h : k = n
    · rw [if_pos h]; simp [h]
    · rw [if_neg h]
      have : n - k ≠ 0 := by omega
      simp [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range (n + 1)) n,
    if_pos (Finset.self_mem_range_succ n)]

/-! ## The path lengths and the boundary -/

lemma fLeft_cons (t : OTree) (l : List OTree) : fLeft (t :: l) = leftLen t + 1 := by simp [fLeft]
lemma leftLen_node (c : List OTree) : leftLen (node c) = fLeft c := by simp [leftLen]
lemma rightLen_node (c : List OTree) : rightLen (node c) = fRight c := by simp [rightLen]
lemma fRight_nil : fRight [] = 0 := by simp [fRight]
lemma fRight_single (t : OTree) : fRight [t] = rightLen t + 1 := by simp [fRight]
lemma fRight_cons (t u : OTree) (l : List OTree) : fRight (t :: u :: l) = fRight (u :: l) := by
  simp [fRight]

lemma boundary_nil : boundary (node []) = 0 := by simp [boundary]
lemma boundary_single (t : OTree) : boundary (node [t]) = boundary t + 1 := by simp [boundary]
lemma boundary_cons (t u : OTree) (l : List OTree) :
    boundary (node (t :: u :: l)) = leftLen t + 1 + fRight (u :: l) := by
  simp [boundary, fLeft, fRight]

lemma pow_right (t : OTree) (l : List OTree) :
    (2 : ℚ) ^ fRight (t :: l) = (if l = [] then 2 * 2 ^ rightLen t - 1 else 0) + 2 ^ fRight l := by
  cases l with
  | nil => simp [fRight_single, fRight_nil, pow_succ]; ring
  | cons u l => simp [fRight_cons]

lemma pow_boundary (t : OTree) (l : List OTree) :
    (2 : ℚ) ^ boundary (node (t :: l)) =
      (if l = [] then 2 * 2 ^ boundary t - 2 * 2 ^ leftLen t else 0)
        + 2 * 2 ^ leftLen t * 2 ^ fRight l := by
  cases l with
  | nil => simp [boundary_single, fRight_nil, pow_succ]; ring
  | cons u l => simp [boundary_cons, pow_succ, pow_add]; ring

/-! ## The sums -/

noncomputable def Nc (n : ℕ) : ℚ := ∑ c ∈ forests n, 1
noncomputable def Lw (n : ℕ) : ℚ := ∑ c ∈ forests n, (2 : ℚ) ^ fLeft c
noncomputable def Rw (n : ℕ) : ℚ := ∑ c ∈ forests n, (2 : ℚ) ^ fRight c
noncomputable def Bw (n : ℕ) : ℚ := ∑ c ∈ forests n, (2 : ℚ) ^ boundary (node c)

lemma Nc_zero : Nc 0 = 1 := by simp [Nc, forests_zero]
lemma Lw_zero : Lw 0 = 1 := by simp [Lw, forests_zero, fLeft]
lemma Rw_zero : Rw 0 = 1 := by simp [Rw, forests_zero, fRight_nil]
lemma Bw_zero : Bw 0 = 1 := by simp [Bw, forests_zero, boundary_nil]

lemma Nc_succ (n : ℕ) : Nc (n + 1) = ∑ k ∈ Finset.range (n + 1), Nc k * Nc (n - k) := by
  rw [Nc, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nc, Nc, Finset.sum_mul_sum]
  simp

lemma Lw_succ (n : ℕ) : Lw (n + 1) = ∑ k ∈ Finset.range (n + 1), (2 * Lw k) * Nc (n - k) := by
  rw [Lw, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Lw, Nc]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rw [fLeft_cons, leftLen_node, pow_succ]
  ring

lemma Rw_succ (n : ℕ) : Rw (n + 1) = (2 * Rw n - Nc n) + ∑ k ∈ Finset.range (n + 1), Nc k * Rw (n - k) := by
  rw [Rw, sum_forests_succ]
  simp only [pow_right, Finset.sum_add_distrib]
  rw [sum_single (fun c => 2 * 2 ^ rightLen (node c) - 1)]
  congr 1
  · rw [Rw, Nc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp [rightLen_node]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nc, Rw, Finset.sum_mul_sum]
    simp

lemma Bw_succ (n : ℕ) : Bw (n + 1) = (2 * Bw n - 2 * Lw n) +
    ∑ k ∈ Finset.range (n + 1), (2 * Lw k) * Rw (n - k) := by
  rw [Bw, sum_forests_succ]
  simp only [pow_boundary, Finset.sum_add_distrib]
  rw [sum_single (fun c => 2 * 2 ^ boundary (node c) - 2 * 2 ^ leftLen (node c))]
  congr 1
  · rw [Bw, Lw, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp [leftLen_node]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Lw, Rw]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    rw [leftLen_node]

/-! ## The count -/

lemma a_eq (n : ℕ) : (a n : ℚ) = Bw n := by
  have hs : {t : OTree | t.edges = n} = ↑((forests n).image node) := by
    ext t
    obtain ⟨c⟩ := t
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      OTree.node.injEq, exists_eq_right, edges_node, mem_forests]
  rw [a, hs, finsum_mem_coe_finset, Finset.sum_image (fun x _ y _ h => by cases h; rfl), Bw]
  push_cast
  rfl

/-! ## The series -/

lemma mk_conv2 (A f g h : ℕ → ℚ) (h0 : h 0 = 1)
    (hs : ∀ n, h (n + 1) = A n + ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) :
    PowerSeries.mk h = 1 + X * (PowerSeries.mk A + PowerSeries.mk f * PowerSeries.mk g) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      map_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    exact hs n

lemma mk_lin (a b : ℚ) (f g : ℕ → ℚ) :
    PowerSeries.mk (fun n => a * f n - b * g n) = C a * PowerSeries.mk f - C b * PowerSeries.mk g := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_C_mul]

noncomputable def Cs : ℚ⟦X⟧ := PowerSeries.mk Nc
noncomputable def Ls : ℚ⟦X⟧ := PowerSeries.mk Lw
noncomputable def Rs : ℚ⟦X⟧ := PowerSeries.mk Rw
noncomputable def Bs : ℚ⟦X⟧ := PowerSeries.mk Bw

lemma C2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat _ 2
lemma C1 : (C (1 : ℚ) : ℚ⟦X⟧) = 1 := map_one _
lemma C0 : (C (0 : ℚ) : ℚ⟦X⟧) = 0 := map_zero _

lemma Cs_eq : Cs = 1 + X * (Cs * Cs) := by
  have h := mk_conv2 (fun _ => 0) Nc Nc Nc (Nc_zero) (fun n => by rw [Nc_succ]; ring)
  have h0 : PowerSeries.mk (fun _ => (0 : ℚ)) = 0 := by ext n; simp
  rw [h0, zero_add] at h
  exact h

lemma Ls_eq : Ls = 1 + X * (2 * Ls * Cs) := by
  have h := mk_conv2 (fun _ => 0) (fun k => 2 * Lw k) Nc Lw Lw_zero (fun n => by rw [Lw_succ]; ring)
  have h0 : PowerSeries.mk (fun _ => (0 : ℚ)) = 0 := by ext n; simp
  have h1 : PowerSeries.mk (fun k => 2 * Lw k) = 2 * Ls := by
    have := mk_lin 2 0 Lw Lw
    simp only [zero_mul, sub_zero, C2, C0] at this
    exact this
  rw [h0, zero_add, h1] at h
  exact h

lemma Rs_eq : Rs = 1 + X * ((2 * Rs - Cs) + Cs * Rs) := by
  have h := mk_conv2 (fun n => 2 * Rw n - 1 * Nc n) Nc Rw Rw Rw_zero (fun n => by rw [Rw_succ]; ring)
  rw [mk_lin, C2, C1, one_mul] at h
  exact h

lemma Bs_eq : Bs = 1 + X * ((2 * Bs - 2 * Ls) + 2 * Ls * Rs) := by
  have h := mk_conv2 (fun n => 2 * Bw n - 2 * Lw n) (fun k => 2 * Lw k) Rw Bw Bw_zero
    (fun n => by rw [Bw_succ])
  have h1 : PowerSeries.mk (fun k => 2 * Lw k) = 2 * Ls := by
    have := mk_lin 2 0 Lw Lw
    simp only [zero_mul, sub_zero, C2, C0] at this
    exact this
  rw [mk_lin, C2, h1] at h
  exact h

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

lemma S_eq : S = 1 - 2 * X * Cs := by
  have h2 : (S - (1 - 2 * X * Cs)) * (S + (1 - 2 * X * Cs)) = 0 := by
    have hC := Cs_eq
    have hs := S_sq
    rw [R] at hs
    linear_combination hs + (4 * X) * hC
  rcases mul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg constantCoeff h
    simp [S_const] at this

lemma LS : Ls * S = 1 := by
  rw [S_eq]
  have h := Ls_eq
  linear_combination h

lemma RS : Rs * S = 1 := by
  rw [S_eq]
  have hR := Rs_eq
  have hC := Cs_eq
  linear_combination Cs * hR + (1 - Rs) * hC

lemma num_eq : Bs * (1 - 6 * X + 8 * X ^ 2) = 1 - 2 * X + (-2 * X) * S := by
  have hB := Bs_eq
  have hL := LS
  have hR := RS
  have hS := S_sq
  rw [R] at hS
  linear_combination S ^ 2 * hB + 2 * X * Rs * S * hL + 2 * X * hR - 2 * X * S * hL
    + (-(1 - 2 * X) * Bs + 1) * hS

lemma count_gf (n : ℕ) : (a n : ℚ) = coeff n ((1 - 2 * X + (-2 * X) * S)
      * (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ)⁻¹) := by
  have hu : (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ) * (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  rw [← num_eq, mul_assoc, hu, mul_one, a_eq, Bs, coeff_mk]

/-! ## The former proof of the recurrence, for the coefficients of the g.f. -/

noncomputable def aP (n : ℕ) : ℚ := coeff n ((1 - 2 * X + (-2 * X) * S)
      * (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ)⁻¹)

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  simp [D, ← map_ofNat C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  simp [q]; ring

theorem former_rec : ∀ n : ℕ, 3 ≤ n →
    (-(n : ℚ) + 1) * aP n + (10 * (n : ℚ) - 16) * aP (n - 1) + (-32 * (n : ℚ) + 68) * aP (n - 2)
      + (32 * (n : ℚ) - 80) * aP (n - 3) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold aP
  let P : ℚ⟦X⟧ := 1 - 6 * X + 8 * X ^ 2
  set A := (1 - 2 * X + (-2 * X) * S) * P⁻¹ with e
  have q : -C 4 * D A * X + C 40 * D A * X ^ 2 - C 128 * D A * X ^ 3 + C 128 * D A * X ^ 4 + C 4 * A - C 24 * A * X + C 16 * A * X ^ 2 + C 64 * A * X ^ 3 =
      C 4 - C 24 * X + C 16 * X ^ 2 := by
    have h := o S (-2 * X) (A * P - (1 - 2 * X)) (by rw [e, mul_assoc, P.inv_mul_cancel (by simp [P])]; ring)
    simp [s, R, d, P, map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination c / 4

end OMA.P_oeis_a228197_c2

open OMA.P_oeis_a228197_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228197_c2.main := by
  refine ⟨count_gf, fun n hn => ?_⟩
  have h := former_rec n hn
  simp only [aP, ← count_gf] at h
  exact h
