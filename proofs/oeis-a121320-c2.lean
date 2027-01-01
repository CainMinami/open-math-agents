import OMAStatements.S_oeis_a121320_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A121320 (vertices at distance two from all the
leaves above them).

Plan. `forests n` is the finite set of lists of ordered trees with n edges in all; a tree with n
edges is `node c` for a unique such list c. Removing the first tree of a list gives, for the
number of lists, C = 1 + x C^2; for the totals Q over lists and T over trees, Q = x (T C + C Q)
and T = H + Q, where H counts the trees whose root has the property. The root property is
`leavesAt 2`: a nonempty list of trees with `leavesAt 1`, themselves nonempty lists of leaves;
so M = 1 + x M (lists of leaves), L = M - 1, K = 1 + x L K and H = K - 1, i.e.
H (1 - x - x^2) = x^2. With Q = x C^2 T this gives T (2 - C) = H, and with S = 1 - 2xC the
entry's g.f.; the recurrence is the former proof applied to these coefficients.
-/

namespace OMA.P_oeis_a121320_c2
open OMA.S_oeis_a121320_c2 OMA.S_oeis_a121320_c2.OTree PowerSeries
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

noncomputable def ind (b : Bool) : ℚ := if b = true then 1 else 0

/-! ## Lists all of whose trees satisfy a test -/

noncomputable def allsum (p : OTree → Bool) (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (c.all p)
noncomputable def rootsum (p : OTree → Bool) (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (p (node c))

lemma allsum_zero (p : OTree → Bool) : allsum p 0 = 1 := by
  rw [allsum, forests_zero, Finset.sum_singleton]
  simp [ind]

lemma allsum_succ (p : OTree → Bool) (n : ℕ) :
    allsum p (n + 1) = ∑ k ∈ Finset.range (n + 1), rootsum p k * allsum p (n - k) := by
  rw [allsum, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rootsum, allsum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rw [List.all_cons]
  unfold ind
  cases p (node c) <;> cases l.all p <;> simp

lemma nonempty_all (p : OTree → Bool) (n : ℕ) :
    ∑ c ∈ forests n, ind (!c.isEmpty && c.all p) = allsum p n - if n = 0 then 1 else 0 := by
  have h : ∀ c ∈ forests n, ind (!c.isEmpty && c.all p) = ind (c.all p) - if c = [] then 1 else 0 := by
    intro c _
    cases c with
    | nil => simp [ind]
    | cons t l => simp [ind]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← allsum, Finset.sum_ite_eq']
  by_cases hn : n = 0
  · rw [if_pos ((nil_mem_forests n).2 hn), if_pos hn]
  · rw [if_neg (fun h => hn ((nil_mem_forests n).1 h)), if_neg hn]

/-! ## The sums -/

noncomputable def Nc (n : ℕ) : ℚ := ∑ c ∈ forests n, 1
noncomputable def Qd (n : ℕ) : ℚ := ∑ c ∈ forests n, (fDistTwo c : ℚ)
noncomputable def Td (n : ℕ) : ℚ := ∑ c ∈ forests n, (distTwo (node c) : ℚ)

lemma Nc_zero : Nc 0 = 1 := by simp [Nc, forests_zero]
lemma Qd_zero : Qd 0 = 0 := by simp [Qd, forests_zero, fDistTwo]

lemma Nc_succ (n : ℕ) : Nc (n + 1) = ∑ k ∈ Finset.range (n + 1), Nc k * Nc (n - k) := by
  rw [Nc, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nc, Nc, Finset.sum_mul_sum]
  simp

lemma fDistTwo_cons (t : OTree) (l : List OTree) : fDistTwo (t :: l) = distTwo t + fDistTwo l := by
  simp [fDistTwo]

lemma distTwo_node (c : List OTree) :
    (distTwo (node c) : ℚ) = ind (leavesAt 2 (node c)) + fDistTwo c := by
  simp only [distTwo, ind]
  split_ifs <;> simp

lemma Qd_succ (n : ℕ) : Qd (n + 1) =
    ∑ k ∈ Finset.range (n + 1), (Td k * Nc (n - k) + Nc k * Qd (n - k)) := by
  rw [Qd, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Td, Nc, Nc, Qd, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fDistTwo_cons]
  push_cast
  ring

noncomputable def Hd (n : ℕ) : ℚ := rootsum (leavesAt 2) n

lemma Td_eq (n : ℕ) : Td n = Hd n + Qd n := by
  rw [Td, Hd, rootsum, Qd, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => distTwo_node c

lemma leavesAt_succ (k : ℕ) (c : List OTree) :
    leavesAt (k + 1) (node c) = (!c.isEmpty && c.all (leavesAt k)) := by
  simp [leavesAt]

lemma rootsum_succ (k n : ℕ) :
    rootsum (leavesAt (k + 1)) n = allsum (leavesAt k) n - if n = 0 then 1 else 0 := by
  rw [rootsum, ← nonempty_all]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [leavesAt_succ]

lemma rootsum_zero (n : ℕ) : rootsum (leavesAt 0) n = if n = 0 then 1 else 0 := by
  have h : ∀ c ∈ forests n, ind (leavesAt 0 (node c)) = if c = [] then 1 else 0 := by
    intro c _
    cases c with
    | nil => simp [ind, leavesAt]
    | cons t l => simp [ind, leavesAt]
  rw [rootsum, Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases hn : n = 0
  · rw [if_pos ((nil_mem_forests n).2 hn), if_pos hn]
  · rw [if_neg (fun h => hn ((nil_mem_forests n).1 h)), if_neg hn]

/-! ## The count -/

lemma a_eq (n : ℕ) : (a n : ℚ) = Td n := by
  have hs : {t : OTree | t.edges = n} = ↑((forests n).image node) := by
    ext t
    obtain ⟨c⟩ := t
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      OTree.node.injEq, exists_eq_right, edges_node, mem_forests]
  rw [a, hs, finsum_mem_coe_finset, Finset.sum_image (fun x _ y _ h => by cases h; rfl), Td]
  push_cast
  rfl

/-! ## The series -/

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

lemma mk_one_sub (f : ℕ → ℚ) : PowerSeries.mk (fun n => f n - if n = 0 then 1 else 0) =
    PowerSeries.mk f - 1 := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_one]

noncomputable def Cs : ℚ⟦X⟧ := PowerSeries.mk Nc
noncomputable def Qs : ℚ⟦X⟧ := PowerSeries.mk Qd
noncomputable def Ts : ℚ⟦X⟧ := PowerSeries.mk Td
noncomputable def Hs : ℚ⟦X⟧ := PowerSeries.mk Hd
noncomputable def Ms : ℚ⟦X⟧ := PowerSeries.mk (allsum (leavesAt 0))
noncomputable def Ls : ℚ⟦X⟧ := PowerSeries.mk (rootsum (leavesAt 1))
noncomputable def Ks : ℚ⟦X⟧ := PowerSeries.mk (allsum (leavesAt 1))

lemma Cs_eq : Cs = 1 + X * (Cs * Cs) := mk_conv _ _ _ Nc_zero Nc_succ

lemma Qs_eq : Qs = X * (Ts * Cs + Cs * Qs) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [Qs, Qd_zero]
  | succ n =>
    rw [coeff_succ_X_mul, map_add, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_add_distrib]
    simp only [Qs, Ts, Cs, coeff_mk]
    exact Qd_succ n

lemma Ts_eq : Ts = Hs + Qs := by
  refine PowerSeries.ext fun n => ?_
  simp only [Ts, Hs, Qs, coeff_mk, map_add, Td_eq]

lemma Ms_eq : Ms = 1 + X * Ms := by
  have h := mk_conv _ _ _ (allsum_zero (leavesAt 0)) (allsum_succ (leavesAt 0))
  have h1 : PowerSeries.mk (rootsum (leavesAt 0)) = 1 := by
    refine PowerSeries.ext fun n => ?_
    simp [rootsum_zero, coeff_one]
  rw [h1, one_mul] at h
  exact h

lemma Ls_eq : Ls = Ms - 1 := by
  rw [Ls, Ms, ← mk_one_sub]
  congr 1
  funext n
  exact rootsum_succ 0 n

lemma Ks_eq : Ks = 1 + X * (Ls * Ks) := mk_conv _ _ _ (allsum_zero _) (allsum_succ _)

lemma Hs_eq : Hs = Ks - 1 := by
  rw [Hs, Ks, ← mk_one_sub]
  congr 1
  funext n
  exact rootsum_succ 1 n

lemma H_rel : Hs * (1 - X - X ^ 2) = X ^ 2 := by
  have hK := Ks_eq
  have hL := Ls_eq
  have hM := Ms_eq
  rw [Hs_eq]
  linear_combination (1 - X) * hK + X * Ks * (1 - X) * hL + X * Ks * hM

lemma Q_rel : Qs = X * Cs ^ 2 * Ts := by
  have hC := Cs_eq
  have hQ := Qs_eq
  linear_combination (-Qs) * hC + Cs * hQ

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

lemma num_eq : Ts * (2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3) = X ^ 2 - 4 * X ^ 3 + (X ^ 2) * S := by
  have hC := Cs_eq
  have h1 := Q_rel
  have h2 := Ts_eq
  have h3 := H_rel
  rw [S_eq]
  linear_combination 2 * Ts * (1 - X - X ^ 2) * hC
    + (1 - X - X ^ 2) * (2 - 4 * X - 2 * X * Cs) * (h2 + h1 - Ts * hC)
    + (2 - 4 * X - 2 * X * Cs) * h3

lemma count_gf (n : ℕ) : (a n : ℚ) = coeff n ((X ^ 2 - 4 * X ^ 3 + (X ^ 2) * S)
      * (2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3 : PowerSeries ℚ)⁻¹) := by
  have hu : (2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3 : PowerSeries ℚ) *
      (2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3 : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      simp only [map_add, map_sub, map_mul, map_pow, constantCoeff_X]
      rw [map_ofNat]
      norm_num)
  rw [← num_eq, mul_assoc, hu, mul_one, a_eq, Ts, coeff_mk]

/-! ## The former proof of the recurrence, for the coefficients of the g.f. -/

noncomputable def aP (n : ℕ) : ℚ := coeff n ((X ^ 2 - 4 * X ^ 3 + (X ^ 2) * S)
      * (2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3 : PowerSeries ℚ)⁻¹)

noncomputable abbrev D := d⁄dX ℚ

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem former_rec : ∀ n : ℕ, 4 ≤ n →
    (-(n : ℚ) + 2) * aP n + (5 * (n : ℚ) - 12) * aP (n - 1) + (-3 * (n : ℚ) + 8) * aP (n - 2)
      + (-4 * (n : ℚ) + 10) * aP (n - 3) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold aP
  set A := (X ^ 2 - 4 * X ^ 3 + (X ^ 2) * S) * (2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3)⁻¹ with e
  have q : (-4 * X+20 * X ^ 2-12 * X ^ 3-16 * X ^ 4)*D A+(8-28 * X+8 * X ^ 2-8 * X ^ 3)*A =
      C 4 * X ^ 3 := mul_left_cancel₀ (a := (-C 1 * X + C 4 * X ^ 2 : ℚ⟦X⟧)) (fun z => by have := congrArg (coeff 1) z; simp [coeff_C_mul, coeff_X_pow] at this) (by
    have h := o S (X ^ 2) (A * (2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3) - (X ^ 2 - 4 * X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s,R,←map_ofNat C] at h
    simp only [map_ofNat,map_one] at h ⊢
    linear_combination h)
  ring_nf at q
  have c := congrArg (coeff (k + 4)) q
  simp [←map_ofNat C,coeff_X_pow_mul',coeff_X,coeff_X_pow,coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a121320_c2

open OMA.P_oeis_a121320_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121320_c2.main := by
  refine ⟨count_gf, fun n hn => ?_⟩
  have h := former_rec n hn
  simp only [aP, ← count_gf] at h
  exact h
