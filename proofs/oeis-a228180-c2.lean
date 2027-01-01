import OMAStatements.S_oeis_a228180_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A228180 (single edges on the boundary of ordered
trees).

Plan. `forests n` is the finite set of lists of ordered trees with n edges in all; a tree with n
edges is `node c` for a unique such list c. Removing the first tree of a list gives, with C the
number of lists and L, M, Rt, B the totals of `sLeft`, `lastR`, `sRight` and `single`:
C = 1 + x C^2, L = x (C + L C), M = x (Rt + C M), Rt = x ((Rt + C) + C M) and
B = x ((B + C - L) + L C + C M). Hence L = Rt = x C^2, M = x^2 C^3 and
(1 - x) B = x C + 2 x^3 C^4. With S = 1 - 2 x C (the square root of 1 - 4x) the series of the
former edition is B, and the recurrence is the former proof applied to it.
-/


namespace OMA.P_oeis_a228180_c2
open OMA.S_oeis_a228180_c2 OMA.S_oeis_a228180_c2.OTree PowerSeries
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

/-! ## The single edges on the paths and on the boundary -/

lemma sLeft_nil : sLeft (node []) = 0 := by simp [sLeft]
lemma sLeft_single (t : OTree) : sLeft (node [t]) = sLeft t + 1 := by simp [sLeft]
lemma sLeft_cons (t u : OTree) (l : List OTree) : sLeft (node (t :: u :: l)) = sLeft t := by
  simp [sLeft]
lemma sRight_nil : sRight (node []) = 0 := by simp [sRight]
lemma sRight_single (t : OTree) : sRight (node [t]) = sRight t + 1 := by simp [sRight]
lemma sRight_cons (t u : OTree) (l : List OTree) : sRight (node (t :: u :: l)) = lastR (u :: l) := by
  simp [sRight]
lemma lastR_nil : lastR [] = 0 := by simp [lastR]
lemma lastR_single (t : OTree) : lastR [t] = sRight t := by simp [lastR]
lemma lastR_cons (t u : OTree) (l : List OTree) : lastR (t :: u :: l) = lastR (u :: l) := by
  simp [lastR]
lemma single_nil : single (node []) = 0 := by simp [single]
lemma single_single (t : OTree) : single (node [t]) = single t + 1 := by simp [single]
lemma single_cons (t u : OTree) (l : List OTree) :
    single (node (t :: u :: l)) = sLeft t + lastR (u :: l) := by
  simp [single]

lemma left_cast (t : OTree) (l : List OTree) :
    (sLeft (node (t :: l)) : ℚ) = (if l = [] then (1 : ℚ) else 0) + sLeft t := by
  cases l with
  | nil => simp [sLeft_single]; ring
  | cons u l => simp [sLeft_cons]

lemma lastR_cast (t : OTree) (l : List OTree) :
    (lastR (t :: l) : ℚ) = (if l = [] then (sRight t : ℚ) else 0) + lastR l := by
  cases l with
  | nil => simp [lastR_single, lastR_nil]
  | cons u l => simp [lastR_cons]

lemma right_cast (t : OTree) (l : List OTree) :
    (sRight (node (t :: l)) : ℚ) = (if l = [] then (sRight t : ℚ) + 1 else 0) + lastR l := by
  cases l with
  | nil => simp [sRight_single, lastR_nil]
  | cons u l => simp [sRight_cons]

lemma single_cast (t : OTree) (l : List OTree) :
    (single (node (t :: l)) : ℚ) =
      (if l = [] then (single t : ℚ) + 1 - sLeft t else 0) + sLeft t + lastR l := by
  cases l with
  | nil => simp [single_single, lastR_nil]
  | cons u l => simp [single_cons]

/-! ## The sums -/

noncomputable def Nc (n : ℕ) : ℚ := ∑ c ∈ forests n, 1
noncomputable def SL (n : ℕ) : ℚ := ∑ c ∈ forests n, (sLeft (node c) : ℚ)
noncomputable def LR (n : ℕ) : ℚ := ∑ c ∈ forests n, (lastR c : ℚ)
noncomputable def SR (n : ℕ) : ℚ := ∑ c ∈ forests n, (sRight (node c) : ℚ)
noncomputable def SB (n : ℕ) : ℚ := ∑ c ∈ forests n, (single (node c) : ℚ)

lemma Nc_zero : Nc 0 = 1 := by simp [Nc, forests_zero]
lemma SL_zero : SL 0 = 0 := by simp [SL, forests_zero, sLeft_nil]
lemma LR_zero : LR 0 = 0 := by simp [LR, forests_zero, lastR_nil]
lemma SR_zero : SR 0 = 0 := by simp [SR, forests_zero, sRight_nil]
lemma SB_zero : SB 0 = 0 := by simp [SB, forests_zero, single_nil]

lemma Nc_succ (n : ℕ) : Nc (n + 1) = ∑ k ∈ Finset.range (n + 1), Nc k * Nc (n - k) := by
  rw [Nc, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nc, Nc, Finset.sum_mul_sum]
  simp

lemma prod_SL (k m : ℕ) : ∑ c ∈ forests k, ∑ l ∈ forests m, (sLeft (node c) : ℚ) = SL k * Nc m := by
  rw [SL, Nc, Finset.sum_mul_sum]
  simp

lemma prod_LR (k m : ℕ) : ∑ c ∈ forests k, ∑ l ∈ forests m, (lastR l : ℚ) = Nc k * LR m := by
  rw [LR, Nc, Finset.sum_mul_sum]
  simp

lemma SL_succ (n : ℕ) : SL (n + 1) = Nc n + ∑ k ∈ Finset.range (n + 1), SL k * Nc (n - k) := by
  rw [SL, sum_forests_succ]
  have e : ∀ k ∈ Finset.range (n + 1), (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (sLeft (node (node c :: l)) : ℚ)) =
      (∑ c ∈ forests k, ∑ l ∈ forests (n - k), (if l = [] then (1 : ℚ) else 0))
      + SL k * Nc (n - k) := by
    intro k _
    rw [← prod_SL]
    simp only [left_cast, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sum_single (fun _ => (1 : ℚ))]
  rfl

lemma LR_succ (n : ℕ) : LR (n + 1) = SR n + ∑ k ∈ Finset.range (n + 1), Nc k * LR (n - k) := by
  rw [LR, sum_forests_succ]
  have e : ∀ k ∈ Finset.range (n + 1), (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (lastR (node c :: l) : ℚ)) =
      (∑ c ∈ forests k, ∑ l ∈ forests (n - k), (if l = [] then (sRight (node c) : ℚ) else 0))
      + Nc k * LR (n - k) := by
    intro k _
    rw [← prod_LR]
    simp only [lastR_cast, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sum_single (fun c => (sRight (node c) : ℚ))]
  rfl

lemma SR_succ (n : ℕ) : SR (n + 1) = (SR n + Nc n) + ∑ k ∈ Finset.range (n + 1), Nc k * LR (n - k) := by
  rw [SR, sum_forests_succ]
  have e : ∀ k ∈ Finset.range (n + 1), (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (sRight (node (node c :: l)) : ℚ)) =
      (∑ c ∈ forests k, ∑ l ∈ forests (n - k), (if l = [] then (sRight (node c) : ℚ) + 1 else 0))
      + Nc k * LR (n - k) := by
    intro k _
    rw [← prod_LR]
    simp only [right_cast, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sum_single]
  congr 1
  rw [SR, Nc, ← Finset.sum_add_distrib]

lemma SB_succ (n : ℕ) : SB (n + 1) = (SB n + Nc n - SL n) +
    ∑ k ∈ Finset.range (n + 1), (SL k * Nc (n - k) + Nc k * LR (n - k)) := by
  rw [SB, sum_forests_succ]
  have e : ∀ k ∈ Finset.range (n + 1), (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (single (node (node c :: l)) : ℚ)) =
      (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
        (if l = [] then (single (node c) : ℚ) + 1 - sLeft (node c) else 0))
      + (SL k * Nc (n - k) + Nc k * LR (n - k)) := by
    intro k _
    rw [← prod_SL, ← prod_LR]
    simp only [single_cast, Finset.sum_add_distrib]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sum_single]
  congr 1
  rw [SB, Nc, SL, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-! ## The count -/

lemma sb_eq (n : ℕ) : (sb n : ℚ) = SB n := by
  have hs : {t : OTree | t.edges = n} = ↑((forests n).image node) := by
    ext t
    obtain ⟨c⟩ := t
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      OTree.node.injEq, exists_eq_right, edges_node, mem_forests]
  rw [sb, hs, finsum_mem_coe_finset, Finset.sum_image (fun x _ y _ h => by cases h; rfl), SB]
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

lemma mk_conv0 (A f1 g1 f2 g2 h : ℕ → ℚ) (h0 : h 0 = 0)
    (hs : ∀ n, h (n + 1) = A n + ∑ k ∈ Finset.range (n + 1), (f1 k * g1 (n - k) + f2 k * g2 (n - k))) :
    PowerSeries.mk h = X * (PowerSeries.mk A + PowerSeries.mk f1 * PowerSeries.mk g1
      + PowerSeries.mk f2 * PowerSeries.mk g2) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [coeff_succ_X_mul, map_add, map_add, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_assoc, ← Finset.sum_add_distrib]
    simp only [coeff_mk]
    exact hs n

noncomputable def Cs : ℚ⟦X⟧ := PowerSeries.mk Nc
noncomputable def Ls : ℚ⟦X⟧ := PowerSeries.mk SL
noncomputable def Ms : ℚ⟦X⟧ := PowerSeries.mk LR
noncomputable def Rs : ℚ⟦X⟧ := PowerSeries.mk SR
noncomputable def Bs : ℚ⟦X⟧ := PowerSeries.mk SB

lemma mk_zero : PowerSeries.mk (fun _ => (0 : ℚ)) = 0 := by ext n; simp
lemma mk_RC : PowerSeries.mk (fun k => SR k + Nc k) = Rs + Cs := by ext n; simp [Rs, Cs]
lemma mk_BCL : PowerSeries.mk (fun k => SB k + Nc k - SL k) = Bs + Cs - Ls := by
  ext n; simp [Bs, Cs, Ls]

lemma Cs_eq : Cs = 1 + X * (Cs * Cs) := mk_conv _ _ _ Nc_zero Nc_succ

lemma Ls_eq : Ls = X * (Cs + Ls * Cs) := by
  have h := mk_conv0 Nc SL Nc (fun _ => 0) (fun _ => 0) SL SL_zero
    (fun n => by rw [SL_succ]; simp)
  rw [mk_zero, show PowerSeries.mk Nc = Cs from rfl, show PowerSeries.mk SL = Ls from rfl] at h
  exact h.trans (by ring)

lemma Ms_eq : Ms = X * (Rs + Cs * Ms) := by
  have h := mk_conv0 SR Nc LR (fun _ => 0) (fun _ => 0) LR LR_zero
    (fun n => by rw [LR_succ]; simp)
  rw [mk_zero, show PowerSeries.mk Nc = Cs from rfl, show PowerSeries.mk LR = Ms from rfl,
    show PowerSeries.mk SR = Rs from rfl] at h
  exact h.trans (by ring)

lemma Rs_eq : Rs = X * ((Rs + Cs) + Cs * Ms) := by
  have h := mk_conv0 (fun k => SR k + Nc k) Nc LR (fun _ => 0) (fun _ => 0) SR SR_zero
    (fun n => by rw [SR_succ]; simp)
  rw [mk_zero, mk_RC, show PowerSeries.mk Nc = Cs from rfl,
    show PowerSeries.mk LR = Ms from rfl] at h
  exact h.trans (by ring)

lemma Bs_eq : Bs = X * ((Bs + Cs - Ls) + Ls * Cs + Cs * Ms) := by
  have h := mk_conv0 (fun k => SB k + Nc k - SL k) SL Nc Nc LR SB SB_zero SB_succ
  rw [mk_BCL, show PowerSeries.mk Nc = Cs from rfl, show PowerSeries.mk SL = Ls from rfl,
    show PowerSeries.mk LR = Ms from rfl] at h
  exact h

lemma Ls_val : Ls = X * Cs ^ 2 := by
  have hL := Ls_eq
  have hC := Cs_eq
  linear_combination Cs * hL - Ls * hC

lemma Ms_val : Ms = X * Cs * Rs := by
  have hM := Ms_eq
  have hC := Cs_eq
  linear_combination Cs * hM - Ms * hC

lemma Rs_val : Rs = X * Cs ^ 2 := by
  have hR := Rs_eq
  have hM := Ms_val
  have hC := Cs_eq
  linear_combination Cs * (hR + X * Cs * hM) - Rs * (X * Cs + 1) * hC

lemma gf : Bs * (1 - X) = X * Cs + 2 * X ^ 3 * Cs ^ 4 := by
  have hB := Bs_eq
  have hL := Ls_val
  have hM := Ms_val
  have hR := Rs_val
  have hC := Cs_eq
  linear_combination hB + X * (Cs - 1) * hL + X * Cs * (hM + X * Cs * hR) + X ^ 2 * Cs ^ 2 * hC

lemma cat_unique (T : ℚ⟦X⟧) (hT : T = 1 + X * T ^ 2) : T = Cs := by
  have hC := Cs_eq
  have h : (T - Cs) * (1 - X * (T + Cs)) = 0 := by linear_combination hT - hC
  rcases mul_eq_zero.1 h with h1 | h1
  · exact sub_eq_zero.1 h1
  · exfalso
    have := congrArg constantCoeff h1
    simp at this

/-! ## The series of the former edition -/

noncomputable def R : PowerSeries ℚ := 1 - 4 * X
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

noncomputable def aP (n : ℕ) : ℚ :=
  coeff (n + 2)
    ((2 * X - 9 * X ^ 2 + 11 * X ^ 3 - 4 * X ^ 4 + (-2 * X + 5 * X ^ 2 - 3 * X ^ 3) * S)
      * (2 - 4 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹)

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

lemma num_eq : X ^ 2 * Bs * (2 - 4 * X + 2 * X ^ 2) =
    2 * X - 9 * X ^ 2 + 11 * X ^ 3 - 4 * X ^ 4 + (-2 * X + 5 * X ^ 2 - 3 * X ^ 3) * S := by
  rw [S_eq]
  have hg := gf
  have hC := Cs_eq
  linear_combination 2 * X ^ 2 * (1 - X) * hg
    + 4 * X ^ 2 * (X - 1) * (Cs ^ 2 * X ^ 2 + Cs * X - X + 1) * hC

lemma aP_eq (n : ℕ) : aP n = SB n := by
  have hu : (2 - 4 * X + 2 * X ^ 2 : PowerSeries ℚ) * (2 - 4 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      simp only [map_add, map_sub, map_mul, map_pow, constantCoeff_X]
      rw [map_ofNat]; norm_num)
  rw [aP, ← num_eq, mul_assoc, hu, mul_one, coeff_X_pow_mul', if_pos (by omega),
    show n + 2 - 2 = n by omega, Bs, coeff_mk]

/-! ## The former proof of the recurrence, for the coefficients of the series -/

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem former_rec : ∀ n : ℕ, 4 ≤ n →
    (2 * (n : ℚ) + 2) * aP n + (-13 * (n : ℚ) + 5) * aP (n - 1) + (23 * (n : ℚ) - 37) * aP (n - 2)
      + (-12 * (n : ℚ) + 30) * aP (n - 3) = 0 := by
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
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 8 * D A * X - C 52 * D A * X ^ 2 + C 92 * D A * X ^ 3 - C 48 * D A * X ^ 4 - C 8 * A
        + C 72 * A * X - C 148 * A * X ^ 2 + C 72 * A * X ^ 3 =
      C 16 * X ^ 3 - C 36 * X ^ 4 + C 48 * X ^ 5 := by
    refine mul_left_cancel₀ (a := (1 - 2 * X + X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-2 * X + 5 * X ^ 2 - 3 * X ^ 3)
      (A * (2 - 4 * X + 2 * X ^ 2) - (2 * X - 9 * X ^ 2 + 11 * X ^ 3 - 4 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination (-1) * h
  have c := congrArg (coeff (k + 6)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a228180_c2

open OMA.P_oeis_a228180_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228180_c2.main := by
  have hmk : PowerSeries.mk (fun n => (OMA.S_oeis_a228180_c2.sb n : ℚ)) = Bs := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, sb_eq, Bs, PowerSeries.coeff_mk]
  refine ⟨fun T hT => ?_, fun n hn => ?_⟩
  · rw [cat_unique T hT, hmk]
    exact gf
  · have h := former_rec n hn
    simp only [aP_eq, ← sb_eq] at h
    exact h
