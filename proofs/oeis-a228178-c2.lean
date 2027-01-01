import OMAStatements.S_oeis_a228178_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A228178 (boundary edges of all ordered trees).

Plan. `forests n` is the finite set of lists of ordered trees with n edges in all; a tree with n
edges is `node c` for a unique such list c. Removing the first tree of a list gives, with C the
number of lists and L, Rt, B the totals of the leftmost path, of the rightmost path and of the
boundary edges: C = 1 + x C^2, L = x (L + C) C, Rt = x ((Rt + C) + C Rt) and
B = x ((B - L) + (L + C) C + C Rt). Hence L = Rt = x C^3 and (1 - x) B = x C + 2 x^2 C^4. The
recurrence is the former proof (@Salofe and later) applied to C and this series.
-/

namespace OMA.P_oeis_a228178_c2
open OMA.S_oeis_a228178_c2 OMA.S_oeis_a228178_c2.OTree PowerSeries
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


lemma right_cast (t : OTree) (l : List OTree) :
    (fRight (t :: l) : ℚ) = (if l = [] then (rightLen t : ℚ) + 1 else 0) + fRight l := by
  cases l with
  | nil => simp [fRight_single, fRight_nil]
  | cons u l => simp [fRight_cons]

lemma boundary_cast (t : OTree) (l : List OTree) :
    (boundary (node (t :: l)) : ℚ) =
      (if l = [] then (boundary t : ℚ) - leftLen t else 0) + ((leftLen t : ℚ) + 1) + fRight l := by
  cases l with
  | nil => simp [boundary_single, fRight_nil]; ring
  | cons u l => simp [boundary_cons]

/-! ## The sums -/

noncomputable def Nc (n : ℕ) : ℚ := ∑ c ∈ forests n, 1
noncomputable def NL (n : ℕ) : ℚ := ∑ c ∈ forests n, (fLeft c : ℚ)
noncomputable def NR (n : ℕ) : ℚ := ∑ c ∈ forests n, (fRight c : ℚ)
noncomputable def NB (n : ℕ) : ℚ := ∑ c ∈ forests n, (boundary (node c) : ℚ)

lemma Nc_zero : Nc 0 = 1 := by simp [Nc, forests_zero]
lemma NL_zero : NL 0 = 0 := by simp [NL, forests_zero, fLeft]
lemma NR_zero : NR 0 = 0 := by simp [NR, forests_zero, fRight_nil]
lemma NB_zero : NB 0 = 0 := by simp [NB, forests_zero, boundary_nil]

lemma Nc_succ (n : ℕ) : Nc (n + 1) = ∑ k ∈ Finset.range (n + 1), Nc k * Nc (n - k) := by
  rw [Nc, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nc, Nc, Finset.sum_mul_sum]
  simp

lemma prod_left (k m : ℕ) : ∑ c ∈ forests k, ∑ l ∈ forests m, ((leftLen (node c) : ℚ) + 1) =
    (NL k + Nc k) * Nc m := by
  rw [NL, Nc, Nc, ← Finset.sum_add_distrib, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rw [leftLen_node]; ring

lemma prod_right (k m : ℕ) : ∑ c ∈ forests k, ∑ l ∈ forests m, (fRight l : ℚ) = Nc k * NR m := by
  rw [NR, Nc, Finset.sum_mul_sum]
  simp

lemma NL_succ (n : ℕ) : NL (n + 1) = ∑ k ∈ Finset.range (n + 1), (NL k + Nc k) * Nc (n - k) := by
  rw [NL, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← prod_left]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rw [fLeft_cons]; push_cast; ring

lemma NR_succ (n : ℕ) : NR (n + 1) = (NR n + Nc n) + ∑ k ∈ Finset.range (n + 1), Nc k * NR (n - k) := by
  rw [NR, sum_forests_succ]
  have e : ∀ k ∈ Finset.range (n + 1), (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (fRight (node c :: l) : ℚ)) =
      (∑ c ∈ forests k, ∑ l ∈ forests (n - k), (if l = [] then (rightLen (node c) : ℚ) + 1 else 0))
      + Nc k * NR (n - k) := by
    intro k _
    rw [← prod_right]
    simp only [right_cast, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sum_single]
  congr 1
  rw [NR, Nc, ← Finset.sum_add_distrib]
  simp [rightLen_node]

lemma NB_succ (n : ℕ) : NB (n + 1) = (NB n - NL n) +
    ∑ k ∈ Finset.range (n + 1), ((NL k + Nc k) * Nc (n - k) + Nc k * NR (n - k)) := by
  rw [NB, sum_forests_succ]
  have e : ∀ k ∈ Finset.range (n + 1), (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
      (boundary (node (node c :: l)) : ℚ)) =
      (∑ c ∈ forests k, ∑ l ∈ forests (n - k),
        (if l = [] then (boundary (node c) : ℚ) - leftLen (node c) else 0))
      + ((NL k + Nc k) * Nc (n - k) + Nc k * NR (n - k)) := by
    intro k _
    rw [← prod_left, ← prod_right]
    simp only [boundary_cast, Finset.sum_add_distrib]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sum_single]
  congr 1
  rw [NB, NL, ← Finset.sum_sub_distrib]
  simp [leftLen_node]

/-! ## The count -/

lemma bnd_eq (n : ℕ) : (bnd n : ℚ) = NB n := by
  have hs : {t : OTree | t.edges = n} = ↑((forests n).image node) := by
    ext t
    obtain ⟨c⟩ := t
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      OTree.node.injEq, exists_eq_right, edges_node, mem_forests]
  rw [bnd, hs, finsum_mem_coe_finset, Finset.sum_image (fun x _ y _ h => by cases h; rfl), NB]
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
noncomputable def Ls : ℚ⟦X⟧ := PowerSeries.mk NL
noncomputable def Rs : ℚ⟦X⟧ := PowerSeries.mk NR
noncomputable def Bs : ℚ⟦X⟧ := PowerSeries.mk NB

lemma mk_zero : PowerSeries.mk (fun _ => (0 : ℚ)) = 0 := by ext n; simp
lemma mk_LC : PowerSeries.mk (fun k => NL k + Nc k) = Ls + Cs := by ext n; simp [Ls, Cs]
lemma mk_RC : PowerSeries.mk (fun k => NR k + Nc k) = Rs + Cs := by ext n; simp [Rs, Cs]
lemma mk_BL : PowerSeries.mk (fun k => NB k - NL k) = Bs - Ls := by ext n; simp [Bs, Ls]

lemma Cs_eq : Cs = 1 + X * (Cs * Cs) := mk_conv _ _ _ Nc_zero Nc_succ

lemma Ls_eq : Ls = X * ((Ls + Cs) * Cs) := by
  have h := mk_conv0 (fun _ => 0) (fun k => NL k + Nc k) Nc (fun _ => 0) (fun _ => 0) NL NL_zero
    (fun n => by rw [NL_succ]; simp)
  rw [mk_zero, mk_LC, show PowerSeries.mk Nc = Cs from rfl] at h
  exact h.trans (by ring)

lemma Rs_eq : Rs = X * ((Rs + Cs) + Cs * Rs) := by
  have h := mk_conv0 (fun k => NR k + Nc k) Nc NR (fun _ => 0) (fun _ => 0) NR NR_zero
    (fun n => by rw [NR_succ]; simp)
  rw [mk_zero, mk_RC, show PowerSeries.mk Nc = Cs from rfl,
    show PowerSeries.mk NR = Rs from rfl] at h
  exact h.trans (by ring)

lemma Bs_eq : Bs = X * ((Bs - Ls) + (Ls + Cs) * Cs + Cs * Rs) := by
  have h := mk_conv0 (fun k => NB k - NL k) (fun k => NL k + Nc k) Nc Nc NR NB NB_zero NB_succ
  rw [mk_BL, mk_LC, show PowerSeries.mk Nc = Cs from rfl,
    show PowerSeries.mk NR = Rs from rfl] at h
  exact h

lemma Ls_val : Ls = X * Cs ^ 3 := by
  have hL := Ls_eq
  have hC := Cs_eq
  linear_combination Cs * hL - Ls * hC

lemma Rs_val : Rs = X * Cs ^ 3 := by
  have hR := Rs_eq
  have hC := Cs_eq
  linear_combination Cs ^ 2 * hR - Rs * (Cs + 1) * hC

lemma gf : Bs * (1 - X) = X * Cs + 2 * X ^ 2 * Cs ^ 4 := by
  have hB := Bs_eq
  have hL := Ls_val
  have hR := Rs_val
  have hC := Cs_eq
  linear_combination hB + X * (Cs - 1) * hL + X * Cs * hR + X * Cs * hC

lemma cat_unique (T : ℚ⟦X⟧) (hT : T = 1 + X * T ^ 2) : T = Cs := by
  have hC := Cs_eq
  have h : (T - Cs) * (1 - X * (T + Cs)) = 0 := by linear_combination hT - hC
  rcases mul_eq_zero.1 h with h1 | h1
  · exact sub_eq_zero.1 h1
  · exfalso
    have := congrArg constantCoeff h1
    simp at this

/-! ## The former proof of the recurrence, for the coefficients of G -/

theorem former_rec : ∀ T G : ℚ⟦X⟧, T = 1 + X * T ^ 2 →
    G * (1 - X) = X * T + 2 * X ^ 2 * T ^ 4 →
    ∀ n : ℕ, 4 ≤ n →
      2 * ((n : ℚ) + 3) * coeff (n + 1) G + 2 * (-7 * (n : ℚ) - 11) * coeff n G +
        (29 * (n : ℚ) + 7) * coeff (n - 1) G + (-21 * (n : ℚ) + 19) * coeff (n - 2) G +
        2 * (2 * (n : ℚ) - 5) * coeff (n - 3) G = 0 :=
  fun | T, G, hT, hG, k+4, _ => by
          have h2 : X*T^2 = T-1 := by linear_combination -hT
          let S := 1-2*X*T
          have hS : S^2 = 1-4*X := by linear_combination 4*X*h2
          have hL : (2*X^2-2*X^3)*G = 2-8*X+5*X^2 + (-2+4*X-X^2)*S := by
            linear_combination 2*X^2*hG + (4*X^2*(X*T^2+T-1)+4*X)*h2
          have a := congr(d⁄dX ℚ $hS)
          have b := congr(d⁄dX ℚ $hL)
          simp [← map_ofNat C] at a b
          simp only [map_ofNat] at a b
          have o : (4-22*X+36*X^2-23*X^3+2*X^4)*G +
              (2-14*X+29*X^2-21*X^3+4*X^4)*(X*d⁄dX ℚ G) = 6*X-4*X^2+5*X^3 := by
            apply mul_left_cancel₀ (mul_ne_zero (by simp [← map_ofNat C] : (4:ℚ⟦X⟧) ≠ 0) X_ne_zero)
            let V : ℚ⟦X⟧ := -2+4*X-X^2
            linear_combination -V*2*(1-4*X)*b + (2*(1-4*X)*(4-2*X)-4*V)*hL - V^2*(S*a-2*d⁄dX ℚ S*hS)
          have h := congr(coeff (k+5) $o)
          simp [sub_mul, add_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul', coeff_derivative, coeff_X_pow, coeff_X] at h ⊢
          linear_combination h

end OMA.P_oeis_a228178_c2

open OMA.P_oeis_a228178_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228178_c2.main := by
  have hmk : PowerSeries.mk (fun n => (OMA.S_oeis_a228178_c2.bnd n : ℚ)) = Bs := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, bnd_eq, Bs, PowerSeries.coeff_mk]
  refine ⟨fun T hT => ?_, fun n hn => ?_⟩
  · rw [cat_unique T hT, hmk]
    exact gf
  · have h := former_rec Cs Bs (by rw [sq]; exact Cs_eq) gf n hn
    simp only [Bs, PowerSeries.coeff_mk, ← bnd_eq] at h
    exact h
