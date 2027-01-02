import OMAStatements.S_oeis_a071684_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A071684 (plane trees with an odd number of leaves).

Plan. `forests n` is the finite set of lists of plane trees with n edges in all (one edge from a new
root to each tree of the list); a tree with n edges is `node c` for a unique such list c. Removing
the first tree gives, for the number Fc of lists, Fc (n+1) = Sum_k Fc k Fc (n-k), so C = 1 + x C^2,
and for the signed sums Fsg (weight (-1)^(leaves)) Fsg (n+1) = Sum_k Tsg k Fsg (n-k), where the tree
sum Tsg n = Fsg n - 2 [n = 0] (only the one-vertex tree, a leaf, differs from its empty list). With
V = Sum Tsg n x^n this is V + 2 = 1 + x V (V + 2). The odd count is (Fc - Tsg)/2, so 2 Sum Od x^n =
C - V. The square roots with constant term 1 are T = 1 - 2xC and W = 1 - 2x - 2xV, which gives the
g.f.; the recurrence is the former proof (@thatoneguy006) applied to these T, W and the count.
-/

namespace OMA.P_oeis_a071684_c2
open OMA.S_oeis_a071684_c2 OMA.S_oeis_a071684_c2.OTree PowerSeries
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


/-! ## Leaves -/

lemma leaves_nil : leaves (node []) = 1 := by simp [leaves]
lemma leaves_cons (t : OTree) (l : List OTree) : leaves (node (t :: l)) = fLeaves (t :: l) := by
  simp [leaves, fLeaves]
lemma fLeaves_cons (t : OTree) (l : List OTree) : fLeaves (t :: l) = leaves t + fLeaves l := by
  simp [fLeaves]

lemma nil_mem_forests (n : ℕ) : [] ∈ forests n ↔ n = 0 := by
  rw [mem_forests, fEdges_nil]; exact eq_comm

/-! ## The sums over lists -/

noncomputable def Fc (n : ℕ) : ℚ := ∑ c ∈ forests n, 1
noncomputable def Fsg (n : ℕ) : ℚ := ∑ c ∈ forests n, (-1 : ℚ) ^ (fLeaves c)
noncomputable def Tsg (n : ℕ) : ℚ := ∑ c ∈ forests n, (-1 : ℚ) ^ (leaves (node c))
noncomputable def Od (n : ℕ) : ℚ := ∑ c ∈ forests n, if Odd (leaves (node c)) then 1 else 0

lemma Fc_zero : Fc 0 = 1 := by simp [Fc, forests_zero]
lemma Fsg_zero : Fsg 0 = 1 := by simp [Fsg, forests_zero, fLeaves]

lemma Fc_succ (n : ℕ) : Fc (n + 1) = ∑ k ∈ Finset.range (n + 1), Fc k * Fc (n - k) := by
  rw [Fc, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fc, Fc, Finset.sum_mul_sum]
  simp

lemma Fsg_succ (n : ℕ) : Fsg (n + 1) = ∑ k ∈ Finset.range (n + 1), Tsg k * Fsg (n - k) := by
  rw [Fsg, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Tsg, Fsg, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rw [fLeaves_cons, pow_add]

lemma Tsg_eq (n : ℕ) : Tsg n = Fsg n - if n = 0 then 2 else 0 := by
  have h : ∀ c ∈ forests n, (-1 : ℚ) ^ (leaves (node c)) =
      (-1 : ℚ) ^ (fLeaves c) - if c = [] then 2 else 0 := by
    intro c _
    cases c with
    | nil => rw [leaves_nil]; norm_num [fLeaves]
    | cons t l => rw [leaves_cons, if_neg (List.cons_ne_nil t l), sub_zero]
  rw [Tsg, Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Fsg, Finset.sum_ite_eq']
  by_cases hn : n = 0
  · rw [if_pos ((nil_mem_forests n).2 hn), if_pos hn]
  · rw [if_neg (fun h => hn ((nil_mem_forests n).1 h)), if_neg hn]

lemma Od_eq (n : ℕ) : 2 * Od n = Fc n - Tsg n := by
  rw [Od, Fc, Tsg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : Odd (leaves (node c))
  · rw [if_pos h, h.neg_one_pow]; norm_num
  · rw [if_neg h, (Nat.not_odd_iff_even.1 h).neg_one_pow]; norm_num

lemma Od_zero : Od 0 = 1 := by
  rw [Od, forests_zero, Finset.sum_singleton, leaves_nil, if_pos odd_one]

lemma a_eq (n : ℕ) : (a n : ℚ) = if n = 0 then 0 else Od n := by
  rw [a]
  split_ifs with hn
  · simp
  · rw [ncard_trees n (fun t => Odd t.leaves), Od]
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

noncomputable def Cs : ℚ⟦X⟧ := PowerSeries.mk Fc
noncomputable def Ss : ℚ⟦X⟧ := PowerSeries.mk Fsg
noncomputable def Vs : ℚ⟦X⟧ := PowerSeries.mk Tsg
noncomputable def Os : ℚ⟦X⟧ := PowerSeries.mk Od

lemma Cs_eq : Cs = 1 + X * (Cs * Cs) := mk_conv _ _ _ Fc_zero Fc_succ
lemma Ss_eq : Ss = 1 + X * (Vs * Ss) := mk_conv _ _ _ Fsg_zero Fsg_succ

lemma Vs_eq : Vs = Ss - 2 := by
  refine PowerSeries.ext fun n => ?_
  simp only [Vs, Ss, coeff_mk, map_sub, Tsg_eq]
  rw [show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) from (map_ofNat _ 2).symm, coeff_C]

lemma Os_eq : 2 * Os = Cs - Vs := by
  refine PowerSeries.ext fun n => ?_
  rw [show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) from (map_ofNat _ 2).symm, coeff_C_mul]
  simp only [Os, Cs, Vs, coeff_mk, map_sub, Od_eq]

lemma mk_a : PowerSeries.mk (fun n => (a n : ℚ)) = Os - 1 := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_mk, map_sub, coeff_one, Os, a_eq]
  cases n with
  | zero => simp [Od_zero]
  | succ n => simp

lemma sq_unique (A B : ℚ⟦X⟧) (h : A ^ 2 = B ^ 2) (hA : coeff 0 A = 1) (hB : coeff 0 B = 1) :
    A = B := by
  have h2 : (A - B) * (A + B) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · have := congrArg (coeff 0) h3
    rw [map_add, hA, hB, map_zero] at this
    norm_num at this

noncomputable def T0 : ℚ⟦X⟧ := 1 - 2 * X * Cs
noncomputable def W0 : ℚ⟦X⟧ := 1 - 2 * X - 2 * X * Vs

lemma T0_sq : T0 ^ 2 = 1 - 4 * X := by
  have h := Cs_eq
  unfold T0
  linear_combination (-4 * X) * h

lemma W0_sq : W0 ^ 2 = 1 + 4 * X ^ 2 := by
  have h1 := Ss_eq
  have h2 := Vs_eq
  have h : Vs + 2 = 1 + X * (Vs * (Vs + 2)) := by
    rw [h2] at h1 ⊢; linear_combination h1
  unfold W0
  linear_combination (-4 * X) * h

lemma T0_c : coeff 0 T0 = 1 := by simp [T0]
lemma W0_c : coeff 0 W0 = 1 := by simp [W0]

lemma gf : 4 * X * PowerSeries.mk (fun n => (a n : ℚ)) = W0 - T0 - 2 * X := by
  rw [mk_a]
  have h := Os_eq
  unfold W0 T0
  linear_combination (2 * X) * h

/-! ## The former proof of the recurrence (@thatoneguy006), for the coefficients of G -/

theorem former_rec : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X →
    coeff 0 T = 1 →
    W ^ 2 = 1 + 4 * X ^ 2 →
    coeff 0 W = 1 →
    4 * X * G = W - T - 2 * X →
    coeff 0 G = 0 →
    ∀ n : ℕ, 4 ≤ n →
      (-37 * (n : ℚ) - 27 * (n : ℚ) ^ 2 + 10 * (n : ℚ) ^ 3) * coeff n G + (182 * (n : ℚ) - 84 * (n : ℚ) ^ 2 + 10 * (n : ℚ) ^ 3) * coeff (n - 1) G +
        (1428 - 2240 * (n : ℚ) + 1080 * (n : ℚ) ^ 2 - 160 * (n : ℚ) ^ 3) * coeff (n - 2) G + (-2184 + 1736 * (n : ℚ) - 456 * (n : ℚ) ^ 2 + 40 * (n : ℚ) ^ 3) * coeff (n - 3) G +
        (22848 - 23440 * (n : ℚ) + 7632 * (n : ℚ) ^ 2 - 800 * (n : ℚ) ^ 3) * coeff (n - 4) G = 0 := by
  intro T W G hT _ hW _ hG _ n hn
  have d4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := Derivation.map_natCast (derivative ℚ) 4
  have dt := congrArg (derivative ℚ) hT
  have dw := congrArg (derivative ℚ) hW
  simp [Derivation.leibniz, sq, d4] at dt dw
  have t : 2*((1-4*X)*d⁄dX ℚ T + 2*T) = 0 := by
    linear_combination T*dt - 2*d⁄dX ℚ T*hT
  have w : 2*((1+4*X^2)*d⁄dX ℚ W - 4*X*W) = 0 := by
    linear_combination W*dw - 2*d⁄dX ℚ W*hW
  have g (k : ℕ) : coeff k G =
      (coeff (k+1) W - coeff (k+1) T - (if k = 0 then 2 else 0))/4 := by
    have e := congrArg (coeff (k+1)) hG
    simp [mul_assoc, ← map_ofNat C, coeff_C] at e
    linear_combination e/4
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let z : ℚ := m+4
  have u (k : ℕ) := congrArg (coeff (k+1)) t
  have v (k : ℕ) := congrArg (coeff (k+2)) w
  simp [Nat.reduceSubDiff,g]
  linear_combination (norm := (simp [z,add_mul,sub_mul,sq,mul_assoc,← map_ofNat C,coeff_derivative]; split <;> (try subst m) <;> ring))
    (z*(10*z-37) * (v (m+2) - u (m+3)) +
      2*(5*z^2-42*z+91)*v (m+1) - 4*(2*z-7)*(25*z-51)*v m -
      2*(25*z^2-126*z+128)*u (m+2) - 4*(10*z^2-47*z+27)*u (m+1) -
      8*(z-4)*(25*z-51)*u m)/8

end OMA.P_oeis_a071684_c2

open OMA.P_oeis_a071684_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a071684_c2.main := by
  refine ⟨fun T W hT hT0 hW hW0 => ?_, fun n hn => ?_⟩
  · rw [sq_unique T T0 (hT.trans T0_sq.symm) hT0 T0_c, sq_unique W W0 (hW.trans W0_sq.symm) hW0 W0_c]
    exact gf
  · have h := former_rec T0 W0 _ T0_sq T0_c W0_sq W0_c gf
      (by rw [PowerSeries.coeff_mk, OMA.P_oeis_a071684_c2.a_eq, if_pos rfl]) n hn
    simp only [PowerSeries.coeff_mk] at h
    exact h
