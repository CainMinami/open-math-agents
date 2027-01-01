import OMAStatements.S_oeis_a061639_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A061639 (planted plane trees with every 2-valent
node isolated).

Plan. `forests n` is the finite set of lists of plane trees with n edges in all; a tree with n
edges is `node c` for a unique such list c, and a planted tree with n + 1 non-root nodes is
`node [s]` for a unique tree s with n edges. For the trees s all of whose vertices satisfy
NoOneOne, let A, B, F, E be the g.f. (by edges) of the trees, of the trees whose root has one
child, of the lists, and of the lists that fail NoOneOne at the root (a single tree whose root has
one child). Removing the first tree of a list gives F = 1 + x A F, A = F - E, E = x B and
B = x (A - B). Hence (1 + x + x^2) A (1 - x A) = 1 + x, so U = 1 + x + x^2 - 2 (1 + x + x^2) x A
squares to R with constant term 1 and equals S; the count has g.f. x A = (1 + x + x^2 - S)/(2 + 2x + 2x^2).
The recurrence is the former proof applied to these coefficients.
-/

namespace OMA.P_oeis_a061639_c2
open OMA.S_oeis_a061639_c2 OMA.S_oeis_a061639_c2.OTree PowerSeries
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


lemma Every_node (P : List OTree → Prop) (c : List OTree) : Every P (node c) ↔ P c ∧ FEvery P c := by
  simp [Every]
lemma FEvery_cons (P : List OTree → Prop) (t : OTree) (l : List OTree) :
    FEvery P (t :: l) ↔ Every P t ∧ FEvery P l := by simp [FEvery]
lemma FEvery_nil (P : List OTree → Prop) : FEvery P [] := by simp [FEvery]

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
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range (n + 1)) n, if_pos (Finset.self_mem_range_succ n)]

noncomputable def ind (p : Prop) : ℚ := if p then 1 else 0

noncomputable def Fg (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (FEvery NoOneOne c)
noncomputable def Tg (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (Every NoOneOne (node c))
noncomputable def Bg (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (Every NoOneOne (node c) ∧ c.length = 1)
noncomputable def Eg (n : ℕ) : ℚ := ∑ c ∈ forests n, ind (FEvery NoOneOne c ∧ ¬ NoOneOne c)

lemma ind_and_not (p q : Prop) : ind p = ind (q ∧ p) + ind (p ∧ ¬ q) := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma Fg_zero : Fg 0 = 1 := by
  rw [Fg, forests_zero, Finset.sum_singleton, ind, if_pos (FEvery_nil _)]

lemma Fg_succ (n : ℕ) : Fg (n + 1) = ∑ k ∈ Finset.range (n + 1), Tg k * Fg (n - k) := by
  rw [Fg, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Tg, Fg, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rw [FEvery_cons]
  unfold ind
  split_ifs <;> simp_all

lemma Tg_eq (n : ℕ) : Tg n = Fg n - Eg n := by
  rw [Tg, Fg, Eg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Every_node, ind_and_not (FEvery NoOneOne c) (NoOneOne c)]
  ring

lemma outdeg_node (c : List OTree) : outdeg (node c) = c.length := by simp [outdeg]

lemma NoOneOne_cons (t : OTree) (l : List OTree) :
    ¬ NoOneOne (t :: l) ↔ l = [] ∧ outdeg t = 1 := by
  unfold NoOneOne
  rw [not_not]
  constructor
  · rintro ⟨h1, h2⟩
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons _ _ => simp at h1
    exact ⟨hl, h2 t (by simp)⟩
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, fun s hs => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [hs]; exact h

lemma Eg_zero : Eg 0 = 0 := by
  rw [Eg, forests_zero, Finset.sum_singleton, ind, if_neg]
  rintro ⟨_, h⟩
  exact h (by simp [NoOneOne])

lemma Eg_succ (n : ℕ) : Eg (n + 1) = Bg n := by
  rw [Eg, sum_forests_succ, Bg, ← sum_single]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [FEvery_cons, NoOneOne_cons, outdeg_node]
  by_cases hl : l = []
  · subst hl
    rw [if_pos rfl]
    unfold ind
    simp [FEvery_nil]
  · rw [if_neg hl]
    unfold ind
    simp [hl]

lemma Bg_zero : Bg 0 = 0 := by
  rw [Bg, forests_zero, Finset.sum_singleton, ind, if_neg]
  simp

lemma Bg_succ (n : ℕ) : Bg (n + 1) = Tg n - Bg n := by
  rw [Bg, sum_forests_succ, Tg, Bg, ← Finset.sum_sub_distrib, ← sum_single]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = []
  · subst hl
    rw [if_pos rfl, Every_node, FEvery_cons, Every_node]
    have e : NoOneOne [node c] ↔ ¬ c.length = 1 := by
      unfold NoOneOne
      simp [outdeg_node]
    rw [e]
    unfold ind
    by_cases h1 : c.length = 1 <;> by_cases h2 : NoOneOne c ∧ FEvery NoOneOne c <;>
      simp [h1, h2, FEvery_nil]
  · rw [if_neg hl]
    unfold ind
    rw [if_neg]
    rintro ⟨_, h⟩
    cases l with
    | nil => exact hl rfl
    | cons _ _ => simp at h

/-! ## The count of planted trees -/

lemma a_zero : (a 0 : ℚ) = 0 := by
  have : {t : OTree | t.edges = 0 ∧ ∃ s : OTree, t = OTree.node [s] ∧ s.Every NoOneOne} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro h ⟨s, rfl, _⟩
    rw [edges_node, fEdges_cons, fEdges_nil] at h
    omega
  rw [a, this, Set.ncard_empty]; simp

lemma a_succ (n : ℕ) : (a (n + 1) : ℚ) = Tg n := by
  have : {t : OTree | t.edges = n + 1 ∧ ∃ s : OTree, t = OTree.node [s] ∧ s.Every NoOneOne} =
      (fun s => OTree.node [s]) '' {s : OTree | s.edges = n ∧ s.Every NoOneOne} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h, s, rfl, hs⟩
      rw [edges_node, fEdges_cons, fEdges_nil] at h
      exact ⟨s, ⟨by omega, hs⟩, rfl⟩
    · rintro ⟨s, ⟨h, hs⟩, rfl⟩
      refine ⟨?_, s, rfl, hs⟩
      rw [edges_node, fEdges_cons, fEdges_nil]; omega
  rw [a, this, Set.ncard_image_of_injective _ (fun x y h => by
      simp only [OTree.node.injEq, List.cons.injEq, and_true] at h; exact h),
    ncard_trees n (fun s => s.Every NoOneOne), Tg]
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
    refine PowerSeries.ext fun n => ?_
    simp [As, Bs]
  rw [h2] at h1
  exact h1
lemma As_eq : As = Fs - Es := by
  refine PowerSeries.ext fun n => ?_
  simp only [As, Fs, Es, coeff_mk, map_sub, Tg_eq]

lemma key : (1 + X + X ^ 2) * As * (1 - X * As) = 1 + X := by
  have hF := Fs_eq
  have hA := As_eq
  have hE := Es_eq
  have hB := Bs_eq
  rw [hE] at hA
  linear_combination (1 + X) * (1 - X * As) * hA + (1 + X) * hF - X * (1 - X * As) * hB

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

lemma S_eq : S = 1 + X + X ^ 2 - 2 * (1 + X + X ^ 2) * X * As := by
  have h2 : (S - (1 + X + X ^ 2 - 2 * (1 + X + X ^ 2) * X * As)) *
      (S + (1 + X + X ^ 2 - 2 * (1 + X + X ^ 2) * X * As)) = 0 := by
    have hk := key
    have hs := S_sq
    rw [R] at hs
    linear_combination hs + (4 * X * (1 + X + X ^ 2)) * hk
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

/-! ## The former proof of the recurrence, for the coefficients of the g.f. -/

noncomputable def aP (n : ℕ) : ℚ :=
  coeff n ((1 + X + X ^ 2 - S) * (2 + 2 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹)

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem former_rec : ∀ n : ℕ, 4 ≤ n →
    (n : ℚ) * aP n + (-2 * (n : ℚ) + 4) * aP (n - 1) + (-5 * (n : ℚ) + 14) * aP (n - 2)
      + (-6 * (n : ℚ) + 18) * aP (n - 3) + (-3 * (n : ℚ) + 12) * aP (n - 4) = 0 := by
  have s : S ^ 2 = R := S_sq
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold aP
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
theorem OMA.solution : type_of% @OMA.S_oeis_a061639_c2.main := by
  refine ⟨count_gf, fun n hn => ?_⟩
  have h := former_rec n hn
  simp only [aP, ← count_gf] at h
  exact h
