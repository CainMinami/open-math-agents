import OMAStatements.S_oeis_a178520_c2
import Mathlib

/-!
Proof of the g.f. equation and of Mathar's recurrence for A178520 (ordered trees with no cherry).

Plan. `forests n` is the finite set of lists of ordered trees with n edges in all (counting one edge
from a new root to each tree of the list); a tree with n edges is `node c` for a unique such list c.
Removing the first tree of a nonempty list gives Fc (n+1) = Sum_k Tc k * Fc (n-k), where Fc counts
the lists all of whose vertices have no cherry and Tc the trees; a tree node c has no cherry iff
its list does and c is not [leaf, leaf], so Tc n = Fc n - [n = 2]. Hence F = 1 + x T F and
T = F - x^2, which gives (T + x^2)(1 - x T) = 1. The recurrence is then the former proof
(@ivillar, shortened by @Cameron-Lyons) applied to this series.
-/

namespace OMA.P_oeis_a178520_c2
open OMA.S_oeis_a178520_c2 OMA.S_oeis_a178520_c2.OTree PowerSeries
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

/-! ## A178520 -/

noncomputable def Fc (n : ℕ) : ℚ := ∑ c ∈ forests n, if FEvery NoCherry c then 1 else 0
noncomputable def Tc (n : ℕ) : ℚ := ∑ c ∈ forests n, if Every NoCherry (node c) then 1 else 0

lemma Every_node (P : List OTree → Prop) (c : List OTree) : Every P (node c) ↔ P c ∧ FEvery P c := by
  simp [Every]
lemma FEvery_cons (P : List OTree → Prop) (t : OTree) (l : List OTree) :
    FEvery P (t :: l) ↔ Every P t ∧ FEvery P l := by simp [FEvery]
lemma FEvery_nil (P : List OTree → Prop) : FEvery P [] := by simp [FEvery]

lemma Fc_zero : Fc 0 = 1 := by
  rw [Fc, forests_zero, Finset.sum_singleton, if_pos (FEvery_nil _)]

lemma Fc_succ (n : ℕ) : Fc (n + 1) = ∑ k ∈ Finset.range (n + 1), Tc k * Fc (n - k) := by
  rw [Fc, sum_forests_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Tc, Fc, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rw [FEvery_cons]
  split_ifs <;> simp_all

def leaf : OTree := node []

lemma NoCherry_iff (c : List OTree) : ¬ NoCherry c ↔ c = [leaf, leaf] := by
  unfold NoCherry
  rw [not_not]
  constructor
  · rintro ⟨h2, hl⟩
    match c, h2 with
    | [t1, t2], _ =>
      obtain ⟨c1⟩ := t1
      obtain ⟨c2⟩ := t2
      have e1 := hl (node c1) (by simp)
      have e2 := hl (node c2) (by simp)
      simp only [IsLeaf] at e1 e2
      rw [e1, e2]; rfl
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ht
    rw [ht]; simp [leaf, IsLeaf]

lemma Tc_eq (n : ℕ) : Tc n = Fc n - if n = 2 then 1 else 0 := by
  have h : ∀ c ∈ forests n, (if Every NoCherry (node c) then (1 : ℚ) else 0) =
      (if FEvery NoCherry c then 1 else 0) - if c = [leaf, leaf] then 1 else 0 := by
    intro c _
    rw [Every_node]
    by_cases hc : c = [leaf, leaf]
    · have h1 : ¬ NoCherry c := (NoCherry_iff c).2 hc
      have h2 : FEvery NoCherry c := by
        rw [hc]
        simp [FEvery, Every, leaf, NoCherry]
      subst hc
      simp [h1, h2]
    · have h1 : NoCherry c := by
        by_contra h; exact hc ((NoCherry_iff c).1 h)
      simp [h1, hc]
  rw [Tc, Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Fc, Finset.sum_ite_eq']
  congr 1
  have : [leaf, leaf] ∈ forests n ↔ n = 2 := by
    rw [mem_forests]; simp [fEdges, leaf, edges]; omega
  by_cases hn : n = 2
  · rw [if_pos (this.2 hn), if_pos hn]
  · rw [if_neg (fun h => hn (this.1 h)), if_neg hn]


/-! ## The series -/

noncomputable def Fs : ℚ⟦X⟧ := PowerSeries.mk Fc
noncomputable def Ts : ℚ⟦X⟧ := PowerSeries.mk Tc

lemma Fs_eq : Fs = 1 + X * (Ts * Fs) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [Fs, Fc_zero]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Fs, Ts, coeff_mk]
    rw [Fc_succ]

lemma Ts_eq : Ts = Fs - X ^ 2 := by
  refine PowerSeries.ext fun n => ?_
  simp only [Ts, Fs, coeff_mk, map_sub, coeff_X_pow, Tc_eq]

lemma a_eq (n : ℕ) : (a n : ℚ) = Tc n := by
  rw [a, ncard_trees n (fun t => Every NoCherry t), Tc]
  push_cast
  rfl

lemma mk_a : PowerSeries.mk (fun n => (a n : ℚ)) = Ts := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_mk, Ts, a_eq]

lemma gf : (Ts + X ^ 2) * (1 - X * Ts) = 1 := by
  have h1 := Fs_eq
  have h2 := Ts_eq
  linear_combination (1 - X * Ts) * h2 + h1

/-! ## The former proof of the recurrence, for any solution of the g.f. equation -/

theorem elim_oeis_a178520 {R : Type} [CommRing R] (b c u P I D : R) (h1 : D * P = u) (hI : P * I = 1)
    (h3 : b * u + c * P = 0) : b * D + c = 0 := by
  grobner

theorem ident_oeis_a178520 {R : Type} [CommRing R] (X G : R) (h : (G + X ^ 2) * (1 - X * G) = 1) :
    (X + X ^ 2 + X ^ 3 - 82 * X ^ 4 + 10 * X ^ 5 + 42 * X ^ 6 + X ^ 7 + 5 * X ^ 8 + 21 * X ^ 9) * (-2 * X + G ^ 2 + 3 * X ^ 2 * G) + ((1 + 3 * X + 11 * X ^ 2 - 43 * X ^ 3 - 5 * X ^ 4 - 21 * X ^ 5 - 2 * X ^ 6 - 10 * X ^ 7 - 42 * X ^ 8) * G - (1 + 5 * X + 18 * X ^ 2 - 10 * X ^ 3 - 38 * X ^ 4 + 102 * X ^ 5 - 15 * X ^ 6 - 63 * X ^ 7)) * (1 - 2 * X * G - X ^ 3) = 0 := by
  grobner

theorem former_rec : ∀ G : ℚ⟦X⟧, (G + X ^ 2) * (1 - X * G) = 1 →
    ∀ n : ℕ, 8 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (2 + (n : ℚ)) * coeff (n - 1) G +
        (9 + (n : ℚ)) * coeff (n - 2) G + (203 - 82 * (n : ℚ)) * coeff (n - 3) G +
        (-45 + 10 * (n : ℚ)) * coeff (n - 4) G + (-231 + 42 * (n : ℚ)) * coeff (n - 5) G +
        (-8 + (n : ℚ)) * coeff (n - 6) G + (-45 + 5 * (n : ℚ)) * coeff (n - 7) G +
        (-210 + 21 * (n : ℚ)) * coeff (n - 8) G = 0 := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  have h1 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow] at h1
  have h1' : d⁄dX ℚ G * (1 - 2 * X * G - X ^ 3) = (-2 * X + G ^ 2 + 3 * X ^ 2 * G) := by linear_combination h1
  have key : (d⁄dX ℚ (X * G)) + 2 * (X * (G)) + (X * (d⁄dX ℚ (X * G))) + 10 * (X * (X * (G))) + (X * (X * (d⁄dX ℚ (X * G)))) + 39 * (X * (X * (X * (G)))) - 82 * (X * (X * (X * (d⁄dX ℚ (X * G))))) - 15 * (X * (X * (X * (X * (G))))) + 10 * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))) - 63 * (X * (X * (X * (X * (X * (G)))))) + 42 * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G))))))) - 3 * (X * (X * (X * (X * (X * (X * (G))))))) + (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))))) - 15 * (X * (X * (X * (X * (X * (X * (X * (G)))))))) + 5 * (X * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G))))))))) - 63 * (X * (X * (X * (X * (X * (X * (X * (X * (G))))))))) + 21 * (X * (X * (X * (X * (X * (X * (X * (X * (d⁄dX ℚ (X * G)))))))))) = 1 + 5 * X + 18 * X ^ 2 - 10 * X ^ 3 - 38 * X ^ 4 + 102 * X ^ 5 - 15 * X ^ 6 - 63 * X ^ 7 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination elim_oeis_a178520 (X + X ^ 2 + X ^ 3 - 82 * X ^ 4 + 10 * X ^ 5 + 42 * X ^ 6 + X ^ 7 + 5 * X ^ 8 + 21 * X ^ 9) ((1 + 3 * X + 11 * X ^ 2 - 43 * X ^ 3 - 5 * X ^ 4 - 21 * X ^ 5 - 2 * X ^ 6 - 10 * X ^ 7 - 42 * X ^ 8) * G - (1 + 5 * X + 18 * X ^ 2 - 10 * X ^ 3 - 38 * X ^ 4 + 102 * X ^ 5 - 15 * X ^ 6 - 63 * X ^ 7)) _ _ _ _ h1'
      (PowerSeries.mul_inv_cancel _ (by simp [c0, ← map_ofNat (C (R := ℚ))] <;> norm_num)) (ident_oeis_a178520 X G hG)
  have := congrArg (coeff (m + 8)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this

end OMA.P_oeis_a178520_c2

open OMA.P_oeis_a178520_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a178520_c2.main := by
  rw [mk_a]
  refine ⟨gf, fun n hn => ?_⟩
  have h := former_rec Ts gf n hn
  simp only [Ts, PowerSeries.coeff_mk] at h
  simp only [a_eq]
  exact h
