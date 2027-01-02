import OMAStatements.S_oeis_a071684_c2
import Mathlib

-- Source: https://oeis.org/A071684
-- Credit: R. J. Mathar, recurrence; V. Jovovic, generating function; S.-P. Eu, S.-C. Liu, Y.-N. Yeh, odd or even on plane trees. Original Lean proof on main by pankajarm (Claude Code). Recurrence argument from the former edition by @thatoneguy006. Shortened by grok.

namespace OMA.P_oeis_a071684_c2
open OMA.S_oeis_a071684_c2 OMA.S_oeis_a071684_c2.OTree PowerSeries Finset
open Classical

noncomputable def forests : ℕ → Finset (List OTree)
  | 0 => {[]}
  | n + 1 => (range (n + 1)).attach.biUnion fun k =>
      (forests k.1 ×ˢ forests (n - k.1)).image fun p => node p.1 :: p.2
termination_by n => n
decreasing_by all_goals have := mem_range.1 k.2; omega

lemma mem_forests (n : ℕ) (l : List OTree) : l ∈ forests n ↔ fEdges l = n := by
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match n, l with
    | 0, [] => simp [forests, fEdges]
    | 0, _ :: _ => simp [forests, fEdges]
    | n + 1, [] => simp [forests, fEdges]
    | n + 1, t :: l =>
      obtain ⟨c⟩ := t
      simp only [forests, mem_biUnion, mem_attach, true_and, mem_image, mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨k, hk⟩, c', l', ⟨hc, hl⟩, he⟩
        simp only [List.cons.injEq, node.injEq] at he
        have hk' := mem_range.1 hk
        rw [← he.1, ← he.2, fEdges, edges, (ih k (by omega) c').1 hc, (ih (n - k) (by omega) l').1 hl]
        omega
      · intro h
        rw [fEdges, edges] at h
        refine ⟨⟨fEdges c, mem_range.2 (by omega)⟩, c, l, ⟨?_, ?_⟩, rfl⟩
        · exact (ih (fEdges c) (by omega) c).2 rfl
        · exact (ih (n - fEdges c) (by omega) l).2 (by omega)

lemma sum_forests_succ {R : Type*} [AddCommMonoid R] (g : List OTree → R) (n : ℕ) :
    ∑ l ∈ forests (n + 1), g l =
      ∑ k ∈ range (n + 1), ∑ c ∈ forests k, ∑ l ∈ forests (n - k), g (node c :: l) := by
  rw [forests, sum_biUnion]
  · rw [← sum_attach (range (n + 1))]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_image, sum_product]
    intro a _ b _ h
    simp only [List.cons.injEq, node.injEq] at h
    exact Prod.ext h.1 h.2
  · intro k1 _ k2 _ hne
    refine disjoint_left.2 fun l h1 h2 => hne ?_
    simp only [mem_image, mem_product, Prod.exists] at h1 h2
    obtain ⟨c1, l1, ⟨hc1, _⟩, rfl⟩ := h1
    obtain ⟨c2, l2, ⟨hc2, _⟩, he⟩ := h2
    simp only [List.cons.injEq, node.injEq] at he
    rw [he.1, mem_forests] at hc2
    rw [mem_forests] at hc1
    exact Subtype.ext (hc1.symm.trans hc2)

lemma ncard_trees (n : ℕ) (Q : OTree → Prop) :
    Set.ncard {t : OTree | t.edges = n ∧ Q t} = ∑ c ∈ forests n, if Q (node c) then 1 else 0 := by
  have : {t : OTree | t.edges = n ∧ Q t} = ↑(((forests n).filter fun c => Q (node c)).image node) := by
    ext t
    obtain ⟨c⟩ := t
    simp [edges, mem_forests]
  rw [this, Set.ncard_coe_finset, card_image_of_injective _ (fun _ _ h => node.inj h), card_filter]

lemma nil_mem_forests (n : ℕ) : [] ∈ forests n ↔ n = 0 := by
  rw [mem_forests]; simp [fEdges, eq_comm]

noncomputable def Fc (n : ℕ) : ℚ := ∑ c ∈ forests n, 1
noncomputable def Fsg (n : ℕ) : ℚ := ∑ c ∈ forests n, (-1 : ℚ) ^ fLeaves c
noncomputable def Tsg (n : ℕ) : ℚ := ∑ c ∈ forests n, (-1 : ℚ) ^ leaves (node c)
noncomputable def Od (n : ℕ) : ℚ := ∑ c ∈ forests n, if Odd (leaves (node c)) then 1 else 0

lemma Fc_zero : Fc 0 = 1 := by simp [Fc, forests]
lemma Fsg_zero : Fsg 0 = 1 := by simp [Fsg, forests, fLeaves]

lemma Fc_succ (n : ℕ) : Fc (n + 1) = ∑ k ∈ range (n + 1), Fc k * Fc (n - k) := by
  rw [Fc, sum_forests_succ]
  refine sum_congr rfl fun k _ => ?_
  rw [Fc, Fc, sum_mul_sum]
  simp

lemma Fsg_succ (n : ℕ) : Fsg (n + 1) = ∑ k ∈ range (n + 1), Tsg k * Fsg (n - k) := by
  rw [Fsg, sum_forests_succ]
  refine sum_congr rfl fun k _ => ?_
  rw [Tsg, Fsg, sum_mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun l _ => ?_
  rw [fLeaves, pow_add]

lemma Tsg_eq (n : ℕ) : Tsg n = Fsg n - if n = 0 then 2 else 0 := by
  have h : ∀ c ∈ forests n, (-1 : ℚ) ^ leaves (node c) =
      (-1 : ℚ) ^ fLeaves c - if c = [] then 2 else 0 := by
    intro c _
    cases c with
    | nil => simp [leaves, fLeaves]; norm_num
    | cons t l => simp [leaves, fLeaves]
  rw [Tsg, sum_congr rfl h, sum_sub_distrib, ← Fsg, sum_ite_eq']
  by_cases hn : n = 0
  · rw [if_pos ((nil_mem_forests n).2 hn), if_pos hn]
  · rw [if_neg (fun h => hn ((nil_mem_forests n).1 h)), if_neg hn]

lemma Od_eq (n : ℕ) : 2 * Od n = Fc n - Tsg n := by
  rw [Od, Fc, Tsg, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : Odd (leaves (node c))
  · rw [if_pos h, h.neg_one_pow]; norm_num
  · rw [if_neg h, (Nat.not_odd_iff_even.1 h).neg_one_pow]; norm_num

lemma Od_zero : Od 0 = 1 := by
  rw [Od, forests, sum_singleton]; simp [leaves]

lemma a_eq (n : ℕ) : (a n : ℚ) = if n = 0 then 0 else Od n := by
  rw [a]
  split_ifs with hn
  · simp
  · rw [ncard_trees n (fun t => Odd t.leaves), Od]
    push_cast
    rfl

lemma mk_conv (f g h : ℕ → ℚ) (h0 : h 0 = 1)
    (hs : ∀ n, h (n + 1) = ∑ k ∈ range (n + 1), f k * g (n - k)) :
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
    simp [mul_assoc, ← map_ofNat PowerSeries.C, coeff_C] at e
    linear_combination e/4
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let z : ℚ := m+4
  have u (k : ℕ) := congrArg (coeff (k+1)) t
  have v (k : ℕ) := congrArg (coeff (k+2)) w
  simp [Nat.reduceSubDiff,g]
  linear_combination (norm := (simp [z,add_mul,sub_mul,sq,mul_assoc,← map_ofNat PowerSeries.C,coeff_derivative]; split <;> (try subst m) <;> ring))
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
      (by rw [PowerSeries.coeff_mk, a_eq, if_pos rfl]) n hn
    simp only [PowerSeries.coeff_mk] at h
    exact h
