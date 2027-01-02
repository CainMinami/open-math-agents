import OMAStatements.S_oeis_a228180_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A228180 (single edges on the boundary of ordered
trees).

Plan. `forests n` is the finite set of lists of ordered trees with n edges in all; a tree with n
edges is `node c` for a unique such list c. `F g` is the series of the weight g summed over these
lists, and `P r` that of the weight r (node c is the first tree, l the rest) summed over the
splittings, so that F g = g [] + x P(g (node c :: l)) and P(a(c) b(l)) = F a F b. With C the series
of the number of lists and L, M, Rt, B those of `sLeft`, `lastR`, `sRight` and `single` this gives
C = 1 + x C^2, L = x (C + L C), M = x (Rt + C M), Rt = x (Rt + C + C M) and
B = x (B + C - L + L C + C M). Hence L = Rt = x C^2, M = x^2 C^3 and
(1 - x) B = (2 - 3 x) C + 2 x - 2, which by C = 1 + x C^2 is the entry's g.f.
(x C + 2 x^3 C^4) / (1 - x).
As in the former proof of the recurrence, the square root 1 - 2 x C of 1 - 4 x then gives a
first-order differential equation for B, whose coefficients are the recurrence.
-/


namespace OMA.P_oeis_a228180_c2
open OMA.S_oeis_a228180_c2 OMA.S_oeis_a228180_c2.OTree PowerSeries Classical Finset.HasAntidiagonal

noncomputable def forests : ℕ → Finset (List OTree)
  | 0 => {[]}
  | n + 1 => (antidiagonal n).attach.biUnion fun k =>
      (forests k.1.1 ×ˢ forests k.1.2).image fun p => node p.1 :: p.2
decreasing_by
  all_goals
    have := mem_antidiagonal.1 k.2
    omega

lemma mem_forests (n : ℕ) (l : List OTree) : l ∈ forests n ↔ fEdges l = n := by
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases n with _ | n <;> rcases l with _ | ⟨⟨c⟩, l⟩ <;> simp [forests, fEdges, edges]
    constructor
    · rintro ⟨a, hc, b, h, hl⟩
      rw [ih a (by omega)] at hc
      rw [ih b (by omega)] at hl
      omega
    · intro h
      exact ⟨_, (ih _ (by omega) c).2 rfl, _, by omega, (ih _ (by omega) l).2 rfl⟩

/-- The series of the weight `g` summed over the lists of trees. -/
noncomputable def F (g : List OTree → ℚ) : ℚ⟦X⟧ := mk fun n => ∑ l ∈ forests n, g l

/-- The series of the weight `r` summed over the splittings into two lists of trees. -/
noncomputable def P (r : List OTree → List OTree → ℚ) : ℚ⟦X⟧ :=
  mk fun n => ∑ p ∈ antidiagonal n, ∑ c ∈ forests p.1, ∑ l ∈ forests p.2, r c l

lemma F_eq (g : List OTree → ℚ) : F g = C (g []) + X * P fun c l => g (node c :: l) := by
  ext (_ | n)
  · simp [F, forests]
  · simp [F, P]
    rw [forests, Finset.sum_biUnion, ← Finset.sum_attach (antidiagonal n)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_image (by simp_all [Prod.ext_iff]), Finset.sum_product]
    · intro a _ b _ h
      refine Finset.disjoint_left.2 fun l h1 h2 => h ?_
      simp only [Finset.mem_image, Finset.mem_product, mem_forests] at h1 h2
      obtain ⟨⟨c, d⟩, ⟨h3, h4⟩, rfl⟩ := h1
      obtain ⟨⟨c', d'⟩, ⟨h5, h6⟩, h⟩ := h2
      cases h
      exact Subtype.ext (Prod.ext (h3.symm.trans h5) (h4.symm.trans h6))

lemma P_add (r s : List OTree → List OTree → ℚ) : (P fun c l => r c l + s c l) = P r + P s := by
  ext
  simp [P, Finset.sum_add_distrib]

lemma P_mul (a b : List OTree → ℚ) : (P fun c l => a c * b l) = F a * F b := by
  ext
  simp [P, F, coeff_mul, Finset.sum_mul_sum]

lemma F_nil : (F fun l => if l = [] then 1 else 0) = 1 := by
  ext
  simp [F, mem_forests, fEdges, eq_comm]

noncomputable def Cs : ℚ⟦X⟧ := F fun _ => 1
noncomputable def Ls : ℚ⟦X⟧ := F fun c => sLeft (node c)
noncomputable def Ms : ℚ⟦X⟧ := F fun c => lastR c
noncomputable def Rs : ℚ⟦X⟧ := F fun c => sRight (node c)
noncomputable def Bs : ℚ⟦X⟧ := F fun c => single (node c)

lemma Cs_eq : Cs = 1 + X * (Cs * Cs) := by
  refine (F_eq _).trans ?_
  simp [Cs, ← P_mul]

lemma Ls_eq : Ls = X * (Cs + Ls * Cs) := by
  have e (c l) : (sLeft (node (node c :: l)) : ℚ) =
      1 * (if l = [] then 1 else 0) + sLeft (node c) * 1 := by
    cases l <;> simp [sLeft, add_comm]
  refine (F_eq _).trans ?_
  simp only [e, P_add, P_mul, F_nil]
  simp [Cs, Ls, sLeft]

lemma Ms_eq : Ms = X * (Rs + Cs * Ms) := by
  have e (c l) : (lastR (node c :: l) : ℚ) =
      sRight (node c) * (if l = [] then 1 else 0) + 1 * lastR l := by
    cases l <;> simp [lastR]
  refine (F_eq _).trans ?_
  simp only [e, P_add, P_mul, F_nil]
  simp [Cs, Ms, Rs, lastR]

lemma Rs_eq : Rs = X * (Rs + Cs + Cs * Ms) := by
  have e (c l) : (sRight (node (node c :: l)) : ℚ) = sRight (node c) * (if l = [] then 1 else 0)
      + 1 * (if l = [] then 1 else 0) + 1 * lastR l := by
    cases l <;> simp [sRight, lastR]
  refine (F_eq _).trans ?_
  simp only [e, P_add, P_mul, F_nil]
  simp [Cs, Ms, Rs, sRight]

lemma Bs_eq : Bs = X * (Bs + Cs - Ls + Ls * Cs + Cs * Ms) := by
  have e (c l) : (single (node (node c :: l)) : ℚ) =
      (single (node c) + 1 - sLeft (node c)) * (if l = [] then 1 else 0)
      + sLeft (node c) * 1 + 1 * lastR l := by
    cases l <;> simp [single, lastR]
  have h : (F fun c => single (node c) + 1 - sLeft (node c)) = Bs + Cs - Ls := by
    ext
    simp [F, Bs, Cs, Ls, Finset.sum_add_distrib]
  refine (F_eq _).trans ?_
  simp only [e, P_add, P_mul, F_nil, h]
  simp [Cs, Ls, Ms, single]

lemma key : (1 - X) * Bs = (2 - 3 * X) * Cs + 2 * X - 2 := by
  have hC := Cs_eq
  have hL : Ls = X * Cs ^ 2 := by linear_combination Cs * Ls_eq - Ls * hC
  have hM : Ms = X * Cs * Rs := by linear_combination Cs * Ms_eq - Ms * hC
  have hR : Rs = X * Cs ^ 2 := by
    linear_combination Cs * (Rs_eq + X * Cs * hM) - Rs * (X * Cs + 1) * hC
  linear_combination Bs_eq + X * (Cs - 1) * hL + X * Cs * hM + X ^ 2 * Cs ^ 2 * hR
    - (2 - 2 * X + 2 * X * Cs + X ^ 2 * Cs ^ 2) * hC

lemma sb_eq (n : ℕ) : (sb n : ℚ) = ∑ c ∈ forests n, (single (node c) : ℚ) := by
  have hs : {t : OTree | t.edges = n} = ↑((forests n).image node) := by
    ext ⟨c⟩
    simp [edges, mem_forests]
  rw [sb, hs, finsum_mem_coe_finset, Finset.sum_image (fun x _ y _ h => by cases h; rfl),
    Nat.cast_sum]

end OMA.P_oeis_a228180_c2

open OMA.P_oeis_a228180_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a228180_c2.main := by
  refine ⟨fun T hT => ?_, fun n hn => ?_⟩
  · have h : (T - Cs) * (1 - X * (T + Cs)) = 0 := by linear_combination hT - Cs_eq
    rw [sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right fun h => by
      simpa using congrArg constantCoeff h), funext sb_eq]
    show Bs * _ = _
    linear_combination key + 2 * (1 - X + X * Cs + X ^ 2 * Cs ^ 2) * Cs_eq
  · simp only [sb_eq]
    obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
    have dC := congrArg (d⁄dX ℚ) Cs_eq
    have dh := congrArg (d⁄dX ℚ) key
    simp [← map_ofNat C] at dC dh
    simp only [map_ofNat] at dC dh
    -- The coefficients of this differential equation give the recurrence.
    have q : C 2 * d⁄dX ℚ Bs * X - C 13 * d⁄dX ℚ Bs * X ^ 2 + C 23 * d⁄dX ℚ Bs * X ^ 3
        - C 12 * d⁄dX ℚ Bs * X ^ 4 + C 2 * Bs - C 8 * Bs * X + C 9 * Bs * X ^ 2
        - C 6 * Bs * X ^ 3 = C 4 * X - C 9 * X ^ 2 + C 12 * X ^ 3 := by
      simp only [map_ofNat]
      linear_combination X * (1 - 4 * X) * (2 - 3 * X) * dh + (2 - 4 * X - 6 * X ^ 2) * key
        + (2 - 3 * X) ^ 2 * (X * (1 - 2 * X * Cs) * dC
          + (1 + 2 * X * Cs + 4 * X ^ 2 * d⁄dX ℚ Cs) * Cs_eq)
    have c := congrArg (coeff (k + 4)) q
    simp [coeff_mul_X_pow', coeff_derivative, Bs, F] at c ⊢
    linear_combination c
