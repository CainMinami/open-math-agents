import OMAStatements.S_oeis_a126322_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A126323 (branches of length 1 of hex trees).

Plan. `hexes n` is the finite set of hex trees with n edges (leaf; `one d t` from the trees with
n - 1 edges; `two l r` from pairs with n - 2 edges in all). For a weight f with
f (one d t) = g t and f (two l r) = a sum of products g_i l * h_i r this gives
F = f(leaf) + 3x G + x^2 (G1 H1 + G2 H2 + G3 H3) for the series of the sums of the weights. With
Z, U, A the numbers of trees with `sIn t = 0`, with `endInd t = 0` and `sIn t = 0`, and with
`shortB t = 0`: Z = 1 + 3xZ + x^2 U^2, U = 3xZ, A = 1 + 3xU + x^2 U^2. Hence A = (1 - 3x + 9x^2) Z and,
with Q = 1 - 3x - 18x^4 Z (the square root of 1 - 6x + 9x^2 - 36x^4), the g.f. The recurrence is the
former proof applied to the same series.
-/

namespace OMA.P_oeis_a126322_c2
open OMA.S_oeis_a126322_c2 OMA.S_oeis_a126322_c2.HexTree PowerSeries
open Classical

/-! ## The hex trees with n edges -/

noncomputable def hexes : ℕ → Finset HexTree
  | 0 => {leaf}
  | 1 => (Finset.univ : Finset (Fin 3)).biUnion fun d => ({leaf} : Finset HexTree).image (one d)
  | n + 2 => (Finset.univ : Finset (Fin 3)).biUnion (fun d => (hexes (n + 1)).image (one d)) ∪
      (Finset.HasAntidiagonal.antidiagonal n).attach.biUnion fun p =>
        ((hexes p.1.1) ×ˢ (hexes p.1.2)).image fun q => two q.1 q.2
  decreasing_by
    · omega
    · have := Finset.HasAntidiagonal.mem_antidiagonal.1 p.2; omega
    · have := Finset.HasAntidiagonal.mem_antidiagonal.1 p.2; omega

lemma hexes_zero : hexes 0 = {leaf} := by rw [hexes]

lemma hexes_one : hexes 1 =
    (Finset.univ : Finset (Fin 3)).biUnion fun d => (hexes 0).image (one d) := by
  rw [hexes_zero, hexes]

lemma hexes_succ2 (n : ℕ) : hexes (n + 2) =
    (Finset.univ : Finset (Fin 3)).biUnion (fun d => (hexes (n + 1)).image (one d)) ∪
      (Finset.HasAntidiagonal.antidiagonal n).biUnion fun p =>
        ((hexes p.1) ×ˢ (hexes p.2)).image fun q => two q.1 q.2 := by
  rw [hexes]
  congr 1
  ext t
  simp

lemma mem_hexes (t : HexTree) : ∀ n, t ∈ hexes n ↔ t.edges = n := by
  induction t with
  | leaf =>
    intro n
    rcases n with _ | _ | n
    · simp [hexes_zero, edges]
    · simp [hexes_one, edges]
    · simp [hexes_succ2, edges]
  | one d t ih =>
    intro n
    rcases n with _ | _ | n
    · simp [hexes_zero, edges]
    · simp [hexes_one, ih, edges]
    · simp [hexes_succ2, ih, edges]
  | two l r ihl ihr =>
    intro n
    rcases n with _ | _ | n
    · simp [hexes_zero, edges]
    · simp [hexes_one, edges]
    · simp [hexes_succ2, ihl, ihr, edges]

noncomputable def W (f : HexTree → ℚ) (n : ℕ) : ℚ := ∑ t ∈ hexes n, f t

lemma sum_ones (f : HexTree → ℚ) (g : HexTree → ℚ) (hf : ∀ d t, f (one d t) = g t)
    (s : Finset HexTree) :
    ∑ t ∈ (Finset.univ : Finset (Fin 3)).biUnion (fun d => s.image (one d)), f t =
      3 * ∑ t ∈ s, g t := by
  rw [Finset.sum_biUnion]
  · have e : ∀ d ∈ (Finset.univ : Finset (Fin 3)), ∑ t ∈ s.image (one d), f t = ∑ t ∈ s, g t := by
      intro d _
      rw [Finset.sum_image (fun x _ y _ h => by injection h)]
      simp only [hf]
    rw [Finset.sum_congr rfl e]
    simp
  · intro d _ e _ hde
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨x, _, rfl⟩ := h1
    obtain ⟨y, _, hy⟩ := h2
    injection hy with h1 h2
    exact hde h1.symm

lemma sum_twos (f : HexTree → ℚ) (n : ℕ) :
    ∑ t ∈ (Finset.HasAntidiagonal.antidiagonal n).biUnion (fun p =>
        ((hexes p.1) ×ˢ (hexes p.2)).image fun q => two q.1 q.2), f t =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ l ∈ hexes p.1, ∑ r ∈ hexes p.2, f (two l r) := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_image (fun x _ y _ h => by injection h with h1 h2; exact Prod.ext h1 h2),
      Finset.sum_product]
  · intro p hp q hq hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_image, Finset.mem_product, mem_hexes] at h1 h2
    obtain ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩ := h1
    obtain ⟨⟨y1, y2⟩, ⟨hy1, hy2⟩, hxy⟩ := h2
    cases hxy
    apply hpq
    rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    ext <;> simp_all

lemma disj_ot (s : Finset HexTree) (n : ℕ) :
    Disjoint ((Finset.univ : Finset (Fin 3)).biUnion (fun d => s.image (one d)))
      ((Finset.HasAntidiagonal.antidiagonal n).biUnion fun p =>
        ((hexes p.1) ×ˢ (hexes p.2)).image fun q => two q.1 q.2) := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
  obtain ⟨d, _, x, _, rfl⟩ := h1
  obtain ⟨p, _, q, _, hq⟩ := h2
  cases hq

lemma mk_hex (f g g1 h1 g2 h2 g3 h3 : HexTree → ℚ) (hf1 : ∀ d t, f (one d t) = g t)
    (hf2 : ∀ l r, f (two l r) = g1 l * h1 r + g2 l * h2 r + g3 l * h3 r) :
    PowerSeries.mk (W f) = C (f leaf) + 3 * X * PowerSeries.mk (W g) + X ^ 2 *
      (PowerSeries.mk (W g1) * PowerSeries.mk (W h1) + PowerSeries.mk (W g2) * PowerSeries.mk (W h2)
        + PowerSeries.mk (W g3) * PowerSeries.mk (W h3)) := by
  have h3X : (3 : ℚ⟦X⟧) * X = C 3 * X := by rw [map_ofNat]
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | n
  · simp [W, hexes_zero]
  · rw [coeff_mk, W, hexes_one, sum_ones f g hf1, map_add, map_add, h3X, mul_assoc, coeff_C_mul,
      coeff_succ_X_mul, coeff_mk, W, hexes_zero, coeff_C, if_neg (by omega), coeff_X_pow_mul',
      if_neg (by omega)]
    simp
  · rw [coeff_mk, W, hexes_succ2, Finset.sum_union (disj_ot _ _), sum_ones f g hf1, sum_twos,
      map_add, map_add, h3X, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_C,
      if_neg (by omega), coeff_X_pow_mul', if_pos (by omega), show n + 2 - 2 = n by omega,
      map_add, map_add, coeff_mul, coeff_mul, coeff_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, zero_add, W]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hf2, coeff_mk, W, Finset.sum_add_distrib, Finset.sum_mul_sum]

lemma mk_zero : PowerSeries.mk (W fun _ => 0) = 0 := by ext n; simp [W]

/-! ## The weights -/

noncomputable def zI (t : HexTree) : ℚ := if sIn t = 0 then 1 else 0
noncomputable def uI (t : HexTree) : ℚ := if endInd t = 0 ∧ sIn t = 0 then 1 else 0
noncomputable def rI (t : HexTree) : ℚ := if shortB t = 0 then 1 else 0

lemma key_two (l r : HexTree) :
    endInd l + endInd r + sIn l + sIn r = 0 ↔ (endInd l = 0 ∧ sIn l = 0) ∧ (endInd r = 0 ∧ sIn r = 0) := by
  omega

lemma zI_one (d : Fin 3) (t : HexTree) : zI (one d t) = zI t := rfl
lemma zI_two (l r : HexTree) : zI (two l r) = uI l * uI r + 0 * 0 + 0 * 0 := by
  simp only [zI, uI, sIn, key_two]
  split_ifs <;> simp_all
lemma uI_one (d : Fin 3) (t : HexTree) : uI (one d t) = zI t := by
  simp only [uI, zI, sIn, endInd]
  split_ifs <;> simp_all
lemma uI_two (l r : HexTree) : uI (two l r) = 0 * 0 + 0 * 0 + 0 * 0 := by simp [uI, endInd]
lemma rI_one (d : Fin 3) (t : HexTree) : rI (one d t) = uI t := by
  have key : endInd t + sIn t = 0 ↔ endInd t = 0 ∧ sIn t = 0 := by omega
  simp only [rI, uI, shortB, key]
lemma rI_two (l r : HexTree) : rI (two l r) = uI l * uI r + 0 * 0 + 0 * 0 := by
  simp only [rI, uI, shortB, key_two]
  split_ifs <;> simp_all

/-! ## The series -/

noncomputable def Zs : ℚ⟦X⟧ := PowerSeries.mk (W zI)
noncomputable def Us : ℚ⟦X⟧ := PowerSeries.mk (W uI)
noncomputable def As : ℚ⟦X⟧ := PowerSeries.mk (W rI)

lemma Zs_eq : Zs = 1 + 3 * X * Zs + X ^ 2 * Us ^ 2 := by
  have h := mk_hex zI zI uI uI (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) zI_one zI_two
  rw [mk_zero, show zI leaf = 1 by simp [zI, sIn], map_one] at h
  rw [show PowerSeries.mk (W zI) = Zs from rfl, show PowerSeries.mk (W uI) = Us from rfl] at h
  exact h.trans (by ring)

lemma Us_eq : Us = 3 * X * Zs := by
  have h := mk_hex uI zI (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) uI_one uI_two
  rw [mk_zero, show uI leaf = 0 by simp [uI, endInd], map_zero] at h
  rw [show PowerSeries.mk (W zI) = Zs from rfl, show PowerSeries.mk (W uI) = Us from rfl] at h
  exact h.trans (by ring)

lemma As_eq : As = 1 + 3 * X * Us + X ^ 2 * Us ^ 2 := by
  have h := mk_hex rI uI uI uI (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) rI_one rI_two
  rw [mk_zero, show rI leaf = 1 by simp [rI, shortB], map_one] at h
  rw [show PowerSeries.mk (W uI) = Us from rfl, show PowerSeries.mk (W rI) = As from rfl] at h
  exact h.trans (by ring)

lemma Z_eq : Zs = 1 + 3 * X * Zs + 9 * X ^ 4 * Zs ^ 2 := by
  have hZ := Zs_eq
  have hU := Us_eq
  linear_combination hZ + X ^ 2 * (Us + 3 * X * Zs) * hU

lemma A_val : As = (1 - 3 * X + 9 * X ^ 2) * Zs := by
  have hA := As_eq
  have hU := Us_eq
  have hZ := Z_eq
  linear_combination hA + (3 * X + X ^ 2 * (Us + 3 * X * Zs)) * hU - hZ

lemma root_unique (Q : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 6 * X + 9 * X ^ 2 - 36 * X ^ 4)
    (hc : constantCoeff Q = 1) : Q = 1 - 3 * X - 18 * X ^ 4 * Zs := by
  have hZ := Z_eq
  have h2 : (Q - (1 - 3 * X - 18 * X ^ 4 * Zs)) * (Q + (1 - 3 * X - 18 * X ^ 4 * Zs)) = 0 := by
    linear_combination hQ + 36 * X ^ 4 * hZ
  rcases mul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg constantCoeff h
    simp [hc] at this

lemma gf (Q : ℚ⟦X⟧) (hQ : Q = 1 - 3 * X - 18 * X ^ 4 * Zs) :
    18 * X ^ 4 * As = (1 - 3 * X + 9 * X ^ 2) * (1 - 3 * X - Q) := by
  rw [hQ]
  have hA := A_val
  linear_combination 18 * X ^ 4 * hA

lemma a_eq (n : ℕ) : (a n : ℚ) = W rI n := by
  have hs : {t : HexTree | t.edges = n ∧ t.shortB = 0} =
      ↑((hexes n).filter fun t => t.shortB = 0) := by
    ext t
    simp [mem_hexes]
  rw [a, hs, Set.ncard_coe_finset, Finset.card_filter, W]
  push_cast
  rfl

/-! ## The series of the former edition -/

noncomputable def R : PowerSeries ℚ := 1 - 6 * X + 9 * X ^ 2 - 36 * X ^ 4
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

noncomputable def aP (n : ℕ) : ℚ :=
  coeff (n + 4)
    ((1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 + (-1 + 3 * X - 9 * X ^ 2) * S)
      * (18 : PowerSeries ℚ)⁻¹)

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

lemma num_eq : X ^ 4 * As * 18 =
    1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 + (-1 + 3 * X - 9 * X ^ 2) * S := by
  rw [root_unique S (by rw [S_sq, R]) S_const]
  have hA := A_val
  linear_combination 18 * X ^ 4 * hA

lemma aP_eq (n : ℕ) : aP n = W rI n := by
  have hu : (18 : PowerSeries ℚ) * (18 : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [map_ofNat]; norm_num)
  rw [aP, ← num_eq, mul_assoc, hu, mul_one, coeff_X_pow_mul', if_pos (by omega),
    show n + 4 - 4 = n by omega, As, coeff_mk]

/-! ## The former proof of the recurrence, for the coefficients of the series -/

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem former_rec : ∀ n : ℕ, 4 ≤ n →
    (25 * (n : ℚ) ^ 3 + 330 * (n : ℚ) ^ 2 + 2057 * (n : ℚ) + 4548) * aP n
      + (-150 * (n : ℚ) ^ 3 - 1755 * (n : ℚ) ^ 2 - 9507 * (n : ℚ) - 12744) * aP (n - 1)
      + (225 * (n : ℚ) ^ 3 + 2295 * (n : ℚ) ^ 2 + 8388 * (n : ℚ) - 15876) * aP (n - 2)
      + (29484) * aP (n - 3)
      + (-900 * (n : ℚ) ^ 3 - 6480 * (n : ℚ) ^ 2 - 9792 * (n : ℚ) + 200448) * aP (n - 4) = 0 := by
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
      C 900 * D (D (D A)) * X ^ 2 - C 5400 * D (D (D A)) * X ^ 3 + C 8100 * D (D (D A)) * X ^ 4
        - C 32400 * D (D (D A)) * X ^ 6 + C 3780 * D (D A) * X - C 30780 * D (D A) * X ^ 2
        + C 58320 * D (D A) * X ^ 3 - C 330480 * D (D A) * X ^ 5 + C 24192 * D A
        - C 128952 * D A * X + C 110808 * D A * X ^ 2 - C 618192 * D A * X ^ 4 + C 145152 * A
        - C 909792 * A * X + C 1061424 * A * X ^ 2 + C 7216128 * A * X ^ 3 =
      C 163728 * X ^ 3 - C 869616 * X ^ 4 + C 3726648 * X ^ 5 - C 4776408 * X ^ 6 := by
    refine mul_left_cancel₀ (a := (1 - 6 * X + 27 * X ^ 2 - 54 * X ^ 3 + 81 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-1 + 3 * X - 9 * X ^ 2)
      (A * (18) - (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    have h3 := congrArg D h2
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat] at h h2 h3 ⊢
    linear_combination (-25 * X ^ 2 + 75 * X ^ 3 - 225 * X ^ 4) * h3 + (-105 * X + 240 * X ^ 2
      - 495 * X ^ 3) * h2 + (-672 + 1251 * X - 5553 * X ^ 2) * h
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 36 * c

end OMA.P_oeis_a126322_c2

open OMA.P_oeis_a126322_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126322_c2.main := by
  have hmk : PowerSeries.mk (fun n => (OMA.S_oeis_a126322_c2.a n : ℚ)) = As := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, a_eq, As, PowerSeries.coeff_mk]
  refine ⟨fun Q hQ hc => ?_, fun n hn => ?_⟩
  · rw [hmk]
    exact gf Q (root_unique Q hQ hc)
  · have h := former_rec n hn
    simp only [aP_eq, ← a_eq] at h
    exact h
