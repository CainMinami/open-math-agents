import OMAStatements.S_oeis_a126323_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A126323 (branches of length 1 of hex trees).

Plan. `hexes n` is the finite set of hex trees with n edges (leaf; `one d t` from the trees with
n - 1 edges; `two l r` from pairs with n - 2 edges in all). For a weight f with
f (one d t) = g t and f (two l r) = a sum of products g_i l * h_i r this gives
F = f(leaf) + 3x G + x^2 (G1 H1 + G2 H2 + G3 H3) for the series of the sums of the weights. With
H the number of trees and D, J, B the totals of `endInd`, `sIn` and `shortB`: H = 1 + 3xH + x^2 H^2,
D = 1 + x^2 H^2, J = 3xJ + 2x^2 (D + J) H, B = 3x(D + J) + 2x^2 (D + J) H. Hence B = 3xD + J and,
with Q = 1 - 3x - 2x^2 H (the square root of 1 - 6x + 5x^2), J Q = 2x^2 D H, which gives the g.f.
The recurrence is the former proof applied to the same series.
-/

namespace OMA.P_oeis_a126323_c2
open OMA.S_oeis_a126323_c2 OMA.S_oeis_a126323_c2.HexTree PowerSeries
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

/-! ## The series -/

noncomputable def Hs : ℚ⟦X⟧ := PowerSeries.mk (W fun _ => 1)
noncomputable def Ds : ℚ⟦X⟧ := PowerSeries.mk (W fun t => (endInd t : ℚ))
noncomputable def Js : ℚ⟦X⟧ := PowerSeries.mk (W fun t => (sIn t : ℚ))
noncomputable def Bs : ℚ⟦X⟧ := PowerSeries.mk (W fun t => (shortB t : ℚ))

lemma mk_ES : PowerSeries.mk (W fun t => (endInd t : ℚ) + (sIn t : ℚ)) = Ds + Js := by
  ext n
  rw [coeff_mk, W, Finset.sum_add_distrib, map_add, Ds, Js, coeff_mk, coeff_mk, W, W]

lemma Hs_eq : Hs = 1 + 3 * X * Hs + X ^ 2 * Hs ^ 2 := by
  have h := mk_hex (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) (fun _ _ => by ring)
  rw [mk_zero] at h
  simp only [map_one] at h
  rw [show PowerSeries.mk (W fun _ => 1) = Hs from rfl] at h
  exact h.trans (by ring)

lemma Ds_eq : Ds = 1 + X ^ 2 * Hs ^ 2 := by
  have h := mk_hex (fun t => (endInd t : ℚ)) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ => by simp [endInd]) (fun _ _ => by simp [endInd])
  rw [mk_zero] at h
  simp only [endInd, Nat.cast_one, map_one] at h
  rw [show PowerSeries.mk (W fun _ => 1) = Hs from rfl] at h
  exact h.trans (by ring)

lemma Js_eq : Js = 3 * X * Js + 2 * X ^ 2 * ((Ds + Js) * Hs) := by
  have h := mk_hex (fun t => (sIn t : ℚ)) (fun t => (sIn t : ℚ))
    (fun t => (endInd t : ℚ) + (sIn t : ℚ)) (fun _ => 1) (fun _ => 1)
    (fun t => (endInd t : ℚ) + (sIn t : ℚ)) (fun _ => 0) (fun _ => 0)
    (fun _ _ => by simp [sIn]) (fun _ _ => by simp [sIn]; ring)
  rw [mk_zero] at h
  simp only [sIn, Nat.cast_zero, map_zero, zero_add] at h
  rw [mk_ES, show PowerSeries.mk (W fun _ => 1) = Hs from rfl,
    show PowerSeries.mk (W fun t => (sIn t : ℚ)) = Js from rfl] at h
  exact h.trans (by ring)

lemma Bs_eq : Bs = 3 * X * (Ds + Js) + 2 * X ^ 2 * ((Ds + Js) * Hs) := by
  have h := mk_hex (fun t => (shortB t : ℚ)) (fun t => (endInd t : ℚ) + (sIn t : ℚ))
    (fun t => (endInd t : ℚ) + (sIn t : ℚ)) (fun _ => 1) (fun _ => 1)
    (fun t => (endInd t : ℚ) + (sIn t : ℚ)) (fun _ => 0) (fun _ => 0)
    (fun _ _ => by simp [shortB]) (fun _ _ => by simp [shortB]; ring)
  rw [mk_zero] at h
  simp only [shortB, Nat.cast_zero, map_zero, zero_add] at h
  rw [mk_ES, show PowerSeries.mk (W fun _ => 1) = Hs from rfl] at h
  exact h.trans (by ring)

lemma Bs_val : Bs = 3 * X * (1 + X ^ 2 * Hs ^ 2) + Js := by
  have hB := Bs_eq
  have hJ := Js_eq
  have hD := Ds_eq
  linear_combination hB - hJ + 3 * X * hD

lemma JQ : Js * (1 - 3 * X - 2 * X ^ 2 * Hs) = 2 * X ^ 2 * (1 + X ^ 2 * Hs ^ 2) * Hs := by
  have hJ := Js_eq
  have hD := Ds_eq
  linear_combination hJ + 2 * X ^ 2 * Hs * hD

lemma root_unique (Q : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 6 * X + 5 * X ^ 2) (hc : constantCoeff Q = 1) :
    Q = 1 - 3 * X - 2 * X ^ 2 * Hs := by
  have hH := Hs_eq
  have h2 : (Q - (1 - 3 * X - 2 * X ^ 2 * Hs)) * (Q + (1 - 3 * X - 2 * X ^ 2 * Hs)) = 0 := by
    linear_combination hQ + 4 * X ^ 2 * hH
  rcases mul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg constantCoeff h
    simp [hc] at this

lemma gf (Q : ℚ⟦X⟧) (hQ : Q = 1 - 3 * X - 2 * X ^ 2 * Hs) :
    2 * X ^ 2 * Q * Bs = (1 - 3 * X) ^ 2 * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * Q) := by
  rw [hQ]
  have hB := Bs_val
  have hJ := JQ
  have hH := Hs_eq
  linear_combination 2 * X ^ 2 * (1 - 3 * X - 2 * X ^ 2 * Hs) * hB + 2 * X ^ 2 * hJ
    + 2 * X ^ 2 * (3 * X - 1) * (2 * Hs * X ^ 2 - 3 * X + 2) * hH

lemma a_eq (n : ℕ) : (a n : ℚ) = W (fun t => (shortB t : ℚ)) n := by
  have hs : {t : HexTree | t.edges = n} = ↑(hexes n) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_hexes]
  rw [a, hs, finsum_mem_coe_finset, W]
  push_cast
  rfl

/-! ## The series of the former edition -/

noncomputable def R : PowerSeries ℚ := 1 - 6 * X + 5 * X ^ 2
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

noncomputable def aP (n : ℕ) : ℚ :=
  coeff (n + 2)
    ((-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S)
      * (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ)⁻¹)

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

lemma num_eq : X ^ 2 * Bs * (2 - 12 * X + 10 * X ^ 2) =
    -2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S := by
  rw [root_unique S (by rw [S_sq, R]) S_const]
  have hB := Bs_val
  have hJ := JQ
  have hH := Hs_eq
  linear_combination 2 * X ^ 2 * (1 - 6 * X + 5 * X ^ 2) * hB
    + 2 * X ^ 2 * (1 - 3 * X - 2 * X ^ 2 * Hs) * hJ
    + 2 * X ^ 2 * (4 * Hs ^ 2 * X ^ 4 - 6 * Hs * X ^ 3 + 2 * Hs * X ^ 2 + 4 * Js * X ^ 2 - 15 * X ^ 3
      + 36 * X ^ 2 - 15 * X + 2) * hH

lemma aP_eq (n : ℕ) : aP n = W (fun t => (shortB t : ℚ)) n := by
  have hu : (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ) * (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      simp only [map_add, map_sub, map_mul, map_pow, constantCoeff_X]
      rw [map_ofNat]; norm_num)
  rw [aP, ← num_eq, mul_assoc, hu, mul_one, coeff_X_pow_mul', if_pos (by omega),
    show n + 2 - 2 = n by omega, Bs, coeff_mk]

/-! ## The former proof of the recurrence, for the coefficients of the series -/

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem former_rec : ∀ n : ℕ, 4 ≤ n →
    (-1176 * (n : ℚ) ^ 3 - 352487 * (n : ℚ) ^ 2 + 1394745 * (n : ℚ) + 4190030) * aP n
      + (-1176 * (n : ℚ) ^ 3 + 3331731 * (n : ℚ) ^ 2 - 18691638 * (n : ℚ) - 3694740) * aP (n - 1)
      + (43512 * (n : ℚ) ^ 3 - 9103273 * (n : ℚ) ^ 2 + 68264245 * (n : ℚ) - 103131090) * aP (n - 2)
      + (-41160 * (n : ℚ) ^ 3 + 6142845 * (n : ℚ) ^ 2 - 52677180 * (n : ℚ) + 115057440) * aP (n - 3)
      = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold aP
  set A := (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S) * (2 - 12 * X + 10 * X ^ 2)⁻¹ with e
  have q : -C 4704 * D (D (D A)) * X ^ 2 - C 4704 * D (D (D A)) * X ^ 3 + C 174048 * D (D (D A)) * X ^ 4 - C 164640 * D (D (D A)) * X ^ 5 - C 1395836 * D (D A) * X + C 13326924 * D (D A) * X ^ 2 - C 35890948 * D (D A) * X ^ 3 + C 23583540 * D (D A) * X ^ 4 + C 9775896 * D A - C 88098180 * D A * X + C 236817936 * D A * X ^ 2 - C 138147060 * D A * X ^ 3 + C 73319220 * A - C 412524360 * A * X + C 273927780 * A * X ^ 2 =
      C 62773344 * X ^ 2 - C 288644688 * X ^ 3 + C 322565328 * X ^ 4 := mul_left_cancel₀ (a := (4 - 156 * X + 2753 * X ^ 2 - 29076 * X ^ 3 + 204826 * X ^ 4 - 1015320 * X ^ 5 + 3641219 * X ^ 6 - 9566376 * X ^ 7 + 18440272 * X ^ 8 - 25870476 * X ^ 9 + 25933655 * X ^ 10 - 17981700 * X ^ 11 + 8147250 * X ^ 12 - 2160000 * X ^ 13 + 253125 * X ^ 14 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) (A * (2 - 12 * X + 10 * X ^ 2) - (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    have h3 := congrArg D h2
    simp [s, R, d] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (-2352 * X ^ 2 + 36456 * X ^ 3 - 124656 * X ^ 4 - 971376 * X ^ 5 + 10134768 * X ^ 6 - 38586912 * X ^ 7 + 76301232 * X ^ 8 - 81273360 * X ^ 9 + 43747200 * X ^ 10 - 9261000 * X ^ 11) * h3 + (-697918 * X + 18090909 * X ^ 2 - 201207152 * X ^ 3 + 1253352372 * X ^ 4 - 4785079388 * X ^ 5 + 11508753174 * X ^ 6 - 17255790592 * X ^ 7 + 15394442820 * X ^ 8 - 7378831350 * X ^ 9 + 1446967125 * X ^ 10) * h2 + (4887948 - 135169002 * X + 1592076028 * X ^ 2 - 10435009092 * X ^ 3 + 41683539660 * X ^ 4 - 104392972368 * X ^ 5 + 162327957764 * X ^ 6 - 149674698540 * X ^ 7 + 73907749800 * X ^ 8 - 14875953750 * X ^ 9) * h)
  have c := congrArg (coeff (k + 5)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a126323_c2

open OMA.P_oeis_a126323_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126323_c2.main := by
  have hmk : PowerSeries.mk (fun n => (OMA.S_oeis_a126323_c2.a n : ℚ)) = Bs := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, a_eq, Bs, PowerSeries.coeff_mk]
  refine ⟨fun Q hQ hc => ?_, fun n hn => ?_⟩
  · rw [hmk]
    exact gf Q (root_unique Q hQ hc)
  · have h := former_rec n hn
    simp only [aP_eq, ← a_eq] at h
    exact h
