import OMAReductions.R_arxiv_2307_09736_R3_H2_R1

/-!
# Symmetric Hadamard orders with arbitrary odd part

Based on H. Verma, https://arxiv.org/abs/2612.27940, §§3–4.
We keep one matrix per group element and specify its anticommutator
with every other matrix. A step doubles the dimension, inserting
both orientations of one more ternary sequence. Summing the invariant
over decompositions of a shift proves exact orthogonality.
-/

namespace OMA.R_arxiv_2307_09736_R3_H2_R1_H2_R3

open Matrix Finset
open OMA.R_arxiv_2307_09736_R3_H2_R1

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000 in
lemma block_bilinear (P Q X Y : Matrix ι ι ℤ) (a b c e d z : ℤ)
    (xx : X * X = d • (1 : Matrix ι ι ℤ)) (yy : Y * Y = d • (1 : Matrix ι ι ℤ))
    (yx : Y * X = -(X * Y))
    (xp : X * P = -(P * X)) (xq : X * Q = -(Q * X))
    (yp : Y * P = P * Y) (yq : Y * Q = Q * Y)
    (pq : P * Q + Q * P = (2*d*z) • (1 : Matrix ι ι ℤ)) :
    let U := fromBlocks (P + (a+b) • X) (P + (a-b) • Y)
      (P - (a-b) • Y) (-P + (a+b) • X)
    let V := fromBlocks (Q + (c+e) • X) (Q + (c-e) • Y)
      (Q - (c-e) • Y) (-Q + (c+e) • X)
    U * V + V * U = (2*(2*d)*(a*e + b*c + z)) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) := by
  intro U V
  have qp := eq_sub_of_add_eq' pq
  dsimp only [U, V]
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
      ← fromBlocks_one, fromBlocks_smul, smul_zero]
  congr 1 <;>
    simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, xx, yy, yx, xp, xq, yp, yq, qp] <;> module

lemma block_aux (P X Y : Matrix ι ι ℤ) (s t : ℤ)
    (yx : Y * X = -(X * Y)) (xp : X * P = -(P * X)) (yp : Y * P = P * Y) :
    let U := fromBlocks (P + s • X) (P + t • Y) (P - t • Y) (-P + s • X)
    let S := fromBlocks Y (-Y) (-Y) (-Y)
    let T := fromBlocks X (-X) (-X) (-X)
    S * U = -(U * S) ∧ T * U = U * T := by
  dsimp only
  constructor <;> rw [fromBlocks_multiply, fromBlocks_multiply] <;>
    simp only [fromBlocks_neg, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, yx, xp, yp, smul_neg] <;> congr 1 <;> abel

lemma block_pair (X Y : Matrix ι ι ℤ) (d : ℤ)
    (xx : X * X = d • (1 : Matrix ι ι ℤ)) (yy : Y * Y = d • (1 : Matrix ι ι ℤ))
    (yx : Y * X = -(X * Y)) :
    let S := fromBlocks Y (-Y) (-Y) (-Y)
    let T := fromBlocks X (-X) (-X) (-X)
    S * S = (2*d) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) ∧
    T * T = (2*d) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) ∧ T * S = -(S * T) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
    simp only [neg_mul, mul_neg, yy, smul_zero]
    congr 1 <;> module
  · rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
    simp only [neg_mul, mul_neg, xx, smul_zero]
    congr 1 <;> module
  · simp only [fromBlocks_multiply, fromBlocks_neg, neg_mul, mul_neg, yx]
    congr 1 <;> abel

end Blocks

section Masks
variable {G : Type} [AddCommGroup G] [DecidableEq G]

lemma abs_disjoint (a b : ℤ) (h : |a| + |b| ≤ 1) :
    |a+b| = |a| + |b| ∧ |a-b| = |a| + |b| := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have := abs_pos.mpr ha
  have := abs_pos.mpr hb
  omega

lemma sign_lift (p x a b w : ℤ) (px : |p| = w) (hx : x = 1 ∨ x = -1)
    (h : |a| + |b| + w ≤ 1) :
    |p + (a+b)*x| = |a| + |b| + w ∧ |p + (a-b)*x| = |a| + |b| + w ∧
    |p - (a-b)*x| = |a| + |b| + w ∧ |-p + (a+b)*x| = |a| + |b| + w := by
  have h0 : 0 ≤ w := px ▸ abs_nonneg p
  have hab := abs_disjoint a b (by omega)
  have ex : |x| = 1 := by rcases hx with rfl | rfl <;> simp
  have ep : |(a+b)*x| = |a|+|b| := by rw [abs_mul, ex, mul_one, hab.1]
  have em : |(a-b)*x| = |a|+|b| := by rw [abs_mul, ex, mul_one, hab.2]
  have u := abs_disjoint p ((a+b)*x) (by omega)
  have v := abs_disjoint p ((a-b)*x) (by omega)
  have t := abs_disjoint (-p) ((a+b)*x) (by rw [abs_neg]; omega)
  rw [abs_neg] at t
  omega

set_option maxHeartbeats 1500000 in
lemma build_blocks (l : List (G → ℤ))
    (h : ∀ x : G, (if x = 0 then (1 : ℤ) else 0) +
      (l.map fun f => |f x| + |f (-x)|).sum ≤ 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
    ∃ (A : G → Matrix ι ι ℤ) (X Y : Matrix ι ι ℤ),
      Fintype.card ι = 2 ^ (l.length + 1) ∧
      (∀ x, (A x)ᵀ = A (-x)) ∧ (∀ x i j, |A x i j| =
        (if x = 0 then (1 : ℤ) else 0) + (l.map fun f => |f x| + |f (-x)|).sum) ∧
      Xᵀ = X ∧ Yᵀ = Y ∧ (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      (∀ i j, Y i j = 1 ∨ Y i j = -1) ∧
      X * X = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ) ∧
      Y * Y = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ) ∧
      Y * X = -(X * Y) ∧ (∀ x, X * A x = -(A x * X)) ∧ (∀ x, Y * A x = A x * Y) ∧
      ∀ x y, A x * A y + A y * A x =
        (2 * (Fintype.card ι : ℤ) * ((if x = 0 ∧ y = 0 then 1 else 0) +
          (l.map fun f => f x * f (-y) + f (-x) * f y).sum)) • (1 : Matrix ι ι ℤ) := by
  induction l with
  | nil =>
    let Y : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
    let X : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, -1]
    have ey : Yᵀ = Y := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have xx : X * X = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, mul_apply, Fin.sum_univ_two]
    have yy : Y * Y = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y, mul_apply, Fin.sum_univ_two]
    have yx : Y * X = -(X * Y) := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y, X, mul_apply, Fin.sum_univ_two]
    refine ⟨Fin 2, inferInstance, inferInstance, fun x => if x = 0 then Y else 0, X, Y,
      by simp, ?_, ?_, ?_, ey, ?_, ?_, by simpa using xx, by simpa using yy, yx, ?_, ?_, ?_⟩
    · intro x; by_cases e : x = 0 <;> simp [e, ey]
    · intro x i j
      by_cases hx : x = 0
      · fin_cases i <;> fin_cases j <;> norm_num [Y, hx]
      · simp [hx]
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [X]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Y]
    · intro x; by_cases e : x = 0 <;> simp [e, yx]
    · intro x; by_cases e : x = 0 <;> simp [e]
    · intro x y
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
        simp only [hx, hy, List.map_nil, List.sum_nil, add_zero, Fintype.card_fin] <;>
        norm_num [hx, hy, yy, ← add_smul]
  | cons f l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    obtain ⟨ι, fi, de, A, X, Y, card, tr, val, tx, ty, sx, sy,
      xx, yy, yx, xp, yp, pq⟩ := ih (fun x => by specialize h x; have := abs_nonneg (f x); have := abs_nonneg (f (-x)); omega)
    let U (x : G) := fromBlocks (A x + (f x + f (-x)) • X) (A x + (f x - f (-x)) • Y)
      (A x - (f x - f (-x)) • Y) (-A x + (f x + f (-x)) • X)
    have cd : (Fintype.card (ι ⊕ ι) : ℤ) = 2 * (Fintype.card ι : ℤ) := by
      simp [two_mul]
    obtain ⟨ss, tt, ts⟩ := block_pair X Y _ xx yy yx
    refine ⟨ι ⊕ ι, inferInstance, inferInstance, U, fromBlocks Y (-Y) (-Y) (-Y),
      fromBlocks X (-X) (-X) (-X), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      cd.symm ▸ ss, cd.symm ▸ tt, ts, ?_, ?_, ?_⟩
    · simp [card, pow_succ, mul_two]
    · intro x
      simp only [U, fromBlocks_transpose, transpose_add, transpose_sub, transpose_neg,
        transpose_smul, tr, tx, ty, neg_neg, add_comm (f (-x)) (f x),
        show f (-x) - f x = -(f x - f (-x)) by abel, neg_smul, sub_neg_eq_add]
      rw [sub_eq_add_neg]
    · intro x i j
      let w := (if x = 0 then (1 : ℤ) else 0) + (l.map fun g => |g x| + |g (-x)|).sum
      have hw : |f x| + |f (-x)| + w ≤ 1 := by dsimp [w]; specialize h x; omega
      rw [List.map_cons, List.sum_cons, ← add_assoc, add_comm (if x = 0 then (1 : ℤ) else 0),
        add_assoc]
      rcases i with i|i <;> rcases j with j|j
      · exact (sign_lift _ _ _ _ w (val x i j) (sx i j) hw).1
      · exact (sign_lift _ _ _ _ w (val x i j) (sy i j) hw).2.1
      · exact (sign_lift _ _ _ _ w (val x i j) (sy i j) hw).2.2.1
      · exact (sign_lift _ _ _ _ w (val x i j) (sx i j) hw).2.2.2
    · simp only [fromBlocks_transpose, transpose_neg, ty]
    · simp only [fromBlocks_transpose, transpose_neg, tx]
    · rintro (i|i) (j|j) <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply] <;> specialize sy i j <;> omega
    · rintro (i|i) (j|j) <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply] <;> specialize sx i j <;> omega
    · intro x; exact (block_aux (A x) X Y (f x + f (-x)) (f x - f (-x)) yx (xp x) (yp x)).1
    · intro x; exact (block_aux (A x) X Y (f x + f (-x)) (f x - f (-x)) yx (xp x) (yp x)).2
    · intro x y
      rw [cd, List.map_cons, List.sum_cons, ← add_assoc, add_comm (if x = 0 ∧ y = 0 then (1 : ℤ) else 0),
        add_assoc]
      exact block_bilinear (A x) (A y) X Y (f x) (f (-x)) (f y) (f (-y)) _ _
        xx yy yx (xp x) (xp y) (yp x) (yp y) (pq x y)
variable [Fintype G]

lemma mask_convolution (l : List (G → ℤ)) (t : G) (ht : t ≠ 0)
    (hc : (l.map fun f => ∑ x, f x * f (x - t)).sum = 0) :
    ∑ x, ((if x = 0 ∧ t-x = 0 then (1 : ℤ) else 0) +
      (l.map fun f => f x * f (-(t-x)) + f (-x) * f (t-x)).sum) = 0 := by
  have hz (x : G) : ¬ (x = 0 ∧ t-x = 0) := by
    rintro ⟨rfl, hx⟩
    exact ht (by simpa using hx)
  simp only [hz, if_false, zero_add]
  suffices (∑ x, (l.map fun f => f x * f (-(t-x)) + f (-x) * f (t-x)).sum) =
      2 * (l.map fun f => ∑ x, f x * f (x-t)).sum by rw [this, hc, mul_zero]
  clear hc
  induction l with
  | nil => simp
  | cons f l ih =>
    have hrev : (∑ x, f (-x) * f (t-x)) = ∑ x, f x * f (x-t) := by
      rw [← (Equiv.subLeft t).sum_comp (fun x => f x * f (x-t))]
      apply sum_congr rfl
      intro x _
      change f (-x) * f (t-x) = f (t-x) * f (t-x-t)
      rw [show t-x-t = -x by abel, mul_comm]
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [ih, hrev]
    simp only [neg_sub]
    ring

lemma masks_order (l : List (G → ℤ))
    (h : ∀ x : G, (if x = 0 then (1 : ℤ) else 0) +
      (l.map fun f => |f x| + |f (-x)|).sum = 1)
    (hc : ∀ t : G, t ≠ 0 → (l.map fun f => ∑ x, f x * f (x - t)).sum = 0) :
    let n := 2 ^ (l.length + 1) * Fintype.card G
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  intro n
  obtain ⟨ι, fi, de, A, X, Y, card, tr, val, _, _, _, _, _, _, _, _, _, pq⟩ :=
    build_blocks l fun x => (h x).le
  let M : Matrix (ι × G) (ι × G) ℤ := fun i j => A (j.2 - i.2) i.1 j.1
  apply reindex_exact (ι := ι × G) (by rw [Fintype.card_prod, card])
  have sym : M.IsSymm := by
    apply Matrix.IsSymm.ext
    rintro ⟨i,x⟩ ⟨j,y⟩
    change (A (x-y))ᵀ i j = A (y-x) i j
    rw [tr, neg_sub]
  refine ⟨M, sym, ?_, ?_⟩
  · intro i j
    have hv : |M i j| = 1 := (val _ _ _).trans (h _)
    exact eq_or_eq_neg_of_abs_eq hv
  · rintro ⟨i,x⟩ ⟨j,y⟩ hne
    let t := y - x
    let b (u : G) := (A u * A (t-u)) i j
    have eq : (∑ k, M (i,x) k * M (j,y) k) = ∑ u, b u := by
      rw [Fintype.sum_prod_type, sum_comm, ← (Equiv.subRight x).sum_comp b]
      apply sum_congr rfl
      intro z _
      change _ = (A (z-x) * A (y-x-(z-x))) i j
      rw [show y-x-(z-x) = y-z by abel, mul_apply]
      apply sum_congr rfl
      intro k _
      rw [sym.apply (k,z) (j,y)]
    rw [eq]
    have rev : (∑ u, b (t-u)) = ∑ u, b u := (Equiv.subLeft t).sum_comp b
    suffices (∑ u, b u) + (∑ u, b (t-u)) = 0 by omega
    rw [← sum_add_distrib]
    let q (u : G) := (if u = 0 ∧ t-u = 0 then (1 : ℤ) else 0) +
      (l.map fun f => f u * f (-(t-u)) + f (-u) * f (t-u)).sum
    have point (u : G) : b u + b (t-u) =
        (2 * (Fintype.card ι : ℤ) * q u) * (1 : Matrix ι ι ℤ) i j := by
      dsimp only [b]
      rw [sub_sub_cancel, ← Matrix.add_apply, pq, Matrix.smul_apply, zsmul_eq_mul, Int.cast_id]
    simp only [point, ← sum_mul, ← mul_sum]
    by_cases ht : t = 0
    · have hij : i ≠ j := fun e => hne (Prod.ext e (sub_eq_zero.mp ht).symm)
      rw [Matrix.one_apply_ne hij, mul_zero]
    · have z : ∑ u, q u = 0 := mask_convolution l t ht (hc t ht)
      rw [z, mul_zero, zero_mul]

end Masks

section Dyadic
variable {v : ℕ} [NeZero v]

lemma shift_window {s r : ℕ} (h : s + r + r ≤ v) (x : ZMod v) :
    (s ≤ (x - r).val ∧ (x - r).val < s + r) ↔
    (s + r ≤ x.val ∧ x.val < s + r + r) := by
  have := NeZero.pos v
  have hr : (r : ZMod v).val = r := ZMod.val_natCast_of_lt (by omega)
  constructor
  · intro hp
    have hx := ZMod.val_add_of_lt (a := x-(r:ZMod v)) (b := (r:ZMod v)) (by omega)
    rw [sub_add_cancel] at hx
    omega
  · intro hp
    rw [ZMod.val_sub (by omega)]
    omega

lemma one_site {s : ℕ} (_hs : s < v) :
    ∃ f : ZMod v → ℤ,
      (∀ x, |f x| = if s ≤ x.val ∧ x.val < s+1 then 1 else 0) ∧
      ∀ t : ZMod v, t ≠ 0 → ∑ x, f x * f (x-t) = 0 := by
  let f (x : ZMod v) : ℤ := if x.val = s then 1 else 0
  refine ⟨f, ?_, ?_⟩
  · intro x
    simp only [show s ≤ x.val ∧ x.val < s+1 ↔ x.val = s by omega]
    by_cases hx : x.val = s <;> simp [f, hx]
  · intro t ht
    apply sum_eq_zero
    intro x _
    have hh : x.val = s → (x-t).val ≠ s := by
      intro hx hy
      have eq : x-t = x := ZMod.val_injective v (hy.trans hx.symm)
      exact ht (by simpa using eq)
    by_cases hx : x.val = s
    · simp [f, hh hx]
    · simp [f, hx]

lemma double_corr (f g : ZMod v → ℤ) (r t : ZMod v)
    (hc : (∑ x, f x * f (x-t)) + (∑ x, g x * g (x-t)) = 0) :
    (∑ x, (f x + g x) * (f (x-t) + g (x-t))) +
    (∑ x, (f (x-r) - g (x-r)) * (f (x-t-r) - g (x-t-r))) = 0 := by
  have eq := (Equiv.subRight r).sum_comp
    (fun x => (f x - g x) * (f (x-t) - g (x-t)))
  simp only [show ∀ x, (Equiv.subRight r) x = x-r from fun _ => rfl, show ∀ x, x-r-t = x-t-r from fun _ => by abel] at eq
  rw [eq, ← sum_add_distrib]
  calc
    _ = ∑ x, 2 * (f x * f (x-t) + g x * g (x-t)) := by
      apply sum_congr rfl
      intro x _
      ring
    _ = 0 := by rw [← mul_sum, sum_add_distrib, hc, mul_zero]

lemma golay_window (k s : ℕ) (h : s + 2^k ≤ v) :
    ∃ f g : ZMod v → ℤ,
      (∀ x, |f x| + |g x| = if s ≤ x.val ∧ x.val < s+2^k then 1 else 0) ∧
      ∀ t : ZMod v, t ≠ 0 →
        (∑ x, f x * f (x-t)) + (∑ x, g x * g (x-t)) = 0 := by
  induction k with
  | zero =>
    obtain ⟨f,hf,cf⟩ := one_site (v := v) (s := s) (by simpa using h)
    refine ⟨f, fun _ => 0, ?_, ?_⟩
    · intro x; simp [hf]
    · intro t ht; simp [cf t ht]
  | succ k ih =>
    rw [pow_succ, mul_two, ← add_assoc] at h
    have hp : 0 < (2:ℕ)^k := by positivity
    obtain ⟨f,g,hfg,cfg⟩ := ih (by omega)
    let r := 2^k
    refine ⟨fun x => f x + g x, fun x => f (x-(r:ZMod v)) - g (x-(r:ZMod v)), ?_, ?_⟩
    · intro x
      have h1 := hfg x
      have h2 := hfg (x-(r:ZMod v))
      have hw := shift_window (s := s) (r := r) h x
      rw [pow_succ, mul_two, ← add_assoc]
      have a1 := (abs_disjoint (f x) (g x) (by split_ifs at h1 <;> omega)).1
      have a2 := (abs_disjoint (f (x-(r:ZMod v))) (g (x-(r:ZMod v)))
        (by split_ifs at h2 <;> omega)).2
      dsimp only
      rw [a1, a2, h1, h2]
      dsimp only [r] at hw ⊢
      split_ifs <;> omega
    · intro t ht; exact double_corr f g _ _ (cfg t ht)

lemma tile_window (ks : List ℕ) (s : ℕ) (h : s + (ks.map (2^·)).sum ≤ v) :
    ∃ l : List (ZMod v → ℤ),
      l.length = (ks.map fun k => if k = 0 then 1 else 2).sum ∧
      (∀ x, (l.map fun f => |f x|).sum =
        if s ≤ x.val ∧ x.val < s + (ks.map (2^·)).sum then 1 else 0) ∧
      ∀ t : ZMod v, t ≠ 0 → (l.map fun f => ∑ x, f x * f (x-t)).sum = 0 := by
  induction ks generalizing s with
  | nil =>
    refine ⟨[], by simp, ?_, by simp⟩
    intro x
    simp only [List.map_nil, List.sum_nil, add_zero]
    split <;> omega
  | cons k ks ih =>
    rw [List.map_cons, List.sum_cons, ← add_assoc] at h
    obtain ⟨l, len, hl, cl⟩ := ih (s + 2^k) h
    have hp : 0 < (2:ℕ)^k := by positivity
    have join (x : ZMod v) :
        (if s ≤ x.val ∧ x.val < s + 2^k then (1 : ℤ) else 0) +
        (l.map fun f => |f x|).sum =
        if s ≤ x.val ∧ x.val < s + ((k :: ks).map (2^·)).sum then 1 else 0 := by
      rw [hl, List.map_cons, List.sum_cons]
      split_ifs <;> omega
    by_cases hk : k = 0
    · obtain ⟨f,hf,cf⟩ := one_site (v := v) (s := s) (by rw [hk, pow_zero] at h; omega)
      refine ⟨f :: l, ?_, ?_, ?_⟩
      · simp [len, hk, add_comm]
      · intro x
        rw [List.map_cons, List.sum_cons, hf]
        simpa only [hk, pow_zero] using join x
      · intro t ht; rw [List.map_cons, List.sum_cons, cf t ht, cl t ht, add_zero]
    · obtain ⟨f,g,hfg,cfg⟩ := golay_window (v := v) k s (by omega)
      refine ⟨f :: g :: l, ?_, ?_, ?_⟩
      · simp [len, hk]; omega
      · intro x
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← add_assoc, hfg]
        exact join x
      · intro t ht
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, cl t ht, add_zero, cfg t ht]

lemma dyadic_seed (ks : List ℕ) :
    let n := 2 ^ ((ks.map fun k => if k = 0 then 1 else 2).sum + 1) *
      (2 * (ks.map (2^·)).sum + 1)
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ z, M i z * M j z = 0 := by
  intro n
  let a := (ks.map (2^·)).sum
  let m := 2*a+1
  have : NeZero m := ⟨by dsimp [m]; omega⟩
  obtain ⟨l, len, hl, cl⟩ := tile_window (v := m) ks 1 (by change 1+a ≤ 2*a+1; omega)
  have splitmass (x : ZMod m) : (l.map fun f => |f x| + |f (-x)|).sum =
      (l.map fun f => |f x|).sum + (l.map fun f => |f (-x)|).sum := by
    clear len hl cl
    induction l with
    | nil => simp
    | cons f l ih => simp only [List.map_cons, List.sum_cons, ih]; abel
  have full (x : ZMod m) : (if x = 0 then (1 : ℤ) else 0) +
      (l.map fun f => |f x| + |f (-x)|).sum = 1 := by
    rw [splitmass, hl, hl]
    by_cases hx : x = 0
    · simp [hx]
    have : NeZero x := ⟨hx⟩
    have hx0 := (ZMod.val_eq_zero x).not.mpr hx
    have hx1 := x.val_lt
    rw [if_neg hx, ZMod.val_neg_of_ne_zero]
    have hm : m = 2 * (ks.map (2^·)).sum + 1 := rfl
    split_ifs <;> omega
  have result := masks_order l full cl
  dsimp only at result
  rw [len, ZMod.card] at result
  exact result

end Dyadic

/-- Choose a binary expansion with a bound on the number of terms. -/
lemma binary_cover (a : ℕ) :
    ∃ ks : List ℕ, (ks.map (2^·)).sum = a ∧
      (ks.map fun k => if k = 0 then 1 else 2).sum ≤ 2 * Nat.log 2 (a+1) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hz : a = 0
    · exact ⟨[], by simp [hz], by simp⟩
    let k := Nat.log 2 a
    have low : 2^k ≤ a := Nat.pow_log_le_self 2 hz
    have high : a < 2^k * 2 := by
      rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _
    let b := a - 2^k
    have pos : 0 < 2^k := by positivity
    obtain ⟨ks, hks, cost⟩ := ih b (by dsimp [b]; omega)
    have step : Nat.log 2 (b+1) + 1 ≤ Nat.log 2 (a+1) := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [pow_succ]
      have bd := Nat.pow_log_le_self 2 (Nat.succ_ne_zero b)
      dsimp [b] at *
      omega
    refine ⟨k :: ks, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, hks]
      dsimp [b]
      omega
    · rw [List.map_cons, List.sum_cons]
      split <;> omega

lemma pad_order {n t u : ℕ} (h : t ≤ u)
    (hn : ∃ M : Matrix (Fin (2^t * n)) (Fin (2^t * n)) ℤ, M.IsSymm ∧
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧ ∀ i j, i ≠ j → ∑ z, M i z * M j z = 0) :
    ∃ M : Matrix (Fin (2^u * n)) (Fin (2^u * n)) ℤ, M.IsSymm ∧
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧ ∀ i j, i ≠ j → ∑ z, M i z * M j z = 0 := by
  induction u, h using Nat.le_induction with
  | base => exact hn
  | succ u _ ih =>
    rw [pow_succ', mul_assoc]
    exact product_orders order_two ih

theorem arbitrary_odd_part (a t : ℕ) (ht : 2 * Nat.log 2 (a+1) + 1 ≤ t) :
    let n := 2^t * (2*a+1)
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧ ∀ i j, i ≠ j → ∑ z, M i z * M j z = 0 := by
  obtain ⟨ks, eq, cost⟩ := binary_cover a
  have seed := dyadic_seed ks
  dsimp only at seed
  rw [eq] at seed
  exact pad_order (by omega) seed

-- Balonin et al., https://arxiv.org/abs/1803.08787, Table 1,
-- first family at 67, interchanging the first and fourth blocks.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
lemma order268 :
    ∃ M : Matrix (Fin 268) (Fin 268) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ z, M i z * M j z = 0 :=
  from_masks 67 88426526091409444147 81120608077635338453 74369945049576961050
    (by decide +kernel)

-- Balonin et al., https://arxiv.org/abs/1710.03037, §2, first family at 73.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
lemma order292 :
    ∃ M : Matrix (Fin 292) (Fin 292) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ z, M i z * M j z = 0 :=
  from_masks 73 8914864988643882535710 6616087064893076492916 7140302217638841223119
    (by decide +kernel)

/- Amicable Paley pairs, the Wallis product and Belevitch's square.
See §2 of https://arxiv.org/abs/2612.12658. -/
section Skew
variable {I J : Type} [Fintype I] [Fintype J]

lemma sign_sq {u : ℤ} (hu : u = 1 ∨ u = -1) : u * u = 1 := by
  rcases hu with rfl | rfl <;> decide

lemma skew_gram [DecidableEq I] (S : Matrix I I ℤ)
    (ss : ∀ i j, S j i = -S i j)
    (ps : ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1)
    (rs : ∀ i j, i ≠ j → ∑ k, S i k * S j k = 0) (i j : I) :
    ∑ k, S i k * S j k = if i = j then (Fintype.card I : ℤ) - 1 else 0 := by
  split
  · subst j
    have h (k : I) : S i k * S i k = 1 - if i = k then 1 else 0 := by
      by_cases e : i = k
      · subst k
        have : S i i = 0 := by have := ss i i; omega
        simp [this]
      · simp [e, sign_sq (ps i k e)]
    simp only [h, sum_sub_distrib]
    simp
  · exact rs _ _ ‹_›

lemma skew_join [DecidableEq I] (S : Matrix I I ℤ) (T W : Matrix J J ℤ)
    (ss : ∀ i j, S j i = -S i j)
    (ps : ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1)
    (rs : ∀ i j, i ≠ j → ∑ k, S i k * S j k = 0)
    (st : ∀ i j, T j i = -T i j)
    (pt : ∀ i j, i ≠ j → T i j = 1 ∨ T i j = -1)
    (rt : ∀ i j, i ≠ j → ∑ k, T i k * T j k = 0)
    (pw : ∀ i j, W i j = 1 ∨ W i j = -1)
    (rw' : ∀ i j, i ≠ j → ∑ k, W i k * W j k = 0)
    (sw : ∀ i j, W j i = W i j)
    (tw : ∀ i j, (∑ k, T i k * W j k) = ∑ k, W i k * T j k) :
    ∃ M : Matrix (I × J) (I × J) ℤ, (∀ i j, M j i = -M i j) ∧
      (∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0 := by
  let M : Matrix (I × J) (I × J) ℤ := fun i j =>
    S i.1 j.1 * W i.2 j.2 + if i.1 = j.1 then T i.2 j.2 else 0
  have zz (i : I) : S i i = 0 := by have := ss i i; omega
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    by_cases e : i = j
    · subst j; simp [M, zz, st x y]
    · simp [M, e, Ne.symm e, ss i j, sw x y]
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases e : i = j
    · subst j; simpa [M, zz] using pt x y (by simpa using h)
    · simpa [M, e] using pm_mul (ps i j e) (pw x y)
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    rw [Fintype.sum_prod_type, sum_comm]
    have ev (k : J) :
        (∑ z : I, M (i,x) (z,k) * M (j,y) (z,k)) =
        (∑ z, S i z * S j z) * (W x k * W y k) +
        S i j * (W x k * T y k) + S j i * (T x k * W y k) +
        (if i = j then T x k * T y k else 0) := by
      have term (z : I) : M (i,x) (z,k) * M (j,y) (z,k) =
          S i z * S j z * (W x k * W y k) +
          (if j = z then S i z * (W x k * T y k) else 0) +
          (if i = z then S j z * (T x k * W y k) else 0) +
          (if i = z then (if z = j then T x k * T y k else 0) else 0) := by
        dsimp [M]
        by_cases e : i = z <;> by_cases d : j = z <;>
          simp [e, d, eq_comm (a := z) (b := j)]
        all_goals ring
      simp only [term, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_mul]
    simp only [ev, sum_add_distrib, ← mul_sum, tw x y]
    rw [ss i j, neg_mul]
    by_cases e : i = j
    · subst j
      have ne : x ≠ y := by simpa using h
      simp [rw' x y ne, rt x y ne, zz]
    · simp [e, rs i j e]

set_option maxHeartbeats 800000 in
lemma signed_reflection [DecidableEq I] (S : Matrix I I ℤ)
    (ss : ∀ i j, S j i = -S i j)
    (ps : ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1)
    (rs : ∀ i j, i ≠ j → ∑ k, S i k * S j k = 0)
    (e : I ≃ I) (u : I → ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1)
    (he : ∀ i j, i = e j ↔ j = e i) (eu : ∀ i, u (e i) = u i)
    (hs : ∀ i j, S j (e i) * u i = S i (e j) * u j) :
    ∃ W : Matrix I I ℤ, (∀ i j, W i j = 1 ∨ W i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, W i k * W j k = 0) ∧ (∀ i j, W j i = W i j) ∧
      ∀ i j, (∑ k, S i k * W j k) = ∑ k, W i k * S j k := by
  let A : Matrix I I ℤ := S + 1
  let W : Matrix I I ℤ := fun i j => A i (e j) * u j
  have zz (i : I) : S i i = 0 := by have := ss i i; omega
  have sym (i j : I) : W j i = W i j := by
    simp only [W, A, Matrix.add_apply, Matrix.one_apply, add_mul, hs i j, ← he i j]
    split
    · subst i; rw [eu]
    · simp
  refine ⟨W, ?_, ?_, sym, ?_⟩
  · intro i j
    apply pm_mul _ (hu j)
    by_cases h : i = e j
    · simp [A, h, zz]
    · simpa [A, h] using ps i (e j) h
  · intro i j hij
    calc
      _ = ∑ k, (fun z => A i z * A j z) (e k) := by
        apply sum_congr rfl
        intro k _
        dsimp [W]
        rcases hu k with h|h <;> simp [h]
      _ = ∑ z, A i z * A j z := e.sum_comp (fun z => A i z * A j z)
      _ = 0 := by
        have sep (z : I) : A i z * A j z = S i z * S j z +
            (if i = z then S j z else 0) + (if j = z then S i z else 0) := by
          by_cases a : i = z
          · subst z; simp [A, hij.symm, zz]
          by_cases b : j = z
          · subst z; simp [A, hij, zz]
          simp [A, a, b]
        simp only [sep, sum_add_distrib, sum_ite_eq, mem_univ, if_true, rs i j hij, ss i j]
        ring
  · intro i j
    have cross (i j : I) : (∑ k, S i k * W j k) =
        S i (e j) * u j - (if i = e j then (Fintype.card I : ℤ) - 1 else 0) * u j := by
      have term (k : I) : S i k * W j k =
          ((if e j = k then S i k else 0) - S i k * S (e j) k) * u j := by
        rw [sym k j]
        dsimp only [W, A, Matrix.add_apply, Matrix.one_apply]
        simp only [ss (e j) k, eq_comm (a := k)]
        split <;> ring
      simp only [term, ← sum_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true,
        skew_gram S ss ps rs]
      ring
    rw [show (∑ k, W i k * S j k) = ∑ k, S j k * W i k from
      sum_congr rfl (fun _ _ => mul_comm _ _), cross, cross, hs i j]
    simp only [← he i j]
    split
    · subst i; rw [eu]
    · simp
end Skew

lemma field_pair {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h4 : Fintype.card F % 4 = 3) :
    ∃ S W : Matrix (Option F) (Option F) ℤ, (∀ i j, S j i = -S i j) ∧
      (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, S i k * S j k = 0) ∧
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, W i k * W j k = 0) ∧ (∀ i j, W j i = W i j) ∧
      ∀ i j, (∑ k, S i k * W j k) = ∑ k, W i k * S j k := by
  let χ := quadraticChar F
  let S : Matrix (Option F) (Option F) ℤ := fun i j =>
    match i,j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some a, some b => χ (-a + b)
  have hneg : χ (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by simp [FiniteField.isSquare_neg_one_iff, h4])
  have ss (i j) : S j i = - S i j := by
    cases i <;> cases j <;> simp [S]
    rename_i a b
    rw [show -b + a = (-1 : F) * (-a + b) by ring, map_mul, hneg, neg_one_mul]
  have ps : ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1 := by
    rintro (_|a) (_|b) h <;> simp [S] at h ⊢
    exact quadraticChar_dichotomy (by exact fun he => h (by linear_combination -he))
  have rs : ∀ i j, i ≠ j → ∑ k, S i k * S j k = 0 := by
    have hs (a : F) : ∑ x, χ (-a + x) = 0 :=
      (Equiv.sum_comp (Equiv.addLeft (-a)) χ).trans (quadraticChar_sum_zero hF)
    rintro (_|a) (_|b) h <;> rw [Fintype.sum_option] <;> simp [S, hs] at h ⊢
    have ht := char_corr hF (-a) (-b) (fun he => h (neg_injective he))
    change 1 + (∑ x, χ (-a + x) * χ (-b + x)) = 0
    rw [ht]
    norm_num
  let e := Equiv.optionCongr (Equiv.neg F)
  let u : Option F → ℤ := fun i => match i with | none => -1 | some _ => 1
  have hu (i) : u i = 1 ∨ u i = -1 := by cases i <;> simp [u]
  have he (i j) : i = e j ↔ j = e i := by
    cases i <;> cases j <;> simp [e, eq_neg_iff_add_eq_zero, add_comm]
  have eu (i) : u (e i) = u i := by cases i <;> rfl
  have hs (i j) : S j (e i) * u i = S i (e j) * u j := by
    cases i <;> cases j <;> simp [S, u, e, add_comm]
  obtain ⟨W, hw⟩ := signed_reflection S ss ps rs e u hu he eu hs
  exact ⟨S, W, ss, ps, rs, hw⟩

lemma factor_pair (r : ℕ) (hr : r = 2 ∨
    ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ r = q+1) :
    ∃ (I : Type) (_ : Fintype I), ∃ S W : Matrix I I ℤ, Fintype.card I = r ∧
      (∀ i j, S j i = -S i j) ∧
      (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, S i k * S j k = 0) ∧
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧
      (∀ i j, i ≠ j → ∑ k, W i k * W j k = 0) ∧ (∀ i j, W j i = W i j) ∧
      ∀ i j, (∑ k, S i k * W j k) = ∑ k, W i k * S j k := by
  classical
  rcases hr with rfl | ⟨q,hq,h4,rfl⟩
  · refine ⟨Fin 2, inferInstance, !![0,1; -1,0], !![1,1; 1,-1], by simp,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), he]
  have hF : ringChar F ≠ 2 := by
    intro h
    have hh := FiniteField.even_card_of_char_two h
    rw [hc] at hh
    omega
  obtain ⟨S,W,hw⟩ := field_pair hF (by rwa [hc])
  exact ⟨Option F, inferInstance, S, W, by simp [hc], hw⟩

lemma skew_product (l : List ℕ)
    (hl : ∀ r ∈ l, r = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ r = q+1) :
    ∃ (I : Type) (_ : Fintype I), ∃ S : Matrix I I ℤ, Fintype.card I = l.prod ∧
      (∀ i j, S j i = -S i j) ∧
      (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k, S i k * S j k = 0 := by
  classical
  induction l with
  | nil =>
    refine ⟨Unit, inferInstance, 0, by simp, by simp, ?_, ?_⟩ <;> simp
  | cons r l ih =>
    obtain ⟨I,fi,S,ci,ss,ps,rs⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    obtain ⟨J,fj,T,W,cj,st,pt,rt,pw,rw',sw,tw⟩ := factor_pair r (hl r List.mem_cons_self)
    obtain ⟨M,hm⟩ := skew_join S T W ss ps rs st pt rt pw rw' sw tw
    exact ⟨I × J, inferInstance, M, by simp [ci, cj, Nat.mul_comm], hm⟩

lemma normalized_core {I : Type} [Fintype I] [DecidableEq I] (S : Matrix I I ℤ)
    (ss : ∀ i j, S j i = -S i j)
    (ps : ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1)
    (rs : ∀ i j, i ≠ j → ∑ k, S i k * S j k = 0) (a : I) :
    ∃ C : Matrix {i // i ≠ a} {i // i ≠ a} ℤ,
      (∀ i j, C j i = -C i j) ∧ (∀ i, C i i = 0) ∧
      (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧ (∀ i, ∑ k, C i k = 0) ∧
      ∀ i j, i ≠ j → ∑ k, C i k * C j k = -1 := by
  let J := {i // i ≠ a}
  let C : Matrix J J ℤ := fun i j => S i a * S i j * S j a
  have off (i : J) := ps i a i.property
  have diag (i : I) : S i i = 0 := by have := ss i i; omega
  have trim (i j : I) (h : i ≠ j) : (∑ k : J, S i k * S j k) = -(S i a * S j a) := by
    have e := Finset.sum_subtype (F := inferInstance) (p := fun i => i ≠ a) (univ.erase a)
      (by simp) (fun k => S i k * S j k)
    change (∑ k : J, S i k * S j k) = _
    rw [← e, ← add_eq_zero_iff_eq_neg, sum_erase_add _ _ (mem_univ a), rs i j h]
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp [C]
    rw [ss i.val j.val]
    ring
  · intro i; simp [C, diag]
  · intro i j hij
    exact pm_mul (pm_mul (off i) (ps i j (fun h => hij (Subtype.ext h)))) (off j)
  · intro i
    have r := trim i a i.property
    rw [diag, mul_zero, neg_zero] at r
    calc
      _ = (-S i.val a) * ∑ k : J, S i k * S a k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        dsimp [C]
        rw [ss a k.val]
        ring
      _ = 0 := by rw [r, mul_zero]
  · intro i j hij
    have r := trim i j (fun h => hij (Subtype.ext h))
    calc
      _ = (S i.val a * S j.val a) * ∑ k : J, S i k * S j k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        dsimp [C]
        rcases off k with h | h <;> rw [h] <;> ring
      _ = -1 := by rw [r, mul_neg, sign_sq (pm_mul (off i) (off j))]

set_option maxHeartbeats 1200000 in
lemma square_core {I : Type} [Fintype I] [DecidableEq I] (C : Matrix I I ℤ)
    (cs : (∀ i j, C j i = -C i j) ∨ (∀ i j, C j i = C i j))
    (cz : ∀ i, C i i = 0) (cp : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (cm : ∀ i, ∑ k, C i k = 0) (cr : ∀ i j, i ≠ j → ∑ k, C i k * C j k = -1) :
    ∃ D : Matrix (I × I) (I × I) ℤ, (∀ i j, D j i = D i j) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = 1 ∨ D i j = -1) ∧ (∀ i, ∑ k, D i k = 0) ∧
      ∀ i j, i ≠ j → ∑ k, D i k * D j k = -1 := by
  let d (i j : I) : ℤ := if i = j then 1 else 0
  let D : Matrix (I × I) (I × I) ℤ := fun i j =>
    C i.1 j.1 * C i.2 j.2 + d i.2 j.2 - d i.1 j.1
  have sd (i j : I) : d j i = d i j := by simp [d, eq_comm]
  have dot (i j : I) : ∑ k, C i k * C j k = Fintype.card I * d i j - 1 := by
    by_cases e : i = j
    · subst j
      have eq (k) : C i k * C i k = 1 - d i k := by
        by_cases h : i = k
        · subst k; simp [cz, d]
        · simp [d, h, sign_sq (cp i k h)]
      simp [eq, sum_sub_distrib, d]
    · simp [cr i j e, d, e]
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    rcases cs with h|h <;> simp [D, sd i j, sd x y, h i j, h x y]
  · rintro ⟨i,x⟩; simp [D,cz,d]
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases e : i = j
    · subst j
      have : x ≠ y := by simpa using h
      simp [D, d, cz, this]
    by_cases g : x = y
    · subst y; simp [D, d, cz, e]
    simpa [D,d,e,g] using pm_mul (cp i j e) (cp x y g)
  · rintro ⟨i,x⟩
    simp only [D, sum_sub_distrib, sum_add_distrib, Fintype.sum_prod_type,
      ← mul_sum, cm, mul_zero, sum_const_zero, zero_add]
    simp [d]
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have term (k : I × I) : D (i,x) k * D (j,y) k =
        (C i k.1 * C j k.1) * (C x k.2 * C y k.2) +
        C i k.1 * (C x k.2 * d y k.2) -
        (C i k.1 * d j k.1) * C x k.2 +
        C j k.1 * (C y k.2 * d x k.2) -
        (C j k.1 * d i k.1) * C y k.2 +
        d x k.2 * d y k.2 + d i k.1 * d j k.1 -
        d i k.1 * d y k.2 - d j k.1 * d x k.2 := by
      dsimp only [D]; ring
    have dm (a : I) : ∑ k, d a k = 1 := by simp [d]
    have dd (a b : I) : ∑ k, d a k * d b k = d a b := by
      simp [d]
    simp only [term, Fintype.sum_prod_type, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← sum_mul, dot, cm, dm, dd, zero_mul, mul_zero]
    have both : d i j * d x y = 0 := by
      by_cases e : i = j
      · subst j
        have : x ≠ y := by simpa using h
        simp [d, this]
      simp [d, e]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    linear_combination (norm := ring_nf) (Fintype.card I : ℤ)^2 * both
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero, ← dd i j, mul_sum]
    apply sum_congr rfl
    intro z _; ring

lemma square_series (l : List ℕ)
    (hl : ∀ r ∈ l, r = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ r = q+1)
    (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I), ∃ D : Matrix I I ℤ,
      Fintype.card I = (l.prod-1)^(2^(k+1)) ∧
      (∀ i j, D j i = D i j) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = 1 ∨ D i j = -1) ∧ (∀ i, ∑ z, D i z = 0) ∧
      ∀ i j, i ≠ j → ∑ z, D i z * D j z = -1 := by
  classical
  induction k with
  | zero =>
    obtain ⟨I,fi,S,ci,ss,ps,rs⟩ := skew_product l hl
    have nonempty : Nonempty I := by
      apply Fintype.card_pos_iff.mp
      rw [ci]
      apply List.prod_pos
      intro r hr
      rcases hl r hr with rfl | ⟨q,_,_,rfl⟩ <;> omega
    obtain ⟨a⟩ := nonempty
    obtain ⟨C,cs,cz,cp,cm,cr⟩ := normalized_core S ss ps rs a
    obtain ⟨D,hd⟩ := square_core C (Or.inl cs) cz cp cm cr
    refine ⟨_, inferInstance, D, ?_, hd⟩
    simp [Fintype.card_subtype_compl, ci, pow_two]
  | succ k ih =>
    obtain ⟨I,fi,C,ci,cs,cz,cp,cm,cr⟩ := ih
    obtain ⟨D,hd⟩ := square_core C (Or.inr cs) cz cp cm cr
    refine ⟨I × I, inferInstance, D, ?_, hd⟩
    rw [Fintype.card_prod, ci, ← pow_two, ← pow_mul, ← pow_succ]

lemma conference_series (l : List ℕ)
    (hl : ∀ r ∈ l, r = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ r = q+1)
    (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I), ∃ C : Matrix I I ℤ,
      Fintype.card I = (l.prod-1)^(2^(k+1)) + 1 ∧ C.IsSymm ∧ (∀ i, C i i = 0) ∧
      (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      ∀ i j, i ≠ j → ∑ z, C i z * C j z = 0 := by
  obtain ⟨I,fi,D,ci,ds,dz,dp,dm,dr⟩ := square_series l hl k
  let C : Matrix (Option I) (Option I) ℤ := fun i j => match i,j with
    | none, none => 0
    | some a, some b => D a b
    | _, _ => 1
  refine ⟨Option I, inferInstance, C, by simp [ci], Matrix.IsSymm.ext ?_, ?_, ?_, ?_⟩
  · rintro (_|i) (_|j) <;> simp [C, ds]
  · rintro (_|i) <;> simp [C, dz]
  · rintro (_|i) (_|j) h <;> simp [C] at h ⊢
    exact dp i j h
  · rintro (_|i) (_|j) h <;> rw [Fintype.sum_option] <;> simp [C, dm] at h ⊢
    rw [dr i j h]; norm_num

theorem square_exact (l : List ℕ)
    (hl : ∀ r ∈ l, r = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ r = q+1)
    (k : ℕ) :
    let n := 2 * ((l.prod-1)^(2^(k+1)) + 1)
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ z, M i z * M j z = 0 := by
  classical
  obtain ⟨I, fi, C, ci, cs, cz, cp, cr⟩ := conference_series l hl k
  exact reindex_exact (by simp [ci]) (double_conference C cs cz cp cr)

theorem square_bound (l : List ℕ)
    (hl : ∀ r ∈ l, r = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ r = q+1)
    (k : ℕ) :
    let n := (l.prod-1)^(2^(k+1)) + 1
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, M i z * M j z| ≤ 2 := by
  classical
  intro n
  obtain ⟨I, fi, C, ci, cs, cz, cp, cr⟩ := conference_series l hl k
  let A := C + 1
  have sign (i j) : A i j = 1 ∨ A i j = -1 := by
    by_cases h : i = j
    · simp [A,h,cz]
    · simp [A,h,cp i j h]
  have bound (i j) (h : i ≠ j) : |∑ z, A i z * A j z| ≤ 2 := by
    have term (z : I) : A i z * A j z = C i z * C j z +
        (if i = z then C j z else 0) + (if j = z then C i z else 0) := by
      by_cases e : i = z
      · subst z; simp [A, Ne.symm h, cz]
      by_cases b : j = z
      · subst z; simp [A, h, cz]
      simp [A, e, b]
    simp only [term, sum_add_distrib, sum_ite_eq, mem_univ, if_true, cr i j h, cs.apply i j]
    rcases cp i j h with g | g <;> norm_num [g]
  obtain ⟨M,sm,pm,rm⟩ := restrict_bound n (le_of_eq ci.symm) 2 A
    (cs.add Matrix.isSymm_one) sign bound
  refine ⟨M,sm,pm,fun i j h => (rm i j h).trans ?_⟩
  change Fintype.card I = n at ci
  simp [ci]

/-- Two sequences suffice at twice an odd order. Only one must be even under reflection. -/
lemma two_sequences {G : Type} [Fintype G] [AddCommGroup G] (f g : G → ℤ)
    (pf : ∀ x, f x = 1 ∨ f x = -1) (pg : ∀ x, g x = 1 ∨ g x = -1)
    (sf : ∀ x, f (-x) = f x)
    (hc : ∀ t : G, t ≠ 0 →
      |(∑ z, f z * f (t+z)) + (∑ z, g z * g (t+z))| ≤ 2) :
    ∃ M : Matrix (Bool × G) (Bool × G) ℤ, M.IsSymm ∧
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, M i z * M j z| ≤ 2 := by
  let M : Matrix (Bool × G) (Bool × G) ℤ := fun i j =>
    if i.1 = j.1 then (if i.1 then -f (i.2-j.2) else f (i.2-j.2)) else g (i.2+j.2)
  have sy (x y : G) : f (y-x) = f (x-y) := by rw [← neg_sub x y, sf]
  refine ⟨M, Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · rintro ⟨b,x⟩ ⟨c,y⟩
    cases b <;> cases c <;> simp [M, sy x y, add_comm y x]
  · rintro ⟨b,x⟩ ⟨c,y⟩
    cases b <;> cases c <;> simp [M, pf, pg]
    have := pf (x-y)
    omega
  · rintro ⟨b,x⟩ ⟨c,y⟩ h
    have shift (a : G → ℤ) :
        (∑ z, a (x+z) * a (y+z)) = ∑ z, a z * a (y-x+z) := by
      rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z => a z * a (y-x+z))]
      simp only [Equiv.coe_addLeft, show ∀ z, y-x+(x+z) = y+z from fun z => by abel]
    have same (ne : x ≠ y) :
        |(∑ z, f (x-z) * f (y-z)) + (∑ z, g (x+z) * g (y+z))| ≤ 2 := by
      have rev : (∑ z, f (x-z) * f (y-z)) = ∑ z, f (x+z) * f (y+z) := by
        simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.neg G) (fun z => f (x+z) * f (y+z))
      rw [rev, shift, shift]
      exact hc _ (sub_ne_zero.mpr (Ne.symm ne))
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have mix := commute_sum f g x y
    cases b <;> cases c <;> simp [M, sum_neg_distrib] at h ⊢
    all_goals first | exact same h | rw [add_comm]; exact same h | rw [mix]; simp

lemma pair_order {v n : ℕ} [NeZero v] (hn : n = 2*v)
    (h : ∃ f g : ZMod v → ℤ, (∀ x, f x = 1 ∨ f x = -1) ∧
      (∀ x, g x = 1 ∨ g x = -1) ∧ (∀ x, f (-x) = f x) ∧
      ∀ t : ZMod v, t ≠ 0 →
        |(∑ z, f z * f (t+z)) + (∑ z, g z * g (t+z))| ≤ 2) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, M i z * M j z| ≤ 3 := by
  obtain ⟨f,g,pf,pg,sf,hc⟩ := h
  obtain ⟨A,sa,pa,ra⟩ := two_sequences f g pf pg sf hc
  have card : Fintype.card (Bool × ZMod v) = n := by simp [hn, ZMod.card]
  obtain ⟨M,sm,pm,rm⟩ := restrict_bound n card.ge 2 A sa pa ra
  refine ⟨M,sm,pm,fun i j ne => (rm i j ne).trans ?_⟩
  rw [card]; norm_num

/-- The exact orders used to remove whole blocks of four consecutive orders. -/
lemma larger_product (l : List ℕ) (hl : ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) ∨
      r = 268 ∨ r = 292 ∨
      (∃ ks : List ℕ, r = 2 ^ ((ks.map fun k => if k = 0 then 1 else 2).sum + 1) *
        (2 * (ks.map (2^·)).sum + 1)) ∨
      (∃ (s : List ℕ) (k : ℕ), (∀ b ∈ s, b = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ b = q+1) ∧
        r = 2 * ((s.prod-1)^(2^(k+1)) + 1)) ∨
      (∃ (a : ℕ) (L : List (ZMod (2*a+1) → ℤ)), r = 2^(L.length+1)*(2*a+1) ∧
        (∀ x : ZMod (2*a+1), (if x = 0 then (1 : ℤ) else 0) +
          (L.map fun f => |f x| + |f (-x)|).sum = 1) ∧
        ∀ t : ZMod (2*a+1), t ≠ 0 → (L.map fun f => ∑ x, f x * f (x-t)).sum = 0)) :
    ∃ M : Matrix (Fin l.prod) (Fin l.prod) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ z, M i z * M j z = 0 := by
  induction l with
  | nil => exact exact_product [] (by simp)
  | cons r l ih =>
    rw [List.prod_cons]
    refine product_orders ?_ (ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)))
    rcases hl r List.mem_cons_self with h|⟨j,hj,hu,h⟩|⟨q,hq,ho,h⟩|h|h|⟨ks,h⟩|
      ⟨s,k,hs,h⟩|⟨a,L,h,mass,corr⟩
    · subst r; exact order_two
    · subst r; exact small_exact j hj hu
    · subst r; exact paley_seed q hq ho
    · subst r; exact order268
    · subst r; exact order292
    · subst r; exact dyadic_seed ks
    · subst r; exact square_exact s hs k
    · subst r
      have seed := masks_order L mass corr
      dsimp only at seed
      rw [ZMod.card] at seed
      exact seed

/-- Residual orders with odd block index. -/
def H1 : Prop :=
  ∀ m : ℕ, 64 < m → Odd m → ¬ IsPrimePow (4*m-3) →
    (¬ ∃ (s : List ℕ) (k : ℕ), (∀ b ∈ s, b = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ b = q+1) ∧
      4*m-2 = (s.prod-1)^(2^(k+1)) + 1) →
    (¬ ∃ f g : ZMod (2*(m-1)+1) → ℤ, (∀ x, f x = 1 ∨ f x = -1) ∧
      (∀ x, g x = 1 ∨ g x = -1) ∧ (∀ x, f (-x) = f x) ∧
      ∀ t : ZMod (2*(m-1)+1), t ≠ 0 →
        |(∑ z, f z * f (t+z)) + (∑ z, g z * g (t+z))| ≤ 2) →
    (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) ∨
      r = 268 ∨ r = 292 ∨
      (∃ ks : List ℕ, r = 2 ^ ((ks.map fun k => if k = 0 then 1 else 2).sum + 1) *
        (2 * (ks.map (2^·)).sum + 1)) ∨
      (∃ (s : List ℕ) (k : ℕ), (∀ b ∈ s, b = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ b = q+1) ∧
        r = 2 * ((s.prod-1)^(2^(k+1)) + 1)) ∨
      (∃ (a : ℕ) (L : List (ZMod (2*a+1) → ℤ)), r = 2^(L.length+1)*(2*a+1) ∧
        (∀ x : ZMod (2*a+1), (if x = 0 then (1 : ℤ) else 0) +
          (L.map fun f => |f x| + |f (-x)|).sum = 1) ∧
        ∀ t : ZMod (2*a+1), t ≠ 0 → (L.map fun f => ∑ x, f x * f (x-t)).sum = 0)) →
    ∃ M : Matrix (Fin (4*m-2)) (Fin (4*m-2)) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, M i z * M j z| ≤ 3

/-- Residual orders with even block index. -/
def H2 : Prop :=
  ∀ m : ℕ, 64 < m → Even m → ¬ IsPrimePow (4*m-3) →
    (¬ ∃ (s : List ℕ) (k : ℕ), (∀ b ∈ s, b = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ b = q+1) ∧
      4*m-2 = (s.prod-1)^(2^(k+1)) + 1) →
    (¬ ∃ f g : ZMod (2*(m-1)+1) → ℤ, (∀ x, f x = 1 ∨ f x = -1) ∧
      (∀ x, g x = 1 ∨ g x = -1) ∧ (∀ x, f (-x) = f x) ∧
      ∀ t : ZMod (2*(m-1)+1), t ≠ 0 →
        |(∑ z, f z * f (t+z)) + (∑ z, g z * g (t+z))| ≤ 2) →
    (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) ∨
      r = 268 ∨ r = 292 ∨
      (∃ ks : List ℕ, r = 2 ^ ((ks.map fun k => if k = 0 then 1 else 2).sum + 1) *
        (2 * (ks.map (2^·)).sum + 1)) ∨
      (∃ (s : List ℕ) (k : ℕ), (∀ b ∈ s, b = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ b = q+1) ∧
        r = 2 * ((s.prod-1)^(2^(k+1)) + 1)) ∨
      (∃ (a : ℕ) (L : List (ZMod (2*a+1) → ℤ)), r = 2^(L.length+1)*(2*a+1) ∧
        (∀ x : ZMod (2*a+1), (if x = 0 then (1 : ℤ) else 0) +
          (L.map fun f => |f x| + |f (-x)|).sum = 1) ∧
        ∀ t : ZMod (2*a+1), t ≠ 0 → (L.map fun f => ∑ x, f x * f (x-t)).sum = 0)) →
    ∃ M : Matrix (Fin (4*m-2)) (Fin (4*m-2)) ℤ, M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, M i z * M j z| ≤ 3

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R3_H2_R1.H2 := by
  intro h1 h2 m hm hp _
  by_cases hit : ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) ∨
      r = 268 ∨ r = 292 ∨
      (∃ ks : List ℕ, r = 2 ^ ((ks.map fun k => if k = 0 then 1 else 2).sum + 1) *
        (2 * (ks.map (2^·)).sum + 1)) ∨
      (∃ (s : List ℕ) (k : ℕ), (∀ b ∈ s, b = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ b = q+1) ∧
        r = 2 * ((s.prod-1)^(2^(k+1)) + 1)) ∨
      (∃ (a : ℕ) (L : List (ZMod (2*a+1) → ℤ)), r = 2^(L.length+1)*(2*a+1) ∧
        (∀ x : ZMod (2*a+1), (if x = 0 then (1 : ℤ) else 0) +
          (L.map fun f => |f x| + |f (-x)|).sum = 1) ∧
        ∀ t : ZMod (2*a+1), t ≠ 0 → (L.map fun f => ∑ x, f x * f (x-t)).sum = 0)
  · obtain ⟨l,he,hl⟩ := hit
    obtain ⟨A,sa,pa,ra⟩ := larger_product l hl
    obtain ⟨M,sm,pm,rm⟩ := restrict_bound (4*m-2) (by rw [Fintype.card_fin, he]; omega)
      0 A sa pa (fun i j ne => by simp [ra i j ne])
    refine ⟨M,sm,pm,fun i j ne => (rm i j ne).trans ?_⟩
    rw [Fintype.card_fin, he]
    omega
  by_cases conf : ∃ (s : List ℕ) (k : ℕ), (∀ b ∈ s, b = 2 ∨ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ b = q+1) ∧
      4*m-2 = (s.prod-1)^(2^(k+1)) + 1
  · obtain ⟨s,k,hs,eq⟩ := conf
    rw [eq]
    obtain ⟨M,sm,pm,rm⟩ := square_bound s hs k
    exact ⟨M,sm,pm,fun i j ne => (rm i j ne).trans (by decide)⟩
  by_cases pair : ∃ f g : ZMod (2*(m-1)+1) → ℤ, (∀ x, f x = 1 ∨ f x = -1) ∧
      (∀ x, g x = 1 ∨ g x = -1) ∧ (∀ x, f (-x) = f x) ∧
      ∀ t : ZMod (2*(m-1)+1), t ≠ 0 →
        |(∑ z, f z * f (t+z)) + (∑ z, g z * g (t+z))| ≤ 2
  · exact pair_order (v := 2*(m-1)+1) (by omega) pair
  rcases Nat.even_or_odd m with even | odd
  · exact h2 m hm even hp conf pair hit
  · exact h1 m hm odd hp conf pair hit

end OMA.R_arxiv_2307_09736_R3_H2_R1_H2_R3
