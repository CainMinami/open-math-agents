import OMAStatements.S_arxiv_1905_07554_c2
import Mathlib

namespace GW1905

open OMA.S_arxiv_1905_07554_c2 Tree

/-- partial derivative of a position function -/
noncomputable def pd {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) : ℝ :=
  deriv (fun s => f (Function.update q i s)) (q i)

/-- the modified potential as a function of the position -/
noncomputable def G {d : ℕ} (V : (Fin d → ℝ) → ℝ) : Tree → (Fin d → ℝ) → ℝ
  | .B => V
  | .star U₁ U₂ => fun q => ∑ i, pd i (G V U₁) q * pd i (G V U₂) q

theorem deriv_kin {d : ℕ} (p : Fin d → ℝ) (i : Fin d) :
    deriv (fun s => (∑ j, Function.update p i s j ^ 2) / 2) (p i) = p i := by
  have h : ∀ j ∈ Finset.univ, HasDerivAt (fun s => Function.update p i s j ^ 2)
      (if j = i then 2 * p i else 0) (p i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simpa using hasDerivAt_pow 2 (p j)
    · simp only [Function.update_of_ne hj, hj, if_false]
      exact hasDerivAt_const _ _
  have := (HasDerivAt.fun_sum h).div_const 2
  rw [this.deriv]; simp

theorem deriv_lin {d : ℕ} (a p : Fin d → ℝ) (i : Fin d) :
    deriv (fun s => ∑ j, a j * Function.update p i s j) (p i) = a i := by
  have h : ∀ j ∈ Finset.univ, HasDerivAt (fun s => a j * Function.update p i s j)
      (if j = i then a i else 0) (p i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simpa using (hasDerivAt_id (p j)).const_mul (a j)
    · simp only [Function.update_of_ne hj, hj, if_false]
      exact hasDerivAt_const _ _
  rw [(HasDerivAt.fun_sum h).deriv]; simp

theorem ev_eq {d : ℕ} (V : (Fin d → ℝ) → ℝ) (t : Tree) : ev V t = fun q _ => G V t q := by
  induction t with
  | B => rfl
  | star a b iha ihb =>
    have h1 : poisson (ev V a) (kinetic d) = fun q p => ∑ i, pd i (G V a) q * p i := by
      funext q p
      rw [iha]
      simp only [poisson, kinetic, deriv_const, deriv_kin, pd, mul_zero, sub_zero]
    funext q p
    rw [ev, h1, ihb]
    simp only [poisson, deriv_const, zero_mul, sub_zero, deriv_lin]
    simp only [G, pd]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- one-dimensional version -/
noncomputable def h (v : ℝ → ℝ) : Tree → ℝ → ℝ
  | .B => v
  | .star U₁ U₂ => fun x => deriv (h v U₁) x * deriv (h v U₂) x

theorem G_one {n : ℕ} (v : ℝ → ℝ) (t : Tree) :
    G (fun q : Fin (n + 1) → ℝ => v (q 0)) t = fun q => h v t (q 0) := by
  induction t with
  | B => rfl
  | star a b iha ihb =>
    funext q
    simp only [G, h]
    rw [Finset.sum_eq_single 0]
    · rw [iha, ihb]; simp [pd]
    · intro i _ hi
      rw [iha]; simp [pd, Function.update_of_ne (Ne.symm hi)]
    · simp

section calc1
variable {v u0 u1 u2 u3 : ℝ → ℝ} (h0 : ∀ x, HasDerivAt v (u0 x) x) (h1 : ∀ x, HasDerivAt u0 (u1 x) x)
  (h2 : ∀ x, HasDerivAt u1 (u2 x) x) (h3 : ∀ x, HasDerivAt u2 (u3 x) x)
include h0

theorem dB (x : ℝ) : deriv (h v B) x = u0 x := (h0 x).deriv

theorem v2 : h v T2 = fun x => u0 x ^ 2 := by
  funext x; simp only [h]; rw [(h0 x).deriv]; ring

include h1
theorem d2 (x : ℝ) : deriv (h v T2) x = 2 * u0 x * u1 x := by
  rw [v2 h0]
  have := (h1 x).fun_pow 2
  rw [this.deriv]; ring

theorem v3 : h v T3 = fun x => 2 * u0 x ^ 2 * u1 x := by
  funext x; change deriv _ x * deriv _ x = _; rw [d2 h0 h1, dB h0]; ring

include h2
theorem d3 (x : ℝ) : deriv (h v T3) x = 2 * u0 x ^ 2 * u2 x + 4 * u0 x * u1 x ^ 2 := by
  rw [v3 h0 h1]
  have := (((h1 x).fun_pow 2).const_mul 2).fun_mul (h2 x)
  rw [this.deriv]; ring

theorem v4 : h v T4 = fun x => 2 * u0 x ^ 3 * u2 x + 4 * u0 x ^ 2 * u1 x ^ 2 := by
  funext x; change deriv _ x * deriv _ x = _; rw [d3 h0 h1 h2, dB h0]; ring

omit h2 in
theorem v4' : h v T22 = fun x => 4 * u0 x ^ 2 * u1 x ^ 2 := by
  funext x; change deriv _ x * deriv _ x = _; rw [d2 h0 h1]; ring

theorem d4' (x : ℝ) : deriv (h v T22) x =
    8 * u0 x ^ 2 * u1 x * u2 x + 8 * u0 x * u1 x ^ 3 := by
  rw [v4' h0 h1]
  have := (((h1 x).fun_pow 2).const_mul 4).fun_mul ((h2 x).fun_pow 2)
  rw [this.deriv]; ring

theorem v5' : h v (star T22 B) = fun x =>
    8 * u0 x ^ 3 * (u1 x * u2 x) + 8 * u0 x ^ 2 * u1 x ^ 3 := by
  funext x; change deriv _ x * deriv _ x = _; rw [d4' h0 h1 h2, dB h0]; ring

theorem v5'' : h v (star T3 T2) = fun x =>
    4 * u0 x ^ 3 * (u1 x * u2 x) + 8 * u0 x ^ 2 * u1 x ^ 3 := by
  funext x; change deriv _ x * deriv _ x = _; rw [d3 h0 h1 h2, d2 h0 h1]; ring

include h3
theorem d4 (x : ℝ) : deriv (h v T4) x =
    2 * u0 x ^ 3 * u3 x + 14 * u0 x ^ 2 * u1 x * u2 x + 8 * u0 x * u1 x ^ 3 := by
  rw [v4 h0 h1 h2]
  have := ((((h1 x).fun_pow 3).const_mul 2).fun_mul (h3 x)).fun_add
    ((((h1 x).fun_pow 2).const_mul 4).fun_mul ((h2 x).fun_pow 2))
  rw [this.deriv]; ring

theorem v5 : h v (star T4 B) = fun x =>
    2 * u0 x ^ 4 * u3 x + 14 * u0 x ^ 3 * u1 x * u2 x + 8 * u0 x ^ 2 * u1 x ^ 3 := by
  funext x; change deriv _ x * deriv _ x = _; rw [d4 h0 h1 h2 h3, dB h0]; ring

theorem d5' (x : ℝ) : deriv (h v (star T22 B)) x =
    8 * u0 x ^ 3 * u1 x * u3 x + 8 * u0 x ^ 3 * u2 x ^ 2 + 48 * u0 x ^ 2 * u1 x ^ 2 * u2 x
      + 16 * u0 x * u1 x ^ 4 := by
  rw [v5' h0 h1 h2]
  have := ((((h1 x).fun_pow 3).const_mul 8).fun_mul ((h2 x).fun_mul (h3 x))).fun_add
    ((((h1 x).fun_pow 2).const_mul 8).fun_mul ((h2 x).fun_pow 3))
  rw [this.deriv]; ring

theorem d5'' (x : ℝ) : deriv (h v (star T3 T2)) x =
    4 * u0 x ^ 3 * u1 x * u3 x + 4 * u0 x ^ 3 * u2 x ^ 2 + 36 * u0 x ^ 2 * u1 x ^ 2 * u2 x
      + 16 * u0 x * u1 x ^ 4 := by
  rw [v5'' h0 h1 h2]
  have := ((((h1 x).fun_pow 3).const_mul 4).fun_mul ((h2 x).fun_mul (h3 x))).fun_add
    ((((h1 x).fun_pow 2).const_mul 8).fun_mul ((h2 x).fun_pow 3))
  rw [this.deriv]; ring

end calc1

theorem pow_d (c x : ℝ) (n : ℕ) : HasDerivAt (fun s : ℝ => c * s ^ n) (c * (n * x ^ (n - 1))) x :=
  (hasDerivAt_pow n x).const_mul c

theorem cg {f g : ℝ → ℝ} {f' g' x : ℝ} (H : HasDerivAt f f' x) (h1 : ∀ s, g s = f s)
    (h2 : g' = f') : HasDerivAt g g' x := by
  rw [show g = f from funext h1, h2]; exact H

/-- two-dimensional bookkeeping: values and partial derivatives of a modified potential -/
theorem G_two (V : (Fin 2 → ℝ) → ℝ) {a : Tree} {P Px Py : ℝ → ℝ → ℝ}
    (ha : G V a = fun q => P (q 0) (q 1)) (hx : ∀ x y, HasDerivAt (fun s => P s y) (Px x y) x)
    (hy : ∀ x y, HasDerivAt (fun s => P x s) (Py x y) y) (q : Fin 2 → ℝ) :
    pd 0 (G V a) q = Px (q 0) (q 1) ∧ pd 1 (G V a) q = Py (q 0) (q 1) := by
  rw [ha]
  constructor
  · have : (fun s => P (Function.update q 0 s 0) (Function.update q 0 s 1)) = fun s => P s (q 1) := by
      funext s; simp
    simp only [pd, this]; exact (hx _ _).deriv
  · have : (fun s => P (Function.update q 1 s 0) (Function.update q 1 s 1)) = fun s => P (q 0) s := by
      funext s; simp
    simp only [pd, this]; exact (hy _ _).deriv

theorem planar : relation (fun q : Fin 2 → ℝ => q 0 ^ 2 * q 1) ![1, 0] 0 = -192 := by
  set V : (Fin 2 → ℝ) → ℝ := fun q => q 0 ^ 2 * q 1 with hV
  have e1 := G_two V (a := B) (P := fun x y => x ^ 2 * y) (Px := fun x y => 2 * x * y)
    (Py := fun x y => x ^ 2) rfl
    (fun x y => by exact cg (pow_d y x 2) (fun s => by beta_reduce; ring) (by push_cast; ring))
    (fun x y => by exact cg (pow_d (x ^ 2) y 1) (fun s => by beta_reduce; ring) (by push_cast; ring))
  have f2 : G V T2 = fun q => q 0 ^ 4 + 4 * q 0 ^ 2 * q 1 ^ 2 := by
    funext q; simp only [G.eq_2, Fin.sum_univ_two, (e1 q).1, (e1 q).2]; ring
  have e2 := G_two V (P := fun x y => x ^ 4 + 4 * x ^ 2 * y ^ 2)
    (Px := fun x y => 4 * x ^ 3 + 8 * x * y ^ 2) (Py := fun x y => 8 * x ^ 2 * y) f2
    (fun x y => by
      exact cg ((pow_d 1 x 4).fun_add (pow_d (4 * y ^ 2) x 2)) (fun s => by beta_reduce; ring) (by push_cast; ring))
    (fun x y => by
      exact cg ((pow_d (x ^ 4) y 0).fun_add (pow_d (4 * x ^ 2) y 2)) (fun s => by beta_reduce; ring) (by push_cast; ring))
  have f3 : G V T3 = fun q => 16 * q 0 ^ 4 * q 1 + 16 * q 0 ^ 2 * q 1 ^ 3 := by
    funext q; rw [G.eq_2]; simp only [Fin.sum_univ_two, (e1 q).1, (e1 q).2, (e2 q).1, (e2 q).2]; ring
  have e3 := G_two V (P := fun x y => 16 * x ^ 4 * y + 16 * x ^ 2 * y ^ 3)
    (Px := fun x y => 64 * x ^ 3 * y + 32 * x * y ^ 3)
    (Py := fun x y => 16 * x ^ 4 + 48 * x ^ 2 * y ^ 2) f3
    (fun x y => by
      exact cg ((pow_d (16 * y) x 4).fun_add (pow_d (16 * y ^ 3) x 2)) (fun s => by beta_reduce; ring) (by push_cast; ring))
    (fun x y => by
      exact cg ((pow_d (16 * x ^ 4) y 1).fun_add (pow_d (16 * x ^ 2) y 3)) (fun s => by beta_reduce; ring) (by push_cast; ring))
  have f4 : G V T4 =
      fun q => 16 * q 0 ^ 6 + 176 * q 0 ^ 4 * q 1 ^ 2 + 64 * q 0 ^ 2 * q 1 ^ 4 := by
    funext q; rw [G.eq_2]; simp only [Fin.sum_univ_two, (e1 q).1, (e1 q).2, (e3 q).1, (e3 q).2]; ring
  have e4 := G_two V (P := fun x y => 16 * x ^ 6 + 176 * x ^ 4 * y ^ 2 + 64 * x ^ 2 * y ^ 4)
    (Px := fun x y => 96 * x ^ 5 + 704 * x ^ 3 * y ^ 2 + 128 * x * y ^ 4)
    (Py := fun x y => 352 * x ^ 4 * y + 256 * x ^ 2 * y ^ 3) f4
    (fun x y => by
      exact cg (((pow_d 16 x 6).fun_add (pow_d (176 * y ^ 2) x 4)).fun_add (pow_d (64 * y ^ 4) x 2)) (fun s => by beta_reduce; ring) (by push_cast; ring))
    (fun x y => by
      exact cg (((pow_d (16 * x ^ 6) y 0).fun_add (pow_d (176 * x ^ 4) y 2)).fun_add (pow_d (64 * x ^ 2) y 4)) (fun s => by beta_reduce; ring) (by push_cast; ring))
  have f4' : G V T22 =
      fun q => 16 * q 0 ^ 6 + 128 * q 0 ^ 4 * q 1 ^ 2 + 64 * q 0 ^ 2 * q 1 ^ 4 := by
    funext q; rw [G.eq_2]; simp only [Fin.sum_univ_two, (e2 q).1, (e2 q).2]; ring
  have e4' := G_two V (P := fun x y => 16 * x ^ 6 + 128 * x ^ 4 * y ^ 2 + 64 * x ^ 2 * y ^ 4)
    (Px := fun x y => 96 * x ^ 5 + 512 * x ^ 3 * y ^ 2 + 128 * x * y ^ 4)
    (Py := fun x y => 256 * x ^ 4 * y + 256 * x ^ 2 * y ^ 3) f4'
    (fun x y => by
      exact cg (((pow_d 16 x 6).fun_add (pow_d (128 * y ^ 2) x 4)).fun_add (pow_d (64 * y ^ 4) x 2)) (fun s => by beta_reduce; ring) (by push_cast; ring))
    (fun x y => by
      exact cg (((pow_d (16 * x ^ 6) y 0).fun_add (pow_d (128 * x ^ 4) y 2)).fun_add (pow_d (64 * x ^ 2) y 4)) (fun s => by beta_reduce; ring) (by push_cast; ring))
  have f5' : G V (star T22 B) =
      fun q => 448 * q 0 ^ 6 * q 1 + 1280 * q 0 ^ 4 * q 1 ^ 3 + 256 * q 0 ^ 2 * q 1 ^ 5 := by
    funext q; rw [G.eq_2]; simp only [Fin.sum_univ_two, (e1 q).1, (e1 q).2, (e4' q).1, (e4' q).2]; ring
  have e5' := G_two V
    (P := fun x y => 448 * x ^ 6 * y + 1280 * x ^ 4 * y ^ 3 + 256 * x ^ 2 * y ^ 5)
    (Px := fun x y => 2688 * x ^ 5 * y + 5120 * x ^ 3 * y ^ 3 + 512 * x * y ^ 5)
    (Py := fun x y => 448 * x ^ 6 + 3840 * x ^ 4 * y ^ 2 + 1280 * x ^ 2 * y ^ 4) f5'
    (fun x y => by
      exact cg (((pow_d (448 * y) x 6).fun_add (pow_d (1280 * y ^ 3) x 4)).fun_add (pow_d (256 * y ^ 5) x 2)) (fun s => by beta_reduce; ring) (by push_cast; ring))
    (fun x y => by
      exact cg (((pow_d (448 * x ^ 6) y 1).fun_add (pow_d (1280 * x ^ 4) y 3)).fun_add (pow_d (256 * x ^ 2) y 5)) (fun s => by beta_reduce; ring) (by push_cast; ring))
  have f5'' : G V (star T3 T2) =
      fun q => 384 * q 0 ^ 6 * q 1 + 1024 * q 0 ^ 4 * q 1 ^ 3 + 256 * q 0 ^ 2 * q 1 ^ 5 := by
    funext q; rw [G.eq_2]; simp only [Fin.sum_univ_two, (e2 q).1, (e2 q).2, (e3 q).1, (e3 q).2]; ring
  have e5'' := G_two V
    (P := fun x y => 384 * x ^ 6 * y + 1024 * x ^ 4 * y ^ 3 + 256 * x ^ 2 * y ^ 5)
    (Px := fun x y => 2304 * x ^ 5 * y + 4096 * x ^ 3 * y ^ 3 + 512 * x * y ^ 5)
    (Py := fun x y => 384 * x ^ 6 + 3072 * x ^ 4 * y ^ 2 + 1280 * x ^ 2 * y ^ 4) f5''
    (fun x y => by
      exact cg (((pow_d (384 * y) x 6).fun_add (pow_d (1024 * y ^ 3) x 4)).fun_add (pow_d (256 * y ^ 5) x 2)) (fun s => by beta_reduce; ring) (by push_cast; ring))
    (fun x y => by
      exact cg (((pow_d (384 * x ^ 6) y 1).fun_add (pow_d (1024 * x ^ 4) y 3)).fun_add (pow_d (256 * x ^ 2) y 5)) (fun s => by beta_reduce; ring) (by push_cast; ring))
  have gs : ∀ (a b : Tree) (q : Fin 2 → ℝ), G V (star a b) q =
      pd 0 (G V a) q * pd 0 (G V b) q + pd 1 (G V a) q * pd 1 (G V b) q := by
    intro a b q; rw [G.eq_2]; simp only [Fin.sum_univ_two]
  simp only [relation, ev_eq]
  rw [gs (star T3 T2), gs (star T22 B), gs T4,
    gs T22, gs T3 T3,
    (e1 _).1, (e1 _).2, (e2 _).1, (e2 _).2, (e3 _).1, (e3 _).2, (e4 _).1,
    (e4 _).2, (e4' _).1, (e4' _).2, (e5' _).1, (e5' _).2, (e5'' _).1, (e5'' _).2]
  simp; norm_num

end GW1905

open GW1905 OMA.S_arxiv_1905_07554_c2 Tree in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554_c2.main := by
  refine ⟨?_, ?_, ⟨![1, 0], 0, by rw [planar]; norm_num⟩⟩
  · intro d hd c hc
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    have key : ∀ e a b r s : ℝ, c 0 * e + c 1 * a ^ 2 + c 2 * (2 * a ^ 2 * b) +
        c 3 * (2 * a ^ 3 * r + 4 * a ^ 2 * b ^ 2) + c 4 * (4 * a ^ 2 * b ^ 2) +
        c 5 * (2 * a ^ 4 * s + 14 * a ^ 3 * b * r + 8 * a ^ 2 * b ^ 3) +
        c 6 * (8 * a ^ 3 * (b * r) + 8 * a ^ 2 * b ^ 3) +
        c 7 * (4 * a ^ 3 * (b * r) + 8 * a ^ 2 * b ^ 3) = 0 := by
      intro e a b r s
      obtain ⟨v, hvd⟩ : ∃ f : ℝ → ℝ, f = fun x => e * x ^ 0 + a * x ^ 1 + b / 2 * x ^ 2 + r / 6 * x ^ 3 + s / 24 * x ^ 4 := ⟨_, rfl⟩
      obtain ⟨u0, hu0d⟩ : ∃ f : ℝ → ℝ, f = fun x => a * x ^ 0 + b * x ^ 1 + r / 2 * x ^ 2 + s / 6 * x ^ 3 := ⟨_, rfl⟩
      obtain ⟨u1, hu1d⟩ : ∃ f : ℝ → ℝ, f = fun x => b * x ^ 0 + r * x ^ 1 + s / 2 * x ^ 2 := ⟨_, rfl⟩
      obtain ⟨u2, hu2d⟩ : ∃ f : ℝ → ℝ, f = fun x => r * x ^ 0 + s * x ^ 1 := ⟨_, rfl⟩
      obtain ⟨u3, hu3d⟩ : ∃ f : ℝ → ℝ, f = fun _ => s := ⟨_, rfl⟩
      have h0 : ∀ x, HasDerivAt v (u0 x) x := fun x => by
        exact cg (((((pow_d e x 0).fun_add (pow_d a x 1)).fun_add (pow_d (b / 2) x 2)).fun_add
          (pow_d (r / 6) x 3)).fun_add (pow_d (s / 24) x 4)) (fun s => by rw [hvd]) (by rw [hu0d]; push_cast; ring)
      have h1 : ∀ x, HasDerivAt u0 (u1 x) x := fun x => by
        exact cg ((((pow_d a x 0).fun_add (pow_d b x 1)).fun_add (pow_d (r / 2) x 2)).fun_add
          (pow_d (s / 6) x 3)) (fun s => by rw [hu0d]) (by rw [hu1d]; push_cast; ring)
      have h2 : ∀ x, HasDerivAt u1 (u2 x) x := fun x => by
        exact cg (((pow_d b x 0).fun_add (pow_d r x 1)).fun_add (pow_d (s / 2) x 2)) (fun s => by rw [hu1d]) (by rw [hu2d]; push_cast; ring)
      have h3 : ∀ x, HasDerivAt u2 (u3 x) x := fun x => by
        exact cg ((pow_d r x 0).fun_add (pow_d s x 1)) (fun s => by rw [hu2d]) (by rw [hu3d]; push_cast; ring)
      have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin (n + 1) → ℝ => v (q 0)) := by
        rw [hvd]; fun_prop
      have hz := hc _ hsm 0 0
      simp only [Fin.sum_univ_eight, ev_eq, G_one] at hz
      simp only [small] at hz
      simp only [Matrix.cons_val, v2 h0, v3 h0 h1, v4 h0 h1 h2, v4' h0 h1, v5 h0 h1 h2 h3,
        v5' h0 h1 h2, v5'' h0 h1 h2, h.eq_1] at hz
      have e0 : v 0 = e := by simp [hvd]
      have e1 : u0 0 = a := by simp [hu0d]
      have e2 : u1 0 = b := by simp [hu1d]
      have e3 : u2 0 = r := by simp [hu2d]
      have e4 : u3 0 = s := by rw [hu3d]
      simp only [Pi.zero_apply, e0, e1, e2, e3, e4] at hz
      linear_combination hz
    have k0 := key 1 0 0 0 0
    have k1 := key 0 1 0 0 0
    have k2 := key 0 1 1 0 0
    have k3 := key 0 1 (-1) 0 0
    have k4 := key 0 1 2 0 0
    have k5 := key 0 1 0 1 0
    have k6 := key 0 1 0 0 1
    have k7 := key 0 1 1 1 0
    norm_num at k0 k1 k2 k3 k4 k5 k6 k7
    funext i
    fin_cases i <;> simp <;> linarith
  · intro V hV q p
    let v : ℝ → ℝ := fun s => V fun _ => s
    have hVv : V = fun q : Fin (0 + 1) → ℝ => v (q 0) := by
      funext q; simp only [v]; congr 1; funext i; rw [Subsingleton.elim i 0]
    have hv : ContDiff ℝ (⊤ : ℕ∞) v := hV.comp (contDiff_pi.2 fun _ => contDiff_id)
    have hd : ∀ k : ℕ, ∀ x, HasDerivAt (iteratedDeriv k v) (iteratedDeriv (k + 1) v x) x := by
      intro k x
      rw [iteratedDeriv_succ]
      exact ((hv.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt
    have h0 : ∀ x, HasDerivAt v (iteratedDeriv 1 v x) x := by
      intro x; have := hd 0 x; rwa [iteratedDeriv_zero] at this
    simp only [relation, ev_eq]
    rw [hVv]
    simp only [G_one]
    have hs : ∀ (a b : Tree) (x : ℝ), h v (star a b) x = deriv (h v a) x * deriv (h v b) x :=
      fun _ _ _ => rfl
    rw [hs (star T3 T2), hs (star T22 B), hs T4,
      hs T22, hs T3 T3]
    simp only [dB h0, d2 h0 (hd 1), d3 h0 (hd 1) (hd 2), d4 h0 (hd 1) (hd 2) (hd 3),
      d4' h0 (hd 1) (hd 2), d5' h0 (hd 1) (hd 2) (hd 3), d5'' h0 (hd 1) (hd 2) (hd 3)]
    ring
