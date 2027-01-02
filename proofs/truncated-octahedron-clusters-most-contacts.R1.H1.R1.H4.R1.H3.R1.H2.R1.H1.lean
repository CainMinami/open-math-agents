import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Step truncated-octahedron-clusters-most-contacts.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1
-- Credit: @0thomas
-- Source: https://arxiv.org/abs/2609.31331 (Strachan, Conjecture 2)

/-!
Exact interior rigidity with an area bound on exceptions.
The first section proves a three-dimensional kissing bound by the
polynomial method. It is included to avoid assuming a global degree
bound. The proof of rigidity uses exact unit distances throughout.
We count the remaining exceptions by covering deficient stars by cubes.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424262
-- The following independent proof of the shell estimate is reused
-- from my earlier submission, with its original attributions.

-- This finite shell bound also follows from the weighted inequality
-- in Hales, arXiv:1209.6043, Lemma 1. We prove it here independently.

section

/-!
# The kissing number in dimension three

An exact spherical-code proof over Fin 3 → ℝ, inspired by the method in
O. R. Musin, The kissing problem in three dimensions, arXiv:math/0410324.
See also Schütte and van der Waerden for the classical theorem.

The present argument uses a different polynomial and a cap with threshold
177/250. A bound on the first two moments of the heights in that cap
allows just one line and one quadratic in the multiple-point estimates.
The univariate inequalities are certified by integer subdivision.


-- Credit: @0thomas
-/

/-!
## A cap and two moment estimates for the three-dimensional kissing problem

We use a spherical polynomial argument inspired by O. R. Musin, The kissing
problem in three dimensions (arXiv:math/0410324). Here a smaller cap permits
an elementary projection argument. Taking absolute values in a nontrivial
linear relation proves the strict obtuse-vector bound in a plane.
-/

open Matrix Finset
namespace FCCKiss
noncomputable section

abbrev V := Fin 3 → ℝ

lemma norm_nonneg (v : V) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma plane (x : V) (hx : x ⬝ᵥ x = 1) (v : Fin 3 → V) (w : V)
    (hxv : ∀ i, v i ⬝ᵥ x = 0)
    (hvv : ∀ i j, i ≠ j → v i ⬝ᵥ v j < 0)
    (hvw : ∀ i, v i ⬝ᵥ w < 0) : False := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of v
  have hn : x ≠ 0 := by
    rintro rfl
    simp at hx
  have det : M.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hn, funext hxv⟩
  obtain ⟨a, ha, ea⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
  let b : V := fun i => |a i|
  have expansion (t : V) :
      (t ᵥ* M) ⬝ᵥ (t ᵥ* M) = ∑ i, ∑ j, t i * t j * (v i ⬝ᵥ v j) := by
    rw [vecMul_eq_sum, sum_dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rfl
  have eb : b ᵥ* M = 0 := by
    apply dotProduct_self_eq_zero.mp
    refine le_antisymm ?_ (norm_nonneg _)
    calc
      _ ≤ (a ᵥ* M) ⬝ᵥ (a ᵥ* M) := by
        rw [expansion, expansion]
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases ij : i = j
        · subst j
          simp [b, abs_mul_abs_self]
        · apply mul_le_mul_of_nonpos_right _ (hvv i j ij).le
          simpa only [b, abs_mul] using le_abs_self (a i * a j)
      _ = 0 := by rw [ea, zero_dotProduct]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ha
  change a k ≠ 0 at hk
  have hlt : ∑ i, b i * (v i ⬝ᵥ w) < ∑ _i : Fin 3, (0 : ℝ) :=
    sum_lt_sum (fun i _ => mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hvw i).le)
      ⟨k, mem_univ _, mul_neg_of_pos_of_neg (abs_pos.mpr hk) (hvw k)⟩
  have hz : (b ᵥ* M) ⬝ᵥ w = 0 := by rw [eb, zero_dotProduct]
  rw [vecMul_eq_sum, sum_dotProduct] at hz
  simp only [smul_dotProduct, smul_eq_mul] at hz
  rw [sum_const_zero] at hlt
  exact hlt.ne hz

end
end FCCKiss

/-!
## Exact univariate inequalities for a degree-nine spherical polynomial

All tests use integer Bernstein coefficients. The subdivision identities
and the polynomial expansions are proved by ring normalization. The
positive scale on each half is 2^9. Coefficients include no binomial
factor until evaluation.
-/

namespace FCCKiss
noncomputable section

def f (t : ℝ) : ℝ :=
  (474932315*t^9 - 1005739020*t^7 + 708164226*t^5 + 111731200*t^4 -
    126602060*t^3 - 28569792*t^2 + 1609083*t - 22976) / 12800000

lemma f_one : f 1 = 1058617/100000 := by norm_num [f]

namespace Bernstein

structure Coeff where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ
  c9 : ℤ

def eval (b : Coeff) (t : ℝ) : ℝ :=
  1 * (b.c0 : ℝ) * (1-t)^9 * t^0 +
  9 * (b.c1 : ℝ) * (1-t)^8 * t^1 +
  36 * (b.c2 : ℝ) * (1-t)^7 * t^2 +
  84 * (b.c3 : ℝ) * (1-t)^6 * t^3 +
  126 * (b.c4 : ℝ) * (1-t)^5 * t^4 +
  126 * (b.c5 : ℝ) * (1-t)^4 * t^5 +
  84 * (b.c6 : ℝ) * (1-t)^3 * t^6 +
  36 * (b.c7 : ℝ) * (1-t)^2 * t^7 +
  9 * (b.c8 : ℝ) * (1-t)^1 * t^8 +
  1 * (b.c9 : ℝ) * (1-t)^0 * t^9

def Good (b : Coeff) : Prop :=
  0 ≤ b.c0 ∧ 0 ≤ b.c1 ∧ 0 ≤ b.c2 ∧ 0 ≤ b.c3 ∧ 0 ≤ b.c4 ∧ 0 ≤ b.c5 ∧ 0 ≤ b.c6 ∧ 0 ≤ b.c7 ∧ 0 ≤ b.c8 ∧ 0 ≤ b.c9

instance (b : Coeff) : Decidable (Good b) := by unfold Good; infer_instance

lemma good_sound {b : Coeff} (h : Good b) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ eval b t := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have hn : 0 ≤ 1-t := sub_nonneg.mpr ht'
  unfold eval
  positivity

def left (b : Coeff) : Coeff :=
  ⟨512*(1*b.c0),
   256*(1*b.c0 + 1*b.c1),
   128*(1*b.c0 + 2*b.c1 + 1*b.c2),
   64*(1*b.c0 + 3*b.c1 + 3*b.c2 + 1*b.c3),
   32*(1*b.c0 + 4*b.c1 + 6*b.c2 + 4*b.c3 + 1*b.c4),
   16*(1*b.c0 + 5*b.c1 + 10*b.c2 + 10*b.c3 + 5*b.c4 + 1*b.c5),
   8*(1*b.c0 + 6*b.c1 + 15*b.c2 + 20*b.c3 + 15*b.c4 + 6*b.c5 + 1*b.c6),
   4*(1*b.c0 + 7*b.c1 + 21*b.c2 + 35*b.c3 + 35*b.c4 + 21*b.c5 + 7*b.c6 + 1*b.c7),
   2*(1*b.c0 + 8*b.c1 + 28*b.c2 + 56*b.c3 + 70*b.c4 + 56*b.c5 + 28*b.c6 + 8*b.c7 + 1*b.c8),
   1*(1*b.c0 + 9*b.c1 + 36*b.c2 + 84*b.c3 + 126*b.c4 + 126*b.c5 + 84*b.c6 + 36*b.c7 + 9*b.c8 + 1*b.c9)⟩

set_option maxHeartbeats 1500000 in
lemma left_eq (b : Coeff) (t : ℝ) : eval (left b) (2*t) = 512 * eval b t := by
  unfold eval left
  push_cast
  ring

def right (b : Coeff) : Coeff :=
  ⟨1*(1*b.c9 + 9*b.c8 + 36*b.c7 + 84*b.c6 + 126*b.c5 + 126*b.c4 + 84*b.c3 + 36*b.c2 + 9*b.c1 + 1*b.c0),
   2*(1*b.c9 + 8*b.c8 + 28*b.c7 + 56*b.c6 + 70*b.c5 + 56*b.c4 + 28*b.c3 + 8*b.c2 + 1*b.c1),
   4*(1*b.c9 + 7*b.c8 + 21*b.c7 + 35*b.c6 + 35*b.c5 + 21*b.c4 + 7*b.c3 + 1*b.c2),
   8*(1*b.c9 + 6*b.c8 + 15*b.c7 + 20*b.c6 + 15*b.c5 + 6*b.c4 + 1*b.c3),
   16*(1*b.c9 + 5*b.c8 + 10*b.c7 + 10*b.c6 + 5*b.c5 + 1*b.c4),
   32*(1*b.c9 + 4*b.c8 + 6*b.c7 + 4*b.c6 + 1*b.c5),
   64*(1*b.c9 + 3*b.c8 + 3*b.c7 + 1*b.c6),
   128*(1*b.c9 + 2*b.c8 + 1*b.c7),
   256*(1*b.c9 + 1*b.c8),
   512*(1*b.c9)⟩

set_option maxHeartbeats 1500000 in
lemma right_eq (b : Coeff) (t : ℝ) : eval (right b) (2*t-1) = 512 * eval b t := by
  unfold eval right
  push_cast
  ring

def test : ℕ → Coeff → Bool
  | 0, b => decide (Good b)
  | k+1, b => decide (Good b) || (test k (left b) && test k (right b))

lemma test_sound (k : ℕ) (b : Coeff) (hb : test k b = true)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ eval b t := by
  induction k generalizing b t with
  | zero =>
    exact good_sound (of_decide_eq_true hb) ht ht'
  | succ k ih =>
    rw [test, Bool.or_eq_true, Bool.and_eq_true] at hb
    rcases hb with h | ⟨hl, hr⟩
    · exact good_sound (of_decide_eq_true h) ht ht'
    by_cases h : 2*t ≤ 1
    · have h0 := ih _ hl (2*t) (by linarith) h
      rw [left_eq] at h0
      linarith
    · have h0 := ih _ hr (2*t-1) (by linarith) (by linarith)
      rw [right_eq] at h0
      linarith

end Bernstein

open Bernstein

private def cap_oneB : Coeff :=
  ⟨1482840838244688925469173561953,
   1429670567397501203381294672250,
   1342831859696718398089052250000,
   1212162677746416368047218750000,
   1029021075034121328856250000000,
   790461553593241867187500000000,
   506665289593992187500000000000,
   213452315079882812500000000000,
   -7442058203125000000000000000,
   3562207031250000000000000000⟩

set_option maxHeartbeats 800000 in
private theorem cap_one_ok : test 2 cap_oneB = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cap_one (z : ℝ) (l : 708/1000 ≤ z) (u : z ≤ 1) :
    f (-z) ≤ 241/100 := by
  let t := (1000*z - 708) / 292
  have h := test_sound _ _ cap_one_ok t (by unfold t; linarith) (by unfold t; linarith)
  have he : eval cap_oneB t = 615234375000000000000000000000 * (241/100 - f (-z)) := by
    unfold eval cap_oneB t f
    push_cast
    ring
  rw [he] at h
  linarith only [h]

private def cap_lineB : Coeff :=
  ⟨1356463244688925469173561953,
   127834629897501203381294672250,
   220644359696718398089052250000,
   269623615246416368047218750000,
   266130450034121328856250000000,
   207219366093241867187500000000,
   103071539593992187500000000000,
   -10492997420117187500000000000,
   -51738933203125000000000000000,
   138913769531250000000000000000⟩

set_option maxHeartbeats 800000 in
private theorem cap_line_ok : test 1 cap_lineB = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cap_line (z : ℝ) (l : 708/1000 ≤ z) (u : z ≤ 1) :
    f (-z) ≤ 9*z - 637/100 := by
  let t := (1000*z - 708) / 292
  have h := test_sound _ _ cap_line_ok t (by unfold t; linarith) (by unfold t; linarith)
  have he : eval cap_lineB t = 615234375000000000000000000000 * (9*z - 637/100 - f (-z)) := by
    unfold eval cap_lineB t f
    push_cast
    ring
  rw [he] at h
  linarith only [h]

private def cap_quadB : Coeff :=
  ⟨307906994688925469173561953,
   48258148647501203381294672250,
   86029186259218398089052250000,
   103458982433916368047218750000,
   91905590659121328856250000000,
   48423512968241867187500000000,
   -16806074468507812500000000000,
   -67963139607617187500000000000,
   -23312370703125000000000000000,
   276726269531250000000000000000⟩

set_option maxHeartbeats 800000 in
private theorem cap_quad_ok : test 3 cap_quadB = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cap_quad (z : ℝ) (l : 708/1000 ≤ z) (u : z ≤ 1) :
    f (-z) ≤ 1612/100*z^2 - 1776/100*z + 4494/1000 := by
  let t := (1000*z - 708) / 292
  have h := test_sound _ _ cap_quad_ok t (by unfold t; linarith) (by unfold t; linarith)
  have he : eval cap_quadB t = 615234375000000000000000000000 * (1612/100*z^2 - 1776/100*z + 4494/1000 - f (-z)) := by
    unfold eval cap_quadB t f
    push_cast
    ring
  rw [he] at h
  linarith only [h]

end
end FCCKiss

/-!
## A sum-of-squares proof of spherical positivity

The real and imaginary parts of the kth power of a horizontal coordinate
give a rank-two positive kernel. The power recurrence lets us work
entirely over the reals, including at the poles of the sphere.
-/

open Matrix Finset
namespace FCCKiss
noncomputable section

def power (x : V) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => (x 0 * (power x n).1 - x 1 * (power x n).2,
            x 1 * (power x n).1 + x 0 * (power x n).2)

def wave (d r : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => d
  | n+2 => 2*d*wave d r (n+1) - r*wave d r n

def horizontal (x y : V) : ℝ := x 0 * y 0 + x 1 * y 1

def harmonic (k : ℕ) (x y : V) : ℝ :=
  wave (horizontal x y) ((1 - x 2 ^ 2)*(1 - y 2 ^ 2)) k

lemma sphere (x : V) (hx : x ⬝ᵥ x = 1) : 1 - x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_succ] at hx
  norm_num at hx
  nlinarith only [hx]

lemma harmonic_eq (x y : V) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (k : ℕ) :
    harmonic k x y = (power x k).1 * (power y k).1 + (power x k).2 * (power y k).2 := by
  unfold harmonic
  rw [sphere x hx, sphere y hy]
  induction k using Nat.twoStepInduction with
  | zero => norm_num [power, wave]
  | one => simp [power, wave, horizontal]
  | more n hn hs =>
    rw [wave, hs, hn]
    simp only [power, horizontal]
    ring

variable {α : Type*} {s : Finset α} {x : α → V}

def Positive (s : Finset α) (x : α → V) (K : V → V → ℝ) : Prop :=
  0 ≤ ∑ i ∈ s, ∑ j ∈ s, K (x i) (x j)

lemma Positive.add {K L : V → V → ℝ} (h : Positive s x K) (g : Positive s x L) :
    Positive s x (fun u v => K u v + L u v) := by
  unfold Positive
  simp only [sum_add_distrib]
  exact add_nonneg h g

lemma Positive.scale {K : V → V → ℝ} (c : ℝ) (hc : 0 ≤ c) (h : Positive s x K) :
    Positive s x (fun u v => c * K u v) := by
  unfold Positive
  simp only [← mul_sum]
  exact mul_nonneg hc h

lemma Positive.congr {K L : V → V → ℝ} (h : Positive s x K)
    (e : ∀ u v, K u v = L u v) : Positive s x L := by
  have he : K = L := funext fun u => funext (e u)
  exact he ▸ h

lemma sep (s : Finset α) (x : α → V) (g : V → ℝ) :
    Positive s x (fun u v => g u * g v) := by
  unfold Positive
  simp only [← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

def term (k : ℕ) (g : ℝ → ℝ) (u v : V) : ℝ :=
  g (u 2) * g (v 2) * harmonic k u v

lemma term_pos (s : Finset α) (x : α → V) (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1)
    (k : ℕ) (g : ℝ → ℝ) : Positive s x (term k g) := by
  let a (u : V) := g (u 2) * (power u k).1
  let b (u : V) := g (u 2) * (power u k).2
  have h := (sep s x a).add (sep s x b)
  unfold Positive at h ⊢
  refine le_trans h (le_of_eq ?_)
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  unfold term a b
  rw [harmonic_eq _ _ (hu i hi) (hu j hj)]
  ring

lemma dot_eq (x y : V) : x ⬝ᵥ y = horizontal x y + x 2 * y 2 := by
  simp only [dotProduct, Fin.sum_univ_succ, horizontal]
  norm_num
  ring

end
end FCCKiss

/-!
## Exact Legendre addition formulae for the six required degrees

For degree n, the kth term is a positive multiple of the product of two
kth derivatives of the Legendre polynomial and a horizontal harmonic.
The normalizations below remove common factors from each derivative.
The identities are checked by explicit expansion over the reals.
-/

open Matrix Finset
namespace FCCKiss
noncomputable section

variable {α : Type*}

def leg1 (x : ℝ) : ℝ := (x) / 1

set_option maxHeartbeats 900000 in
private lemma addition1 (u v d : ℝ) :
    (1) * ((u) * (v) * wave d ((1-u^2)*(1-v^2)) 0) +
    (1) * ((1) * (1) * wave d ((1-u^2)*(1-v^2)) 1) = leg1 (d+u*v) := by
  simp only [leg1, wave]
  ring

lemma leg1_pos (s : Finset α) (x : α → V) (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1) :
    Positive s x (fun u v => leg1 (u ⬝ᵥ v)) := by
  have h := (term_pos s x hu 0 (fun x => x)).scale (1) (by norm_num)
  have h := h.add ((term_pos s x hu 1 (fun _ => 1)).scale (1) (by norm_num))
  apply h.congr
  intro u v
  rw [dot_eq]
  exact addition1 (u 2) (v 2) (horizontal u v)

def leg2 (x : ℝ) : ℝ := (3*x^2 - 1) / 2

set_option maxHeartbeats 900000 in
private lemma addition2 (u v d : ℝ) :
    (1/4) * ((3*u^2 - 1) * (3*v^2 - 1) * wave d ((1-u^2)*(1-v^2)) 0) +
    (3) * ((u) * (v) * wave d ((1-u^2)*(1-v^2)) 1) +
    (3/4) * ((1) * (1) * wave d ((1-u^2)*(1-v^2)) 2) = leg2 (d+u*v) := by
  simp only [leg2, wave]
  ring

lemma leg2_pos (s : Finset α) (x : α → V) (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1) :
    Positive s x (fun u v => leg2 (u ⬝ᵥ v)) := by
  have h := (term_pos s x hu 0 (fun x => 3*x^2 - 1)).scale (1/4) (by norm_num)
  have h := h.add ((term_pos s x hu 1 (fun x => x)).scale (3) (by norm_num))
  have h := h.add ((term_pos s x hu 2 (fun _ => 1)).scale (3/4) (by norm_num))
  apply h.congr
  intro u v
  rw [dot_eq]
  exact addition2 (u 2) (v 2) (horizontal u v)

def leg3 (x : ℝ) : ℝ := (5*x^3 - 3*x) / 2

set_option maxHeartbeats 900000 in
private lemma addition3 (u v d : ℝ) :
    (1/4) * ((5*u^3 - 3*u) * (5*v^3 - 3*v) * wave d ((1-u^2)*(1-v^2)) 0) +
    (3/8) * ((5*u^2 - 1) * (5*v^2 - 1) * wave d ((1-u^2)*(1-v^2)) 1) +
    (15/4) * ((u) * (v) * wave d ((1-u^2)*(1-v^2)) 2) +
    (5/8) * ((1) * (1) * wave d ((1-u^2)*(1-v^2)) 3) = leg3 (d+u*v) := by
  simp only [leg3, wave]
  ring

lemma leg3_pos (s : Finset α) (x : α → V) (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1) :
    Positive s x (fun u v => leg3 (u ⬝ᵥ v)) := by
  have h := (term_pos s x hu 0 (fun x => 5*x^3 - 3*x)).scale (1/4) (by norm_num)
  have h := h.add ((term_pos s x hu 1 (fun x => 5*x^2 - 1)).scale (3/8) (by norm_num))
  have h := h.add ((term_pos s x hu 2 (fun x => x)).scale (15/4) (by norm_num))
  have h := h.add ((term_pos s x hu 3 (fun _ => 1)).scale (5/8) (by norm_num))
  apply h.congr
  intro u v
  rw [dot_eq]
  exact addition3 (u 2) (v 2) (horizontal u v)

def leg4 (x : ℝ) : ℝ := (35*x^4 - 30*x^2 + 3) / 8

set_option maxHeartbeats 900000 in
private lemma addition4 (u v d : ℝ) :
    (1/64) * ((35*u^4 - 30*u^2 + 3) * (35*v^4 - 30*v^2 + 3) * wave d ((1-u^2)*(1-v^2)) 0) +
    (5/8) * ((7*u^3 - 3*u) * (7*v^3 - 3*v) * wave d ((1-u^2)*(1-v^2)) 1) +
    (5/16) * ((7*u^2 - 1) * (7*v^2 - 1) * wave d ((1-u^2)*(1-v^2)) 2) +
    (35/8) * ((u) * (v) * wave d ((1-u^2)*(1-v^2)) 3) +
    (35/64) * ((1) * (1) * wave d ((1-u^2)*(1-v^2)) 4) = leg4 (d+u*v) := by
  simp only [leg4, wave]
  ring

lemma leg4_pos (s : Finset α) (x : α → V) (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1) :
    Positive s x (fun u v => leg4 (u ⬝ᵥ v)) := by
  have h := (term_pos s x hu 0 (fun x => 35*x^4 - 30*x^2 + 3)).scale (1/64) (by norm_num)
  have h := h.add ((term_pos s x hu 1 (fun x => 7*x^3 - 3*x)).scale (5/8) (by norm_num))
  have h := h.add ((term_pos s x hu 2 (fun x => 7*x^2 - 1)).scale (5/16) (by norm_num))
  have h := h.add ((term_pos s x hu 3 (fun x => x)).scale (35/8) (by norm_num))
  have h := h.add ((term_pos s x hu 4 (fun _ => 1)).scale (35/64) (by norm_num))
  apply h.congr
  intro u v
  rw [dot_eq]
  exact addition4 (u 2) (v 2) (horizontal u v)

def leg5 (x : ℝ) : ℝ := (63*x^5 - 70*x^3 + 15*x) / 8

set_option maxHeartbeats 900000 in
private lemma addition5 (u v d : ℝ) :
    (1/64) * ((63*u^5 - 70*u^3 + 15*u) * (63*v^5 - 70*v^3 + 15*v) * wave d ((1-u^2)*(1-v^2)) 0) +
    (15/64) * ((21*u^4 - 14*u^2 + 1) * (21*v^4 - 14*v^2 + 1) * wave d ((1-u^2)*(1-v^2)) 1) +
    (105/16) * ((3*u^3 - u) * (3*v^3 - v) * wave d ((1-u^2)*(1-v^2)) 2) +
    (35/128) * ((9*u^2 - 1) * (9*v^2 - 1) * wave d ((1-u^2)*(1-v^2)) 3) +
    (315/64) * ((u) * (v) * wave d ((1-u^2)*(1-v^2)) 4) +
    (63/128) * ((1) * (1) * wave d ((1-u^2)*(1-v^2)) 5) = leg5 (d+u*v) := by
  simp only [leg5, wave]
  ring

lemma leg5_pos (s : Finset α) (x : α → V) (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1) :
    Positive s x (fun u v => leg5 (u ⬝ᵥ v)) := by
  have h := (term_pos s x hu 0 (fun x => 63*x^5 - 70*x^3 + 15*x)).scale (1/64) (by norm_num)
  have h := h.add ((term_pos s x hu 1 (fun x => 21*x^4 - 14*x^2 + 1)).scale (15/64) (by norm_num))
  have h := h.add ((term_pos s x hu 2 (fun x => 3*x^3 - x)).scale (105/16) (by norm_num))
  have h := h.add ((term_pos s x hu 3 (fun x => 9*x^2 - 1)).scale (35/128) (by norm_num))
  have h := h.add ((term_pos s x hu 4 (fun x => x)).scale (315/64) (by norm_num))
  have h := h.add ((term_pos s x hu 5 (fun _ => 1)).scale (63/128) (by norm_num))
  apply h.congr
  intro u v
  rw [dot_eq]
  exact addition5 (u 2) (v 2) (horizontal u v)

def leg9 (x : ℝ) : ℝ := (12155*x^9 - 25740*x^7 + 18018*x^5 - 4620*x^3 + 315*x) / 128

set_option maxHeartbeats 3000000 in
private lemma addition9 (u v d : ℝ) :
    (1/16384) * ((12155*u^9 - 25740*u^7 + 18018*u^5 - 4620*u^3 + 315*u) * (12155*v^9 - 25740*v^7 + 18018*v^5 - 4620*v^3 + 315*v) * wave d ((1-u^2)*(1-v^2)) 0) +
    (45/16384) * ((2431*u^8 - 4004*u^6 + 2002*u^4 - 308*u^2 + 7) * (2431*v^8 - 4004*v^6 + 2002*v^4 - 308*v^2 + 7) * wave d ((1-u^2)*(1-v^2)) 1) +
    (495/2048) * ((221*u^7 - 273*u^5 + 91*u^3 - 7*u) * (221*v^7 - 273*v^5 + 91*v^3 - 7*v) * wave d ((1-u^2)*(1-v^2)) 2) +
    (1155/8192) * ((221*u^6 - 195*u^4 + 39*u^2 - 1) * (221*v^6 - 195*v^4 + 39*v^2 - 1) * wave d ((1-u^2)*(1-v^2)) 3) +
    (45045/4096) * ((17*u^5 - 10*u^3 + u) * (17*v^5 - 10*v^3 + v) * wave d ((1-u^2)*(1-v^2)) 4) +
    (1287/8192) * ((85*u^4 - 30*u^2 + 1) * (85*v^4 - 30*v^2 + 1) * wave d ((1-u^2)*(1-v^2)) 5) +
    (2145/2048) * ((17*u^3 - 3*u) * (17*v^3 - 3*v) * wave d ((1-u^2)*(1-v^2)) 6) +
    (6435/32768) * ((17*u^2 - 1) * (17*v^2 - 1) * wave d ((1-u^2)*(1-v^2)) 7) +
    (109395/16384) * ((u) * (v) * wave d ((1-u^2)*(1-v^2)) 8) +
    (12155/32768) * ((1) * (1) * wave d ((1-u^2)*(1-v^2)) 9) = leg9 (d+u*v) := by
  simp only [leg9, wave]
  ring

lemma leg9_pos (s : Finset α) (x : α → V) (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1) :
    Positive s x (fun u v => leg9 (u ⬝ᵥ v)) := by
  have h := (term_pos s x hu 0 (fun x => 12155*x^9 - 25740*x^7 + 18018*x^5 - 4620*x^3 + 315*x)).scale (1/16384) (by norm_num)
  have h := h.add ((term_pos s x hu 1 (fun x => 2431*x^8 - 4004*x^6 + 2002*x^4 - 308*x^2 + 7)).scale (45/16384) (by norm_num))
  have h := h.add ((term_pos s x hu 2 (fun x => 221*x^7 - 273*x^5 + 91*x^3 - 7*x)).scale (495/2048) (by norm_num))
  have h := h.add ((term_pos s x hu 3 (fun x => 221*x^6 - 195*x^4 + 39*x^2 - 1)).scale (1155/8192) (by norm_num))
  have h := h.add ((term_pos s x hu 4 (fun x => 17*x^5 - 10*x^3 + x)).scale (45045/4096) (by norm_num))
  have h := h.add ((term_pos s x hu 5 (fun x => 85*x^4 - 30*x^2 + 1)).scale (1287/8192) (by norm_num))
  have h := h.add ((term_pos s x hu 6 (fun x => 17*x^3 - 3*x)).scale (2145/2048) (by norm_num))
  have h := h.add ((term_pos s x hu 7 (fun x => 17*x^2 - 1)).scale (6435/32768) (by norm_num))
  have h := h.add ((term_pos s x hu 8 (fun x => x)).scale (109395/16384) (by norm_num))
  have h := h.add ((term_pos s x hu 9 (fun _ => 1)).scale (12155/32768) (by norm_num))
  apply h.congr
  intro u v
  rw [dot_eq]
  exact addition9 (u 2) (v 2) (horizontal u v)

lemma polynomial_pos (s : Finset α) (x : α → V) (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1) :
    Positive s x (fun u v => f (u ⬝ᵥ v) - 1) := by
  have h := (leg1_pos s x hu).scale (183027/100000) (by norm_num)
  have h := h.add ((leg2_pos s x hu).scale (349999/100000) (by norm_num))
  have h := h.add ((leg3_pos s x hu).scale (182884/100000) (by norm_num))
  have h := h.add ((leg4_pos s x hu).scale (199520/100000) (by norm_num))
  have h := h.add ((leg5_pos s x hu).scale (4114/100000) (by norm_num))
  have h := h.add ((leg9_pos s x hu).scale (39073/100000) (by norm_num))

  apply h.congr
  intro u v
  unfold leg1 leg2 leg3 leg4 leg5 leg9 f
  ring

theorem lower (s : Finset α) (x : α → V) (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1) :
    (s.card : ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, f (x i ⬝ᵥ x j) := by
  have h := polynomial_pos s x hu
  unfold Positive at h
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  rw [sq]
  exact sub_nonneg.mp h

end
end FCCKiss

end

section

/-!
A quantitative kissing bound, with unit direction dot products at
most 5001/10000. The cap estimates and positive polynomial are those
of FCCKiss, using the spherical polynomial method of O. R. Musin.
The factor 4999/2500 permits a small violation of the usual separation.
-/
open Matrix Finset FCCKiss FCCKiss.Bernstein
namespace NearKiss
noncomputable section
variable {α : Type*}

lemma cap_bound (s : Finset α) (x : V) (hx : x ⬝ᵥ x = 1) (y : α → V)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ⬝ᵥ y j ≤ 5001/10000)
    (hc : ∀ i ∈ s, 708/1000 ≤ -(x ⬝ᵥ y i)) : s.card ≤ 3 := by
  let p : α → V := fun i => y i - (x ⬝ᵥ y i) • x
  have perp (i : α) : p i ⬝ᵥ x = 0 := by
    dsimp [p]
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hx, dotProduct_comm (y i) x]
    ring
  have obt (i : α) (hi : i ∈ s) (j : α) (hj : j ∈ s) (ij : i ≠ j) :
      p i ⬝ᵥ p j < 0 := by
    change p i ⬝ᵥ (y j - (x ⬝ᵥ y j) • x) < 0
    rw [dotProduct_sub, dotProduct_smul, perp, smul_zero, sub_zero]
    dsimp [p]
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    nlinarith only [hp i hi j hj ij, mul_le_mul (hc i hi) (hc j hj)
      (by norm_num) (le_trans (by norm_num) (hc i hi))]
  by_contra! h
  obtain ⟨i,j,k,l,hi,hj,hk,hl,ij,ik,il,jk,jl,kl⟩ := three_lt_card_iff.mp h
  apply plane x hx ![p i,p j,p k] (p l)
  · intro r
    fin_cases r <;> exact perp _
  · intro r t hrt
    fin_cases r <;> fin_cases t <;> try exact (hrt rfl).elim
    · exact obt i hi j hj ij
    · exact obt i hi k hk ik
    · exact obt j hj i hi ij.symm
    · exact obt j hj k hk jk
    · exact obt k hk i hi ik.symm
    · exact obt k hk j hj jk.symm
  · intro r
    fin_cases r
    · exact obt i hi l hl il
    · exact obt j hj l hl jl
    · exact obt k hk l hl kl

lemma weighted (s : Finset α) (y : α → V)
    (hu : ∀ i ∈ s, y i ⬝ᵥ y i = 1)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ⬝ᵥ y j ≤ 5001/10000)
    (t : α → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) :
    (4999/2500) * ((∑ i ∈ s, t i • y i) ⬝ᵥ (∑ i ∈ s, t i • y i)) ≤
      (∑ i ∈ s, t i)^2 + ∑ i ∈ s, t i^2 := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, t i * t j * (4999/2500 * (y i ⬝ᵥ y j)) := by
      rw [sum_dotProduct, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [dotProduct_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (t i * t j + if j = i then t i ^ 2 else 0) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases ji : j = i
      · subst j
        rw [hu i hi, if_pos rfl]
        nlinarith only [sq_nonneg (t i)]
      · rw [if_neg ji, add_zero]
        exact mul_le_of_le_one_right (mul_nonneg (ht i hi) (ht j hj))
          (by linarith only [hp i hi j hj (Ne.symm ji)])
    _ = _ := by
      rw [sq, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_add_distrib, sum_ite_eq', if_pos hi, mul_sum]

lemma moments (s : Finset α) (x : V) (hx : x ⬝ᵥ x = 1) (y : α → V)
    (hu : ∀ i ∈ s, y i ⬝ᵥ y i = 1)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ⬝ᵥ y j ≤ 5001/10000)
    (z : α → ℝ) (hz : ∀ i ∈ s, x ⬝ᵥ y i = - z i)
    (hc : ∀ i ∈ s, 708/1000 ≤ z i)
    (m : ℝ) (hm : (s.card : ℝ) = m) :
    let Z := ∑ i ∈ s, z i
    (4999/2500) * Z^2 ≤ m*(m+1) ∧ ∑ i ∈ s, z i^2 ≤ 2500/4999 + Z^2/(m+1) := by
  let Z := ∑ i ∈ s, z i
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have bound : (4999/2500) * Z^2 ≤ m*(m+1) := by
    have h := weighted s y hu hp (fun _ => 1) (by intros; norm_num)
    simp only [one_smul, one_pow, sum_const, nsmul_eq_mul, mul_one, hm] at h
    let u := ∑ i ∈ s, y i
    have xu : x ⬝ᵥ u = - Z := by
      rw [show u = ∑ i ∈ s, y i from rfl, dotProduct_sum, show Z = ∑ i ∈ s, z i from rfl,
        ← sum_neg_distrib]
      exact sum_congr rfl hz
    have h0 := FCCKiss.norm_nonneg (u + Z • x)
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, dotProduct_comm u x, xu, hx] at h0
    simp only [smul_eq_mul] at h0
    change (4999/2500) * (u ⬝ᵥ u) ≤ m^2 + m at h
    nlinarith only [h, h0]
  refine ⟨bound, ?_⟩
  let d := Z / (m+1)
  have de : d * (m+1) = Z := div_mul_cancel₀ _ (by positivity)
  have da : d ≤ 708/1000 := by
    change Z / (m+1) ≤ _
    rw [div_le_iff₀ (by positivity)]
    by_contra! h
    have h2 := pow_lt_pow_left₀ h (by positivity) (show (2 : ℕ) ≠ 0 by decide)
    nlinarith only [bound, h2, hm0, sq_nonneg m]
  let t (i : α) := z i - d
  have ht (i : α) (hi : i ∈ s) : 0 ≤ t i := sub_nonneg.mpr (da.trans (hc i hi))
  have ts : ∑ i ∈ s, t i = d := by
    dsimp [t]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm]
    change Z - m*d = d
    linarith only [de]
  let Q := ∑ i ∈ s, z i^2
  have tq : ∑ i ∈ s, (t i)^2 = Q - 2*d*Z + m*d^2 := by
    simp only [t, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hm]
    rw [← sum_mul, ← mul_sum]
    change Q - 2*Z*d + m*d^2 = _
    ring
  let v := ∑ i ∈ s, t i • y i
  have xv : x ⬝ᵥ v = - Q + d*Z := by
    dsimp [v, Q, Z]
    rw [dotProduct_sum, ← sum_neg_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [dotProduct_smul, smul_eq_mul, hz i hi]
    dsimp [t]
    ring
  have h := weighted s y hu hp t ht
  rw [ts, tq] at h
  change (4999/2500) * (v ⬝ᵥ v) ≤ d^2 + (Q - 2*d*Z + m*d^2) at h
  have h0 := FCCKiss.norm_nonneg (x + (4999/2500 : ℝ) • v)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v x, xv, hx] at h0
  have de2 : Z^2 / (m+1) = d*Z := by
    dsimp [d]
    ring
  change Q ≤ 2500/4999 + Z^2 / (m+1)
  rw [de2]
  nlinarith only [h, h0, congrArg (fun r : ℝ => d*r) de]

private def freeB : Coeff :=
  ⟨8866655646192630910114913845248000000000,
   6416332768185778554190118063171174400000000,
   -3962711828218598875323957538263367680000000,
   -10165997645540642219263654358819426304000000,
   21741944356894533561510683005099247308800000,
   -8797358527048760306853721510187543247360000,
   -8949047902320620880931315416668085206208000,
   5826684535123864897604009460091649043537600,
   11653483535009838913750298585678774180306280,
   78252015982385945683485776324499249759⟩

set_option maxHeartbeats 1500000 in
private theorem free_ok : test 6 freeB = true := by decide +kernel

set_option maxHeartbeats 900000 in
lemma free_estimate (z : ℝ) (l : -(708/1000) ≤ z) (u : z ≤ 5001/10000) :
    f z ≤ 29/100000 := by
  let t := (10000*z+7080)/12081
  have h := test_sound _ _ free_ok t (by unfold t; linarith) (by unfold t; linarith)
  have he : eval freeB t = 17920000000000000000000000000000000000000000 * (29/100000-f z) := by
    unfold eval freeB t f
    push_cast
    ring
  rw [he] at h
  linarith only [h]

lemma cap_sum_aux (s : Finset α) (z : α → ℝ)
    (hl : ∀ i ∈ s, 708/1000 ≤ z i) (hu : ∀ i ∈ s, z i ≤ 1) (hm : s.card ≤ 3) :
    let Z := ∑ i ∈ s, z i
    let m : ℝ := s.card
    (4999/2500) * Z^2 ≤ m*(m+1) → ∑ i ∈ s, z i^2 ≤ 2500/4999 + Z^2/(m+1) →
    ∑ i ∈ s, f (-z i) ≤ 241/100 := by
  intro Z m hs hq
  have sm : ∑ i ∈ s, f (-z i) ≤ m*(241/100) := by
    calc
      _ ≤ ∑ _i ∈ s, (241/100 : ℝ) :=
        sum_le_sum fun i hi => cap_one _ (hl i hi) (hu i hi)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have line : ∑ i ∈ s, f (-z i) ≤ 9*Z - m*(637/100) := by
    calc
      _ ≤ ∑ i ∈ s, (9*z i - 637/100) :=
        sum_le_sum fun i hi => cap_line _ (hl i hi) (hu i hi)
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have quad : ∑ i ∈ s, f (-z i) ≤
      1612/100*(∑ i ∈ s, z i^2) - 1776/100*Z + m*(4494/1000) := by
    calc
      _ ≤ ∑ i ∈ s, (1612/100*z i^2 - 1776/100*z i + 4494/1000) :=
        sum_le_sum fun i hi => cap_quad _ (hl i hi) (hu i hi)
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        sum_const, nsmul_eq_mul]
  have lo : m*(708/1000) ≤ Z := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hl
  have cases : m ≤ 1 ∨ m = 2 ∨ m = 3 := by
    rcases (show s.card ≤ 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with h | h | h
    · exact .inl (by unfold m; exact_mod_cast h)
    · exact .inr (.inl (by unfold m; exact_mod_cast h))
    · exact .inr (.inr (by unfold m; exact_mod_cast h))
  rcases cases with h | h | h
  · linarith only [sm, h]
  · rw [h] at line hs hq quad
    by_cases h0 : Z ≤ 8/5
    · linarith only [line, h0]
    have h1 : Z ≤ 173224/100000 := by nlinarith only [hs]
    have prod := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h0)) (sub_nonneg.mpr h1)
    linarith only [prod, h1, h0, hq, quad]
  · rw [h] at hs hq quad lo
    have h1 : Z ≤ 245/100 := by nlinarith only [hs]
    have prod := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr h1)
    linarith only [prod, h1, lo, hq, quad]

lemma cap_sum (s : Finset α) (x : V) (hx : x ⬝ᵥ x = 1) (y : α → V)
    (hu : ∀ i ∈ s, y i ⬝ᵥ y i = 1)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ⬝ᵥ y j ≤ 5001/10000)
    (hc : ∀ i ∈ s, 708/1000 ≤ -(x ⬝ᵥ y i)) :
    ∑ i ∈ s, f (x ⬝ᵥ y i) ≤ 241/100 := by
  let z (i : α) := -(x ⬝ᵥ y i)
  have he (i : α) (_ : i ∈ s) : x ⬝ᵥ y i = - z i := (neg_neg _).symm
  have hz (i : α) (hi : i ∈ s) : z i ≤ 1 := by
    have h := FCCKiss.norm_nonneg (x + y i)
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (y i) x,
      hu i hi, hx] at h
    unfold z
    linarith only [h]
  obtain ⟨h0,h1⟩ := moments s x hx y hu hp z he hc _ rfl
  rw [sum_congr (s₂ := s) rfl (fun i hi => congrArg f (he i hi))]
  exact cap_sum_aux s z hc hz (cap_bound s x hx y hp hc) h0 h1

theorem row (s : Finset α) (y : α → V)
    (hu : ∀ i ∈ s, y i ⬝ᵥ y i = 1)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ⬝ᵥ y j ≤ 5001/10000)
    (i : α) (hi : i ∈ s) :
    ∑ j ∈ s, f (y i ⬝ᵥ y j) ≤ 1299617/100000 + s.card*(29/100000) := by
  classical
  let p (j : α) := 708/1000 ≤ -(y i ⬝ᵥ y j)
  let t := (s.erase i).filter p
  have ht (j : α) (hj : j ∈ t) : j ∈ s := mem_of_mem_erase (mem_filter.mp hj).1
  have main := cap_sum t (y i) (hu i hi) y (fun j hj => hu j (ht j hj))
    (fun j hj k hk => hp j (ht j hj) k (ht k hk))
    (fun _ hj => (mem_filter.mp hj).2)
  have rest : ∑ j ∈ s.erase i with ¬p j, f (y i ⬝ᵥ y j) ≤ s.card*(29/100000) := by
    refine le_trans (b := ∑ _j ∈ (s.erase i).filter (fun j => ¬p j), (29/100000:ℝ)) ?_ ?_
    · apply sum_le_sum
      intro j hj
      obtain ⟨hj,hn⟩ := mem_filter.mp hj
      obtain ⟨hji, hj⟩ := mem_erase.mp hj
      exact free_estimate _ (by unfold p at hn; linarith only [hn]) (hp i hi j hj hji.symm)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (erase_subset _ _)))) (by norm_num)
  rw [← add_sum_erase _ _ hi, hu i hi, f_one, ← sum_filter_add_sum_filter_not _ p]
  unfold t at main
  linarith only [main, rest]

theorem twelve {α : Type*} (s : Finset α) (x : α → V)
    (hu : ∀ i ∈ s, x i ⬝ᵥ x i = 1)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ⬝ᵥ x j ≤ 5001/10000) :
    s.card ≤ 12 := by
  have bound : (s.card : ℝ)^2 ≤ (s.card : ℝ) * (1299617/100000 + s.card*(29/100000)) := by
    refine (lower s x hu).trans ?_
    have h := sum_le_sum (row s x hu hp)
    rw [sum_const, nsmul_eq_mul] at h
    exact h
  by_contra! h
  have h13 : (13 : ℝ) ≤ s.card := by exact_mod_cast (show 13 ≤ s.card by omega)
  nlinarith only [bound, h13, sq_nonneg ((s.card : ℝ) - 13)]

end
end NearKiss

end

section

open Matrix Finset FCCKiss OMA.S_truncated_octahedron_clusters_most_contacts
namespace NearKiss
noncomputable section

lemma dot_eq_dist (x y : V) : sqDist x y = (x-y) ⬝ᵥ (x-y) := by
  simp only [sqDist,dotProduct,Pi.sub_apply,sq]

def unit (x : V) := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

lemma unit_self (x : V) (hl : 1 ≤ x ⬝ᵥ x) : unit x ⬝ᵥ unit x = 1 := by
  have hh : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr (by linarith)
  rw [unit,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  field_simp
  nlinarith only [Real.sq_sqrt (FCCKiss.norm_nonneg x)]

lemma unit_pair (x y : V) (hx : 1 ≤ x ⬝ᵥ x) (hX : x ⬝ᵥ x ≤ 5001/5000)
    (hy : 1 ≤ y ⬝ᵥ y) (hY : y ⬝ᵥ y ≤ 5001/5000) (h : 1 ≤ (x-y) ⬝ᵥ (x-y)) :
    unit x ⬝ᵥ unit y ≤ 5001/10000 := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x] at h
  have hxy : 2*(x ⬝ᵥ y) ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
    linarith only [h,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  let d := Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y)
  have h1 : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < Real.sqrt (y ⬝ᵥ y) := Real.sqrt_pos.mpr (by linarith)
  have hd : 0 < d := mul_pos h1 h2
  have he : d^2 = (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
    unfold d
    rw [mul_pow,Real.sq_sqrt (FCCKiss.norm_nonneg x),
      Real.sq_sqrt (FCCKiss.norm_nonneg y)]
  have hs : d ≤ 5001/5000 := by
    nlinarith only [he,hd,mul_le_mul hX hY (FCCKiss.norm_nonneg y) (by norm_num)]
  rw [unit,unit,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_inv]
  change d⁻¹*(x ⬝ᵥ y) ≤ _
  rw [inv_mul_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hs hd.le,he,hxy]

end
end NearKiss

end

section

open Matrix Finset OMA.S_truncated_octahedron_clusters_most_contacts
namespace NearKiss

/-- Count a thin closed shell of near contacts in the given unit packing. -/
theorem annulus (n : ℕ) (x : Fin n → Fin 3 → ℝ) (hp : Packing x) (i : Fin n) :
    (univ.filter fun j => 1 ≤ sqDist (x i) (x j) ∧ sqDist (x i) (x j) ≤ 5001/5000).card ≤ 12 := by
  let S := univ.filter fun j => 1 ≤ sqDist (x i) (x j) ∧ sqDist (x i) (x j) ≤ 5001/5000
  let y := fun j => x i-x j
  have hh (j) (hj : j ∈ S) : 1 ≤ y j ⬝ᵥ y j ∧ y j ⬝ᵥ y j ≤ 5001/5000 := by
    simpa only [dot_eq_dist,y] using (mem_filter.mp hj).2
  apply NearKiss.twelve S (fun j => unit (y j))
  · exact fun j hj => unit_self _ (hh j hj).1
  intro j hj k hk hjk
  apply unit_pair _ _ (hh j hj).1 (hh j hj).2 (hh k hk).1 (hh k hk).2
  rw [show y j-y k = x k-x j by dsimp [y]; abel,← dot_eq_dist]
  exact hp _ _ hjk.symm

end NearKiss

end

section

/-!
An octahedral graph made of unit contacts is intrinsically rigid in
dimension three. The three unknown diagonals give an orthogonal
basis. The difference of any two pair sums is perpendicular to all three.
No convexity or assumption on the diagonals apart from distinctness is needed.
-/

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells
abbrev V := Fin 3 → ℝ

lemma flip (u v : V) : sqDist u v = sqDist v u :=
  sum_congr rfl fun i _ => sub_sq_comm (u i) (v i)

lemma dist_dot (u v : V) : sqDist u v = (u-v) ⬝ᵥ (u-v) := by
  simp only [sqDist, dotProduct, Pi.sub_apply, sq]

lemma basis {a b c d : V} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0)
    (had : a ⬝ᵥ d = 0) (hbd : b ⬝ᵥ d = 0) (hcd : c ⬝ᵥ d = 0) : d = 0 := by
  by_contra hd
  let M := Matrix.of ![a,b,c]
  have hm : M *ᵥ d = 0 := by
    funext i
    fin_cases i <;> simp [M,mulVec,had,hbd,hcd]
  obtain ⟨x,hx,he⟩ := exists_vecMul_eq_zero_iff.mpr (exists_mulVec_eq_zero_iff.mp ⟨d,hd,hm⟩)
  rw [vecMul_eq_sum,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at he
  simp [M] at he
  change x 0 • a + (x 1 • b + x 2 • c) = 0 at he
  have hc' := congrArg (fun u : V => u ⬝ᵥ c) he
  simp only [add_dotProduct,smul_dotProduct,hac,hbc,smul_eq_mul,mul_zero,
    zero_add,zero_dotProduct] at hc'
  have h2 := (mul_eq_zero.mp hc').resolve_right (mt dotProduct_self_eq_zero.mp hc)
  rw [h2,zero_smul,add_zero] at he
  have hb' := congrArg (fun u : V => u ⬝ᵥ b) he
  simp only [add_dotProduct,smul_dotProduct,hab,smul_eq_mul,mul_zero,
    zero_add,zero_dotProduct] at hb'
  have h1 := (mul_eq_zero.mp hb').resolve_right (mt dotProduct_self_eq_zero.mp hb)
  rw [h1,zero_smul,add_zero] at he
  have h0 := (smul_eq_zero.mp he).resolve_right ha
  exact hx (by funext i; fin_cases i <;> simp [h0,h1,h2])

structure Quad (p q u w : V) : Prop where
  pu : sqDist p u = 1
  pw : sqDist p w = 1
  qu : sqDist q u = 1
  qw : sqDist q w = 1

variable {p q u w v t : V}

lemma Quad.symm (h : Quad p q u w) : Quad u w p q :=
  ⟨(flip _ _).trans h.pu,(flip _ _).trans h.qu,(flip _ _).trans h.pw,(flip _ _).trans h.qw⟩

lemma Quad.polar (h : Quad p q u w) : (p-q) ⬝ᵥ (p+q-(2:ℝ) • u) = 0 := by
  have h1 := h.pu
  have h2 := h.qu
  simp [sqDist,dotProduct,Fin.sum_univ_succ] at h1 h2 ⊢
  linarith only [h1,h2]

lemma Quad.cross (h : Quad p q u w) :
    (p-q) ⬝ᵥ (u-w) = 0 ∧ (p-q) ⬝ᵥ (p+q-(u+w)) = 0 := by
  have h1 := h.polar
  have h2 := (show Quad p q w u from ⟨h.pw,h.pu,h.qw,h.qu⟩).polar
  simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

theorem midpoint (hp : p ≠ q) (hu : u ≠ w) (hv : v ≠ t)
    (h : Quad p q u w) (g : Quad p q v t) (f : Quad u w v t) : p+q = u+w := by
  apply sub_eq_zero.mp
  apply basis (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)
    h.cross.1 g.cross.1 f.cross.1 h.cross.2
  · rw [← neg_sub (u+w) (p+q),dotProduct_neg,h.symm.cross.2,neg_zero]
  · have h1 := g.symm.cross.2
    have h2 := f.symm.cross.2
    simp only [dotProduct_sub] at h1 h2 ⊢
    linarith only [h1,h2]

lemma Quad.sum (h : Quad p q u w) (he : p+q = u+w) : sqDist p q + sqDist u w = 4 := by
  have hw : w = p+q-u := by rw [he]; abel
  have h1 := h.pu
  have h2 := h.qu
  rw [hw]
  simp [sqDist,Fin.sum_univ_succ] at h1 h2 ⊢
  linarith only [h1,h2]

theorem diagonals (hp : p ≠ q) (hu : u ≠ w) (hv : v ≠ t)
    (h : Quad p q u w) (g : Quad p q v t) (f : Quad u w v t) :
    p+q = u+w ∧ p+q = v+t ∧ sqDist p q = 2 ∧ sqDist u w = 2 ∧ sqDist v t = 2 := by
  have he := midpoint hp hu hv h g f
  have he' := midpoint hp hv hu g h f.symm
  have h1 := h.sum he
  have h2 := g.sum he'
  have h3 := f.sum (he.symm.trans he')
  exact ⟨he,he',by linarith,by linarith,by linarith⟩

end Cells

end

section

/-! Explicit coordinates for carrying one ordered regular tetrahedron
to another. The axes have squared lengths one, three and six. -/
open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

noncomputable section

structure Axes where
  e : V
  f : V
  g : V
  ee : e ⬝ᵥ e = 1
  ff : f ⬝ᵥ f = 3
  gg : g ⬝ᵥ g = 6
  ef : e ⬝ᵥ f = 0
  eg : e ⬝ᵥ g = 0
  fg : f ⬝ᵥ g = 0

def rot (A B : Axes) (v : V) : V :=
  (A.e ⬝ᵥ v) • B.e + ((A.f ⬝ᵥ v)/3) • B.f + ((A.g ⬝ᵥ v)/6) • B.g

lemma Axes.ext' (A : Axes) {v w : V} (he : A.e ⬝ᵥ v = A.e ⬝ᵥ w)
    (hf : A.f ⬝ᵥ v = A.f ⬝ᵥ w) (hg : A.g ⬝ᵥ v = A.g ⬝ᵥ w) : v = w := by
  apply sub_eq_zero.mp
  apply basis (a:=A.e) (b:=A.f) (c:=A.g) _ _ _ A.ef A.eg A.fg
  · rw [dotProduct_sub,he,sub_self]
  · rw [dotProduct_sub,hf,sub_self]
  · rw [dotProduct_sub,hg,sub_self]
  · intro h; have := A.ee; rw [h,zero_dotProduct] at this; norm_num at this
  · intro h; have := A.ff; rw [h,zero_dotProduct] at this; norm_num at this
  · intro h; have := A.gg; rw [h,zero_dotProduct] at this; norm_num at this

lemma components (A B : Axes) (v : V) :
    B.e ⬝ᵥ rot A B v = A.e ⬝ᵥ v ∧ B.f ⬝ᵥ rot A B v = A.f ⬝ᵥ v ∧
    B.g ⬝ᵥ rot A B v = A.g ⬝ᵥ v := by
  simp [rot,dotProduct_add,dotProduct_smul,B.ee,B.ff,B.gg,B.ef,B.eg,B.fg,
    dotProduct_comm B.f B.e,dotProduct_comm B.g B.e,dotProduct_comm B.g B.f]
  <;> constructor <;> ring

lemma reconstruction (A : Axes) (v : V) : rot A A v = v :=
  A.ext' (components A A v).1 (components A A v).2.1 (components A A v).2.2

lemma rot_sub (A B : Axes) (v w : V) : rot A B (v-w) = rot A B v - rot A B w := by
  simp only [rot,dotProduct_sub,sub_div,sub_smul]
  abel

lemma rot_inner (A B : Axes) (v w : V) : rot A B v ⬝ᵥ rot A B w = v ⬝ᵥ w := by
  have H := components A B w
  calc
    _ = rot A A v ⬝ᵥ w := by
      conv_lhs => lhs; unfold rot
      conv_rhs => lhs; unfold rot
      simp only [add_dotProduct,smul_dotProduct,H.1,H.2.1,H.2.2]
    _ = _ := by rw [reconstruction]

lemma rot_inv (A B : Axes) (v : V) : rot B A (rot A B v) = v := by
  have H := components A B v
  have G := components B A (rot A B v)
  exact A.ext' (G.1.trans H.1) (G.2.1.trans H.2.1) (G.2.2.trans H.2.2)

structure Motion where
  A : Axes
  B : Axes
  x : V
  y : V

def Motion.map (T : Motion) (z : V) : V := T.y + rot T.A T.B (z-T.x)

lemma Motion.diff (T : Motion) (z w : V) : T.map z - T.map w = rot T.A T.B (z-w) := by
  unfold map
  rw [add_sub_add_left_eq_sub,← rot_sub,sub_sub_sub_cancel_right]

lemma Motion.dist (T : Motion) (z w : V) : sqDist (T.map z) (T.map w) = sqDist z w := by
  rw [dist_dot,T.diff,rot_inner,dist_dot]

lemma Motion.project (T : Motion) (u z w : V) :
    rot T.A T.B u ⬝ᵥ (T.map z-T.map w) = u ⬝ᵥ (z-w) := by rw [T.diff,rot_inner]

lemma Motion.bijective (T : Motion) : Function.Bijective T.map := by
  let R : Motion := ⟨T.B,T.A,T.y,T.x⟩
  have hi (z : V) : R.map (T.map z) = z := by simp [R,map,rot_inv]
  have hj (z : V) : T.map (R.map z) = z := by simp [R,map,rot_inv]
  exact ⟨Function.LeftInverse.injective hi,fun z => ⟨R.map z,hj z⟩⟩

end
end Cells

end

section

/-! A common formula for real and virtual apices above an equilateral face. -/
open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

noncomputable section

structure Tri (a b c : V) : Prop where
  ab : sqDist a b = 1
  ac : sqDist a c = 1
  bc : sqDist b c = 1

structure Tet (a b c d : V) : Prop extends Tri a b c where
  ad : sqDist a d = 1
  bd : sqDist b d = 1
  cd : sqDist c d = 1

variable {a b c d w : V}

def e (a b : V) := a-b
def f (a b c : V) := a+b-(2:ℝ) • c
def g (a b c d : V) := a+b+c-(3:ℝ) • d
def m (a b c : V) := (1/3:ℝ) • (a+b+c)

set_option maxHeartbeats 800000 in
lemma Tet.gram (t : Tet a b c d) :
    e a b ⬝ᵥ e a b = 1 ∧ f a b c ⬝ᵥ f a b c = 3 ∧ g a b c d ⬝ᵥ g a b c d = 6 ∧
    e a b ⬝ᵥ f a b c = 0 ∧ e a b ⬝ᵥ g a b c d = 0 ∧ f a b c ⬝ᵥ g a b c d = 0 := by
  rcases t with ⟨⟨ab,ac,bc⟩,ad,bd,cd⟩
  simp [e,f,g,dotProduct,sqDist,Fin.sum_univ_succ] at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

def Tet.axes (t : Tet a b c d) : Axes :=
  ⟨e a b,f a b c,g a b c d,t.gram.1,t.gram.2.1,t.gram.2.2.1,
    t.gram.2.2.2.1,t.gram.2.2.2.2.1,t.gram.2.2.2.2.2⟩

lemma one_line (t : Tet a b c d) (s : Tet a b c w) :
    g a b c w = g a b c d ∨ g a b c w = -g a b c d := by
  let A := t.axes
  let v := g a b c w
  let r := (A.g ⬝ᵥ v)/6
  have he : A.e ⬝ᵥ v = 0 := s.axes.eg
  have hf : A.f ⬝ᵥ v = 0 := s.axes.fg
  have hv : v ⬝ᵥ v = 6 := s.axes.gg
  have hs : v = r • A.g := by
    have := reconstruction A v
    simpa [rot,he,hf,r] using this.symm
  have hr : r^2 = 1 := by
    rw [hs,smul_dotProduct,dotProduct_smul,A.gg,smul_eq_mul,smul_eq_mul] at hv
    linarith
  change v = A.g ∨ v = -A.g
  rcases sq_eq_one_iff.mp hr with h|h
  · left; simp [hs,h]
  · right; simp [hs,h]

theorem apex_pair (t : Tet a b c d) (s : Tet a b c w) :
    w = d ∨ w = (2:ℝ) • m a b c - d := by
  rcases one_line t s with h|h
  · left
    funext i
    have H := congrFun h i
    simp [g] at H
    linarith
  · right
    funext i
    have H := congrFun h i
    simp [g,m] at H ⊢
    linarith

lemma Tri.radius (h : Tri a b c) : sqDist a (m a b c) = 1/3 := by
  rcases h with ⟨ab,ac,bc⟩
  simp [sqDist,m,Fin.sum_univ_succ] at *
  linarith

lemma Tri.cycle (h : Tri a b c) : Tri b c a :=
  ⟨h.bc,(flip _ _).trans h.ab,(flip _ _).trans h.ac⟩

lemma m_cycle (a b c : V) : m b c a = m a b c := by unfold m; rw [add_comm (b+c),add_assoc]

lemma oct_vertex {p : V} (h : Tri a b c) (hp : sqDist a p = 2)
    (hb : sqDist b p = 1) (hc : sqDist c p = 1) :
    sqDist a (a+p-m a b c) = 1 := by
  rcases h with ⟨ab,ac,bc⟩
  simp [sqDist,m,Fin.sum_univ_succ] at *
  linarith

lemma oct_face {p q r : V} (h : Quad a p b q) (j : Quad a p c r) (k : Quad b q c r)
    (ha : a ≠ p) (hb : b ≠ q) (hc : c ≠ r) :
    Tet a b c (a+p-m a b c) ∧ a+p = b+q ∧ a+p = c+r := by
  obtain ⟨u,v,ap,bq,cr⟩ := diagonals ha hb hc h j k
  have t : Tri a b c := ⟨h.pu,j.pu,k.pu⟩
  refine ⟨⟨t,oct_vertex t ap h.symm.pw j.symm.pw,?_,?_⟩,u,v⟩
  · rw [u,← m_cycle a b c]
    exact oct_vertex t.cycle bq k.symm.pw h.pw
  · rw [v,← m_cycle a b c,← m_cycle b c a]
    exact oct_vertex t.cycle.cycle cr j.pw k.pw

end
end Cells

end

section

/-! Any two ordered tetrahedra are related by a Euclidean motion. -/
open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

noncomputable section

lemma rot_e (A B : Axes) : rot A B A.e = B.e := by
  simp [rot,A.ee,dotProduct_comm A.f A.e,dotProduct_comm A.g A.e,A.ef,A.eg]

lemma rot_f (A B : Axes) : rot A B A.f = B.f := by
  simp [rot,A.ff,dotProduct_comm A.g A.f,A.ef,A.fg]

lemma rot_g (A B : Axes) : rot A B A.g = B.g := by
  simp [rot,A.gg,A.eg,A.fg]

lemma rot_add (A B : Axes) (v w : V) : rot A B (v+w) = rot A B v + rot A B w := by
  simp only [rot,dotProduct_add,add_div,add_smul]
  abel

lemma rot_smul (A B : Axes) (r : ℝ) (v : V) : rot A B (r • v) = r • rot A B v := by
  simp only [rot,dotProduct_smul,smul_eq_mul,mul_div_assoc,smul_add,smul_smul]

lemma Motion.centroid (T : Motion) (a b c : V) :
    T.map (m a b c) = m (T.map a) (T.map b) (T.map c) := by
  simp only [m,map,rot_sub,rot_smul,rot_add]
  module

lemma Motion.parallelogram (T : Motion) (a b c : V) :
    T.map (a+b-c) = T.map a + T.map b - T.map c := by
  simp only [map,rot_sub,rot_add]
  abel

lemma Motion.reflection (T : Motion) (a d : V) :
    T.map ((2:ℝ) • a - d) = (2:ℝ) • T.map a - T.map d := by
  rw [two_smul,two_smul,T.parallelogram]

lemma Motion.triangle (T : Motion) (a b c : V) :
    rot T.A T.B (f a b c) = f (T.map a) (T.map b) (T.map c) := by
  simp only [map,f,rot_sub,rot_add,rot_smul]
  module

lemma Motion.tetrahedron (T : Motion) (a b c d : V) :
    rot T.A T.B (g a b c d) = g (T.map a) (T.map b) (T.map c) (T.map d) := by
  simp only [map,g,rot_sub,rot_add,rot_smul]
  module

theorem align {a b c d p q r s : V} (t : Tet a b c d) (u : Tet p q r s) :
    ∃ T : Motion, T.map a = p ∧ T.map b = q ∧ T.map c = r ∧ T.map d = s := by
  let T : Motion := ⟨t.axes,u.axes,a,p⟩
  have ha : T.map a = p := by simp [Motion.map,T,rot]
  have hb : T.map b = q := by
    have hh : rot T.A T.B (a-b) = p-q := rot_e T.A T.B
    rw [← T.diff,ha] at hh
    exact sub_right_inj.mp hh
  have hc : T.map c = r := by
    have hh : rot T.A T.B (f a b c) = f p q r := rot_f T.A T.B
    rw [T.triangle,ha,hb] at hh
    funext i
    have hi := congrFun hh i
    simp [f] at hi
    linarith
  refine ⟨T,ha,hb,hc,?_⟩
  have hh : rot T.A T.B (g a b c d) = g p q r s := rot_g T.A T.B
  rw [T.tetrahedron,ha,hb,hc] at hh
  funext i
  have hi := congrFun hh i
  simp [g] at hi
  linarith

end
end Cells

end

section

/-!
Glue a tetrahedron or an octahedron to a labelled triangle. The
auxiliary tetrahedral apex of an octahedron is a geometric point,
and need not be a site of the packing.
-/
open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

noncomputable section

inductive Cap (ι : Type)
  | tet (p : ι)
  | oct (p q r : ι)

variable {ι : Type} {x y : ι → V} {a b c p q r : ι} {K L : Cap ι}

def Separated (x : ι → V) := ∀ i j, i ≠ j → 1 ≤ sqDist (x i) (x j)

def Sends (x y : ι → V) :=
  ∀ i j, sqDist (x i) (x j) = 1 → sqDist (y i) (y j) = 1

def Cell (x : ι → V) (a b c : ι) : Cap ι → Prop
  | .tet p => Tet (x a) (x b) (x c) (x p)
  | .oct p q r => a ≠ p ∧ b ≠ q ∧ c ≠ r ∧ Quad (x a) (x p) (x b) (x q) ∧
      Quad (x a) (x p) (x c) (x r) ∧ Quad (x b) (x q) (x c) (x r)

def apex (x : ι → V) (a b c : ι) : Cap ι → V
  | .tet p => x p
  | .oct p _ _ => x a+x p-m (x a) (x b) (x c)

def On (F : ι → Prop) : Cap ι → Prop
  | .tet p => F p
  | .oct p q r => F p ∧ F q ∧ F r

lemma Separated.inj (h : Separated x) : Function.Injective x := by
  intro i j e
  by_contra hn
  have hh := h i j hn
  norm_num [e,sqDist] at hh

lemma Sends.quad (h : Sends x y) (u : Quad (x a) (x p) (x b) (x q)) :
    Quad (y a) (y p) (y b) (y q) :=
  ⟨h _ _ u.pu,h _ _ u.pw,h _ _ u.qu,h _ _ u.qw⟩

lemma Cell.send (h : Cell x a b c K) (u : Sends x y) : Cell y a b c K := by
  cases K with
  | tet p =>
    change Tet _ _ _ _ at h ⊢
    exact ⟨⟨u _ _ h.ab,u _ _ h.ac,u _ _ h.bc⟩,u _ _ h.ad,u _ _ h.bd,u _ _ h.cd⟩
  | oct p q r =>
    simp only [Cell] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1,u.quad h.2.2.2.1,u.quad h.2.2.2.2.1,u.quad h.2.2.2.2.2⟩

lemma oct_info (h : Separated x) (t : Cell x a b c (.oct p q r)) :
    Tet (x a) (x b) (x c) (apex x a b c (.oct p q r)) ∧
      x a+x p = x b+x q ∧ x a+x p = x c+x r := by
  rcases t with ⟨a',b',c',u,v,w⟩
  exact oct_face u v w (h.inj.ne a') (h.inj.ne b') (h.inj.ne c')

lemma Cell.face (t : Cell x a b c K) (h : Separated x) :
    Tet (x a) (x b) (x c) (apex x a b c K) := by
  cases K with
  | tet p => exact t
  | oct p q r => exact (oct_info h t).1

lemma no_mix (h : Separated x) {d : ι} (t : Cell x a b c (.tet d))
    (_u : Cell x a b c (.oct p q r)) :
    apex x a b c (.tet d) ≠ apex x a b c (.oct p q r) := by
  intro he
  change x d = x a + x p - m (x a) (x b) (x c) at he
  have hd : sqDist (x d) (x p) = 1/3 := by
    have hm := (t.face h).toTri.radius
    rw [he,dist_dot,show x a+x p-m (x a) (x b) (x c)-x p = x a-m (x a) (x b) (x c) by abel,
      ← dist_dot,hm]
  by_cases hh : d = p
  · simp [hh,sqDist] at hd

  · linarith only [hd,h d p hh]

theorem different (h : Separated x) (t : Cell x a b c K) (u : Cell x a b c L)
    (hne : K ≠ L) : apex x a b c K ≠ apex x a b c L := by
  cases K with
  | tet p =>
    cases L with
    | tet q => exact fun he => hne (congrArg Cap.tet (h.inj he))
    | oct i j k => exact no_mix h t u
  | oct p q r =>
    cases L with
    | tet i => exact (no_mix h u t).symm
    | oct i j k =>
      intro he
      simp only [apex,sub_left_inj,add_right_inj] at he
      have hh := (oct_info h t).2
      have gg := (oct_info h u).2
      have e : x a+x p = x a+x i := by rw [he]
      have hq := h.inj (add_left_cancel (hh.1.symm.trans (e.trans gg.1)))
      have hr := h.inj (add_left_cancel (hh.2.symm.trans (e.trans gg.2)))
      exact hne (by rw [h.inj he,hq,hr])

theorem opposed (h : Separated x) (t : Cell x a b c K) (u : Cell x a b c L)
    (hne : K ≠ L) :
    apex x a b c L = (2:ℝ) • m (x a) (x b) (x c) - apex x a b c K :=
  (apex_pair (t.face h) (u.face h)).resolve_left (different h t u hne).symm

end
end Cells

end

section

/-! Four elementary harmonics bound a separated circle and determine
all pairwise inner products when the six-point bound is attained. -/
open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section

open scoped ComplexConjugate

def P (t : ℝ) := (2*t-1)*(t+1)*(2*t+1)^2

lemma expansion (z : ℂ) (h : z.re^2+z.im^2=1) :
    P z.re = 3 + 6*z.re + 5*(z^2).re + 3*(z^3).re + (z^4).re := by
  simp only [P,pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im] at *
  linear_combination (7*z.re^2 + 9*z.re + 4 - z.im^2) * h

lemma moment {ι : Type} (s : Finset ι) (z : ι → ℂ) (k : ℕ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ((z i * conj (z j))^k).re := by
  have hh : ∑ i ∈ s, ∑ j ∈ s, ((z i * conj (z j))^k).re =
      ((∑ i ∈ s, (z i)^k) * conj (∑ j ∈ s, (z j)^k)).re := by
    rw [map_sum,sum_mul,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_sum,Complex.re_sum,mul_pow,map_pow]
  rw [hh,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg (∑ i ∈ s, (z i)^k).re,sq_nonneg (∑ i ∈ s, (z i)^k).im]

lemma lower {ι : Type} (s : Finset ι) (z : ι → ℂ) (h : ∀ i ∈ s, (z i).re^2+(z i).im^2=1) :
    3*(s.card:ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, P (z i * conj (z j)).re := by
  have hh (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      (z i * conj (z j)).re^2 + (z i * conj (z j)).im^2 = 1 := by
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination ((z j).re^2+(z j).im^2) * h i hi + h j hj
  apply le_trans _ (le_of_eq (sum_congr rfl fun i hi =>
    sum_congr rfl fun j hj => (expansion _ (hh i hi j hj)).symm))
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have h1 := moment s z 1
  simp only [pow_one] at h1
  linarith only [h1,moment s z 2,moment s z 3,moment s z 4]

lemma nonpos {t : ℝ} (ha : -1 ≤ t) (hb : t ≤ 1/2) : P t ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)) (sq_nonneg _)

lemma equality {t : ℝ} (h : P t = 0) : t = -1 ∨ t = -1/2 ∨ t = 1/2 := by
  simp only [P,mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] at h
  rcases h with (h|h)|h
  · right;right;linarith
  · left;linarith
  · right;left;linarith

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section

open scoped ComplexConjugate

lemma nn (a : V) : 0 ≤ a ⬝ᵥ a := sum_nonneg fun i _ => mul_self_nonneg (a i)

variable {u v w : V} {ι : Type}

lemma polar (a b : V) : sqDist a b = a ⬝ᵥ a + b ⬝ᵥ b - 2*(a ⬝ᵥ b) := by
  rw [dist_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm b a]
  ring

lemma coordinates (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (hw : u ⬝ᵥ w = 0) :
    w = (v ⬝ᵥ w) • v + ((u ⨯₃ v) ⬝ᵥ w) • (u ⨯₃ v) := by
  have hc : u ⨯₃ v ⬝ᵥ u ⨯₃ v = 1 := by rw [cross_dot_cross,hu,hv,huv]; ring
  apply sub_eq_zero.mp
  apply basis (a:=u) (b:=v) (c:=u ⨯₃ v) _ _ _ huv (dot_self_cross _ _) (dot_cross_self _ _)
  · simp [dotProduct_sub,dotProduct_add,dotProduct_smul,hw,huv]
  · simp [dotProduct_sub,dotProduct_add,dotProduct_smul,hv]
  · simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,hc,dotProduct_comm (u ⨯₃ v) v,
      dot_cross_self,smul_eq_mul,mul_zero,zero_add,mul_one,sub_self]
  · intro h; rw [h,zero_dotProduct] at hu; norm_num at hu
  · intro h; rw [h,zero_dotProduct] at hv; norm_num at hv
  · intro h; rw [h,zero_dotProduct] at hc; norm_num at hc

lemma estimate (s : Finset ι) (x : ι → V) (hu : u ⬝ᵥ u = 1)
    (h : ∀ i ∈ s, x i ⬝ᵥ x i = 1) (hp : ∀ i ∈ s, u ⬝ᵥ x i = 0) :
    3*(s.card:ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, P (x i ⬝ᵥ x j) := by
  rcases s.eq_empty_or_nonempty with he|⟨k,hk⟩
  · simp [he]
  let z : ι → ℂ := fun i => ⟨x k ⬝ᵥ x i,(u ⨯₃ x k) ⬝ᵥ x i⟩
  have hd (i : ι) (hi : i ∈ s) (j : ι) :
      (z i * conj (z j)).re = x i ⬝ᵥ x j := by
    conv_rhs => lhs; rw [coordinates hu (h k hk) (hp k hk) (hp i hi)]
    simp [z,Complex.mul_re,add_dotProduct,smul_dotProduct]
  have hz (i : ι) (hi : i ∈ s) : (z i).re^2+(z i).im^2=1 := by
    have := (hd i hi i).trans (h i hi)
    simpa [Complex.mul_re,sq] using this
  exact (lower s z hz).trans_eq (sum_congr rfl fun i hi =>
    sum_congr rfl fun j _ => congrArg P (hd i hi j))

lemma sharp (s : Finset ι) (x : ι → V) (hu : u ⬝ᵥ u = 1)
    (h : ∀ i ∈ s, x i ⬝ᵥ x i = 1) (hp : ∀ i ∈ s, u ⬝ᵥ x i = 0)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ⬝ᵥ x j ≤ 1/2) :
    s.card ≤ 6 ∧ (s.card = 6 → ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      x i ⬝ᵥ x j = -1 ∨ x i ⬝ᵥ x j = -1/2 ∨ x i ⬝ᵥ x j = 1/2) := by
  classical
  have lo := estimate s x hu h hp
  let G := fun (i j : ι) => if j = i then (18:ℝ) else 0
  have le (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : P (x i ⬝ᵥ x j) ≤ G i j := by
    by_cases he : j = i
    · subst j; norm_num [G,h i hi,P]
    rw [show G i j = 0 from if_neg he]
    have hn := nn (x i+x j)
    rw [add_dotProduct,dotProduct_add,dotProduct_add,h i hi,h j hj,dotProduct_comm (x j) (x i)] at hn
    exact nonpos (by linarith) (hs i hi j hj (Ne.symm he))
  have gs : ∑ i ∈ s, ∑ j ∈ s, G i j = (s.card:ℝ)*18 := by
    calc
      _ = ∑ _ ∈ s, (18:ℝ) := sum_congr rfl fun i hi => by simp [G,hi]
      _ = _ := by simp
  have total := sum_le_sum fun i hi => sum_le_sum (le i hi)
  constructor
  · rw [gs] at total
    by_contra! h7
    have hn : (7:ℝ) ≤ s.card := by exact_mod_cast (show 7 ≤ s.card by omega)
    nlinarith
  · intro hc i hi j hj he
    have eq : ∑ i ∈ s, ∑ j ∈ s, P (x i ⬝ᵥ x j) = ∑ i ∈ s, ∑ j ∈ s, G i j := by
      apply le_antisymm total
      rw [gs,hc]
      rw [hc] at lo
      norm_num at lo ⊢
      linarith only [lo]
    have ei := (sum_eq_sum_iff_of_le (fun i hi => sum_le_sum (le i hi))).mp eq i hi
    have ej := (sum_eq_sum_iff_of_le (le i hi)).mp ei j hj
    exact equality (ej.trans (if_neg (Ne.symm he)))

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section

variable {u v w : V} {s : Finset V}

structure Six (u : V) (s : Finset V) : Prop where
  unit : u ⬝ᵥ u = 1
  norm : ∀ a ∈ s, a ⬝ᵥ a = 1
  flat : ∀ a ∈ s, u ⬝ᵥ a = 0
  sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a ⬝ᵥ b ≤ 1/2
  size : s.card = 6

lemma Six.quant (h : Six u s) (h1 : v ∈ s) (h2 : w ∈ s) :
    ∃ k : ℤ, 2 * (v ⬝ᵥ w) = k := by
  by_cases e : v = w
  · subst w; exact ⟨2,by rw [h.norm _ h1]; norm_num⟩
  have H := (sharp s id h.unit h.norm h.flat h.sep).2 h.size v h1 w h2 e
  change v ⬝ᵥ w = -1 ∨ v ⬝ᵥ w = -1/2 ∨ v ⬝ᵥ w = 1/2 at H
  rcases H with H|H|H
  · exact ⟨-2,by rw [H]; norm_num⟩
  · exact ⟨-1,by rw [H]; norm_num⟩
  · exact ⟨1,by rw [H]; norm_num⟩

lemma eq_unit (ha : v ⬝ᵥ v = 1) (hb : w ⬝ᵥ w = 1) (h : 1 ≤ v ⬝ᵥ w) : v = w := by
  have hn := nn (v-w)
  have he := polar v w
  rw [dist_dot,ha,hb] at he
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by linarith))

lemma Six.diff (h : Six u s) (h1 : v ∈ s) (h2 : w ∈ s) (hn : sqDist v w = 1) :
    v-w ∈ s := by
  classical
  by_contra hne
  have nz : (v-w) ⬝ᵥ (v-w) = 1 := (dist_dot _ _).symm.trans hn
  have bound (p : V) (hp : p ∈ s) : p ⬝ᵥ (v-w) ≤ 1/2 := by
    obtain ⟨j,hj⟩ := h.quant hp h1
    obtain ⟨k,hk⟩ := h.quant hp h2
    have hh : 2*(p ⬝ᵥ (v-w)) = ((j-k : ℤ) : ℝ) := by
      rw [dotProduct_sub,Int.cast_sub,hj.symm,hk.symm]
      ring
    by_contra! h'
    have hlt : (1:ℝ) < ((j-k : ℤ):ℝ) := by linarith
    have hi : 1 < j-k := by exact_mod_cast hlt
    have hr : (2:ℝ) ≤ ((j-k : ℤ):ℝ) := by exact_mod_cast (show 2 ≤ j-k by omega)
    have he := eq_unit (h.norm p hp) nz (by linarith only [hr,hh])
    exact hne (he ▸ hp)
  have hh : (insert (v-w) s).card ≤ 6 := by
    refine (sharp _ id h.unit ?_ ?_ ?_).1
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact nz
      · exact h.norm _ ha
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · change u ⬝ᵥ (v-w) = 0
        rw [dotProduct_sub,h.flat v h1,h.flat w h2,sub_self]
      · exact h.flat _ ha
    · intro a ha b hb hab
      change a ⬝ᵥ b ≤ 1/2
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact (hab rfl).elim
      · rw [dotProduct_comm]; exact bound b hb
      · exact bound a ha
      · exact h.sep _ ha _ hb hab
  rw [card_insert_of_notMem hne,h.size] at hh
  omega

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section

variable {u a b c d : V} {s : Finset V}

def H : ℝ := Real.sqrt (2/3)
lemma HH : H^2 = 2/3 := Real.sq_sqrt (by norm_num)
lemma pos : 0 < H := Real.sqrt_pos.mpr (by norm_num)
lemma nz : H ≠ 0 := pos.ne'

structure High (u a : V) : Prop where
  norm : a ⬝ᵥ a = 1
  ht : u ⬝ᵥ a = H

structure Three (u a b c : V) : Prop where
  unit : u ⬝ᵥ u = 1
  ha : High u a
  hb : High u b
  hc : High u c
  ab : a ⬝ᵥ b = 1/2
  ac : a ⬝ᵥ c = 1/2
  bc : b ⬝ᵥ c = 1/2
  total : a+b+c = (3*H) • u

lemma triangle (hu : u ⬝ᵥ u = 1) (ha : High u a) (hb : High u b) (hc : High u c)
    (ab : a ⬝ᵥ b ≤ 1/2) (ac : a ⬝ᵥ c ≤ 1/2) (bc : b ⬝ᵥ c ≤ 1/2) :
    Three u a b c := by
  let v := a+b+c-(3*H) • u
  have he : v ⬝ᵥ v = 2 * (a ⬝ᵥ b + a ⬝ᵥ c + b ⬝ᵥ c) - 3 := by
    simp only [v,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,ha.norm,hb.norm,hc.norm,hu,
      dotProduct_comm a u,dotProduct_comm b u,dotProduct_comm c u,ha.ht,hb.ht,hc.ht,
      dotProduct_comm b a,dotProduct_comm c a,dotProduct_comm c b]
    linear_combination -9*HH
  have hn := nn v
  have hh : v ⬝ᵥ v = 0 := by linarith
  exact ⟨hu,ha,hb,hc,by linarith,by linarith,by linarith,sub_eq_zero.mp (dotProduct_self_eq_zero.mp hh)⟩

lemma Three.cycle (t : Three u a b c) : Three u b c a :=
  ⟨t.unit,t.hb,t.hc,t.ha,t.bc,(dotProduct_comm b a).trans t.ab,
    (dotProduct_comm c a).trans t.ac,by rw [add_comm (b+c),← add_assoc,t.total]⟩

lemma Three.flip (t : Three u a b c) : Three u a c b :=
  ⟨t.unit,t.ha,t.hc,t.hb,t.ac,t.ab,(dotProduct_comm c b).trans t.bc,by rw [add_right_comm,t.total]⟩

lemma Three.dist (t : Three u a b c) : sqDist a b = 1 := by
  rw [polar,t.ha.norm,t.hb.norm,t.ab]
  norm_num

lemma Three.covers (t : Three u a b c) (hd : High u d) :
    ¬ (a ⬝ᵥ d ≤ 1/2 ∧ b ⬝ᵥ d ≤ 1/2 ∧ c ⬝ᵥ d ≤ 1/2) := by
  intro h
  have he := congrArg (fun z : V => z ⬝ᵥ d) t.total
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hd.ht] at he
  linarith only [he,h.1,h.2.1,h.2.2,HH]

lemma at_most_three (hu : u ⬝ᵥ u = 1) (hs : ∀ a ∈ s, High u a)
    (hp : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a ⬝ᵥ b ≤ 1/2) : s.card ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < s.card by omega)
  have he : 2 < (s.erase d).card := by rw [card_erase_of_mem hd]; omega
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp he
  obtain ⟨ad,ha'⟩ := mem_erase.mp ha
  obtain ⟨bd,hb'⟩ := mem_erase.mp hb
  obtain ⟨cd,hc'⟩ := mem_erase.mp hc
  have t := triangle hu (hs _ ha') (hs _ hb') (hs _ hc') (hp a ha' b hb' ab)
    (hp a ha' c hc' ac) (hp b hb' c hc' bc)
  exact t.covers (hs d hd) ⟨hp _ ha' _ hd ad,hp _ hb' _ hd bd,hp _ hc' _ hd cd⟩

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section

variable {u a b c d : V} {s : Finset V}

lemma Three.equator (t : Three u a b c) (hd : d ⬝ᵥ d = 1) (hf : u ⬝ᵥ d = 0)
    (ha : a ⬝ᵥ d = 1/2) : d = a-b ∨ d = a-c := by
  let v := d-(a-b)
  let w := d-(a-c)
  have he := congrArg (fun z : V => z ⬝ᵥ d) t.total
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hf,mul_zero] at he
  have huv : u ⬝ᵥ v = 0 := by simp [v,dotProduct_sub,hf,t.ha.ht,t.hb.ht]
  have huw : u ⬝ᵥ w = 0 := by simp [w,dotProduct_sub,hf,t.ha.ht,t.hc.ht]
  have hvw : v ⬝ᵥ w = 0 := by
    simp only [v,w,sub_dotProduct,dotProduct_sub,hd,dotProduct_comm d a,
      dotProduct_comm d c,dotProduct_comm b a,t.ha.norm,t.ab,t.ac,t.bc,ha]
    linarith only [he,ha]
  by_contra! h
  have hn : u ≠ 0 := by intro hh; have := t.unit; rw [hh,zero_dotProduct] at this; norm_num at this
  have ht := basis hn (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2) huv huw hvw (d:=a-H • u)
    (by rw [dotProduct_sub,dotProduct_smul,t.ha.ht,t.unit,smul_eq_mul,mul_one,sub_self])
    (by rw [dotProduct_sub,dotProduct_smul,dotProduct_comm v u,huv,smul_zero,sub_zero]
        simp only [sub_dotProduct,dotProduct_comm d a,dotProduct_comm b a,ha,t.ab,t.ha.norm]
        norm_num)
    (by rw [dotProduct_sub,dotProduct_smul,dotProduct_comm w u,huw,smul_zero,sub_zero]
        simp only [sub_dotProduct,dotProduct_comm d a,dotProduct_comm c a,ha,t.ac,t.ha.norm]
        norm_num)
  have hm := t.ha.norm
  rw [sub_eq_zero.mp ht,smul_dotProduct,dotProduct_smul,t.unit,smul_eq_mul,smul_eq_mul] at hm
  linarith only [hm,HH]

lemma Three.positive (t : Three u a b c) (hd : d ⬝ᵥ d = 1) (hf : u ⬝ᵥ d = 0) :
    0 < a ⬝ᵥ d ∨ 0 < b ⬝ᵥ d ∨ 0 < c ⬝ᵥ d := by
  by_contra! h
  have he := congrArg (fun z : V => z ⬝ᵥ d) t.total
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hf,mul_zero] at he
  have ha : a ⬝ᵥ d = 0 := by linarith
  have hb : b ⬝ᵥ d = 0 := by linarith
  have hc : c ⬝ᵥ d = 0 := by linarith
  have h1 : (a-b) ⬝ᵥ (a-b) = 1 := (dist_dot _ _).symm.trans t.dist
  have h2 : (a+b-(2:ℝ) • c) ⬝ᵥ (a+b-(2:ℝ) • c) = 3 := by
    simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,t.ha.norm,t.hb.norm,t.hc.norm,
      dotProduct_comm b a,dotProduct_comm c a,dotProduct_comm c b,t.ab,t.ac,t.bc]
    norm_num
  have h0 := t.unit
  have hn := basis (mt dotProduct_self_eq_zero.mpr (show u ⬝ᵥ u ≠ 0 by rw [h0]; norm_num))
    (mt dotProduct_self_eq_zero.mpr (show (a-b) ⬝ᵥ (a-b) ≠ 0 by rw [h1]; norm_num))
    (mt dotProduct_self_eq_zero.mpr (show (a+b-(2:ℝ) • c) ⬝ᵥ (a+b-(2:ℝ) • c) ≠ 0 by rw [h2]; norm_num))
    (by simp [dotProduct_sub,t.ha.ht,t.hb.ht])
    (by simp [dotProduct_sub,dotProduct_add,dotProduct_smul,t.ha.ht,t.hb.ht,t.hc.ht]; ring)
    (by simp only [sub_dotProduct,dotProduct_sub,dotProduct_add,dotProduct_smul,
          smul_eq_mul,t.ha.norm,t.hb.norm,dotProduct_comm b a,t.ab,t.ac,t.bc]; norm_num)
    hf (by simp [sub_dotProduct,ha,hb])
    (by simp [sub_dotProduct,add_dotProduct,smul_dotProduct,ha,hb,hc])
  rw [hn,zero_dotProduct] at hd
  norm_num at hd

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section

variable {u a b c d : V} {s : Finset V}

open Classical

def directions (a b c : V) : Finset V := {a-b,a-c,b-a,b-c,c-a,c-b}

lemma few (a b c : V) : (directions a b c).card ≤ 6 := by
  unfold directions
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

lemma Three.boundary (t : Three u a b c) (h : Six u s)
    (ht : ∀ p ∈ s, (0 < a ⬝ᵥ p → a ⬝ᵥ p = 1/2) ∧ (0 < b ⬝ᵥ p → b ⬝ᵥ p = 1/2) ∧
                   (0 < c ⬝ᵥ p → c ⬝ᵥ p = 1/2)) :
    s = directions a b c := by
  refine eq_of_subset_of_card_le ?_ (by rw [h.size]; exact few a b c)
  intro p hp
  have hn := h.norm p hp
  have hf := h.flat p hp
  obtain ⟨ha,hb,hc⟩ := ht p hp
  simp only [directions,mem_insert,mem_singleton]
  rcases t.positive hn hf with ha'|hb'|hc'
  · rcases t.equator hn hf (ha ha') with e|e <;> simp [e]
  · rcases t.cycle.equator hn hf (hb hb') with e|e <;> simp [e]
  · rcases t.cycle.cycle.equator hn hf (hc hc') with e|e <;> simp [e]

def gap (v w : V) := 1 ≤ sqDist v w ∧ (1 < sqDist v w → 2 ≤ sqDist v w)

lemma positive_dot (h : High u a) (hd : d ⬝ᵥ d = 1) (hg : gap a d)
    (hp : 0 < a ⬝ᵥ d) : a ⬝ᵥ d = 1/2 := by
  have he := polar a d
  rw [h.norm,hd] at he
  rcases hg.1.eq_or_lt with hh|hh
  · linarith
  · linarith only [he,hp,hg.2 hh]

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section

variable {u a b c d : V} {s : Finset V}

open Classical

def flat (u : V) (s : Finset V) := s.filter (fun v => u ⬝ᵥ v = 0)
def top (u : V) (s : Finset V) := s.filter (fun v => u ⬝ᵥ v = H)

structure Crown (u : V) (s : Finset V) : Prop where
  unit : u ⬝ᵥ u = 1
  norm : ∀ a ∈ s, a ⬝ᵥ a = 1
  sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → gap a b
  lev : ∀ a ∈ s, ∃ k : ℤ, u ⬝ᵥ a = k * H
  size : s.card = 12

lemma Crown.dot (h : Crown u s) (a : V) (ha : a ∈ s) (b : V) (hb : b ∈ s) (hne : a ≠ b) :
    a ⬝ᵥ b ≤ 1/2 := by
  have ht := (h.sep _ ha _ hb hne).1
  rw [polar,h.norm a ha,h.norm b hb] at ht
  linarith

lemma Crown.reverse (h : Crown u s) : Crown (-u) s where
  unit := by simp [neg_dotProduct,dotProduct_neg,h.unit]
  norm := h.norm
  sep := h.sep
  lev a ha := by
    obtain ⟨k,hk⟩ := h.lev a ha
    exact ⟨-k,by rw [neg_dotProduct,hk,Int.cast_neg,neg_mul]⟩
  size := h.size

lemma Crown.which (h : Crown u s) (ha : a ∈ s) :
    a ∈ flat u s ∨ a ∈ top u s ∨ a ∈ top (-u) s := by
  obtain ⟨k,hk⟩ := h.lev a ha
  have h1 := nn (u-a)
  have h2 := nn (u+a)
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    dotProduct_comm a u,h.unit,h.norm _ ha] at h1 h2
  have he : 1 < 2*H := by nlinarith only [HH,pos]
  have hi : -1 ≤ k ∧ k ≤ 1 := by
    constructor
    · by_contra! h'
      have hl : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      linarith only [hk,he,h2,mul_le_mul_of_nonneg_right hl pos.le]
    · by_contra! h'
      have hl : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      linarith only [hk,he,h1,mul_le_mul_of_nonneg_right hl pos.le]
  rcases (show k = 0 ∨ k = 1 ∨ k = -1 by omega) with e|e|e
  · left; simp [flat,ha,hk,e]
  · right; left; simp [top,ha,hk,e]
  · right; right; simp [top,ha,neg_dotProduct,hk,e]

lemma Crown.high (h : Crown u s) (a : V) (ha : a ∈ top u s) : High u a :=
  ⟨h.norm _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩

lemma Crown.upper (h : Crown u s) : (top u s).card ≤ 3 :=
  at_most_three h.unit h.high (fun a ha b hb => h.dot _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1)

lemma Crown.count (h : Crown u s) : Six u (flat u s) ∧ (top u s).card = 3 := by
  have h0 (a : V) (ha : a ∈ flat u s) := h.norm _ (mem_filter.mp ha).1
  have h1 (a : V) (ha : a ∈ flat u s) : u ⬝ᵥ a = 0 := (mem_filter.mp ha).2
  have h2 (a : V) (ha : a ∈ flat u s) (b : V) (hb : b ∈ flat u s) :=
    h.dot _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
  have h3 := (sharp (flat u s) id h.unit h0 h1 h2).1
  have sub : s ⊆ flat u s ∪ (top u s ∪ top (-u) s) := by
    intro a ha
    simpa only [mem_union] using h.which ha
  have hx := (card_le_card sub).trans (card_union_le _ _)
  have hy := card_union_le (top u s) (top (-u) s)
  have hz := h.size
  have ht := h.upper
  have hb := h.reverse.upper
  exact ⟨⟨h.unit,h0,h1,h2,by omega⟩,by omega⟩

lemma Crown.contacts (h : Crown u s) {a b c : V} (t : Three u a b c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : flat u s = directions a b c := by
  apply t.boundary h.count.1
  intro p hp
  have step {v : V} (hv : v ∈ s) (hh : High u v) : 0 < v ⬝ᵥ p → v ⬝ᵥ p = 1/2 := by
    have hne : v ≠ p := by
      intro he
      exact nz (hh.ht.symm.trans (by rw [he]; exact (mem_filter.mp hp).2))
    exact positive_dot hh (h.count.1.norm p hp) (h.sep _ hv _ (mem_filter.mp hp).1 hne)
  exact ⟨step ha t.ha,step hb t.hb,step hc t.hc⟩

lemma Crown.geometry (h : Crown u s) :
    ∃ a b c, Three u a b c ∧ top u s = {a,b,c} ∧ flat u s = directions a b c := by
  obtain ⟨a,b,c,ab,ac,bc,he⟩ := card_eq_three.mp h.count.2
  have ha : a ∈ top u s := by simp [he]
  have hb : b ∈ top u s := by simp [he]
  have hc : c ∈ top u s := by simp [he]
  have ia := (mem_filter.mp ha).1
  have ib := (mem_filter.mp hb).1
  have ic := (mem_filter.mp hc).1
  have t := triangle h.unit (h.high _ ha) (h.high _ hb) (h.high _ hc)
    (h.dot _ ia _ ib ab) (h.dot _ ia _ ic ac) (h.dot _ ib _ ic bc)
  exact ⟨a,b,c,t,he,h.contacts t ia ib ic⟩

end
end Ring
end Cells

end

section

/-! The other side of a face of a regular tetrahedron can be
an octahedron. If its edges are contacts, all its sites are fixed. -/
open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {ι : Type} {x y : ι → V} {u a b c d : V} {i j k l p q r : ι}

lemma fix_oct (hx : Separated x) (hy : Separated y) (hs : Sends y x)
    (t : Cell y i j k (.tet l)) (g : Cell y i j k (.oct p q r))
    (hi : x i = y i) (hj : x j = y j) (hk : x k = y k) (hl : x l = y l) :
    x p = y p ∧ x q = y q ∧ x r = y r := by
  have he := opposed hx (t.send hs) (g.send hs) (by simp)
  have he' := opposed hy t g (by simp)
  simp only [apex,hi,hj,hk,hl] at he he'
  have hp := add_left_cancel (sub_left_inj.mp (he.trans he'.symm))
  have eq := (oct_info hx (g.send hs)).2
  have eq' := (oct_info hy g).2
  rw [hi,hj,hk,hp] at eq
  exact ⟨hp,add_left_cancel (eq.1.symm.trans eq'.1),add_left_cancel (eq.2.symm.trans eq'.2)⟩

lemma relative (a b c : V) : sqDist (a-c) (b-c) = sqDist a b := by
  rw [dist_dot,sub_sub_sub_cancel_right,← dist_dot]

lemma Three.seed (t : Three u a b c) (hj : y j-y i = a) (hk : y k-y i = b)
    (hl : y l-y i = c) : Cell y i j k (.tet l) := by
  change Tet _ _ _ _
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rw [Cells.flip,dist_dot,hj]; exact t.ha.norm
  · rw [Cells.flip,dist_dot,hk]; exact t.hb.norm
  · rw [← relative (y j) (y k) (y i),hj,hk,t.dist]
  · rw [Cells.flip,dist_dot,hl]; exact t.hc.norm
  · rw [← relative (y j) (y l) (y i),hj,hl,t.flip.dist]
  · rw [← relative (y k) (y l) (y i),hk,hl,t.cycle.dist]

lemma Three.hole (t : Three u a b c) (hj : y j-y i = a) (hk : y k-y i = b)
    (hp : y p-y i = a+b-c) (hq : y q-y i = b-c) (hr : y r-y i = a-c) :
    Cell y i j k (.oct p q r) := by
  have hab := t.dist
  have hac := t.flip.dist
  have hbc := t.cycle.dist
  have h1 := t.ha.norm
  have h2 := t.hb.norm
  have h3 := t.hc.norm
  rw [dist_dot] at hab hac hbc
  have ep : sqDist (y p) (y i) = 2 := by
    rw [dist_dot,hp]
    simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
      dotProduct_comm b a,dotProduct_comm c a,dotProduct_comm c b,t.ab,t.ac,t.bc,h1,h2,h3]
    norm_num
  have eq : sqDist (y j) (y q) = 2 := by
    rw [← relative (y j) (y q) (y i),hj,hq,dist_dot]
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm b a,dotProduct_comm c a,
      dotProduct_comm c b,t.ab,t.ac,t.bc,h1,h2,h3]
    norm_num
  have er : sqDist (y k) (y r) = 2 := by
    rw [← relative (y k) (y r) (y i),hk,hr,dist_dot]
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm b a,dotProduct_comm c a,
      dotProduct_comm c b,t.ab,t.ac,t.bc,h1,h2,h3]
    norm_num
  have D {v w : ι} : sqDist (y v) (y w) = 2 → v ≠ w := by
    intro h e; norm_num [e,sqDist] at h
  refine ⟨(D ep).symm,D eq,D er,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rw [Cells.flip,dist_dot,hj,h1]
  · rw [Cells.flip,dist_dot,hq,hbc]
  · rw [← relative (y p) (y j) (y i),hp,hj,dist_dot,show a+b-c-a = b-c by abel,hbc]
  · rw [← relative (y p) (y q) (y i),hp,hq,dist_dot,show a+b-c-(b-c) = a by abel,h1]
  · rw [Cells.flip,dist_dot,hk,h2]
  · rw [Cells.flip,dist_dot,hr,hac]
  · rw [← relative (y p) (y k) (y i),hp,hk,dist_dot,show a+b-c-b = a-c by abel,hac]
  · rw [← relative (y p) (y r) (y i),hp,hr,dist_dot,show a+b-c-(a-c) = b by abel,h2]
  · rw [← relative (y j) (y k) (y i),hj,hk,dist_dot,hab]
  · rw [← relative (y j) (y r) (y i),hj,hr,dist_dot,sub_sub_cancel,h3]
  · rw [Cells.flip,← relative (y k) (y q) (y i),hk,hq,dist_dot,sub_sub_cancel,h3]
  · rw [Cells.flip,← relative (y r) (y q) (y i),hr,hq,relative,t.dist]

lemma Three.side (t : Three u a b c) (hj : y j-y i = a) (hq : y q-y i = a-b)
    (hr : y r-y i = a-c) : Cell y i q r (.tet j) := by
  change Tet _ _ _ _
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rw [Cells.flip,dist_dot,hq,← dist_dot,t.dist]
  · rw [Cells.flip,dist_dot,hr,← dist_dot,t.flip.dist]
  · rw [← relative (y q) (y r) (y i),hq,hr,dist_dot,sub_sub_sub_cancel_left,← dist_dot,
      Cells.flip,t.cycle.dist]
  · rw [Cells.flip,dist_dot,hj]; exact t.ha.norm
  · rw [Cells.flip,← relative (y j) (y q) (y i),hj,hq,dist_dot,sub_sub_cancel];exact t.hb.norm
  · rw [Cells.flip,← relative (y j) (y r) (y i),hj,hr,dist_dot,sub_sub_cancel];exact t.hc.norm

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {ι : Type} {x y : ι → V} {u a b c d : V} {i j k l p q r : ι}

variable [Fintype ι]

def links (y : ι → V) (i : ι) := univ.filter (fun j => sqDist (y i) (y j) = 1)
def rays (y : ι → V) (i : ι) := (links y i).image (fun j => y j-y i)

lemma mem_rays : a ∈ rays y i ↔ a ⬝ᵥ a = 1 ∧ ∃ j, y j-y i = a := by
  constructor
  · intro ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    refine ⟨?_,j,rfl⟩
    rw [← dist_dot,Cells.flip]
    exact (mem_filter.mp hj).2
  · rintro ⟨ha,j,rfl⟩
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [Cells.flip,dist_dot,ha]⟩,rfl⟩

lemma ray {i j : ι} (h : sqDist (y i) (y j) = 1) : y j-y i ∈ rays y i :=
  mem_rays.mpr ⟨by rw [← dist_dot,Cells.flip,h],j,rfl⟩

structure Sheet (u : V) (y : ι → V) : Prop where
  unit : u ⬝ᵥ u = 1
  sep : Separated y
  holes : ∀ i j, 1 < sqDist (y i) (y j) → 2 ≤ sqDist (y i) (y j)
  height : ∀ i j, ∃ k : ℤ, u ⬝ᵥ (y j-y i) = k * H

lemma Sheet.reverse (h : Sheet u y) : Sheet (-u) y where
  unit := by simp [neg_dotProduct,dotProduct_neg,h.unit]
  sep := h.sep
  holes := h.holes
  height i j := by
    obtain ⟨k,he⟩ := h.height i j
    exact ⟨-k,by rw [neg_dotProduct,he,Int.cast_neg,neg_mul]⟩

def Full (y : ι → V) (i : ι) := (links y i).card = 12

def Deep (y : ι → V) (i : ι) := Full y i ∧ ∀ j, sqDist (y i) (y j) = 1 → Full y j

lemma Sheet.crown (h : Sheet u y) (hi : Full y i) : Crown u (rays y i) where
  unit := h.unit
  norm _ ha := (mem_rays.mp ha).1
  sep _ ha _ hb hab := by
    obtain ⟨_,j,rfl⟩ := mem_rays.mp ha
    obtain ⟨_,k,rfl⟩ := mem_rays.mp hb
    have hjk : j ≠ k := fun he => hab (by rw [he])
    unfold gap
    rw [dist_dot,sub_sub_sub_cancel_right,← dist_dot]
    exact ⟨h.sep _ _ hjk,h.holes _ _⟩
  lev _ ha := by
    obtain ⟨_,j,rfl⟩ := mem_rays.mp ha
    exact h.height i j
  size := by
    unfold rays
    rw [card_image_of_injective _ (fun j k he => h.sep.inj (sub_left_inj.mp he))]
    exact hi

lemma Sheet.completion (h : Sheet u y) (hi : Deep y i) (t : Three u a b c)
    (hj : y j-y i = a) (hk : y k-y i = b) (hl : y l-y i = c) :
    ∃ p, y p-y i = a+b-c := by
  have hh := h.crown (hi.2 j (by rw [Cells.flip,dist_dot,hj];exact t.ha.norm))
  have hk' : y k-y j = b-a := by rw [← hk,← hj,sub_sub_sub_cancel_right]
  have hl' : y l-y j = c-a := by rw [← hl,← hj,sub_sub_sub_cancel_right]
  have hkf : b-a ∈ flat u (rays y j) := by
    refine mem_filter.mpr ⟨mem_rays.mpr ⟨?_,k,hk'⟩,?_⟩
    · rw [← dist_dot,Cells.flip,t.dist]
    · rw [dotProduct_sub,t.hb.ht,t.ha.ht,sub_self]
  have hlf : c-a ∈ flat u (rays y j) := by
    refine mem_filter.mpr ⟨mem_rays.mpr ⟨?_,l,hl'⟩,?_⟩
    · rw [← dist_dot,Cells.flip,t.flip.dist]
    · rw [dotProduct_sub,t.hc.ht,t.ha.ht,sub_self]
  have hp := hh.count.1.diff hkf hlf ((by rw [dist_dot,sub_sub_sub_cancel_right,← dist_dot,t.cycle.dist]))
  obtain ⟨_,p,he⟩ := mem_rays.mp (mem_filter.mp hp).1
  refine ⟨p,?_⟩
  calc
    _ = y j-y i + (y p-y j) := by abel
    _ = _ := by rw [hj,he]; abel

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {ι : Type} {x y : ι → V} {u a b c d : V} {i j k l p q r : ι}

variable [Fintype ι]

def Known (x y : ι → V) (i : ι) (v : V) := ∀ j, y j-y i = v → x j = y j

lemma Sheet.known (h : Sheet u y) (hj : y j-y i = a) (e : x j = y j) : Known x y i a := by
  intro k hk
  have he : k = j := h.sep.inj (sub_left_inj.mp (hk.trans hj.symm))
  exact he.symm ▸ e

lemma Sheet.force (h : Sheet u y) (hi : Deep y i) (hx : Separated x) (hs : Sends y x)
    (ei : x i = y i) (t : Three u a b c)
    (ha : a ∈ rays y i) (hb : b ∈ rays y i) (hc : c ∈ rays y i)
    (ea : Known x y i a) (eb : Known x y i b) (ec : Known x y i c) :
    Known x y i (a-c) ∧ Known x y i (b-c) := by
  have he := (h.crown hi.1).contacts t ha hb hc
  obtain ⟨_,j,hj⟩ := mem_rays.mp ha
  obtain ⟨_,k,hk⟩ := mem_rays.mp hb
  obtain ⟨_,l,hl⟩ := mem_rays.mp hc
  obtain ⟨p,hp⟩ := h.completion hi t hj hk hl
  have hq : b-c ∈ flat u (rays y i) := by rw [he];simp [directions]
  have hr : a-c ∈ flat u (rays y i) := by rw [he];simp [directions]
  obtain ⟨_,q,hq'⟩ := mem_rays.mp (mem_filter.mp hq).1
  obtain ⟨_,r,hr'⟩ := mem_rays.mp (mem_filter.mp hr).1
  have ee := fix_oct hx h.sep hs (t.seed hj hk hl) (t.hole hj hk hp hq' hr')
    ei (ea _ hj) (eb _ hk) (ec _ hl)
  exact ⟨h.known hr' ee.2.2,h.known hq' ee.2.1⟩

lemma Sheet.horizontal (h : Sheet u y) (hi : Deep y i) (hx : Separated x) (hs : Sends y x)
    (ei : x i = y i) (t : Three u a b c)
    (ha : a ∈ rays y i) (hb : b ∈ rays y i) (hc : c ∈ rays y i)
    (ea : Known x y i a) (eb : Known x y i b) (ec : Known x y i c) :
    ∀ d ∈ flat u (rays y i), Known x y i d := by
  have ⟨ac,bc⟩ := h.force hi hx hs ei t ha hb hc ea eb ec
  have ⟨ba,ca⟩ := h.force hi hx hs ei t.cycle hb hc ha eb ec ea
  have ⟨cb,ab⟩ := h.force hi hx hs ei t.cycle.cycle hc ha hb ec ea eb
  rw [(h.crown hi.1).contacts t ha hb hc]
  intro d hd
  simp only [directions,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

lemma Sheet.exclude (h : Sheet u y) (hi : Full y i) (hx : Separated x) (ei : x i = y i)
    (ht : ∀ v ∈ top u (rays y i), Known x y i v) (hd : High u (x j-x i)) :
    u ⬝ᵥ (y j-y i) = H := by
  obtain ⟨a,b,c,t,he,_⟩ := (h.crown hi).geometry
  by_contra hn
  have le (v : V) (hv : v ∈ top u (rays y i)) : v ⬝ᵥ (x j-x i) ≤ 1/2 := by
    obtain ⟨hv',ev⟩ := mem_filter.mp hv
    obtain ⟨hn',k,hk⟩ := mem_rays.mp hv'
    have hne : k ≠ j := by intro e; subst k; rw [hk] at hn; exact hn ev
    have hh := hx k j hne
    rw [← relative (x k) (x j) (x i),ht v hv _ hk,ei,hk,polar,hn'] at hh
    have hh1 := hd.norm
    rw [ei] at hh1 ⊢
    rw [hh1] at hh
    linarith
  exact t.covers hd ⟨le a (by simp [he]),le b (by simp [he]),le c (by simp [he])⟩

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {ι : Type} {x y : ι → V} {u a b c d : V} {i j k l p q r : ι}

variable [Fintype ι]

lemma Sheet.bottom (h : Sheet u y) (hi : Full y i) (hx : Separated x) (hs : Sends y x)
    (ei : x i = y i) (t : Three (-u) a b c)
    (ha : a ∈ rays y i) (hb : b ∈ rays y i) (hc : c ∈ rays y i)
    (ht : ∀ v ∈ top u (rays y i), Known x y i v)
    (hf : ∀ v ∈ flat u (rays y i), Known x y i v) : Known x y i a := by
  intro j hj
  have he := (h.reverse.crown hi).contacts t ha hb hc
  have hq : a-b ∈ flat (-u) (rays y i) := by rw [he];simp [directions]
  have hr : a-c ∈ flat (-u) (rays y i) := by rw [he];simp [directions]
  have hq' : a-b ∈ flat u (rays y i) := by simpa [flat,neg_dotProduct] using hq
  have hr' : a-c ∈ flat u (rays y i) := by simpa [flat,neg_dotProduct] using hr
  obtain ⟨_,q,e⟩ := mem_rays.mp (mem_filter.mp hq').1
  obtain ⟨_,r,f⟩ := mem_rays.mp (mem_filter.mp hr').1
  have ty := t.side hj e f
  have tx := ty.send hs
  have eq := hf _ hq' _ e
  have er := hf _ hr' _ f
  change Tet (y i) (y q) (y r) (y j) at ty
  change Tet (x i) (x q) (x r) (x j) at tx
  rw [ei,eq,er] at tx
  rcases apex_pair ty tx with hj' | hj'
  · exact hj'
  exfalso
  have hq0 : u ⬝ᵥ (y q-y i) = 0 := by rw [e];exact (mem_filter.mp hq').2
  have hr0 : u ⬝ᵥ (y r-y i) = 0 := by rw [f];exact (mem_filter.mp hr').2
  have hj0 : (-u) ⬝ᵥ (y j-y i) = H := by rw [hj];exact t.ha.ht
  have hd : High u (x j-x i) := by
    constructor
    · rw [← dist_dot,Cells.flip,ei];exact tx.ad
    · rw [ei,hj']
      simp only [m,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,neg_dotProduct]
        at hq0 hr0 hj0 ⊢
      linarith only [hq0,hr0,hj0]
  have hp := h.exclude hi hx ei ht hd
  rw [neg_dotProduct,hp] at hj0
  linarith only [hj0,pos]

def Match (x y : ι → V) (i : ι) :=
  x i = y i ∧ ∀ j, sqDist (y i) (y j) = 1 → x j = y j

theorem Sheet.full_match (h : Sheet u y) (hi : Deep y i) (hx : Separated x) (hs : Sends y x)
    (ei : x i = y i) (ht : ∀ v ∈ top u (rays y i), Known x y i v) : Match x y i := by
  have crown := h.crown hi.1
  obtain ⟨a,b,c,t,he,_⟩ := crown.geometry
  have ha : a ∈ top u (rays y i) := by simp [he]
  have hb : b ∈ top u (rays y i) := by simp [he]
  have hc : c ∈ top u (rays y i) := by simp [he]
  have hf := h.horizontal hi hx hs ei t (mem_filter.mp ha).1 (mem_filter.mp hb).1
    (mem_filter.mp hc).1 (ht _ ha) (ht _ hb) (ht _ hc)
  have hl : ∀ v ∈ top (-u) (rays y i), Known x y i v := by
    obtain ⟨p,q,r,t',e',_⟩ := crown.reverse.geometry
    have hp : p ∈ rays y i := (mem_filter.mp (show p ∈ top (-u) (rays y i) by simp [e'])).1
    have hq : q ∈ rays y i := (mem_filter.mp (show q ∈ top (-u) (rays y i) by simp [e'])).1
    have hr : r ∈ rays y i := (mem_filter.mp (show r ∈ top (-u) (rays y i) by simp [e'])).1
    intro v hv
    rw [e'] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact h.bottom hi.1 hx hs ei t' hp hq hr ht hf
    · exact h.bottom hi.1 hx hs ei t'.cycle hq hr hp ht hf
    · exact h.bottom hi.1 hx hs ei t'.cycle.cycle hr hp hq ht hf
  refine ⟨ei,fun j hj => ?_⟩
  rcases crown.which (ray hj) with h1|h1|h1
  · exact hf _ h1 j rfl
  · exact ht _ h1 j rfl
  · exact hl _ h1 j rfl

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {ι : Type} {x y : ι → V} {u a b c d : V} {i j k l p q r : ι}

variable [Fintype ι]

lemma Sheet.around (h : Sheet u y) (hi : Full y i) {j : ι}
    (hj : y j-y i ∈ top u (rays y i)) :
    ∃ k l, Tet (y i) (y j) (y k) (y l) := by
  obtain ⟨a,b,c,t,he,_⟩ := (h.crown hi).geometry
  have ha : a ∈ top u (rays y i) := by simp [he]
  have hb : b ∈ top u (rays y i) := by simp [he]
  have hc : c ∈ top u (rays y i) := by simp [he]
  obtain ⟨_,p,hp⟩ := mem_rays.mp (mem_filter.mp ha).1
  obtain ⟨_,q,hq⟩ := mem_rays.mp (mem_filter.mp hb).1
  obtain ⟨_,r,hr⟩ := mem_rays.mp (mem_filter.mp hc).1
  rw [he] at hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with hj|hj|hj
  · exact ⟨q,r,t.seed hj hq hr⟩
  · exact ⟨r,p,t.cycle.seed hj hr hp⟩
  · exact ⟨p,q,t.cycle.cycle.seed hj hp hq⟩

lemma flank (hi : Crown u (rays y i)) (t : Three u a b c)
    (ha : a ∈ rays y i) (hb : b ∈ rays y i) (hc : c ∈ rays y i) (hj : y j-y i = a-b) :
    ∃ k l, Tet (y i) (y j) (y k) (y l) := by
  have he := hi.contacts t ha hb hc
  obtain ⟨_,l,hl⟩ := mem_rays.mp ha
  have hh : a-c ∈ flat u (rays y i) := by rw [he]; simp [directions]
  obtain ⟨_,k,hk⟩ := mem_rays.mp (mem_filter.mp hh).1
  exact ⟨k,l,t.side hl hj hk⟩

lemma Sheet.edge (h : Sheet u y) (hi : Full y i) (hj : sqDist (y i) (y j) = 1) :
    ∃ k l, Tet (y i) (y j) (y k) (y l) := by
  have hc := h.crown hi
  rcases hc.which (ray hj) with hj'|hj'|hj'
  · obtain ⟨a,b,c,t,he,hf⟩ := hc.geometry
    have ia : a ∈ rays y i := (mem_filter.mp (show a ∈ top u (rays y i) by simp [he])).1
    have ib : b ∈ rays y i := (mem_filter.mp (show b ∈ top u (rays y i) by simp [he])).1
    have ic : c ∈ rays y i := (mem_filter.mp (show c ∈ top u (rays y i) by simp [he])).1
    rw [hf] at hj'
    simp only [directions,mem_insert,mem_singleton] at hj'
    rcases hj' with e|e|e|e|e|e
    · exact flank hc t ia ib ic e
    · exact flank hc t.flip ia ic ib e
    · exact flank hc t.cycle.flip ib ia ic e
    · exact flank hc t.cycle ib ic ia e
    · exact flank hc t.cycle.cycle ic ia ib e
    · exact flank hc t.cycle.cycle.flip ic ib ia e
  · exact h.around hi hj'
  · exact h.reverse.around hi hj'

theorem Sheet.rigid (h : Sheet u y) (hi : Deep y i) (hx : Separated x) (hs : Sends y x) :
    ∃ T : Motion, Match (T.map ∘ x) y i := by
  obtain ⟨a,b,c,t,he,_⟩ := (h.crown hi.1).geometry
  have ha : a ∈ top u (rays y i) := by simp [he]
  have hb : b ∈ top u (rays y i) := by simp [he]
  have hc : c ∈ top u (rays y i) := by simp [he]
  obtain ⟨_,p,hp⟩ := mem_rays.mp (mem_filter.mp ha).1
  obtain ⟨_,q,hq⟩ := mem_rays.mp (mem_filter.mp hb).1
  obtain ⟨_,r,hr⟩ := mem_rays.mp (mem_filter.mp hc).1
  have ty := t.seed hp hq hr
  have tx := ty.send hs
  change Tet (y i) (y p) (y q) (y r) at ty
  change Tet (x i) (x p) (x q) (x r) at tx
  obtain ⟨T,ei,ep,eq,er⟩ := align tx ty
  have ht : Separated (T.map ∘ x) := fun j k hjk => by
    simp only [Function.comp_apply,T.dist]; exact hx j k hjk
  have hu : Sends y (T.map ∘ x) := fun j k hjk => by
    simp only [Function.comp_apply,T.dist]; exact hs j k hjk
  refine ⟨T,h.full_match hi ht hu ei ?_⟩
  intro v hv
  rw [he] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact h.known hp ep
  · exact h.known hq eq
  · exact h.known hr er

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {ι : Type} {x y : ι → V} {u a b c d : V} {i j k l p q r : ι}

lemma recover {p q : V} (t : Tet a b c d)
    (ha : sqDist a p = sqDist a q) (hb : sqDist b p = sqDist b q)
    (hc : sqDist c p = sqDist c q) (hd : sqDist d p = sqDist d q) : p = q := by
  rw [polar,polar] at ha hb hc hd
  refine t.axes.ext' ?_ ?_ ?_
  · change (a-b) ⬝ᵥ p = (a-b) ⬝ᵥ q
    rw [sub_dotProduct,sub_dotProduct]
    linarith
  · change f a b c ⬝ᵥ p = f a b c ⬝ᵥ q
    simp only [f,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul]
    linarith
  · change g a b c d ⬝ᵥ p = g a b c d ⬝ᵥ q
    simp only [g,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul]
    linarith

variable [Fintype ι]

theorem Sheet.next (h : Sheet u y) (hx : Separated x) (hs : Sends y x)
    {T : Motion} (hi : Match (T.map ∘ x) y i) (hij : sqDist (y i) (y j) = 1) (hj : Deep y j) :
    Match (T.map ∘ x) y j := by
  obtain ⟨R,hr⟩ := h.rigid hj hx hs
  obtain ⟨k,l,ht⟩ := h.edge hj.1 ((Cells.flip _ _).trans hij)
  have he (v : ι) : T.map (x v) = R.map (x v) := by
    have row (m : ι) (h1 : T.map (x m) = y m) (h2 : R.map (x m) = y m) :
        sqDist (y m) (T.map (x v)) = sqDist (y m) (R.map (x v)) := by
      conv_lhs => lhs; rw [← h1]
      conv_rhs => lhs; rw [← h2]
      rw [T.dist,R.dist]
    exact recover ht (row j (hi.2 j hij) hr.1) (row i hi.1 (hr.2 _ ht.ab))
      (row k (hi.2 _ ht.bc) (hr.2 _ ht.ac)) (row l (hi.2 _ ht.bd) (hr.2 _ ht.ad))
  have eq : T.map ∘ x = R.map ∘ x := funext he
  rw [eq]
  exact hr

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {ι : Type} {x y : ι → V} {u a b c d : V} {i j k l p q r : ι}


lemma Three.frame (t : Three u a b c) (v : V) :
    v ⬝ᵥ v = 2*((a ⬝ᵥ v)^2+(b ⬝ᵥ v)^2+(c ⬝ᵥ v)^2) -
      (a ⬝ᵥ v+b ⬝ᵥ v+c ⬝ᵥ v)^2/2 := by
  have ht : Tet a b c 0 :=
    ⟨⟨t.dist,t.flip.dist,t.cycle.dist⟩,by rw [dist_dot,sub_zero,t.ha.norm],
      by rw [dist_dot,sub_zero,t.hb.norm],by rw [dist_dot,sub_zero,t.hc.norm]⟩
  have he := congrArg (fun z : V => z ⬝ᵥ v) (reconstruction ht.axes v).symm
  simp only [rot,Tet.axes,e,f,g,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,
    zero_dotProduct,mul_zero,sub_zero] at he
  rw [he]
  ring

lemma bound_three {p q r : ℝ} (h : 0 ≤ p+q+r)
    (hp : p ≤ 1/2) (hq : q ≤ 1/2) (hr : r ≤ 1/2)
    (h1 : p-q ≤ 1/2) (h2 : p-r ≤ 1/2) (h3 : q-p ≤ 1/2) (h4 : q-r ≤ 1/2)
    (h5 : r-p ≤ 1/2) (h6 : r-q ≤ 1/2) :
    2*(p^2+q^2+r^2)-(p+q+r)^2/2 < 2 := by
  have ha : -1/2 ≤ p := by linarith
  have hb : -1/2 ≤ q := by linarith
  have hc : -1/2 ≤ r := by linarith
  nlinarith only [sq_nonneg (p+q+r),mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ha),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hb),mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hc)]

lemma Crown.support {s : Finset V} (h : Crown u s) (v : V) (hu : 0 ≤ u ⬝ᵥ v)
    (hv : 2 ≤ v ⬝ᵥ v) : ∃ w ∈ s, 1/2 < w ⬝ᵥ v := by
  obtain ⟨a,b,c,t,he,hf⟩ := h.geometry
  by_contra! h'
  have high (x : V) (hx : x ∈ ({a,b,c} : Finset V)) := h' x (mem_filter.mp
    (show x ∈ top u s by rw [he];exact hx)).1
  have low (x y : V) (hx : x-y ∈ directions a b c) : x ⬝ᵥ v-y ⬝ᵥ v ≤ 1/2 := by
    rw [← sub_dotProduct]
    exact h' _ (mem_filter.mp (show x-y ∈ flat u s by rw [hf];exact hx)).1
  have hn : 0 ≤ a ⬝ᵥ v+b ⬝ᵥ v+c ⬝ᵥ v := by
    rw [← add_dotProduct,← add_dotProduct,t.total,smul_dotProduct,smul_eq_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) pos.le) hu
  rw [t.frame] at hv
  exact (not_lt_of_ge hv) (bound_three hn (high _ (by simp)) (high _ (by simp)) (high _ (by simp))
    (low _ _ (by simp [directions])) (low _ _ (by simp [directions])) (low _ _ (by simp [directions]))
    (low _ _ (by simp [directions])) (low _ _ (by simp [directions])) (low _ _ (by simp [directions])))

variable [Fintype ι]

theorem Sheet.closer (h : Sheet u y) (hi : Full y i) (hj : i ≠ j) :
    ∃ k, sqDist (y i) (y k) = 1 ∧ sqDist (y k) (y j) < sqDist (y i) (y j) := by
  rcases (h.sep _ _ hj).eq_or_lt with he|he
  · exact ⟨j,he.symm,by rw [← he];norm_num [sqDist]⟩
  let v := y j-y i
  have hv : 2 ≤ v ⬝ᵥ v := by rw [← dist_dot,Cells.flip]; exact h.holes _ _ he
  have hh : ∃ w ∈ rays y i, 1/2 < w ⬝ᵥ v := by
    rcases le_total 0 (u ⬝ᵥ v) with hh|hh
    · exact (h.crown hi).support v hh hv
    · exact (h.crown hi).reverse.support v (by rw [neg_dotProduct];linarith) hv
  obtain ⟨w,hw,hh⟩ := hh
  obtain ⟨hn,k,hk⟩ := mem_rays.mp hw
  refine ⟨k,by rw [Cells.flip,dist_dot,hk,hn],?_⟩
  rw [← relative (y k) (y j) (y i),hk,polar,hn,Cells.flip (y i) (y j),dist_dot (y j) (y i)]
  unfold v at hh
  linarith only [hh]

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {ι : Type} {x y : ι → V} {u a b c d : V} {i j k l p q r : ι}

variable [Fintype ι]

theorem Sheet.propagate (h : Sheet u y) (hx : Separated x) (hs : Sends y x)
    {R : ℝ} (hR : 0 ≤ R) (hd : ∀ j, sqDist (y j) (y i) ≤ R → Deep y j) :
    ∃ T : Motion, ∀ j, sqDist (y j) (y i) ≤ R → Match (T.map ∘ x) y j := by
  obtain ⟨T,ht⟩ := h.rigid (hd i (by simpa [sqDist] using hR)) hx hs
  refine ⟨T,?_⟩
  by_contra! hbad
  let B := univ.filter (fun j => sqDist (y j) (y i) ≤ R ∧ ¬ Match (T.map ∘ x) y j)
  have hn : B.Nonempty := by
    obtain ⟨j,hj,hj'⟩ := hbad
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj,hj'⟩⟩
  obtain ⟨j,hj,he⟩ := exists_min_image B (fun v => sqDist (y v) (y i)) hn
  obtain ⟨hj1,hj2⟩ := (mem_filter.mp hj).2
  have hne : j ≠ i := by rintro rfl; exact hj2 ht
  obtain ⟨k,hk,hk'⟩ := h.closer (hd j hj1).1 hne
  have hh : Match (T.map ∘ x) y k := by
    by_contra hh
    exact (not_lt_of_ge (he k (mem_filter.mpr ⟨mem_univ _,hk'.le.trans hj1,hh⟩))) hk'
  exact hj2 (h.next hx hs hh ((Cells.flip _ _).trans hk) (hd _ hj1))

lemma Motion.back (T : Motion) (u v w : V) :
    rot T.B T.A u ⬝ᵥ (v-w) = u ⬝ᵥ (T.map v-T.map w) := by
  have he := T.project (rot T.B T.A u) v w
  rw [rot_inv] at he
  exact he.symm

theorem Sheet.exact_patch (h : Sheet u y) (hx : Separated x) (hs : Sends y x)
    {R : ℝ} (hR : 0 ≤ R) (hd : ∀ j, sqDist (y j) (y i) ≤ R → Deep y j) :
    ∃ v : V, sqDist v 0 = 1 ∧ ∀ j, sqDist (y j) (y i) ≤ R →
      ∀ k, sqDist (y k) (y i) ≤ R →
        sqDist (x j) (x k) = sqDist (y j) (y k) ∧ ∃ m : ℤ, v ⬝ᵥ (x j-x k) = m * H := by
  obtain ⟨T,he⟩ := h.propagate hx hs hR hd
  refine ⟨rot T.B T.A u,by rw [dist_dot,sub_zero,rot_inner,h.unit],?_⟩
  intro j hj k hk
  have ej : T.map (x j) = y j := (he _ hj).1
  have ek : T.map (x k) = y k := (he _ hk).1
  constructor
  · rw [← T.dist (x j) (x k),ej,ek]
  · obtain ⟨m,hm⟩ := h.height k j
    exact ⟨m,by rw [Motion.back,ej,ek,hm]⟩

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {n : ℕ} {x y : Fin n → V} {i j : Fin n} {l : ℕ}

def box (x : Fin n → V) (i : Fin n) (l : ℕ) :=
  univ.filter (fun j => ∀ d, |x j d - x i d| ≤ (l:ℝ))

lemma mem_box : j ∈ box x i l ↔ ∀ d, |x j d - x i d| ≤ (l:ℝ) := by simp [box]
lemma self_box : i ∈ box x i l := by simp [box]
lemma larger {L : ℕ} (h : l ≤ L) : box x i l ⊆ box x i L :=
  fun _ hj => mem_box.mpr fun d => (mem_box.mp hj d).trans (by exact_mod_cast h)

lemma step (hj : j ∈ box x i l) {k : Fin n} (hk : sqDist (x j) (x k) = 1) :
    k ∈ box x i (l+1) := by
  apply mem_box.mpr
  intro d
  have hh := OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.edge_step hk d
  have ht := (abs_sub_le (x k d) (x j d) (x i d)).trans (add_le_add hh (mem_box.mp hj d))
  push_cast
  linarith

def sub (x : Fin n → V) (B : Finset (Fin n)) : B → V := fun j => x j.val

lemma preserve {B : Finset (Fin n)} {a : B}
    (hy : ∀ j ∈ B, ∀ k ∈ B, sqDist (x j) (x k) = 1 ↔ sqDist (y j) (y k) = 1)
    (hc : ∀ k, sqDist (x a.val) (x k) = 1 → k ∈ B)
    (hf : Full x a.val) : Full (sub y B) a := by
  have h : (links (sub y B) a).image Subtype.val = links x a.val := by
    ext k
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_univ _,(hy _ a.property _ p.property).mpr (mem_filter.mp hp).2⟩
    · intro he
      have hk := (mem_filter.mp he).2
      exact mem_image.mpr ⟨⟨k,hc _ hk⟩,mem_filter.mpr
        ⟨mem_univ _,(hy _ a.property _ (hc _ hk)).mp hk⟩,rfl⟩
  unfold Full at *
  rw [← h,card_image_of_injective _ Subtype.val_injective] at hf
  exact hf

def extent (l : ℕ) := 2*l+8
def radius (l : ℕ) : ℝ := (2*(l:ℝ)+4)^2

lemma inside (hj : j ∈ box x i l)
    (h : ∀ k ∈ box x i (extent l), ∀ d, |x k d-x i d-y k d| ≤ 1) :
    sqDist (y j) (y i) ≤ radius l := by
  have sub' : l ≤ extent l := by unfold extent;omega
  have hn (d : Fin 3) : (y j d-y i d)^2 ≤ ((l:ℝ)+2)^2 := by
    have hc := abs_le.mp (mem_box.mp hj d)
    have h1 := abs_le.mp (h j (larger sub' hj) d)
    have h2 := abs_le.mp (h i self_box d)
    rw [sq_le_sq,abs_of_nonneg (by positivity : 0 ≤ (l:ℝ)+2),abs_le]
    constructor <;> linarith
  unfold sqDist
  apply (sum_le_sum (fun d (_ : d ∈ (univ : Finset (Fin 3))) => hn d)).trans
  simp [radius]
  nlinarith [sq_nonneg ((l:ℝ)+2)]

lemma outside (hj : j ∈ box x i (extent l))
    (h : ∀ k ∈ box x i (extent l), ∀ d, |x k d-x i d-y k d| ≤ 1)
    (hh : sqDist (y j) (y i) ≤ radius l) :
    j ∈ box x i (2*l+6) := by
  apply mem_box.mpr
  intro d
  have hn : (y j d-y i d)^2 ≤ (2*(l:ℝ)+4)^2 :=
    (single_le_sum (f:=fun d => (y j d-y i d)^2) (fun d _ => sq_nonneg _) (mem_univ d)).trans hh
  rw [sq_le_sq,abs_of_nonneg (by positivity : 0 ≤ 2*(l:ℝ)+4),abs_le] at hn
  have h1 := abs_le.mp (h j hj d)
  have h2 := abs_le.mp (h i self_box d)
  push_cast
  rw [abs_le]
  constructor <;> linarith

end
end Ring
end Cells

end

section

open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {n : ℕ} {x y : Fin n → V} {i j : Fin n} {l : ℕ}

/-- A local copy of the contact graph as in the finite comparison. -/
def Copy (x : Fin n → V) (i : Fin n) (l : ℕ) :=
  ∃ (u : V) (y : Fin n → V), sqDist u 0 = 1 ∧
    (∀ j ∈ box x i l, ∀ d, |x j d-x i d-y j d| < 1 / ((l:ℝ)+1)) ∧
    ∀ j ∈ box x i l, ∀ k ∈ box x i l,
      (j ≠ k → 1 ≤ sqDist (y j) (y k)) ∧
      (sqDist (x j) (x k) = 1 ↔ sqDist (y j) (y k) = 1) ∧
      (∃ m : ℤ, ∑ d, u d * (y j d-y k d) = m * Real.sqrt (2/3)) ∧
      (∃ b : ℕ, 3 * sqDist (y j) (y k) = b) ∧
      (1 < sqDist (y j) (y k) → 2 ≤ sqDist (y j) (y k))

/-- The original coordinates themselves satisfy the layer equations. -/
def Crystal (x : Fin n → V) (i : Fin n) (l : ℕ) :=
  ∃ u : V, sqDist u 0 = 1 ∧ ∀ j ∈ box x i l, ∀ k ∈ box x i l,
    (∃ m : ℤ, ∑ d, u d * (x j d-x k d) = m * Real.sqrt (2/3)) ∧
    (∃ b : ℕ, 3 * sqDist (x j) (x k) = b) ∧
    (1 < sqDist (x j) (x k) → 2 ≤ sqDist (x j) (x k))

theorem upgrade (hp : Packing x) (hf : ∀ j ∈ box x i (extent l), Full x j)
    (hc : Copy x i (extent l)) : Crystal x i l := by
  obtain ⟨u,y,hu,ha,hh⟩ := hc
  let B := box x i (extent l)
  let A : B := ⟨i,self_box⟩
  have hs : Sheet u (sub y B) := by
    refine ⟨by rwa [dist_dot,sub_zero] at hu,?_,?_,?_⟩
    · intro a b hab
      exact (hh _ a.property _ b.property).1 (fun e => hab (Subtype.ext e))
    · intro a b
      exact (hh _ a.property _ b.property).2.2.2.2
    · intro a b
      exact (hh _ b.property _ a.property).2.2.1
  have hx : Separated (sub x B) :=
    fun a b hab => hp _ _ (fun e => hab (Subtype.ext e))
  have hs' (j : Fin n) (hj : j ∈ B) (k : Fin n) (hk : k ∈ B) := (hh j hj k hk).2.1
  have sends : Sends (sub y B) (sub x B) := fun j k => (hs' _ j.property _ k.property).mpr
  have hd (j : Fin n) (hj : j ∈ B) (d : Fin 3) : |x j d-x i d-y j d| ≤ 1 :=
    (ha j hj d).le.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (by simp) |>.trans
      (by norm_num))
  have mid (j : B) (hj : j.val ∈ box x i (2*l+7)) : Full (sub y B) j :=
    preserve hs' (fun k hk => step hj hk) (hf _ j.property)
  have deep (j : B) (hj : sqDist (sub y B j) (sub y B A) ≤ radius l) :
      Deep (sub y B) j := by
    have hc := outside j.property hd hj
    refine ⟨mid _ (larger (by omega) hc),?_⟩
    intro k hk
    exact mid _ (step hc ((hs' _ j.property _ k.property).mpr hk))
  obtain ⟨v,hv,he⟩ := hs.exact_patch hx sends (show 0 ≤ radius l by unfold radius;positivity) deep
  refine ⟨v,hv,?_⟩
  intro j hj k hk
  have inc : box x i l ⊆ B := larger (by unfold extent;omega)
  have e := he ⟨j,inc hj⟩ (inside hj hd) ⟨k,inc hk⟩ (inside hk hd)
  have eq : sqDist (x j) (x k) = sqDist (y j) (y k) := e.1
  refine ⟨e.2,?_⟩
  rw [eq]
  exact (hh _ (inc hj) _ (inc hk)).2.2.2

end
end Ring
end Cells

end

section

/-! The exact layer equations hold away from a bounded neighborhood
of deficient degrees. The infinite classification is the only external
geometric input to the final uniform exception bound. -/
open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {n : ℕ} {x y : Fin n → V} {i j : Fin n} {l : ℕ}

def Bad (x : Fin n → V) (l : ℕ) := univ.filter (fun i => ¬ Crystal x i l)
def defects (x : Fin n → V) := univ.filter (fun i => (links x i).card < 12)

lemma cover (hp : Packing x) (k : ℕ)
    (hu : ∀ i, (∀ j ∈ box x i k, Full x j) → Crystal x i l) :
    Bad x l ⊆ (defects x).biUnion (fun j => box x j k) := by
  intro i hi
  by_contra hb
  apply (mem_filter.mp hi).2
  apply hu i
  intro j hj
  apply le_antisymm (OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.shell NearKiss.annulus x hp j).1
  by_contra! h
  exact hb (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,mem_box.mpr
    (fun d => by rw [abs_sub_comm];exact mem_box.mp hj d)⟩)

theorem surface (hp : Packing x) (k : ℕ)
    (hu : ∀ i, (∀ j ∈ box x i k, Full x j) → Crystal x i l) :
    (Bad x l).card ≤ 2*(4*k+1)^3*(6*n-contacts x) := by
  have hf := OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.shell NearKiss.annulus x hp
  have hh : 2*contacts x+(defects x).card ≤ 12*n :=
    OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.few x (fun i => (hf i).1)
  have he : (defects x).card ≤ 2*(6*n-contacts x) := by omega
  calc
    _ ≤ ((defects x).biUnion (fun j => box x j k)).card := card_le_card (cover hp k hu)
    _ ≤ ∑ j ∈ defects x, (box x j k).card := card_biUnion_le
    _ ≤ ∑ _ ∈ defects x, (4*k+1)^3 := sum_le_sum fun i _ =>
      OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1.cube_upper x hp i k
    _ = (defects x).card * (4*k+1)^3 := by simp
    _ ≤ (2*(6*n-contacts x))*(4*k+1)^3 := Nat.mul_le_mul_right _ he
    _ = _ := by ring

end
end Ring
end Cells

end

section

/-! A single local copy radius suffices to control the number of
exceptions on every fixed smaller observation window. -/
open Matrix Finset
open OMA.S_truncated_octahedron_clusters_most_contacts

namespace Cells

namespace Ring
noncomputable section
open Classical

variable {n : ℕ} {x y : Fin n → V} {i j : Fin n} {l : ℕ}

theorem at_scale (k : ℕ) (hp : Packing x)
    (hc : ∀ i, (∀ j ∈ box x i k, Full x j) → Copy x i (extent l)) :
    (Bad x l).card ≤ 2*(4*max (extent l) k+1)^3*(6*n-contacts x) := by
  apply surface hp (max (extent l) k)
  intro i hi
  exact upgrade hp (fun j hj => hi j (larger (le_max_left _ _) hj))
    (hc i (fun j hj => hi j (larger (le_max_right _ _) hj)))

end
end Ring
end Cells

end

theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro l k n x hp L hc
  exact Cells.Ring.at_scale (l:=l) k hp hc
