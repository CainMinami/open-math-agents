import OMAStatements.S_mo_251030_c2

open OMA.S_mo_251030_c2
noncomputable section
namespace Counterexample

abbrev V := ℝ × ℝ

def w (a b : ℝ) (x : V) := a * |x.1| + b * |x.2|

lemma normW {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsNormOn V (w a b) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_, fun r x => ?_⟩
  · unfold w
    positivity
  · constructor
    · intro h
      unfold w at h
      have h₁ : a * |x.1| = 0 := by
        linarith [mul_nonneg ha.le (abs_nonneg x.1), mul_nonneg hb.le (abs_nonneg x.2)]
      have h₂ : b * |x.2| = 0 := by linarith
      exact Prod.ext (abs_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left ha.ne'))
        (abs_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hb.ne'))
    · rintro rfl
      simp [w]
  · simp only [w, Prod.fst_add, Prod.snd_add]
    linarith [mul_le_mul_of_nonneg_left (abs_add_le x.1 y.1) ha.le,
      mul_le_mul_of_nonneg_left (abs_add_le x.2 y.2) hb.le]
  · simp only [w, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    ring

def obj (r : ℝ) (hr : 0 < r) : Couple where
  E := V
  p := w 1 1
  q := w r 8
  hp := normW (by norm_num) (by norm_num)
  hq := normW hr (by norm_num)

abbrev A := obj 2 (by norm_num)
abbrev B := obj 4 (by norm_num)
abbrev p := w 1 1
abbrev q := w 2 8
abbrev n := w (5/4) 2

lemma lin : LinearExact A A n n := by
  intro T c _ h k x
  have h₁ : p (T x) ≤ c * p x := h x
  have h₂ : q (T x) ≤ c * q x := k x
  simp only [p, q, n, w] at h₁ h₂ ⊢
  linarith

-- On the first coordinate pair combine the two endpoint estimates.
-- For every other pair the bound by twice the first endpoint suffices.
lemma bil : BilinearExact A A A n n n := by
  intro T c hc h k
  change V →ₗ[ℝ] V →ₗ[ℝ] V at T
  change ∀ x y, p (T x y) ≤ c * p x * p y at h
  change ∀ x y, q (T x y) ≤ c * q x * q y at k
  change ∀ x y : V, n (T x y) ≤ c * n x * n y
  have bound (x y : V) : n (T x y) ≤ 2 * (c * p x * p y) := by
    have hh := h x y
    simp only [p, n, w] at hh ⊢
    linarith [abs_nonneg (T x y).1]
  have tri := (normW (a := 5/4) (b := 2) (by norm_num) (by norm_num)).2.2.1
  rintro ⟨a,b⟩ ⟨u,v⟩
  have first : n (T (a,0) (u,0)) ≤ 3/2 * c * |a| * |u| := by
    have hh := h (a,0) (u,0)
    have kk := k (a,0) (u,0)
    simp only [n, p, q, w, abs_zero] at hh kk ⊢
    linarith
  calc
    _ = n ((T (a,0) (u,0) + T (a,0) (0,v)) + T (0,b) (u,v)) := by
      have hx : ((a,0) : V) + (0,b) = (a,b) := by ext <;> simp
      have hy : ((u,0) : V) + (0,v) = (u,v) := by ext <;> simp
      rw [← map_add, hy, ← LinearMap.add_apply, ← map_add, hx]
    _ ≤ (n (T (a,0) (u,0)) + n (T (a,0) (0,v))) + n (T (0,b) (u,v)) :=
      (tri _ _).trans (add_le_add (tri _ _) le_rfl)
    _ ≤ _ := by
      have hv := bound (a,0) (0,v)
      have hb := bound (0,b) (u,v)
      simp only [n, p, w, abs_zero] at first hv hb ⊢
      linarith [show 0 ≤ c * |a| * |u| by positivity,
        show 0 ≤ c * |a| * |v| by positivity,
        show 0 ≤ c * |b| * |u| by positivity,
        show 0 ≤ c * |b| * |v| by positivity]

def prodMap (z : V) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight ((LinearMap.fst ℝ ℝ ℝ).smulRight z)

lemma estimate (a b d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (x y : V) : a*b * |x.1 * y.1| ≤ w a d x * w b e y := by
  rw [abs_mul, show a*b*(|x.1| * |y.1|) = a*|x.1| * (b*|y.1|) by ring]
  unfold w
  exact mul_le_mul (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)

end Counterexample
open Counterexample

theorem OMA.solution : type_of% @OMA.S_mo_251030_c2.main := by
  refine ⟨A, n, normW (by norm_num) (by norm_num), lin, bil, ?_⟩
  rintro ⟨F, hf, he⟩
  -- A × A → B forces the first basis vector to cost at most (5/4)².
  -- B × A → A then forces the second to cost at most (5/4)³.
  have h := hf.2.2 A A B (prodMap (1,0)) 1 (by norm_num)
  have k := hf.2.2 B A A (prodMap (0,1)) 1 (by norm_num)
  rw [he] at h k
  have h₁ : F B (1,0) ≤ 25/16 := by
    have t := h (by
      intro x y
      change w 1 1 (x.1 • y.1 • ((1,0) : V)) ≤ 1 * w 1 1 x * w 1 1 y
      simpa [w, smul_eq_mul] using estimate 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x y)
      (by
      intro x y
      change w 4 8 (x.1 • y.1 • ((1,0) : V)) ≤ 1 * w 2 8 x * w 2 8 y
      simpa [w, smul_eq_mul, show (2 : ℝ) * 2 = 4 by norm_num] using estimate 2 2 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x y
      ) (1,0) (1,0)
    change F B ((1 : ℝ) • (1 : ℝ) • ((1,0) : V)) ≤ 1 * n (1,0) * n (1,0) at t
    norm_num [n, w] at t
    exact t
  have t := k (by
    intro x y
    change w 1 1 (x.1 • y.1 • ((0,1) : V)) ≤ 1 * w 1 1 x * w 1 1 y
    simpa [w, smul_eq_mul] using estimate 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x y)
    (by
    intro x y
    change w 2 8 (x.1 • y.1 • ((0,1) : V)) ≤ 1 * w 4 8 x * w 2 8 y
    simpa [w, smul_eq_mul, show (4 : ℝ) * 2 = 8 by norm_num] using estimate 4 2 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x y
    ) (1,0) (1,0)
  change n ((1 : ℝ) • (1 : ℝ) • ((0,1) : V)) ≤ 1 * F B (1,0) * n (1,0) at t
  norm_num [n, w] at t
  linarith
