import OMAStatements.S_arxiv_2111_08812_c2
import Mathlib

/-!
Proof of arxiv-2111.08812-c2. The result is Theorem `d=2 thm` of N. J. Kuhn and C. J. R. Lloyd, Computing the Morava
K-theory of real Grassmanians using chromatic fixed point theory, https://arxiv.org/abs/2111.08812. The formulas for
Q_n on w_1, w_2 and the relations among the dual classes are those of the paper; the count of the rank below is purely
algebraic and replaces the use of the topological lower bound for even m.

Idea. In H = H^*(Gr_2(R^m); Z/2) write h_k for the dual classes, S(j,i) = w_2^j h_i; these with i + j ≤ m - 2 form a
basis and the others vanish. Put q = 2^n - 1. In characteristic 2, h_(2k+1) = w_1 h_k^2 and
h_(2k+2) = h_(k+1)^2 + w_2 h_k^2, so H is spanned by f^2, w_1 f^2, w_2 f^2, w_1 w_2 f^2, and Q_n is linear over squares:
Q(f^2) = 0, Q(w_1 f^2) = w_1^2 (f h_q)^2, Q(w_2 f^2) = w_1 w_2 h_(2q) f^2,
Q(w_1 w_2 f^2) = w_1^2 (f (h_(q+1) + w_1 h_q))^2. Hence the image of Q is spanned by w_1^2 S(j,i)^2 with i + j ≥ q,
2(i+j) + 3 ≤ m and by w_1 w_2 h_(2q) S(j,i)^2 with 2j + 2q + 3 ≤ m, 2(i+j) + 4 ≤ m. These are linearly independent: the
first family by parity of indices, the second by multiplying with h_k for a suitable k (Pieri rule). Counting them gives
the rank r of Q, and the dimension of the homology is binom(m,2) - 2r.
-/

namespace GrQ

section rec
variable {V : Type*} [CommRing V]

lemma sqh (two : (2 : V) = 0) (w1 w2 : V) (h : ℕ → V) (h0 : h 0 = 1) (h1 : h 1 = w1)
    (hr : ∀ k, h (k + 2) = w1 * h (k + 1) + w2 * h k) (k : ℕ) :
    h (2 * k + 1) = w1 * h k ^ 2 ∧ h (2 * k + 2) = h (k + 1) ^ 2 + w2 * h k ^ 2 := by
  induction k with
  | zero =>
    refine ⟨by simp [h0, h1], ?_⟩
    have := hr 0
    simp only [Nat.mul_zero, Nat.zero_add] at *
    rw [this, h0, h1]; ring
  | succ k ih =>
    obtain ⟨a, b⟩ := ih
    have e1 : h (2 * (k + 1) + 1) = w1 * h (k + 1) ^ 2 := by
      have := hr (2 * k + 1)
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, this, show 2 * k + 1 + 1 = 2 * k + 2 by ring, a, b]
      linear_combination (w1 * w2 * h k ^ 2) * two
    refine ⟨e1, ?_⟩
    have := hr (2 * k + 2)
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring, this,
      show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, e1, b, hr k]
    linear_combination (- w1 * w2 * h k * h (k + 1)) * two

lemma pieri (two : (2 : V) = 0) (w1 w2 : V) (h : ℕ → V) (h0 : h 0 = 1) (h1 : h 1 = w1)
    (hr : ∀ k, h (k + 2) = w1 * h (k + 1) + w2 * h k) (k : ℕ) (i : ℕ) :
    h (i + 1) * h (k + 1) = w2 * (h i * h k) + h (i + k + 2) := by
  induction i using Nat.twoStepInduction with
  | zero =>
    rw [show 0 + k + 2 = k + 2 by ring, hr k, Nat.zero_add, h1, h0]
    linear_combination (- w2 * h k) * two
  | one =>
    have e := hr 0
    rw [show 1 + k + 2 = (k + 1) + 2 by ring, hr (k + 1), show k + 1 + 1 = k + 2 by ring, hr k]
    simp only [Nat.zero_add] at e
    rw [show 1 + 1 = 2 by ring, e, h1, h0]
    linear_combination (- w1 * w2 * h k) * two
  | more i ih1 ih2 =>
    rw [show i + 2 + k + 2 = (i + k + 2) + 2 by ring, hr (i + k + 2), show i + 2 + 1 = (i + 1) + 2 by ring,
      hr (i + 1), show i + 1 + 1 = i + 2 from rfl, hr i]
    rw [show i + 1 + k + 2 = i + k + 2 + 1 by ring, show i + 1 + 1 = i + 2 from rfl, hr i] at ih2
    linear_combination w2 * ih1 + w1 * ih2

end rec

/-- An algebra over `Z/2` with classes `w1`, `w2`, `h k`, dual functionals `φ` for the Schubert-type basis
`w2 ^ j * h i` (`i + j + 2 ≤ m`) and an operator `Q` with the formulas that hold for the Milnor primitive `Q_n`,
`q = 2 ^ n - 1`. -/
structure Mdl (V : Type*) [CommRing V] [Algebra (ZMod 2) V] (m q : ℕ) where
  w1 : V
  w2 : V
  h : ℕ → V
  h0 : h 0 = 1
  h1 : h 1 = w1
  hr : ∀ k, h (k + 2) = w1 * h (k + 1) + w2 * h k
  hz : ∀ k, m < 2 + k → h k = 0
  sp : ∀ U : Submodule (ZMod 2) V, (∀ j i : ℕ, w2 ^ j * h i ∈ U) → ∀ v, v ∈ U
  φ : ℕ → ℕ → V →ₗ[ZMod 2] ZMod 2
  hφ : ∀ j i, i + j + 2 ≤ m → ∀ j' i', φ j i (w2 ^ j' * h i') = if j' = j ∧ i' = i then 1 else 0
  Q : V →ₗ[ZMod 2] V
  Q0 : ∀ f, Q (f ^ 2) = 0
  Q1 : ∀ f, Q (w1 * f ^ 2) = w1 ^ 2 * (f * h q) ^ 2
  Q2 : ∀ f, Q (w2 * f ^ 2) = w1 * w2 * h (2 * q) * f ^ 2
  Q3 : ∀ f, Q (w1 * w2 * f ^ 2) = w1 ^ 2 * (f * (h (q + 1) + w1 * h q)) ^ 2

lemma li_of_dual {V ι : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype ι] (v : ι → V)
    (ψ : ι → V →ₗ[ZMod 2] ZMod 2) (h1 : ∀ i, ψ i (v i) = 1) (h2 : ∀ i j, j ≠ i → ψ i (v j) = 0) :
    LinearIndependent (ZMod 2) v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (ψ i) hg
  rw [map_sum, Finset.sum_eq_single i] at this
  · simpa [h1] using this
  · intro j _ hj; simp [h2 i j hj]
  · simp

namespace Mdl
variable {V : Type*} [CommRing V] [Algebra (ZMod 2) V] {m q : ℕ} (M : Mdl V m q)

lemma two (_ : Mdl V m q) : (2 : V) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) V) 2]
  exact (congrArg (algebraMap (ZMod 2) V) (show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl)).trans (map_zero _)

/-- f ↦ u f² -/
def sq (M : Mdl V m q) (u : V) : V →ₗ[ZMod 2] V where
  toFun f := u * f ^ 2
  map_add' f g := by linear_combination (u * f * g) * M.two
  map_smul' c f := by
    have : c ^ 2 = c := ZMod.pow_card c
    rw [smul_pow, this, mul_smul_comm]; rfl

lemma sq_apply (u f : V) : M.sq u f = u * f ^ 2 := rfl

/-- Schubert-type element -/
def S (j i : ℕ) : V := M.w2 ^ j * M.h i

lemma S_zero (j : ℕ) : ∀ i, m ≤ i + j + 1 → M.S j i = 0 := by
  induction j with
  | zero => intro i hi; simp [S, M.hz i (by omega)]
  | succ j ih =>
    intro i hi
    have a := ih (i + 2) (by omega)
    have b := ih (i + 1) (by omega)
    unfold S at *
    have := M.hr i
    linear_combination a - M.w1 * b - M.w2 ^ j * this

lemma hodd (k : ℕ) : M.h (2 * k + 1) = M.w1 * M.h k ^ 2 :=
  (sqh M.two M.w1 M.w2 M.h M.h0 M.h1 M.hr k).1
lemma heven (k : ℕ) : M.h (2 * k + 2) = M.h (k + 1) ^ 2 + M.w2 * M.h k ^ 2 :=
  (sqh M.two M.w1 M.w2 M.h M.h0 M.h1 M.hr k).2
lemma pi (i k : ℕ) : M.h (i + 1) * M.h (k + 1) = M.w2 * (M.h i * M.h k) + M.h (i + k + 2) :=
  pieri M.two M.w1 M.w2 M.h M.h0 M.h1 M.hr k i

lemma ext {f g : V →ₗ[ZMod 2] V} (H : ∀ j i, f (M.S j i) = g (M.S j i)) (v : V) : f v = g v := by
  have := M.sp (LinearMap.eqLocus f g) (fun j i => H j i) v
  exact this

/-- index set of basis -/
def B0 (m : ℕ) : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter fun p => p.2 + p.1 + 2 ≤ m
def B1 (m q : ℕ) : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter
  fun p => q ≤ p.2 + p.1 ∧ 2 * (p.2 + p.1) + 3 ≤ m
def B2 (m q : ℕ) : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter
  fun p => 2 * p.1 + 2 * q + 3 ≤ m ∧ 2 * (p.2 + p.1) + 4 ≤ m

lemma mem_B0 {m : ℕ} {p : ℕ × ℕ} : p ∈ B0 m ↔ p.2 + p.1 + 2 ≤ m := by
  simp only [B0, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
lemma mem_B1 {m q : ℕ} {p : ℕ × ℕ} : p ∈ B1 m q ↔ q ≤ p.2 + p.1 ∧ 2 * (p.2 + p.1) + 3 ≤ m := by
  simp only [B1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
lemma mem_B2 {m q : ℕ} {p : ℕ × ℕ} :
    p ∈ B2 m q ↔ 2 * p.1 + 2 * q + 3 ≤ m ∧ 2 * (p.2 + p.1) + 4 ≤ m := by
  simp only [B2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

lemma repr (v : V) : v = ∑ p ∈ B0 m, M.φ p.1 p.2 v • M.S p.1 p.2 := by
  have := M.ext (f := LinearMap.id) (g := ∑ p ∈ B0 m, (M.φ p.1 p.2).smulRight (M.S p.1 p.2)) ?_ v
  · simpa [LinearMap.sum_apply] using this
  · intro j i
    simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
    by_cases h : i + j + 2 ≤ m
    · rw [Finset.sum_eq_single (j, i)]
      · rw [S, M.hφ j i h]; simp
      · rintro ⟨j', i'⟩ hp hne
        rw [mem_B0] at hp
        rw [S, M.hφ j' i' hp, if_neg, zero_smul]
        rintro ⟨rfl, rfl⟩; exact hne rfl
      · intro hn; exact absurd (mem_B0.2 h) hn
    · rw [M.S_zero j i (by omega)]; simp

lemma zero_test (v : V) (H : ∀ j i, i + j + 2 ≤ m → M.φ j i v = 0) : v = 0 := by
  rw [M.repr v]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [H _ _ (mem_B0.1 hp), zero_smul]

include M in
lemma finrankV : Module.finrank (ZMod 2) V = (B0 m).card := by
  have li : LinearIndependent (ZMod 2) (fun p : B0 m => M.S p.1.1 p.1.2) := by
    refine li_of_dual _ (fun p => M.φ p.1.1 p.1.2) ?_ ?_
    · rintro ⟨p, hp⟩; simp [S, M.hφ _ _ (mem_B0.1 hp)]
    · rintro ⟨p, hp⟩ ⟨p', hp'⟩ hne
      simp only [S, M.hφ _ _ (mem_B0.1 hp)]
      rw [if_neg]
      rintro ⟨a, b⟩; exact hne (Subtype.ext (Prod.ext a b))
  have top : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (fun p : B0 m => M.S p.1.1 p.1.2)) := by
    intro v _
    rw [M.repr v]
    exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk li top)]; simp

include M in
lemma fin : Module.Finite (ZMod 2) V := by
  classical
  refine ⟨⟨(B0 m).image (fun p => M.S p.1 p.2), ?_⟩⟩
  rw [eq_top_iff]; intro v _
  rw [M.repr v]
  exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span (by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨p, hp, rfl⟩))

/- parity -/
lemma S_w1 (j i : ℕ) : M.w1 * M.S j i ^ 2 = M.S (2 * j) (2 * i + 1) := by
  simp only [S, M.hodd]; ring
lemma S_w12 (j i : ℕ) : M.w1 * M.w2 * M.S j i ^ 2 = M.S (2 * j + 1) (2 * i + 1) := by
  simp only [S, M.hodd]; ring
lemma S_a (j i : ℕ) : M.w1 ^ 2 * M.S j i ^ 2 = M.S (2 * j) (2 * i + 2) + M.S (2 * j + 1) (2 * i) := by
  have h1 := M.hr (2 * i)
  have h2 := M.hodd i
  simp only [S]
  rw [h1, h2]
  linear_combination (- M.w2 ^ (2 * j + 1) * M.h (2 * i)) * M.two

lemma parA (j i : ℕ) (hji : i + (2 * j + 1) + 2 ≤ m) (f : V) : M.φ (2 * j + 1) i (M.w1 * f ^ 2) = 0 := by
  have := M.sp (LinearMap.ker (M.φ (2 * j + 1) i ∘ₗ M.sq M.w1)) ?_ f
  · exact this
  · intro j' i'
    change M.φ (2 * j + 1) i (M.w1 * M.S j' i' ^ 2) = 0
    rw [S_w1, S, M.hφ _ _ hji, if_neg (by omega)]

lemma parB (j i : ℕ) (hji : i + (2 * j) + 2 ≤ m) (f : V) : M.φ (2 * j) i (M.w1 * M.w2 * f ^ 2) = 0 := by
  have := M.sp (LinearMap.ker (M.φ (2 * j) i ∘ₗ M.sq (M.w1 * M.w2))) ?_ f
  · exact this
  · intro j' i'
    change M.φ (2 * j) i (M.w1 * M.w2 * M.S j' i' ^ 2) = 0
    rw [S_w12, S, M.hφ _ _ hji, if_neg (by omega)]

lemma split (f g : V) (H : M.w1 * f ^ 2 + M.w1 * M.w2 * g ^ 2 = 0) :
    M.w1 * f ^ 2 = 0 ∧ M.w1 * M.w2 * g ^ 2 = 0 := by
  have a : M.w1 * f ^ 2 = 0 := by
    apply M.zero_test
    intro j i hji
    rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · have := congrArg (M.φ (2 * t) i) H
      rw [map_add, M.parB t i hji, map_zero, add_zero] at this
      exact this
    · exact M.parA t i hji f
  refine ⟨a, ?_⟩
  rw [a, zero_add] at H; exact H

/- W-lemmas -/
lemma W_S (e j i : ℕ) : M.w1 * M.w2 ^ (1 + e) * M.S j i ^ 2 = M.S (2 * j + 1 + e) (2 * i + 1) := by
  simp only [S, M.hodd]; ring

lemma V0 (e p : ℕ) (hm : m = 2 * p + e) (j i : ℕ) (hp : p ≤ i + j + 1) :
    M.w1 * M.w2 ^ (1 + e) * (M.w2 ^ j * M.h i) ^ 2 = 0 := by
  have := M.W_S e j i
  rw [M.S_zero (2 * j + 1 + e) (2 * i + 1) (by omega)] at this
  exact this

lemma V1 (e p : ℕ) (hm : m = 2 * p + e) (i : ℕ) : ∀ k J, p ≤ J + k + 1 →
    M.w1 * M.w2 ^ (1 + e) * (M.w2 ^ J * (M.h i * M.h k)) ^ 2 = 0 := by
  induction i with
  | zero => intro k J hp; rw [M.h0, one_mul]; exact M.V0 e p hm J k (by omega)
  | succ i ih =>
    intro k J hp
    cases k with
    | zero => rw [M.h0, mul_one]; exact M.V0 e p hm J _ (by omega)
    | succ k =>
      rw [M.pi]
      have a := ih k (J + 1) (by omega)
      have b := M.V0 e p hm J (i + k + 2) (by omega)
      linear_combination a + b + (M.w1 * M.w2 ^ (1 + e) * M.w2 ^ (2 * J) * M.w2 * M.h i * M.h k * M.h (i + k + 2)) * M.two

lemma V2 (e p : ℕ) (hm : m = 2 * p + e) (i r : ℕ) : ∀ J, J + i + r + 2 = p →
    M.w1 * M.w2 ^ (1 + e) * (M.w2 ^ J * (M.h i * M.h (i + r))) ^ 2 =
      M.w1 * M.w2 ^ (1 + e) * (M.w2 ^ (J + i) * M.h r) ^ 2 := by
  induction i with
  | zero => intro J _; rw [M.h0]; simp
  | succ i ih =>
    intro J hp
    rw [show i + 1 + r = i + r + 1 by ring, M.pi, show J + (i + 1) = (J + 1) + i by ring]
    have a := ih (J + 1) (by omega)
    have b := M.V0 e p hm J (i + (i + r) + 2) (by omega)
    linear_combination a + b + (M.w1 * M.w2 ^ (1 + e) * M.w2 ^ (2 * J) * M.w2 * M.h i * M.h (i + r) * M.h (i + (i + r) + 2)) * M.two

lemma w2h2q : M.w2 * M.h (2 * q) = (M.h (q + 1) + M.w1 * M.h q) ^ 2 + M.w2 * M.h q ^ 2 := by
  have a := M.hr (2 * q)
  rw [M.hodd, M.heven] at a
  linear_combination -a - (M.w1 * M.h q * M.h (q + 1) + M.w1 ^ 2 * M.h q ^ 2) * M.two

lemma kill (f : V) (H : M.w1 * M.w2 * M.h (2 * q) * f ^ 2 = 0) :
    (∀ k, M.w1 * M.w2 * (f * M.h (q + k)) ^ 2 = 0) ∧
    (∀ k, k + 1 = q → M.w1 * M.w2 ^ 2 * (f * M.h k) ^ 2 = 0) := by
  have e := M.w2h2q
  obtain ⟨a, b⟩ := M.split (f * (M.h (q + 1) + M.w1 * M.h q)) (f * M.h q) (by
    linear_combination H - M.w1 * f ^ 2 * e)
  refine ⟨fun k => ?_, ?_⟩
  · induction k using Nat.twoStepInduction with
    | zero => exact b
    | one =>
      linear_combination M.w2 * a + M.w1 ^ 2 * b - (M.w1 * M.w2 * f ^ 2 * (M.w1 * M.h q * M.h (q + 1) + M.w1 ^ 2 * M.h q ^ 2)) * M.two
    | more k ih1 ih2 =>
      have := M.hr (q + k)
      rw [show q + (k + 2) = q + k + 2 by ring, this]
      rw [show q + (k + 1) = q + k + 1 by ring] at ih2
      linear_combination M.w1 ^ 2 * ih2 + M.w2 ^ 2 * ih1 + (M.w1 * M.w2 * f ^ 2 * (M.w1 * M.h (q + k + 1) * M.w2 * M.h (q + k))) * M.two
  · rintro k rfl
    have := M.hr k
    rw [this] at a
    linear_combination a - (M.w1 * f ^ 2 * (2 * M.w1 ^ 2 * M.h (k + 1) ^ 2 + 2 * M.w1 * M.w2 * M.h (k + 1) * M.h k)) * M.two

/- families -/
def F1 (p : B1 m q) : V := M.w1 ^ 2 * M.S p.1.1 p.1.2 ^ 2
def F2 (p : B2 m q) : V := M.w1 * M.w2 * M.h (2 * q) * M.S p.1.1 p.1.2 ^ 2

lemma li1 : LinearIndependent (ZMod 2) M.F1 := by
  refine li_of_dual _ (fun p => M.φ (2 * p.1.1 + 1) (2 * p.1.2)) ?_ ?_
  · rintro ⟨p, hp⟩
    have := mem_B1.1 hp
    simp only [F1]
    rw [S_a, map_add]
    simp only [S]
    rw [M.hφ _ _ (by omega), M.hφ _ _ (by omega), if_neg (by omega), if_pos ⟨rfl, rfl⟩, zero_add]
  · rintro ⟨p, hp⟩ ⟨p', hp'⟩ hne
    have := mem_B1.1 hp
    simp only [F1]
    rw [S_a, map_add]
    simp only [S]
    rw [M.hφ _ _ (by omega), M.hφ _ _ (by omega), if_neg (by omega), if_neg, zero_add]
    rintro ⟨a, b⟩
    exact hne (Subtype.ext (Prod.ext (show p'.1 = p.1 by omega) (show p'.2 = p.2 by omega)))

lemma li2 : LinearIndependent (ZMod 2) M.F2 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hf : M.w1 * M.w2 * M.h (2 * q) * (∑ p : B2 m q, c p • M.S p.1.1 p.1.2) ^ 2 = 0 := by
    have := map_sum (M.sq (M.w1 * M.w2 * M.h (2 * q))) (fun p : B2 m q => c p • M.S p.1.1 p.1.2) Finset.univ
    rw [sq_apply] at this
    rw [this, ← hc]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul]; rfl
  obtain ⟨ka, kb⟩ := M.kill _ hf
  obtain ⟨p, e, he, hm⟩ : ∃ p e, e < 2 ∧ m = 2 * p + e := ⟨m / 2, m % 2, Nat.mod_lt _ (by norm_num), by omega⟩
  have key : ∀ J, ∀ x : B2 m q, x.1.1 = J → c x = 0 := by
    intro J
    induction J using Nat.strong_induction_on with
    | _ J ih =>
      rintro ⟨⟨j, i⟩, hx⟩ hj
      simp only at hj
      subst hj
      have hx' := mem_B2.1 hx
      simp only at hx'
      obtain ⟨r, hr⟩ : ∃ r, j + i + r + 2 = p := ⟨p - 2 - j - i, by omega⟩
      have K : M.w1 * M.w2 ^ (1 + e) * ((∑ p : B2 m q, c p • M.S p.1.1 p.1.2) * M.h (i + r)) ^ 2 = 0 := by
        by_cases hq : q ≤ i + r
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq
          have := ka k
          rw [← hk] at this
          linear_combination M.w2 ^ e * this
        · have : e = 1 := by omega
          subst this
          exact kb (i + r) (by omega)
      have K2 : ∑ x : B2 m q, c x • (M.w1 * M.w2 ^ (1 + e) * (M.w2 ^ x.1.1 * (M.h x.1.2 * M.h (i + r))) ^ 2) = 0 := by
        rw [← K]
        have := map_sum (M.sq (M.w1 * M.w2 ^ (1 + e)) ∘ₗ LinearMap.mulRight (ZMod 2) (M.h (i + r)))
          (fun p : B2 m q => c p • M.S p.1.1 p.1.2) Finset.univ
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, sq_apply] at this
        rw [this]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h2 := (M.sq (M.w1 * M.w2 ^ (1 + e))).map_smul (c p) (M.S p.1.1 p.1.2 * M.h (i + r))
        rw [smul_mul_assoc]
        simp only [sq_apply] at h2
        rw [h2]; simp only [S, mul_assoc]
      have K3 := congrArg (M.φ (2 * (j + i) + 1 + e) (2 * r + 1)) K2
      rw [map_sum, map_zero, Finset.sum_eq_single ⟨(j, i), hx⟩] at K3
      · rw [map_smul, M.V2 e p hm i r j hr] at K3
        have := M.W_S e (j + i) r
        simp only [S] at this
        rw [this, M.hφ _ _ (by omega), if_pos ⟨rfl, rfl⟩] at K3
        simpa using K3
      · rintro ⟨⟨j', i'⟩, hx1⟩ _ hne
        have hx1' := mem_B2.1 hx1
        simp only at hx1'
        rcases lt_trichotomy j' j with hlt | heq | hgt
        · rw [ih j' hlt ⟨(j', i'), hx1⟩ rfl, zero_smul, map_zero]
        · subst heq
          obtain ⟨r', hr'⟩ : ∃ r', i + r = i' + r' := ⟨i + r - i', by omega⟩
          simp only
          rw [map_smul, hr', M.V2 e p hm i' r' j' (by omega)]
          have := M.W_S e (j' + i') r'
          simp only [S] at this
          rw [this, M.hφ _ _ (by omega), if_neg, smul_zero]
          rintro ⟨a, b⟩
          apply hne
          have : i' = i := by omega
          subst this; rfl
        · simp only
          rw [M.V1 e p hm i' (i + r) j' (by omega), smul_zero, map_zero]
      · simp
  intro x
  exact key _ x rfl

lemma disj : Disjoint (Submodule.span (ZMod 2) (Set.range M.F1)) (Submodule.span (ZMod 2) (Set.range M.F2)) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  apply M.zero_test
  intro j i hji
  rcases Nat.even_or_odd' i with ⟨t, rfl | rfl⟩
  · have : Submodule.span (ZMod 2) (Set.range M.F2) ≤ LinearMap.ker (M.φ j (2 * t)) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨⟨a, b⟩, hp⟩, rfl⟩
      change M.φ j (2 * t) (M.F2 _) = 0
      have e := M.w2h2q
      have : M.F2 ⟨(a, b), hp⟩ = M.sq M.w1 (M.S a b * (M.h (q + 1) + M.w1 * M.h q)) +
          M.sq (M.w1 * M.w2) (M.S a b * M.h q) := by
        simp only [F2, sq_apply]; linear_combination M.w1 * M.S a b ^ 2 * e
      rw [this, map_add]
      have g1 : ∀ v, M.φ j (2 * t) (M.sq M.w1 v) = 0 := by
        intro v
        refine M.sp (LinearMap.ker (M.φ j (2 * t) ∘ₗ M.sq M.w1)) ?_ v
        intro j' i'
        change M.φ j (2 * t) (M.w1 * M.S j' i' ^ 2) = 0
        rw [S_w1, S, M.hφ _ _ hji, if_neg (by omega)]
      have g2 : ∀ v, M.φ j (2 * t) (M.sq (M.w1 * M.w2) v) = 0 := by
        intro v
        refine M.sp (LinearMap.ker (M.φ j (2 * t) ∘ₗ M.sq (M.w1 * M.w2))) ?_ v
        intro j' i'
        change M.φ j (2 * t) (M.w1 * M.w2 * M.S j' i' ^ 2) = 0
        rw [S_w12, S, M.hφ _ _ hji, if_neg (by omega)]
      rw [g1, g2, add_zero]
    exact this hy
  · have : Submodule.span (ZMod 2) (Set.range M.F1) ≤ LinearMap.ker (M.φ j (2 * t + 1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨⟨a, b⟩, hp⟩, rfl⟩
      change M.φ j (2 * t + 1) (M.F1 _) = 0
      simp only [F1]
      rw [S_a, map_add]
      simp only [S]
      rw [M.hφ _ _ hji, M.hφ _ _ hji, if_neg (by omega), if_neg (by omega), add_zero]
    exact this hx

/- range -/
def Sp (M : Mdl V m q) : Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) (Set.range M.F1) ⊔ Submodule.span (ZMod 2) (Set.range M.F2)

lemma F1_mem (j i : ℕ) (h : q ≤ i + j) : M.w1 ^ 2 * M.S j i ^ 2 ∈ M.Sp := by
  by_cases h2 : 2 * (i + j) + 3 ≤ m
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨(j, i), mem_B1.2 ⟨h, h2⟩⟩, rfl⟩)
  · rw [S_a, M.S_zero _ _ (by omega), M.S_zero _ _ (by omega), add_zero]; exact Submodule.zero_mem _

lemma F2_mem (f : V) : M.w1 * M.w2 * M.h (2 * q) * f ^ 2 ∈ M.Sp := by
  refine M.sp (M.Sp.comap (M.sq (M.w1 * M.w2 * M.h (2 * q)))) ?_ f
  intro j i
  change M.w1 * M.w2 * M.h (2 * q) * M.S j i ^ 2 ∈ M.Sp
  by_cases h1 : 2 * j + 2 * q + 3 ≤ m
  · by_cases h2 : 2 * (i + j) + 4 ≤ m
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(j, i), mem_B2.2 ⟨h1, h2⟩⟩, rfl⟩)
    · have := M.S_w12 j i
      rw [M.S_zero (2 * j + 1) (2 * i + 1) (by omega)] at this
      have e : M.w1 * M.w2 * M.h (2 * q) * M.S j i ^ 2 = 0 := by linear_combination M.h (2 * q) * this
      rw [e]; exact Submodule.zero_mem _
  · have e : M.w1 * M.w2 * M.h (2 * q) * M.S j i ^ 2 = 0 := by
      have a := M.S_zero (2 * j + 1) (2 * q + 1) (by omega)
      have b := M.S_zero (2 * j + 2) (2 * q) (by omega)
      have c := M.hr (2 * q)
      have d := M.S_zero (2 * j + 1) (2 * q) 
      have a2 := M.S_w12 j q
      have b2 := M.S_zero (2 * j) (2 * q + 2) (by omega)
      have b3 := M.S_zero (2 * j + 1) (2 * q + 1) (by omega)
      have b4 : M.w1 * M.S (2 * j + 1) (2 * q) = 0 := by
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · have := M.S_zero (2 * j + 1) 1 (by omega)
          simp only [S, M.h1, Nat.mul_zero, M.h0] at *
          linear_combination this
        · obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
          have u := M.hr (2 * t + 1)
          have u1 := M.S_zero (2 * j + 1) (2 * (t + 1) + 1) (by omega)
          have u2 := M.S_zero (2 * j + 2) (2 * t + 1) (by omega)
          rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by ring, show 2 * t + 1 + 1 = 2 * (t + 1) by ring] at u
          simp only [S] at *
          linear_combination u1 - u2 - M.w2 ^ (2 * j + 1) * u
      simp only [S] at *
      linear_combination M.h i ^ 2 * b4
    rw [e]; exact Submodule.zero_mem _

lemma Lmem (L : Submodule (ZMod 2) V) (hL : ∀ j i, q ≤ i + j → M.S j i ∈ L) (i : ℕ) :
    ∀ k J, q ≤ k + J → M.w2 ^ J * (M.h i * M.h k) ∈ L := by
  induction i with
  | zero => intro k J h; rw [M.h0, one_mul]; exact hL _ _ h
  | succ i ih =>
    intro k J h
    cases k with
    | zero => rw [M.h0, mul_one]; exact hL _ _ (by omega)
    | succ k =>
      rw [M.pi]
      have a := ih k (J + 1) (by omega)
      have b := hL J (i + k + 2) (by omega)
      have := L.add_mem a b
      convert this using 1
      simp only [S]; ring

lemma G1 (f : V) (k : ℕ) (hk : q ≤ k) : M.w1 ^ 2 * (f * M.h k) ^ 2 ∈ M.Sp := by
  have : f * M.h k ∈ (M.Sp.comap (M.sq (M.w1 ^ 2)) : Submodule (ZMod 2) V) := by
    refine M.sp ((M.Sp.comap (M.sq (M.w1 ^ 2))).comap (LinearMap.mulRight (ZMod 2) (M.h k))) ?_ f
    intro j i
    change M.w2 ^ j * M.h i * M.h k ∈ (M.Sp.comap (M.sq (M.w1 ^ 2)) : Submodule (ZMod 2) V)
    rw [mul_assoc]
    exact M.Lmem _ (fun j i h => M.F1_mem j i h) i k j (by omega)
  exact this

lemma range_le : LinearMap.range M.Q ≤ M.Sp := by
  rintro _ ⟨v, rfl⟩
  have q1 : ∀ f, M.Q (M.w1 * f ^ 2) ∈ M.Sp := fun f => by rw [M.Q1]; exact M.G1 _ _ le_rfl
  have q2 : ∀ f, M.Q (M.w2 * f ^ 2) ∈ M.Sp := fun f => by rw [M.Q2]; exact M.F2_mem _
  have q3 : ∀ f, M.Q (M.w1 * M.w2 * f ^ 2) ∈ M.Sp := fun f => by
    rw [M.Q3]
    have a := M.G1 f (q + 1) (by omega)
    have b := M.G1 (f * M.w1) q le_rfl
    have := M.Sp.add_mem a b
    convert this using 1
    linear_combination (M.w1 ^ 2 * f ^ 2 * M.h (q + 1) * M.w1 * M.h q) * M.two
  have q0 : ∀ f, M.Q (f ^ 2) ∈ M.Sp := fun f => by rw [M.Q0]; exact Submodule.zero_mem _
  refine M.sp (M.Sp.comap M.Q) ?_ v
  intro j i
  change M.Q (M.w2 ^ j * M.h i) ∈ M.Sp
  rcases Nat.even_or_odd' j with ⟨s, rfl | rfl⟩ <;> rcases Nat.even_or_odd' i with ⟨t, rfl | rfl⟩
  · cases t with
    | zero =>
      have := q0 (M.w2 ^ s)
      rw [Nat.mul_zero, M.h0, mul_one, pow_mul']; exact this
    | succ t =>
      have e : M.w2 ^ (2 * s) * M.h (2 * (t + 1)) = (M.w2 ^ s * M.h (t + 1)) ^ 2 + M.w2 * (M.w2 ^ s * M.h t) ^ 2 := by
        rw [show 2 * (t + 1) = 2 * t + 2 by ring, M.heven]; ring
      rw [e, map_add]; exact M.Sp.add_mem (q0 _) (q2 _)
  · have e := M.S_w1 s t
    simp only [S] at e
    rw [← e]; exact q1 _
  · cases t with
    | zero =>
      have := q2 (M.w2 ^ s)
      rw [Nat.mul_zero, M.h0, mul_one]
      convert this using 2; ring
    | succ t =>
      have e : M.w2 ^ (2 * s + 1) * M.h (2 * (t + 1)) = M.w2 * (M.w2 ^ s * M.h (t + 1)) ^ 2 + (M.w2 ^ (s + 1) * M.h t) ^ 2 := by
        rw [show 2 * (t + 1) = 2 * t + 2 by ring, M.heven]; ring
      rw [e, map_add]; exact M.Sp.add_mem (q2 _) (q0 _)
  · have e := M.S_w12 s t
    simp only [S] at e
    rw [← e]; exact q3 _

lemma C1 (k : ℕ) : ∀ f, M.w1 ^ 2 * (f * M.h (q + k)) ^ 2 ∈ LinearMap.range M.Q := by
  induction k using Nat.twoStepInduction with
  | zero => intro f; exact ⟨_, M.Q1 f⟩
  | one =>
    intro f
    refine ⟨M.w1 * M.w2 * f ^ 2 + M.w1 * (f * M.w1) ^ 2, ?_⟩
    rw [map_add, M.Q3, M.Q1]
    linear_combination (M.w1 ^ 2 * f ^ 2 * (M.h (q + 1) * M.w1 * M.h q + M.w1 ^ 2 * M.h q ^ 2)) * M.two
  | more k ih1 ih2 =>
    intro f
    have := (LinearMap.range M.Q).add_mem (ih2 (f * M.w1)) (ih1 (f * M.w2))
    convert this using 1
    rw [show q + (k + 2) = q + k + 2 by ring, M.hr, show q + (k + 1) = q + k + 1 by ring]
    linear_combination (M.w1 ^ 2 * f ^ 2 * M.w1 * M.h (q + k + 1) * M.w2 * M.h (q + k)) * M.two

lemma C2 (j : ℕ) : ∀ i f, q ≤ i + j → M.w1 ^ 2 * (f * (M.w2 ^ j * M.h i)) ^ 2 ∈ LinearMap.range M.Q := by
  induction j with
  | zero =>
    intro i f h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ i by omega)
    have := M.C1 k f
    simpa using this
  | succ j ih =>
    intro i f h
    have := (LinearMap.range M.Q).add_mem (ih (i + 2) f (by omega)) (ih (i + 1) (f * M.w1) (by omega))
    convert this using 1
    rw [M.hr]
    linear_combination (- M.w1 ^ 2 * f ^ 2 * M.w2 ^ (2 * j) * (M.w1 ^ 2 * M.h (i + 1) ^ 2 + M.w1 * M.h (i + 1) * M.w2 * M.h i)) * M.two

lemma range_eq : LinearMap.range M.Q = Submodule.span (ZMod 2) (Set.range (Sum.elim M.F1 M.F2)) := by
  rw [Set.Sum.elim_range, Submodule.span_union]
  refine le_antisymm M.range_le (sup_le ?_ ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨j, i⟩, hp⟩, rfl⟩
    have := M.C2 j i 1 (mem_B1.1 hp).1
    rw [one_mul] at this; exact this
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨j, i⟩, hp⟩, rfl⟩
    exact ⟨_, M.Q2 (M.S j i)⟩

lemma rank : Module.finrank (ZMod 2) (LinearMap.range M.Q) = (B1 m q).card + (B2 m q).card := by
  rw [M.range_eq, finrank_span_eq_card (M.li1.sum_type M.li2 M.disj)]
  simp

lemma QQ (v : V) : M.Q (M.Q v) = 0 := by
  have hv : M.Q v ∈ LinearMap.range M.Q := ⟨v, rfl⟩
  rw [M.range_eq, Set.Sum.elim_range] at hv
  have : Submodule.span (ZMod 2) (Set.range M.F1 ∪ Set.range M.F2) ≤ LinearMap.ker M.Q := by
    rw [Submodule.span_le]
    rintro _ (⟨⟨⟨a, b⟩, hp⟩, rfl⟩ | ⟨⟨⟨a, b⟩, hp⟩, rfl⟩)
    · change M.Q (M.F1 _) = 0
      have e : M.F1 ⟨(a, b), hp⟩ = (M.w1 * M.S a b) ^ 2 := by simp only [F1]; ring
      rw [e, M.Q0]
    · change M.Q (M.F2 _) = 0
      have e := M.w2h2q
      have : M.F2 ⟨(a, b), hp⟩ = M.w1 * (M.S a b * (M.h (q + 1) + M.w1 * M.h q)) ^ 2 +
          M.w1 * M.w2 * (M.S a b * M.h q) ^ 2 := by
        simp only [F2]; linear_combination M.w1 * M.S a b ^ 2 * e
      rw [this, map_add, M.Q1, M.Q3]
      linear_combination (M.w1 ^ 2 * (M.S a b * (M.h (q + 1) + M.w1 * M.h q) * M.h q) ^ 2) * M.two
  exact this hv

lemma hom : Module.finrank (ZMod 2)
      (LinearMap.ker M.Q ⧸ (LinearMap.range M.Q).comap (LinearMap.ker M.Q).subtype) +
      2 * ((B1 m q).card + (B2 m q).card) = (B0 m).card := by
  have := M.fin
  have le : LinearMap.range M.Q ≤ LinearMap.ker M.Q := by
    rintro _ ⟨v, rfl⟩; exact M.QQ v
  have a := Submodule.finrank_quotient_add_finrank ((LinearMap.range M.Q).comap (LinearMap.ker M.Q).subtype)
  have b := (Submodule.comapSubtypeEquivOfLe le).finrank_eq
  have c := LinearMap.finrank_range_add_finrank_ker M.Q
  rw [M.finrankV, M.rank] at c
  rw [b, M.rank] at a
  omega

end Mdl

lemma cardB0 (m : ℕ) : 2 * (Mdl.B0 m).card = m * (m - 1) := by
  have : (Mdl.B0 m).card = ∑ j ∈ Finset.range m, (m - 1 - j) := by
    rw [Mdl.B0, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.card_filter]
    have : (Finset.range m).filter (fun i => i + j + 2 ≤ m) = Finset.range (m - 1 - j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp only [this, Finset.card_range]
  rw [this, Finset.sum_range_reflect (fun j => j) m, mul_comm, Finset.sum_range_id_mul_two]

lemma cardB1 (m q l : ℕ) (h : m = 2 * q + 2 + 2 * l ∨ m = 2 * q + 1 + 2 * l) :
    (Mdl.B1 m q).card + (Mdl.B0 (q + 1)).card = (Mdl.B0 (q + l + 1)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    rw [Finset.mem_union, Mdl.mem_B1, Mdl.mem_B0, Mdl.mem_B0]; omega
  · rw [Finset.disjoint_left]
    intro p; rw [Mdl.mem_B1, Mdl.mem_B0]; omega

lemma cardB2 (m q l r : ℕ) (h : (m = 2 * q + 2 + 2 * l ∧ r = q + 1) ∨ (m = 2 * q + 1 + 2 * l ∧ r = q)) :
    (Mdl.B2 m q).card + (Mdl.B0 r).card = (Mdl.B0 (r + l)).card := by
  have : (Mdl.B0 r).card = ((Mdl.B0 r).image (fun p => (p.1 + l, p.2))).card := by
    rw [Finset.card_image_of_injective]
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢; omega
  rw [this, ← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Mdl.mem_B2, Mdl.mem_B0, Finset.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (h1 | ⟨c, d, h1, h2, h3⟩) <;> omega
    · intro h1
      by_cases hl : a < l
      · left; omega
      · right; exact ⟨a - l, b, by omega, by omega, rfl⟩
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩
    simp only [Mdl.mem_B2, Mdl.mem_B0, Finset.mem_image, Prod.mk.injEq, Prod.exists]
    rintro h1 ⟨c, d, h1, h2, h3⟩; omega

lemma num0 (m q k : ℕ) (hm : m ≤ 2 * q + 2)
    (H : k + 2 * ((Mdl.B1 m q).card + (Mdl.B2 m q).card) = (Mdl.B0 m).card) : k = m.choose 2 := by
  have e1 : (Mdl.B1 m q).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p; rw [Mdl.mem_B1]; omega
  have e2 : (Mdl.B2 m q).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p; rw [Mdl.mem_B2]; omega
  have := cardB0 m
  rw [Nat.choose_two_right]
  omega

lemma num1 (q l e k : ℕ) (he : e ≤ 1)
    (H : k + 2 * ((Mdl.B1 (2 * q + 2 - e + 2 * l) q).card + (Mdl.B2 (2 * q + 2 - e + 2 * l) q).card) =
      (Mdl.B0 (2 * q + 2 - e + 2 * l)).card) : k = (2 * q + 2 - e).choose 2 + l := by
  have tri : ∀ n, 2 * (Mdl.B0 (n + 1)).card = (n + 1) * n := fun n => by simpa using cardB0 (n + 1)
  have tc : ∀ n, 2 * (n + 1).choose 2 = (n + 1) * n := fun n => by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]; have := tri n; omega
  interval_cases e
  · have a := cardB1 (2 * q + 2 - 0 + 2 * l) q l (Or.inl rfl)
    have b := cardB2 (2 * q + 2 - 0 + 2 * l) q l (q + 1) (Or.inl ⟨rfl, rfl⟩)
    have t1 := tri q
    have t2 := tri (q + l)
    have t3 := tri (2 * q + 1 + 2 * l)
    have t4 := tc (2 * q + 1)
    rw [show q + 1 + l = q + l + 1 by ring] at b
    rw [show 2 * q + 2 - 0 + 2 * l = 2 * q + 1 + 2 * l + 1 by omega] at *
    rw [show 2 * q + 2 - 0 = 2 * q + 1 + 1 by omega]
    zify at *
    nlinarith
  · have a := cardB1 (2 * q + 2 - 1 + 2 * l) q l (Or.inr (by omega))
    have b := cardB2 (2 * q + 2 - 1 + 2 * l) q l q (Or.inr ⟨by omega, rfl⟩)
    have t1 := tri q
    have t2 := tri (q + l)
    have t3 := tri (2 * q + 2 * l)
    have t4 := tc (2 * q)
    have t5 : 2 * (Mdl.B0 q).card + 2 * q = (q + 1) * q := by
      cases q with
      | zero => have := cardB0 0; simpa using this
      | succ q => have := tri q; nlinarith
    have t6 : 2 * (Mdl.B0 (q + l)).card + 2 * (q + l) = (q + l + 1) * (q + l) := by
      rcases q + l with _ | r
      · have := cardB0 0; simpa using this
      · have := tri r; nlinarith
    rw [show 2 * q + 2 - 1 + 2 * l = 2 * q + 2 * l + 1 by omega] at *
    rw [show 2 * q + 2 - 1 = 2 * q + 1 by omega]
    zify at *
    nlinarith
end GrQ

namespace GrQ
open MvPolynomial OMA.S_arxiv_2111_08812_c2

abbrev P := MvPolynomial (Fin 2) (ZMod 2)
abbrev A := CohBO 2

lemma ptwo : (2 : P) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) P) 2]
  exact (congrArg (algebraMap (ZMod 2) P) (show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl)).trans (map_zero _)

lemma atwo : (2 : A) = 0 := Subtype.ext ptwo

lemma xy_ne : (X 0 + X 1 : P) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ZMod 2)) h
  simp at this

lemma ms_eq (s : Multiset (Fin 2)) :
    s = Multiset.replicate (s.count 0) 0 + Multiset.replicate (s.count 1) 1 := by
  refine Multiset.ext.2 fun a => ?_
  fin_cases a <;> simp [Multiset.count_replicate]

lemma hsymm_sum (k : ℕ) :
    hsymm (Fin 2) (ZMod 2) k = ∑ i ∈ Finset.range (k + 1), (X 0 : P) ^ i * X 1 ^ (k - i) := by
  have card : ∀ s : Sym (Fin 2) k, s.1.count 0 + s.1.count 1 = k := by
    intro s
    have h := congrArg Multiset.card (ms_eq s.1)
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, s.2] at h
    exact h.symm
  rw [hsymm]
  refine Finset.sum_bij' (fun s _ => s.1.count 0)
    (fun i hi => (⟨Multiset.replicate i 0 + Multiset.replicate (k - i) 1, by
      have := Finset.mem_range.1 hi
      simp; omega⟩ : Sym (Fin 2) k)) ?_ ?_ ?_ ?_ ?_
  · intro s _; rw [Finset.mem_range]; have := card s; omega
  · intro i _; exact Finset.mem_univ _
  · intro s _
    apply Subtype.ext
    have := card s
    conv_rhs => rw [ms_eq s.1]
    simp only
    rw [show k - s.1.count 0 = s.1.count 1 by omega]
  · intro i _
    simp [Multiset.count_replicate]
  · intro s _
    have := card s
    conv_lhs => rw [ms_eq s.1]
    rw [show k - s.1.count 0 = s.1.count 1 by omega]
    simp

lemma h2 (k : ℕ) : (X 0 + X 1 : P) * hsymm (Fin 2) (ZMod 2) k = X 0 ^ (k + 1) + X 1 ^ (k + 1) := by
  have := (Commute.all (X 0 : P) (X 1)).geom_sum₂_mul (k + 1)
  rw [hsymm_sum]
  simp only [Nat.add_sub_cancel] at this
  linear_combination this + (X 1 * (∑ i ∈ Finset.range (k + 1), (X 0 : P) ^ i * X 1 ^ (k - i)) - X 1 ^ (k + 1)) * ptwo

lemma e2 : esymm (Fin 2) (ZMod 2) 2 = (X 0 * X 1 : P) := by
  rw [esymm, show Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} from by decide]
  simp [Fin.prod_univ_two]

noncomputable def W1 : A := dualSW 2 1
noncomputable def W2 : A := ⟨esymm (Fin 2) (ZMod 2) 2, esymm_isSymmetric _ _ _⟩

lemma W1c : (W1 : P) = X 0 + X 1 := by
  change hsymm (Fin 2) (ZMod 2) 1 = _
  rw [hsymm_one]; simp [Fin.sum_univ_two]
lemma W2c : (W2 : P) = X 0 * X 1 := e2

lemma dh0 : dualSW 2 0 = 1 := Subtype.ext (hsymm_zero _ _)

lemma dhr (k : ℕ) : dualSW 2 (k + 2) = W1 * dualSW 2 (k + 1) + W2 * dualSW 2 k := by
  apply Subtype.ext
  change hsymm (Fin 2) (ZMod 2) (k + 2) = (W1 : P) * hsymm (Fin 2) (ZMod 2) (k + 1) + (W2 : P) * hsymm (Fin 2) (ZMod 2) k
  rw [W1c, W2c]
  apply mul_left_cancel₀ xy_ne
  have a := h2 k
  have b := h2 (k + 1)
  have c := h2 (k + 2)
  linear_combination c - (X 0 + X 1) * b - X 0 * X 1 * a - (X 0 * X 1 * (X 0 ^ (k + 1) + X 1 ^ (k + 1))) * ptwo

lemma Dx (n q : ℕ) (hq : 2 ^ (n + 1) = 2 * q + 2) (i : Fin 2) :
    milnorD n 2 (X i) = X i ^ (2 * q + 2) := by
  rw [milnorD, mkDerivation_X, hq]

lemma frob (n q : ℕ) (hq : 2 ^ (n + 1) = 2 * q + 2) :
    (X 0 : P) ^ (2 * q + 2) + X 1 ^ (2 * q + 2) = (X 0 + X 1) ^ (2 * q + 2) := by
  rw [← hq, add_pow_char_pow]

lemma Dh (n q : ℕ) (hq : 2 ^ (n + 1) = 2 * q + 2) (k : ℕ) :
    milnorD n 2 (hsymm (Fin 2) (ZMod 2) k) =
      (X 0 + X 1) ^ (2 * q + 1) * hsymm (Fin 2) (ZMod 2) k + ((k + 1 : ℕ) : P) * hsymm (Fin 2) (ZMod 2) (k + 2 * q + 1) := by
  apply mul_left_cancel₀ xy_ne
  have a := congrArg (milnorD n 2) (h2 k)
  have c := h2 (k + 2 * q + 1)
  have f := frob n q hq
  rw [Derivation.leibniz, map_add, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow,
    Dx n q hq, Dx n q hq] at a
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at a
  linear_combination a - ((k + 1 : ℕ) : P) * c - hsymm (Fin 2) (ZMod 2) k * f
    - (hsymm (Fin 2) (ZMod 2) k * (X 0 + X 1) ^ (2 * q + 2)) * ptwo

lemma Qcoe (n : ℕ) (f : A) : ((milnorQ n 2 f : A) : P) = milnorD n 2 (f : P) := rfl

lemma Qmul (n : ℕ) (f g : A) : milnorQ n 2 (f * g) = f * milnorQ n 2 g + g * milnorQ n 2 f := by
  apply Subtype.ext
  rw [Qcoe]
  change milnorD n 2 ((f : P) * (g : P)) = (f : P) * milnorD n 2 (g : P) + (g : P) * milnorD n 2 (f : P)
  rw [Derivation.leibniz]; rfl

lemma Qh (n q : ℕ) (hq : 2 ^ (n + 1) = 2 * q + 2) (k : ℕ) :
    milnorQ n 2 (dualSW 2 k) = W1 ^ (2 * q + 1) * dualSW 2 k + ((k + 1 : ℕ) : A) * dualSW 2 (k + 2 * q + 1) := by
  apply Subtype.ext
  rw [Qcoe]
  have := Dh n q hq k
  rw [← W1c] at this
  exact this

lemma Wh (n q : ℕ) (hq : 2 ^ n = q + 1) : W1 ^ q = dualSW 2 q := by
  induction n generalizing q with
  | zero => obtain rfl : q = 0 := by simpa using hq
            rw [pow_zero, dh0]
  | succ n ih =>
    obtain ⟨r, hr⟩ : ∃ r, 2 ^ n = r + 1 := ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; omega⟩
    have : q = 2 * r + 1 := by rw [pow_succ] at hq; omega
    subst this
    rw [(sqh atwo W1 W2 (dualSW 2) dh0 rfl dhr r).1, ← ih r hr]; ring

lemma QW1 (n q : ℕ) (hq : 2 ^ n = q + 1) : milnorQ n 2 W1 = W1 ^ 2 * dualSW 2 q ^ 2 := by
  have hq' : 2 ^ (n + 1) = 2 * q + 2 := by rw [pow_succ]; omega
  rw [← Wh n q hq]
  apply Subtype.ext
  rw [Qcoe]
  change _ = (W1 : P) ^ 2 * ((W1 : P) ^ q) ^ 2
  rw [W1c, map_add, Dx n q hq', Dx n q hq', frob n q hq']; ring

lemma QW2 (n q : ℕ) (hq : 2 ^ n = q + 1) : milnorQ n 2 W2 = W1 * W2 * dualSW 2 (2 * q) := by
  have hq' : 2 ^ (n + 1) = 2 * q + 2 := by rw [pow_succ]; omega
  apply Subtype.ext
  rw [Qcoe]
  change _ = (W1 : P) * (W2 : P) * hsymm (Fin 2) (ZMod 2) (2 * q)
  rw [W1c, W2c, Derivation.leibniz, Dx n q hq', Dx n q hq']
  simp only [smul_eq_mul]
  linear_combination - X 0 * X 1 * h2 (2 * q)

lemma factor {K M N L : Type*} [Field K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L] [Module K M]
    [Module K N] [Module K L] (p : M →ₗ[K] N) (hp : Function.Surjective p) (c : M →ₗ[K] L)
    (h : LinearMap.ker p ≤ LinearMap.ker c) : ∃ φ : N →ₗ[K] L, ∀ a, φ (p a) = c a := by
  refine ⟨(LinearMap.ker p).liftQ c h ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap, fun a => ?_⟩
  have : (p.quotKerEquivOfSurjective hp).symm (p a) = Submodule.Quotient.mk a := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
  rfl

lemma mon (a b : ℕ) : (X 0 ^ a * X 1 ^ b : P) = monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

lemma mon_eq (a b c d : ℕ) : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = Finsupp.single 0 c + Finsupp.single 1 d)
    ↔ a = c ∧ b = d := by
  rw [DFunLike.ext_iff, Fin.forall_fin_two]; simp

noncomputable def cf (j i : ℕ) : A →ₗ[ZMod 2] ZMod 2 :=
  lcoeff (ZMod 2) (Finsupp.single (0 : Fin 2) (i + j + 1) + Finsupp.single 1 j) ∘ₗ
    LinearMap.mulLeft (ZMod 2) (X 0 + X 1 : P) ∘ₗ (symmetricSubalgebra (Fin 2) (ZMod 2)).val.toLinearMap

lemma cf_apply (j i : ℕ) (f : A) : cf j i f =
    coeff (Finsupp.single (0 : Fin 2) (i + j + 1) + Finsupp.single 1 j) ((X 0 + X 1 : P) * (f : P)) := rfl

lemma cf_S (j i j' i' : ℕ) : cf j i (W2 ^ j' * dualSW 2 i') = if j' = j ∧ i' = i then 1 else 0 := by
  rw [cf_apply]
  have : (X 0 + X 1 : P) * ((W2 ^ j' * dualSW 2 i' : A) : P) =
      X 0 ^ (i' + j' + 1) * X 1 ^ j' + X 0 ^ j' * X 1 ^ (i' + j' + 1) := by
    change (X 0 + X 1 : P) * ((W2 : P) ^ j' * hsymm (Fin 2) (ZMod 2) i') = _
    rw [W2c]
    linear_combination (X 0 * X 1) ^ j' * h2 i'
  rw [this, mon, mon, coeff_add, coeff_monomial, coeff_monomial]
  simp only [mon_eq]
  rw [if_neg (show ¬ (j' = i + j + 1 ∧ i' + j' + 1 = j) by omega), add_zero]
  congr 1
  apply propext; omega

lemma cf_J (m j i : ℕ) (h : i + j + 2 ≤ m) (f : A) (hf : f ∈ relIdeal 2 m) : cf j i f = 0 := by
  have key : (X 0 + X 1 : P) * (f : P) ∈ Ideal.span {(X 0 : P) ^ m, X 1 ^ m} := by
    unfold relIdeal at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      change (X 0 + X 1 : P) * hsymm (Fin 2) (ZMod 2) k ∈ _
      rw [h2]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show m ≤ k + 1 by omega)
      rw [ht, pow_add, pow_add]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    | zero => simp
    | add x y _ _ hx hy =>
      have := Ideal.add_mem _ hx hy
      rw [← mul_add] at this; exact this
    | smul a x _ hx =>
      have := Ideal.mul_mem_left _ (a : P) hx
      convert this using 1
      change (X 0 + X 1 : P) * ((a : P) * (x : P)) = _
      ring
  rw [cf_apply]
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 key
  rw [← hab, coeff_add, X_pow_eq_monomial, X_pow_eq_monomial, coeff_mul_monomial', coeff_mul_monomial',
    if_neg, if_neg, add_zero]
  · intro hle
    have := hle 1
    simp at this; omega
  · intro hle
    have := hle 0
    simp at this; omega

lemma gen (U : Submodule (ZMod 2) A) (hU : ∀ j i : ℕ, W2 ^ j * dualSW 2 i ∈ U) (v : A) : v ∈ U := by
  set L : Submodule (ZMod 2) A := Submodule.span (ZMod 2) (Set.range fun p : ℕ × ℕ => W2 ^ p.1 * dualSW 2 p.2) with hL
  have hS : ∀ j i, W2 ^ j * dualSW 2 i ∈ L := fun j i => Submodule.subset_span ⟨(j, i), rfl⟩
  have LU : L ≤ U := by
    rw [hL, Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hU _ _
  have c1 : L ≤ L.comap (LinearMap.mulLeft (ZMod 2) W1) := by
    conv_lhs => rw [hL]
    rw [Submodule.span_le]
    rintro _ ⟨⟨j, i⟩, rfl⟩
    change W1 * (W2 ^ j * dualSW 2 i) ∈ L
    cases i with
    | zero =>
      have := hS j 1
      convert this using 1
      rw [dh0, show dualSW 2 1 = W1 from rfl]; ring
    | succ i =>
      have := L.sub_mem (hS j (i + 2)) (hS (j + 1) i)
      convert this using 1
      rw [dhr]; ring
  have c2 : L ≤ L.comap (LinearMap.mulLeft (ZMod 2) W2) := by
    conv_lhs => rw [hL]
    rw [Submodule.span_le]
    rintro _ ⟨⟨j, i⟩, rfl⟩
    change W2 * (W2 ^ j * dualSW 2 i) ∈ L
    have := hS (j + 1) i
    convert this using 1
    ring
  apply LU
  obtain ⟨p, rfl⟩ := esymmAlgHom_fin_surjective (ZMod 2) (le_refl 2) v
  induction p using MvPolynomial.induction_on with
  | C a =>
    have := L.smul_mem a (hS 0 0)
    convert this using 1
    rw [dh0, pow_zero, one_mul, ← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, mul_comm]
    fin_cases i
    · have e : esymmAlgHom (Fin 2) (ZMod 2) 2 (X 0) = W1 := by
        rw [esymmAlgHom, aeval_X]
        apply Subtype.ext
        rw [W1c]
        change esymm (Fin 2) (ZMod 2) 1 = _
        rw [esymm_one]; simp [Fin.sum_univ_two]
      have := c1 hp
      simp only [Fin.zero_eta]
      rw [e]; exact this
    · have e : esymmAlgHom (Fin 2) (ZMod 2) 2 (X 1) = W2 := by
        rw [esymmAlgHom, aeval_X]; rfl
      have := c2 hp
      simp only [Fin.mk_one]
      rw [e]; exact this

noncomputable abbrev pr (m : ℕ) : A →ₐ[ZMod 2] CohGr 2 m := Ideal.Quotient.mkₐ (ZMod 2) (relIdeal 2 m)

lemma pr_surj (m : ℕ) : Function.Surjective (pr m) := Ideal.Quotient.mkₐ_surjective _ _

lemma pr_zero (m : ℕ) (f : A) : pr m f = 0 ↔ f ∈ relIdeal 2 m := Ideal.Quotient.eq_zero_iff_mem

lemma Q_J (n q : ℕ) (hq : 2 ^ (n + 1) = 2 * q + 2) (m : ℕ) (f : A) (hf : f ∈ relIdeal 2 m) :
    milnorQ n 2 f ∈ relIdeal 2 m := by
  have hf' := hf
  unfold relIdeal at hf'
  induction hf' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Qh n q hq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, hk, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k + 2 * q + 1, by omega, rfl⟩))
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y hx hy ihx ihy => rw [map_add]; exact Ideal.add_mem _ (ihx hx) (ihy hy)
  | smul a x hx ih =>
    rw [smul_eq_mul, Qmul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ih hx)) (Ideal.mul_mem_right _ _ hx)

lemma Qsq (n : ℕ) (g : A) : milnorQ n 2 (g ^ 2) = 0 := by
  rw [pow_two, Qmul]
  linear_combination (g * milnorQ n 2 g) * atwo

lemma exists_model (n q : ℕ) (hq : 2 ^ n = q + 1) (m : ℕ) :
    ∃ M : Mdl (CohGr 2 m) m q, ∀ a, M.Q (pr m a) = pr m (milnorQ n 2 a) := by
  have hq' : 2 ^ (n + 1) = 2 * q + 2 := by rw [pow_succ]; omega
  obtain ⟨Q, hQ⟩ := factor (pr m).toLinearMap (pr_surj m) ((pr m).toLinearMap ∘ₗ milnorQ n 2) (by
    intro f hf
    have hf' : pr m f = 0 := hf
    rw [pr_zero] at hf'
    change pr m (milnorQ n 2 f) = 0
    rw [pr_zero]; exact Q_J n q hq' m f hf')
  have hQ' : ∀ a, Q (pr m a) = pr m (milnorQ n 2 a) := hQ
  have hφ : ∀ j i, ∃ φ : CohGr 2 m →ₗ[ZMod 2] ZMod 2, i + j + 2 ≤ m → ∀ a, φ (pr m a) = cf j i a := by
    intro j i
    by_cases h : i + j + 2 ≤ m
    · obtain ⟨φ, h1⟩ := factor (pr m).toLinearMap (pr_surj m) (cf j i) (by
        intro f hf
        have hf' : pr m f = 0 := hf
        rw [pr_zero] at hf'
        exact cf_J m j i h f hf')
      exact ⟨φ, fun _ a => h1 a⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose φ hφ using hφ
  have sq2 : ∀ f : A, W2 * dualSW 2 (2 * q) * f ^ 2 =
      (dualSW 2 (q + 1) + W1 * dualSW 2 q) ^ 2 * f ^ 2 + W2 * dualSW 2 q ^ 2 * f ^ 2 := by
    intro f
    have a := dhr (2 * q)
    obtain ⟨b, c⟩ := sqh atwo W1 W2 (dualSW 2) dh0 rfl dhr q
    rw [b, c] at a
    linear_combination -f ^ 2 * a - f ^ 2 * (W1 * dualSW 2 q * dualSW 2 (q + 1) + W1 ^ 2 * dualSW 2 q ^ 2) * atwo
  refine ⟨{ w1 := pr m W1, w2 := pr m W2, h := fun k => pr m (dualSW 2 k), h0 := ?_, h1 := rfl, hr := ?_, hz := ?_,
            sp := ?_, φ := φ, hφ := ?_, Q := Q, Q0 := ?_, Q1 := ?_, Q2 := ?_, Q3 := ?_ }, hQ'⟩
  · simp only [dh0, map_one]
  · intro k; simp only [dhr, map_add, map_mul]
  · intro k hk; rw [pr_zero]; exact Ideal.subset_span ⟨k, hk, rfl⟩
  · intro U hU v
    obtain ⟨a, rfl⟩ := pr_surj m v
    refine gen (U.comap (pr m).toLinearMap) (fun j i => ?_) a
    change pr m (W2 ^ j * dualSW 2 i) ∈ U
    rw [map_mul, map_pow]; exact hU j i
  · intro j i h j' i'
    rw [← map_pow, ← map_mul, hφ j i h, cf_S]
  · intro f
    obtain ⟨g, rfl⟩ := pr_surj m f
    rw [← map_pow, hQ', Qsq, map_zero]
  · intro f
    obtain ⟨g, rfl⟩ := pr_surj m f
    simp only [← map_pow, ← map_mul, hQ']
    congr 1
    rw [Qmul, Qsq, QW1 n q hq]; ring
  · intro f
    obtain ⟨g, rfl⟩ := pr_surj m f
    simp only [← map_pow, ← map_mul, hQ']
    congr 1
    rw [Qmul, Qsq, QW2 n q hq]; ring
  · intro f
    obtain ⟨g, rfl⟩ := pr_surj m f
    simp only [← map_pow, ← map_mul, ← map_add, hQ']
    congr 1
    rw [Qmul, Qsq, Qmul, QW2 n q hq, QW1 n q hq]
    linear_combination W1 ^ 2 * sq2 g + (g ^ 2 * W2 * W1 ^ 2 * dualSW 2 q ^ 2) * atwo

lemma kQ_eq (n q : ℕ) (hq : 2 ^ n = q + 1) (m : ℕ) :
    kQ n 2 m + 2 * ((Mdl.B1 m q).card + (Mdl.B2 m q).card) = (Mdl.B0 m).card := by
  obtain ⟨M, hM⟩ := exists_model n q hq m
  have hZ : cocycles n 2 m = LinearMap.ker M.Q := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      change M.Q (pr m a) = 0
      rw [hM]; exact ha
    · intro hv
      obtain ⟨a, rfl⟩ := pr_surj m v
      refine ⟨a, ?_, rfl⟩
      have hv' : M.Q (pr m a) = 0 := hv
      rw [hM] at hv'; exact hv'
  have hB : coboundaries n 2 m = LinearMap.range M.Q := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨pr m a, hM a⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨a, rfl⟩ := pr_surj m w
      exact ⟨a, (hM a).symm⟩
  rw [← M.hom, kQ]
  unfold QHomology
  rw [hZ, hB]

lemma final :
    (∀ n m : ℕ, m ≤ 2 ^ (n + 1) → kQ n 2 m = m.choose 2) ∧
    (∀ n ε l : ℕ, ε ≤ 1 →
      kQ n 2 (2 ^ (n + 1) - ε + 2 * l) = predictedRank n 2 ε l ∧
      predictedRank n 2 ε l = (2 ^ (n + 1) - ε).choose 2 + l) := by
  have hq : ∀ n, ∃ q, 2 ^ n = q + 1 := fun n =>
    ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; omega⟩
  constructor
  · intro n m hm
    obtain ⟨q, hq⟩ := hq n
    rw [pow_succ] at hm
    exact num0 m q _ (by omega) (kQ_eq n q hq m)
  · intro n e l he
    obtain ⟨q, hq⟩ := hq n
    have hq' : 2 ^ (n + 1) = 2 * q + 2 := by rw [pow_succ]; omega
    have hp : predictedRank n 2 e l = (2 ^ (n + 1) - e).choose 2 + l := by
      simp [predictedRank, Finset.sum_range_succ]
    refine ⟨?_, hp⟩
    rw [hp, hq']
    exact num1 q l e _ he (kQ_eq n q hq _)
end GrQ

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08812_c2.main := GrQ.final
