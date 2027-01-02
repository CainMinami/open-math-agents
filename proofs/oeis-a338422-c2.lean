import OMAStatements.S_oeis_a338422_c2
import Mathlib

/-!
Proof of oeis-a338422-c2. Source of the argument: the author's own; the entry https://oeis.org/A338422 states the
formulas as a conjecture without proof.

Idea. If lines from three of the four points meet in a point, eliminating the point gives a relation p = i q between
integer polynomials in the squares a, b, c of the directions. When 8 does not divide n, a field automorphism fixes
a, b, c and sends i to -i, so q = (a - c)(1 - b) = 0, and the common point lies on a diagonal of the square. So off the
diagonals each intersection belongs to exactly one pair of points, and the intersections are counted by lattice points
in triangles; the points on the diagonals and the ends of the rays on the limiting circle are counted directly.
-/

open Real
open OMA.S_oeis_a338422_c2 (point dir ray nodes vertices)

namespace A338422


/-- triangle count -/
lemma triT (m : ℕ) : 2 * ((Finset.range m).sigma (fun i => Finset.range (m - i))).card = m * (m + 1) := by
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [mul_add, ih]; ring

lemma tri1 (S : Finset (ℤ × ℤ)) (a b : ℤ) (m : ℕ)
    (h : ∀ p : ℤ × ℤ, p ∈ S ↔ p.1 ≤ a ∧ b ≤ p.2 ∧ (a - p.1) + (p.2 - b) < m) :
    2 * S.card = m * (m + 1) := by
  rw [← triT m]
  congr 1
  refine Finset.card_bij' (fun p _ => (⟨(a - p.1).toNat, (p.2 - b).toNat⟩ : Σ _ : ℕ, ℕ))
    (fun q _ => (a - q.1, b + q.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have := (h p).1 hp
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    rw [h]
    simp only
    omega
  · intro p hp
    have := (h p).1 hp
    ext <;> simp only <;> omega
  · rintro ⟨x, y⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    have h1 : (a - (a - (x:ℤ))).toNat = x := by omega
    have h2 : (b + (y:ℤ) - b).toNat = y := by omega
    simp only [h1, h2]

lemma tri2 (S : Finset (ℤ × ℤ)) (a b : ℤ) (m : ℕ)
    (h : ∀ p : ℤ × ℤ, p ∈ S ↔ a ≤ p.1 ∧ p.2 ≤ b ∧ (p.1 - a) + (b - p.2) < m) :
    2 * S.card = m * (m + 1) := by
  rw [← triT m]
  congr 1
  refine Finset.card_bij' (fun p _ => (⟨(p.1 - a).toNat, (b - p.2).toNat⟩ : Σ _ : ℕ, ℕ))
    (fun q _ => (a + q.1, b - q.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have := (h p).1 hp
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    rw [h]
    simp only
    omega
  · intro p hp
    have := (h p).1 hp
    ext <;> simp only <;> omega
  · rintro ⟨x, y⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    have h1 : (a + (x:ℤ) - a).toNat = x := by omega
    have h2 : (b - (b - (y:ℤ))).toNat = y := by omega
    simp only [h1, h2]

lemma lineC (S : Finset (ℤ × ℤ)) (f : ℤ → ℤ × ℤ) (hf : Function.Injective f) (lo hi : ℤ)
    (h : ∀ p : ℤ × ℤ, p ∈ S ↔ ∃ i, lo ≤ i ∧ i ≤ hi ∧ f i = p) :
    S.card = (hi + 1 - lo).toNat := by
  rw [← Int.card_Icc, ← Finset.card_image_of_injective _ hf]
  congr 1
  ext p
  rw [h]
  simp [Finset.mem_Icc, and_assoc]

lemma excl2 {α : Type*} (S : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (S.filter (fun p => ¬ P p ∧ ¬ Q p)).card + (S.filter P).card + (S.filter Q).card
      = S.card + (S.filter (fun p => P p ∧ Q p)).card := by
  classical
  simp only [Finset.card_filter, Finset.card_eq_sum_ones S]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h1 : P p <;> by_cases h2 : Q p <;> simp [h1, h2]

noncomputable def box (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n

noncomputable def S1 (n : ℕ) : Finset (ℤ × ℤ) := (box n).filter
  (fun p => -(n:ℤ) < 8 * p.1 ∧ 8 * p.1 < 3 * n ∧ -(3 * (n:ℤ)) < 8 * p.2 ∧ 8 * p.2 < n ∧ (n:ℤ) < 4 * (p.1 - p.2))
noncomputable def S2 (n : ℕ) : Finset (ℤ × ℤ) := (box n).filter
  (fun p => 3 * (n:ℤ) < 8 * p.1 ∧ 8 * p.1 < 7 * n ∧ (n:ℤ) < 8 * p.2 ∧ 8 * p.2 < 5 * n ∧ 4 * (p.1 - p.2) < (n:ℤ))
noncomputable def L1 (n : ℕ) : Finset (ℤ × ℤ) := (S1 n).filter (fun p => ¬ p.1 = 0 ∧ ¬ p.2 = 0)
noncomputable def L2 (n : ℕ) : Finset (ℤ × ℤ) := (S2 n).filter (fun p => ¬ 2 * p.1 = (n:ℤ) ∧ ¬ 2 * p.2 = (n:ℤ))
noncomputable def L (n : ℕ) : Finset (ℤ × ℤ) := L1 n ∪ L2 n

noncomputable def U1 (n : ℕ) : Finset (ℤ × ℤ) := (box n).filter
  (fun p => 0 < 2 * p.1 ∧ 2 * p.1 < n ∧ -(n:ℤ) < 2 * p.2 ∧ 2 * p.2 < 0 ∧ (n:ℤ) < 2 * (p.1 - p.2))
noncomputable def U2 (n : ℕ) : Finset (ℤ × ℤ) := (box n).filter
  (fun p => -(n:ℤ) < 2 * p.1 ∧ 2 * p.1 < 0 ∧ 0 < 2 * p.2 ∧ 2 * p.2 < n ∧ (n:ℤ) < 2 * (p.2 - p.1))
noncomputable def M1 (n : ℕ) : Finset (ℤ × ℤ) := (U1 n).filter (fun p => ¬ p.1 + p.2 = 0)
noncomputable def M2 (n : ℕ) : Finset (ℤ × ℤ) := (U2 n).filter (fun p => ¬ p.1 + p.2 = 0)
noncomputable def M (n : ℕ) : Finset (ℤ × ℤ) := M1 n ∪ M2 n
noncomputable def T (n : ℕ) : Finset ℤ := (Finset.Icc (-(n:ℤ)) n).filter (fun j => (n:ℤ) < 2 * j ∧ 4 * j < 3 * n)

lemma L1_card (n : ℕ) (hn : 3 ≤ n) (h8 : ¬ 8 ∣ n) :
    ∃ m u : ℕ, (m:ℤ) = 2 * ((3 * n - 1) / 8) - n / 4 ∧ (u:ℤ) = (3 * n - 1) / 8 - n / 4 ∧
      2 * (L1 n).card + 4 * u = m * (m + 1) := by
  refine ⟨(2 * ((3 * (n:ℤ) - 1) / 8) - n / 4).toNat, ((3 * (n:ℤ) - 1) / 8 - n / 4).toNat, by omega, by omega, ?_⟩
  have h1 := tri1 (S1 n) ((3 * (n:ℤ) - 1) / 8) (-((3 * (n:ℤ) - 1) / 8))
    (2 * ((3 * (n:ℤ) - 1) / 8) - n / 4).toNat (by
      intro p
      simp only [S1, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega)
  have h2 := excl2 (S1 n) (fun p => p.1 = 0) (fun p => p.2 = 0)
  have h3 : ((S1 n).filter (fun p => p.1 = 0 ∧ p.2 = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [S1, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    omega
  have h4 := lineC ((S1 n).filter (fun p => p.1 = 0)) (fun i => (0, -i))
    (by intro a b h; simpa using h) (n / 4 + 1) ((3 * (n:ℤ) - 1) / 8) (by
      intro p
      simp only [S1, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro h
        refine ⟨-p.2, by omega, by omega, ?_⟩
        ext <;> simp only <;> omega
      · rintro ⟨i, h1, h2, rfl⟩
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try dsimp only) <;> omega)
  have h5 := lineC ((S1 n).filter (fun p => p.2 = 0)) (fun i => (i, 0))
    (by intro a b h; simpa using h) (n / 4 + 1) ((3 * (n:ℤ) - 1) / 8) (by
      intro p
      simp only [S1, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro h
        refine ⟨p.1, by omega, by omega, ?_⟩
        ext <;> simp only <;> omega
      · rintro ⟨i, h1, h2, rfl⟩
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try dsimp only) <;> omega)
  rw [h3, h4, h5] at h2
  rw [← h1]
  unfold L1
  omega

/- L2 : m = W' - J' + L' + 1, J' = 3n/8+1, L' = (5n-1)/8, W' = (n-1)/4 -/
lemma L2_card (n : ℕ) (hn : 3 ≤ n) (h8 : ¬ 8 ∣ n) :
    ∃ m v w : ℕ, (m:ℤ) = ((n:ℤ) - 1) / 4 - 3 * n / 8 + (5 * n - 1) / 8 ∧
      (v:ℤ) = (if n % 2 = 0 then (5 * (n:ℤ) - 1) / 8 - n / 4 else 0) ∧ (w = if n % 2 = 0 then 1 else 0) ∧
      2 * (L2 n).card + 4 * v = m * (m + 1) + 2 * w := by
  have h1 := tri2 (S2 n) (3 * (n:ℤ) / 8 + 1) ((5 * (n:ℤ) - 1) / 8)
    (((n:ℤ) - 1) / 4 - 3 * n / 8 + (5 * n - 1) / 8).toNat (by
      intro p
      simp only [S2, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega)
  have h2 := excl2 (S2 n) (fun p => 2 * p.1 = (n:ℤ)) (fun p => 2 * p.2 = (n:ℤ))
  by_cases he : n % 2 = 0
  · refine ⟨(((n:ℤ) - 1) / 4 - 3 * n / 8 + (5 * n - 1) / 8).toNat, ((5 * (n:ℤ) - 1) / 8 - n / 4).toNat, 1,
      by omega, by rw [if_pos he]; omega, by rw [if_pos he], ?_⟩
    have h3 : ((S2 n).filter (fun p => 2 * p.1 = (n:ℤ) ∧ 2 * p.2 = (n:ℤ))).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨((n:ℤ) / 2, (n:ℤ) / 2), ?_⟩
      ext p
      simp only [S2, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        Prod.ext_iff]
      omega
    have h4 := lineC ((S2 n).filter (fun p => 2 * p.1 = (n:ℤ))) (fun i => ((n:ℤ) / 2, i))
      (by intro a b h; simpa using h) (n / 4 + 1) ((5 * (n:ℤ) - 1) / 8) (by
        intro p
        simp only [S2, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        constructor
        · intro h
          refine ⟨p.2, by omega, by omega, ?_⟩
          ext <;> simp only <;> omega
        · rintro ⟨i, h1, h2, rfl⟩
          refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try dsimp only) <;> omega)
    have h5 := lineC ((S2 n).filter (fun p => 2 * p.2 = (n:ℤ))) (fun i => ((n:ℤ) - i, (n:ℤ) / 2))
      (by intro a b h; simpa using h) (n / 4 + 1) ((5 * (n:ℤ) - 1) / 8) (by
        intro p
        simp only [S2, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        constructor
        · intro h
          refine ⟨(n:ℤ) - p.1, by omega, by omega, ?_⟩
          ext <;> simp only <;> omega
        · rintro ⟨i, h1, h2, rfl⟩
          refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try dsimp only) <;> omega)
    rw [h3, h4, h5] at h2
    rw [← h1]
    unfold L2
    omega
  · refine ⟨(((n:ℤ) - 1) / 4 - 3 * n / 8 + (5 * n - 1) / 8).toNat, 0, 0,
      by omega, by rw [if_neg he]; rfl, by rw [if_neg he], ?_⟩
    have h3 : ((S2 n).filter (fun p => 2 * p.1 = (n:ℤ) ∧ 2 * p.2 = (n:ℤ))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _; omega
    have h4 : ((S2 n).filter (fun p => 2 * p.1 = (n:ℤ))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _; omega
    have h5 : ((S2 n).filter (fun p => 2 * p.2 = (n:ℤ))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _; omega
    rw [h3, h4, h5] at h2
    rw [← h1]
    unfold L2
    omega

lemma filt_neg {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    (S.filter (fun p => ¬ P p)).card + (S.filter P).card = S.card := by
  rw [add_comm]; exact Finset.card_filter_add_card_filter_not P

lemma M1_card (n : ℕ) (hn : 3 ≤ n) :
    ∃ m u : ℕ, (m:ℤ) = 2 * (((n:ℤ) - 1) / 2) - n / 2 ∧ (u:ℤ) = ((n:ℤ) - 1) / 2 - n / 4 ∧
      2 * (M1 n).card + 2 * u = m * (m + 1) := by
  refine ⟨(2 * (((n:ℤ) - 1) / 2) - n / 2).toNat, (((n:ℤ) - 1) / 2 - n / 4).toNat, by omega, by omega, ?_⟩
  have h1 := tri1 (U1 n) (((n:ℤ) - 1) / 2) (-(((n:ℤ) - 1) / 2)) (2 * (((n:ℤ) - 1) / 2) - n / 2).toNat (by
      intro p
      simp only [U1, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega)
  have h2 := filt_neg (U1 n) (fun p => p.1 + p.2 = 0)
  have h4 := lineC ((U1 n).filter (fun p => p.1 + p.2 = 0)) (fun i => (i, -i))
    (by intro a b h; simpa using h) (n / 4 + 1) (((n:ℤ) - 1) / 2) (by
      intro p
      simp only [U1, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro h
        refine ⟨p.1, by omega, by omega, ?_⟩
        ext <;> simp only <;> omega
      · rintro ⟨i, h1, h2, rfl⟩
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try dsimp only) <;> omega)
  rw [h4] at h2
  rw [← h1]
  unfold M1
  omega

lemma M2_card (n : ℕ) (hn : 3 ≤ n) :
    ∃ m u : ℕ, (m:ℤ) = 2 * (((n:ℤ) - 1) / 2) - n / 2 ∧ (u:ℤ) = ((n:ℤ) - 1) / 2 - n / 4 ∧
      2 * (M2 n).card + 2 * u = m * (m + 1) := by
  refine ⟨(2 * (((n:ℤ) - 1) / 2) - n / 2).toNat, (((n:ℤ) - 1) / 2 - n / 4).toNat, by omega, by omega, ?_⟩
  have h1 := tri2 (U2 n) (-(((n:ℤ) - 1) / 2)) ((((n:ℤ) - 1) / 2)) (2 * (((n:ℤ) - 1) / 2) - n / 2).toNat (by
      intro p
      simp only [U2, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega)
  have h2 := filt_neg (U2 n) (fun p => p.1 + p.2 = 0)
  have h4 := lineC ((U2 n).filter (fun p => p.1 + p.2 = 0)) (fun i => (-i, i))
    (by intro a b h; simpa using h) (n / 4 + 1) (((n:ℤ) - 1) / 2) (by
      intro p
      simp only [U2, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro h
        refine ⟨p.2, by omega, by omega, ?_⟩
        ext <;> simp only <;> omega
      · rintro ⟨i, h1, h2, rfl⟩
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try dsimp only) <;> omega)
  rw [h4] at h2
  rw [← h1]
  unfold M2
  omega

lemma T_card (n : ℕ) (hn : 3 ≤ n) : ((T n).card : ℤ) = (3 * (n:ℤ) - 1) / 4 - n / 2 := by
  have : T n = Finset.Icc ((n:ℤ) / 2 + 1) ((3 * (n:ℤ) - 1) / 4) := by
    ext j
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [this, Int.card_Icc]
  omega

/-- the total count -/
lemma total (n : ℕ) (hn : 3 ≤ n) (h8 : ¬ 8 ∣ n) (N : ℕ)
    (hN : N = 4 + (if n % 2 = 0 then 1 else 0) + 4 * (T n).card + 4 * (L n).card + 2 * (M n).card
      + 4 * (if n % 2 = 0 then n - 1 else n)) :
      (n % 4 = 2 → 2 * (N : ℤ) = 3 * (n : ℤ) ^ 2 - 6 * n + 18) ∧
      (n % 4 = 3 → 2 * (N : ℤ) = 3 * (n : ℤ) ^ 2 + 6 * n + 3) ∧
      (n % 8 = 1 → 2 * (N : ℤ) = 3 * (n : ℤ) ^ 2 + 6 * n + 7) ∧
      (n % 8 = 4 → 2 * (N : ℤ) = 3 * (n : ℤ) ^ 2 - 10 * n + 34) ∧
      (n % 8 = 5 → 2 * (N : ℤ) = 3 * (n : ℤ) ^ 2 + 6 * n + 23) := by
  have hL : (L n).card = (L1 n).card + (L2 n).card := by
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [L1, L2, S1, S2, Finset.mem_filter] at h1 h2
    omega
  have hM : (M n).card = (M1 n).card + (M2 n).card := by
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [M1, M2, U1, U2, Finset.mem_filter] at h1 h2
    omega
  obtain ⟨m1, u1, a1, a2, a3⟩ := L1_card n hn h8
  obtain ⟨m2, v, w, b1, b2, b3, b4⟩ := L2_card n hn h8
  obtain ⟨m3, u3, c1, c2, c3⟩ := M1_card n hn
  obtain ⟨m4, u4, d1, d2, d3⟩ := M2_card n hn
  have e1 := T_card n hn
  have key : 2 * (N:ℤ) = 8 + (if n % 2 = 0 then 2 else 0) + 8 * (T n).card
      + 4 * ((m1:ℤ) * (m1 + 1) - 4 * u1) + 4 * ((m2:ℤ) * (m2 + 1) + 2 * w - 4 * v)
      + 2 * ((m3:ℤ) * (m3 + 1) - 2 * u3) + 2 * ((m4:ℤ) * (m4 + 1) - 2 * u4)
      + 8 * (if n % 2 = 0 then (n:ℤ) - 1 else n) := by
    have a3' : 2 * ((L1 n).card : ℤ) + 4 * u1 = m1 * (m1 + 1) := by exact_mod_cast a3
    have b4' : 2 * ((L2 n).card : ℤ) + 4 * v = m2 * (m2 + 1) + 2 * w := by exact_mod_cast b4
    have c3' : 2 * ((M1 n).card : ℤ) + 2 * u3 = m3 * (m3 + 1) := by exact_mod_cast c3
    have d3' : 2 * ((M2 n).card : ℤ) + 2 * u4 = m4 * (m4 + 1) := by exact_mod_cast d3
    rw [hN, hL, hM]
    split_ifs with h
    · push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
      linarith
    · push_cast
      linarith
  rw [key]
  clear key a3 b4 c3 d3 hL hM hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have he : n % 2 = 0 := by omega
    rw [if_pos he] at b2 b3 ⊢
    rw [if_pos he]
    obtain ⟨q, hq | hq⟩ : ∃ q : ℕ, n = 8 * q + 2 ∨ n = 8 * q + 6 := ⟨n / 8, by omega⟩
    · have r1 : (m1:ℤ) = 4 * q := by omega
      have r2 : (u1:ℤ) = q := by omega
      have r3 : (m2:ℤ) = 4 * q + 1 := by omega
      have r4 : (v:ℤ) = 3 * q + 1 := by omega
      have r5 : (m3:ℤ) = 4 * q - 1 := by omega
      have r6 : (u3:ℤ) = 2 * q := by omega
      have r7 : (m4:ℤ) = 4 * q - 1 := by omega
      have r8 : (u4:ℤ) = 2 * q := by omega
      have r9 : ((T n).card:ℤ) = 2 * q := by omega
      have r0 : (n:ℤ) = 8 * q + 2 := by omega
      rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r0, b3]; push_cast; ring
    · have r1 : (m1:ℤ) = 4 * q + 3 := by omega
      have r2 : (u1:ℤ) = q + 1 := by omega
      have r3 : (m2:ℤ) = 4 * q + 2 := by omega
      have r4 : (v:ℤ) = 3 * q + 2 := by omega
      have r5 : (m3:ℤ) = 4 * q + 1 := by omega
      have r6 : (u3:ℤ) = 2 * q + 1 := by omega
      have r7 : (m4:ℤ) = 4 * q + 1 := by omega
      have r8 : (u4:ℤ) = 2 * q + 1 := by omega
      have r9 : ((T n).card:ℤ) = 2 * q + 1 := by omega
      have r0 : (n:ℤ) = 8 * q + 6 := by omega
      rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r0, b3]; push_cast; ring
  · intro h
    have he : ¬ n % 2 = 0 := by omega
    rw [if_neg he] at b2 b3 ⊢
    rw [if_neg he]
    obtain ⟨q, hq | hq⟩ : ∃ q : ℕ, n = 8 * q + 3 ∨ n = 8 * q + 7 := ⟨n / 8, by omega⟩
    · have r1 : (m1:ℤ) = 4 * q + 2 := by omega
      have r2 : (u1:ℤ) = q + 1 := by omega
      have r3 : (m2:ℤ) = 4 * q := by omega
      have r5 : (m3:ℤ) = 4 * q + 1 := by omega
      have r6 : (u3:ℤ) = 2 * q + 1 := by omega
      have r7 : (m4:ℤ) = 4 * q + 1 := by omega
      have r8 : (u4:ℤ) = 2 * q + 1 := by omega
      have r9 : ((T n).card:ℤ) = 2 * q + 1 := by omega
      have r0 : (n:ℤ) = 8 * q + 3 := by omega
      rw [r1, r2, r3, b2, r5, r6, r7, r8, r9, r0, b3]; push_cast; ring
    · have r1 : (m1:ℤ) = 4 * q + 3 := by omega
      have r2 : (u1:ℤ) = q + 1 := by omega
      have r3 : (m2:ℤ) = 4 * q + 3 := by omega
      have r5 : (m3:ℤ) = 4 * q + 3 := by omega
      have r6 : (u3:ℤ) = 2 * q + 2 := by omega
      have r7 : (m4:ℤ) = 4 * q + 3 := by omega
      have r8 : (u4:ℤ) = 2 * q + 2 := by omega
      have r9 : ((T n).card:ℤ) = 2 * q + 2 := by omega
      have r0 : (n:ℤ) = 8 * q + 7 := by omega
      rw [r1, r2, r3, b2, r5, r6, r7, r8, r9, r0, b3]; push_cast; ring
  · intro h
    have he : ¬ n % 2 = 0 := by omega
    rw [if_neg he] at b2 b3 ⊢
    rw [if_neg he]
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 8 * q + 1 := ⟨n / 8, by omega⟩
    have r1 : (m1:ℤ) = 4 * q := by omega
    have r2 : (u1:ℤ) = q := by omega
    have r3 : (m2:ℤ) = 4 * q := by omega
    have r5 : (m3:ℤ) = 4 * q := by omega
    have r6 : (u3:ℤ) = 2 * q := by omega
    have r7 : (m4:ℤ) = 4 * q := by omega
    have r8 : (u4:ℤ) = 2 * q := by omega
    have r9 : ((T n).card:ℤ) = 2 * q := by omega
    have r0 : (n:ℤ) = 8 * q + 1 := by omega
    rw [r1, r2, r3, b2, r5, r6, r7, r8, r9, r0, b3]; push_cast; ring
  · intro h
    have he : n % 2 = 0 := by omega
    rw [if_pos he] at b2 b3 ⊢
    rw [if_pos he]
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 8 * q + 4 := ⟨n / 8, by omega⟩
    have r1 : (m1:ℤ) = 4 * q + 1 := by omega
    have r2 : (u1:ℤ) = q := by omega
    have r3 : (m2:ℤ) = 4 * q + 1 := by omega
    have r4 : (v:ℤ) = 3 * q + 1 := by omega
    have r5 : (m3:ℤ) = 4 * q := by omega
    have r6 : (u3:ℤ) = 2 * q := by omega
    have r7 : (m4:ℤ) = 4 * q := by omega
    have r8 : (u4:ℤ) = 2 * q := by omega
    have r9 : ((T n).card:ℤ) = 2 * q := by omega
    have r0 : (n:ℤ) = 8 * q + 4 := by omega
    rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r0, b3]; push_cast; ring
  · intro h
    have he : ¬ n % 2 = 0 := by omega
    rw [if_neg he] at b2 b3 ⊢
    rw [if_neg he]
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 8 * q + 5 := ⟨n / 8, by omega⟩
    have r1 : (m1:ℤ) = 4 * q + 1 := by omega
    have r2 : (u1:ℤ) = q := by omega
    have r3 : (m2:ℤ) = 4 * q + 3 := by omega
    have r5 : (m3:ℤ) = 4 * q + 2 := by omega
    have r6 : (u3:ℤ) = 2 * q + 1 := by omega
    have r7 : (m4:ℤ) = 4 * q + 2 := by omega
    have r8 : (u4:ℤ) = 2 * q + 1 := by omega
    have r9 : ((T n).card:ℤ) = 2 * q + 1 := by omega
    have r0 : (n:ℤ) = 8 * q + 5 := by omega
    rw [r1, r2, r3, b2, r5, r6, r7, r8, r9, r0, b3]; push_cast; ring


/-- Galois lemma: an integer relation between 4m-th roots of unity squared and I, m odd, splits. -/
lemma galois (m : ℕ) (hm : m % 2 = 1) (a b c : ℂ) (ha : a ^ (4 * m) = 1) (hb : b ^ (4 * m) = 1)
    (hc : c ^ (4 * m) = 1)
    (h : (a ^ 2 + b ^ 2) * (a ^ 2 + c ^ 2 - 2) - (a ^ 2 - c ^ 2) * (a ^ 2 - 1)
      = Complex.I * ((a ^ 2 - c ^ 2) * (1 - b ^ 2))) :
    (a ^ 2 - c ^ 2) * (1 - b ^ 2) = 0 := by
  have hm0 : 4 * m ≠ 0 := by omega
  haveI : NeZero (4 * m) := ⟨hm0⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((4 * m : ℕ) : ℂ)) with hζ
  have hp : IsPrimitiveRoot ζ (4 * m) := Complex.isPrimitiveRoot_exp _ hm0
  have hmC : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have hI : ζ ^ m = Complex.I := by
    rw [hζ, ← Complex.exp_nat_mul]
    have : (m : ℂ) * (2 * Real.pi * Complex.I / ((4 * m : ℕ) : ℂ)) = Real.pi / 2 * Complex.I := by
      push_cast
      field_simp
      ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  have h2 : ζ ^ (2 * m) = -1 := by
    rw [mul_comm, pow_mul, hI, Complex.I_sq]
  have hneg : ζ ^ (1 + 2 * m) = -ζ := by rw [pow_add, h2]; ring
  have hp' : IsPrimitiveRoot (-ζ) (4 * m) := by
    rw [← hneg]
    apply hp.pow_of_coprime
    have h1 : Nat.Coprime (1 + 2 * m) 4 := by
      have : Nat.Coprime (1 + 2 * m) (2 ^ 2) := Nat.Coprime.pow_right 2 (by
        rw [Nat.coprime_comm]; exact Nat.coprime_two_left.2 ⟨m, by ring⟩)
      simpa using this
    have h3 : Nat.Coprime (1 + 2 * m) m := by
      rw [Nat.coprime_add_mul_right_left]; exact Nat.coprime_one_left m
    exact Nat.Coprime.mul_right h1 h3
  obtain ⟨i, -, rfl⟩ := hp.eq_pow_of_pow_eq_one ha
  obtain ⟨j, -, rfl⟩ := hp.eq_pow_of_pow_eq_one hb
  obtain ⟨k, -, rfl⟩ := hp.eq_pow_of_pow_eq_one hc
  let P : Polynomial ℤ :=
    ((.X ^ i) ^ 2 + (.X ^ j) ^ 2) * ((.X ^ i) ^ 2 + (.X ^ k) ^ 2 - 2) - ((.X ^ i) ^ 2 - (.X ^ k) ^ 2) * ((.X ^ i) ^ 2 - 1)
      - .X ^ m * (((.X ^ i) ^ 2 - (.X ^ k) ^ 2) * (1 - (.X ^ j) ^ 2))
  have e1 : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_one, map_ofNat]
    rw [hI, h]; ring
  have e2 : Polynomial.aeval (-ζ) P = 0 := by
    have hd : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd (hp.isIntegral (by omega)) e1
    have hc1 := Polynomial.cyclotomic_eq_minpoly hp (by omega)
    have hc2 := Polynomial.cyclotomic_eq_minpoly hp' (by omega)
    rw [← hc1, hc2] at hd
    obtain ⟨Q, hQ⟩ := hd
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  have ev : ∀ i : ℕ, ((-ζ) ^ i) ^ 2 = (ζ ^ i) ^ 2 := by
    intro i; rw [← pow_mul, ← pow_mul, mul_comm, pow_mul, pow_mul, neg_sq]
  have od : (-ζ) ^ m = -Complex.I := by
    rw [Odd.neg_pow (Nat.odd_iff.2 hm), hI]
  simp only [P, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_one, map_ofNat, ev, od] at e2
  have e3 : (2 * Complex.I) * (((ζ ^ i) ^ 2 - (ζ ^ k) ^ 2) * (1 - (ζ ^ j) ^ 2)) = 0 := by
    linear_combination e2 - h
  exact (mul_eq_zero.1 e3).resolve_left (by simp)

noncomputable def e (n : ℕ) (j : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / n)
noncomputable def th (n : ℕ) (j : ℤ) : ℝ := 2 * π * j / n

lemma e_eq (n : ℕ) (j : ℤ) : e n j = ⟨cos (th n j), sin (th n j)⟩ := by
  have : (2 * Real.pi * Complex.I * j / n : ℂ) = (th n j : ℝ) * Complex.I := by
    unfold th; push_cast; ring
  rw [e, this, Complex.exp_mul_I]
  apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma e_re (n : ℕ) (j : ℤ) : (e n j).re = cos (th n j) := by rw [e_eq]
lemma e_im (n : ℕ) (j : ℤ) : (e n j).im = sin (th n j) := by rw [e_eq]

lemma e_pow (n : ℕ) (hn : 0 < n) (j : ℤ) : e n j ^ n = 1 := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [e, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  exact ⟨j, by field_simp⟩

lemma e_conj (n : ℕ) (j : ℤ) : e n j * (starRingEnd ℂ) (e n j) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_apply, e_re, e_im]
  have := sin_sq_add_cos_sq (th n j)
  norm_cast
  nlinarith

/-- angle comparison -/
lemma th_lt (n : ℕ) (hn : 0 < n) (a b j : ℤ) (hb : 0 < b) (h : b * j < a * n) : th n j < 2 * π * a / b := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h' : (b:ℝ) * j < a * n := by exact_mod_cast h
  unfold th
  rw [div_lt_div_iff₀ hn' hb']
  nlinarith [pi_pos]

lemma lt_th (n : ℕ) (hn : 0 < n) (a b j : ℤ) (hb : 0 < b) (h : a * n < b * j) : 2 * π * a / b < th n j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h' : (a:ℝ) * n < b * j := by exact_mod_cast h
  unfold th
  rw [div_lt_div_iff₀ hb' hn']
  nlinarith [pi_pos]

lemma th_sub (n : ℕ) (j l : ℤ) : th n (j - l) = th n j - th n l := by
  unfold th; push_cast; ring
lemma th_add (n : ℕ) (j l : ℤ) : th n (j + l) = th n j + th n l := by
  unfold th; push_cast; ring

lemma th_shift (n : ℕ) (hn : 0 < n) (j k : ℤ) : th n (j - n * k) = th n j - k * (2 * π) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold th; push_cast; field_simp

lemma e_shift (n : ℕ) (hn : 0 < n) (j k : ℤ) : e n (j - n * k) = e n j := by
  rw [e_eq, e_eq, th_shift n hn, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

lemma e_inj (n : ℕ) (hn : 0 < n) (j k : ℤ) (h : e n j = e n k) : ∃ i : ℤ, j - k = i * n := by
  have h1 : cos (th n j) = cos (th n k) := by rw [← e_re, ← e_re, h]
  have h2 : sin (th n j) = sin (th n k) := by rw [← e_im, ← e_im, h]
  have h3 : cos (th n (j - k)) = 1 := by
    rw [th_sub, cos_sub, h1, h2]; nlinarith [sin_sq_add_cos_sq (th n k)]
  obtain ⟨i, hi⟩ := (cos_eq_one_iff _).1 h3
  refine ⟨i, ?_⟩
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold th at hi
  have h4 : ((j - k : ℤ) : ℝ) = i * n := by
    have : (2 * π) * ((i:ℝ) * n) = (2 * π) * ((j - k : ℤ) : ℝ) := by
      field_simp at hi
      linear_combination 2 * π * hi
    exact (mul_left_cancel₀ (by positivity) this).symm
  exact_mod_cast h4

/-- positive multiples of unit vectors agree only for the same index in a window -/
lemma idx_inj (n : ℕ) (hn : 0 < n) (j k : ℤ) (hjk : |j - k| < n) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (h : (t:ℂ) * e n j = s * e n k) : j = k := by
  have h1 : t = s := by
    have a1 : t * cos (th n j) = s * cos (th n k) := by
      have := congrArg Complex.re h; simpa [e_re] using this
    have a2 : t * sin (th n j) = s * sin (th n k) := by
      have := congrArg Complex.im h; simpa [e_im] using this
    have a3 : t ^ 2 = s ^ 2 := by
      have b1 := sin_sq_add_cos_sq (th n j)
      have b2 := sin_sq_add_cos_sq (th n k)
      calc t ^ 2 = (t * cos (th n j)) ^ 2 + (t * sin (th n j)) ^ 2 := by linear_combination (-t^2) * b1
        _ = s ^ 2 := by rw [a1, a2]; linear_combination (s^2) * b2
    nlinarith
  subst h1
  have h2 : e n j = e n k := mul_left_cancel₀ (by exact_mod_cast ht.ne') h
  obtain ⟨i, hi⟩ := e_inj n hn j k h2
  have : i = 0 := by
    by_contra hi0
    have : (n:ℤ) ≤ |i * n| := by
      rw [abs_mul, Nat.abs_cast]
      have : 1 ≤ |i| := Int.one_le_abs hi0
      nlinarith
    rw [← hi] at this; omega
  rw [this] at hi; omega

/-- no ray makes an angle of 45 degrees with a diagonal -/
lemma no45 (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (j : ℤ) : cos (th n j) ^ 2 ≠ sin (th n j) ^ 2 := by
  intro h
  have h1 : cos (2 * th n j) = 0 := by rw [cos_two_mul']; linarith
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 h1
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : ((8 * j : ℤ) : ℝ) = ((2 * k + 1) * n : ℤ) := by
    have h3 : π * ((8 * j : ℤ) : ℝ) = π * ((2 * k + 1) * n : ℤ) := by
      unfold th at hk
      field_simp at hk
      push_cast
      linear_combination π * hk
    exact mul_left_cancel₀ pi_ne_zero h3
  have h4 : 8 * j = (2 * k + 1) * n := by exact_mod_cast h2
  have h5 : (8:ℤ) ∣ (2 * k + 1) * n := ⟨j, h4.symm⟩
  have h6 : IsCoprime (8:ℤ) (2 * k + 1) := by
    have : IsCoprime ((2:ℤ) ^ 3) (2 * k + 1) := IsCoprime.pow_left ⟨-k, 1, by ring⟩
    simpa using this
  have h7 := h6.dvd_of_dvd_mul_left h5
  exact h8 (by exact_mod_cast h7)

lemma exists_odd (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) : ∃ m : ℕ, m % 2 = 1 ∧ n ∣ 4 * m := by
  have : n % 2 = 1 ∨ n % 4 = 2 ∨ n % 8 = 4 := by omega
  rcases this with h | h | h
  · exact ⟨n, h, ⟨4, by ring⟩⟩
  · exact ⟨n / 2, by omega, ⟨2, by omega⟩⟩
  · exact ⟨n / 4, by omega, ⟨1, by omega⟩⟩

noncomputable def pt (k : Fin 4) : ℂ := Complex.I ^ (k : ℕ)

def On (n : ℕ) (k : Fin 4) (X : ℂ) : Prop := ∃ j : ℤ, ∃ t : ℝ, 0 < t ∧ X = pt k * (1 + t * e n j)

lemma conc0 (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (X : ℂ) (h0 : On n 0 X) (h1 : On n 1 X) (h2 : On n 2 X)
    (hre : X.re ≠ 0) (him : X.im ≠ 0) : False := by
  obtain ⟨j0, t0, ht0, e0⟩ := h0
  obtain ⟨j1, t1, ht1, e1⟩ := h1
  obtain ⟨j2, t2, ht2, e2⟩ := h2
  simp only [pt, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two, Complex.I_sq] at e0 e1 e2
  set w := (starRingEnd ℂ) X with hw
  have c0 := e_conj n j0
  have c1 := e_conj n j1
  have c2 := e_conj n j2
  have w0 : w = 1 + t0 * (starRingEnd ℂ) (e n j0) := by rw [hw, e0]; simp
  have w1 : w = -Complex.I * (1 + t1 * (starRingEnd ℂ) (e n j1)) := by rw [hw, e1]; simp
  have w2 : w = -1 * (1 + t2 * (starRingEnd ℂ) (e n j2)) := by rw [hw, e2]; simp
  set a := e n j0
  set b := e n j1
  set c := e n j2
  have r0 : X - 1 = a ^ 2 * (w - 1) := by rw [e0, w0]; linear_combination (-(t0:ℂ) * a) * c0
  have r1 : X - Complex.I = - b ^ 2 * (w + Complex.I) := by
    rw [e1, w1]; linear_combination (-(t1:ℂ) * b * Complex.I) * c1
  have r2 : X + 1 = c ^ 2 * (w + 1) := by rw [e2, w2]; linear_combination ((t2:ℂ) * c) * c2
  have s1 : (a ^ 2 + b ^ 2) * w = Complex.I - b ^ 2 * Complex.I - 1 + a ^ 2 := by linear_combination r1 - r0
  have s2 : (a ^ 2 - c ^ 2) * w = a ^ 2 + c ^ 2 - 2 := by linear_combination r2 - r0
  obtain ⟨m, hm, ⟨d, hd⟩⟩ := exists_odd n hn h8
  have pw : ∀ j, e n j ^ (4 * m) = 1 := by intro j; rw [hd, pow_mul, e_pow n hn, one_pow]
  have g := galois m hm a b c (pw _) (pw _) (pw _) (by
    linear_combination (-(a ^ 2 + b ^ 2)) * s2 + (a ^ 2 - c ^ 2) * s1)
  rcases mul_eq_zero.1 g with g | g
  · have a1 : a ^ 2 = 1 := by
      rw [g] at s2
      have : c ^ 2 = a ^ 2 := by linear_combination -g
      rw [this] at s2
      linear_combination (-1/2) * s2
    rw [a1] at r0
    apply him
    have := congrArg Complex.im r0
    simp [hw] at this
    linarith
  · have b1 : b ^ 2 = 1 := by linear_combination -g
    rw [b1] at r1
    apply hre
    have := congrArg Complex.re r1
    simp [hw] at this
    linarith

/-! signs -/
lemma s2ne : (0:ℝ) < √2 / 2 := by positivity

lemma sg1 (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : -(n:ℤ) < 8 * j) (h2 : 8 * j < 3 * n) :
    0 < cos (th n j) + sin (th n j) := by
  have a1 := lt_th n hn (-1) 8 j (by norm_num) (by linarith)
  have a2 := th_lt n hn 3 8 j (by norm_num) (by linarith)
  push_cast at a1 a2
  have h : 0 < sin (th n j + π / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [sin_add, cos_pi_div_four, sin_pi_div_four] at h
  nlinarith [s2ne]

lemma sg2 (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : 3 * (n:ℤ) < 8 * j) (h2 : 8 * j < 7 * n) :
    cos (th n j) + sin (th n j) < 0 := by
  have a1 := lt_th n hn 3 8 j (by norm_num) (by linarith)
  have a2 := th_lt n hn 7 8 j (by norm_num) (by linarith)
  push_cast at a1 a2
  have h : 0 < sin (th n j + π / 4 - π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [sin_sub_pi, sin_add, cos_pi_div_four, sin_pi_div_four] at h
  nlinarith [s2ne]

lemma sg3 (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : -(3 * (n:ℤ)) < 8 * j) (h2 : 8 * j < n) :
    sin (th n j) - cos (th n j) < 0 := by
  have a1 := lt_th n hn (-3) 8 j (by norm_num) (by linarith)
  have a2 := th_lt n hn 1 8 j (by norm_num) (by linarith)
  push_cast at a1 a2
  have h : 0 < cos (th n j + π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [cos_add, cos_pi_div_four, sin_pi_div_four] at h
  nlinarith [s2ne]

lemma sg4 (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : (n:ℤ) < 8 * j) (h2 : 8 * j < 5 * n) :
    0 < sin (th n j) - cos (th n j) := by
  have a1 := lt_th n hn 1 8 j (by norm_num) (by linarith)
  have a2 := th_lt n hn 5 8 j (by norm_num) (by linarith)
  push_cast at a1 a2
  have h : 0 < sin (th n j - π / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [sin_sub, cos_pi_div_four, sin_pi_div_four] at h
  nlinarith [s2ne]

/-- quarter values -/
lemma th_eq (n : ℕ) (hn : 0 < n) (a b j : ℤ) (hb : 0 < b) (h : b * j = a * n) : th n j = 2 * π * a / b := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h' : (b:ℝ) * j = a * n := by exact_mod_cast h
  unfold th
  rw [div_eq_div_iff hn' hb']
  linear_combination 2 * π * h'

lemma le_th (n : ℕ) (hn : 0 < n) (a b j : ℤ) (hb : 0 < b) (h : a * n ≤ b * j) : 2 * π * a / b ≤ th n j := by
  rcases h.lt_or_eq with h | h
  · exact (lt_th n hn a b j hb h).le
  · exact (th_eq n hn a b j hb h.symm).ge
lemma th_le (n : ℕ) (hn : 0 < n) (a b j : ℤ) (hb : 0 < b) (h : b * j ≤ a * n) : th n j ≤ 2 * π * a / b := by
  rcases h.lt_or_eq with h | h
  · exact (th_lt n hn a b j hb h).le
  · exact (th_eq n hn a b j hb h).le

lemma cpos (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : -(n:ℤ) < 4 * j) (h2 : 4 * j < n) : 0 < cos (th n j) := by
  have a1 := lt_th n hn (-1) 4 j (by norm_num) (by linarith)
  have a2 := th_lt n hn 1 4 j (by norm_num) (by linarith)
  push_cast at a1 a2
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
lemma cnn (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : -(n:ℤ) ≤ 4 * j) (h2 : 4 * j ≤ n) : 0 ≤ cos (th n j) := by
  have a1 := le_th n hn (-1) 4 j (by norm_num) (by linarith)
  have a2 := th_le n hn 1 4 j (by norm_num) (by linarith)
  push_cast at a1 a2
  exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
lemma cneg (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : (n:ℤ) < 4 * j) (h2 : 4 * j < 3 * n) : cos (th n j) < 0 := by
  have a1 := lt_th n hn 1 4 j (by norm_num) (by linarith)
  have a2 := th_lt n hn 3 4 j (by norm_num) (by linarith)
  push_cast at a1 a2
  exact cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
lemma cnp (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : (n:ℤ) ≤ 4 * j) (h2 : 4 * j ≤ 3 * n) : cos (th n j) ≤ 0 := by
  have a1 := le_th n hn 1 4 j (by norm_num) (by linarith)
  have a2 := th_le n hn 3 4 j (by norm_num) (by linarith)
  push_cast at a1 a2
  exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
lemma cnn' (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : 3 * (n:ℤ) ≤ 4 * j) (h2 : 4 * j ≤ 4 * n) : 0 ≤ cos (th n j) := by
  have := cnn n hn (j - n * 1) (by linarith) (by linarith)
  rwa [th_shift n hn, cos_sub_int_mul_two_pi] at this

lemma spos (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : 0 < j) (h2 : 2 * j < n) : 0 < sin (th n j) := by
  have a1 := lt_th n hn 0 2 j (by norm_num) (by linarith)
  have a2 := th_lt n hn 1 2 j (by norm_num) (by linarith)
  push_cast at a1 a2
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
lemma snn (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : 0 ≤ j) (h2 : 2 * j ≤ n) : 0 ≤ sin (th n j) := by
  have a1 := le_th n hn 0 2 j (by norm_num) (by linarith)
  have a2 := th_le n hn 1 2 j (by norm_num) (by linarith)
  push_cast at a1 a2
  exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
lemma th_neg (n : ℕ) (j : ℤ) : th n (-j) = - th n j := by unfold th; push_cast; ring
lemma sneg (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : j < 0) (h2 : -(n:ℤ) < 2 * j) : sin (th n j) < 0 := by
  have := spos n hn (-j) (by linarith) (by linarith)
  rw [th_neg, sin_neg] at this; linarith
lemma snp (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : j ≤ 0) (h2 : -(n:ℤ) ≤ 2 * j) : sin (th n j) ≤ 0 := by
  have := snn n hn (-j) (by linarith) (by linarith)
  rw [th_neg, sin_neg] at this; linarith
lemma sneg' (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : (n:ℤ) < 2 * j) (h2 : j < n) : sin (th n j) < 0 := by
  have := sneg n hn (j - n * 1) (by linarith) (by linarith)
  rwa [th_shift n hn, sin_sub_int_mul_two_pi] at this
lemma spos' (n : ℕ) (hn : 0 < n) (j : ℤ) (h1 : 2 * j < -(n:ℤ)) (h2 : -(n:ℤ) < j) : 0 < sin (th n j) := by
  have := sneg' n hn (-j) (by linarith) (by linarith)
  rw [th_neg, sin_neg] at this; linarith

lemma window (n : ℕ) (hn : 0 < n) (c j : ℤ) :
    ∃ k : ℤ, c * n ≤ 8 * (j - n * k) ∧ 8 * (j - n * k) < (c + 8) * n := by
  refine ⟨(8 * j - c * n) / (8 * n), ?_, ?_⟩
  · have h1 := Int.emod_nonneg (8 * j - c * n) (show (8 * (n:ℤ)) ≠ 0 by omega)
    have h2 := Int.emod_add_mul_ediv (8 * j - c * n) (8 * (n:ℤ))
    linarith
  · have h1 := Int.emod_lt_of_pos (8 * j - c * n) (show 0 < (8 * (n:ℤ)) by omega)
    have h2 := Int.emod_add_mul_ediv (8 * j - c * n) (8 * (n:ℤ))
    linarith

lemma On0 (n : ℕ) (X : ℂ) : On n 0 X ↔ ∃ j : ℤ, ∃ t : ℝ, 0 < t ∧ X.re = 1 + t * cos (th n j) ∧ X.im = t * sin (th n j) := by
  unfold On
  refine exists_congr fun j => exists_congr fun t => and_congr_right fun _ => ?_
  rw [Complex.ext_iff]
  simp [pt, e_re, e_im]

lemma On1 (n : ℕ) (X : ℂ) : On n 1 X ↔ ∃ j : ℤ, ∃ t : ℝ, 0 < t ∧ X.re = - (t * sin (th n j)) ∧ X.im = 1 + t * cos (th n j) := by
  unfold On
  refine exists_congr fun j => exists_congr fun t => and_congr_right fun _ => ?_
  rw [Complex.ext_iff]
  simp [pt, e_re, e_im]

lemma On2 (n : ℕ) (X : ℂ) : On n 2 X ↔ ∃ j : ℤ, ∃ t : ℝ, 0 < t ∧ X.re = -1 - t * cos (th n j) ∧ X.im = - (t * sin (th n j)) := by
  unfold On
  refine exists_congr fun j => exists_congr fun t => and_congr_right fun _ => ?_
  rw [Complex.ext_iff]
  simp [pt, e_re, e_im, Complex.I_sq]
  intro _
  constructor <;> intro h <;> linarith

lemma idx_inj' (n : ℕ) (hn : 0 < n) (j k : ℤ) (hjk : |j - k| < n) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (h1 : t * cos (th n j) = s * cos (th n k)) (h2 : t * sin (th n j) = s * sin (th n k)) : j = k := by
  apply idx_inj n hn j k hjk t s ht hs
  rw [Complex.ext_iff]
  simp [e_re, e_im, h1, h2]

/-! adjacent pairs -/
noncomputable def F (n : ℕ) (p : ℤ × ℤ) : ℂ :=
  ⟨(cos (th n p.1) + sin (th n p.1)) * sin (th n p.2) / cos (th n (p.1 - p.2)),
    (sin (th n p.2) - cos (th n p.2)) * sin (th n p.1) / cos (th n (p.1 - p.2))⟩

lemma F_spec (n : ℕ) (hn : 0 < n) (p : ℤ × ℤ) (hp : p ∈ L n) :
    (F n p).re ≠ 0 ∧ (F n p).im ≠ 0 ∧
    (∃ t : ℝ, 0 < t ∧ (F n p).re = 1 + t * cos (th n p.1) ∧ (F n p).im = t * sin (th n p.1)) ∧
    (∃ t : ℝ, 0 < t ∧ (F n p).re = - (t * sin (th n p.2)) ∧ (F n p).im = 1 + t * cos (th n p.2)) := by
  obtain ⟨j, l⟩ := p
  have hc := cos_sub (th n j) (th n l)
  rw [← th_sub] at hc
  have key : ∀ C : ℝ, C = cos (th n (j - l)) → C ≠ 0 → sin (th n j) ≠ 0 → sin (th n l) ≠ 0 →
      cos (th n j) + sin (th n j) ≠ 0 → sin (th n l) - cos (th n l) ≠ 0 →
      0 < (sin (th n l) - cos (th n l)) / C → 0 < - (cos (th n j) + sin (th n j)) / C →
      (F n (j, l)).re ≠ 0 ∧ (F n (j, l)).im ≠ 0 ∧
    (∃ t : ℝ, 0 < t ∧ (F n (j, l)).re = 1 + t * cos (th n j) ∧ (F n (j, l)).im = t * sin (th n j)) ∧
    (∃ t : ℝ, 0 < t ∧ (F n (j, l)).re = - (t * sin (th n l)) ∧ (F n (j, l)).im = 1 + t * cos (th n l)) := by
    intro C hC h0 h1 h2 h3 h4 h5 h6
    have s1 := sin_sq_add_cos_sq (th n j)
    have s2 := sin_sq_add_cos_sq (th n l)
    simp only [F, ← hC]
    rw [← hC] at hc
    refine ⟨by positivity, by positivity, ⟨_, h5, ?_, ?_⟩, ⟨_, h6, ?_, ?_⟩⟩
    · field_simp; rw [hc]; ring
    · field_simp
    · field_simp
    · field_simp; rw [hc]; ring
  simp only [L, L1, L2, S1, S2, box, Finset.mem_union, Finset.mem_filter] at hp
  rcases hp with ⟨⟨-, h1, h2, h3, h4, h5⟩, h6, h7⟩ | ⟨⟨-, h1, h2, h3, h4, h5⟩, h6, h7⟩
  · have a1 := sg1 n hn j h1 h2
    have a2 := sg3 n hn l h3 h4
    have a3 := cneg n hn (j - l) (by linarith) (by linarith)
    have b1 : sin (th n j) ≠ 0 := by
      rcases lt_or_gt_of_ne h6 with h | h
      · exact (sneg n hn j h (by linarith)).ne
      · exact (spos n hn j h (by linarith)).ne'
    have b2 : sin (th n l) ≠ 0 := by
      rcases lt_or_gt_of_ne h7 with h | h
      · exact (sneg n hn l h (by linarith)).ne
      · exact (spos n hn l h (by linarith)).ne'
    exact key _ rfl a3.ne b1 b2 a1.ne' a2.ne (div_pos_of_neg_of_neg a2 a3) (div_pos_of_neg_of_neg (by linarith) a3)
  · have a1 := sg2 n hn j h1 h2
    have a2 := sg4 n hn l h3 h4
    have a3 := cpos n hn (j - l) (by linarith) (by linarith)
    have b1 : sin (th n j) ≠ 0 := by
      rcases lt_or_gt_of_ne h6 with h | h
      · exact (spos n hn j (by linarith) (by linarith)).ne'
      · exact (sneg' n hn j (by linarith) (by linarith)).ne
    have b2 : sin (th n l) ≠ 0 := by
      rcases lt_or_gt_of_ne h7 with h | h
      · exact (spos n hn l (by linarith) (by linarith)).ne'
      · exact (sneg' n hn l (by linarith) (by linarith)).ne
    exact key _ rfl a3.ne' b1 b2 a1.ne a2.ne' (div_pos a2 a3) (div_pos (by linarith) a3)

lemma F_inj (n : ℕ) (hn : 0 < n) : Set.InjOn (F n) (L n) := by
  intro p hp q hq h
  obtain ⟨-, -, ⟨t, ht, t1, t2⟩, ⟨s, hs, s1, s2⟩⟩ := F_spec n hn p hp
  obtain ⟨-, -, ⟨t', ht', t1', t2'⟩, ⟨s', hs', s1', s2'⟩⟩ := F_spec n hn q hq
  rw [← h] at t1' t2' s1' s2'
  simp only [L, L1, L2, S1, S2, box, Finset.coe_union, Finset.coe_filter, Set.mem_union, Set.mem_setOf_eq, Finset.mem_filter] at hp hq
  have a : p.1 = q.1 := idx_inj' n hn _ _ (by rw [abs_lt]; omega) t t' ht ht' (by linarith) (by linarith)
  have b : p.2 = q.2 := idx_inj' n hn _ _ (by rw [abs_lt]; omega) s s' hs hs' (by linarith) (by linarith)
  exact Prod.ext a b

lemma F_surj (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (X : ℂ) (hre : X.re ≠ 0) (him : X.im ≠ 0)
    (h0 : On n 0 X) (h1 : On n 1 X) : ∃ p ∈ L n, F n p = X := by
  rw [On0] at h0
  rw [On1] at h1
  obtain ⟨j0, t, ht, x1, y1⟩ := h0
  obtain ⟨l0, s, hs, x2, y2⟩ := h1
  obtain ⟨k, k1, k2⟩ := window n hn (-1) j0
  obtain ⟨k', k1', k2'⟩ := window n hn (-3) l0
  rw [← cos_sub_int_mul_two_pi (th n j0) k, ← th_shift n hn] at x1
  rw [← sin_sub_int_mul_two_pi (th n j0) k, ← th_shift n hn] at y1
  rw [← sin_sub_int_mul_two_pi (th n l0) k', ← th_shift n hn] at x2
  rw [← cos_sub_int_mul_two_pi (th n l0) k', ← th_shift n hn] at y2
  generalize j0 - n * k = j at *
  generalize l0 - n * k' = l at *
  have hc := cos_sub (th n j) (th n l)
  rw [← th_sub] at hc
  have e1 : t * cos (th n (j - l)) = sin (th n l) - cos (th n l) := by
    rw [hc]; linear_combination cos (th n l) * (x2 - x1) + sin (th n l) * (y2 - y1)
  have e2 : s * cos (th n (j - l)) = - (cos (th n j) + sin (th n j)) := by
    rw [hc]; linear_combination sin (th n j) * (x2 - x1) - cos (th n j) * (y2 - y1)
  have n1 : sin (th n j) ≠ 0 := by intro h; rw [h] at y1; simp at y1; exact him y1
  have n2 : sin (th n l) ≠ 0 := by intro h; rw [h] at x2; simp at x2; exact hre x2
  have j0 : j ≠ 0 := by rintro rfl; simp [th] at n1
  have l0 : l ≠ 0 := by rintro rfl; simp [th] at n2
  have jn : 2 * j ≠ n := by
    intro h; have := th_eq n hn 1 2 j (by norm_num) (by linarith)
    apply n1; rw [this]; push_cast; rw [show 2 * π * 1 / 2 = π by ring]; exact sin_pi
  have ln : 2 * l ≠ n := by
    intro h; have := th_eq n hn 1 2 l (by norm_num) (by linarith)
    apply n2; rw [this]; push_cast; rw [show 2 * π * 1 / 2 = π by ring]; exact sin_pi
  have w1 : -(n:ℤ) < 8 * j ∧ 8 * j < 7 * n := by omega
  have w2 : -(3 * (n:ℤ)) < 8 * l ∧ 8 * l < 5 * n := by omega
  have fin : ∀ hC : cos (th n (j - l)) ≠ 0, F n (j, l) = X := by
    intro hC
    rw [Complex.ext_iff]
    simp only [F]
    constructor
    · rw [x2, div_eq_iff hC]; linear_combination sin (th n l) * e2
    · rw [y1, div_eq_iff hC]; linear_combination (-sin (th n j)) * e1
  have w3 : 8 * j < 3 * n ∨ 3 * (n:ℤ) < 8 * j := by omega
  have w4 : 8 * l < n ∨ (n:ℤ) < 8 * l := by omega
  rcases w3 with w3 | w3
  · have a1 := sg1 n hn j w1.1 w3
    have a2 : cos (th n (j - l)) < 0 := by by_contra h; push Not at h; nlinarith
    have a3 : 8 * l < n := by
      rcases w4 with w4 | w4
      · exact w4
      · have := sg4 n hn l w4 w2.2; nlinarith
    have a4 : (n:ℤ) < 4 * (j - l) := by
      by_contra h
      have := cnn n hn (j - l) (by linarith) (by linarith)
      linarith
    refine ⟨(j, l), ?_, fin a2.ne⟩
    simp only [L, L1, L2, S1, S2, box, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    left; omega
  · have a1 := sg2 n hn j w3 w1.2
    have a2 : 0 < cos (th n (j - l)) := by by_contra h; push Not at h; nlinarith
    have a3 : (n:ℤ) < 8 * l := by
      rcases w4 with w4 | w4
      · have := sg3 n hn l w2.1 w4; nlinarith
      · exact w4
    have a4 : 4 * (j - l) < (n:ℤ) := by
      by_contra h
      have := cnp n hn (j - l) (by linarith) (by linarith)
      linarith
    refine ⟨(j, l), ?_, fin a2.ne'⟩
    simp only [L, L1, L2, S1, S2, box, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    right; omega

/-! opposite pairs -/
noncomputable def G (n : ℕ) (p : ℤ × ℤ) : ℂ :=
  ⟨- sin (th n (p.2 + p.1)) / sin (th n (p.2 - p.1)),
    - (2 * sin (th n p.2) * sin (th n p.1)) / sin (th n (p.2 - p.1))⟩

lemma G_spec (n : ℕ) (hn : 0 < n) (p : ℤ × ℤ) (hp : p ∈ M n) :
    (G n p).re ≠ 0 ∧ (G n p).im ≠ 0 ∧
    (∃ t : ℝ, 0 < t ∧ (G n p).re = 1 + t * cos (th n p.1) ∧ (G n p).im = t * sin (th n p.1)) ∧
    (∃ t : ℝ, 0 < t ∧ (G n p).re = -1 - t * cos (th n p.2) ∧ (G n p).im = - (t * sin (th n p.2))) := by
  obtain ⟨j, l⟩ := p
  have hc := sin_sub (th n l) (th n j)
  rw [← th_sub] at hc
  have hd := sin_add (th n l) (th n j)
  rw [← th_add] at hd
  have key : ∀ C : ℝ, C = sin (th n (l - j)) → C ≠ 0 → sin (th n j) ≠ 0 → sin (th n l) ≠ 0 →
      sin (th n (l + j)) ≠ 0 →
      0 < (-(2 * sin (th n l))) / C → 0 < (2 * sin (th n j)) / C →
      (G n (j, l)).re ≠ 0 ∧ (G n (j, l)).im ≠ 0 ∧
    (∃ t : ℝ, 0 < t ∧ (G n (j, l)).re = 1 + t * cos (th n j) ∧ (G n (j, l)).im = t * sin (th n j)) ∧
    (∃ t : ℝ, 0 < t ∧ (G n (j, l)).re = -1 - t * cos (th n l) ∧ (G n (j, l)).im = - (t * sin (th n l))) := by
    intro C hC h0 h1 h2 h3 h5 h6
    simp only [G, ← hC]
    rw [← hC] at hc
    refine ⟨div_ne_zero (neg_ne_zero.2 h3) h0, div_ne_zero (neg_ne_zero.2 (by positivity)) h0,
      ⟨_, h5, ?_, ?_⟩, ⟨_, h6, ?_, ?_⟩⟩
    · rw [hd]; field_simp; rw [hc]; ring
    · field_simp
    · rw [hd]; field_simp; rw [hc]; ring
    · field_simp
  simp only [M, M1, M2, U1, U2, box, Finset.mem_union, Finset.mem_filter] at hp
  rcases hp with ⟨⟨-, h1, h2, h3, h4, h5⟩, h6⟩ | ⟨⟨-, h1, h2, h3, h4, h5⟩, h6⟩
  · have a1 := spos n hn j (by linarith) h2
    have a2 := sneg n hn l (by linarith) h3
    have a3 := spos' n hn (l - j) (by linarith) (by linarith)
    have a4 : sin (th n (l + j)) ≠ 0 := by
      rcases lt_or_gt_of_ne h6 with h | h
      · exact (sneg n hn _ (by linarith) (by linarith)).ne
      · exact (spos n hn _ (by linarith) (by linarith)).ne'
    exact key _ rfl a3.ne' a1.ne' a2.ne a4 (div_pos (by linarith) a3) (div_pos (by linarith) a3)
  · have a1 := sneg n hn j (by linarith) h1
    have a2 := spos n hn l (by linarith) h4
    have a3 := sneg' n hn (l - j) (by linarith) (by linarith)
    have a4 : sin (th n (l + j)) ≠ 0 := by
      rcases lt_or_gt_of_ne h6 with h | h
      · exact (sneg n hn _ (by linarith) (by linarith)).ne
      · exact (spos n hn _ (by linarith) (by linarith)).ne'
    exact key _ rfl a3.ne a1.ne a2.ne' a4 (div_pos_of_neg_of_neg (by linarith) a3) (div_pos_of_neg_of_neg (by linarith) a3)

lemma G_inj (n : ℕ) (hn : 0 < n) : Set.InjOn (G n) (M n) := by
  intro p hp q hq h
  obtain ⟨-, -, ⟨t, ht, t1, t2⟩, ⟨s, hs, s1, s2⟩⟩ := G_spec n hn p hp
  obtain ⟨-, -, ⟨t', ht', t1', t2'⟩, ⟨s', hs', s1', s2'⟩⟩ := G_spec n hn q hq
  rw [← h] at t1' t2' s1' s2'
  simp only [M, M1, M2, U1, U2, box, Finset.coe_union, Finset.coe_filter, Set.mem_union, Set.mem_setOf_eq, Finset.mem_filter] at hp hq
  have a : p.1 = q.1 := idx_inj' n hn _ _ (by rw [abs_lt]; omega) t t' ht ht' (by linarith) (by linarith)
  have b : p.2 = q.2 := idx_inj' n hn _ _ (by rw [abs_lt]; omega) s s' hs hs' (by linarith) (by linarith)
  exact Prod.ext a b

lemma sin_half (n : ℕ) (hn : 0 < n) (j : ℤ) (h : 2 * j = -(n:ℤ)) : sin (th n j) = 0 := by
  have := th_eq n hn (-1) 2 j (by norm_num) (by linarith)
  rw [this]; push_cast; rw [show 2 * π * (-1) / 2 = -π by ring, sin_neg, sin_pi, neg_zero]

lemma G_surj (n : ℕ) (hn : 0 < n) (X : ℂ) (hre : X.re ≠ 0) (him : X.im ≠ 0)
    (h0 : On n 0 X) (h1 : On n 2 X) : ∃ p ∈ M n, G n p = X := by
  rw [On0] at h0
  rw [On2] at h1
  obtain ⟨j0, t, ht, x1, y1⟩ := h0
  obtain ⟨l0, s, hs, x2, y2⟩ := h1
  obtain ⟨k, k1, k2⟩ := window n hn (-4) j0
  obtain ⟨k', k1', k2'⟩ := window n hn (-4) l0
  rw [← cos_sub_int_mul_two_pi (th n j0) k, ← th_shift n hn] at x1
  rw [← sin_sub_int_mul_two_pi (th n j0) k, ← th_shift n hn] at y1
  rw [← sin_sub_int_mul_two_pi (th n l0) k', ← th_shift n hn] at y2
  rw [← cos_sub_int_mul_two_pi (th n l0) k', ← th_shift n hn] at x2
  generalize j0 - n * k = j at *
  generalize l0 - n * k' = l at *
  have hc := sin_sub (th n l) (th n j)
  rw [← th_sub] at hc
  have hd := sin_add (th n l) (th n j)
  rw [← th_add] at hd
  have e1 : t * sin (th n (l - j)) = - (2 * sin (th n l)) := by
    rw [hc]; linear_combination sin (th n l) * (x2 - x1) - cos (th n l) * (y2 - y1)
  have e2 : s * sin (th n (l - j)) = 2 * sin (th n j) := by
    rw [hc]; linear_combination cos (th n j) * (y2 - y1) - sin (th n j) * (x2 - x1)
  have n1 : sin (th n j) ≠ 0 := by intro h; rw [h] at y1; simp at y1; exact him y1
  have n2 : sin (th n l) ≠ 0 := by intro h; rw [h] at y2; simp at y2; exact him y2
  have j0 : j ≠ 0 := by rintro rfl; simp [th] at n1
  have l0 : l ≠ 0 := by rintro rfl; simp [th] at n2
  have jn : 2 * j ≠ -(n:ℤ) := fun h => n1 (sin_half n hn j h)
  have ln : 2 * l ≠ -(n:ℤ) := fun h => n2 (sin_half n hn l h)
  have w1 : -(n:ℤ) < 2 * j ∧ 2 * j < n := by omega
  have w2 : -(n:ℤ) < 2 * l ∧ 2 * l < n := by omega
  have e3 : X.re * sin (th n (l - j)) = - sin (th n (l + j)) := by
    rw [hc, hd]
    linear_combination (sin (th n l) * cos (th n j)) * x1 - (cos (th n l) * sin (th n j)) * x1
      + cos (th n j) * (e1 - t * hc)
  have e4 : j + l ≠ 0 := by
    intro h
    have : l + j = 0 := by omega
    rw [this] at e3
    have h0 : sin (th n (l - j)) ≠ 0 := by
      intro h; rw [h] at e2; apply n1; linarith
    simp [th] at e3
    rcases e3 with h | h
    · exact hre h
    · apply h0; unfold th; push_cast; exact h
  have fin : ∀ hC : sin (th n (l - j)) ≠ 0, G n (j, l) = X := by
    intro hC
    rw [Complex.ext_iff]
    simp only [G]
    constructor
    · rw [div_eq_iff hC]; linarith
    · rw [y1, div_eq_iff hC]; linear_combination (-sin (th n j)) * e1
  rcases lt_or_gt_of_ne j0 with w3 | w3
  · have a1 := sneg n hn j w3 w1.1
    have a2 : sin (th n (l - j)) < 0 := by by_contra h; push Not at h; nlinarith
    have a3 : 0 < l := by
      rcases lt_or_gt_of_ne l0 with w4 | w4
      · have := sneg n hn l w4 w2.1; nlinarith
      · exact w4
    have a4 : (n:ℤ) < 2 * (l - j) := by
      by_contra h
      have := snn n hn (l - j) (by linarith) (by linarith)
      linarith
    refine ⟨(j, l), ?_, fin a2.ne⟩
    simp only [M, M1, M2, U1, U2, box, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    right; omega
  · have a1 := spos n hn j w3 w1.2
    have a2 : 0 < sin (th n (l - j)) := by by_contra h; push Not at h; nlinarith
    have a3 : l < 0 := by
      rcases lt_or_gt_of_ne l0 with w4 | w4
      · exact w4
      · have := spos n hn l w4 w2.2; nlinarith
    have a4 : (n:ℤ) < 2 * (j - l) := by
      by_contra h
      have := snp n hn (l - j) (by linarith) (by linarith)
      linarith
    refine ⟨(j, l), ?_, fin a2.ne'⟩
    simp only [M, M1, M2, U1, U2, box, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    left; omega

/-! positive real axis -/
noncomputable def K (n : ℕ) (j : ℤ) : ℂ := ⟨sin (th n j) / cos (th n j), 0⟩

lemma K_spec (n : ℕ) (hn : 0 < n) (j : ℤ) (hj : j ∈ T n) :
    0 < (K n j).re ∧ (K n j).im = 0 ∧
    (∃ t : ℝ, 0 < t ∧ (K n j).re = - (t * sin (th n j)) ∧ (K n j).im = 1 + t * cos (th n j)) := by
  simp only [T, Finset.mem_filter] at hj
  have a1 := sneg' n hn j hj.2.1 (by linarith)
  have a2 := cneg n hn j (by linarith) (by linarith)
  refine ⟨div_pos_of_neg_of_neg a1 a2, rfl, ⟨-1 / cos (th n j), div_pos_of_neg_of_neg (by norm_num) a2, ?_, ?_⟩⟩
  · simp only [K]; field_simp
  · show (0:ℝ) = 1 + -1 / cos (th n j) * cos (th n j)
    rw [div_mul_cancel₀ _ a2.ne]; norm_num

lemma K_inj (n : ℕ) (hn : 0 < n) : Set.InjOn (K n) (T n) := by
  intro p hp q hq h
  obtain ⟨-, -, ⟨t, ht, t1, t2⟩⟩ := K_spec n hn p hp
  obtain ⟨-, -, ⟨t', ht', t1', t2'⟩⟩ := K_spec n hn q hq
  rw [← h] at t1' t2'
  simp only [T, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc] at hp hq
  exact idx_inj' n hn _ _ (by rw [abs_lt]; omega) t t' ht ht' (by linarith) (by linarith)

lemma K_surj (n : ℕ) (hn : 0 < n) (X : ℂ) (hre : 0 < X.re) (him : X.im = 0) (h1 : On n 1 X) :
    ∃ p ∈ T n, K n p = X := by
  rw [On1] at h1
  obtain ⟨l0, s, hs, x2, y2⟩ := h1
  obtain ⟨k', k1', k2'⟩ := window n hn 0 l0
  rw [← sin_sub_int_mul_two_pi (th n l0) k', ← th_shift n hn] at x2
  rw [← cos_sub_int_mul_two_pi (th n l0) k', ← th_shift n hn] at y2
  generalize l0 - n * k' = l at *
  rw [him] at y2
  have a1 : cos (th n l) < 0 := by by_contra h; push Not at h; nlinarith
  have a2 : sin (th n l) < 0 := by by_contra h; push Not at h; nlinarith
  have a3 : (n:ℤ) < 2 * l := by
    by_contra h
    have := snn n hn l (by linarith) (by linarith); linarith
  have a4 : 4 * l < 3 * n := by
    by_contra h
    have := cnn' n hn l (by linarith) (by linarith); linarith
  refine ⟨l, ?_, ?_⟩
  · simp only [T, Finset.mem_filter, Finset.mem_Icc]; omega
  · rw [Complex.ext_iff]
    simp only [K]
    refine ⟨?_, him.symm⟩
    rw [div_eq_iff a1.ne, x2]; linear_combination (-sin (th n l)) * y2

/-! rays and rotations -/
def RZ (n : ℕ) (k : Fin 4) (j : ℤ) (X : ℂ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ X = pt k * (1 + t * e n j) ∧ (e n j = -1 → t ≤ 2)

lemma pt_ne (k : Fin 4) : pt k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
lemma pt_four (k : Fin 4) : pt k ^ 4 = 1 := by
  unfold pt; rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
lemma pt_add (k r : Fin 4) : pt (k + r) = pt k * pt r := by
  unfold pt; rw [Fin.val_add, ← pow_add, ← Complex.I_pow_eq_pow_mod]
lemma pt_zero : pt 0 = 1 := by simp [pt]
lemma pt_one : pt 1 = Complex.I := by simp [pt]
lemma pt_two : pt 2 = -1 := by simp [pt]
lemma pt_three : pt 3 = -Complex.I := by simp [pt, Complex.I_pow_three]
lemma pt_norm (k : Fin 4) : ‖pt k‖ = 1 := by simp [pt]
lemma pt_neg_mul (r : Fin 4) : pt (-r) * pt r = 1 := by rw [← pt_add, neg_add_cancel, pt_zero]

lemma dir_eq (n : ℕ) (k : Fin 4) (j : Fin n) : dir n k j = pt k * e n ((j : ℕ) : ℤ) := by
  simp [dir, point, pt, e]

lemma ray_iff (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (k : Fin 4) (j : Fin n) (X : ℂ) :
    X ∈ ray n k j ↔ RZ n k ((j : ℕ) : ℤ) X := by
  have hpt : ∀ k, point k = pt k := fun _ => rfl
  simp only [ray, Set.mem_setOf_eq, RZ, dir_eq, hpt]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have e1 : ∀ s : ℝ, pt k + s * (pt k * e n ((j : ℕ) : ℤ)) = pt k * (1 + s * e n ((j : ℕ) : ℤ)) := by
    intro s; ring
  simp only [e1]
  refine and_congr_right fun _ => ?_
  generalize ((j : ℕ) : ℤ) = i
  constructor
  · intro h he
    by_contra h2
    push Not at h2
    apply h 2 (by norm_num) h2 (k + 2)
    rw [he, pt_add, pt_two]; push_cast; ring
  · intro h s hs hst k' hk
    have h4 : (1 + s * e n i) ^ 4 = 1 := by
      have := congrArg (· ^ 4) hk
      simp only [mul_pow, pt_four, one_mul] at this
      exact this
    set z := (1 + s * e n i : ℂ) with hz
    have hre : z.re = 1 + s * cos (th n i) := by simp [hz, e_re]
    have him : z.im = s * sin (th n i) := by simp [hz, e_im]
    have h5 : (z - 1) * ((z + 1) * ((z - Complex.I) * (z + Complex.I))) = 0 := by
      linear_combination h4 - (z ^ 2 - 1) * Complex.I_sq
    have hsc := sin_sq_add_cos_sq (th n i)
    have n45 := no45 n hn h8 i
    have hs2 : 0 < s ^ 2 := by positivity
    have f45 : z.re = 0 → z.im ^ 2 = 1 → False := by
      intro a b
      rw [hre] at a
      rw [him] at b
      apply n45
      have a' : s * cos (th n i) = -1 := by linarith
      have : s ^ 2 * cos (th n i) ^ 2 = s ^ 2 * sin (th n i) ^ 2 := by
        rw [← mul_pow, ← mul_pow, a', b]; norm_num
      exact mul_left_cancel₀ hs2.ne' this
    rcases mul_eq_zero.1 h5 with h5 | h5
    · have : (s:ℂ) * e n i = 0 := by rw [← h5, hz]; ring
      rcases mul_eq_zero.1 this with h6 | h6
      · exact hs.ne' (by exact_mod_cast h6)
      · exact Complex.exp_ne_zero _ h6
    rcases mul_eq_zero.1 h5 with h5 | h5
    · have h6 : z = -1 := by linear_combination h5
      have b1 : s * cos (th n i) = -2 := by
        have := congrArg Complex.re h6; rw [hre] at this; simp at this; linarith
      have b2 : s * sin (th n i) = 0 := by
        have := congrArg Complex.im h6; rw [him] at this; simpa using this
      have b3 : s ^ 2 = 4 := by
        calc s ^ 2 = (s * cos (th n i)) ^ 2 + (s * sin (th n i)) ^ 2 := by linear_combination (-s^2) * hsc
          _ = 4 := by rw [b1, b2]; norm_num
      have b4 : s = 2 := by nlinarith
      have b5 : e n i = -1 := by
        have : (2:ℂ) * e n i = 2 * (-1) := by
          rw [b4] at hz; rw [h6] at hz; push_cast at hz; linear_combination -hz
        exact mul_left_cancel₀ two_ne_zero this
      have := h b5
      linarith
    rcases mul_eq_zero.1 h5 with h5 | h5
    · have h6 : z = Complex.I := by linear_combination h5
      exact f45 (by rw [h6]; simp) (by rw [h6]; simp)
    · have h6 : z = -Complex.I := by linear_combination h5
      exact f45 (by rw [h6]; simp) (by rw [h6]; simp)

lemma RZ_fin (n : ℕ) (hn : 0 < n) (k : Fin 4) (j : ℤ) (X : ℂ) (h : RZ n k j X) :
    ∃ i : Fin n, RZ n k ((i : ℕ) : ℤ) X ∧ e n ((i : ℕ) : ℤ) = e n j := by
  have h1 := Int.emod_nonneg j (show (n:ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos j (show 0 < (n:ℤ) by omega)
  have h3 : ((j % n).toNat : ℤ) = j - n * (j / n) := by
    rw [Int.toNat_of_nonneg h1, Int.emod_def]
  refine ⟨⟨(j % n).toNat, by omega⟩, ?_, ?_⟩
  · simp only [h3]
    unfold RZ at h ⊢
    rw [e_shift n hn]; exact h
  · simp only [h3]; exact e_shift n hn _ _

lemma nodes_iff (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (X : ℂ) :
    X ∈ nodes n ↔ (∃ k, X = pt k) ∨ ∃ (k : Fin 4) (j : ℤ) (k' : Fin 4) (j' : ℤ), RZ n k j X ∧ RZ n k' j' X ∧
      ((pt k * e n j) * (starRingEnd ℂ) (pt k' * e n j')).im ≠ 0 := by
  have hpt : ∀ k, point k = pt k := fun _ => rfl
  simp only [nodes, Set.mem_setOf_eq, hpt, ray_iff n hn h8, dir_eq]
  refine or_congr_right ?_
  constructor
  · rintro ⟨k, j, k', j', h⟩; exact ⟨k, j, k', j', h⟩
  · rintro ⟨k, j, k', j', h1, h2, h3⟩
    obtain ⟨i, a1, a2⟩ := RZ_fin n hn k j X h1
    obtain ⟨i', b1, b2⟩ := RZ_fin n hn k' j' X h2
    exact ⟨k, i, k', i', a1, b1, by rw [a2, b2]; exact h3⟩

lemma RZ_rot (n : ℕ) (k r : Fin 4) (j : ℤ) (X : ℂ) (h : RZ n k j X) : RZ n (k + r) j (pt r * X) := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1, by rw [h2, pt_add]; ring, h3⟩

lemma On_rot (n : ℕ) (k r : Fin 4) (X : ℂ) (h : On n k X) : On n (k + r) (pt r * X) := by
  obtain ⟨j, t, h1, h2⟩ := h
  exact ⟨j, t, h1, by rw [h2, pt_add]; ring⟩

lemma On_rot' (n : ℕ) (k r : Fin 4) (X : ℂ) : On n (k + r) X ↔ On n k (pt (-r) * X) := by
  constructor
  · intro h; have := On_rot n _ (-r) X h; rwa [add_neg_cancel_right] at this
  · intro h; have := On_rot n _ r _ h
    rwa [← mul_assoc, mul_comm (pt r), pt_neg_mul, one_mul] at this

lemma nodes_rot (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (r : Fin 4) (X : ℂ) (h : X ∈ nodes n) : pt r * X ∈ nodes n := by
  rw [nodes_iff n hn h8] at h ⊢
  rcases h with ⟨k, rfl⟩ | ⟨k, j, k', j', h1, h2, h3⟩
  · left; exact ⟨k + r, by rw [pt_add]; ring⟩
  · right
    refine ⟨k + r, j, k' + r, j', RZ_rot n _ _ _ _ h1, RZ_rot n _ _ _ _ h2, ?_⟩
    have : ((pt (k + r) * e n j) * (starRingEnd ℂ) (pt (k' + r) * e n j'))
      = ((pt k * e n j) * (starRingEnd ℂ) (pt k' * e n j')) := by
      have hr : pt r * (starRingEnd ℂ) (pt r) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pt_norm]; simp
      rw [pt_add, pt_add]; simp only [map_mul]
      linear_combination (pt k * e n j * (starRingEnd ℂ) (pt k') * (starRingEnd ℂ) (e n j')) * hr
    rw [this]; exact h3

lemma nodes_rot' (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (r : Fin 4) (X : ℂ) : pt r * X ∈ nodes n ↔ X ∈ nodes n := by
  refine ⟨fun h => ?_, nodes_rot n hn h8 r X⟩
  have := nodes_rot n hn h8 (-r) _ h
  rwa [← mul_assoc, pt_neg_mul, one_mul] at this

def off (X : ℂ) : Prop := X.re ≠ 0 ∧ X.im ≠ 0

lemma off_rot (r : Fin 4) (X : ℂ) : off (pt r * X) ↔ off X := by
  unfold off
  fin_cases r
  · simp [pt_zero]
  · show (pt 1 * X).re ≠ 0 ∧ (pt 1 * X).im ≠ 0 ↔ _
    rw [pt_one]; simp [and_comm]
  · show (pt 2 * X).re ≠ 0 ∧ (pt 2 * X).im ≠ 0 ↔ _
    rw [pt_two]; simp
  · show (pt 3 * X).re ≠ 0 ∧ (pt 3 * X).im ≠ 0 ↔ _
    rw [pt_three]; simp [and_comm]

lemma pt_not_off (k : Fin 4) : ¬ off (pt k) := by
  have := off_rot k 1
  rw [mul_one] at this
  rw [this]; simp [off]

lemma conc (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (r : Fin 4) (X : ℂ) (hX : off X) (h0 : On n r X)
    (h1 : On n (r + 1) X) (h2 : On n (r + 2) X) : False := by
  have hX' : off (pt (-r) * X) := (off_rot _ _).2 hX
  refine conc0 n hn h8 (pt (-r) * X) ?_ ?_ ?_ hX'.1 hX'.2
  · rw [← On_rot', zero_add]; exact h0
  · rw [← On_rot', add_comm]; exact h1
  · rw [← On_rot', add_comm]; exact h2

/-- lines from two of the points that coincide -/
lemma par (k k' : Fin 4) (hk : k ≠ k') (X : ℂ) (h : ((X - pt k) * (starRingEnd ℂ) (X - pt k')).im = 0) :
    X.re = 0 ∨ X.im = 0 ∨ ((X - pt k) ^ 2).re = 0 := by
  have q : ((X - pt k) ^ 2).re = (X - pt k).re ^ 2 - (X - pt k).im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [q]
  have z0 : pt (⟨0, by norm_num⟩ : Fin 4) = 1 := pt_zero
  have z1 : pt (⟨1, by norm_num⟩ : Fin 4) = Complex.I := pt_one
  have z2 : pt (⟨2, by norm_num⟩ : Fin 4) = -1 := pt_two
  have z3 : pt (⟨3, by norm_num⟩ : Fin 4) = -Complex.I := pt_three
  have aux : ∀ u v : ℝ, (u - v = 0 ∨ u + v = 0) → u ^ 2 - v ^ 2 = 0 := by
    rintro u v (h | h)
    · linear_combination (u + v) * h
    · linear_combination (u - v) * h
  fin_cases k <;> fin_cases k' <;>
    first
    | exact absurd rfl hk
    | (simp only [z0, z1, z2, z3] at h ⊢
       simp at h ⊢
       first
       | (left; linarith)
       | (right; left; linarith)
       | (right; right; apply aux; left; linarith)
       | (right; right; apply aux; right; linarith))

lemma On_sub (n : ℕ) (k : Fin 4) (X : ℂ) (j : ℤ) (t : ℝ) (h : X = pt k * (1 + t * e n j)) :
    X - pt k = t * (pt k * e n j) := by rw [h]; ring

lemma off_ne (n : ℕ) (k : Fin 4) (X : ℂ) (hX : off X) (j : ℤ) (t : ℝ) (h : X = pt k * (1 + t * e n j)) :
    e n j ≠ -1 := by
  intro he
  rw [he] at h
  rw [h, off_rot] at hX
  apply hX.2; simp

lemma nodes_off (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (X : ℂ) (hX : off X) :
    X ∈ nodes n ↔ ∃ k k', k ≠ k' ∧ On n k X ∧ On n k' X := by
  rw [nodes_iff n hn h8]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, j, k', j', ⟨t, ht, h1, -⟩, ⟨t', ht', h2, -⟩, h3⟩)
    · exact absurd hX (pt_not_off k)
    · have t0 : 0 < t := by
        rcases ht.lt_or_eq with h | h
        · exact h
        · rw [← h] at h1; simp at h1; rw [h1] at hX; exact absurd hX (pt_not_off k)
      have t0' : 0 < t' := by
        rcases ht'.lt_or_eq with h | h
        · exact h
        · rw [← h] at h2; simp at h2; rw [h2] at hX; exact absurd hX (pt_not_off k')
      refine ⟨k, k', ?_, ⟨j, t, t0, h1⟩, ⟨j', t', t0', h2⟩⟩
      rintro rfl
      apply h3
      have a1 := On_sub n k X j t h1
      have a2 := On_sub n k X j' t' h2
      have a3 : pt k * e n j' = ((t / t' : ℝ) : ℂ) * (pt k * e n j) := by
        have : (t' : ℂ) ≠ 0 := by exact_mod_cast t0'.ne'
        push_cast
        field_simp
        linear_combination a1 - a2
      rw [a3, map_mul, Complex.conj_ofReal]
      have : (pt k * e n j) * (((t / t' : ℝ) : ℂ) * (starRingEnd ℂ) (pt k * e n j))
        = (((t / t') * Complex.normSq (pt k * e n j) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← Complex.mul_conj]; ring
      rw [this, Complex.ofReal_im]
  · rintro ⟨k, k', hk, ⟨j, t, ht, h1⟩, ⟨j', t', ht', h2⟩⟩
    right
    refine ⟨k, j, k', j', ⟨t, ht.le, h1, fun h => absurd h (off_ne n k X hX j t h1)⟩,
      ⟨t', ht'.le, h2, fun h => absurd h (off_ne n k' X hX j' t' h2)⟩, ?_⟩
    intro h0
    have a1 := On_sub n k X j t h1
    have a2 := On_sub n k' X j' t' h2
    have h3 : ((X - pt k) * (starRingEnd ℂ) (X - pt k')).im = 0 := by
      rw [a1, a2, map_mul, Complex.conj_ofReal]
      have : (t:ℂ) * (pt k * e n j) * (t' * (starRingEnd ℂ) (pt k' * e n j'))
        = ((t * t' : ℝ) : ℂ) * ((pt k * e n j) * (starRingEnd ℂ) (pt k' * e n j')) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul |> fun _ => Complex.im_ofReal_mul, h0, mul_zero]
    rcases par k k' hk X h3 with h | h | h
    · exact hX.1 h
    · exact hX.2 h
    · rw [a1] at h
      have hk2 : pt k ^ 2 = 1 ∨ pt k ^ 2 = -1 := by
        have := pt_four k
        have h' : (pt k ^ 2 - 1) * (pt k ^ 2 + 1) = 0 := by linear_combination this
        rcases mul_eq_zero.1 h' with h' | h'
        · left; linear_combination h'
        · right; linear_combination h'
      have h4 : (e n j ^ 2).re = 0 := by
        have h5 : ((t:ℂ) * (pt k * e n j)) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * (pt k ^ 2 * e n j ^ 2) := by push_cast; ring
        rw [h5, Complex.re_ofReal_mul] at h
        have h6 := (mul_eq_zero.1 h).resolve_left (by positivity)
        rcases hk2 with h7 | h7
        · rw [h7, one_mul] at h6; exact h6
        · rw [h7] at h6; simpa using h6
      rw [sq, Complex.mul_re, e_re, e_im] at h4
      exact no45 n hn h8 j (by linarith)

/-- conjugation -/
lemma On3 (n : ℕ) (x : ℝ) (h : On n 3 (x:ℂ)) : On n 1 (x:ℂ) := by
  obtain ⟨j, t, ht, h1⟩ := h
  refine ⟨-j, t, ht, ?_⟩
  rw [pt_three] at h1
  rw [pt_one]
  have hc : (starRingEnd ℂ) (e n j) = e n (-j) := by
    rw [Complex.ext_iff]; simp [e_re, e_im, th_neg]
  have := congrArg (starRingEnd ℂ) h1
  simp at this
  rw [hc] at this; exact this

lemma nodes_axis (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (x : ℝ) (hx : 0 < x) :
    (x:ℂ) ∈ nodes n ↔ x = 1 ∨ On n 1 (x:ℂ) := by
  rw [nodes_iff n hn h8]
  have vert : ∀ k, (x:ℂ) = pt k → x = 1 := by
    intro k hk
    have h1 : x ^ 4 = 1 := by
      have := pt_four k; rw [← hk] at this; exact_mod_cast this
    have h2 : (x - 1) * ((x + 1) * (x ^ 2 + 1)) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_right (by positivity)
    linarith
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, j, k', j', ⟨t, ht, h1, -⟩, ⟨t', ht', h2, -⟩, h3⟩)
    · exact Or.inl (vert k hk)
    · rcases ht.lt_or_eq with t0 | t0
      swap
      · left; apply vert k; rw [h1, ← t0]; simp
      rcases ht'.lt_or_eq with t0' | t0'
      swap
      · left; apply vert k'; rw [h2, ← t0']; simp
      right
      have o1 : On n k (x:ℂ) := ⟨j, t, t0, h1⟩
      have o2 : On n k' (x:ℂ) := ⟨j', t', t0', h2⟩
      have hor : ∀ (k : Fin 4) (j : ℤ) (t : ℝ), 0 < t → (x:ℂ) = pt k * (1 + t * e n j) →
          On n 1 (x:ℂ) ∨ (pt k * e n j).im = 0 := by
        intro k j t t0 h1
        have o1 : On n k (x:ℂ) := ⟨j, t, t0, h1⟩
        have him : pt k = 1 ∨ pt k = -1 → (pt k * e n j).im = 0 := by
          intro hp
          have a1 := congrArg Complex.im (On_sub n k _ j t h1)
          rw [Complex.im_ofReal_mul] at a1
          have : ((x:ℂ) - pt k).im = 0 := by rcases hp with hp | hp <;> rw [hp] <;> simp
          rw [this] at a1
          exact (mul_eq_zero.1 a1.symm).resolve_left t0.ne'
        fin_cases k
        · exact Or.inr (him (Or.inl pt_zero))
        · exact Or.inl o1
        · exact Or.inr (him (Or.inr pt_two))
        · exact Or.inl (On3 n x o1)
      rcases hor k j t t0 h1 with h | h
      · exact h
      rcases hor k' j' t' t0' h2 with h' | h'
      · exact h'
      exfalso; apply h3
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, h, h']; simp
  · rintro (rfl | h)
    · left; exact ⟨0, by rw [pt_zero]; simp⟩
    · right
      have h' := h
      obtain ⟨j, t, ht, h1⟩ := h
      rw [On1] at h'
      have ne1 : ∀ i, e n i = -1 → sin (th n i) = 0 := by
        intro i hi; rw [← e_im, hi]; simp
      have e1 := congrArg Complex.re h1
      have e2 := congrArg Complex.im h1
      simp [pt_one, e_re, e_im] at e1 e2
      have s0 : sin (th n j) ≠ 0 := by intro h; rw [h] at e1; simp at e1; linarith
      have c0 : cos (th n j) ≠ 0 := by intro h; rw [h] at e2; simp at e2
      have h1' : (x:ℂ) = pt 3 * (1 + t * e n (-j)) := by
        rw [Complex.ext_iff]; simp [pt_three, e_re, e_im, th_neg]
        exact ⟨e1, by linarith⟩
      refine ⟨1, j, 3, -j, ⟨t, ht.le, h1, fun h => absurd (ne1 _ h) s0⟩,
        ⟨t, ht.le, h1', fun h => absurd (ne1 _ h) (by rw [th_neg, sin_neg]; exact neg_ne_zero.2 s0)⟩, ?_⟩
      rw [pt_one, pt_three]
      simp [e_re, e_im, th_neg]
      intro h
      have : sin (th n j) * cos (th n j) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact s0 h
      · exact c0 h

lemma e_half (n : ℕ) (hn : 0 < n) (j : ℤ) (h : 2 * j = n) : e n j = -1 := by
  have := th_eq n hn 1 2 j (by norm_num) (by linarith)
  rw [e_eq, this]; push_cast; rw [show 2 * π * 1 / 2 = π by ring, cos_pi, sin_pi]
  rw [Complex.ext_iff]; simp

lemma nodes_zero (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) : (0:ℂ) ∈ nodes n ↔ n % 2 = 0 := by
  rw [nodes_iff n hn h8]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, j, k', j', ⟨t, ht, h1, -⟩, -, -⟩)
    · exact absurd hk.symm (pt_ne k)
    · have h2 := (mul_eq_zero.1 h1.symm).resolve_left (pt_ne k)
      have h3 : (t:ℂ) * e n j = -1 := by linear_combination h2
      have h4 : t = 1 := by
        have := congrArg norm h3
        have he : ‖e n j‖ = 1 := by
          have := congrArg norm (e_conj n j)
          rw [norm_mul, Complex.norm_conj, norm_one] at this
          nlinarith [norm_nonneg (e n j)]
        rw [norm_mul, he, Complex.norm_real, Real.norm_of_nonneg ht] at this; simpa using this
      rw [h4] at h3
      have h5 : e n j = -1 := by simpa using h3
      have h6 := e_pow n hn j
      rw [h5] at h6
      by_contra hodd
      rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))] at h6
      norm_num at h6
  · intro h
    right
    have h1 := e_half n hn ((n:ℤ) / 2) (by omega)
    refine ⟨0, (n:ℤ) / 2, 1, (n:ℤ) / 2, ⟨1, by norm_num, by rw [h1]; simp, fun _ => by norm_num⟩,
      ⟨1, by norm_num, by rw [h1]; simp, fun _ => by norm_num⟩, ?_⟩
    rw [h1, pt_zero, pt_one]; simp

lemma axis_form (X : ℂ) (hX : ¬ off X) (h0 : X ≠ 0) : ∃ (r : Fin 4) (x : ℝ), 0 < x ∧ X = pt r * x := by
  unfold off at hX
  rw [not_and_or, not_not, not_not] at hX
  rcases hX with h | h
  · have h1 : X.im ≠ 0 := fun h' => h0 (Complex.ext h h')
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · exact ⟨3, -X.im, by linarith, by rw [pt_three, Complex.ext_iff]; simp [h]⟩
    · exact ⟨1, X.im, h2, by rw [pt_one, Complex.ext_iff]; simp [h]⟩
  · have h1 : X.re ≠ 0 := fun h' => h0 (Complex.ext h' h)
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · exact ⟨2, -X.re, by linarith, by rw [pt_two, Complex.ext_iff]; simp [h]⟩
    · exact ⟨0, X.re, h2, by rw [pt_zero, Complex.ext_iff]; simp [h]⟩

lemma pt_pos_inj (r s : Fin 4) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : pt r * x = pt s * y) : r = s := by
  have h1 : pt (r - s) * x = y := by
    have : pt r = pt (r - s) * pt s := by rw [← pt_add, sub_add_cancel]
    rw [this] at h
    exact mul_left_cancel₀ (pt_ne s) (by linear_combination h)
  generalize hd : r - s = d at h1
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  have : d = 0 := by
    fin_cases d
    · rfl
    · have : pt (⟨1, by norm_num⟩ : Fin 4) = Complex.I := pt_one
      simp [pt_one] at h2; linarith
    · have : pt (⟨2, by norm_num⟩ : Fin 4) = -1 := pt_two
      simp [pt_two] at h2; linarith
    · have : pt (⟨3, by norm_num⟩ : Fin 4) = -Complex.I := pt_three
      simp [pt_three] at h2; linarith
  rw [this] at hd; exact sub_eq_zero.1 hd

/-! assembly -/
noncomputable def rotU (S : Finset ℂ) (J : Finset (Fin 4)) : Finset ℂ :=
  J.biUnion (fun r => S.image (fun X => pt r * X))

lemma mem_rot (S : Finset ℂ) (r : Fin 4) (X : ℂ) : X ∈ S.image (fun X => pt r * X) ↔ pt (-r) * X ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨Y, hY, rfl⟩; rwa [← mul_assoc, pt_neg_mul, one_mul]
  · intro h; exact ⟨_, h, by rw [← mul_assoc, mul_comm (pt r), pt_neg_mul, one_mul]⟩

lemma mem_rotU (S : Finset ℂ) (J : Finset (Fin 4)) (X : ℂ) : X ∈ rotU S J ↔ ∃ r ∈ J, pt (-r) * X ∈ S := by
  unfold rotU; rw [Finset.mem_biUnion]; simp only [mem_rot]

lemma card_rotU (S : Finset ℂ) (J : Finset (Fin 4))
    (h : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → ∀ X, pt (-r) * X ∈ S → pt (-s) * X ∈ S → False) :
    (rotU S J).card = J.card * S.card := by
  unfold rotU
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => S.card), Finset.sum_const, smul_eq_mul]
    intro r _
    exact Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ (pt_ne r) hab)
  · intro r hr s hs hrs
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro X h1 h2
    rw [mem_rot] at h1 h2
    exact h r hr s hs hrs X h1 h2

noncomputable def AF (n : ℕ) : Finset ℂ := (L n).image (F n)
noncomputable def OF (n : ℕ) : Finset ℂ := (M n).image (G n)
noncomputable def KF (n : ℕ) : Finset ℂ := (T n).image (K n)

lemma mem_AF (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (X : ℂ) : X ∈ AF n ↔ off X ∧ On n 0 X ∧ On n 1 X := by
  unfold AF; rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨a, b, ⟨t, c⟩, ⟨s, d⟩⟩ := F_spec n hn p hp
    exact ⟨⟨a, b⟩, (On0 n _).2 ⟨_, t, c⟩, (On1 n _).2 ⟨_, s, d⟩⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact F_surj n hn h8 X a b c d

lemma mem_OF (n : ℕ) (hn : 0 < n) (X : ℂ) : X ∈ OF n ↔ off X ∧ On n 0 X ∧ On n 2 X := by
  unfold OF; rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨a, b, ⟨t, c⟩, ⟨s, d⟩⟩ := G_spec n hn p hp
    exact ⟨⟨a, b⟩, (On0 n _).2 ⟨_, t, c⟩, (On2 n _).2 ⟨_, s, d⟩⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact G_surj n hn X a b c d

lemma mem_KF (n : ℕ) (hn : 0 < n) (X : ℂ) : X ∈ KF n ↔ 0 < X.re ∧ X.im = 0 ∧ On n 1 X := by
  unfold KF; rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨a, b, ⟨s, d⟩⟩ := K_spec n hn p hp
    exact ⟨a, b, (On1 n _).2 ⟨_, s, d⟩⟩
  · rintro ⟨a, b, c⟩; exact K_surj n hn X a b c

noncomputable def adjU (n : ℕ) := rotU (AF n) Finset.univ
noncomputable def oppU (n : ℕ) := rotU (OF n) {0, 1}
noncomputable def axU (n : ℕ) := rotU (KF n) Finset.univ

lemma mem_adjU (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (X : ℂ) :
    X ∈ adjU n ↔ ∃ r, off X ∧ On n r X ∧ On n (1 + r) X := by
  unfold adjU; rw [mem_rotU]
  simp only [mem_AF n hn h8, off_rot, ← On_rot', zero_add, Finset.mem_univ, true_and]

lemma mem_oppU (n : ℕ) (hn : 0 < n) (X : ℂ) :
    X ∈ oppU n ↔ ∃ r ∈ ({0, 1} : Finset (Fin 4)), off X ∧ On n r X ∧ On n (2 + r) X := by
  unfold oppU; rw [mem_rotU]
  simp only [mem_OF n hn, off_rot, ← On_rot', zero_add]

lemma mem_axU (n : ℕ) (hn : 0 < n) (X : ℂ) :
    X ∈ axU n ↔ ∃ (r : Fin 4) (x : ℝ), 0 < x ∧ X = pt r * x ∧ On n 1 (x:ℂ) := by
  unfold axU; rw [mem_rotU]
  simp only [mem_KF n hn, Finset.mem_univ, true_and]
  refine exists_congr fun r => ?_
  constructor
  · rintro ⟨a, b, c⟩
    have hx : pt (-r) * X = (((pt (-r) * X).re : ℝ) : ℂ) := by rw [Complex.ext_iff]; simp [b]
    refine ⟨(pt (-r) * X).re, a, ?_, by rw [← hx]; exact c⟩
    rw [← hx, ← mul_assoc, mul_comm (pt r), pt_neg_mul, one_mul]
  · rintro ⟨x, hx, rfl, h⟩
    rw [← mul_assoc, pt_neg_mul, one_mul]
    exact ⟨by simpa using hx, by simp, h⟩

lemma card_adjU (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) : (adjU n).card = 4 * (L n).card := by
  unfold adjU
  rw [card_rotU, Finset.card_univ, Fintype.card_fin]
  · congr 1; exact Finset.card_image_of_injOn (F_inj n hn)
  · intro r _ s _ hrs X h1 h2
    rw [mem_AF n hn h8, off_rot, ← On_rot', ← On_rot', zero_add] at h1 h2
    have H : ∀ a, (a = r ∨ a = 1 + r ∨ a = s ∨ a = 1 + s) → On n a X := by
      rintro a (rfl | rfl | rfl | rfl)
      exacts [h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    have D : ∀ r s : Fin 4, r ≠ s → ∃ q : Fin 4, (q = r ∨ q = 1 + r ∨ q = s ∨ q = 1 + s) ∧
        (q + 1 = r ∨ q + 1 = 1 + r ∨ q + 1 = s ∨ q + 1 = 1 + s) ∧
        (q + 2 = r ∨ q + 2 = 1 + r ∨ q + 2 = s ∨ q + 2 = 1 + s) := by decide
    obtain ⟨q, a, b, c⟩ := D r s hrs
    exact conc n hn h8 q X h1.1 (H _ a) (H _ b) (H _ c)

lemma card_oppU (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) : (oppU n).card = 2 * (M n).card := by
  unfold oppU
  rw [card_rotU]
  · congr 1; exact Finset.card_image_of_injOn (G_inj n hn)
  · intro r hr s hs hrs X h1 h2
    rw [mem_OF n hn, off_rot, ← On_rot', ← On_rot', zero_add] at h1 h2
    have H : ∀ a, (a = r ∨ a = 2 + r ∨ a = s ∨ a = 2 + s) → On n a X := by
      rintro a (rfl | rfl | rfl | rfl)
      exacts [h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    have D : ∀ r ∈ ({0, 1} : Finset (Fin 4)), ∀ s ∈ ({0, 1} : Finset (Fin 4)), r ≠ s →
        ∃ q : Fin 4, (q = r ∨ q = 2 + r ∨ q = s ∨ q = 2 + s) ∧
        (q + 1 = r ∨ q + 1 = 2 + r ∨ q + 1 = s ∨ q + 1 = 2 + s) ∧
        (q + 2 = r ∨ q + 2 = 2 + r ∨ q + 2 = s ∨ q + 2 = 2 + s) := by decide
    obtain ⟨q, a, b, c⟩ := D r hr s hs hrs
    exact conc n hn h8 q X h1.1 (H _ a) (H _ b) (H _ c)

lemma card_axU (n : ℕ) (hn : 0 < n) : (axU n).card = 4 * (T n).card := by
  unfold axU
  rw [card_rotU, Finset.card_univ, Fintype.card_fin]
  · congr 1; exact Finset.card_image_of_injOn (K_inj n hn)
  · intro r _ s _ hrs X h1 h2
    rw [mem_KF n hn] at h1 h2
    have hx : pt (-r) * X = (((pt (-r) * X).re : ℝ) : ℂ) := by rw [Complex.ext_iff]; simp [h1.2.1]
    have hy : pt (-s) * X = (((pt (-s) * X).re : ℝ) : ℂ) := by rw [Complex.ext_iff]; simp [h2.2.1]
    apply hrs
    apply pt_pos_inj r s _ _ h1.1 h2.1
    rw [← hx, ← hy, ← mul_assoc, ← mul_assoc, mul_comm (pt r), mul_comm (pt s), pt_neg_mul, pt_neg_mul]

noncomputable def ptF : Finset ℂ := Finset.univ.image pt
noncomputable def zF (n : ℕ) : Finset ℂ := if n % 2 = 0 then {0} else ∅

lemma pt_inj : Function.Injective pt := by
  intro r s h
  exact pt_pos_inj r s 1 1 one_pos one_pos (by rw [h])

noncomputable def nF (n : ℕ) : Finset ℂ := (((ptF ∪ zF n) ∪ axU n) ∪ adjU n) ∪ oppU n

lemma one_not (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) : ¬ On n 1 ((1:ℝ):ℂ) := by
  rw [On1]
  rintro ⟨j, t, ht, h1, h2⟩
  simp at h1 h2
  apply no45 n hn h8 j
  have h3 : t ^ 2 * cos (th n j) ^ 2 = t ^ 2 * sin (th n j) ^ 2 := by
    have a : t * cos (th n j) = -1 := by linarith
    have b : t * sin (th n j) = -1 := by linarith
    rw [← mul_pow, ← mul_pow, a, b]
  exact mul_left_cancel₀ (by positivity) h3

lemma not_off_axis (r : Fin 4) (x : ℝ) : ¬ off (pt r * x) := by
  rw [off_rot]; simp [off]

lemma nF_card (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) : (nF n).card =
    4 + (if n % 2 = 0 then 1 else 0) + 4 * (T n).card + 4 * (L n).card + 2 * (M n).card := by
  have z : ∀ X ∈ zF n, X = 0 := by
    intro X hX; unfold zF at hX; split_ifs at hX
    · simpa using hX
    · simp at hX
  have noff : ∀ X ∈ (ptF ∪ zF n) ∪ axU n, ¬ off X := by
    intro X hX
    rw [Finset.mem_union, Finset.mem_union, mem_axU n hn] at hX
    rcases hX with (hX | hX) | ⟨r, x, hx, rfl, -⟩
    · unfold ptF at hX; rw [Finset.mem_image] at hX
      obtain ⟨k, -, rfl⟩ := hX; exact pt_not_off k
    · rw [z X hX]; simp [off]
    · exact not_off_axis r x
  unfold nF
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, card_adjU n hn h8, card_oppU n hn h8, card_axU n hn]
  · have h1 : ptF.card = 4 := by
      unfold ptF; rw [Finset.card_image_of_injective _ pt_inj]; simp
    have h2 : (zF n).card = if n % 2 = 0 then 1 else 0 := by
      unfold zF; split_ifs <;> simp
    rw [h1, h2]
  · rw [Finset.disjoint_left]
    intro X h1 h2
    unfold ptF at h1; rw [Finset.mem_image] at h1
    obtain ⟨k, -, rfl⟩ := h1
    exact pt_ne k (z _ h2)
  · rw [Finset.disjoint_left]
    intro X h1 h2
    rw [mem_axU n hn] at h2
    obtain ⟨r, x, hx, rfl, h3⟩ := h2
    rw [Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · unfold ptF at h1; rw [Finset.mem_image] at h1
      obtain ⟨k, -, hk⟩ := h1
      have h4 : x = 1 := by
        have := congrArg norm hk
        rw [norm_mul, pt_norm, pt_norm, Complex.norm_real, Real.norm_of_nonneg hx.le] at this
        linarith
      rw [h4] at h3
      exact one_not n hn h8 h3
    · have := z _ h1
      rcases mul_eq_zero.1 this with h | h
      · exact pt_ne r h
      · exact hx.ne' (by exact_mod_cast h)
  · rw [Finset.disjoint_left]
    intro X h1 h2
    rw [mem_adjU n hn h8] at h2
    obtain ⟨r, h2, -⟩ := h2
    exact noff X h1 h2
  · rw [Finset.disjoint_left]
    intro X h1 h2
    rw [mem_oppU n hn] at h2
    obtain ⟨s, hs, hX, h3, h4⟩ := h2
    rw [Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · exact noff X h1 hX
    · rw [mem_adjU n hn h8] at h1
      obtain ⟨r, -, h5, h6⟩ := h1
      have H : ∀ a, (a = r ∨ a = 1 + r ∨ a = s ∨ a = 2 + s) → On n a X := by
        rintro a (rfl | rfl | rfl | rfl)
        exacts [h5, h6, h3, h4]
      have D : ∀ r s : Fin 4, ∃ q : Fin 4, (q = r ∨ q = 1 + r ∨ q = s ∨ q = 2 + s) ∧
          (q + 1 = r ∨ q + 1 = 1 + r ∨ q + 1 = s ∨ q + 1 = 2 + s) ∧
          (q + 2 = r ∨ q + 2 = 1 + r ∨ q + 2 = s ∨ q + 2 = 2 + s) := by decide
      obtain ⟨q, a, b, c⟩ := D r s
      exact conc n hn h8 q X hX (H _ a) (H _ b) (H _ c)

lemma nF_mem (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (X : ℂ) : X ∈ nF n ↔ X ∈ nodes n := by
  unfold nF
  simp only [Finset.mem_union, mem_adjU n hn h8, mem_oppU n hn, mem_axU n hn]
  constructor
  · rintro ((((h | h) | ⟨r, x, hx, rfl, h⟩) | ⟨r, hX, h1, h2⟩) | ⟨r, -, hX, h1, h2⟩)
    · unfold ptF at h; rw [Finset.mem_image] at h
      obtain ⟨k, -, rfl⟩ := h
      exact (nodes_iff n hn h8 _).2 (Or.inl ⟨k, rfl⟩)
    · unfold zF at h; split_ifs at h with he
      · rw [Finset.mem_singleton] at h; rw [h]; exact (nodes_zero n hn h8).2 he
      · simp at h
    · rw [nodes_rot' n hn h8, nodes_axis n hn h8 x hx]; exact Or.inr h
    · exact (nodes_off n hn h8 X hX).2 ⟨r, 1 + r, (by decide : ∀ r : Fin 4, r ≠ 1 + r) r, h1, h2⟩
    · exact (nodes_off n hn h8 X hX).2 ⟨r, 2 + r, (by decide : ∀ r : Fin 4, r ≠ 2 + r) r, h1, h2⟩
  · intro h
    by_cases hX : off X
    · obtain ⟨k, k', hk, h1, h2⟩ := (nodes_off n hn h8 X hX).1 h
      have D : ∀ k k' : Fin 4, k ≠ k' → (k' = 1 + k ∨ k = 1 + k' ∨
        (k ∈ ({0, 1} : Finset (Fin 4)) ∧ k' = 2 + k) ∨ (k' ∈ ({0, 1} : Finset (Fin 4)) ∧ k = 2 + k')) := by decide
      rcases D k k' hk with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl (Or.inr ⟨k, hX, h1, h2⟩)
      · exact Or.inl (Or.inr ⟨k', hX, h2, h1⟩)
      · exact Or.inr ⟨k, a, hX, h1, h2⟩
      · exact Or.inr ⟨k', a, hX, h2, h1⟩
    · left; left
      by_cases h0 : X = 0
      · left; right
        rw [h0] at h ⊢
        unfold zF; rw [if_pos ((nodes_zero n hn h8).1 h)]; simp
      · obtain ⟨r, x, hx, rfl⟩ := axis_form X hX h0
        rw [nodes_rot' n hn h8, nodes_axis n hn h8 x hx] at h
        rcases h with rfl | h
        · left; left; unfold ptF; rw [Finset.mem_image]; exact ⟨r, Finset.mem_univ _, by simp⟩
        · right; exact ⟨r, x, hx, rfl, h⟩

/-! the limiting circle -/
noncomputable def u (n : ℕ) (R : ℝ) (j : ℤ) : ℝ := - cos (th n j) + √(cos (th n j) ^ 2 + (R ^ 2 - 1))

lemma u_pos (n : ℕ) (R : ℝ) (hR : 1 < R) (j : ℤ) : 0 < u n R j := by
  unfold u
  have h1 : |cos (th n j)| < √(cos (th n j) ^ 2 + (R ^ 2 - 1)) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_lt_sqrt (sq_nonneg _); nlinarith
  have := le_abs_self (cos (th n j))
  linarith

lemma nsq (n : ℕ) (k : Fin 4) (j : ℤ) (t : ℝ) : ‖pt k * (1 + t * e n j)‖ ^ 2 = 1 + 2 * t * cos (th n j) + t ^ 2 := by
  rw [norm_mul, pt_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [e_re, e_im]
  linear_combination t ^ 2 * sin_sq_add_cos_sq (th n j)

lemma u_norm (n : ℕ) (R : ℝ) (hR : 1 < R) (k : Fin 4) (j : ℤ) : ‖pt k * (1 + u n R j * e n j)‖ = R := by
  have h1 := nsq n k j (u n R j)
  have h2 : √(cos (th n j) ^ 2 + (R ^ 2 - 1)) ^ 2 = cos (th n j) ^ 2 + (R ^ 2 - 1) := Real.sq_sqrt (by nlinarith)
  have h3 : ‖pt k * (1 + u n R j * e n j)‖ ^ 2 = R ^ 2 := by
    rw [h1]; unfold u; linear_combination h2
  exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 h3

lemma u_uniq (n : ℕ) (R : ℝ) (hR : 1 < R) (k : Fin 4) (j : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (h : ‖pt k * (1 + t * e n j)‖ = R) : t = u n R j := by
  have h1 := nsq n k j t
  rw [h] at h1
  have h2 : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; nlinarith
  have h3 : 0 ≤ t + cos (th n j) := by
    by_contra h4; push Not at h4; nlinarith
  have h4 : √(cos (th n j) ^ 2 + (R ^ 2 - 1)) = t + cos (th n j) := by
    rw [show cos (th n j) ^ 2 + (R ^ 2 - 1) = (t + cos (th n j)) ^ 2 by linarith]
    exact Real.sqrt_sq h3
  unfold u; rw [h4]; ring

noncomputable def J (n : ℕ) : Finset ℤ := (Finset.Icc 0 ((n:ℤ) - 1)).filter (fun j => ¬ 2 * j = n)

lemma J_card (n : ℕ) (hn : 0 < n) : (J n).card = if n % 2 = 0 then n - 1 else n := by
  have h1 := filt_neg (Finset.Icc 0 ((n:ℤ) - 1)) (fun j => 2 * j = (n:ℤ))
  have h2 : (Finset.Icc 0 ((n:ℤ) - 1)).card = n := by rw [Int.card_Icc]; omega
  have h3 : ((Finset.Icc 0 ((n:ℤ) - 1)).filter (fun j => 2 * j = (n:ℤ))).card = if n % 2 = 0 then 1 else 0 := by
    split_ifs with he
    · rw [Finset.card_eq_one]
      refine ⟨(n:ℤ) / 2, ?_⟩
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; omega
  rw [h2, h3] at h1
  unfold J
  split_ifs at h1 ⊢ <;> omega

lemma J_ne (n : ℕ) (hn : 0 < n) (j : ℤ) (hj : j ∈ J n) : e n j ≠ -1 := by
  intro h
  simp only [J, Finset.mem_filter, Finset.mem_Icc] at hj
  have h1 : sin (th n j) = 0 := by rw [← e_im, h]; simp
  have h2 : cos (th n j) = -1 := by rw [← e_re, h]; simp
  by_cases h0 : j = 0
  · rw [h0] at h2; simp [th] at h2; norm_num at h2
  by_cases h3 : 2 * j < n
  · exact (spos n hn j (by omega) h3).ne' h1
  · exact (sneg' n hn j (by omega) (by omega)).ne h1

noncomputable def cF (n : ℕ) (R : ℝ) : Finset ℂ :=
  ((Finset.univ : Finset (Fin 4)) ×ˢ J n).image (fun p => pt p.1 * (1 + u n R p.2 * e n p.2))

lemma axis_k (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (r k : Fin 4) (x : ℝ) (hx : 0 < x) (j : ℤ) (t : ℝ) (ht : 0 < t)
    (hX : pt r * x = pt k * (1 + t * e n j)) (hj : e n j ≠ -1) (hnn : pt r * (x:ℂ) ∉ nodes n) : k = r := by
  rw [nodes_rot' n hn h8, nodes_axis n hn h8 x hx, not_or] at hnn
  have h1 : On n k (pt r * (x:ℂ)) := ⟨j, t, ht, hX⟩
  have h2 : On n (k - r) (x:ℂ) := by
    have := On_rot n k (-r) _ h1
    rwa [← mul_assoc, pt_neg_mul, one_mul, ← sub_eq_add_neg] at this
  have h3 : (x:ℂ) = pt (k - r) * (1 + t * e n j) := by
    have : pt k = pt (k - r) * pt r := by rw [← pt_add, sub_add_cancel]
    rw [this] at hX
    exact mul_left_cancel₀ (pt_ne r) (by linear_combination hX)
  generalize hd : k - r = d at h2 h3
  have : d = 0 := by
    have D : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases D d with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd h2 hnn.2
    · exfalso; apply hj
      rw [pt_two] at h3
      have a1 := congrArg Complex.re h3
      have a2 := congrArg Complex.im h3
      simp [e_re, e_im] at a1 a2
      have b2 : sin (th n j) = 0 := by
        rcases a2 with a2 | a2
        · exact absurd a2 ht.ne'
        · exact a2
      have b3 : cos (th n j) = -1 := by
        have b4 : cos (th n j) ^ 2 = 1 := by have := sin_sq_add_cos_sq (th n j); rw [b2] at this; linarith
        have b5 : cos (th n j) < 0 := by by_contra h; push Not at h; nlinarith
        nlinarith
      rw [e_eq, b2, b3, Complex.ext_iff]; simp
    · exact absurd (On3 n x h2) hnn.2
  rw [this] at hd; exact sub_eq_zero.1 hd

lemma cF_card (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (R : ℝ) (hR : 1 < R) (hN : ∀ X ∈ nodes n, ‖X‖ < R) :
    (cF n R).card = 4 * (if n % 2 = 0 then n - 1 else n) := by
  unfold cF
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin, J_card n hn]
  rintro ⟨k, j⟩ h1 ⟨k', j'⟩ h2 h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
  simp only at h
  have hj := h1.2
  have hj' := h2.2
  have a1 := u_norm n R hR k j
  have p1 := u_pos n R hR j
  have p2 := u_pos n R hR j'
  have n1 := J_ne n hn j hj
  have n2 := J_ne n hn j' hj'
  have hk : k = k' := by
    by_contra hk
    set X := pt k * (1 + u n R j * e n j) with hXd
    have hXn : X ∉ nodes n := fun hh => by have := hN X hh; linarith
    by_cases hX : off X
    · exact hXn ((nodes_off n hn h8 X hX).2 ⟨k, k', hk, ⟨j, _, p1, hXd⟩, ⟨j', _, p2, h⟩⟩)
    · have h0 : X ≠ 0 := by intro h0; rw [h0] at a1; simp at a1; linarith
      obtain ⟨r, x, hx, hr⟩ := axis_form X hX h0
      rw [hr] at hXn
      have b1 := axis_k n hn h8 r k x hx j _ p1 (by rw [← hr]) n1 hXn
      have b2 := axis_k n hn h8 r k' x hx j' _ p2 (by rw [← hr]; exact h) n2 hXn
      exact hk (b1.trans b2.symm)
  subst hk
  have h3 := mul_left_cancel₀ (pt_ne k) h
  have h4 : (u n R j : ℂ) * e n j = u n R j' * e n j' := by linear_combination h3
  simp only [J, Finset.mem_filter, Finset.mem_Icc] at hj hj'
  have h5 := idx_inj n hn j j' (by rw [abs_lt]; omega) _ _ p1 p2 h4
  rw [h5]

lemma cF_mem (n : ℕ) (hn : 0 < n) (h8 : ¬ 8 ∣ n) (R : ℝ) (hR : 1 < R) (X : ℂ) :
    X ∈ cF n R ↔ ‖X‖ = R ∧ ∃ (k : Fin 4) (j : Fin n), X ∈ ray n k j := by
  unfold cF
  simp only [ray_iff n hn h8, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨k, j, hj, rfl⟩
    refine ⟨u_norm n R hR k j, k, ?_⟩
    have hj' := hj
    simp only [J, Finset.mem_filter, Finset.mem_Icc] at hj'
    refine ⟨⟨j.toNat, by omega⟩, ?_⟩
    have : ((j.toNat : ℕ) : ℤ) = j := by omega
    simp only [this]
    exact ⟨_, (u_pos n R hR j).le, rfl, fun h => absurd h (J_ne n hn j hj)⟩
  · rintro ⟨hX, k, j, t, ht, h1, h2⟩
    refine ⟨k, ((j : ℕ) : ℤ), ?_, ?_⟩
    · simp only [J, Finset.mem_filter, Finset.mem_Icc]
      have := j.2
      refine ⟨by omega, ?_⟩
      intro h3
      have h4 := e_half n hn _ h3
      have h5 := h2 h4
      have h6 := nsq n k ((j : ℕ) : ℤ) t
      rw [← h1, hX] at h6
      have h7 : cos (th n ((j : ℕ) : ℤ)) = -1 := by rw [← e_re, h4]; simp
      rw [h7] at h6
      nlinarith
    · rw [h1] at hX
      rw [h1, ← u_uniq n R hR k _ t ht hX]

end A338422

open A338422

theorem OMA.solution : type_of% @OMA.S_oeis_a338422_c2.main := by
  intro n hn3 h8
  have hn : 0 < n := by omega
  have hset : nodes n = ↑(nF n) := by ext X; rw [Finset.mem_coe, nF_mem n hn h8]
  refine ⟨by rw [hset]; exact Finset.finite_toSet _, ?_⟩
  intro R hN
  have hR : 1 < R := by
    have := hN (pt 0) ((nodes_iff n hn h8 _).2 (Or.inl ⟨0, rfl⟩))
    rwa [pt_norm] at this
  have hv : vertices n R = ↑(nF n ∪ cF n R) := by
    ext X
    rw [Finset.mem_coe, Finset.mem_union, nF_mem n hn h8, cF_mem n hn h8 R hR]
    rfl
  have hc : (vertices n R).ncard = (nF n).card + (cF n R).card := by
    rw [hv, Set.ncard_coe_finset, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro X h1 h2
    have a := hN X ((nF_mem n hn h8 X).1 h1)
    have b := ((cF_mem n hn h8 R hR X).1 h2).1
    linarith
  rw [nF_card n hn h8, cF_card n hn h8 R hR hN] at hc
  exact total n hn3 h8 _ hc
