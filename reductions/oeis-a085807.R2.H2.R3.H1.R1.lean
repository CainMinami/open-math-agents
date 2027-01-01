import OMAReductions.R_oeis_a085807_R2_H2_R3

/-!
# Local cofactor control and the geometry of a balanced distance matrix
For qtyan0721 with OpenAI Codex (GPT-6).

The two orientations at each distance are combined *before* the loss
from the interval for a normalized minor is taken. Be careful with indices:
the two endpoint terms at distance d survive, and the longer diagonal
has one fewer entry. The three interfaces below are separate proof tasks.
-/
namespace OMA.R_oeis_a085807_R2_H2_R3_H1_R1
open Finset

/-- A single budget for all the small-order lower approximations.
The weighted sum of exact prices is n times the permanent. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n < 200 →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, (D k (σ k) : ℝ)) else 0
  let z := 2 * (∑ σ : Equiv.Perm (Fin n), ∏ i, (D i (σ i) : ℝ)) / (n : ℝ)^2
  ∃ W : ℕ → ℝ,
    (∀ d ∈ Ico 1 n, W d ≤ G d) ∧
    (∑ d ∈ Ico 1 n, (d : ℝ) * (G d - W d)) ≤ z / 12 ∧
    ∀ d, 1 ≤ d → d+1 < n → W (d+1) + 3*z/4 < W d

/-- The part independent of permutations, using only n positive numbers.
B is the balanced matrix. E is the cost of moving one column one place.
The piecewise rational constants are rounded outwards. -/
def H2 : Prop := ∀ (n : ℕ), 200 ≤ n → ∀ (x : ℕ → ℝ), (∀ i, i < n → 0 < x i) →
  let w (i j : ℕ) := x i * x j
  let B (i j : ℕ) := w i j * (Int.natAbs ((i : ℤ) - j) : ℝ) / (n : ℝ)^2
  let L : ℝ := if n < 250 then 0.94915 else if n < 1400 then 0.96 else 0.99
  let U : ℝ := if n < 250 then 1.05357 else if n < 1400 then 1.04165 else 1.01
  let R : ℝ := if n < 250 then 0.07732 else if n < 1400 then 0.05991 else 0.01257
  let F : ℝ := if n < 250 then 1.06260 else if n < 1400 then 1.04878 else 1.011
  let E (i j : ℕ) := F * (max (B i (j+1) - B i j) 0 +
    R * ∑ u ∈ range n, max (B u j - B u (j+1)) 0)
  (∀ i, i < n → (∑ j ∈ range n, B i j) = 1) →
  ∀ d : ℕ, 1 ≤ d → d+1 < n →
    let K := n - (d+1)
    let A (i : ℕ) := w i (i+d)
    let b (i : ℕ) := A i + A (i+1) - 2*w i (i+(d+1))
    let loss (i : ℕ) := A i * E i (i+d)
    4/3 < (A 0 + A K)*L + ∑ i ∈ range K,
      (min (b i * L) (b i * U) - loss i - loss (K-1-i))

/-- The local part. Normalize each one-row deletion by the permanent
after balancing. Reflection supplies the second cost bound. No sign
of an adjacent difference of band totals is assumed here. -/
def H3 : Prop := ∀ n : ℕ, 200 ≤ n →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, (D k (σ k) : ℝ)) else 0
  let z := 2 * (∑ σ : Equiv.Perm (Fin n), ∏ i, (D i (σ i) : ℝ)) / (n : ℝ)^2
  0 < z ∧ ∃ (x : ℕ → ℝ) (p : ℕ → ℕ → ℝ),
  let w (i j : ℕ) := x i * x j
  let B (i j : ℕ) := w i j * (Int.natAbs ((i : ℤ) - j) : ℝ) / (n : ℝ)^2
  let L : ℝ := if n < 250 then 0.94915 else if n < 1400 then 0.96 else 0.99
  let U : ℝ := if n < 250 then 1.05357 else if n < 1400 then 1.04165 else 1.01
  let R : ℝ := if n < 250 then 0.07732 else if n < 1400 then 0.05991 else 0.01257
  let F : ℝ := if n < 250 then 1.06260 else if n < 1400 then 1.04878 else 1.011
  let E (i j : ℕ) := F * (max (B i (j+1) - B i j) 0 +
    R * ∑ u ∈ range n, max (B u j - B u (j+1)) 0)
  (∀ i, i < n → 0 < x i) ∧
  (∀ i, i < n → (∑ j ∈ range n, B i j) = 1) ∧
  (∀ d, 1 ≤ d → d < n →
    G d = z * ∑ i ∈ range (n-d), w i (i+d)*p i (i+d)) ∧
  (∀ i j, i < j → j < n → L ≤ p i j ∧ p i j ≤ U) ∧
  ∀ d : ℕ, 1 ≤ d → d+1 < n →
    let K := n - (d+1)
    ∀ i, i < K →
      p i (i+(d+1)) ≤ p i (i+d) + E i (i+d) ∧
      p i (i+(d+1)) ≤ p (i+1) (i+1+d) + E (K-1-i) (K-1-i+d) ∧
      w (i+1) (i+1+d) = w (K-1-i) (K-1-i+d)

lemma cell {a b c p q r l u e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : l ≤ r) (hu : r ≤ u)
    (hp : r ≤ p + e) (hq : r ≤ q + f) :
    min ((a+b-2*c)*l) ((a+b-2*c)*u) - a*e - b*f ≤ a*p+b*q-2*(c*r) := by
  have hm : min ((a+b-2*c)*l) ((a+b-2*c)*u) ≤ (a+b-2*c)*r := by
    rcases le_total 0 (a+b-2*c) with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu h)
  linarith only [hm, mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

lemma endpoints (A C : ℕ → ℝ) (k : ℕ) :
    A 0 + A k + (∑ i ∈ range k, (A i + A (i+1) - 2*C i)) =
      2 * ((∑ i ∈ range (k+1), A i) - ∑ i ∈ range k, C i) := by
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith only [sum_range_succ A k, sum_range_succ' A k]

lemma budget {n d : ℕ} {G W : ℕ → ℝ} {z : ℝ}
    (hw : ∀ j ∈ Ico 1 n, W j ≤ G j)
    (hr : (∑ j ∈ Ico 1 n, (j : ℝ) * (G j - W j)) ≤ z / 12)
    (hs : W (d+1) + 3*z/4 < W d)
    (hd : 1 ≤ d) (h : d+1 < n) : G (d+1) + 2*z/3 < G d := by
  have hm : d+1 ∈ Ico 1 n := mem_Ico.mpr ⟨by omega,h⟩
  have hc := single_le_sum (f := fun j : ℕ => (j : ℝ) * (G j - W j))
    (fun j hj => mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr (hw j hj))) hm
  have he := le_mul_of_one_le_left (sub_nonneg.mpr (hw (d+1) hm))
    (show (1:ℝ) ≤ ((d+1:ℕ):ℝ) by exact_mod_cast (by omega : 1 ≤ d+1))
  linarith only [he, hc, hr, hs, hw d (mem_Ico.mpr ⟨hd,by omega⟩)]

lemma paired {K : ℕ} {A B P Q E : ℕ → ℝ} {L U : ℝ}
    (ha : ∀ i, i ≤ K → 0 ≤ A i) (hl : ∀ i, i ≤ K → L ≤ P i)
    (hq : ∀ i, i < K → L ≤ Q i ∧ Q i ≤ U)
    (hp : ∀ i, i < K → Q i ≤ P i + E i ∧
      Q i ≤ P (i+1) + E (K-1-i) ∧ A (i+1) = A (K-1-i))
    (hg : 4/3 < (A 0 + A K)*L + ∑ i ∈ range K,
      (min ((A i + A (i+1) - 2*B i)*L) ((A i + A (i+1) - 2*B i)*U) -
       A i*E i - A (K-1-i)*E (K-1-i))) :
    (∑ i ∈ range K, B i * Q i) + 2/3 < ∑ i ∈ range (K+1), A i * P i := by
  have h0 := mul_le_mul_of_nonneg_left (hl 0 (Nat.zero_le K)) (ha 0 (Nat.zero_le K))
  have hk := mul_le_mul_of_nonneg_left (hl K le_rfl) (ha K le_rfl)
  have hh : (∑ i ∈ range K,
      (min ((A i + A (i+1) - 2*B i)*L) ((A i + A (i+1) - 2*B i)*U) -
       A i*E i - A (K-1-i)*E (K-1-i))) ≤
      ∑ i ∈ range K, (A i*P i + A (i+1)*P (i+1) - 2*(B i*Q i)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    obtain ⟨h₁,h₂,h₃⟩ := hp i hi'
    rw [← h₃]
    exact cell (ha i hi'.le) (ha _ hi') (hq i hi').1 (hq i hi').2 h₁ h₂
  have he := endpoints (fun i => A i * P i) (fun i => B i * Q i) K
  linarith only [hh, he, hg, h0, hk]

theorem gap (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 6 < n) :
    let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
    let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if D i (σ i) = d then (∏ k ∈ univ.erase i, (D k (σ k) : ℝ)) else 0
    let z := 2 * (∑ σ : Equiv.Perm (Fin n), ∏ i, (D i (σ i) : ℝ)) / (n : ℝ)^2
    ∀ d, 1 ≤ d → d+1 < n → G (d+1) + 2*z/3 < G d := by
  intro D G z d hd hd'
  by_cases hs : n < 200
  · obtain ⟨W,hw,hr,hm⟩ := h₁ n hn hs
    exact budget hw hr (hm d hd hd') hd hd'
  have hn' := le_of_not_gt hs
  obtain ⟨hz,x,p,hx,hr,hg,hb,ht⟩ := h₃ n hn'
  have geo := h₂ n hn' x hx hr d hd hd'
  let K := n - (d+1)
  let w (i j : ℕ) := x i * x j
  let B (i j : ℕ) := w i j * (Int.natAbs ((i : ℤ) - j) : ℝ) / (n : ℝ)^2
  let L : ℝ := if n < 250 then 0.94915 else if n < 1400 then 0.96 else 0.99
  let U : ℝ := if n < 250 then 1.05357 else if n < 1400 then 1.04165 else 1.01
  let R : ℝ := if n < 250 then 0.07732 else if n < 1400 then 0.05991 else 0.01257
  let F : ℝ := if n < 250 then 1.06260 else if n < 1400 then 1.04878 else 1.011
  let E (i j : ℕ) := F * (max (B i (j+1) - B i j) 0 +
    R * ∑ u ∈ range n, max (B u j - B u (j+1)) 0)
  have aux : (∑ i ∈ range K, w i (i+(d+1)) * p i (i+(d+1))) + 2/3 <
      ∑ i ∈ range (K+1), w i (i+d)*p i (i+d) := by
    refine paired (A := fun i => w i (i+d)) (B := fun i => w i (i+(d+1)))
      (P := fun i => p i (i+d)) (Q := fun i => p i (i+(d+1)))
      (E := fun i => E i (i+d)) (L := L) (U := U) ?_ ?_ ?_ (ht d hd hd') geo
    · exact fun i hi => (mul_pos (hx i (by omega)) (hx (i+d) (by omega))).le
    · exact fun i hi => (hb i (i+d) (by omega) (by omega)).1
    · exact fun i hi => hb i (i+(d+1)) (by omega) (by omega)
  have hga : G d = z * ∑ i ∈ range (n-d), w i (i+d)*p i (i+d) :=
    hg d hd (by omega)
  have hgb : G (d+1) = z * ∑ i ∈ range K, w i (i+(d+1))*p i (i+(d+1)) :=
    hg (d+1) (by omega) hd'
  rw [hga, hgb, show n-d = K+1 by omega]
  have hz' : 0 < z := hz
  linarith only [mul_lt_mul_of_pos_left aux hz']

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085807_R2_H2_R3.H1 := by
  intro h₁ h₂ h₃ n hn D G d hd hd'
  apply le_trans _ (gap h₁ h₂ h₃ n hn d hd hd').le
  exact le_add_of_nonneg_right (by positivity)

end OMA.R_oeis_a085807_R2_H2_R3_H1_R1
