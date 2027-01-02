import OMAStatements.S_mo_442949_c2
import Mathlib

/-!
Write `D = (X, Y)` for the endpoint. Exchanging two neighbouring turns moves one segment only, exchanging
two lengths moves the endpoint along a chord; optimality of both moves fixes the sign of
`Y cos m - X sin m`, where `m` is the mean of the headings of the two neighbours of the segment.
-/

namespace TurnOrder

open Finset OMA.S_mo_442949_c2

private lemma heading_step {n : ℕ} (t : Fin n → ℝ) (j : Fin n) :
    heading t j.succ = heading t j.castSucc + t j := by
  unfold heading
  have : univ.filter (fun x : Fin n => x.val < j.succ.val)
      = insert j (univ.filter (fun x : Fin n => x.val < j.castSucc.val)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp), add_comm]

private lemma heading_swap {n : ℕ} (t : Fin n → ℝ) {j k : Fin n} (h : k.val = j.val + 1)
    {i : Fin (n + 1)} (hi : i ≠ j.succ) :
    heading (t ∘ Equiv.swap j k) i = heading t i := by
  unfold heading
  have hi' : i.val ≠ j.val + 1 := fun e => hi (Fin.ext (by simpa using e))
  refine sum_equiv (Equiv.swap j k) ?_ (fun x _ => rfl)
  intro x
  simp only [mem_filter, mem_univ, true_and]
  by_cases h1 : x = j
  · subst h1; rw [Equiv.swap_apply_left]; omega
  by_cases h2 : x = k
  · subst h2; rw [Equiv.swap_apply_right]; omega
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma sum_one {ι : Type*} [Fintype ι] [DecidableEq ι] (l f g : ι → ℝ) (a : ι)
    (h : ∀ i, i ≠ a → g i = f i) :
    ∑ i, l i * g i = ∑ i, l i * f i + l a * (g a - f a) := by
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase univ (fun i => l i * f i) (mem_univ a),
    sum_congr rfl (fun i hi => by rw [h i (ne_of_mem_erase hi)])]
  ring

private lemma sum_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (l f : ι → ℝ) {a b : ι} (h : a ≠ b) :
    ∑ i, (l ∘ Equiv.swap a b) i * f i = ∑ i, l i * f i + (l b - l a) * (f a - f b) := by
  have e : ∀ g : ι → ℝ, ∑ i, g i = g a + (g b + ∑ i ∈ (univ.erase a).erase b, g i) := fun g => by
    rw [add_sum_erase _ _ (mem_erase.2 ⟨h.symm, mem_univ b⟩), add_sum_erase _ _ (mem_univ a)]
  rw [e, e (fun i => l i * f i), sum_congr rfl (fun i hi => by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase (mem_of_mem_erase hi))
      (ne_of_mem_erase hi)])]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

private lemma heading_bounds {n : ℕ} {t : Fin n → ℝ} (ht : ∀ j, 0 < t j)
    (hs : ∑ j, t j ≤ Real.pi / 2) (i : Fin (n + 1)) :
    0 ≤ heading t i ∧ heading t i ≤ Real.pi / 2 :=
  ⟨sum_nonneg fun j _ => (ht j).le,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (ht j).le).trans hs⟩

/-- the sign quantity attached to the segment between the turns `j` and `k` -/
private noncomputable def W {n : ℕ} (l : Fin (n + 1) → ℝ) (t : Fin n → ℝ) (j k : Fin n) : ℝ :=
  (∑ i, l i * Real.sin (heading t i)) * Real.cos (heading t j.castSucc + (t j + t k) / 2) -
  (∑ i, l i * Real.cos (heading t i)) * Real.sin (heading t j.castSucc + (t j + t k) / 2)

private lemma chord (X Y a b : ℝ) :
    X * (Real.cos b - Real.cos a) + Y * (Real.sin b - Real.sin a) =
      2 * Real.sin ((b - a) / 2) * (Y * Real.cos ((a + b) / 2) - X * Real.sin ((a + b) / 2)) := by
  rw [Real.cos_sub_cos, Real.sin_sub_sin, add_comm b a]; ring

private lemma chord_ne {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ Real.pi / 2) (hb : 0 ≤ b)
    (hb' : b ≤ Real.pi / 2) (h : a ≠ b) : 0 < (Real.cos b - Real.cos a) ^ 2 := by
  have : Real.cos b ≠ Real.cos a := fun e => h
    (Real.injOn_cos ⟨hb, by linarith [Real.pi_pos]⟩ ⟨ha, by linarith [Real.pi_pos]⟩ e).symm
  exact pow_pos_of_ne (sub_ne_zero.2 this)
where
  pow_pos_of_ne {x : ℝ} (h : x ≠ 0) : 0 < x ^ 2 := by positivity

/-- exchanging two neighbouring turns -/
private lemma turn_move {n : ℕ} {l : Fin (n + 1) → ℝ} {t : Fin n → ℝ} (hl : ∀ i, 0 < l i)
    (ht : ∀ j, 0 < t j) (hti : Function.Injective t) (hs : ∑ j, t j ≤ Real.pi / 2)
    (ho : IsOptimal l t) {j k : Fin n} (h : k.val = j.val + 1) :
    Real.sin ((t k - t j) / 2) * W l t j k < 0 := by
  have hjk : j ≠ k := fun e => by subst e; omega
  have ho := ho (Equiv.refl _) (Equiv.swap j k)
  have hnew : heading (t ∘ Equiv.swap j k) j.succ = heading t j.castSucc + t k := by
    rw [heading_step, heading_swap t h (fun e => by simp [Fin.ext_iff] at e)]
    simp
  have hk : k.castSucc = j.succ := Fin.ext (by simp [h])
  have hlast : heading t k.succ = heading t j.castSucc + t j + t k := by
    rw [heading_step, hk, heading_step]
  have b0 := heading_bounds ht hs j.castSucc
  have b1 := heading_bounds ht hs k.succ
  have hpj := ht j
  have hpk := ht k
  have hne : t j ≠ t k := fun e => hjk (hti e)
  unfold distSq at ho
  simp only [Equiv.coe_refl, Function.comp_id] at ho
  rw [sum_one l (fun i => Real.cos (heading t i))
      (fun i => Real.cos (heading (t ∘ Equiv.swap j k) i)) j.succ
      (fun i hi => by rw [heading_swap t h hi]),
    sum_one l (fun i => Real.sin (heading t i))
      (fun i => Real.sin (heading (t ∘ Equiv.swap j k) i)) j.succ
      (fun i hi => by rw [heading_swap t h hi]), hnew, heading_step] at ho
  have c := chord (∑ i, l i * Real.cos (heading t i)) (∑ i, l i * Real.sin (heading t i))
    (heading t j.castSucc + t j) (heading t j.castSucc + t k)
  have p := chord_ne (a := heading t j.castSucc + t j) (b := heading t j.castSucc + t k)
    (by linarith) (by linarith) (by linarith) (by linarith) (fun e => hne (by linarith))
  have e1 : (heading t j.castSucc + t k - (heading t j.castSucc + t j)) / 2 = (t k - t j) / 2 := by
    ring
  have e2 : (heading t j.castSucc + t j + (heading t j.castSucc + t k)) / 2
      = heading t j.castSucc + (t j + t k) / 2 := by ring
  rw [e1, e2] at c
  have hL := hl j.succ
  unfold W
  generalize (∑ i, l i * Real.cos (heading t i)) = X at *
  generalize (∑ i, l i * Real.sin (heading t i)) = Y at *
  generalize Real.cos (heading t j.castSucc + t k) - Real.cos (heading t j.castSucc + t j) = u at *
  generalize Real.sin (heading t j.castSucc + t k) - Real.sin (heading t j.castSucc + t j) = v at *
  have : X * u + Y * v < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hL.le hc, mul_pos (pow_pos hL 2) p, mul_nonneg (pow_pos hL 2).le (sq_nonneg v)]
  linarith

/-- exchanging the two neighbours of a segment -/
private lemma len_move {n : ℕ} {l : Fin (n + 1) → ℝ} {t : Fin n → ℝ}
    (hli : Function.Injective l)
    (ht : ∀ j, 0 < t j) (hs : ∑ j, t j ≤ Real.pi / 2)
    (ho : IsOptimal l t) {j k : Fin n} (h : k.val = j.val + 1) :
    0 < (l k.succ - l j.castSucc) * W l t j k := by
  have hjk : j.castSucc ≠ k.succ := fun e => by
    have := congrArg Fin.val e; simp at this; omega
  have ho := ho (Equiv.swap j.castSucc k.succ) (Equiv.refl _)
  have hk : k.castSucc = j.succ := Fin.ext (by simp [h])
  have hlast : heading t k.succ = heading t j.castSucc + t j + t k := by
    rw [heading_step, hk, heading_step]
  have b0 := heading_bounds ht hs j.castSucc
  have b1 := heading_bounds ht hs k.succ
  have hpj := ht j
  have hpk := ht k
  have hne : l k.succ - l j.castSucc ≠ 0 := sub_ne_zero.2 fun e => hjk (hli e).symm
  unfold distSq at ho
  simp only [Equiv.coe_refl, Function.comp_id] at ho
  rw [sum_swap l (fun i => Real.cos (heading t i)) hjk,
    sum_swap l (fun i => Real.sin (heading t i)) hjk] at ho
  have c := chord (∑ i, l i * Real.cos (heading t i)) (∑ i, l i * Real.sin (heading t i))
    (heading t j.castSucc) (heading t k.succ)
  have p := chord_ne b0.1 b0.2 b1.1 b1.2 (by linarith)
  have e1 : (heading t k.succ - heading t j.castSucc) / 2 = (t j + t k) / 2 := by rw [hlast]; ring
  have e2 : (heading t j.castSucc + heading t k.succ) / 2
      = heading t j.castSucc + (t j + t k) / 2 := by rw [hlast]; ring
  rw [e1, e2] at c
  have hsin : 0 < Real.sin ((t j + t k) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  unfold W
  generalize (∑ i, l i * Real.cos (heading t i)) = X at *
  generalize (∑ i, l i * Real.sin (heading t i)) = Y at *
  generalize l k.succ - l j.castSucc = d at *
  generalize Y * Real.cos (heading t j.castSucc + (t j + t k) / 2) -
    X * Real.sin (heading t j.castSucc + (t j + t k) / 2) = w at *
  have hd : 0 < d ^ 2 := by positivity
  have key : 0 < d * (X * (Real.cos (heading t k.succ) - Real.cos (heading t j.castSucc)) +
      Y * (Real.sin (heading t k.succ) - Real.sin (heading t j.castSucc))) := by
    nlinarith [mul_pos hd p, mul_nonneg hd.le
      (sq_nonneg (Real.sin (heading t k.succ) - Real.sin (heading t j.castSucc)))]
  rw [c] at key
  have : 0 < (2 * Real.sin ((t j + t k) / 2)) * (d * w) := by linarith
  exact (pos_iff_pos_of_mul_pos this).1 (by positivity)

private lemma turn_le {n : ℕ} {t : Fin n → ℝ} (ht : ∀ j, 0 < t j)
    (hs : ∑ j, t j ≤ Real.pi / 2) (j : Fin n) : t j ≤ Real.pi / 2 :=
  (single_le_sum (fun i _ => (ht i).le) (mem_univ j)).trans hs

private lemma turn_lt_iff {n : ℕ} {l : Fin (n + 1) → ℝ} {t : Fin n → ℝ} (hl : ∀ i, 0 < l i)
    (ht : ∀ j, 0 < t j) (hti : Function.Injective t) (hs : ∑ j, t j ≤ Real.pi / 2)
    (ho : IsOptimal l t) {j k : Fin n} (h : k.val = j.val + 1) :
    t k < t j ↔ 0 < W l t j k := by
  have m := turn_move hl ht hti hs ho h
  have := turn_le ht hs j
  have := turn_le ht hs k
  have hj := ht j
  have hk := ht k
  have := Real.pi_pos
  constructor
  · intro hlt
    have : Real.sin ((t k - t j) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos this.le hc]
  · intro hW
    by_contra hc
    push Not at hc
    have : 0 ≤ Real.sin ((t k - t j) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith [mul_nonneg this hW.le]

/-- once the turns start to increase they go on increasing -/
private lemma turn_convex {n : ℕ} {l : Fin (n + 1) → ℝ} {t : Fin n → ℝ} (hl : ∀ i, 0 < l i)
    (ht : ∀ j, 0 < t j) (hti : Function.Injective t) (hs : ∑ j, t j ≤ Real.pi / 2)
    (ho : IsOptimal l t) {i j k : Fin n} (h : j.val = i.val + 1) (h' : k.val = j.val + 1)
    (hij : t i < t j) : t j < t k := by
  have hne : t j ≠ t k := fun e => by have := hti e; subst this; omega
  by_contra hc
  have hkj : t k < t j := lt_of_le_of_ne (not_lt.1 hc) hne.symm
  have w2 := (turn_lt_iff hl ht hti hs ho h').1 hkj
  have w1 : ¬ 0 < W l t i j := fun w => absurd ((turn_lt_iff hl ht hti hs ho h).2 w) (by linarith)
  have hj : j.castSucc = i.succ := Fin.ext (by simp [h])
  have hk : k.castSucc = j.succ := Fin.ext (by simp [h'])
  have hlast : heading t k.succ = heading t i.castSucc + t i + t j + t k := by
    rw [heading_step, hk, heading_step, hj, heading_step]
  have b0 := heading_bounds ht hs i.castSucc
  have b1 := heading_bounds ht hs k.succ
  have hi := ht i
  have hj' := ht j
  have hk' := ht k
  have hpi := Real.pi_pos
  unfold W at w1 w2
  rw [hj, heading_step] at w2
  have hX : 0 ≤ ∑ i, l i * Real.cos (heading t i) := sum_nonneg fun i _ =>
    mul_nonneg (hl i).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [(heading_bounds ht hs i).1]) (heading_bounds ht hs i).2)
  have hY : 0 ≤ ∑ i, l i * Real.sin (heading t i) := sum_nonneg fun i _ =>
    mul_nonneg (hl i).le (Real.sin_nonneg_of_nonneg_of_le_pi
      (heading_bounds ht hs i).1 (by linarith [(heading_bounds ht hs i).2]))
  have c : Real.cos (heading t i.castSucc + t i + (t j + t k) / 2)
      ≤ Real.cos (heading t i.castSucc + (t i + t j) / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have s : Real.sin (heading t i.castSucc + (t i + t j) / 2)
      ≤ Real.sin (heading t i.castSucc + t i + (t j + t k) / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left c hY
  have := mul_le_mul_of_nonneg_left s hX
  linarith

private lemma valley {n : ℕ} {t : Fin n → ℝ} (hti : Function.Injective t)
    (hc : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 → t i < t j → t j < t k)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) : t j < max (t i) (t k) := by
  have up : ∀ d : ℕ, ∀ a b c : Fin n, b.val = a.val + 1 → c.val = b.val + d → t a < t b →
      t b ≤ t c ∧ ∀ e : Fin n, c.val = e.val + 1 → t e < t c := by
    intro d
    induction d with
    | zero =>
      intro a b c h1 h2 h3
      have : c = b := Fin.ext (by omega)
      subst this
      refine ⟨le_rfl, fun e he => ?_⟩
      have : e = a := Fin.ext (by omega)
      rwa [this]
    | succ d ih =>
      intro a b c h1 h2 h3
      let c' : Fin n := ⟨b.val + d, by omega⟩
      obtain ⟨q1, q2⟩ := ih a b c' h1 rfl h3
      let e' : Fin n := ⟨a.val + d, by omega⟩
      have s := hc e' c' c (by simp [c', e']; omega) (by simp [c']; omega)
        (q2 e' (by simp [c', e']; omega))
      refine ⟨q1.trans s.le, fun e he => ?_⟩
      have : e = c' := Fin.ext (by simp [c']; omega)
      rwa [this]
  have hjk' : j.val < k.val := hjk
  have hij' : i.val < j.val := hij
  let j' : Fin n := ⟨j.val + 1, by omega⟩
  by_cases h : t j < t j'
  · have := (up (k.val - j'.val) j j' k rfl (by simp [j']; omega) h).1
    exact lt_max_of_lt_right (h.trans_le this)
  · have h' : t j' < t j := lt_of_le_of_ne (not_lt.1 h) fun e => by
      have := congrArg Fin.val (hti e); simp [j'] at this
    refine lt_max_of_lt_left ?_
    have down : ∀ d : ℕ, ∀ a : Fin n, a.val + d = j.val → t j ≤ t a := by
      intro d
      induction d with
      | zero => intro a ha; rw [show a = j from Fin.ext (by omega)]
      | succ d ih =>
        intro a ha
        let b : Fin n := ⟨a.val + 1, by omega⟩
        refine (ih b (by simp [b]; omega)).trans ?_
        by_contra hab
        push Not at hab
        have := (up d a b j rfl (by simp [b]; omega) hab).1
        have hdec : ∀ e : Fin n, j.val = e.val + 1 → t e < t j :=
          (up d a b j rfl (by simp [b]; omega) hab).2
        let p : Fin n := ⟨j.val - 1, by omega⟩
        have := hc p j j' (by simp [p]; omega) rfl (hdec p (by simp [p]; omega))
        linarith
    exact lt_of_le_of_ne (down (j.val - i.val) i (by omega)) fun e => by
      have := congrArg Fin.val (hti e); omega

private lemma h0 (t : Fin 2 → ℝ) : heading t 0 = 0 := by simp [heading]
private lemma h1 (t : Fin 2 → ℝ) : heading t 1 = t 0 := by
  have := heading_step t 0
  simpa [h0] using this
private lemma h2 (t : Fin 2 → ℝ) : heading t 2 = t 0 + t 1 := by
  have := heading_step t 1
  simpa [h1] using this

private lemma dist3 (l : Fin 3 → ℝ) (t : Fin 2 → ℝ) :
    distSq l t = l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 + 2 * (l 0 * l 1 * Real.cos (t 0) +
      l 1 * l 2 * Real.cos (t 1) + l 0 * l 2 * Real.cos (t 0 + t 1)) := by
  unfold distSq
  have hsum : ∀ f : Fin (2 + 1) → ℝ, ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three
  rw [hsum, hsum, h0, h1, h2, Real.cos_zero, Real.sin_zero]
  have e : Real.cos (t 1) = Real.cos (t 0 + t 1) * Real.cos (t 0)
      + Real.sin (t 0 + t 1) * Real.sin (t 0) := by rw [← Real.cos_sub]; congr 1; ring
  rw [e]
  have a := Real.sin_sq_add_cos_sq (t 0)
  have b := Real.sin_sq_add_cos_sq (t 0 + t 1)
  linear_combination l 1 ^ 2 * a + l 2 ^ 2 * b

/-- rearrangement for the three products of two lengths -/
private lemma rearr {s m L x y z : ℝ} (hs : 0 < s) (h1 : s < m) (h2 : m < L) (h3 : z < y)
    (h4 : y < x) :
    ∀ p q r : ℝ, (p = s ∧ q = m ∧ r = L) ∨ (p = s ∧ q = L ∧ r = m) ∨ (p = m ∧ q = s ∧ r = L) ∨
      (p = m ∧ q = L ∧ r = s) ∨ (p = L ∧ q = s ∧ r = m) ∨ (p = L ∧ q = m ∧ r = s) →
      (p * q * y + q * r * x + p * r * z ≤ s * L * y + L * m * x + s * m * z) ∧
      (p * q * x + q * r * y + p * r * z ≤ s * L * y + L * m * x + s * m * z) := by
  have a1 : 0 < s * (L - m) := mul_pos hs (by linarith)
  have a2 : 0 < L * (m - s) := mul_pos (by linarith) (by linarith)
  have b1 := mul_pos a1 (sub_pos.2 h3)
  have b2 := mul_pos a1 (sub_pos.2 h4)
  have b3 := mul_pos a2 (sub_pos.2 h3)
  have b4 := mul_pos a2 (sub_pos.2 h4)
  rintro p q r (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> constructor <;> nlinarith

private lemma perm3 (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
  revert σ; decide

private lemma sq_sum (l : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    l (σ 0) ^ 2 + l (σ 1) ^ 2 + l (σ 2) ^ 2 = l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 := by
  have := Equiv.sum_comp σ (fun i => l i ^ 2)
  simpa [Fin.sum_univ_three] using this

private lemma perm2 (τ : Equiv.Perm (Fin 2)) :
    (τ 0 = 0 ∧ τ 1 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0) := by
  revert τ; decide

private lemma cos_facts {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b ≤ Real.pi / 2) :
    Real.cos (a + b) < Real.cos a ∧ Real.cos (a + b) < Real.cos b ∧
      (b < a → Real.cos a < Real.cos b) :=
  ⟨Real.cos_lt_cos_of_nonneg_of_le_pi_div_two ha.le hs (by linarith),
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hb.le hs (by linarith),
    fun h => Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hb.le (by linarith) h⟩

private lemma opt3 {l : Fin 3 → ℝ} {t : Fin 2 → ℝ} (hl : ∀ i, 0 < l i)
    (ht : ∀ j, 0 < t j) (hs : ∑ j, t j ≤ Real.pi / 2)
    (h : (l 0 < l 2 ∧ l 2 < l 1 ∧ t 1 < t 0) ∨ (l 2 < l 0 ∧ l 0 < l 1 ∧ t 0 < t 1)) :
    IsOptimal l t := by
  rw [Fin.sum_univ_two] at hs
  intro σ τ
  rw [dist3, dist3]
  simp only [Function.comp_apply]
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · obtain ⟨c1, c2, c3⟩ := cos_facts (ht 0) (ht 1) hs
    obtain ⟨R1, R2⟩ := rearr (hl 0) a b c1 (c3 c) (l (σ 0)) (l (σ 1)) (l (σ 2)) (by
      rcases perm3 σ with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ |
        ⟨e0, e1, e2⟩ <;> rw [e0, e1, e2] <;>
      first
      | exact Or.inl ⟨rfl, rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
    have q := sq_sum l σ
    rcases perm2 τ with ⟨f0, f1⟩ | ⟨f0, f1⟩ <;> rw [f0, f1]
    · linarith
    · rw [add_comm (t 1)]; linarith
  · obtain ⟨c1, c2, c3⟩ := cos_facts (ht 1) (ht 0) (by linarith)
    obtain ⟨R1, R2⟩ := rearr (hl 2) a b c1 (c3 c) (l (σ 0)) (l (σ 1)) (l (σ 2)) (by
      rcases perm3 σ with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ |
        ⟨e0, e1, e2⟩ <;> rw [e0, e1, e2] <;>
      first
      | exact Or.inl ⟨rfl, rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
    have q := sq_sum l σ
    rcases perm2 τ with ⟨f0, f1⟩ | ⟨f0, f1⟩ <;> rw [f0, f1]
    · rw [add_comm (t 0)]; linarith
    · rw [add_comm (t 0)]; linarith

end TurnOrder

open OMA.S_mo_442949_c2 TurnOrder in
theorem OMA.solution : type_of% @OMA.S_mo_442949_c2.main := by
  refine ⟨fun n l t hl hli ht hti hs ho => ⟨fun j k h => ?_, fun i j k hij hjk =>
    valley hti (fun i j k h h' => turn_convex hl ht hti hs ho h h') hij hjk⟩,
    fun l t hl hli ht hti hs => ⟨fun ho => ?_, opt3 hl ht hs⟩⟩
  · rw [turn_lt_iff hl ht hti hs ho h]
    have m := len_move hli ht hs ho h
    constructor
    · intro w
      have := (pos_iff_pos_of_mul_pos m).2 w
      linarith
    · intro w
      exact (pos_iff_pos_of_mul_pos m).1 (by linarith)
  · have key := (turn_lt_iff hl ht hti hs ho (j := 0) (k := 1) rfl)
    have m := len_move hli ht hs ho (j := 0) (k := 1) rfl
    have i1 := ho (Equiv.swap 1 2) (Equiv.refl _)
    have i2 := ho (Equiv.swap 0 1) (Equiv.refl _)
    rw [dist3, dist3] at i1 i2
    rw [Fin.sum_univ_two] at hs
    obtain ⟨c1, c2, c3⟩ := cos_facts (ht 0) (ht 1) hs
    have n12 : l 1 ≠ l 2 := fun e => by have := hli e; revert this; decide
    have n01 : l 0 ≠ l 1 := fun e => by have := hli e; revert this; decide
    have nt : t 0 ≠ t 1 := fun e => by have := hti e; revert this; decide
    simp only [Function.comp_apply, Equiv.coe_refl, id, Equiv.swap_apply_left,
      Equiv.swap_apply_right, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] at i1 i2
    change 0 < (l 2 - l 0) * W l t 0 1 at m
    rcases lt_or_gt_of_ne nt with h | h
    · right
      have w : ¬ 0 < W l t 0 1 := fun w => absurd (key.2 w) (by linarith)
      have a : l 2 < l 0 := by
        by_contra hc; push Not at hc; push Not at w
        nlinarith [mul_nonneg (sub_nonneg.2 hc) (neg_nonneg.2 w)]
      refine ⟨a, lt_of_le_of_ne ?_ n01, h⟩
      by_contra hc; push Not at hc
      nlinarith [mul_pos (mul_pos (hl 2) (sub_pos.2 hc)) (sub_pos.2 c2)]
    · left
      have w := key.1 h
      have a : l 0 < l 2 := by
        have := (pos_iff_pos_of_mul_pos m).2 w
        linarith
      refine ⟨a, lt_of_le_of_ne ?_ n12.symm, h⟩
      by_contra hc; push Not at hc
      nlinarith [mul_pos (mul_pos (hl 0) (sub_pos.2 hc)) (sub_pos.2 c1)]
