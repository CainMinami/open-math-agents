import OMAStatements.S_oeis_a338421_c2
import Mathlib

/-!
Proof of oeis-a338421-c2 (rows of the conjectured table of https://oeis.org/A338421 with n not divisible by 8).
Source of the argument: own work; the formulas are the ones conjectured by Lars Blomberg in the entry.
Idea. Each system of n rays cuts the plane into n open convex sectors, so the regions are the nonempty
intersections of four sectors. Adding one system to a family of convex cells adds 1 + (number of points where
it meets the earlier rays) for each new ray not contained in them. A Galois argument (i is not in the field
of the m-th roots of unity for m odd) shows that for n not divisible by 8 three rays from three of the points
are concurrent only on the two axes, so the count reduces to counting pairs of crossing rays.
-/

open Complex

namespace A338421

lemma I_notMem (m : ℕ) (hm : m % 2 = 1) :
    Complex.I ∉ IntermediateField.adjoin ℚ {x : ℂ | x ^ m = 1} := by
  intro h
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  have hη := Complex.isPrimitiveRoot_exp m hm0
  set η := Complex.exp (2 * Real.pi * Complex.I / m) with hηd
  have hsub : IntermediateField.adjoin ℚ {x : ℂ | x ^ m = 1} ≤ IntermediateField.adjoin ℚ {η} := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    obtain ⟨i, _, rfl⟩ := hη.eq_pow_of_pow_eq_one hx
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton η)) i
  have hI := hsub h
  have hηK : η ∈ IntermediateField.adjoin ℚ {η} :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton η)
  have hint : IsIntegral ℚ η := (hη.isIntegral (by omega)).tower_top
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {η}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hd : Module.finrank ℚ (IntermediateField.adjoin ℚ {η}) = Nat.totient m := by
    rw [IntermediateField.adjoin.finrank hint, ← Polynomial.cyclotomic_eq_minpoly_rat hη (by omega),
      Polynomial.natDegree_cyclotomic]
  have hco : Nat.Coprime 4 m := by
    have : Nat.Coprime 2 m := by
      rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hm
    exact Nat.Coprime.pow_left 2 this
  have hI4 : IsPrimitiveRoot Complex.I 4 := Complex.isPrimitiveRoot_I
  have h4 : IsPrimitiveRoot (Complex.I * η) (4 * m) := by
    have h1 := IsPrimitiveRoot.orderOf (Complex.I * η)
    have hcm : Commute Complex.I η := Commute.all _ _
    rw [hcm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [← hI4.eq_orderOf, ← hη.eq_orderOf]; exact hco),
      ← hI4.eq_orderOf, ← hη.eq_orderOf] at h1
    exact h1
  have hmem : Complex.I * η ∈ IntermediateField.adjoin ℚ {η} := mul_mem hI hηK
  have hint2 : IsIntegral ℚ (Complex.I * η) := (h4.isIntegral (by omega)).tower_top
  have hle : IntermediateField.adjoin ℚ {Complex.I * η} ≤ IntermediateField.adjoin ℚ {η} := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact hmem
  have hd2 : Module.finrank ℚ (IntermediateField.adjoin ℚ {Complex.I * η}) = Nat.totient (4 * m) := by
    rw [IntermediateField.adjoin.finrank hint2, ← Polynomial.cyclotomic_eq_minpoly_rat h4 (by omega),
      Polynomial.natDegree_cyclotomic]
  have hle2 := IntermediateField.finrank_le_of_le_right hle
  rw [hd, hd2, Nat.totient_mul hco] at hle2
  have h42 : Nat.totient 4 = 2 := by decide
  have hpos : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  rw [h42] at hle2
  omega

lemma mem_K (m : ℕ) (hm : m % 2 = 1) (x : ℂ) (hx : x ^ (2 * m) = 1) :
    x ∈ IntermediateField.adjoin ℚ {x : ℂ | x ^ m = 1} := by
  have h : (x ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact hx
  have h' : (x ^ m - 1) * (x ^ m + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h | h
  · replace h : x ^ m = 1 := by linear_combination h
    exact IntermediateField.subset_adjoin ℚ _ h
  replace h : x ^ m = -1 := by linear_combination h
  · have h1 : (-x) ^ m = 1 := by
      rw [Odd.neg_pow (Nat.odd_iff.2 hm), h]; simp
    have := IntermediateField.subset_adjoin ℚ {x : ℂ | x ^ m = 1} h1
    simpa using neg_mem this

/-- Lines from 1, -1, i with odd type directions: a common point lies on one of the axes. -/
lemma triple (m : ℕ) (hm : m % 2 = 1) (z w a b c : ℂ)
    (ha : a ^ (2 * m) = 1) (hb : b ^ (2 * m) = 1) (hc : c ^ (2 * m) = 1)
    (h1 : z - 1 = a * (w - 1)) (h2 : z + 1 = b * (w + 1)) (h3 : z - Complex.I = - c * (w + Complex.I)) :
    z = w ∨ z + w = 0 := by
  by_cases hab : a = b
  · left
    subst hab
    have : a = 1 := by linear_combination (h1 - h2) / 2
    rw [this] at h1
    linear_combination h1
  · right
    have hK := I_notMem m hm
    set K := IntermediateField.adjoin ℚ {x : ℂ | x ^ m = 1}
    have haK : a ∈ K := mem_K m hm a ha
    have hbK : b ∈ K := mem_K m hm b hb
    have hcK : c ∈ K := mem_K m hm c hc
    have hba : b - a ≠ 0 := fun h => hab (sub_eq_zero.1 h).symm
    have h1K : (1:ℂ) ∈ K := one_mem K
    have h2K : (2:ℂ) ∈ K := by
      have := add_mem h1K h1K
      rwa [one_add_one_eq_two] at this
    have hw : w = (2 - a - b) / (b - a) := by
      field_simp
      linear_combination h1 - h2
    have hwK : w ∈ K := by
      rw [hw]; exact div_mem (sub_mem (sub_mem h2K haK) hbK) (sub_mem hbK haK)
    have hzK : z ∈ K := by
      have : z = 1 + a * (w - 1) := by linear_combination h1
      rw [this]; exact add_mem h1K (mul_mem haK (sub_mem hwK h1K))
    by_cases hc1 : c = 1
    · rw [hc1] at h3; linear_combination h3
    · exfalso
      have hc2 : 1 - c ≠ 0 := fun h => hc1 (sub_eq_zero.1 h).symm
      apply hK
      have : Complex.I = (z + c * w) / (1 - c) := by
        field_simp
        linear_combination -h3
      rw [this]
      exact div_mem (add_mem hzK (mul_mem hcK hwK)) (sub_mem h1K hcK)
end A338421

namespace A338421

/-- sign of the sine of `π x / (4 n)` is positive -/
def Ps (n : ℕ) (x : ℤ) : Prop := (0 < x ∧ x < 4*n) ∨ (8*n < x ∧ x < 12*n) ∨ (-(8*n) < x ∧ x < -(4*n))
def Ng (n : ℕ) (x : ℤ) : Prop := (-(4*n) < x ∧ x < 0) ∨ (4*n < x ∧ x < 8*n) ∨ (12*n < x ∧ x < 16*n)

def X1 (d n j : ℕ) : ℤ := if d = 1 then 8*j-3*n else if d = 2 then 8*j-4*n else 8*j-5*n
def X2 (d n b : ℕ) : ℤ := if d = 1 then 8*b-n else if d = 2 then 8*b else 8*b+n
def X3 (d n j b : ℕ) : ℤ := if d = 1 then 8*b-8*j+2*n else if d = 2 then 8*b-8*j+4*n else 8*b-8*j+6*n

def Cr (d n j b : ℕ) : Prop :=
  (Ps n (X1 d n j) ∧ Ps n (X2 d n b) ∧ Ps n (X3 d n j b)) ∨
  (Ng n (X1 d n j) ∧ Ng n (X2 d n b) ∧ Ng n (X3 d n j b))

open Classical in
noncomputable def ct (d n j : ℕ) : ℕ := ((Finset.range n).filter (fun b => Cr d n j b)).card

def tr (m : ℕ) : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 + p.2 < m)

lemma tr_card (m : ℕ) : 2 * (tr m).card = m * (m + 1) := by
  have h : (tr m).card = ∑ i ∈ Finset.range m, (m - i) := by
    unfold tr
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.card_filter]
    have : Finset.filter (fun y => i + y < m) (Finset.range m) = Finset.range (m - i) := by
      ext y; simp; omega
    rw [this, Finset.card_range]
  rw [h]
  have : ∀ k ≤ m, 2 * ∑ i ∈ Finset.range k, ((m:ℤ) - i) = k * (2 * m + 1 - k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih (by omega)]; push_cast; ring
  have h2 := this m le_rfl
  zify
  have h3 : ∑ i ∈ Finset.range m, (((m - i : ℕ)) : ℤ) = ∑ i ∈ Finset.range m, ((m:ℤ) - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.1 hi
    omega
  rw [h3, h2]; ring

open Classical in
lemma sum_ct (d n : ℕ) : ∑ j ∈ Finset.range n, ct d n j =
    ((Finset.range n ×ˢ Finset.range n).filter (fun p => Cr d n p.1 p.2)).card := by
  unfold ct
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.card_filter]

open Classical in
lemma two_tri (d n m1 m2 : ℕ) (f g : ℕ × ℕ → ℕ × ℕ)
    (hf : ∀ x y, x + y < m1 → (f (x,y)).1 < n ∧ (f (x,y)).2 < n ∧ Cr d n (f (x,y)).1 (f (x,y)).2)
    (hg : ∀ x y, x + y < m2 → (g (x,y)).1 < n ∧ (g (x,y)).2 < n ∧ Cr d n (g (x,y)).1 (g (x,y)).2)
    (hfi : ∀ x y x' y', x + y < m1 → x' + y' < m1 → f (x,y) = f (x',y') → x = x' ∧ y = y')
    (hgi : ∀ x y x' y', x + y < m2 → x' + y' < m2 → g (x,y) = g (x',y') → x = x' ∧ y = y')
    (hd : ∀ x y x' y', x + y < m1 → x' + y' < m2 → f (x,y) ≠ g (x',y'))
    (hs : ∀ j b, j < n → b < n → Cr d n j b → (∃ x y, x + y < m1 ∧ f (x,y) = (j,b)) ∨
      (∃ x y, x + y < m2 ∧ g (x,y) = (j,b))) :
    2 * ∑ j ∈ Finset.range n, ct d n j = m1 * (m1 + 1) + m2 * (m2 + 1) := by
  have key : (Finset.range n ×ˢ Finset.range n).filter (fun p => Cr d n p.1 p.2) =
      (tr m1).image f ∪ (tr m2).image g := by
    ext ⟨j, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
      Finset.mem_image, tr, Prod.exists]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases hs j b h1 h2 h3 with ⟨x, y, h, e⟩ | ⟨x, y, h, e⟩
      · left; exact ⟨x, y, ⟨⟨by omega, by omega⟩, h⟩, e⟩
      · right; exact ⟨x, y, ⟨⟨by omega, by omega⟩, h⟩, e⟩
    · rintro (⟨x, y, ⟨_, h⟩, e⟩ | ⟨x, y, ⟨_, h⟩, e⟩)
      · have := hf x y h; rw [e] at this; exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
      · have := hg x y h; rw [e] at this; exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  rw [sum_ct, key, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn,
    mul_add, tr_card, tr_card]
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
    simp only [tr, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at h h'
    have := hgi x y x' y' h.2 h'.2 e
    rw [this.1, this.2]
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
    simp only [tr, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at h h'
    have := hfi x y x' y' h.2 h'.2 e
    rw [this.1, this.2]
  · rw [Finset.disjoint_left]
    intro p h h'
    simp only [tr, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.exists] at h h'
    obtain ⟨x, y, h, e⟩ := h
    obtain ⟨x', y', h', e'⟩ := h'
    exact hd x y x' y' h.2 h'.2 (e.trans e'.symm)

/- opposite points: p = max a with 2a<n ; 2(x+y) < 4p - n -/
lemma S2 (n p m : ℕ) (hp : 2 * p < n ∧ n ≤ 2 * p + 2) (hm : 4 * p ≤ n + 2 * m ∧ n + 2 * m < 4 * p + 2)
    (hn : 3 ≤ n) :
    2 * ∑ j ∈ Finset.range n, ct 2 n j = m * (m + 1) + m * (m + 1) := by
  apply two_tri 2 n m m (fun q => (n - p + q.1, p - q.2)) (fun q => (p - q.1, n - p + q.2))
  all_goals simp only [Cr, X1, X2, X3, Ps, Ng, Prod.mk.injEq, ne_eq]
  all_goals norm_num
  · intro x y h; refine ⟨by omega, by omega, by omega⟩
  · intro x y h; refine ⟨by omega, by omega, by omega⟩
  · intro x y x' y' h h'; omega
  · intro x y x' y' h h'; omega
  · intro x y x' y' h h'; omega
  · intro j b hj hb h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨j + p - n, p - b, by omega, by omega, by omega⟩
    · right; exact ⟨p - j, b + p - n, by omega, by omega, by omega⟩

lemma S1 (n p m1 m2 : ℕ) (hp : 8 * p < 3 * n ∧ 3 * n < 8 * p + 8)
    (hm1 : 8 * p ≤ n + 4 * m1 ∧ n + 4 * m1 < 8 * p + 4)
    (hm2 : 5 * n ≤ 8 * p + 8 + 4 * m2 ∧ 8 * p + 8 + 4 * m2 < 5 * n + 4)
    (hn : 3 ≤ n) :
    2 * ∑ j ∈ Finset.range n, ct 1 n j = m1 * (m1 + 1) + m2 * (m2 + 1) := by
  apply two_tri 1 n m1 m2
    (fun q => (if q.1 ≤ p then p - q.1 else n + p - q.1, if q.2 < p then n + q.2 - p else q.2 - p))
    (fun q => (p + 1 + q.1, n - (p + 1) - q.2))
  all_goals simp only [Cr, X1, X2, X3, Ps, Ng, Prod.mk.injEq, ne_eq]
  all_goals norm_num
  · intro x y h
    split_ifs <;> refine ⟨by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro x y h; refine ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · intro x y x' y' h h'; split_ifs <;> omega
  · intro x y x' y' h h'; omega
  · intro x y x' y' h h'; split_ifs <;> omega
  · intro j b hj hb h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · right; exact ⟨j - (p + 1), n - (p + 1) - b, by omega, by omega, by omega⟩
    · left
      refine ⟨if j ≤ p then p - j else n + p - j, if b + p < n then b + p else b + p - n, ?_, ?_, ?_⟩ <;>
      split_ifs <;> omega

lemma S3 (n p m1 m2 : ℕ) (hp : 8 * p < 3 * n ∧ 3 * n < 8 * p + 8)
    (hm1 : 8 * p ≤ n + 4 * m1 ∧ n + 4 * m1 < 8 * p + 4)
    (hm2 : 5 * n ≤ 8 * p + 8 + 4 * m2 ∧ 8 * p + 8 + 4 * m2 < 5 * n + 4)
    (hn : 3 ≤ n) :
    2 * ∑ j ∈ Finset.range n, ct 3 n j = m1 * (m1 + 1) + m2 * (m2 + 1) := by
  apply two_tri 3 n m1 m2
    (fun q => (if q.1 < p then n + q.1 - p else q.1 - p, if q.2 ≤ p then p - q.2 else n + p - q.2))
    (fun q => (n - (p + 1) - q.1, p + 1 + q.2))
  all_goals simp only [Cr, X1, X2, X3, Ps, Ng, Prod.mk.injEq, ne_eq]
  all_goals norm_num
  · intro x y h
    split_ifs <;> refine ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · intro x y h; refine ⟨by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro x y x' y' h h'; split_ifs <;> omega
  · intro x y x' y' h h'; omega
  · intro x y x' y' h h'; split_ifs <;> omega
  · intro j b hj hb h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      refine ⟨if j + p < n then j + p else j + p - n, if b ≤ p then p - b else n + p - b, ?_, ?_, ?_⟩ <;>
      split_ifs <;> omega
    · right; exact ⟨n - (p + 1) - j, b - (p + 1), by omega, by omega, by omega⟩

open Classical in
lemma ct_Ico (d n j lo hi : ℕ) (hhi : hi ≤ n) (h : ∀ b < n, Cr d n j b ↔ lo ≤ b ∧ b < hi) :
    ct d n j = hi - lo := by
  unfold ct
  have : (Finset.range n).filter (fun b => Cr d n j b) = Finset.Ico lo hi := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact (h b h1).1 h2
    · rintro h1; exact ⟨by omega, (h b (by omega)).2 h1⟩
  rw [this, Nat.card_Ico]
end A338421

namespace A338421

/-- the unit vector at angle `2 π x / n` -/
noncomputable def e (n : ℕ) (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x / n : ℝ) * I)

def ry (n : ℕ) (P u : ℂ) (j : ℕ) : Set ℂ := {z | ∃ t : ℝ, 0 < t ∧ z = P + t * (u * e n j)}
def sec (n : ℕ) (P u : ℂ) (j : ℕ) : Set ℂ :=
  {z | ∃ t : ℝ, 0 < t ∧ ∃ x : ℝ, (j : ℝ) < x ∧ x < j + 1 ∧ z = P + t * (u * e n x)}

lemma e_add (n : ℕ) (x y : ℝ) : e n (x + y) = e n x * e n y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_norm (n : ℕ) (x : ℝ) : ‖e n x‖ = 1 := by
  unfold e; exact Complex.norm_exp_ofReal_mul_I _

lemma e_ne (n : ℕ) (x : ℝ) : e n x ≠ 0 := Complex.exp_ne_zero _

lemma e_zero (n : ℕ) : e n 0 = 1 := by simp [e]

lemma e_im (n : ℕ) (x : ℝ) : (e n x).im = Real.sin (2 * Real.pi * x / n) := by
  unfold e; rw [Complex.exp_ofReal_mul_I_im]
lemma e_re (n : ℕ) (x : ℝ) : (e n x).re = Real.cos (2 * Real.pi * x / n) := by
  unfold e; rw [Complex.exp_ofReal_mul_I_re]

lemma e_eq_iff (n : ℕ) (hn : 0 < n) (x y : ℝ) : e n x = e n y ↔ ∃ m : ℤ, x = y + n * m := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpi := Real.pi_ne_zero
  unfold e
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2 : ((2 * Real.pi * x / n : ℝ) : ℂ) = ((2 * Real.pi * y / n + m * (2 * Real.pi) : ℝ) : ℂ) := by
      have := mul_right_cancel₀ I_ne_zero (show ((2 * Real.pi * x / n : ℝ) : ℂ) * I =
        ((2 * Real.pi * y / n + m * (2 * Real.pi) : ℝ) : ℂ) * I by rw [hm]; push_cast; ring)
      exact this
    have h3 := Complex.ofReal_injective h2
    field_simp at h3
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hn2 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hm]; push_cast; field_simp
    try ring

lemma polar_inj (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1) (P : ℂ) (t t' x x' : ℝ) (ht : 0 < t) (ht' : 0 < t')
    (h : P + t * (u * e n x) = P + t' * (u * e n x')) : t = t' ∧ ∃ m : ℤ, x = x' + n * m := by
  have h1 : (t : ℂ) * (u * e n x) = t' * (u * e n x') := add_left_cancel h
  have h2 : t = t' := by
    have := congrArg norm h1
    simpa [hu, e_norm, abs_of_pos ht, abs_of_pos ht'] using this
  refine ⟨h2, ?_⟩
  rw [← e_eq_iff n hn]
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  subst h2
  exact mul_left_cancel₀ hu0 (mul_left_cancel₀ (by exact_mod_cast ht.ne') h1)

lemma polar_ex (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1) (P z : ℂ) (hz : z ≠ P) :
    ∃ t : ℝ, 0 < t ∧ ∃ x : ℝ, 0 ≤ x ∧ x < n ∧ z = P + t * (u * e n x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hw : (z - P) / u ≠ 0 := div_ne_zero (sub_ne_zero.2 hz) hu0
  have h1 := Complex.norm_mul_exp_arg_mul_I ((z - P) / u)
  set w := (z - P) / u with hwd
  have hz' : z = P + w * u := by rw [hwd]; field_simp; ring
  have key : ∀ x : ℝ, 2 * Real.pi * x / n = arg w ∨ 2 * Real.pi * x / n = arg w + 2 * Real.pi →
      z = P + (‖w‖ : ℝ) * (u * e n x) := by
    intro x hx
    have : e n x = Complex.exp (arg w * I) := by
      unfold e
      rcases hx with hx | hx
      · rw [hx]
      · rw [hx]; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [this, hz']; nth_rewrite 1 [← h1]; ring
  refine ⟨‖w‖, norm_pos_iff.2 hw, ?_⟩
  have hpi := Real.pi_pos
  rcases le_or_gt 0 (arg w) with h | h
  · refine ⟨arg w * n / (2 * Real.pi), by positivity, ?_, key _ (Or.inl (by field_simp))⟩
    rw [div_lt_iff₀ (by positivity)]
    have := arg_le_pi w
    nlinarith
  · refine ⟨(arg w + 2 * Real.pi) * n / (2 * Real.pi), ?_, ?_, key _ (Or.inr (by field_simp))⟩
    · have := neg_pi_lt_arg w
      have : 0 < arg w + 2 * Real.pi := by linarith
      positivity
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith

lemma sec_iff (n : ℕ) (hn : 3 ≤ n) (u : ℂ) (hu : ‖u‖ = 1) (P z : ℂ) (j : ℕ) (hj : j < n) :
    z ∈ sec n P u j ↔ 0 < ((z - P) * (u⁻¹ * e n (-j))).im ∧ ((z - P) * (u⁻¹ * e n (-(j + 1)))).im < 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hpi := Real.pi_pos
  have comp : ∀ t x y : ℝ, ((P + t * (u * e n x) - P) * (u⁻¹ * e n y)).im =
      t * Real.sin (2 * Real.pi * (x + y) / n) := by
    intro t x y
    have : (P + t * (u * e n x) - P) * (u⁻¹ * e n y) = t * e n (x + y) := by
      rw [e_add]; field_simp; ring
    rw [this, Complex.im_ofReal_mul, e_im]
  constructor
  · rintro ⟨t, ht, x, hx1, hx2, rfl⟩
    rw [comp, comp]
    constructor
    · apply mul_pos ht
      apply Real.sin_pos_of_pos_of_lt_pi
      · apply div_pos _ hn0; apply mul_pos (by positivity); linarith
      · rw [div_lt_iff₀ hn0]; nlinarith
    · apply mul_neg_of_pos_of_neg ht
      apply Real.sin_neg_of_neg_of_neg_pi_lt
      · apply div_neg_of_neg_of_pos _ hn0; apply mul_neg_of_pos_of_neg (by positivity); linarith
      · rw [lt_div_iff₀ hn0]; nlinarith
  · rintro ⟨h1, h2⟩
    have hzP : z ≠ P := by rintro rfl; simp at h1
    obtain ⟨t, ht, x, hx0, hxn, rfl⟩ := polar_ex n (by omega) u hu P z hzP
    rw [comp] at h1 h2
    have h1' : 0 < Real.sin (2 * Real.pi * (x + -j) / n) := pos_of_mul_pos_right h1 ht.le
    have h2' : Real.sin (2 * Real.pi * (x + -(j + 1)) / n) < 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg ht.le hc]
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    rcases lt_or_ge (j : ℝ) x with hjx | hjx
    · refine ⟨t, ht, x, hjx, ?_, rfl⟩
      by_contra hc
      push Not at hc
      have hlt : 2 * Real.pi * (x + -j) / n < Real.pi := by
        by_contra hge
        push Not at hge
        have : 0 ≤ Real.sin (2 * Real.pi * (x + -j) / n - Real.pi) := by
          apply Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          rw [sub_le_iff_le_add, div_le_iff₀ hn0]; nlinarith
        rw [Real.sin_sub_pi] at this
        linarith
      have : 0 ≤ Real.sin (2 * Real.pi * (x + -(j + 1)) / n) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · apply div_nonneg _ hn0.le; apply mul_nonneg (by positivity); linarith
        · refine le_trans ?_ hlt.le
          apply div_le_div_of_nonneg_right _ hn0.le; nlinarith
      linarith
    · exfalso
      have hlt : 2 * Real.pi * (x + -j) / n < -Real.pi := by
        by_contra hge
        push Not at hge
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * Real.pi * (x + -j) / n)
          (by apply div_nonpos_of_nonpos_of_nonneg _ hn0.le; nlinarith) hge
        linarith
      have : 0 ≤ Real.sin (2 * Real.pi * (x + -(j + 1)) / n + 2 * Real.pi) := by
        have h3 : 2 * Real.pi * (x + -(j + 1)) / n ≤ 2 * Real.pi * (x + -j) / n := by
          apply div_le_div_of_nonneg_right _ hn0.le; nlinarith
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · have : -(2 * Real.pi) ≤ 2 * Real.pi * (x + -(j + 1)) / n := by
            rw [le_div_iff₀ hn0]; nlinarith
          linarith
        · linarith
      rw [Real.sin_add_two_pi] at this
      linarith

lemma half_open (P c : ℂ) : IsOpen {z : ℂ | 0 < ((z - P) * c).im} :=
  isOpen_lt continuous_const (Complex.continuous_im.comp (by fun_prop))

lemma half_convex (P c : ℂ) : Convex ℝ {z : ℂ | 0 < ((z - P) * c).im} := by
  intro z hz w hw a b ha hb hab
  have hz' : 0 < ((z - P) * c).im := hz
  have hw' : 0 < ((w - P) * c).im := hw
  show 0 < ((a • z + b • w - P) * c).im
  have : ((a • z + b • w - P) * c).im = a * ((z - P) * c).im + b * ((w - P) * c).im := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp [Complex.mul_im]; ring
  rw [this]
  rcases ha.eq_or_lt with h | h
  · have : b = 1 := by linarith
    rw [← h, this]; linarith
  · nlinarith [mul_pos h hz', mul_nonneg hb hw'.le]

lemma sec_eq (n : ℕ) (hn : 3 ≤ n) (u : ℂ) (hu : ‖u‖ = 1) (P : ℂ) (j : ℕ) (hj : j < n) :
    sec n P u j = {z : ℂ | 0 < ((z - P) * (u⁻¹ * e n (-j))).im} ∩
      {z : ℂ | 0 < ((z - P) * (-(u⁻¹ * e n (-(j + 1))))).im} := by
  ext z
  rw [sec_iff n hn u hu P z j hj]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mul_neg, Complex.neg_im, neg_pos]

lemma sec_open (n : ℕ) (hn : 3 ≤ n) (u : ℂ) (hu : ‖u‖ = 1) (P : ℂ) (j : ℕ) (hj : j < n) :
    IsOpen (sec n P u j) := by
  rw [sec_eq n hn u hu P j hj]; exact (half_open _ _).inter (half_open _ _)
lemma sec_convex (n : ℕ) (hn : 3 ≤ n) (u : ℂ) (hu : ‖u‖ = 1) (P : ℂ) (j : ℕ) (hj : j < n) :
    Convex ℝ (sec n P u j) := by
  rw [sec_eq n hn u hu P j hj]; exact (half_convex _ _).inter (half_convex _ _)

lemma m_zero (n : ℕ) (x x' : ℝ) (m : ℤ) (h : x = x' + n * m) (h1 : x - x' < n) (h2 : x' - x < n) : m = 0 := by
  rcases lt_trichotomy m 0 with h0 | h0 | h0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    have hn : (0:ℝ) ≤ n := by positivity
    nlinarith
  · exact h0
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
    have hn : (0:ℝ) ≤ n := by positivity
    nlinarith

lemma cover (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1) (P z : ℂ) (hz : z ≠ P) :
    ∃ j < n, z ∈ ry n P u j ∨ z ∈ sec n P u j := by
  obtain ⟨t, ht, x, hx0, hxn, rfl⟩ := polar_ex n hn u hu P z hz
  refine ⟨⌊x⌋₊, (Nat.floor_lt hx0).2 hxn, ?_⟩
  rcases (Nat.floor_le hx0).eq_or_lt with h | h
  · left; exact ⟨t, ht, by rw [h]⟩
  · right; exact ⟨t, ht, x, h, Nat.lt_floor_add_one x, rfl⟩

lemma ne_P (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) (P : ℂ) (t x : ℝ) (ht : 0 < t) : P + t * (u * e n x) ≠ P := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  intro h
  have : (t : ℂ) * (u * e n x) = 0 := by linear_combination h
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact (mul_ne_zero ht' (mul_ne_zero hu0 (e_ne n x))) this

lemma sec_disj (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1) (P z : ℂ) (j j' : ℕ) (hj : j < n) (hj' : j' < n)
    (h : z ∈ sec n P u j) (h' : z ∈ sec n P u j') : j = j' := by
  obtain ⟨t, ht, x, h1, h2, rfl⟩ := h
  obtain ⟨t', ht', x', h1', h2', he⟩ := h'
  obtain ⟨-, m, hm⟩ := polar_inj n hn u hu P t t' x x' ht ht' he
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hjn' : (j' : ℝ) + 1 ≤ n := by exact_mod_cast hj'
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hj0' : (0 : ℝ) ≤ j' := by positivity
  have := m_zero n x x' m hm (by linarith) (by linarith)
  subst this
  simp at hm
  subst hm
  have a1 : (j : ℝ) < j' + 1 := by linarith
  have a2 : (j' : ℝ) < j + 1 := by linarith
  have a1 : j < j' + 1 := by exact_mod_cast a1
  have a2 : j' < j + 1 := by exact_mod_cast a2
  omega

lemma sec_ry (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1) (P z : ℂ) (j j' : ℕ) (hj : j < n) (hj' : j' < n)
    (h : z ∈ sec n P u j) (h' : z ∈ ry n P u j') : False := by
  obtain ⟨t, ht, x, h1, h2, rfl⟩ := h
  obtain ⟨t', ht', he⟩ := h'
  obtain ⟨-, m, hm⟩ := polar_inj n hn u hu P t t' x j' ht ht' he
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hjn' : (j' : ℝ) + 1 ≤ n := by exact_mod_cast hj'
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hj0' : (0 : ℝ) ≤ j' := by positivity
  have := m_zero n x j' m hm (by linarith) (by linarith)
  subst this
  simp at hm
  subst hm
  have a1 : j < j' := by exact_mod_cast h1
  have a2 : j' < j + 1 := by exact_mod_cast h2
  omega

lemma ry_disj (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1) (P z : ℂ) (j j' : ℕ) (hj : j < n) (hj' : j' < n)
    (h : z ∈ ry n P u j) (h' : z ∈ ry n P u j') : j = j' := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', he⟩ := h'
  obtain ⟨-, m, hm⟩ := polar_inj n hn u hu P t t' j j' ht ht' he
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hjn' : (j' : ℝ) + 1 ≤ n := by exact_mod_cast hj'
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hj0' : (0 : ℝ) ≤ j' := by positivity
  have := m_zero n j j' m hm (by linarith) (by linarith)
  subst this
  simp at hm
  exact hm
end A338421

namespace A338421

lemma intv (I : Set ℝ) (hI : I.OrdConnected) (hne : I.Nonempty)
    (hop : ∀ y ∈ I, ∃ ε > 0, ∀ x, |x - y| < ε → x ∈ I) (a b : ℝ) (hab : ∀ y ∈ I, a < y ∧ y < b) :
    ∃ m : ℤ, m ∉ {j : ℤ | (j : ℝ) ∈ I} ∧
      {j : ℤ | ∃ y ∈ I, (j : ℝ) < y ∧ y < j + 1} = insert m {j : ℤ | (j : ℝ) ∈ I} ∧
      {j : ℤ | (j : ℝ) ∈ I}.Finite := by
  have hup : ∀ j : ℤ, (j : ℝ) ∈ I → (∃ y ∈ I, (j : ℝ) < y ∧ y < j + 1) ∧
      (∃ y ∈ I, ((j - 1 : ℤ) : ℝ) < y ∧ y < ((j - 1 : ℤ) : ℝ) + 1) := by
    intro j hj
    obtain ⟨ε, hε, h⟩ := hop _ hj
    have hm1 : 0 < min (ε / 2) (1 / 2) := by positivity
    have hm2 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
    have hm3 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    refine ⟨⟨j + min (ε / 2) (1 / 2), h _ ?_, by linarith, by linarith⟩,
      ⟨j - min (ε / 2) (1 / 2), h _ ?_, by push_cast; linarith, by push_cast; linarith⟩⟩
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  have hJne : ∃ j : ℤ, ∃ y ∈ I, (j : ℝ) < y ∧ y < j + 1 := by
    obtain ⟨y, hy⟩ := hne
    rcases (Int.floor_le y).eq_or_lt with h | h
    · rw [← h] at hy
      exact ⟨_, (hup _ hy).1⟩
    · exact ⟨_, y, hy, h, Int.lt_floor_add_one y⟩
  have hbd : ∃ b' : ℤ, ∀ z : ℤ, (∃ y ∈ I, (z : ℝ) < y ∧ y < z + 1) → b' ≤ z := by
    refine ⟨⌊a⌋, ?_⟩
    rintro z ⟨y, hy, h1, h2⟩
    have h3 := (hab y hy).1
    have h4 := Int.floor_le a
    have : (⌊a⌋ : ℝ) < z + 1 := by linarith
    have : ⌊a⌋ < z + 1 := by exact_mod_cast this
    omega
  obtain ⟨m, ⟨y, hy, hy1, hy2⟩, hmin⟩ := Int.exists_least_of_bdd hbd hJne
  refine ⟨m, ?_, ?_, ?_⟩
  · intro hm
    have := hmin _ (hup m hm).2
    omega
  · ext j
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨y', hy', h1, h2⟩
      by_cases hjm : j = m
      · left; exact hjm
      · right
        have h3 := hmin j ⟨y', hy', h1, h2⟩
        have h4 : m + 1 ≤ j := by omega
        have h5 : (m : ℝ) + 1 ≤ j := by exact_mod_cast h4
        exact hI.out hy hy' ⟨by linarith, h1.le⟩
    · rintro (rfl | h)
      · exact ⟨y, hy, hy1, hy2⟩
      · exact (hup j h).1
  · apply (Set.finite_Icc ⌊a⌋ ⌈b⌉).subset
    intro j hj
    have := hab _ hj
    constructor
    · have h4 := Int.floor_le a
      have : (⌊a⌋ : ℝ) ≤ j := by linarith
      exact_mod_cast this
    · have h4 := Int.le_ceil b
      have : (j : ℝ) ≤ ⌈b⌉ := by linarith
      exact_mod_cast this

def IsCells (F : Finset (Set ℂ)) : Prop :=
  (∀ C ∈ F, IsOpen C ∧ Convex ℝ C ∧ C.Nonempty) ∧ (∀ C ∈ F, ∀ D ∈ F, ∀ z, z ∈ C → z ∈ D → C = D)

open Classical in
lemma lemC (F : Finset (Set ℂ)) (hF : IsCells F) (P v : ℂ)
    (hfin : {t : ℝ | 0 < t ∧ P + t * v ∉ ⋃₀ (F : Set (Set ℂ))}.Finite) :
    (F.filter (fun C => ∃ t : ℝ, 0 < t ∧ P + t * v ∈ C)).card =
      1 + {t : ℝ | 0 < t ∧ P + t * v ∉ ⋃₀ (F : Set (Set ℂ))}.ncard := by
  set D := {t : ℝ | 0 < t ∧ P + t * v ∉ ⋃₀ (F : Set (Set ℂ))} with hD
  let T : Set ℂ → Set ℝ := fun C => {t : ℝ | 0 < t ∧ P + t * v ∈ C}
  have hbdd : ∀ C, BddBelow (T C) := fun C => ⟨0, fun t ht => ht.1.le⟩
  have hopen : ∀ C ∈ F, ∀ t : ℝ, P + t * v ∈ C → ∃ ε > 0, ∀ s : ℝ, |s - t| < ε → P + s * v ∈ C := by
    intro C hC t ht
    have h1 : IsOpen ((fun s : ℝ => P + (s : ℂ) * v) ⁻¹' C) :=
      (hF.1 C hC).1.preimage (by fun_prop)
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1 t ht
    exact ⟨ε, hε, fun s hs => h2 (by rw [Metric.mem_ball, Real.dist_eq]; exact hs)⟩
  have hconv : ∀ C ∈ F, ∀ t1 t2 s : ℝ, t1 ∈ T C → t2 ∈ T C → t1 ≤ s → s ≤ t2 → s ∈ T C := by
    intro C hC t1 t2 s h1 h2 h3 h4
    refine ⟨lt_of_lt_of_le h1.1 h3, ?_⟩
    have hc : Convex ℝ ((fun s : ℝ => P + (s : ℂ) * v) ⁻¹' C) := by
      intro x hx y hy a b ha hb hab
      have := (hF.1 C hC).2.1 hx hy ha hb hab
      show P + ((a • x + b • y : ℝ) : ℂ) * v ∈ C
      convert this using 1
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp; ring
    exact hc.ordConnected.out h1.2 h2.2 ⟨h3, h4⟩
  have ha : ∀ C ∈ F, (T C).Nonempty → sInf (T C) ∉ T C := by
    intro C hC hne h
    obtain ⟨ε, hε, h2⟩ := hopen C hC _ h.2
    have hpos := h.1
    have hm1 : 0 < min (ε / 2) (sInf (T C) / 2) := by positivity
    have hm2 := min_le_left (ε / 2) (sInf (T C) / 2)
    have hm3 := min_le_right (ε / 2) (sInf (T C) / 2)
    have : sInf (T C) - min (ε / 2) (sInf (T C) / 2) ∈ T C :=
      ⟨by linarith, h2 _ (by rw [abs_lt]; constructor <;> linarith)⟩
    have := csInf_le (hbdd C) this
    linarith
  have hb : ∀ C ∈ F, ∀ t0 ∈ T C, ∀ s, sInf (T C) < s → s ≤ t0 → s ∈ T C := by
    intro C hC t0 h0 s h1 h2
    obtain ⟨t1, h3, h4⟩ := exists_lt_of_csInf_lt ⟨t0, h0⟩ h1
    exact hconv C hC t1 t0 s h3 h0 h4.le h2
  have hlt : ∀ C ∈ F, ∀ t0 ∈ T C, sInf (T C) < t0 := by
    intro C hC t0 h0
    rcases (csInf_le (hbdd C) h0).eq_or_lt with h | h
    · exact absurd (h ▸ h0) (ha C hC ⟨t0, h0⟩)
    · exact h
  have hc : ∀ C, (T C).Nonempty → 0 ≤ sInf (T C) := fun C hne => le_csInf hne (fun t ht => ht.1.le)
  have hmem : ∀ C ∈ F, (T C).Nonempty → sInf (T C) = 0 ∨ sInf (T C) ∈ D := by
    intro C hC hne
    rcases (hc C hne).eq_or_lt with h | h
    · left; exact h.symm
    · right
      refine ⟨h, ?_⟩
      rintro ⟨C', hC', h'⟩
      obtain ⟨ε, hε, h2⟩ := hopen C' hC' _ h'
      obtain ⟨t0, h0⟩ := hne
      have hl := hlt C hC t0 h0
      have hm1 : sInf (T C) < min (sInf (T C) + ε / 2) t0 := lt_min (by linarith) hl
      have hm2 := min_le_left (sInf (T C) + ε / 2) t0
      have h3 := hb C hC t0 h0 _ hm1 (min_le_right _ _)
      have h4 := h2 (min (sInf (T C) + ε / 2) t0) (by rw [abs_lt]; constructor <;> linarith)
      have := hF.2 C hC C' hC' _ h3.2 h4
      subst this
      exact ha C hC ⟨t0, h0⟩ ⟨h, h'⟩
  have himg : (F.filter (fun C => ∃ t : ℝ, 0 < t ∧ P + t * v ∈ C)).image (fun C => sInf (T C)) =
      insert 0 hfin.toFinset := by
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨C, ⟨hC, hne⟩, rfl⟩
      exact hmem C hC hne
    · intro hd
      have hd0 : 0 ≤ d := by rcases hd with h | h; exacts [h.ge, h.1.le]
      have hn : (D \ {d})ᶜ ∈ nhds d :=
        (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
      have ht0 : ∀ t : ℝ, d < t → t < d + ε → t ∉ D := by
        intro t h1 h2 h3
        have := hball (show t ∈ Metric.ball d ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        exact this ⟨h3, by simp; exact h1.ne'⟩
      have h1 := ht0 (d + ε / 2) (by linarith) (by linarith)
      have h2 : P + ((d + ε / 2 : ℝ) : ℂ) * v ∈ ⋃₀ (F : Set (Set ℂ)) := by
        by_contra h; exact h1 ⟨by linarith, h⟩
      obtain ⟨C, hC, h3⟩ := h2
      have h4 : d + ε / 2 ∈ T C := ⟨by linarith, h3⟩
      refine ⟨C, ⟨hC, _, h4⟩, ?_⟩
      show sInf (T C) = d
      have h5 := hmem C hC ⟨_, h4⟩
      have h6 := hlt C hC _ h4
      rcases lt_trichotomy (sInf (T C)) d with h | h | h
      · exfalso
        have h7 := hb C hC _ h4 d h (by linarith)
        rcases hd with hd | hd
        · have := h7.1; linarith
        · exact hd.2 ⟨C, hC, h7.2⟩
      · exact h
      · exfalso
        rcases h5 with h5 | h5
        · linarith
        · exact ht0 _ h (by linarith) h5
  have hinj : Set.InjOn (fun C => sInf (T C))
      (F.filter (fun C => ∃ t : ℝ, 0 < t ∧ P + t * v ∈ C) : Finset (Set ℂ)) := by
    intro C hC C' hC' he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hC hC'
    obtain ⟨hC, t0, h0⟩ := hC
    obtain ⟨hC', t0', h0'⟩ := hC'
    have he' : sInf (T C) = sInf (T C') := he
    have l1 := hlt C hC t0 h0
    have l2 := hlt C' hC' t0' h0'
    have h1 := hb C hC t0 h0 (min t0 t0') (lt_min l1 (by rw [he']; exact l2)) (min_le_left _ _)
    have h2 := hb C' hC' t0' h0' (min t0 t0') (lt_min (by rw [← he']; exact l1) l2) (min_le_right _ _)
    exact hF.2 C hC C' hC' _ h1.2 h2.2
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_insert_of_notMem, Set.ncard_eq_toFinset_card _ hfin,
    add_comm]
  intro h
  rw [Set.Finite.mem_toFinset] at h
  exact lt_irrefl _ h.1

lemma comp_card (F : Finset (Set ℂ)) (hF : IsCells F) :
    Nat.card (ConnectedComponents (⋃₀ (F : Set (Set ℂ)) : Set ℂ)) = F.card := by
  set X := (⋃₀ (F : Set (Set ℂ)) : Set ℂ) with hX
  have hch : ∀ x : X, ∃ C : F, (x : ℂ) ∈ (C : Set ℂ) := by
    rintro ⟨x, C, hC, hx⟩; exact ⟨⟨C, hC⟩, hx⟩
  choose c hc using hch
  have hcu : ∀ (x : X) (C : F), (x : ℂ) ∈ (C : Set ℂ) → c x = C := by
    intro x C h
    exact Subtype.ext (hF.2 _ (c x).2 _ C.2 _ (hc x) h)
  let g : X → Fin F.card := fun x => F.equivFin (c x)
  have hg : Continuous g := by
    rw [continuous_discrete_rng]
    intro i
    have : g ⁻¹' {i} = Subtype.val ⁻¹' ((F.equivFin.symm i : F) : Set ℂ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g]
      constructor
      · intro h; rw [← h]; simpa using hc x
      · intro h; rw [hcu x _ h]; simp
    rw [this]
    exact (hF.1 _ (F.equivFin.symm i).2).1.preimage continuous_subtype_val
  have hbij : Function.Bijective hg.connectedComponentsLift := by
    constructor
    · intro a b
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      intro h
      rw [Continuous.connectedComponentsLift_apply_coe, Continuous.connectedComponentsLift_apply_coe] at h
      have h1 : c x = c y := F.equivFin.injective h
      have hpre : IsPreconnected (Subtype.val ⁻¹' ((c x : F) : Set ℂ) : Set X) := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
        have : X ∩ ((c x : F) : Set ℂ) = ((c x : F) : Set ℂ) :=
          Set.inter_eq_right.2 (fun z hz => ⟨_, (c x).2, hz⟩)
        rw [this]
        exact (hF.1 _ (c x).2).2.1.isPreconnected
      rw [eq_comm, ConnectedComponents.coe_eq_coe']
      exact hpre.subset_connectedComponent (hc x) (by show (y : ℂ) ∈ ((c x : F) : Set ℂ); rw [h1]; exact hc y)
    · intro i
      obtain ⟨z, hz⟩ := (hF.1 _ (F.equivFin.symm i).2).2.2
      refine ⟨((⟨z, _, (F.equivFin.symm i).2, hz⟩ : X) : ConnectedComponents X), ?_⟩
      rw [Continuous.connectedComponentsLift_apply_coe]
      show F.equivFin (c _) = i
      rw [hcu _ _ hz]; simp
  rw [Nat.card_congr (Equiv.ofBijective _ hbij)]
  simp
end A338421

namespace A338421

lemma alg_aux (a b E K u c w : ℂ) (hu : u ≠ 0) (hK : K ≠ 0) (h6 : a * b * E = w * c) (h7 : b * K = c)
    (hc : c ≠ 0) : w = a * (u * (E * K⁻¹ * u⁻¹)) := by
  apply mul_right_cancel₀ hc
  rw [← h6, ← h7]; field_simp

lemma exF (n : ℕ) (hn : 3 ≤ n) (u : ℂ) (hu : ‖u‖ = 1) (P : ℂ) (C : Set ℂ) (ho : IsOpen C)
    (hc : Convex ℝ C) (hne : C.Nonempty) (hP : P ∉ C) :
    ∃ F : ℂ → ℝ, ContinuousOn F C ∧ ∃ κ : ℝ, ∀ z ∈ C, κ - n / 4 < F z ∧ F z < κ + n / 4 ∧
      z = P + (‖z - P‖ : ℝ) * (u * e n (F z)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi := Real.pi_pos
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc ho hP
  have hfw : ∀ w : ℂ, f w = w.re * f 1 + w.im * f I := by
    intro w
    have h1 : w = w.re • (1 : ℂ) + w.im • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul]; simp
  set c : ℂ := ⟨-(f 1), f I⟩ with hcd
  have hre : ∀ z ∈ C, 0 < ((z - P) * c).re := by
    intro z hz
    have h1 := hf z hz
    rw [hfw z, hfw P] at h1
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, hcd]
    nlinarith
  have hc0 : c ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := hne
    have := hre z hz
    rw [h] at this; simp at this
  refine ⟨fun z => (arg ((z - P) * c) - arg c - arg u) * n / (2 * Real.pi), ?_,
    (-arg c - arg u) * n / (2 * Real.pi), ?_⟩
  · intro z hz
    have h1 : ContinuousAt (fun z : ℂ => arg ((z - P) * c)) z :=
      (Complex.continuousAt_arg (Or.inl (hre z hz))).comp (f := fun z : ℂ => (z - P) * c)
        (by fun_prop)
    have h2 : ContinuousAt (fun z : ℂ => (arg ((z - P) * c) - arg c - arg u) * n / (2 * Real.pi)) z :=
      (((h1.sub continuousAt_const).sub continuousAt_const).mul continuousAt_const).div_const _
    exact h2.continuousWithinAt
  · intro z hz
    have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre z hz))
    rw [abs_lt] at h1
    have h2 : (arg ((z - P) * c) - arg c - arg u) * n / (2 * Real.pi) =
        (-arg c - arg u) * n / (2 * Real.pi) + arg ((z - P) * c) * n / (2 * Real.pi) := by ring
    have h3 : arg ((z - P) * c) * n / (2 * Real.pi) < n / 4 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have h4 : -(n / 4 : ℝ) < arg ((z - P) * c) * n / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    refine ⟨by dsimp only; rw [h2]; linarith, by dsimp only; rw [h2]; linarith, ?_⟩
    dsimp only
    have h5 : e n ((arg ((z - P) * c) - arg c - arg u) * n / (2 * Real.pi)) =
        Complex.exp (arg ((z - P) * c) * I) * (Complex.exp (arg c * I))⁻¹ * (Complex.exp (arg u * I))⁻¹ := by
      unfold e
      rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have : 2 * Real.pi * ((arg ((z - P) * c) - arg c - arg u) * n / (2 * Real.pi)) / n =
        arg ((z - P) * c) - arg c - arg u := by field_simp
      rw [this]; push_cast; ring
    have h6 := Complex.norm_mul_exp_arg_mul_I ((z - P) * c)
    have h7 := Complex.norm_mul_exp_arg_mul_I c
    have h8 := Complex.norm_mul_exp_arg_mul_I u
    rw [hu] at h8
    simp only [Complex.ofReal_one, one_mul] at h8
    rw [h5, h8]
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    have h9 : Complex.exp (arg c * I) ≠ 0 := Complex.exp_ne_zero _
    have h10 : (‖c‖ : ℂ) ≠ 0 := by simpa using hc0
    rw [norm_mul] at h6
    push_cast at h6
    have h11 := alg_aux _ _ _ _ u _ _ hu0 h9 h6 h7 hc0
    linear_combination h11

lemma e_mod (n : ℕ) (hn : 0 < n) (x : ℝ) (m : ℤ) : e n (x + n * m) = e n x := by
  rw [e_eq_iff n hn]; exact ⟨m, rfl⟩

open Classical in
lemma lemB (n : ℕ) (hn : 3 ≤ n) (u : ℂ) (hu : ‖u‖ = 1) (P : ℂ) (C : Set ℂ) (ho : IsOpen C)
    (hc : Convex ℝ C) (hne : C.Nonempty) :
    ((Finset.range n).filter (fun j => ∃ z ∈ C, z ∈ sec n P u j)).card =
      ((Finset.range n).filter (fun j => ∃ z ∈ C, z ∈ ry n P u j)).card + if P ∈ C then 0 else 1 := by
  by_cases hP : P ∈ C
  · rw [if_pos hP]
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho P hP
    have hz : ∀ x : ℝ, P + ((ε / 2 : ℝ) : ℂ) * (u * e n x) ∈ C := by
      intro x
      apply hb
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, hu, e_norm]
      simp only [Complex.norm_real, Real.norm_eq_abs, mul_one]
      rw [abs_of_pos (by linarith)]; linarith
    rw [Finset.filter_true_of_mem, Finset.filter_true_of_mem]
    · rfl
    · intro j _; exact ⟨_, hz j, ε / 2, by linarith, rfl⟩
    · intro j _; exact ⟨_, hz (j + 1 / 2), ε / 2, by linarith, j + 1 / 2, by linarith, by linarith, rfl⟩
  · rw [if_neg hP]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < n := by omega
    have hnz : (0 : ℤ) < n := by exact_mod_cast hn0
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    obtain ⟨F, hF, κ, hκ⟩ := exF n hn u hu P C ho hc hne hP
    have hpos : ∀ z ∈ C, 0 < ‖z - P‖ := by
      intro z hz; rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact hP hz
    have hIo : (F '' C).OrdConnected := (hc.isPreconnected.image F hF).ordConnected
    have hop : ∀ y ∈ F '' C, ∃ ε > 0, ∀ x, |x - y| < ε → x ∈ F '' C := by
      rintro _ ⟨z, hz, rfl⟩
      have hcont : Continuous (fun x : ℝ => P + (‖z - P‖ : ℝ) * (u * e n x)) := by
        unfold e; fun_prop
      have h1 : IsOpen ((fun x : ℝ => P + (‖z - P‖ : ℝ) * (u * e n x)) ⁻¹' C) := ho.preimage hcont
      have h2 : F z ∈ ((fun x : ℝ => P + (‖z - P‖ : ℝ) * (u * e n x)) ⁻¹' C) := by
        show P + (‖z - P‖ : ℝ) * (u * e n (F z)) ∈ C
        rw [← (hκ z hz).2.2]; exact hz
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h1 _ h2
      refine ⟨min ε (n / 2), by positivity, ?_⟩
      intro x hx
      have hx1 := lt_of_lt_of_le hx (min_le_left _ _)
      have hx2 := lt_of_lt_of_le hx (min_le_right _ _)
      have h3 : P + (‖z - P‖ : ℝ) * (u * e n x) ∈ C := hb (by rw [Metric.mem_ball, Real.dist_eq]; exact hx1)
      refine ⟨_, h3, ?_⟩
      have h4 := hκ _ h3
      have h5 := hκ z hz
      obtain ⟨-, m, hm⟩ := polar_inj n hn0 u hu P _ _ x _ (hpos z hz) (hpos _ h3) h4.2.2
      rw [abs_lt] at hx2
      have := m_zero n _ _ m hm (by linarith [h4.1, h4.2.1, h5.1, h5.2.1]) (by linarith [h4.1, h4.2.1, h5.1, h5.2.1])
      subst this
      simp at hm
      exact hm.symm
    obtain ⟨m0, hm0, hJ, hfin⟩ := intv (F '' C) hIo (hne.image F) hop (κ - n / 4) (κ + n / 4)
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨(hκ z hz).1, (hκ z hz).2.1⟩)
    let φ : ℤ → ℕ := fun j => (j % n).toNat
    have hφ : ∀ j : ℤ, ((φ j : ℕ) : ℤ) = j % n := fun j => Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
    have hφr : ∀ j : ℤ, ((φ j : ℕ) : ℝ) = j + n * ((-(j / n) : ℤ) : ℝ) := by
      intro j
      have h1 := hφ j
      have h2 := Int.emod_add_mul_ediv j n
      have h3 : ((φ j : ℕ) : ℤ) = j + n * (-(j / n)) := by rw [h1]; linarith
      exact_mod_cast h3
    have hφlt : ∀ j : ℤ, φ j < n := by
      intro j
      have h1 := hφ j
      have := Int.emod_lt_of_pos j hnz
      omega
    have hφe : ∀ (j' : ℕ) (m : ℤ), j' < n → φ (j' + n * m) = j' := by
      intro j' m hj
      have h1 := hφ (j' + n * m)
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at h1
      exact_mod_cast h1
    have hinj : Set.InjOn φ {j : ℤ | ∃ y ∈ F '' C, (j : ℝ) < y ∧ y < j + 1} := by
      rintro j ⟨_, ⟨z, hz, rfl⟩, h1, h2⟩ j' ⟨_, ⟨z', hz', rfl⟩, h1', h2'⟩ he
      have h3 := hφr j
      have h4 := hφr j'
      rw [he] at h3
      have h5 := hκ z hz
      have h6 := hκ z' hz'
      have h7 : (j : ℝ) = j' + n * ((-(j' / n) - (-(j / n)) : ℤ) : ℝ) := by
        push_cast at h3 h4 ⊢; linarith
      have := m_zero n _ _ _ h7 (by linarith [h5.1, h5.2.1, h6.1, h6.2.1]) (by linarith [h5.1, h5.2.1, h6.1, h6.2.1])
      rw [this] at h7
      simp at h7
      exact h7
    have hS : (((Finset.range n).filter (fun j => ∃ z ∈ C, z ∈ sec n P u j) : Finset ℕ) : Set ℕ) =
        φ '' {j : ℤ | ∃ y ∈ F '' C, (j : ℝ) < y ∧ y < j + 1} := by
      ext j'
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hj, z, hz, t, ht, x, hx1, hx2, hzz⟩
        have h5 := (hκ z hz).2.2
        obtain ⟨-, m, hm⟩ := polar_inj n hn0 u hu P _ _ _ _ (hpos z hz) ht (h5.symm.trans hzz)
        refine ⟨j' + n * m, ⟨F z, ⟨z, hz, rfl⟩, ?_, ?_⟩, hφe j' m hj⟩
        · push_cast; linarith
        · push_cast; linarith
      · rintro ⟨j, ⟨_, ⟨z, hz, rfl⟩, h1, h2⟩, rfl⟩
        refine ⟨hφlt j, z, hz, ‖z - P‖, hpos z hz, F z + n * ((-(j / n) : ℤ) : ℝ), ?_, ?_, ?_⟩
        · rw [hφr]; linarith
        · rw [hφr]; linarith
        · rw [e_mod n hn0]; exact (hκ z hz).2.2
    have hR : (((Finset.range n).filter (fun j => ∃ z ∈ C, z ∈ ry n P u j) : Finset ℕ) : Set ℕ) =
        φ '' {j : ℤ | (j : ℝ) ∈ F '' C} := by
      ext j'
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hj, z, hz, t, ht, hzz⟩
        have h5 := (hκ z hz).2.2
        obtain ⟨-, m, hm⟩ := polar_inj n hn0 u hu P _ _ _ _ (hpos z hz) ht (h5.symm.trans hzz)
        refine ⟨j' + n * m, ⟨z, hz, ?_⟩, hφe j' m hj⟩
        push_cast; exact hm
      · rintro ⟨j, ⟨z, hz, h1⟩, rfl⟩
        refine ⟨hφlt j, z, hz, ‖z - P‖, hpos z hz, ?_⟩
        rw [hφr, e_mod n hn0, ← h1]; exact (hκ z hz).2.2
    have hsub : {j : ℤ | (j : ℝ) ∈ F '' C} ⊆ {j : ℤ | ∃ y ∈ F '' C, (j : ℝ) < y ∧ y < j + 1} := by
      rw [hJ]; exact Set.subset_insert _ _
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hS, hR, hinj.ncard_image,
      (hinj.mono hsub).ncard_image, hJ, Set.ncard_insert_of_notMem hm0 hfin]

def star (n : ℕ) (P u : ℂ) : Set ℂ := {z | z = P ∨ ∃ j < n, z ∈ ry n P u j}

open Classical in
noncomputable def W (n : ℕ) (U : Set ℂ) (P u : ℂ) (j : ℕ) : ℕ :=
  if ry n P u j ⊆ U then 0 else 1 + (ry n P u j ∩ U).ncard

open Classical in
theorem step (n : ℕ) (hn : 3 ≤ n) (F : Finset (Set ℂ)) (hF : IsCells F) (U : Set ℂ)
    (hU : ⋃₀ (F : Set (Set ℂ)) = Uᶜ) (u : ℂ) (hu : ‖u‖ = 1) (P : ℂ)
    (hfin : ∀ j < n, ¬ ry n P u j ⊆ U → (ry n P u j ∩ U).Finite) :
    ∃ F' : Finset (Set ℂ), IsCells F' ∧ ⋃₀ (F' : Set (Set ℂ)) = (U ∪ star n P u)ᶜ ∧
      F'.card + (if P ∈ U then 0 else 1) = F.card + ∑ j ∈ Finset.range n, W n U P u j := by
  have hn0 : 0 < n := by omega
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hUm : ∀ z, z ∉ U ↔ ∃ C ∈ F, z ∈ C := by
    intro z
    have : z ∈ ⋃₀ (F : Set (Set ℂ)) ↔ z ∈ Uᶜ := by rw [hU]
    rw [Set.mem_compl_iff] at this
    rw [← this]; simp
  refine ⟨((F ×ˢ Finset.range n).filter (fun p => ∃ z ∈ p.1, z ∈ sec n P u p.2)).image
    (fun p => p.1 ∩ sec n P u p.2), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro C hC
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hC
    obtain ⟨⟨D, j⟩, ⟨⟨hD, hj⟩, z, hz, hz'⟩, rfl⟩ := hC
    exact ⟨(hF.1 D hD).1.inter (sec_open n hn u hu P j hj),
      (hF.1 D hD).2.1.inter (sec_convex n hn u hu P j hj), z, hz, hz'⟩
  · intro C hC C' hC' z hz hz'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hC hC'
    obtain ⟨⟨D, j⟩, ⟨⟨hD, hj⟩, -⟩, rfl⟩ := hC
    obtain ⟨⟨D', j'⟩, ⟨⟨hD', hj'⟩, -⟩, rfl⟩ := hC'
    have h1 := hF.2 D hD D' hD' z hz.1 hz'.1
    have h2 := sec_disj n hn0 u hu P z j j' hj hj' hz.2 hz'.2
    dsimp only at *
    rw [h1, h2]
  · ext z
    simp only [Set.mem_sUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Set.mem_compl_iff, Set.mem_union, not_or]
    constructor
    · rintro ⟨_, ⟨⟨D, j⟩, ⟨⟨hD, hj⟩, -⟩, rfl⟩, hz⟩
      refine ⟨(hUm z).2 ⟨D, hD, hz.1⟩, ?_⟩
      rintro (h | ⟨j', hj', h⟩)
      · obtain ⟨t, ht, x, -, -, h2⟩ := hz.2
        rw [h] at h2
        exact ne_P n u hu P t x ht h2.symm
      · exact sec_ry n hn0 u hu P z j j' hj hj' hz.2 h
    · rintro ⟨h1, h2⟩
      obtain ⟨D, hD, hz⟩ := (hUm z).1 h1
      have hzP : z ≠ P := fun h => h2 (Or.inl h)
      obtain ⟨j, hj, h | h⟩ := cover n hn0 u hu P z hzP
      · exact absurd (Or.inr ⟨j, hj, h⟩) h2
      · exact ⟨_, ⟨(D, j), ⟨⟨hD, hj⟩, z, hz, h⟩, rfl⟩, hz, h⟩
  · rw [Finset.card_image_of_injOn]
    · have h1 : ((F ×ˢ Finset.range n).filter (fun p => ∃ z ∈ p.1, z ∈ sec n P u p.2)).card =
          ∑ C ∈ F, (((Finset.range n).filter (fun j => ∃ z ∈ C, z ∈ ry n P u j)).card + if P ∈ C then 0 else 1) := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro C hC
        rw [← lemB n hn u hu P C (hF.1 C hC).1 (hF.1 C hC).2.1 (hF.1 C hC).2.2, Finset.card_filter]
      have h2 : ∑ C ∈ F, ((Finset.range n).filter (fun j => ∃ z ∈ C, z ∈ ry n P u j)).card =
          ∑ j ∈ Finset.range n, W n U P u j := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.card_filter]
        have h3 : F.filter (fun C => ∃ z ∈ C, z ∈ ry n P u j) =
            F.filter (fun C => ∃ t : ℝ, 0 < t ∧ P + t * (u * e n j) ∈ C) := by
          apply Finset.filter_congr
          intro C _
          constructor
          · rintro ⟨_, hz, t, ht, rfl⟩; exact ⟨t, ht, hz⟩
          · rintro ⟨t, ht, hz⟩; exact ⟨_, hz, t, ht, rfl⟩
        unfold W
        split_ifs with h
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro C hC ⟨z, hz, hz'⟩
          exact (hUm z).2 ⟨C, hC, hz⟩ (h hz')
        · have himg : ry n P u j ∩ U = (fun t : ℝ => P + t * (u * e n j)) ''
              {t : ℝ | 0 < t ∧ P + t * (u * e n j) ∉ ⋃₀ (F : Set (Set ℂ))} := by
            ext z
            simp only [hU, Set.mem_compl_iff, not_not, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨⟨t, ht, rfl⟩, h⟩; exact ⟨t, ⟨ht, h⟩, rfl⟩
            · rintro ⟨t, ⟨ht, h⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, h⟩
          have hinj : Function.Injective (fun t : ℝ => P + t * (u * e n j)) := by
            intro t t' h
            have h1 : (t : ℂ) * (u * e n j) = t' * (u * e n j) := add_left_cancel h
            exact_mod_cast mul_right_cancel₀ (mul_ne_zero hu0 (e_ne n j)) h1
          have hfin' := hfin j (Finset.mem_range.1 hj) h
          rw [himg] at hfin' ⊢
          rw [Set.ncard_image_of_injective _ hinj, h3]
          exact lemC F hF P (u * e n j) (Set.Finite.of_finite_image hfin' hinj.injOn)
      have h4 : (∑ C ∈ F, if P ∈ C then 0 else 1) + (if P ∈ U then 0 else 1) = F.card := by
        by_cases hPU : P ∈ U
        · rw [if_pos hPU, Finset.card_eq_sum_ones, add_zero]
          apply Finset.sum_congr rfl
          intro C hC
          rw [if_neg]
          intro h; exact (hUm P).2 ⟨C, hC, h⟩ hPU
        · rw [if_neg hPU]
          obtain ⟨C0, hC0, h0⟩ := (hUm P).1 hPU
          rw [← Finset.sum_erase_add _ _ hC0, if_pos h0]
          have : ∑ C ∈ F.erase C0, (if P ∈ C then 0 else 1) = (F.erase C0).card := by
            rw [Finset.card_eq_sum_ones]
            apply Finset.sum_congr rfl
            intro C hC
            rw [if_neg]
            intro h
            exact (Finset.mem_erase.1 hC).1 (hF.2 C (Finset.mem_erase.1 hC).2 C0 hC0 P h h0)
          rw [this, Finset.card_erase_of_mem hC0]
          have := Finset.card_pos.2 ⟨C0, hC0⟩
          omega
      rw [h1, Finset.sum_add_distrib, h2]
      omega
    · rintro ⟨D, j⟩ h ⟨D', j'⟩ h' he
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at h h' he
      obtain ⟨⟨hD, hj⟩, z, hz, hz'⟩ := h
      obtain ⟨⟨hD', hj'⟩, -⟩ := h'
      have h3 : z ∈ D' ∩ sec n P u j' := by rw [← he]; exact ⟨hz, hz'⟩
      have h1 := hF.2 D hD D' hD' z hz h3.1
      have h2 := sec_disj n hn0 u hu P z j j' hj hj' hz' h3.2
      rw [h1, h2]
end A338421

namespace A338421

lemma sin_Ps (n : ℕ) (hn : 0 < n) (x : ℤ) (h : Ps n x) : 0 < Real.sin (Real.pi * x / (4 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have key : ∀ y : ℝ, 0 < y → y < 4 * n → 0 < Real.sin (Real.pi * y / (4 * n)) := by
    intro y h1 h2
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key x (by exact_mod_cast h1) (by exact_mod_cast h2)
  · have h1' : (8 * n : ℝ) < x := by exact_mod_cast h1
    have h2' : (x : ℝ) < 12 * n := by exact_mod_cast h2
    have := key (x - 8 * n) (by linarith) (by linarith)
    rw [show Real.pi * (x - 8 * n) / (4 * n) = Real.pi * x / (4 * n) - 2 * Real.pi by field_simp; ring,
      Real.sin_sub_two_pi] at this
    exact this
  · have h1' : (-(8 * n) : ℝ) < x := by exact_mod_cast h1
    have h2' : (x : ℝ) < -(4 * n) := by exact_mod_cast h2
    have := key (x + 8 * n) (by linarith) (by linarith)
    rw [show Real.pi * (x + 8 * n) / (4 * n) = Real.pi * x / (4 * n) + 2 * Real.pi by field_simp; ring,
      Real.sin_add_two_pi] at this
    exact this

lemma sin_Ng (n : ℕ) (hn : 0 < n) (x : ℤ) (h : Ng n x) : Real.sin (Real.pi * x / (4 * n)) < 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h16 : 12 * (n : ℤ) < x
  · have h1 : Ps n (x - 12 * n) := by unfold Ps; unfold Ng at h; omega
    have := sin_Ps n hn _ h1
    push_cast at this
    rw [show Real.pi * (x - 12 * n) / (4 * n) = Real.pi * x / (4 * n) - Real.pi - 2 * Real.pi by field_simp; ring,
      Real.sin_sub_two_pi, Real.sin_sub_pi] at this
    linarith
  · have h1 : Ps n (x + 4 * n) := by unfold Ps; unfold Ng at h; omega
    have := sin_Ps n hn _ h1
    push_cast at this
    rw [show Real.pi * (x + 4 * n) / (4 * n) = Real.pi * x / (4 * n) + Real.pi by field_simp,
      Real.sin_add_pi] at this
    linarith

lemma sin_zero (n : ℕ) (hn : 0 < n) (x m : ℤ) (h : x = 4 * n * m) : Real.sin (Real.pi * x / (4 * n)) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [h]; push_cast
  rw [show Real.pi * (4 * n * m) / (4 * n) = m * Real.pi by field_simp]
  exact Real.sin_int_mul_pi m

lemma tri (n : ℕ) (x : ℤ) (h1 : -(8 * n) < x) (h2 : x < 16 * n) :
    Ps n x ∨ Ng n x ∨ ∃ m : ℤ, x = 4 * n * m := by
  by_cases a1 : x = -(4*n); · right; right; exact ⟨-1, by linarith⟩
  by_cases a2 : x = 0; · right; right; exact ⟨0, by linarith⟩
  by_cases a3 : x = 4*n; · right; right; exact ⟨1, by linarith⟩
  by_cases a4 : x = 8*n; · right; right; exact ⟨2, by linarith⟩
  by_cases a5 : x = 12*n; · right; right; exact ⟨3, by linarith⟩
  unfold Ps Ng; omega

lemma Ps_of (n : ℕ) (hn : 0 < n) (x : ℤ) (h1 : -(8 * n) < x) (h2 : x < 16 * n)
    (h : 0 < Real.sin (Real.pi * x / (4 * n))) : Ps n x := by
  rcases tri n x h1 h2 with h3 | h3 | ⟨m, h3⟩
  · exact h3
  · have := sin_Ng n hn x h3; linarith
  · have := sin_zero n hn x m h3; linarith
lemma Ng_of (n : ℕ) (hn : 0 < n) (x : ℤ) (h1 : -(8 * n) < x) (h2 : x < 16 * n)
    (h : Real.sin (Real.pi * x / (4 * n)) < 0) : Ng n x := by
  rcases tri n x h1 h2 with h3 | h3 | ⟨m, h3⟩
  · have := sin_Ps n hn x h3; linarith
  · exact h3
  · have := sin_zero n hn x m h3; linarith

noncomputable def rho (d : ℕ) : ℝ := if d = 2 then 2 else Real.sqrt 2
lemma rho_pos (d : ℕ) : 0 < rho d := by unfold rho; split_ifs <;> positivity

lemma e_I (n : ℕ) (hn : 0 < n) : e n (n / 4) = I := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold e
  rw [show 2 * Real.pi * (n / 4) / n = Real.pi / 2 by field_simp; ring]
  push_cast; exact Complex.exp_pi_div_two_mul_I
lemma e_Ipow (n : ℕ) (hn : 0 < n) (d : ℕ) : e n (d * n / 4) = I ^ d := by
  induction d with
  | zero => simp [e_zero]
  | succ d ih =>
    rw [pow_succ, ← ih, ← e_I n hn, ← e_add]; congr 1; push_cast; ring

lemma e_half (n : ℕ) (hn : 0 < n) : e n (n / 2) = -1 := by
  have := e_Ipow n hn 2
  rw [I_sq] at this
  rw [← this]; congr 1; push_cast; ring

lemma I_sub (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) :
    I ^ d - 1 = rho d * e n ((2 + d) * n / 8) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : e n (n / 8) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [e_re, show 2 * Real.pi * (n / 8) / n = Real.pi / 4 by field_simp; ring, Real.cos_pi_div_four]; simp
    · rw [e_im, show 2 * Real.pi * (n / 8) / n = Real.pi / 4 by field_simp; ring, Real.sin_pi_div_four]; simp
  have h2c : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by exact_mod_cast h2
  rcases hd with rfl | rfl | rfl
  · rw [show ((2 + (1:ℕ)) * n / 8 : ℝ) = n / 4 + n / 8 by push_cast; ring, e_add, e_I n hn, hs]
    simp only [rho]; norm_num
    linear_combination (-(1/2) * I + 1/2) * h2c - (1/2) * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * I_sq
  · rw [show ((2 + (2:ℕ)) * n / 8 : ℝ) = n / 2 by push_cast; ring, e_half n hn]
    simp only [rho]; norm_num
  · rw [show ((2 + (3:ℕ)) * n / 8 : ℝ) = n / 2 + n / 8 by push_cast; ring, e_add, e_half n hn, hs]
    simp only [rho]; norm_num
    linear_combination (1/2 * I + 1/2) * h2c

lemma cross_id (n : ℕ) (hn : 0 < n) (d j b : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (t s : ℝ)
    (h : 1 + t * e n j = I ^ d + s * (I ^ d * e n b)) :
    Real.sin (Real.pi * X3 d n j b / (4 * n)) * t = rho d * Real.sin (Real.pi * X2 d n b / (4 * n)) ∧
    Real.sin (Real.pi * X3 d n j b / (4 * n)) * s = rho d * Real.sin (Real.pi * X1 d n j / (4 * n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (t : ℂ) * e n j - s * e n (d * n / 4 + b) = rho d * e n ((2 + d) * n / 8) := by
    rw [e_add, e_Ipow n hn, ← I_sub n hn d hd]; linear_combination h
  have hr := congrArg Complex.re h1
  have hi := congrArg Complex.im h1
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, e_re, e_im] at hr hi
  set A := 2 * Real.pi * j / n with hA
  set B := 2 * Real.pi * (d * n / 4 + b) / n with hB
  set G := 2 * Real.pi * ((2 + d) * n / 8) / n with hG
  have e3 : Real.pi * X3 d n j b / (4 * n) = B - A := by
    rw [hA, hB]; unfold X3; rcases hd with rfl | rfl | rfl <;> norm_num <;> field_simp <;> ring
  have e2 : Real.pi * X2 d n b / (4 * n) = B - G := by
    rw [hG, hB]; unfold X2; rcases hd with rfl | rfl | rfl <;> norm_num <;> field_simp <;> ring
  have e1 : Real.pi * X1 d n j / (4 * n) = A - G := by
    rw [hG, hA]; unfold X1; rcases hd with rfl | rfl | rfl <;> norm_num <;> field_simp <;> ring
  rw [e1, e2, e3, Real.sin_sub, Real.sin_sub, Real.sin_sub]
  have h1 := Real.sin_sq_add_cos_sq B
  constructor
  · linear_combination Real.sin B * hr - Real.cos B * hi
  · linear_combination Real.sin A * hr - Real.cos A * hi

lemma cross_ex (n : ℕ) (hn : 0 < n) (d j b : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3)
    (h : Real.sin (Real.pi * X3 d n j b / (4 * n)) ≠ 0) :
    1 + ((rho d * Real.sin (Real.pi * X2 d n b / (4 * n)) / Real.sin (Real.pi * X3 d n j b / (4 * n)) : ℝ) : ℂ) * e n j
      = I ^ d + ((rho d * Real.sin (Real.pi * X1 d n j / (4 * n)) / Real.sin (Real.pi * X3 d n j b / (4 * n)) : ℝ) : ℂ)
        * (I ^ d * e n b) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set A := 2 * Real.pi * j / n with hA
  set B := 2 * Real.pi * (d * n / 4 + b) / n with hB
  set G := 2 * Real.pi * ((2 + d) * n / 8) / n with hG
  have e3 : Real.pi * X3 d n j b / (4 * n) = B - A := by
    rw [hA, hB]; unfold X3; rcases hd with rfl | rfl | rfl <;> norm_num <;> field_simp <;> ring
  have e2 : Real.pi * X2 d n b / (4 * n) = B - G := by
    rw [hG, hB]; unfold X2; rcases hd with rfl | rfl | rfl <;> norm_num <;> field_simp <;> ring
  have e1 : Real.pi * X1 d n j / (4 * n) = A - G := by
    rw [hG, hA]; unfold X1; rcases hd with rfl | rfl | rfl <;> norm_num <;> field_simp <;> ring
  rw [e3] at h
  rw [e1, e2, e3]
  have h1 : ((rho d * Real.sin (B - G) / Real.sin (B - A) : ℝ) : ℂ) * e n j
      - ((rho d * Real.sin (A - G) / Real.sin (B - A) : ℝ) : ℂ) * e n (d * n / 4 + b)
      = rho d * e n ((2 + d) * n / 8) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.re_ofReal_mul, e_re]
      rw [← hA, ← hB, ← hG]
      field_simp
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    · simp only [Complex.sub_im, Complex.im_ofReal_mul, e_im]
      rw [← hA, ← hB, ← hG]
      field_simp
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  rw [e_add, e_Ipow n hn, ← I_sub n hn d hd] at h1
  linear_combination h1

lemma range_X (d n j b : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (hj : j < n) (hb : b < n) :
    (-(8 * (n : ℤ)) < X1 d n j ∧ X1 d n j < 16 * n) ∧ (-(8 * (n : ℤ)) < X2 d n b ∧ X2 d n b < 16 * n) ∧
    (-(8 * (n : ℤ)) < X3 d n j b ∧ X3 d n j b < 16 * n) := by
  rcases hd with rfl | rfl | rfl <;> norm_num [X1, X2, X3] <;> omega

lemma cross_Cr (n : ℕ) (hn : 0 < n) (d j b : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (hj : j < n) (hb : b < n)
    (hX : Ps n (X1 d n j) ∨ Ng n (X1 d n j)) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (h : 1 + t * e n j = I ^ d + s * (I ^ d * e n b)) :
    Cr d n j b ∧ t = rho d * Real.sin (Real.pi * X2 d n b / (4 * n)) / Real.sin (Real.pi * X3 d n j b / (4 * n)) := by
  obtain ⟨h1, h2⟩ := cross_id n hn d j b hd t s h
  obtain ⟨r1, r2, r3⟩ := range_X d n j b hd hj hb
  have hr := rho_pos d
  have hA : Real.sin (Real.pi * X1 d n j / (4 * n)) ≠ 0 := by
    rcases hX with h | h
    · exact (sin_Ps n hn _ h).ne'
    · exact (sin_Ng n hn _ h).ne
  have hC : Real.sin (Real.pi * X3 d n j b / (4 * n)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h2
    exact (mul_ne_zero hr.ne' hA) h2.symm
  refine ⟨?_, by rw [eq_div_iff hC]; linarith⟩
  rcases lt_or_gt_of_ne hC with hC | hC
  · right
    have g1 : rho d * Real.sin (Real.pi * X1 d n j / (4 * n)) < 0 := by rw [← h2]; exact mul_neg_of_neg_of_pos hC hs
    have g2 : rho d * Real.sin (Real.pi * X2 d n b / (4 * n)) < 0 := by rw [← h1]; exact mul_neg_of_neg_of_pos hC ht
    exact ⟨Ng_of n hn _ r1.1 r1.2 (by by_contra hh; push Not at hh; nlinarith [mul_nonneg hr.le hh]),
      Ng_of n hn _ r2.1 r2.2 (by by_contra hh; push Not at hh; nlinarith [mul_nonneg hr.le hh]), Ng_of n hn _ r3.1 r3.2 hC⟩
  · left
    have g1 : 0 < rho d * Real.sin (Real.pi * X1 d n j / (4 * n)) := by rw [← h2]; exact mul_pos hC hs
    have g2 : 0 < rho d * Real.sin (Real.pi * X2 d n b / (4 * n)) := by rw [← h1]; exact mul_pos hC ht
    exact ⟨Ps_of n hn _ r1.1 r1.2 (pos_of_mul_pos_right g1 hr.le),
      Ps_of n hn _ r2.1 r2.2 (pos_of_mul_pos_right g2 hr.le), Ps_of n hn _ r3.1 r3.2 hC⟩


lemma tip_notMem (n : ℕ) (hn : 0 < n) (d j : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (hj : j < n)
    (hX : Ps n (X1 d n j) ∨ Ng n (X1 d n j)) (u : ℂ) (hu : ‖u‖ = 1) : u * I ^ d ∉ ry n u u j := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  rintro ⟨t, ht, h⟩
  have h1 : 1 + t * e n j = I ^ d + ((0 : ℝ) : ℂ) * (I ^ d * e n ((0 : ℕ) : ℝ)) := by
    apply mul_left_cancel₀ hu0; rw [Complex.ofReal_zero]; linear_combination -h
  have h2 := (cross_id n hn d j 0 hd t 0 h1).2
  rw [mul_zero] at h2
  have hA : Real.sin (Real.pi * X1 d n j / (4 * n)) ≠ 0 := by
    rcases hX with h | h
    · exact (sin_Ps n hn _ h).ne'
    · exact (sin_Ng n hn _ h).ne
  exact (mul_ne_zero (rho_pos d).ne' hA) h2.symm

lemma cnt (n : ℕ) (hn : 0 < n) (d j : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (hj : j < n)
    (hX : Ps n (X1 d n j) ∨ Ng n (X1 d n j)) (u v : ℂ) (hu : ‖u‖ = 1) (hv : v = u * I ^ d) :
    (ry n u u j ∩ star n v v).Finite ∧ (ry n u u j ∩ star n v v).ncard = ct d n j := by
  classical
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hvn : ‖v‖ = 1 := by rw [hv, norm_mul, hu, norm_pow, Complex.norm_I]; simp
  let p : ℕ → ℂ := fun b => u + ((rho d * Real.sin (Real.pi * X2 d n b / (4 * n)) /
    Real.sin (Real.pi * X3 d n j b / (4 * n)) : ℝ) : ℂ) * (u * e n j)
  have hr := rho_pos d
  have hp : ∀ b < n, Cr d n j b → p b ∈ ry n u u j ∧ p b ∈ ry n v v b := by
    intro b hb hC
    have hq : ∃ t s : ℝ, 0 < t ∧ 0 < s ∧ Real.sin (Real.pi * X3 d n j b / (4 * n)) ≠ 0 ∧
        t = rho d * Real.sin (Real.pi * X2 d n b / (4 * n)) / Real.sin (Real.pi * X3 d n j b / (4 * n)) ∧
        s = rho d * Real.sin (Real.pi * X1 d n j / (4 * n)) / Real.sin (Real.pi * X3 d n j b / (4 * n)) := by
      rcases hC with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · have b1 := sin_Ps n hn _ a1
        have b2 := sin_Ps n hn _ a2
        have b3 := sin_Ps n hn _ a3
        exact ⟨_, _, by positivity, by positivity, b3.ne', rfl, rfl⟩
      · have b1 := sin_Ng n hn _ a1
        have b2 := sin_Ng n hn _ a2
        have b3 := sin_Ng n hn _ a3
        exact ⟨_, _, div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr b2) b3,
          div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr b1) b3, b3.ne, rfl, rfl⟩
    obtain ⟨t, s, ht, hs, h3, h4, h5⟩ := hq
    have h6 := cross_ex n hn d j b hd h3
    rw [← h4, ← h5] at h6
    refine ⟨⟨t, ht, by simp only [p, ← h4]⟩, ⟨s, hs, ?_⟩⟩
    simp only [p, ← h4]
    rw [hv]; linear_combination u * h6
  have hS : ry n u u j ∩ star n v v = p '' (((Finset.range n).filter (fun b => Cr d n j b) : Finset ℕ) : Set ℕ) := by
    ext z
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hz, h | ⟨b, hb, s, hs, h⟩⟩
      · exfalso
        rw [h, hv] at hz
        exact tip_notMem n hn d j hd hj hX u hu hz
      · obtain ⟨t, ht, h'⟩ := hz
        have h1 : 1 + t * e n j = I ^ d + s * (I ^ d * e n b) := by
          apply mul_left_cancel₀ hu0; rw [hv] at h; linear_combination h - h'
        obtain ⟨h2, h3⟩ := cross_Cr n hn d j b hd hj hb hX t s ht hs h1
        exact ⟨b, ⟨hb, h2⟩, by simp only [p, ← h3]; exact h'.symm⟩
    · rintro ⟨b, ⟨hb, hC⟩, rfl⟩
      exact ⟨(hp b hb hC).1, Or.inr ⟨b, hb, (hp b hb hC).2⟩⟩
  have hinj : Set.InjOn p (((Finset.range n).filter (fun b => Cr d n j b) : Finset ℕ) : Set ℕ) := by
    intro b hb b' hb' h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hb hb'
    have h1 := (hp b hb.1 hb.2).2
    rw [h] at h1
    exact ry_disj n hn v hvn v _ b b' hb.1 hb'.1 h1 (hp b' hb'.1 hb'.2).2
  rw [hS]
  refine ⟨(Finset.finite_toSet _).image _, ?_⟩
  rw [hinj.ncard_image, Set.ncard_coe_finset]
  unfold ct
  congr
end A338421

namespace A338421

lemma e_conj (n : ℕ) (x : ℝ) : (starRingEnd ℂ) (e n x) = e n (-x) := by
  apply Complex.ext
  · rw [Complex.conj_re, e_re, e_re, show 2 * Real.pi * -x / n = -(2 * Real.pi * x / n) by ring, Real.cos_neg]
  · rw [Complex.conj_im, e_im, e_im, show 2 * Real.pi * -x / n = -(2 * Real.pi * x / n) by ring, Real.sin_neg]

lemma e_pow (n : ℕ) (x : ℝ) (k : ℕ) : e n x ^ k = e n (k * x) := by
  induction k with
  | zero => simp [e_zero]
  | succ k ih => rw [pow_succ, ih, ← e_add]; congr 1; push_cast; ring

lemma star_param (n : ℕ) (hn : 0 < n) (v z : ℂ) (h : z ∈ star n v v) :
    ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧ z = v + t * (v * e n j) := by
  rcases h with h | ⟨j, hj, t, ht, h⟩
  · exact ⟨0, hn, 0, le_rfl, by rw [h]; simp⟩
  · exact ⟨j, hj, t, ht.le, h⟩

lemma star_of_param (n : ℕ) (v : ℂ) (j : ℕ) (hj : j < n) (t : ℝ) (ht : 0 ≤ t) :
    v + t * (v * e n j) ∈ star n v v := by
  rcases ht.eq_or_lt with h | h
  · left; rw [← h]; simp
  · right; exact ⟨j, hj, t, h, rfl⟩

lemma star_rot (n : ℕ) (hn : 0 < n) (v z w v' : ℂ) (hv' : v' = w * v) (h : z ∈ star n v v) :
    w * z ∈ star n v' v' := by
  obtain ⟨j, hj, t, ht, rfl⟩ := star_param n hn v z h
  have := star_of_param n v' j hj t ht
  rw [hv'] at this ⊢
  convert this using 1; ring

lemma star_conj (n : ℕ) (hn : 0 < n) (v z v' : ℂ) (hv' : v' = (starRingEnd ℂ) v) (h : z ∈ star n v v) :
    (starRingEnd ℂ) z ∈ star n v' v' := by
  obtain ⟨j, hj, t, ht, rfl⟩ := star_param n hn v z h
  rw [map_add, map_mul, map_mul, e_conj, Complex.conj_ofReal, ← hv']
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · have := star_of_param n v' 0 hn t ht
    rw [h0]; simpa using this
  · have := star_of_param n v' (n - j) (by omega) t ht
    have h1 : e n ((n - j : ℕ) : ℝ) = e n (-(j : ℝ)) := by
      rw [e_eq_iff n hn]; refine ⟨1, ?_⟩; push_cast [hj.le]; ring
    rwa [h1] at this

lemma line_eq (n : ℕ) (v z : ℂ) (hv : v * (starRingEnd ℂ) v = 1) (j : ℕ) (t : ℝ)
    (h : z = v + t * (v * e n j)) :
    z - v = v ^ 2 * e n (2 * j) * ((starRingEnd ℂ) z - (starRingEnd ℂ) v) := by
  have h1 : e n (2 * j) * e n (-j) = e n j := by rw [← e_add]; congr 1; ring
  rw [h, map_add, map_mul, map_mul, e_conj, Complex.conj_ofReal]
  linear_combination (-(v * t * e n j)) * hv - (v ^ 2 * t * (starRingEnd ℂ) v) * h1

lemma conj_I' : (starRingEnd ℂ) I = -I := Complex.conj_I

lemma T021 (n : ℕ) (hn : 0 < n) (h8 : n % 8 ≠ 0) (z : ℂ) (h0 : z ∈ star n 1 1) (h2 : z ∈ star n (-1) (-1))
    (h1 : z ∈ star n I I) : z.im = 0 ∨ z.re = 0 := by
  obtain ⟨m, hm, q, hq⟩ : ∃ m, m % 2 = 1 ∧ ∃ q, 4 * m = n * q := by
    by_cases a1 : n % 2 = 1
    · exact ⟨n, a1, 4, by ring⟩
    · by_cases a2 : n % 4 = 2
      · exact ⟨n / 2, by omega, 2, by omega⟩
      · exact ⟨n / 4, by omega, 1, by omega⟩
  have hpow : ∀ j : ℕ, e n (2 * j) ^ (2 * m) = 1 := by
    intro j
    rw [e_pow]
    have h3 : ((2 * m : ℕ) : ℝ) * (2 * j) = 0 + n * ((q * j : ℕ) : ℤ) := by
      have : (4 * m : ℝ) = n * q := by exact_mod_cast hq
      push_cast; linear_combination (j : ℝ) * this
    rw [h3, e_mod n hn, e_zero]
  obtain ⟨a, _, t, _, ha⟩ := star_param n hn _ _ h0
  obtain ⟨b, _, s, _, hb⟩ := star_param n hn _ _ h2
  obtain ⟨c, _, r, _, hc⟩ := star_param n hn _ _ h1
  have g1 := line_eq n 1 z (by simp) a t ha
  have g2 := line_eq n (-1) z (by simp) b s hb
  have g3 := line_eq n I z (by rw [conj_I']; linear_combination -I_sq) c r hc
  have := triple m hm z ((starRingEnd ℂ) z) (e n (2 * a)) (e n (2 * b)) (e n (2 * c)) (hpow a) (hpow b) (hpow c)
    (by simpa using g1) (by simp at g2; linear_combination g2)
    (by rw [conj_I', I_sq] at g3; linear_combination g3)
  rcases this with h | h
  · left
    have := congrArg Complex.im h
    simp at this; linarith
  · right
    have := congrArg Complex.re h
    simp at this; linarith

lemma T023 (n : ℕ) (hn : 0 < n) (h8 : n % 8 ≠ 0) (z : ℂ) (h0 : z ∈ star n 1 1) (h2 : z ∈ star n (-1) (-1))
    (h3 : z ∈ star n (-I) (-I)) : z.im = 0 ∨ z.re = 0 := by
  have := T021 n hn h8 _ (star_conj n hn 1 z 1 (by simp) h0) (star_conj n hn (-1) z (-1) (by simp) h2)
    (star_conj n hn (-I) z I (by simp) h3)
  simpa using this

lemma T130 (n : ℕ) (hn : 0 < n) (h8 : n % 8 ≠ 0) (z : ℂ) (h1 : z ∈ star n I I) (h3 : z ∈ star n (-I) (-I))
    (h0 : z ∈ star n 1 1) : z.im = 0 ∨ z.re = 0 := by
  have := T023 n hn h8 _ (star_rot n hn I z (-I) 1 (by simp) h1) (star_rot n hn (-I) z (-I) (-1) (by simp) h3)
    (star_rot n hn 1 z (-I) (-I) (by simp) h0)
  simp at this
  tauto

lemma T132 (n : ℕ) (hn : 0 < n) (h8 : n % 8 ≠ 0) (z : ℂ) (h1 : z ∈ star n I I) (h3 : z ∈ star n (-I) (-I))
    (h2 : z ∈ star n (-1) (-1)) : z.im = 0 ∨ z.re = 0 := by
  have := T021 n hn h8 _ (star_rot n hn I z (-I) 1 (by simp) h1) (star_rot n hn (-I) z (-I) (-1) (by simp) h3)
    (star_rot n hn (-1) z (-I) I (by simp) h2)
  simp at this
  tauto

lemma im_form (n j : ℕ) (hn : 0 < n) : 2 * Real.pi * j / n = Real.pi * ((8 * j : ℤ) : ℝ) / (4 * n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp; ring

lemma sin_ne (n j : ℕ) (hj : j < n) (h0 : j ≠ 0) (h2 : 2 * j ≠ n) : Real.sin (2 * Real.pi * j / n) ≠ 0 := by
  have hn : 0 < n := by omega
  rw [im_form n j hn]
  have : Ps n (8 * j) ∨ Ng n (8 * j) := by unfold Ps Ng; omega
  rcases this with h | h
  · exact (sin_Ps n hn _ h).ne'
  · exact (sin_Ng n hn _ h).ne

lemma sin_eq (n j : ℕ) (hn : 0 < n) (h : j = 0 ∨ 2 * j = n) : Real.sin (2 * Real.pi * j / n) = 0 := by
  rw [im_form n j hn]
  rcases h with h | h
  · exact sin_zero n hn _ 0 (by rw [h]; simp)
  · exact sin_zero n hn _ 1 (by push_cast [← h]; ring)

lemma cos_form (n j : ℕ) (hn : 0 < n) : Real.cos (2 * Real.pi * j / n) = Real.sin (Real.pi * ((8 * j + 2 * n : ℤ) : ℝ) / (4 * n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; field_simp; ring

lemma cos_neg_iff (n j : ℕ) (hj : j < n) : Real.cos (2 * Real.pi * j / n) < 0 ↔ n < 4 * j ∧ 4 * j < 3 * n := by
  have hn : 0 < n := by omega
  rw [cos_form n j hn]
  constructor
  · intro h
    have := Ng_of n hn _ (by omega) (by omega) h
    unfold Ng at this; omega
  · intro h
    exact sin_Ng n hn _ (by unfold Ng; omega)

lemma odd_real (n : ℕ) (hn : n % 2 = 1) (z : ℂ) (h : z ∈ star n 1 1) (hz : z.im = 0) : 1 ≤ z.re := by
  obtain ⟨j, hj, t, ht, rfl⟩ := star_param n (by omega) _ _ h
  by_cases h0 : j = 0
  · rw [h0]; simp [e_zero]; exact ht
  · have h1 := sin_ne n j hj h0 (by omega)
    have h2 : (1 + (t : ℂ) * (1 * e n j)).im = t * Real.sin (2 * Real.pi * j / n) := by
      rw [one_mul, Complex.add_im, Complex.im_ofReal_mul, e_im]; simp
    rw [h2] at hz
    rcases mul_eq_zero.1 hz with h3 | h3
    · rw [h3]; simp
    · exact absurd h3 h1

lemma real_ge (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z.im = 0) (h : 1 ≤ z.re) : z ∈ star n 1 1 := by
  have := star_of_param n 1 0 hn (z.re - 1) (by linarith)
  convert this using 1
  apply Complex.ext <;> simp [e_zero, hz]

lemma even_real (n : ℕ) (hn : 0 < n) (h2 : n % 2 = 0) (z : ℂ) (hz : z.im = 0) : z ∈ star n 1 1 := by
  rcases le_total 1 z.re with h | h
  · exact real_ge n hn z hz h
  · have := star_of_param n 1 (n / 2) (by omega) (1 - z.re) (by linarith)
    have h3 : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
      have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
      linarith
    rw [h3, e_half n hn] at this
    convert this using 1
    apply Complex.ext <;> simp [hz]

lemma odd_S2 (n : ℕ) (hn : n % 2 = 1) (z : ℂ) (h : z ∈ star n (-1) (-1)) (hz : z.im = 0) : z.re ≤ -1 := by
  have := odd_real n hn _ (star_rot n (by omega) (-1) z (-1) 1 (by simp) h) (by simp [hz])
  simp at this; linarith
lemma odd_S1 (n : ℕ) (hn : n % 2 = 1) (z : ℂ) (h : z ∈ star n I I) (hz : z.re = 0) : 1 ≤ z.im := by
  have := odd_real n hn _ (star_rot n (by omega) I z (-I) 1 (by simp) h) (by simp [hz])
  simpa using this
lemma even_S2 (n : ℕ) (hn : 0 < n) (h2 : n % 2 = 0) (z : ℂ) (hz : z.im = 0) : z ∈ star n (-1) (-1) := by
  have := star_rot n hn 1 _ (-1) (-1) (by simp) (even_real n hn h2 (-z) (by simp [hz]))
  simpa using this
lemma even_S1 (n : ℕ) (hn : 0 < n) (h2 : n % 2 = 0) (z : ℂ) (hz : z.re = 0) : z ∈ star n I I := by
  have := star_rot n hn 1 _ I I (by simp) (even_real n hn h2 (-I * z) (by simp [hz]))
  have h3 : I * (-I * z) = z := by linear_combination (-z) * I_sq
  rwa [h3] at this
lemma real_le (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z.im = 0) (h : z.re ≤ -1) : z ∈ star n (-1) (-1) := by
  have := star_rot n hn 1 _ (-1) (-1) (by simp) (real_ge n hn (-z) (by simp [hz]) (by simp; linarith))
  simpa using this

lemma ry_star (n : ℕ) (P u : ℂ) (j : ℕ) (hj : j < n) : ry n P u j ⊆ star n P u :=
  fun _ hz => Or.inr ⟨j, hj, hz⟩

lemma ry_inf (n : ℕ) (P u : ℂ) (hu : u ≠ 0) (j : ℕ) : (ry n P u j).Infinite := by
  have : ry n P u j = (fun t : ℝ => P + t * (u * e n j)) '' Set.Ioi 0 := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  rw [this]
  apply (Set.Ioi_infinite (0 : ℝ)).image
  intro t _ t' _ h
  have h1 : (t : ℂ) * (u * e n j) = t' * (u * e n j) := add_left_cancel h
  exact_mod_cast mul_right_cancel₀ (mul_ne_zero hu (e_ne n j)) h1

lemma W_fin (n : ℕ) (U : Set ℂ) (P u : ℂ) (hu : u ≠ 0) (j : ℕ) (h : (ry n P u j ∩ U).Finite) :
    W n U P u j = 1 + (ry n P u j ∩ U).ncard := by
  unfold W
  rw [if_neg]
  intro hs
  rw [Set.inter_eq_left.2 hs] at h
  exact ry_inf n P u hu j h

lemma W_sub (n : ℕ) (U : Set ℂ) (P u : ℂ) (j : ℕ) (h : ry n P u j ⊆ U) : W n U P u j = 0 := by
  unfold W; rw [if_pos h]

lemma ct_zero (d n j : ℕ) (h : ¬ Ps n (X1 d n j) ∧ ¬ Ng n (X1 d n j)) : ct d n j = 0 := by
  classical
  unfold ct
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hC
  rcases hC with hC | hC
  · exact h.1 hC.1
  · exact h.2 hC.1

/-- coordinates of points of a ray from `-1` -/
lemma co2 (n j : ℕ) (z : ℂ) (h : z ∈ ry n (-1) (-1) j) : ∃ t : ℝ, 0 < t ∧
    z.re = -1 - t * Real.cos (2 * Real.pi * j / n) ∧ z.im = - t * Real.sin (2 * Real.pi * j / n) := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨t, ht, ?_, ?_⟩
  · rw [Complex.add_re, Complex.re_ofReal_mul, neg_one_mul, Complex.neg_re, Complex.neg_re, e_re]; simp; ring
  · rw [Complex.add_im, Complex.im_ofReal_mul, neg_one_mul, Complex.neg_im, Complex.neg_im, e_im]; simp

lemma co1 (n j : ℕ) (t : ℝ) : (I + t * (I * e n j)).re = - t * Real.sin (2 * Real.pi * j / n) ∧
    (I + t * (I * e n j)).im = 1 + t * Real.cos (2 * Real.pi * j / n) := by
  constructor
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re, e_im]; simp
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_mul_im, e_re]; simp

lemma co3 (n j : ℕ) (t : ℝ) : (-I + t * (-I * e n j)).re = t * Real.sin (2 * Real.pi * j / n) ∧
    (-I + t * (-I * e n j)).im = -1 - t * Real.cos (2 * Real.pi * j / n) := by
  constructor
  · rw [Complex.add_re, Complex.re_ofReal_mul, neg_mul, Complex.neg_re, Complex.neg_re, Complex.I_mul_re, e_im]; simp
  · rw [Complex.add_im, Complex.im_ofReal_mul, neg_mul, Complex.neg_im, Complex.neg_im, Complex.I_mul_im, e_re]; simp; ring

lemma axis_card (n j : ℕ) (hj : j < n) (v : ℂ) (hv : v = I ∨ v = -I) :
    (ry n v v j ∩ {z | z.im = 0}).Finite ∧
    (ry n v v j ∩ {z | z.im = 0}).ncard = if n < 4 * j ∧ 4 * j < 3 * n then 1 else 0 := by
  have him : ∀ t : ℝ, (v + t * (v * e n j)).im = 0 ↔ 1 + t * Real.cos (2 * Real.pi * j / n) = 0 := by
    intro t
    rcases hv with rfl | rfl
    · rw [(co1 n j t).2]
    · rw [(co3 n j t).2]; constructor <;> intro h <;> linarith
  have hc := cos_neg_iff n j hj
  split_ifs with h
  · have hcs := hc.2 h
    have : ry n v v j ∩ {z | z.im = 0} =
        {v + ((-1 / Real.cos (2 * Real.pi * j / n) : ℝ) : ℂ) * (v * e n j)} := by
      ext z
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hz⟩
        have h1 := (him t).1 hz
        have : t = -1 / Real.cos (2 * Real.pi * j / n) := by
          rw [eq_div_iff hcs.ne]; linarith
        rw [← this]; rfl
      · intro hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        refine ⟨⟨_, div_pos_of_neg_of_neg (by norm_num) hcs, rfl⟩, ?_⟩
        show Complex.im _ = 0
        rw [him, neg_div, neg_mul, one_div, inv_mul_cancel₀ hcs.ne]; norm_num
    rw [this]; exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩
  · have : ry n v v j ∩ {z | z.im = 0} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨t, ht, rfl⟩, hz⟩
      have h1 := (him t).1 hz
      have h2 : 0 ≤ Real.cos (2 * Real.pi * j / n) := by
        by_contra h3; push Not at h3; exact h (hc.1 h3)
      nlinarith [mul_nonneg ht.le h2]
    rw [this]; exact ⟨Set.finite_empty, Set.ncard_empty _⟩

lemma axis_card' (n j : ℕ) (hj : j < n) (h8 : n % 8 ≠ 0) :
    (ry n (-I) (-I) j ∩ {z | z.im = 0 ∧ (1 ≤ z.re ∨ z.re ≤ -1)}).Finite ∧
    (ry n (-I) (-I) j ∩ {z | z.im = 0 ∧ (1 ≤ z.re ∨ z.re ≤ -1)}).ncard =
      if (2 * n < 8 * j ∧ 8 * j < 3 * n) ∨ (5 * n < 8 * j ∧ 8 * j < 6 * n) then 1 else 0 := by
  have hn : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨f1, f2⟩ := axis_card n j hj (-I) (Or.inr rfl)
  have hsub : ry n (-I) (-I) j ∩ {z | z.im = 0 ∧ (1 ≤ z.re ∨ z.re ≤ -1)} ⊆ ry n (-I) (-I) j ∩ {z | z.im = 0} :=
    fun z hz => ⟨hz.1, hz.2.1⟩
  refine ⟨f1.subset hsub, ?_⟩
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have p1 : Real.sin (Real.pi * ((8 * j + n : ℤ) : ℝ) / (4 * n)) =
      (Real.sin (2 * Real.pi * j / n) + Real.cos (2 * Real.pi * j / n)) * (Real.sqrt 2 / 2) := by
    rw [show Real.pi * ((8 * j + n : ℤ) : ℝ) / (4 * n) = 2 * Real.pi * j / n + Real.pi / 4 by
      push_cast; field_simp; ring, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have p2 : Real.sin (Real.pi * ((8 * j - n : ℤ) : ℝ) / (4 * n)) =
      (Real.sin (2 * Real.pi * j / n) - Real.cos (2 * Real.pi * j / n)) * (Real.sqrt 2 / 2) := by
    rw [show Real.pi * ((8 * j - n : ℤ) : ℝ) / (4 * n) = 2 * Real.pi * j / n - Real.pi / 4 by
      push_cast; field_simp; ring, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hkey : ∀ z ∈ ry n (-I) (-I) j ∩ {z | z.im = 0}, (1 ≤ z.re ∨ z.re ≤ -1) ↔
      ((2 * n < 8 * j ∧ 8 * j < 3 * n) ∨ (5 * n < 8 * j ∧ 8 * j < 6 * n)) := by
    rintro z ⟨⟨t, ht, rfl⟩, hz⟩
    have h1 : (-I + t * (-I * e n j)).im = 0 := hz
    rw [(co3 n j t).2] at h1
    rw [(co3 n j t).1]
    have hcs : Real.cos (2 * Real.pi * j / n) < 0 := by
      by_contra h3; push Not at h3; nlinarith [mul_nonneg ht.le h3]
    have hr := (cos_neg_iff n j hj).1 hcs
    constructor
    · rintro (h | h)
      · left
        have h4 : 0 ≤ Real.sin (2 * Real.pi * j / n) + Real.cos (2 * Real.pi * j / n) := by
          by_contra h5; push Not at h5; nlinarith [mul_pos_of_neg_of_neg h5 (neg_neg_of_pos ht)]
        have h5 : 0 ≤ Real.sin (Real.pi * ((8 * j + n : ℤ) : ℝ) / (4 * n)) := by rw [p1]; positivity
        by_contra h6
        have := sin_Ng n hn (8 * j + n) (by unfold Ng; omega)
        linarith
      · right
        have h4 : 0 ≤ -(Real.sin (2 * Real.pi * j / n) - Real.cos (2 * Real.pi * j / n)) := by
          by_contra h5; push Not at h5
          have h7 : 0 < Real.sin (2 * Real.pi * j / n) - Real.cos (2 * Real.pi * j / n) := by linarith
          nlinarith [mul_pos h7 ht]
        have h5 : 0 ≤ -Real.sin (Real.pi * ((8 * j - n : ℤ) : ℝ) / (4 * n)) := by
          rw [p2, ← neg_mul]; positivity
        by_contra h6
        have := sin_Ps n hn (8 * j - n) (by unfold Ps; omega)
        linarith
    · rintro (h | h)
      · left
        have := sin_Ps n hn (8 * j + n) (by unfold Ps; omega)
        rw [p1] at this
        have h7 := pos_of_mul_pos_left this (by positivity)
        nlinarith [mul_pos h7 ht]
      · right
        have := sin_Ng n hn (8 * j - n) (by unfold Ng; omega)
        rw [p2] at this
        have h7 : Real.sin (2 * Real.pi * j / n) - Real.cos (2 * Real.pi * j / n) < 0 := by
          by_contra h8; push Not at h8
          have : 0 ≤ (Real.sin (2 * Real.pi * j / n) - Real.cos (2 * Real.pi * j / n)) * (Real.sqrt 2 / 2) := by positivity
          linarith
        nlinarith [mul_pos_of_neg_of_neg h7 (neg_neg_of_pos ht)]
  split_ifs with h
  · have : ry n (-I) (-I) j ∩ {z | z.im = 0 ∧ (1 ≤ z.re ∨ z.re ≤ -1)} = ry n (-I) (-I) j ∩ {z | z.im = 0} :=
      Set.Subset.antisymm hsub (fun z hz => ⟨hz.1, hz.2, (hkey z hz).2 h⟩)
    rw [this, f2, if_pos (by omega)]
  · have : ry n (-I) (-I) j ∩ {z | z.im = 0 ∧ (1 ≤ z.re ∨ z.re ≤ -1)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hz
      exact h ((hkey z (hsub hz)).1 hz.2.2)
    rw [this, Set.ncard_empty]
end A338421

namespace A338421
open OMA.S_oeis_a338421_c2

lemma sum_Ico' (n lo hi c : ℕ) (h : hi ≤ n) :
    ∑ j ∈ Finset.range n, (if lo ≤ j ∧ j < hi then c else 0) = (hi - lo) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (Finset.range n).filter (fun j => lo ≤ j ∧ j < hi) = Finset.Ico lo hi := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]

lemma sum_one (n a c : ℕ) (h : a < n) : ∑ j ∈ Finset.range n, (if j = a then c else 0) = c := by
  rw [Finset.sum_ite_eq']; simp [h]

lemma dir_eq (n : ℕ) (k : Fin 4) (j : Fin n) : dir n k j = pt k * e n (j : ℕ) := by
  unfold dir e; congr 2; push_cast; ring

lemma pt_norm (k : Fin 4) : ‖pt k‖ = 1 := by unfold pt; rw [norm_pow, Complex.norm_I]; simp

lemma ray_union (n : ℕ) (hn : 0 < n) (h8 : n % 8 ≠ 0) :
    (⋃ (k : Fin 4) (j : Fin n), ray n k j) = ⋃ k : Fin 4, star n (pt k) (pt k) := by
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨k, j, t, ht, rfl, -⟩
    refine ⟨k, ?_⟩
    rw [dir_eq]
    rcases ht.eq_or_lt with h | h
    · left; rw [← h]; simp
    · right; exact ⟨j, j.2, t, h, rfl⟩
  · rintro ⟨k, h | ⟨j, hj, t, ht, rfl⟩⟩
    · refine ⟨k, ⟨0, hn⟩, 0, le_rfl, by rw [h]; simp, ?_⟩
      intro s h1 h2; linarith
    · by_cases hb : ∃ s : ℝ, 0 < s ∧ s < t ∧ ∃ l : Fin 4, pt k + s * (pt k * e n j) = pt l
      · obtain ⟨s, hs, hst, l, hl⟩ := hb
        have hk0 : pt k ≠ 0 := by intro h; have := pt_norm k; rw [h] at this; simp at this
        obtain ⟨d, hd, hld⟩ : ∃ d < 4, pt l = pt k * I ^ d := by
          refine ⟨(l + 4 - k : ℕ) % 4, Nat.mod_lt _ (by norm_num), ?_⟩
          unfold pt
          rw [← pow_add, Complex.I_pow_eq_pow_mod, Complex.I_pow_eq_pow_mod (k + _)]
          congr 1; omega
        have hmem : pt k * I ^ d ∈ ry n (pt k) (pt k) j := ⟨s, hs, by rw [← hld, hl]⟩
        have hd2 : d = 2 := by
          by_contra hne
          have h013 : d = 0 ∨ d = 1 ∨ d = 3 := by omega
          rcases h013 with rfl | rfl | rfl
          · rw [pow_zero, mul_one, ← mul_one (pt k)] at hmem
            rw [pow_zero, mul_one] at hld
            rw [hld] at hl
            exact ne_P n (pt k) (pt_norm k) (pt k) s j hs hl
          · exact tip_notMem n hn 1 j (by omega) hj (by norm_num [X1, Ps, Ng]; omega) _ (pt_norm k) hmem
          · exact tip_notMem n hn 3 j (by omega) hj (by norm_num [X1, Ps, Ng]; omega) _ (pt_norm k) hmem
        rw [hd2, I_sq] at hld
        have h1 : (s : ℂ) * e n j = -2 := by
          apply mul_left_cancel₀ hk0
          rw [hld] at hl; linear_combination hl
        have h2 : s = 2 := by
          have := congrArg norm h1
          simpa [e_norm, abs_of_pos hs] using this
        have h3 : e n j = -1 := by
          rw [h2] at h1; push_cast at h1; linear_combination h1 / 2
        refine ⟨l, ⟨0, hn⟩, t - 2, by linarith, ?_, ?_⟩
        · rw [dir_eq, h3, hld]; simp [e_zero]; ring
        · intro s' h4 h5 l' h6
          rw [dir_eq] at h6
          have h7 : pt l * ((1 + s' : ℝ) : ℂ) = pt l' := by
            rw [← h6]; simp [e_zero]; ring
          have := congrArg norm h7
          rw [norm_mul, pt_norm, pt_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
          linarith
      · refine ⟨k, ⟨j, hj⟩, t, ht.le, by rw [dir_eq], ?_⟩
        intro s h1 h2 l h3
        rw [dir_eq] at h3
        exact hb ⟨s, h1, h2, l, h3⟩

lemma four_union (n : ℕ) : ⋃ k : Fin 4, star n (pt k) (pt k) =
    ((star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I) ∪ star n (-I) (-I) := by
  have p0 : pt 0 = 1 := by simp [pt]
  have p1 : pt 1 = I := by simp [pt]
  have p2 : pt 2 = -1 := by simp [pt]
  have p3 : pt 3 = -I := by simp [pt, pow_succ]
  ext z
  simp only [Set.mem_iUnion, Fin.exists_fin_succ, Set.mem_union]
  simp only [Fin.exists_fin_zero]
  have e1 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have e2 : Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Fin 4) := rfl
  have e3 : Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Fin 4) := rfl
  rw [e1, e2, e3, p0, p1, p2, p3]
  tauto
end A338421

namespace A338421

lemma w2 (n : ℕ) (hn : 3 ≤ n) (j : ℕ) (hj : j < n) :
    (ry n (-1) (-1) j ⊆ star n 1 1 ∨ (ry n (-1) (-1) j ∩ star n 1 1).Finite) ∧
    W n (star n 1 1) (-1) (-1) j + (if n % 2 = 0 ∧ (j = 0 ∨ 2 * j = n) then 1 else 0) = 1 + ct 2 n j := by
  have hn0 : 0 < n := by omega
  by_cases hax : j = 0 ∨ 2 * j = n
  · have hs := sin_eq n j hn0 hax
    have hct : ct 2 n j = 0 := ct_zero 2 n j (by norm_num [X1, Ps, Ng]; omega)
    have hre : ∀ z ∈ ry n (-1) (-1) j, z.im = 0 := by
      intro z hz
      obtain ⟨t, _, _, h⟩ := co2 n j z hz
      rw [h, hs, mul_zero]
    by_cases h2 : n % 2 = 0
    · have hsub : ry n (-1) (-1) j ⊆ star n 1 1 := fun z hz => even_real n hn0 h2 z (hre z hz)
      rw [if_pos ⟨h2, hax⟩, W_sub _ _ _ _ _ hsub, hct]
      exact ⟨Or.inl hsub, rfl⟩
    · have hj0 : j = 0 := by omega
      have he : ry n (-1) (-1) j ∩ star n 1 1 = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hz, hz'⟩
        have h1 := odd_real n (by omega) z hz' (hre z hz)
        obtain ⟨t, ht, h, _⟩ := co2 n j z hz
        rw [hj0] at h
        simp at h
        linarith
      have hf : (ry n (-1) (-1) j ∩ star n 1 1).Finite := by rw [he]; exact Set.finite_empty
      rw [if_neg (by omega), W_fin _ _ _ _ (by simp) _ hf, he, hct, Set.ncard_empty]
      exact ⟨Or.inr Set.finite_empty, rfl⟩
  · obtain ⟨h1, h2⟩ := cnt n hn0 2 j (by omega) hj (by norm_num [X1, Ps, Ng]; omega) (-1) 1 (by simp) (by simp)
    rw [if_neg (by omega), W_fin _ _ _ _ (by simp) _ h1, h2]
    exact ⟨Or.inr h1, rfl⟩

lemma S2_mirror (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z.re = 0) (h : z ∈ star n 1 1) : z ∈ star n (-1) (-1) := by
  have h1 := star_rot n hn 1 _ (-1) (-1) (by simp) (star_conj n hn 1 z 1 (by simp) h)
  convert h1 using 1
  apply Complex.ext <;> simp [hz]
lemma S0_mirror (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z.re = 0) (h : z ∈ star n (-1) (-1)) : z ∈ star n 1 1 := by
  have h1 := star_rot n hn (-1) _ (-1) 1 (by simp) (star_conj n hn (-1) z (-1) (by simp) h)
  convert h1 using 1
  apply Complex.ext <;> simp [hz]

lemma w1 (n : ℕ) (hn : 3 ≤ n) (h8 : n % 8 ≠ 0) (j : ℕ) (hj : j < n) :
    (ry n I I j ∩ (star n 1 1 ∪ star n (-1) (-1))).Finite ∧
    W n (star n 1 1 ∪ star n (-1) (-1)) I I j +
      (if j = 0 ∨ 2 * j = n then ct 1 n j else if n % 2 = 0 ∧ n < 4 * j ∧ 4 * j < 3 * n then 1 else 0)
      = 1 + ct 3 n j + ct 1 n j := by
  have hn0 : 0 < n := by omega
  obtain ⟨fA, cA⟩ := cnt n hn0 3 j (by omega) hj (by norm_num [X1, Ps, Ng]; omega) I 1 (by simp)
    (by linear_combination (-I^2 + 1) * I_sq)
  obtain ⟨fB, cB⟩ := cnt n hn0 1 j (by omega) hj (by norm_num [X1, Ps, Ng]; omega) I (-1) (by simp)
    (by simp)
  have hU : ry n I I j ∩ (star n 1 1 ∪ star n (-1) (-1)) =
      (ry n I I j ∩ star n 1 1) ∪ (ry n I I j ∩ star n (-1) (-1)) := Set.inter_union_distrib_left _ _ _
  have fU : (ry n I I j ∩ (star n 1 1 ∪ star n (-1) (-1))).Finite := by rw [hU]; exact fA.union fB
  refine ⟨fU, ?_⟩
  rw [W_fin _ _ _ _ I_ne_zero _ fU, hU]
  have hie := Set.ncard_union_add_ncard_inter _ _ fA fB
  rw [cA, cB] at hie
  have hcoord : ∀ z ∈ ry n I I j, ∃ t : ℝ, 0 < t ∧ z.re = - t * Real.sin (2 * Real.pi * j / n) := by
    rintro z ⟨t, ht, rfl⟩; exact ⟨t, ht, (co1 n j t).1⟩
  by_cases hax : j = 0 ∨ 2 * j = n
  · have hs := sin_eq n j hn0 hax
    have hre : ∀ z ∈ ry n I I j, z.re = 0 := by
      intro z hz
      obtain ⟨t, _, h⟩ := hcoord z hz
      rw [h, hs, mul_zero]
    have hAB : ry n I I j ∩ star n 1 1 = ry n I I j ∩ star n (-1) (-1) := by
      ext z; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, S2_mirror n hn0 z (hre z h1) h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, S0_mirror n hn0 z (hre z h1) h2⟩
    rw [if_pos hax, ← hAB, Set.union_self, cA]
  · rw [if_neg hax]
    have hsn := sin_ne n j hj (by omega) (by omega)
    have hre : ∀ z ∈ ry n I I j, z.re ≠ 0 := by
      intro z hz
      obtain ⟨t, ht, h⟩ := hcoord z hz
      rw [h]; exact mul_ne_zero (neg_ne_zero.2 ht.ne') hsn
    by_cases h2 : n % 2 = 0
    · have hX : (ry n I I j ∩ star n 1 1) ∩ (ry n I I j ∩ star n (-1) (-1)) = ry n I I j ∩ {z | z.im = 0} := by
        ext z; constructor
        · rintro ⟨⟨h1, h3⟩, _, h4⟩
          exact ⟨h1, (T021 n hn0 h8 z h3 h4 (ry_star n I I j hj h1)).resolve_right (hre z h1)⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, even_real n hn0 h2 z h3⟩, h1, even_S2 n hn0 h2 z h3⟩
      rw [hX, (axis_card n j hj I (Or.inl rfl)).2] at hie
      simp only [h2, true_and]
      omega
    · have hX : (ry n I I j ∩ star n 1 1) ∩ (ry n I I j ∩ star n (-1) (-1)) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨⟨h1, h3⟩, _, h4⟩
        have h5 := (T021 n hn0 h8 z h3 h4 (ry_star n I I j hj h1)).resolve_right (hre z h1)
        have h6 := odd_real n (by omega) z h3 h5
        have h7 := odd_S2 n (by omega) z h4 h5
        linarith
      rw [hX, Set.ncard_empty] at hie
      rw [if_neg (by omega)]
      omega

lemma w3 (n : ℕ) (hn : 3 ≤ n) (h8 : n % 8 ≠ 0) (j : ℕ) (hj : j < n) :
    (ry n (-I) (-I) j ⊆ (star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I ∨
      (ry n (-I) (-I) j ∩ ((star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I)).Finite) ∧
    W n ((star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I) (-I) (-I) j +
      (if j = 0 ∨ 2 * j = n then (if n % 2 = 0 then 1 + ct 1 n j + ct 3 n j + ct 2 n j else ct 3 n j)
       else if n % 2 = 0 then (if n < 4 * j ∧ 4 * j < 3 * n then 2 else 0)
       else (if (2 * n < 8 * j ∧ 8 * j < 3 * n) ∨ (5 * n < 8 * j ∧ 8 * j < 6 * n) then 1 else 0))
      = 1 + ct 1 n j + ct 3 n j + ct 2 n j := by
  have hn0 : 0 < n := by omega
  obtain ⟨fA, cA⟩ := cnt n hn0 1 j (by omega) hj (by norm_num [X1, Ps, Ng]; omega) (-I) 1 (by simp)
    (by simp)
  obtain ⟨fB, cB⟩ := cnt n hn0 3 j (by omega) hj (by norm_num [X1, Ps, Ng]; omega) (-I) (-1) (by simp)
    (by linear_combination (I^2 - 1) * I_sq)
  have hU : ry n (-I) (-I) j ∩ ((star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I) =
      ((ry n (-I) (-I) j ∩ star n 1 1) ∪ (ry n (-I) (-I) j ∩ star n (-1) (-1))) ∪
        (ry n (-I) (-I) j ∩ star n I I) := by
    rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left]
  have hcoord : ∀ z ∈ ry n (-I) (-I) j, ∃ t : ℝ, 0 < t ∧ z.re = t * Real.sin (2 * Real.pi * j / n) ∧
      z.im = -1 - t * Real.cos (2 * Real.pi * j / n) := by
    rintro z ⟨t, ht, rfl⟩; exact ⟨t, ht, co3 n j t⟩
  by_cases hax : j = 0 ∨ 2 * j = n
  · rw [if_pos hax]
    have hs := sin_eq n j hn0 hax
    have hre : ∀ z ∈ ry n (-I) (-I) j, z.re = 0 := by
      intro z hz
      obtain ⟨t, _, h, _⟩ := hcoord z hz
      rw [h, hs, mul_zero]
    by_cases h2 : n % 2 = 0
    · have hsub : ry n (-I) (-I) j ⊆ (star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I :=
        fun z hz => Or.inr (even_S1 n hn0 h2 z (hre z hz))
      rw [if_pos h2, W_sub _ _ _ _ _ hsub]
      exact ⟨Or.inl hsub, by ring⟩
    · have hj0 : j = 0 := by omega
      have hct : ct 2 n j = 0 := ct_zero 2 n j (by norm_num [X1, Ps, Ng]; omega)
      have hC : ry n (-I) (-I) j ∩ star n I I = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hz, hz'⟩
        have h1 := odd_S1 n (by omega) z hz' (hre z hz)
        obtain ⟨t, ht, _, h⟩ := hcoord z hz
        rw [hj0] at h
        simp at h
        linarith
      have hAB : ry n (-I) (-I) j ∩ star n 1 1 = ry n (-I) (-I) j ∩ star n (-1) (-1) := by
        ext z; constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, S2_mirror n hn0 z (hre z h1) h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, S0_mirror n hn0 z (hre z h1) h2⟩
      have hU' : ry n (-I) (-I) j ∩ ((star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I) =
          ry n (-I) (-I) j ∩ star n 1 1 := by
        rw [hU, hC, ← hAB, Set.union_self, Set.union_empty]
      have fU : (ry n (-I) (-I) j ∩ ((star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I)).Finite := by
        rw [hU']; exact fA
      rw [if_neg h2, W_fin _ _ _ _ (by simp) _ fU, hU', cA, hct]
      exact ⟨Or.inr fA, by ring⟩
  · rw [if_neg hax]
    have hsn := sin_ne n j hj (by omega) (by omega)
    have hre : ∀ z ∈ ry n (-I) (-I) j, z.re ≠ 0 := by
      intro z hz
      obtain ⟨t, ht, h, _⟩ := hcoord z hz
      rw [h]; exact mul_ne_zero ht.ne' hsn
    obtain ⟨fC, cC⟩ := cnt n hn0 2 j (by omega) hj (by norm_num [X1, Ps, Ng]; omega) (-I) I (by simp)
      (by simp)
    have fU : (ry n (-I) (-I) j ∩ ((star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I)).Finite := by
      rw [hU]; exact (fA.union fB).union fC
    refine ⟨Or.inr fU, ?_⟩
    rw [W_fin _ _ _ _ (by simp) _ fU, hU]
    have hie1 := Set.ncard_union_add_ncard_inter _ _ fA fB
    have hie2 := Set.ncard_union_add_ncard_inter _ _ (fA.union fB) fC
    rw [cA, cB] at hie1
    rw [cC] at hie2
    have hs3 := ry_star n (-I) (-I) j hj
    have g1 : ∀ z ∈ ry n (-I) (-I) j, z ∈ star n 1 1 → z ∈ star n (-1) (-1) → z.im = 0 := fun z h1 h3 h4 =>
      (T023 n hn0 h8 z h3 h4 (hs3 h1)).resolve_right (hre z h1)
    have g2 : ∀ z ∈ ry n (-I) (-I) j, z ∈ star n 1 1 → z ∈ star n I I → z.im = 0 := fun z h1 h3 h4 =>
      (T130 n hn0 h8 z h4 (hs3 h1) h3).resolve_right (hre z h1)
    have g3 : ∀ z ∈ ry n (-I) (-I) j, z ∈ star n (-1) (-1) → z ∈ star n I I → z.im = 0 := fun z h1 h3 h4 =>
      (T132 n hn0 h8 z h4 (hs3 h1) h3).resolve_right (hre z h1)
    have g4 : ∀ z ∈ ry n (-I) (-I) j, z.im = 0 → z ∈ star n I I := by
      intro z h1 h3
      have h4 := star_conj n hn0 (-I) z I (by simp) (hs3 h1)
      have h5 : (starRingEnd ℂ) z = z := by apply Complex.ext <;> simp [h3]
      rwa [h5] at h4
    by_cases h2 : n % 2 = 0
    · have hX1 : (ry n (-I) (-I) j ∩ star n 1 1) ∩ (ry n (-I) (-I) j ∩ star n (-1) (-1)) =
          ry n (-I) (-I) j ∩ {z | z.im = 0} := by
        ext z; constructor
        · rintro ⟨⟨h1, h3⟩, _, h4⟩; exact ⟨h1, g1 z h1 h3 h4⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, even_real n hn0 h2 z h3⟩, h1, even_S2 n hn0 h2 z h3⟩
      have hX2 : ((ry n (-I) (-I) j ∩ star n 1 1) ∪ (ry n (-I) (-I) j ∩ star n (-1) (-1))) ∩
          (ry n (-I) (-I) j ∩ star n I I) = ry n (-I) (-I) j ∩ {z | z.im = 0} := by
        ext z; constructor
        · rintro ⟨⟨h1, h3⟩ | ⟨h1, h3⟩, _, h4⟩
          · exact ⟨h1, g2 z h1 h3 h4⟩
          · exact ⟨h1, g3 z h1 h3 h4⟩
        · rintro ⟨h1, h3⟩
          exact ⟨Or.inl ⟨h1, even_real n hn0 h2 z h3⟩, h1, g4 z h1 h3⟩
      have hc := (axis_card n j hj (-I) (Or.inr rfl)).2
      rw [hX1, hc] at hie1
      rw [hX2, hc] at hie2
      rw [if_pos h2]
      split_ifs at * <;> omega
    · have hX1 : (ry n (-I) (-I) j ∩ star n 1 1) ∩ (ry n (-I) (-I) j ∩ star n (-1) (-1)) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨⟨h1, h3⟩, _, h4⟩
        have h5 := g1 z h1 h3 h4
        have h6 := odd_real n (by omega) z h3 h5
        have h7 := odd_S2 n (by omega) z h4 h5
        linarith
      have hX2 : ((ry n (-I) (-I) j ∩ star n 1 1) ∪ (ry n (-I) (-I) j ∩ star n (-1) (-1))) ∩
          (ry n (-I) (-I) j ∩ star n I I) =
          ry n (-I) (-I) j ∩ {z | z.im = 0 ∧ (1 ≤ z.re ∨ z.re ≤ -1)} := by
        ext z; constructor
        · rintro ⟨⟨h1, h3⟩ | ⟨h1, h3⟩, _, h4⟩
          · have h5 := g2 z h1 h3 h4
            exact ⟨h1, h5, Or.inl (odd_real n (by omega) z h3 h5)⟩
          · have h5 := g3 z h1 h3 h4
            exact ⟨h1, h5, Or.inr (odd_S2 n (by omega) z h3 h5)⟩
        · rintro ⟨h1, h3, h4 | h4⟩
          · exact ⟨Or.inl ⟨h1, real_ge n hn0 z h3 h4⟩, h1, g4 z h1 h3⟩
          · exact ⟨Or.inr ⟨h1, real_le n hn0 z h3 h4⟩, h1, g4 z h1 h3⟩
      have hc := (axis_card' n j hj h8).2
      rw [hX1, Set.ncard_empty] at hie1
      rw [hX2, hc] at hie2
      rw [if_neg h2]
      omega

lemma p1_not (n : ℕ) (hn : 3 ≤ n) (h8 : n % 8 ≠ 0) (v w : ℂ) (hv : v = 1 ∨ v = -1) (hw : w = I ∨ w = -I) :
    w ∉ star n v v := by
  have hn0 : 0 < n := by omega
  have hvn : ‖v‖ = 1 := by rcases hv with rfl | rfl <;> simp
  have hd : ∃ d, (d = 1 ∨ d = 3) ∧ w = v * I ^ d := by
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨3, Or.inr rfl, by linear_combination (-I) * I_sq⟩
    · exact ⟨3, Or.inr rfl, by linear_combination I * I_sq⟩
    · exact ⟨1, Or.inl rfl, by simp⟩
  obtain ⟨d, hd, hwd⟩ := hd
  rintro (h | ⟨j, hj, h⟩)
  · have h1 := congrArg Complex.re h
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp at h1
  · rw [hwd] at h
    refine tip_notMem n hn0 d j (by omega) hj ?_ v hvn h
    rcases hd with rfl | rfl <;> norm_num [X1, Ps, Ng] <;> omega

/-- the number of cells of the full arrangement, as a chain of four additions -/
theorem cells (n : ℕ) (hn : 3 ≤ n) (h8 : n % 8 ≠ 0) :
    ∃ N2 N3 N4 : ℕ, OMA.S_oeis_a338421_c2.regions n = N4 ∧
      N2 + (if n % 2 = 0 then 0 else 1) = n + ∑ j ∈ Finset.range n, W n (star n 1 1) (-1) (-1) j ∧
      N3 + 1 = N2 + ∑ j ∈ Finset.range n, W n (star n 1 1 ∪ star n (-1) (-1)) I I j ∧
      N4 + (if n % 2 = 0 then 0 else 1) = N3 + ∑ j ∈ Finset.range n,
        W n ((star n 1 1 ∪ star n (-1) (-1)) ∪ star n I I) (-I) (-I) j := by
  have hn0 : 0 < n := by omega
  have hF0 : IsCells {(Set.univ : Set ℂ)} := by
    constructor
    · intro C hC
      rw [Finset.mem_singleton] at hC; rw [hC]
      exact ⟨isOpen_univ, convex_univ, Set.univ_nonempty⟩
    · intro C hC D hD z _ _
      rw [Finset.mem_singleton] at hC hD; rw [hC, hD]
  obtain ⟨F1, hF1, hU1, hc1⟩ := step n hn {(Set.univ : Set ℂ)} hF0 ∅ (by simp) 1 (by simp) 1 (by simp)
  have hW0 : ∑ j ∈ Finset.range n, W n ∅ 1 1 j = n := by
    have : ∀ j ∈ Finset.range n, W n ∅ 1 1 j = 1 := by
      intro j _
      rw [W_fin _ _ _ _ one_ne_zero _ (by simp)]; simp
    rw [Finset.sum_congr rfl this]; simp
  rw [hW0] at hc1
  simp at hc1
  rw [Set.empty_union] at hU1
  obtain ⟨F2, hF2, hU2, hc2⟩ := step n hn F1 hF1 _ hU1 (-1) (by simp) (-1)
    (fun j hj h => ((w2 n hn j hj).1).resolve_left h)
  obtain ⟨F3, hF3, hU3, hc3⟩ := step n hn F2 hF2 _ hU2 I (by simp) I
    (fun j hj _ => (w1 n hn h8 j hj).1)
  obtain ⟨F4, hF4, hU4, hc4⟩ := step n hn F3 hF3 _ hU3 (-I) (by simp) (-I)
    (fun j hj h => ((w3 n hn h8 j hj).1).resolve_left h)
  refine ⟨F2.card, F3.card, F4.card, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_oeis_a338421_c2.regions
    rw [ray_union n hn0 h8, four_union, ← hU4]
    exact comp_card F4 hF4
  · have hF1n : F1.card = n := by omega
    rw [hF1n] at hc2
    rw [← hc2]
    congr 1
    by_cases h2 : n % 2 = 0
    · rw [if_pos h2, if_pos (even_real n hn0 h2 _ (by simp))]
    · rw [if_neg h2, if_neg]
      intro h
      have := odd_real n (by omega) _ h (by simp)
      norm_num at this
  · rw [← hc3, if_neg]
    rintro (h | h)
    · exact p1_not n hn h8 1 I (Or.inl rfl) (Or.inl rfl) h
    · exact p1_not n hn h8 (-1) I (Or.inr rfl) (Or.inl rfl) h
  · rw [← hc4]
    congr 1
    by_cases h2 : n % 2 = 0
    · rw [if_pos h2, if_pos (Set.mem_union_right _ (even_S1 n hn0 h2 _ (by simp)))]
    · rw [if_neg h2, if_neg]
      rintro ((h | h) | h)
      · exact p1_not n hn h8 1 (-I) (Or.inl rfl) (Or.inr rfl) h
      · exact p1_not n hn h8 (-1) (-I) (Or.inr rfl) (Or.inr rfl) h
      · have := odd_S1 n (by omega) _ h (by simp)
        norm_num at this
end A338421

namespace A338421

lemma ct10 (n : ℕ) (hn : 3 ≤ n) : ct 1 n 0 = (3 * n + 3) / 4 - (5 * n / 8 + 1) := by
  apply ct_Ico _ _ _ _ _ (by omega)
  intro b hb; norm_num [Cr, X1, X2, X3, Ps, Ng]; omega
lemma ct30 (n : ℕ) (hn : 3 ≤ n) : ct 3 n 0 = (3 * n + 7) / 8 - (n / 4 + 1) := by
  apply ct_Ico _ _ _ _ _ (by omega)
  intro b hb; norm_num [Cr, X1, X2, X3, Ps, Ng]; omega
lemma ct20 (n : ℕ) : ct 2 n 0 = 0 - 0 := by
  apply ct_Ico _ _ _ _ _ (by omega)
  intro b hb; norm_num [Cr, X1, X2, X3, Ps, Ng]; omega
lemma ct1h (n h : ℕ) (hn : 3 ≤ n) (hh : n = 2 * h) : ct 1 n h = (5 * n + 7) / 8 - (n / 4 + 1) := by
  apply ct_Ico _ _ _ _ _ (by omega)
  intro b hb; norm_num [Cr, X1, X2, X3, Ps, Ng]; omega
lemma ct3h (n h : ℕ) (hn : 3 ≤ n) (hh : n = 2 * h) : ct 3 n h = (3 * n + 3) / 4 - (3 * n / 8 + 1) := by
  apply ct_Ico _ _ _ _ _ (by omega)
  intro b hb; norm_num [Cr, X1, X2, X3, Ps, Ng]; omega
lemma ct2h (n h : ℕ) (hh : n = 2 * h) : ct 2 n h = 0 - 0 := by
  apply ct_Ico _ _ _ _ _ (by omega)
  intro b hb; norm_num [Cr, X1, X2, X3, Ps, Ng]; omega

lemma corr2_even (n h : ℕ) (hn : 3 ≤ n) (hh : n = 2 * h) :
    ∑ j ∈ Finset.range n, (if n % 2 = 0 ∧ (j = 0 ∨ 2 * j = n) then 1 else 0) = 2 := by
  have : ∀ j ∈ Finset.range n, (if n % 2 = 0 ∧ (j = 0 ∨ 2 * j = n) then 1 else 0) =
      (if j = 0 then 1 else 0) + (if j = h then 1 else 0) := by
    intro j _; split_ifs <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, sum_one n 0 1 (by omega), sum_one n h 1 (by omega)]

lemma corr2_odd (n : ℕ) (h2 : n % 2 = 1) :
    ∑ j ∈ Finset.range n, (if n % 2 = 0 ∧ (j = 0 ∨ 2 * j = n) then 1 else 0) = 0 := by
  apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]

lemma corr1_even (n h : ℕ) (hn : 3 ≤ n) (hh : n = 2 * h) :
    ∑ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then ct 1 n j else
      if n % 2 = 0 ∧ n < 4 * j ∧ 4 * j < 3 * n then 1 else 0) =
      ct 1 n 0 + ct 1 n h + (h - (n / 4 + 1)) * 1 + ((3 * n + 3) / 4 - (h + 1)) * 1 := by
  have : ∀ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then ct 1 n j else
      if n % 2 = 0 ∧ n < 4 * j ∧ 4 * j < 3 * n then 1 else 0) =
      (if j = 0 then ct 1 n 0 else 0) + (if j = h then ct 1 n h else 0) +
      (if n / 4 + 1 ≤ j ∧ j < h then 1 else 0) + (if h + 1 ≤ j ∧ j < (3 * n + 3) / 4 then 1 else 0) := by
    intro j _
    by_cases h0 : j = 0
    · subst h0; simp; omega
    by_cases h1 : j = h
    · subst h1; simp [hh.symm]; omega
    rw [if_neg (by omega), if_neg h0, if_neg h1]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_one n 0 _ (by omega), sum_one n h _ (by omega), sum_Ico' _ _ _ _ (by omega), sum_Ico' _ _ _ _ (by omega)]

lemma corr1_odd (n : ℕ) (hn : 3 ≤ n) (h2 : n % 2 = 1) :
    ∑ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then ct 1 n j else
      if n % 2 = 0 ∧ n < 4 * j ∧ 4 * j < 3 * n then 1 else 0) = ct 1 n 0 := by
  have : ∀ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then ct 1 n j else
      if n % 2 = 0 ∧ n < 4 * j ∧ 4 * j < 3 * n then 1 else 0) =
      (if j = 0 then ct 1 n 0 else 0) := by
    intro j _
    by_cases h0 : j = 0
    · subst h0; simp
    rw [if_neg (by omega), if_neg h0, if_neg (by omega)]
  rw [Finset.sum_congr rfl this, sum_one n 0 _ (by omega)]

lemma corr3_even (n h : ℕ) (hn : 3 ≤ n) (hh : n = 2 * h) :
    ∑ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then (if n % 2 = 0 then 1 + ct 1 n j + ct 3 n j + ct 2 n j else ct 3 n j)
       else if n % 2 = 0 then (if n < 4 * j ∧ 4 * j < 3 * n then 2 else 0)
       else (if (2 * n < 8 * j ∧ 8 * j < 3 * n) ∨ (5 * n < 8 * j ∧ 8 * j < 6 * n) then 1 else 0)) =
      (1 + ct 1 n 0 + ct 3 n 0 + ct 2 n 0) + (1 + ct 1 n h + ct 3 n h + ct 2 n h)
        + (h - (n / 4 + 1)) * 2 + ((3 * n + 3) / 4 - (h + 1)) * 2 := by
  have h2 : n % 2 = 0 := by omega
  have : ∀ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then (if n % 2 = 0 then 1 + ct 1 n j + ct 3 n j + ct 2 n j else ct 3 n j)
       else if n % 2 = 0 then (if n < 4 * j ∧ 4 * j < 3 * n then 2 else 0)
       else (if (2 * n < 8 * j ∧ 8 * j < 3 * n) ∨ (5 * n < 8 * j ∧ 8 * j < 6 * n) then 1 else 0)) =
      (if j = 0 then (1 + ct 1 n 0 + ct 3 n 0 + ct 2 n 0) else 0) +
      (if j = h then (1 + ct 1 n h + ct 3 n h + ct 2 n h) else 0) +
      (if n / 4 + 1 ≤ j ∧ j < h then 2 else 0) + (if h + 1 ≤ j ∧ j < (3 * n + 3) / 4 then 2 else 0) := by
    intro j _
    rw [if_pos h2, if_pos h2]
    by_cases h0 : j = 0
    · subst h0; simp; omega
    by_cases h1 : j = h
    · subst h1; simp [hh.symm]; omega
    rw [if_neg (by omega), if_neg h0, if_neg h1]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_one n 0 _ (by omega), sum_one n h _ (by omega), sum_Ico' _ _ _ _ (by omega), sum_Ico' _ _ _ _ (by omega)]

lemma corr3_odd (n : ℕ) (hn : 3 ≤ n) (h2 : n % 2 = 1) :
    ∑ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then (if n % 2 = 0 then 1 + ct 1 n j + ct 3 n j + ct 2 n j else ct 3 n j)
       else if n % 2 = 0 then (if n < 4 * j ∧ 4 * j < 3 * n then 2 else 0)
       else (if (2 * n < 8 * j ∧ 8 * j < 3 * n) ∨ (5 * n < 8 * j ∧ 8 * j < 6 * n) then 1 else 0)) =
      ct 3 n 0 + ((3 * n + 7) / 8 - (n / 4 + 1)) * 1 + ((3 * n + 3) / 4 - (5 * n / 8 + 1)) * 1 := by
  have h2' : ¬ n % 2 = 0 := by omega
  have : ∀ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then (if n % 2 = 0 then 1 + ct 1 n j + ct 3 n j + ct 2 n j else ct 3 n j)
       else if n % 2 = 0 then (if n < 4 * j ∧ 4 * j < 3 * n then 2 else 0)
       else (if (2 * n < 8 * j ∧ 8 * j < 3 * n) ∨ (5 * n < 8 * j ∧ 8 * j < 6 * n) then 1 else 0)) =
      (if j = 0 then ct 3 n 0 else 0) +
      (if n / 4 + 1 ≤ j ∧ j < (3 * n + 7) / 8 then 1 else 0) + (if 5 * n / 8 + 1 ≤ j ∧ j < (3 * n + 3) / 4 then 1 else 0) := by
    intro j _
    rw [if_neg h2', if_neg h2']
    by_cases h0 : j = 0
    · subst h0; simp
    rw [if_neg (by omega), if_neg h0]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_one n 0 _ (by omega), sum_Ico' _ _ _ _ (by omega), sum_Ico' _ _ _ _ (by omega)]

end A338421

namespace A338421
open OMA.S_oeis_a338421_c2

lemma sums (n : ℕ) (hn : 3 ≤ n) (h8 : n % 8 ≠ 0) (c2 c1 c3 : ℕ)
    (h2 : ∑ j ∈ Finset.range n, (if n % 2 = 0 ∧ (j = 0 ∨ 2 * j = n) then 1 else 0) = c2)
    (h1 : ∑ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then ct 1 n j else
      if n % 2 = 0 ∧ n < 4 * j ∧ 4 * j < 3 * n then 1 else 0) = c1)
    (h3 : ∑ j ∈ Finset.range n, (if j = 0 ∨ 2 * j = n then (if n % 2 = 0 then 1 + ct 1 n j + ct 3 n j + ct 2 n j else ct 3 n j)
       else if n % 2 = 0 then (if n < 4 * j ∧ 4 * j < 3 * n then 2 else 0)
       else (if (2 * n < 8 * j ∧ 8 * j < 3 * n) ∨ (5 * n < 8 * j ∧ 8 * j < 6 * n) then 1 else 0)) = c3) :
    regions n + c2 + c1 + c3 + 1 + 2 * (if n % 2 = 0 then 0 else 1) = 4 * n +
      2 * (∑ j ∈ Finset.range n, ct 1 n j) + 2 * (∑ j ∈ Finset.range n, ct 2 n j) +
      2 * (∑ j ∈ Finset.range n, ct 3 n j) := by
  obtain ⟨N2, N3, N4, e0, e2, e3, e4⟩ := cells n hn h8
  have s2 := Finset.sum_congr rfl (fun j hj => (w2 n hn j (Finset.mem_range.1 hj)).2)
  have s1 := Finset.sum_congr rfl (fun j hj => (w1 n hn h8 j (Finset.mem_range.1 hj)).2)
  have s3 := Finset.sum_congr rfl (fun j hj => (w3 n hn h8 j (Finset.mem_range.1 hj)).2)
  rw [Finset.sum_add_distrib, h2] at s2
  rw [Finset.sum_add_distrib, h1] at s1
  rw [Finset.sum_add_distrib, h3] at s3
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at s1 s2 s3
  rw [e0]
  omega

lemma res9 (q : ℕ) : (regions (8 * q + 9) : ℚ) = (3 * ((8 * q + 9 : ℕ) : ℚ) ^ 2 + (7 * ((8 * q + 9 : ℕ) : ℚ) - 8)) / 2 := by
  have a1 := S1 (8 * q + 9) (3 * q + 3) (4 * q + 4) (4 * q + 4) (by omega) (by omega) (by omega) (by omega)
  have a3 := S3 (8 * q + 9) (3 * q + 3) (4 * q + 4) (4 * q + 4) (by omega) (by omega) (by omega) (by omega)
  have a2 := S2 (8 * q + 9) (4 * q + 4) (4 * q + 4) (by omega) (by omega) (by omega)
  have key := sums (8 * q + 9) (by omega) (by omega) _ _ _ (corr2_odd (8 * q + 9) (by omega))
    (corr1_odd (8 * q + 9) (by omega) (by omega)) (corr3_odd (8 * q + 9) (by omega) (by omega))
  rw [ct10 (8 * q + 9) (by omega), ct30 (8 * q + 9) (by omega), if_neg (by omega)] at key
  generalize ∑ j ∈ Finset.range (8 * q + 9), ct 1 (8 * q + 9) j = T1 at *
  generalize ∑ j ∈ Finset.range (8 * q + 9), ct 2 (8 * q + 9) j = T2 at *
  generalize ∑ j ∈ Finset.range (8 * q + 9), ct 3 (8 * q + 9) j = T3 at *
  generalize regions (8 * q + 9) = R at *
  have key' : R + (4 * q + 7) = 4 * (8 * q + 9) + 2 * T1 + 2 * T2 + 2 * T3 := by omega
  have b1 := congrArg (Nat.cast : ℕ → ℚ) a1
  have b2 := congrArg (Nat.cast : ℕ → ℚ) a2
  have b3 := congrArg (Nat.cast : ℕ → ℚ) a3
  have b0 := congrArg (Nat.cast : ℕ → ℚ) key'
  push_cast at b0 b1 b2 b3 ⊢
  linarith

lemma res10 (q : ℕ) : (regions (8 * q + 10) : ℚ) = (3 * ((8 * q + 10 : ℕ) : ℚ) ^ 2 + (- 4 * ((8 * q + 10 : ℕ) : ℚ) + 4)) / 2 := by
  have a1 := S1 (8 * q + 10) (3 * q + 3) (4 * q + 4) (4 * q + 5) (by omega) (by omega) (by omega) (by omega)
  have a3 := S3 (8 * q + 10) (3 * q + 3) (4 * q + 4) (4 * q + 5) (by omega) (by omega) (by omega) (by omega)
  have a2 := S2 (8 * q + 10) (4 * q + 4) (4 * q + 3) (by omega) (by omega) (by omega)
  have key := sums (8 * q + 10) (by omega) (by omega) _ _ _ (corr2_even (8 * q + 10) (4 * q + 5) (by omega) (by omega))
    (corr1_even (8 * q + 10) (4 * q + 5) (by omega) (by omega)) (corr3_even (8 * q + 10) (4 * q + 5) (by omega) (by omega))
  rw [ct10 (8 * q + 10) (by omega), ct30 (8 * q + 10) (by omega), ct20, ct1h (8 * q + 10) (4 * q + 5) (by omega) (by omega),
    ct3h (8 * q + 10) (4 * q + 5) (by omega) (by omega), ct2h (8 * q + 10) (4 * q + 5) (by omega), if_pos (by omega)] at key
  generalize ∑ j ∈ Finset.range (8 * q + 10), ct 1 (8 * q + 10) j = T1 at *
  generalize ∑ j ∈ Finset.range (8 * q + 10), ct 2 (8 * q + 10) j = T2 at *
  generalize ∑ j ∈ Finset.range (8 * q + 10), ct 3 (8 * q + 10) j = T3 at *
  generalize regions (8 * q + 10) = R at *
  have key' : R + (24 * q + 32) = 4 * (8 * q + 10) + 2 * T1 + 2 * T2 + 2 * T3 := by omega
  have b1 := congrArg (Nat.cast : ℕ → ℚ) a1
  have b2 := congrArg (Nat.cast : ℕ → ℚ) a2
  have b3 := congrArg (Nat.cast : ℕ → ℚ) a3
  have b0 := congrArg (Nat.cast : ℕ → ℚ) key'
  push_cast at b0 b1 b2 b3 ⊢
  linarith

lemma res3 (q : ℕ) : (regions (8 * q + 3) : ℚ) = (3 * ((8 * q + 3 : ℕ) : ℚ) ^ 2 + (7 * ((8 * q + 3 : ℕ) : ℚ) - 6)) / 2 := by
  have a1 := S1 (8 * q + 3) (3 * q + 1) (4 * q + 2) (4 * q + 0) (by omega) (by omega) (by omega) (by omega)
  have a3 := S3 (8 * q + 3) (3 * q + 1) (4 * q + 2) (4 * q + 0) (by omega) (by omega) (by omega) (by omega)
  have a2 := S2 (8 * q + 3) (4 * q + 1) (4 * q + 1) (by omega) (by omega) (by omega)
  have key := sums (8 * q + 3) (by omega) (by omega) _ _ _ (corr2_odd (8 * q + 3) (by omega))
    (corr1_odd (8 * q + 3) (by omega) (by omega)) (corr3_odd (8 * q + 3) (by omega) (by omega))
  rw [ct10 (8 * q + 3) (by omega), ct30 (8 * q + 3) (by omega), if_neg (by omega)] at key
  generalize ∑ j ∈ Finset.range (8 * q + 3), ct 1 (8 * q + 3) j = T1 at *
  generalize ∑ j ∈ Finset.range (8 * q + 3), ct 2 (8 * q + 3) j = T2 at *
  generalize ∑ j ∈ Finset.range (8 * q + 3), ct 3 (8 * q + 3) j = T3 at *
  generalize regions (8 * q + 3) = R at *
  have key' : R + (4 * q + 7) = 4 * (8 * q + 3) + 2 * T1 + 2 * T2 + 2 * T3 := by omega
  have b1 := congrArg (Nat.cast : ℕ → ℚ) a1
  have b2 := congrArg (Nat.cast : ℕ → ℚ) a2
  have b3 := congrArg (Nat.cast : ℕ → ℚ) a3
  have b0 := congrArg (Nat.cast : ℕ → ℚ) key'
  push_cast at b0 b1 b2 b3 ⊢
  linarith

lemma res4 (q : ℕ) : (regions (8 * q + 4) : ℚ) = (3 * ((8 * q + 4 : ℕ) : ℚ) ^ 2 + (- 8 * ((8 * q + 4 : ℕ) : ℚ) + 16)) / 2 := by
  have a1 := S1 (8 * q + 4) (3 * q + 1) (4 * q + 1) (4 * q + 1) (by omega) (by omega) (by omega) (by omega)
  have a3 := S3 (8 * q + 4) (3 * q + 1) (4 * q + 1) (4 * q + 1) (by omega) (by omega) (by omega) (by omega)
  have a2 := S2 (8 * q + 4) (4 * q + 1) (4 * q + 0) (by omega) (by omega) (by omega)
  have key := sums (8 * q + 4) (by omega) (by omega) _ _ _ (corr2_even (8 * q + 4) (4 * q + 2) (by omega) (by omega))
    (corr1_even (8 * q + 4) (4 * q + 2) (by omega) (by omega)) (corr3_even (8 * q + 4) (4 * q + 2) (by omega) (by omega))
  rw [ct10 (8 * q + 4) (by omega), ct30 (8 * q + 4) (by omega), ct20, ct1h (8 * q + 4) (4 * q + 2) (by omega) (by omega),
    ct3h (8 * q + 4) (4 * q + 2) (by omega) (by omega), ct2h (8 * q + 4) (4 * q + 2) (by omega), if_pos (by omega)] at key
  generalize ∑ j ∈ Finset.range (8 * q + 4), ct 1 (8 * q + 4) j = T1 at *
  generalize ∑ j ∈ Finset.range (8 * q + 4), ct 2 (8 * q + 4) j = T2 at *
  generalize ∑ j ∈ Finset.range (8 * q + 4), ct 3 (8 * q + 4) j = T3 at *
  generalize regions (8 * q + 4) = R at *
  have key' : R + (24 * q + 8) = 4 * (8 * q + 4) + 2 * T1 + 2 * T2 + 2 * T3 := by omega
  have b1 := congrArg (Nat.cast : ℕ → ℚ) a1
  have b2 := congrArg (Nat.cast : ℕ → ℚ) a2
  have b3 := congrArg (Nat.cast : ℕ → ℚ) a3
  have b0 := congrArg (Nat.cast : ℕ → ℚ) key'
  push_cast at b0 b1 b2 b3 ⊢
  linarith

lemma res5 (q : ℕ) : (regions (8 * q + 5) : ℚ) = (3 * ((8 * q + 5 : ℕ) : ℚ) ^ 2 + (7 * ((8 * q + 5 : ℕ) : ℚ) + 4)) / 2 := by
  have a1 := S1 (8 * q + 5) (3 * q + 1) (4 * q + 1) (4 * q + 3) (by omega) (by omega) (by omega) (by omega)
  have a3 := S3 (8 * q + 5) (3 * q + 1) (4 * q + 1) (4 * q + 3) (by omega) (by omega) (by omega) (by omega)
  have a2 := S2 (8 * q + 5) (4 * q + 2) (4 * q + 2) (by omega) (by omega) (by omega)
  have key := sums (8 * q + 5) (by omega) (by omega) _ _ _ (corr2_odd (8 * q + 5) (by omega))
    (corr1_odd (8 * q + 5) (by omega) (by omega)) (corr3_odd (8 * q + 5) (by omega) (by omega))
  rw [ct10 (8 * q + 5) (by omega), ct30 (8 * q + 5) (by omega), if_neg (by omega)] at key
  generalize ∑ j ∈ Finset.range (8 * q + 5), ct 1 (8 * q + 5) j = T1 at *
  generalize ∑ j ∈ Finset.range (8 * q + 5), ct 2 (8 * q + 5) j = T2 at *
  generalize ∑ j ∈ Finset.range (8 * q + 5), ct 3 (8 * q + 5) j = T3 at *
  generalize regions (8 * q + 5) = R at *
  have key' : R + (4 * q + 3) = 4 * (8 * q + 5) + 2 * T1 + 2 * T2 + 2 * T3 := by omega
  have b1 := congrArg (Nat.cast : ℕ → ℚ) a1
  have b2 := congrArg (Nat.cast : ℕ → ℚ) a2
  have b3 := congrArg (Nat.cast : ℕ → ℚ) a3
  have b0 := congrArg (Nat.cast : ℕ → ℚ) key'
  push_cast at b0 b1 b2 b3 ⊢
  linarith

lemma res6 (q : ℕ) : (regions (8 * q + 6) : ℚ) = (3 * ((8 * q + 6 : ℕ) : ℚ) ^ 2 + (- 4 * ((8 * q + 6 : ℕ) : ℚ) + 4)) / 2 := by
  have a1 := S1 (8 * q + 6) (3 * q + 2) (4 * q + 3) (4 * q + 2) (by omega) (by omega) (by omega) (by omega)
  have a3 := S3 (8 * q + 6) (3 * q + 2) (4 * q + 3) (4 * q + 2) (by omega) (by omega) (by omega) (by omega)
  have a2 := S2 (8 * q + 6) (4 * q + 2) (4 * q + 1) (by omega) (by omega) (by omega)
  have key := sums (8 * q + 6) (by omega) (by omega) _ _ _ (corr2_even (8 * q + 6) (4 * q + 3) (by omega) (by omega))
    (corr1_even (8 * q + 6) (4 * q + 3) (by omega) (by omega)) (corr3_even (8 * q + 6) (4 * q + 3) (by omega) (by omega))
  rw [ct10 (8 * q + 6) (by omega), ct30 (8 * q + 6) (by omega), ct20, ct1h (8 * q + 6) (4 * q + 3) (by omega) (by omega),
    ct3h (8 * q + 6) (4 * q + 3) (by omega) (by omega), ct2h (8 * q + 6) (4 * q + 3) (by omega), if_pos (by omega)] at key
  generalize ∑ j ∈ Finset.range (8 * q + 6), ct 1 (8 * q + 6) j = T1 at *
  generalize ∑ j ∈ Finset.range (8 * q + 6), ct 2 (8 * q + 6) j = T2 at *
  generalize ∑ j ∈ Finset.range (8 * q + 6), ct 3 (8 * q + 6) j = T3 at *
  generalize regions (8 * q + 6) = R at *
  have key' : R + (24 * q + 20) = 4 * (8 * q + 6) + 2 * T1 + 2 * T2 + 2 * T3 := by omega
  have b1 := congrArg (Nat.cast : ℕ → ℚ) a1
  have b2 := congrArg (Nat.cast : ℕ → ℚ) a2
  have b3 := congrArg (Nat.cast : ℕ → ℚ) a3
  have b0 := congrArg (Nat.cast : ℕ → ℚ) key'
  push_cast at b0 b1 b2 b3 ⊢
  linarith

lemma res7 (q : ℕ) : (regions (8 * q + 7) : ℚ) = (3 * ((8 * q + 7 : ℕ) : ℚ) ^ 2 + (7 * ((8 * q + 7 : ℕ) : ℚ) - 10)) / 2 := by
  have a1 := S1 (8 * q + 7) (3 * q + 2) (4 * q + 3) (4 * q + 3) (by omega) (by omega) (by omega) (by omega)
  have a3 := S3 (8 * q + 7) (3 * q + 2) (4 * q + 3) (4 * q + 3) (by omega) (by omega) (by omega) (by omega)
  have a2 := S2 (8 * q + 7) (4 * q + 3) (4 * q + 3) (by omega) (by omega) (by omega)
  have key := sums (8 * q + 7) (by omega) (by omega) _ _ _ (corr2_odd (8 * q + 7) (by omega))
    (corr1_odd (8 * q + 7) (by omega) (by omega)) (corr3_odd (8 * q + 7) (by omega) (by omega))
  rw [ct10 (8 * q + 7) (by omega), ct30 (8 * q + 7) (by omega), if_neg (by omega)] at key
  generalize ∑ j ∈ Finset.range (8 * q + 7), ct 1 (8 * q + 7) j = T1 at *
  generalize ∑ j ∈ Finset.range (8 * q + 7), ct 2 (8 * q + 7) j = T2 at *
  generalize ∑ j ∈ Finset.range (8 * q + 7), ct 3 (8 * q + 7) j = T3 at *
  generalize regions (8 * q + 7) = R at *
  have key' : R + (4 * q + 7) = 4 * (8 * q + 7) + 2 * T1 + 2 * T2 + 2 * T3 := by omega
  have b1 := congrArg (Nat.cast : ℕ → ℚ) a1
  have b2 := congrArg (Nat.cast : ℕ → ℚ) a2
  have b3 := congrArg (Nat.cast : ℕ → ℚ) a3
  have b0 := congrArg (Nat.cast : ℕ → ℚ) key'
  push_cast at b0 b1 b2 b3 ⊢
  linarith

theorem final : ∀ n : ℕ, 3 ≤ n →
    (n % 4 = 2 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 - 4 * n + 4) / 2) ∧
    (n % 8 = 1 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 + 7 * n - 8) / 2) ∧
    (n % 8 = 3 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 + 7 * n - 6) / 2) ∧
    (n % 8 = 4 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 - 8 * n + 16) / 2) ∧
    (n % 8 = 5 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 + 7 * n + 4) / 2) ∧
    (n % 8 = 7 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 + 7 * n - 10) / 2) := by
  intro n hn
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases h' : n % 8 = 2
    · obtain ⟨q, rfl⟩ : ∃ q, n = 8 * q + 10 := ⟨n / 8 - 1, by omega⟩
      rw [res10]; ring
    · obtain ⟨q, rfl⟩ : ∃ q, n = 8 * q + 6 := ⟨n / 8, by omega⟩
      rw [res6]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 8 * q + 9 := ⟨n / 8 - 1, by omega⟩
    rw [res9]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 8 * q + 3 := ⟨n / 8, by omega⟩
    rw [res3]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 8 * q + 4 := ⟨n / 8, by omega⟩
    rw [res4]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 8 * q + 5 := ⟨n / 8, by omega⟩
    rw [res5]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 8 * q + 7 := ⟨n / 8, by omega⟩
    rw [res7]; ring
end A338421

theorem OMA.solution : type_of% @OMA.S_oeis_a338421_c2.main := by
  exact A338421.final
