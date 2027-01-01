import OMAStatements.S_mo_398021_c2

open MvPolynomial OMA.S_mo_398021_c2

namespace LocalCert
variable {n : ℕ}

noncomputable def cone (s : Set (Poly n)) : Subsemiring (Poly n) :=
  Subsemiring.closure (s ∪ {r | ∃ a : ℝ, 0 ≤ a ∧ r = C a})

def cuts (x : Fin n → ℝ) : Set (Poly n) :=
  {q | Cut q ∧ 0 < eval x q}

variable {x : Fin n → ℝ} {p q : Poly n}

lemma constMem {a : ℝ} (ha : 0 ≤ a) : C a ∈ cone (cuts x) :=
  Subsemiring.subset_closure (Or.inr ⟨a, ha, rfl⟩)

def Bound (x : Fin n → ℝ) (p : Poly n) (a : ℝ) : Prop :=
  C a + p ∈ cone (cuts x) ∧ C a - p ∈ cone (cuts x)

def Small (x : Fin n → ℝ) (p : Poly n) : Prop :=
  ∀ a : ℝ, 0 < a → Bound x p a

lemma smallAdd (hp : Small x p) (hq : Small x q) : Small x (p + q) := by
  intro a ha
  obtain ⟨h₁,h₂⟩ := hp (a/2) (by positivity)
  obtain ⟨h₃,h₄⟩ := hq (a/2) (by positivity)
  have e : (C a : Poly n) = C (a/2) + C (a/2) := by
    rw [← map_add, add_halves]
  constructor
  · rw [e, show C (a/2) + C (a/2) + (p+q) = (C (a/2)+p)+(C (a/2)+q) by ring]
    exact add_mem h₁ h₃
  · rw [e, show C (a/2) + C (a/2) - (p+q) = (C (a/2)-p)+(C (a/2)-q) by ring]
    exact add_mem h₂ h₄

lemma smallMul {b : ℝ} (hp : Small x p) (hb : 0 < b) (hq : Bound x q b) :
    Small x (p*q) := by
  intro a ha
  let d := a / b
  obtain ⟨u,v⟩ := hp d (div_pos ha hb)
  obtain ⟨w,z⟩ := hq
  have e : (C d : Poly n) * C b = C a := by
    rw [← map_mul, div_mul_cancel₀ a hb.ne']
  have h : (C (1/2 : ℝ) : Poly n) ∈ cone (cuts x) := constMem (by norm_num)
  have half : (C (1/2 : ℝ) : Poly n) * 2 = 1 := by
    rw [mul_two, ← map_add, add_halves, map_one]
  have scale (r : Poly n) : C (1/2 : ℝ) * (2 * r) = r := by
    rw [← mul_assoc, half, one_mul]
  constructor
  · have H := mul_mem h (add_mem (mul_mem u w) (mul_mem v z))
    rw [show (C d+p)*(C b+q)+(C d-p)*(C b-q) =
      2 * (C d * C b + p*q) by ring, scale, e] at H
    exact H
  · have H := mul_mem h (add_mem (mul_mem u z) (mul_mem v w))
    rw [show (C d+p)*(C b-q)+(C d-p)*(C b+q) =
      2 * (C d * C b - p*q) by ring, scale, e] at H
    exact H

lemma smallX (i : Fin n) : Small x (X i - C (x i)) := by
  intro a ha
  constructor
  · rw [show C a + (X i - C (x i)) = X i - C (x i - a) by rw [map_sub]; ring]
    exact Subsemiring.subset_closure (Or.inl ⟨⟨i, _, Or.inl rfl⟩, by simp [ha]⟩)
  · rw [show C a - (X i - C (x i)) = C (a + x i) - X i by rw [map_add]; ring]
    exact Subsemiring.subset_closure (Or.inl ⟨⟨i, _, Or.inr rfl⟩, by simp [ha]⟩)

lemma deviation (x : Fin n → ℝ) (p : Poly n) : Small x (p - C (eval x p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro t ht
    simp only [eval_C, sub_self, Bound, add_zero, sub_zero]
    exact ⟨constMem ht.le, constMem ht.le⟩
  | add p q hp hq =>
    rw [map_add, map_add, show p+q-(C (eval x p)+C (eval x q)) =
      (p-C (eval x p))+(q-C (eval x q)) by ring]
    exact smallAdd hp hq
  | mul_X p i hp =>
    let b := |x i| + 1
    have hb : 0 < b := by unfold b; positivity
    have hX : Bound x (X i) b := by
      constructor
      · rw [show C b + X i = X i - C (-b) by rw [map_neg]; ring]
        refine Subsemiring.subset_closure (Or.inl ⟨⟨i, _, Or.inl rfl⟩, ?_⟩)
        simp only [map_sub, eval_X, eval_C]
        unfold b
        linarith [neg_le_abs (x i)]
      · refine Subsemiring.subset_closure (Or.inl ⟨⟨i, _, Or.inr rfl⟩, ?_⟩)
        simp only [map_sub, eval_X, eval_C]
        unfold b
        linarith [le_abs_self (x i)]
    let c := |eval x p| + 1
    have hc : 0 < c := by unfold c; positivity
    have hC : Bound x (C (eval x p)) c := by
      unfold Bound
      rw [← map_add, ← map_sub]
      constructor
      · apply constMem
        unfold c
        linarith [neg_le_abs (eval x p)]
      · apply constMem
        unfold c
        linarith [le_abs_self (eval x p)]
    rw [map_mul, eval_X, map_mul, show p*X i-C (eval x p)*C (x i) =
      (p-C (eval x p))*X i + (X i-C (x i))*C (eval x p) by ring]
    exact smallAdd (smallMul hp hb hX) (smallMul (smallX i) hc hC)

lemma finiteSupport {s : Set (Poly n)} (h : p ∈ cone s) :
    ∃ B : Finset (Poly n), (↑B : Set (Poly n)) ⊆ s ∧ p ∈ cone ↑B := by
  classical
  have mono {A B : Set (Poly n)} (h : A ⊆ B) : cone A ≤ cone B :=
    Subsemiring.closure_mono (Set.union_subset_union h (Set.Subset.refl _))
  unfold cone at h
  induction h using Subsemiring.closure_induction with
  | mem r hr =>
    rcases hr with hr | hr
    · exact ⟨{r}, by simpa using hr, Subsemiring.subset_closure (Or.inl (by simp))⟩
    · exact ⟨∅, by simp, Subsemiring.subset_closure (Or.inr hr)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | one => exact ⟨∅, by simp, one_mem _⟩
  | add r t _ _ hr ht | mul r t _ _ hr ht =>
    obtain ⟨A,hA,u⟩ := hr
    obtain ⟨B,hB,v⟩ := ht
    refine ⟨A ∪ B, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hA hB
    rw [Finset.coe_union]
    first
    | exact add_mem (mono Set.subset_union_left u) (mono Set.subset_union_right v)
    | exact mul_mem (mono Set.subset_union_left u) (mono Set.subset_union_right v)

lemma localPositive (h : 0 < eval x p) :
    ∃ B : Finset (Poly n), x ∈ patch B ∧ (∀ q ∈ B, Cut q) ∧ Positive B p := by
  have ha := half_pos h
  have H := (deviation x p _ ha).1
  rw [show C (eval x p / 2) + (p - C (eval x p)) = p - C (eval x p / 2) by
    have e : (C (eval x p / 2) : Poly n) + C (eval x p / 2) = C (eval x p) := by
      rw [← map_add, add_halves]
    linear_combination e] at H
  obtain ⟨B,hB,hp⟩ := finiteSupport H
  exact ⟨B, fun _ hq => (hB hq).2, fun _ hq => (hB hq).1, _, ha, hp⟩

lemma sound {B : Finset (Poly n)} (hx : x ∈ patch B) (hp : Positive B p) :
    0 < eval x p := by
  obtain ⟨a,ha,h⟩ := hp
  have nonneg : 0 ≤ eval x (p - C a) := by
    generalize p - C a = r at h ⊢
    induction h using Subsemiring.closure_induction with
    | mem r hr =>
      rcases hr with hr | ⟨b,hb,rfl⟩
      · exact (hx r hr).le
      · simpa using hb
    | zero => simp
    | one => simp
    | add r t _ _ hr ht => rw [map_add]; exact add_nonneg hr ht
    | mul r t _ _ hr ht => rw [map_mul]; exact mul_nonneg hr ht
  rw [map_sub, eval_C] at nonneg
  exact ha.trans_le (sub_nonneg.mp nonneg)

lemma openPatch (B : Finset (Poly n)) : IsOpen (patch B) := by
  have e : patch B = ⋂ q ∈ B, {x | 0 < eval x q} := by
    ext x
    simp [patch]
  rw [e]
  exact isOpen_biInter_finset fun q _ => isOpen_lt continuous_const (continuous_eval q)

end LocalCert

open LocalCert

theorem OMA.solution : type_of% @OMA.S_mo_398021_c2.main := by
  classical
  intro n m g p l u hbox
  constructor
  · intro hn
    let Good := fun B : Finset (Poly n) => (∀ q ∈ B, Cut q) ∧
      ((∃ i, Positive B (-g i)) ∨ Positive B p ∨ Positive B (-p))
    let U := fun B : Subtype Good => patch B.val
    have cov : Set.Icc l u ⊆ ⋃ B, U B := by
      intro x _
      apply Set.mem_iUnion.mpr
      by_cases hg : ∀ i, 0 ≤ eval x (g i)
      · rcases lt_or_gt_of_ne (hn x hg) with h | h
        · obtain ⟨B,hx,hB,hp⟩ := localPositive (x := x) (p := -p) (by simpa using h)
          exact ⟨⟨B,hB,Or.inr (Or.inr hp)⟩,hx⟩
        · obtain ⟨B,hx,hB,hp⟩ := localPositive h
          exact ⟨⟨B,hB,Or.inr (Or.inl hp)⟩,hx⟩
      · push Not at hg
        obtain ⟨i,hi⟩ := hg
        obtain ⟨B,hx,hB,hg⟩ := localPositive (x := x) (p := -g i) (by simpa using hi)
        exact ⟨⟨B,hB,Or.inl ⟨i,hg⟩⟩,hx⟩
    obtain ⟨t,ht⟩ := isCompact_Icc.elim_finite_subcover U (fun B => openPatch B.val) cov
    refine ⟨t.image Subtype.val, ?_, ?_⟩
    · intro x hx
      obtain ⟨B,hB,hxB⟩ := Set.mem_iUnion₂.mp (ht hx)
      exact ⟨B.val,Finset.mem_image_of_mem _ hB,hxB⟩
    · intro B hB
      obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hB
      exact A.property
  · rintro ⟨cover,hcov,hgood⟩ x hx
    obtain ⟨B,hB,hxB⟩ := hcov x (hbox hx)
    rcases (hgood B hB).2 with ⟨i,hi⟩ | hp | hp
    · have h := sound hxB hi
      rw [map_neg] at h
      exact absurd (hx i) (not_le.mpr (neg_pos.mp h))
    · exact (sound hxB hp).ne'
    · have h := sound hxB hp
      rw [map_neg] at h
      exact (neg_pos.mp h).ne
