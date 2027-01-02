import OMAReductions.R_arxiv_2103_10004_R2_H1_R1_H1_R1

/-!
# Eight directions illuminate a centrally symmetric convex body in dimension 3

This is a known theorem, formalized here: M. Lassak, Solution of Hadwiger's covering problem for
centrally symmetric convex bodies in E^3, J. London Math. Soc. (2) 30 (1984), 501-511,
https://doi.org/10.1112/jlms/s2-30.3.501. The argument below was worked out separately and may differ
from the published one.

A dual frame of largest determinant in the polar body gives eight sign directions, which are then
perturbed once to reach the exceptional boundary points.
-/

namespace OMA.Ill
open Set Metric

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Inner product, first argument thought of as a functional. -/
noncomputable def ip (f x : E) : ℝ := inner ℝ f x

lemma ip_add (f x y : E) : ip f (x + y) = ip f x + ip f y := inner_add_right _ _ _
lemma ip_sub (f x y : E) : ip f (x - y) = ip f x - ip f y := inner_sub_right _ _ _
lemma ip_neg (f x : E) : ip f (-x) = -ip f x := inner_neg_right _ _
lemma ip_smul (f x : E) (r : ℝ) : ip f (r • x) = r * ip f x := real_inner_smul_right _ _ _
lemma neg_ip (f x : E) : ip (-f) x = -ip f x := inner_neg_left _ _
lemma ip_cont (f : E) : Continuous (ip f) := by unfold ip; fun_prop

/-- Membership in the polar body. -/
def Pol (K : Set E) (f : E) : Prop := ∀ x ∈ K, ip f x ≤ 1

/-- Three by three determinant. -/
def dd (a b c d e f g h i : ℝ) : ℝ := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- A dual pair of bases for which the polar body has largest possible determinant. -/
structure Fr (K : Set E) (q₁ q₂ q₃ p₁ p₂ p₃ : E) : Prop where
  P₁ : Pol K q₁
  P₂ : Pol K q₂
  P₃ : Pol K q₃
  k₁ : p₁ ∈ K
  k₂ : p₂ ∈ K
  k₃ : p₃ ∈ K
  dec : ∀ x : E, x = ip q₁ x • p₁ + ip q₂ x • p₂ + ip q₃ x • p₃
  du₁ : ip q₁ p₁ = 1 ∧ ip q₁ p₂ = 0 ∧ ip q₁ p₃ = 0
  du₂ : ip q₂ p₁ = 0 ∧ ip q₂ p₂ = 1 ∧ ip q₂ p₃ = 0
  du₃ : ip q₃ p₁ = 0 ∧ ip q₃ p₂ = 0 ∧ ip q₃ p₃ = 1
  dt : ∀ f g h : E, Pol K f → Pol K g → Pol K h →
    dd (ip f p₁) (ip f p₂) (ip f p₃) (ip g p₁) (ip g p₂) (ip g p₃)
      (ip h p₁) (ip h p₂) (ip h p₃) ≤ 1

/-- Standing assumptions on the body. -/
structure Body (K : Set E) : Prop where
  conv : Convex ℝ K
  comp : IsCompact K
  ball : closedBall (0 : E) 1 ⊆ K
  symm : ∀ x ∈ K, -x ∈ K

variable {K : Set E} {q₁ q₂ q₃ p₁ p₂ p₃ : E}

lemma Pol.neg (hK : Body K) {f : E} (h : Pol K f) : Pol K (-f) := by
  intro x hx
  rw [neg_ip, ← ip_neg]
  exact h _ (hK.symm x hx)

lemma Pol.abs (hK : Body K) {f x : E} (h : Pol K f) (hx : x ∈ K) : -1 ≤ ip f x ∧ ip f x ≤ 1 := by
  have := h _ (hK.symm x hx)
  rw [ip_neg] at this
  exact ⟨by linarith, h x hx⟩

lemma Fr.pair (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (f x : E) :
    ip f x = ip q₁ x * ip f p₁ + ip q₂ x * ip f p₂ + ip q₃ x * ip f p₃ := by
  conv_lhs => rw [F.dec x]
  simp only [ip_add, ip_smul]

lemma Fr.rot (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) : Fr K q₂ q₃ q₁ p₂ p₃ p₁ where
  P₁ := F.P₂
  P₂ := F.P₃
  P₃ := F.P₁
  k₁ := F.k₂
  k₂ := F.k₃
  k₃ := F.k₁
  dec x := by conv_lhs => rw [F.dec x]
              abel
  du₁ := ⟨F.du₂.2.1, F.du₂.2.2, F.du₂.1⟩
  du₂ := ⟨F.du₃.2.1, F.du₃.2.2, F.du₃.1⟩
  du₃ := ⟨F.du₁.2.1, F.du₁.2.2, F.du₁.1⟩
  dt f g h a b c := by
    have := F.dt f g h a b c
    unfold dd at *
    linarith

lemma Fr.ref (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) : Fr K q₁ q₂ (-q₃) p₁ p₂ (-p₃) where
  P₁ := F.P₁
  P₂ := F.P₂
  P₃ := F.P₃.neg hK
  k₁ := F.k₁
  k₂ := F.k₂
  k₃ := hK.symm _ F.k₃
  dec x := by
    rw [neg_ip, neg_smul_neg]
    exact F.dec x
  du₁ := by simp only [ip_neg, F.du₁]; norm_num
  du₂ := by simp only [ip_neg, F.du₂]; norm_num
  du₃ := by simp only [ip_neg, neg_ip, F.du₃]; norm_num
  dt f g h a b c := by
    have := F.dt g f h b a c
    simp only [ip_neg]
    unfold dd at *
    linarith

/-! ### Separation -/

lemma Body.zero_int (hK : Body K) : (0 : E) ∈ interior K :=
  interior_mono hK.ball (ball_subset_interior_closedBall (mem_ball_self one_pos))

/-- Bipolar theorem in the form needed here. -/
lemma Body.bip (hK : Body K) (y : E) (h : ∀ f, Pol K f → ip f y ≤ 1) : y ∈ K := by
  by_contra hy
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point hK.conv hK.comp.isClosed hy
  have u0 : 0 < u := by simpa using h1 0 (interior_subset hK.zero_int)
  let g : E := u⁻¹ • (InnerProductSpace.toDual ℝ E).symm f
  have hg : ∀ x, ip g x = u⁻¹ * f x := by
    intro x
    simp only [ip, g, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have h3 := h g (fun x hx => by
    rw [hg, inv_mul_le_iff₀ u0, mul_one]; exact (h1 x hx).le)
  rw [hg, inv_mul_le_iff₀ u0, mul_one] at h3
  linarith

/-- Direction `d` illuminates the point `x`. -/
def Lit (K : Set E) (x d : E) : Prop := ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K

/-- If `d` fails at `x`, some supporting functional at `x` is nonnegative on `d`. -/
lemma Body.sep (hK : Body K) {x d : E} (hx : x ∈ K) (h : ¬ Lit K x d) :
    ∃ f, Pol K f ∧ ip f x = 1 ∧ 0 ≤ ip f d := by
  have cR : Convex ℝ ((fun t : ℝ => x + t • d) '' Ioi 0) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
    refine ⟨a * s + b * t, ?_, ?_⟩
    · have hs : 0 < s := hs
      have ht : 0 < t := ht
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; simpa using ht
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hs) (mul_nonneg hb ht.le)
    · have : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
      simp only [smul_add, smul_smul, add_smul]
      nth_rewrite 1 [this]
      abel
  have dis : Disjoint (interior K) ((fun t : ℝ => x + t • d) '' Ioi 0) := by
    rw [Set.disjoint_right]
    rintro _ ⟨t, ht, rfl⟩ h'
    exact h ⟨t, ht, h'⟩
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_open hK.conv.interior isOpen_interior cR dis
  have u0 : 0 < u := by simpa using h1 0 hK.zero_int
  have h2' : ∀ t : ℝ, 0 < t → u ≤ f x + t * f d := by
    intro t ht
    simpa using h2 _ ⟨t, ht, rfl⟩
  have le : ∀ y ∈ K, f y ≤ u := by
    intro y hy
    have cl : y ∈ closure (interior K) := by
      rw [hK.conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, hK.zero_int⟩]
      exact subset_closure hy
    exact closure_minimal (fun z hz => (h1 z hz).le) (isClosed_le f.continuous continuous_const) cl
  have fd : 0 ≤ f d := by
    by_contra! hneg
    have hx' := le x hx
    have hne : f d ≠ 0 := hneg.ne
    have := h2' ((f x - u + 1) / (-f d) + 1 / (-f d) + 1) (by
      have : 0 ≤ (f x - u + 1) / (-f d) + 1 / (-f d) := by
        rw [← add_div]
        apply div_nonneg _ (by linarith)
        have := h2' (1 / (-f d)) (by apply one_div_pos.mpr; linarith)
        have e : 1 / (-f d) * f d = -1 := by
          rw [one_div, inv_neg, neg_mul, inv_mul_cancel₀ hne]
        rw [e] at this
        linarith
      linarith)
    have e : ((f x - u + 1) / (-f d) + 1 / (-f d) + 1) * f d = -(f x - u + 1) - 1 + f d := by
      have e1 : ∀ y : ℝ, y / (-f d) * f d = -y := by
        intro y
        rw [div_neg, neg_mul, div_mul_cancel₀ _ hne]
      rw [add_mul, add_mul, e1, e1]
      ring
    rw [e] at this
    linarith
  have fx : f x = u := by
    refine le_antisymm (le x hx) (le_of_forall_pos_le_add fun ε hε => ?_)
    have := h2' (ε / (f d + 1)) (by positivity)
    have h3 : ε / (f d + 1) * f d ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  let g : E := u⁻¹ • (InnerProductSpace.toDual ℝ E).symm f
  have hg : ∀ x, ip g x = u⁻¹ * f x := by
    intro x
    simp only [ip, g, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  refine ⟨g, fun y hy => ?_, ?_, ?_⟩
  · rw [hg, inv_mul_le_iff₀ u0, mul_one]; exact le y hy
  · rw [hg, fx, inv_mul_cancel₀ u0.ne']
  · rw [hg]; positivity

/-! ### Exceptional points for the eight sign directions -/

/-- None of the eight sign directions works at `x`, in dual form. -/
def Bad (K : Set E) (p₁ p₂ p₃ x : E) : Prop :=
  ∀ a b c : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
    ∃ f, Pol K f ∧ ip f x = 1 ∧ a * ip f p₁ + b * ip f p₂ + c * ip f p₃ ≤ 0

/-- Functionals that make `p₂ + p₃` exceptional. -/
def Edge (K : Set E) (p₁ p₂ p₃ : E) : Prop :=
  p₂ + p₃ ∈ K ∧ ∃ (f g : E) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ Pol K f ∧ Pol K g ∧
    ip f p₁ = -1 ∧ ip f p₂ = t ∧ ip f p₃ = 1 - t ∧
    ip g p₁ = 1 ∧ ip g p₂ = 1 - t ∧ ip g p₃ = t

/-- Functionals that make `p₁` exceptional. -/
def Axis (K : Set E) (p₁ p₂ p₃ : E) : Prop :=
  ∀ b c : ℝ, (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
    ∃ f, Pol K f ∧ ip f p₁ = 1 ∧ ip f p₂ = b / 2 ∧ ip f p₃ = c / 2

lemma Bad.rot {x : E} (h : Bad K p₁ p₂ p₃ x) : Bad K p₂ p₃ p₁ x := by
  intro a b c ha hb hc
  obtain ⟨f, h1, h2, h3⟩ := h c a b hc ha hb
  exact ⟨f, h1, h2, by linarith⟩

lemma Bad.ref {x : E} (h : Bad K p₁ p₂ p₃ x) : Bad K p₁ p₂ (-p₃) x := by
  intro a b c ha hb hc
  obtain ⟨f, h1, h2, h3⟩ := h a b (-c) ha hb (by rcases hc with rfl | rfl <;> simp)
  exact ⟨f, h1, h2, by rw [ip_neg]; linarith⟩

lemma Bad.neg (hK : Body K) {x : E} (h : Bad K p₁ p₂ p₃ x) : Bad K p₁ p₂ p₃ (-x) := by
  intro a b c ha hb hc
  obtain ⟨f, h1, h2, h3⟩ := h (-a) (-b) (-c) (by rcases ha with rfl | rfl <;> simp)
    (by rcases hb with rfl | rfl <;> simp) (by rcases hc with rfl | rfl <;> simp)
  refine ⟨-f, h1.neg hK, by rw [neg_ip, ip_neg, h2, neg_neg], ?_⟩
  simp only [neg_ip]; linarith

lemma ar1 {a₁ a₂ a₃ g₁ g₂ g₃ : ℝ} (h1 : 0 < a₁) (h1' : a₁ ≤ 1) (h2 : 0 < a₂) (h2' : a₂ ≤ 1)
    (h3 : 0 < a₃) (h3' : a₃ ≤ 1) (g1 : -1 ≤ g₁ ∧ g₁ ≤ 1) (g2 : -1 ≤ g₂ ∧ g₂ ≤ 1)
    (g3 : -1 ≤ g₃ ∧ g₃ ≤ 1) (e : a₁ * g₁ + a₂ * g₂ + a₃ * g₃ = 1) (s : g₁ + g₂ + g₃ ≤ 0) :
    False := by
  have key : ∀ a g : ℝ, 0 < a → a ≤ 1 → -1 ≤ g → g ≤ 1 →
      (0 ≤ g ∧ a * g ≤ g ∧ 0 ≤ a * g ∧ a * g ≤ 1) ∨
      (g < 0 ∧ a * g < 0 ∧ a - 1 ≤ g - a * g) := by
    intro a g h h' k k'
    rcases le_or_gt 0 g with hg | hg
    · left; exact ⟨hg, by nlinarith, by positivity, by nlinarith⟩
    · right; exact ⟨hg, by nlinarith, by nlinarith⟩
  rcases key a₁ g₁ h1 h1' g1.1 g1.2 with a | a <;> rcases key a₂ g₂ h2 h2' g2.1 g2.2 with b | b <;>
    rcases key a₃ g₃ h3 h3' g3.1 g3.2 with c | c <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2,
      c.2.1, c.2.2]

lemma ar2 {a₂ a₃ g₁ g₂ g₃ : ℝ} (h2 : 0 < a₂) (h2' : a₂ ≤ 1)
    (h3 : 0 < a₃) (h3' : a₃ ≤ 1) (g1 : -1 ≤ g₁ ∧ g₁ ≤ 1) (g2 : -1 ≤ g₂ ∧ g₂ ≤ 1)
    (g3 : -1 ≤ g₃ ∧ g₃ ≤ 1) (e : a₂ * g₂ + a₃ * g₃ = 1) (s : g₁ + g₂ + g₃ ≤ 0) :
    g₁ = -1 ∧ g₂ + g₃ = 1 ∧ 0 ≤ g₂ ∧ 0 ≤ g₃ := by
  have p2 : 0 ≤ g₂ := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg h2 h]
  have p3 : 0 ≤ g₃ := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg h3 h]
  have b2 : a₂ * g₂ ≤ g₂ := mul_le_of_le_one_left p2 h2'
  have b3 : a₃ * g₃ ≤ g₃ := mul_le_of_le_one_left p3 h3'
  exact ⟨by linarith [g1.1], by linarith [g1.1], p2, p3⟩

/-- At least one coordinate of an exceptional point vanishes. -/
lemma Bad.zero (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) {x : E} (hx : x ∈ K)
    (h : Bad K p₁ p₂ p₃ x) : ip q₁ x = 0 ∨ ip q₂ x = 0 ∨ ip q₃ x = 0 := by
  by_contra! hne
  obtain ⟨n1, n2, n3⟩ := hne
  have b1 := F.P₁.abs hK hx
  have b2 := F.P₂.abs hK hx
  have b3 := F.P₃.abs hK hx
  have sg : ∀ y : ℝ, y ≠ 0 → -1 ≤ y → y ≤ 1 →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ 0 < a * y ∧ a * y ≤ 1 := by
    intro y hy h1 h2
    rcases lt_or_gt_of_ne hy with h | h
    · exact ⟨-1, .inr rfl, by linarith, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith, by linarith⟩
  obtain ⟨a, ha, a1, a2⟩ := sg _ n1 b1.1 b1.2
  obtain ⟨b, hb, a3, a4⟩ := sg _ n2 b2.1 b2.2
  obtain ⟨c, hc, a5, a6⟩ := sg _ n3 b3.1 b3.2
  obtain ⟨f, hf, e, s⟩ := h a b c ha hb hc
  rw [F.pair f x] at e
  have bd : ∀ (a : ℝ) (p : E), (a = 1 ∨ a = -1) → p ∈ K → -1 ≤ a * ip f p ∧ a * ip f p ≤ 1 := by
    rintro a p (rfl | rfl) hp <;> have := hf.abs hK hp <;> constructor <;> linarith
  have sq : ∀ a : ℝ, (a = 1 ∨ a = -1) → a * a = 1 := by rintro a (rfl | rfl) <;> norm_num
  refine ar1 a1 a2 a3 a4 a5 a6 (bd a p₁ ha F.k₁) (bd b p₂ hb F.k₂) (bd c p₃ hc F.k₃) ?_ s
  have r : ∀ a y z : ℝ, a * a = 1 → a * y * (a * z) = y * z := by
    intro a y z h; calc a * y * (a * z) = a * a * (y * z) := by ring
      _ = _ := by rw [h, one_mul]
  rw [r a _ _ (sq a ha), r b _ _ (sq b hb), r c _ _ (sq c hc)]
  exact e

lemma Bad.edge (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) {x : E} (hx : x ∈ K)
    (h : Bad K p₁ p₂ p₃ x) (h1 : ip q₁ x = 0) (h2 : 0 < ip q₂ x) (h3 : 0 < ip q₃ x) :
    x = p₂ + p₃ ∧ Edge K p₁ p₂ p₃ := by
  have b2 := (F.P₂.abs hK hx).2
  have b3 := (F.P₃.abs hK hx).2
  obtain ⟨f, hf, ef, sf⟩ := h 1 1 1 (.inl rfl) (.inl rfl) (.inl rfl)
  obtain ⟨g, hg, eg, sg⟩ := h (-1) 1 1 (.inr rfl) (.inl rfl) (.inl rfl)
  rw [F.pair, h1, zero_mul, zero_add] at ef eg
  obtain ⟨f1, f2, f3, f4⟩ := ar2 h2 b2 h3 b3 (hf.abs hK F.k₁) (hf.abs hK F.k₂) (hf.abs hK F.k₃)
    ef (by linarith)
  have gb := hg.abs hK F.k₁
  obtain ⟨g1, g2, g3, g4⟩ := ar2 (g₁ := -ip g p₁) h2 b2 h3 b3 ⟨by linarith, by linarith⟩
    (hg.abs hK F.k₂) (hg.abs hK F.k₃) eg (by linarith)
  have d1 := F.dt f g q₂ hf hg F.P₂
  have d2 := F.dt f g (-q₃) hf hg (F.P₃.neg hK)
  have g1 : ip g p₁ = 1 := by linarith
  simp only [dd, neg_ip, F.du₂, F.du₃, f1, g1] at d1 d2
  have e2 : ip g p₂ = 1 - ip f p₂ := by linarith
  have e3 : ip g p₃ = ip f p₂ := by linarith
  have ff : ip f p₃ = 1 - ip f p₂ := by linarith
  rw [ff] at ef
  rw [e2, e3] at eg
  have x23 : ip q₂ x = 1 ∧ ip q₃ x = 1 := by
    constructor <;> nlinarith
  have ex : x = p₂ + p₃ := by
    conv_lhs => rw [F.dec x, h1, x23.1, x23.2]
    simp
  exact ⟨ex, ex ▸ hx, f, g, ip f p₂, f3, by linarith, hf, hg, f1, rfl, ff, g1, e2, e3⟩

lemma Bad.axis (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) {x : E} (hx : x ∈ K)
    (h : Bad K p₁ p₂ p₃ x) (h1 : 0 ≤ ip q₁ x) (h2 : ip q₂ x = 0) (h3 : ip q₃ x = 0) :
    x = p₁ ∧ Axis K p₁ p₂ p₃ := by
  have b1 := (F.P₁.abs hK hx).2
  have get : ∀ b c : ℝ, (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      ∃ f, Pol K f ∧ ip q₁ x = 1 ∧ ip f p₁ = 1 ∧ 1 + b * ip f p₂ + c * ip f p₃ ≤ 0 := by
    intro b c hb hc
    obtain ⟨f, hf, e, s⟩ := h 1 b c (.inl rfl) hb hc
    rw [F.pair, h2, h3, zero_mul, zero_mul, add_zero, add_zero] at e
    have bf := (hf.abs hK F.k₁).2
    have e1 : ip q₁ x = 1 := by nlinarith
    have e2 : ip f p₁ = 1 := by nlinarith
    exact ⟨f, hf, e1, e2, by rw [e2] at s; linarith⟩
  obtain ⟨u, hu, ex, u1, us⟩ := get (-1) (-1) (.inr rfl) (.inr rfl)
  obtain ⟨w, hw, -, w1, ws⟩ := get 1 1 (.inl rfl) (.inl rfl)
  obtain ⟨m, hm, -, m1, ms⟩ := get 1 (-1) (.inl rfl) (.inr rfl)
  obtain ⟨n, hn, -, n1, ns⟩ := get (-1) 1 (.inr rfl) (.inl rfl)
  have dif : ∀ f g, Pol K f → Pol K g → ip f p₁ = 1 → ip g p₁ = 1 →
      ip g p₂ - ip f p₂ ≤ 1 ∧ ip f p₃ - ip g p₃ ≤ 1 := by
    intro f g hf hg f1 g1
    have d1 := F.dt f g q₃ hf hg F.P₃
    have d2 := F.dt f g q₂ hf hg F.P₂
    simp only [dd, F.du₂, F.du₃, f1, g1] at d1 d2
    constructor <;> linarith
  obtain ⟨uw, uw'⟩ := dif u w hu hw u1 w1
  obtain ⟨um, um'⟩ := dif u m hu hm u1 m1
  obtain ⟨un, un'⟩ := dif u n hu hn u1 n1
  obtain ⟨wu, wu'⟩ := dif w u hw hu w1 u1
  obtain ⟨wm, wm'⟩ := dif w m hw hm w1 m1
  obtain ⟨wn, wn'⟩ := dif w n hw hn w1 n1
  obtain ⟨mu, mu'⟩ := dif m u hm hu m1 u1
  obtain ⟨mw, mw'⟩ := dif m w hm hw m1 w1
  obtain ⟨mn, mn'⟩ := dif m n hm hn m1 n1
  obtain ⟨nu, nu'⟩ := dif n u hn hu n1 u1
  obtain ⟨nw, nw'⟩ := dif n w hn hw n1 w1
  obtain ⟨nm, nm'⟩ := dif n m hn hm n1 m1
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [F.dec x, h2, h3, ex]
    simp
  · rintro b c (rfl | rfl) (rfl | rfl)
    · exact ⟨u, hu, u1, by linarith, by linarith⟩
    · exact ⟨n, hn, n1, by linarith, by linarith⟩
    · exact ⟨m, hm, m1, by linarith, by linarith⟩
    · exact ⟨w, hw, w1, by linarith, by linarith⟩

/-- The possible exceptional points with vanishing first coordinate. -/
def Cl (K : Set E) (p₁ p₂ p₃ x : E) : Prop :=
  ((x = p₂ + p₃ ∨ -x = p₂ + p₃) ∧ Edge K p₁ p₂ p₃) ∨
  ((x = p₂ + -p₃ ∨ -x = p₂ + -p₃) ∧ Edge K p₁ p₂ (-p₃)) ∨
  ((x = p₂ ∨ -x = p₂) ∧ Axis K p₂ p₃ p₁) ∨
  ((x = p₃ ∨ -x = p₃) ∧ Axis K p₃ p₁ p₂)

lemma Bad.cl (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) {x : E} (hx : x ∈ K)
    (h : Bad K p₁ p₂ p₃ x) (h1 : ip q₁ x = 0) : Cl K p₁ p₂ p₃ x := by
  have hx' := hK.symm x hx
  have h' := h.neg hK
  have h1' : ip q₁ (-x) = 0 := by rw [ip_neg, h1, neg_zero]
  have n2 : ip q₂ (-x) = -ip q₂ x := ip_neg _ _
  have n3 : ip q₃ (-x) = -ip q₃ x := ip_neg _ _
  have m3 : ip (-q₃) x = -ip q₃ x := neg_ip _ _
  have m3' : ip (-q₃) (-x) = ip q₃ x := by rw [neg_ip, ip_neg, neg_neg]
  rcases lt_trichotomy (ip q₂ x) 0 with a | a | a
  · rcases lt_trichotomy (ip q₃ x) 0 with b | b | b
    · have := h'.edge hK F hx' h1' (by linarith) (by linarith)
      exact .inl ⟨.inr this.1, this.2⟩
    · have := h'.rot.axis hK F.rot hx' (by linarith) (by linarith) h1'
      exact .inr (.inr (.inl ⟨.inr this.1, this.2⟩))
    · have := h'.ref.edge hK (F.ref hK) hx' h1' (by linarith) (by linarith)
      exact .inr (.inl ⟨.inr this.1, this.2⟩)
  · rcases le_total 0 (ip q₃ x) with b | b
    · have := h.rot.rot.axis hK F.rot.rot hx b h1 a
      exact .inr (.inr (.inr ⟨.inl this.1, this.2⟩))
    · have := h'.rot.rot.axis hK F.rot.rot hx' (by linarith) h1' (by linarith)
      exact .inr (.inr (.inr ⟨.inr this.1, this.2⟩))
  · rcases lt_trichotomy (ip q₃ x) 0 with b | b | b
    · have := h.ref.edge hK (F.ref hK) hx h1 a (by linarith)
      exact .inr (.inl ⟨.inl this.1, this.2⟩)
    · have := h.rot.axis hK F.rot hx a.le b h1
      exact .inr (.inr (.inl ⟨.inl this.1, this.2⟩))
    · have := h.edge hK F hx h1 a b
      exact .inl ⟨.inl this.1, this.2⟩

lemma Bad.all (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) {x : E} (hx : x ∈ K)
    (h : Bad K p₁ p₂ p₃ x) : Cl K p₁ p₂ p₃ x ∨ Cl K p₂ p₃ p₁ x ∨ Cl K p₃ p₁ p₂ x := by
  rcases h.zero hK F hx with a | a | a
  · exact .inl (h.cl hK F hx a)
  · exact .inr (.inl (h.rot.cl hK F.rot hx a))
  · exact .inr (.inr (h.rot.rot.cl hK F.rot.rot hx a))

/-! ### Incompatible exceptional points -/

lemma Edge.ex1 (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (h : Edge K p₁ p₂ p₃)
    (k : Edge K p₂ p₃ p₁) : False := by
  obtain ⟨m, f, f', t, t0, t1, hf, hf', a1, a2, a3, b1, b2, b3⟩ := h
  obtain ⟨n, g, g', r, r0, r1, hg, hg', c1, c2, c3, d1, d2, d3⟩ := k
  have u1 := (hg'.abs hK m).2
  have u2 := (hf'.abs hK n).2
  rw [ip_add, d1, d2] at u1
  rw [ip_add, b1, b3] at u2
  obtain rfl : r = 1 := by linarith
  obtain rfl : t = 0 := by linarith
  have e1 := F.dt f f' g hf hf' hg
  have e2 := F.dt f f' (-g) hf hf' (hg.neg hK)
  simp only [dd, neg_ip, a1, a2, a3, b1, b2, b3, c1, c2, c3] at e1 e2
  linarith

lemma Edge.ex2 (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (h : Edge K p₁ p₂ p₃)
    (k : Edge K p₂ p₃ (-p₁)) : False := by
  obtain ⟨m, f, f', t, t0, t1, hf, hf', a1, a2, a3, b1, b2, b3⟩ := h
  obtain ⟨n, g, g', r, r0, r1, hg, hg', c1, c2, c3, d1, d2, d3⟩ := k
  have u1 := (hg'.abs hK m).2
  have u2 := (hf.abs hK n).2
  rw [ip_add, d1, d2] at u1
  rw [ip_add, ip_neg, a1, a3] at u2
  obtain rfl : r = 1 := by linarith
  obtain rfl : t = 1 := by linarith
  rw [ip_neg] at c3
  have c3 : ip g p₁ = 0 := by linarith
  have e1 := F.dt f f' g hf hf' hg
  have e2 := F.dt f f' (-g) hf hf' (hg.neg hK)
  simp only [dd, neg_ip, a1, a2, a3, b1, b2, b3, c1, c2, c3] at e1 e2
  linarith

lemma Edge.ex3 (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (h : Edge K p₁ p₂ p₃)
    (k : Edge K p₃ p₁ p₂) : False := by
  obtain ⟨m, f, f', t, t0, t1, hf, hf', a1, a2, a3, b1, b2, b3⟩ := h
  obtain ⟨n, g, g', r, r0, r1, hg, hg', c1, c2, c3, d1, d2, d3⟩ := k
  have u1 := (hg'.abs hK m).2
  have u2 := (hf'.abs hK n).2
  rw [ip_add, d1, d3] at u1
  rw [ip_add, b1, b2] at u2
  obtain rfl : r = 0 := by linarith
  obtain rfl : t = 1 := by linarith
  have e1 := F.dt f f' g hf hf' hg
  have e2 := F.dt f f' (-g) hf hf' (hg.neg hK)
  simp only [dd, neg_ip, a1, a2, a3, b1, b2, b3, c1, c2, c3] at e1 e2
  linarith

lemma Edge.ex4 (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (h : Edge K p₁ p₂ p₃)
    (k : Edge K p₃ p₁ (-p₂)) : False := by
  obtain ⟨m, f, f', t, t0, t1, hf, hf', a1, a2, a3, b1, b2, b3⟩ := h
  obtain ⟨n, g, g', r, r0, r1, hg, hg', c1, c2, c3, d1, d2, d3⟩ := k
  rw [ip_neg] at c3 d3
  have u1 := (hg.abs hK m).1
  have u2 := (hf.abs hK n).1
  rw [ip_add, c1] at u1
  rw [ip_add, ip_neg, a1, a2] at u2
  obtain rfl : r = 1 := by linarith
  obtain rfl : t = 0 := by linarith
  have d3 : ip g' p₂ = -1 := by linarith
  have e1 := F.dt f f' g' hf hf' hg'
  have e2 := F.dt f f' (-g') hf hf' (hg'.neg hK)
  simp only [dd, neg_ip, a1, a2, a3, b1, b2, b3, d1, d2, d3] at e1 e2
  linarith

lemma Edge.ex5 (h : Edge K p₁ p₂ p₃) (k : Axis K p₂ p₃ p₁) : False := by
  obtain ⟨g, hg, c1, c2, -⟩ := k 1 1 (.inl rfl) (.inl rfl)
  have := hg _ h.1
  rw [ip_add, c1, c2] at this
  linarith

lemma Edge.ex6 (h : Edge K p₁ p₂ p₃) (k : Axis K p₃ p₁ p₂) : False := by
  obtain ⟨g, hg, c1, -, c2⟩ := k 1 1 (.inl rfl) (.inl rfl)
  have := hg _ h.1
  rw [ip_add, c1, c2] at this
  linarith

lemma Axis.ex (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (h : Axis K p₁ p₂ p₃)
    (k : Axis K p₂ p₃ p₁) : False := by
  obtain ⟨f, hf, a1, a2, a3⟩ := h 1 1 (.inl rfl) (.inl rfl)
  obtain ⟨f', hf', b1, b2, b3⟩ := h 1 (-1) (.inl rfl) (.inr rfl)
  obtain ⟨g, hg, c1, c2, c3⟩ := k 1 (-1) (.inl rfl) (.inr rfl)
  have e1 := F.dt f f' g hf hf' hg
  simp only [dd, a1, a2, a3, b1, b2, b3, c1, c2, c3] at e1
  linarith

/-- Two different exceptional edges at one axis force a functional of type `(1, 1/2, 1/2)`. -/
lemma Edge.dbl (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (h : Edge K p₁ p₂ p₃)
    (k : Edge K p₁ p₂ (-p₃)) :
    ∃ c, Pol K c ∧ ip c p₁ = 1 ∧ ip c p₂ = 1 / 2 ∧ ip c p₃ = 1 / 2 := by
  obtain ⟨m, f, f', t, t0, t1, hf, hf', a1, a2, a3, b1, b2, b3⟩ := h
  obtain ⟨n, g, g', r, r0, r1, hg, hg', c1, c2, c3, d1, d2, d3⟩ := k
  rw [ip_neg] at c3 d3
  have c3 : ip g p₃ = r - 1 := by linarith
  have d3 : ip g' p₃ = -r := by linarith
  have e1 := F.dt f f' g hf hf' hg
  have e2 := F.dt f f' (-g) hf hf' (hg.neg hK)
  have e3 := F.dt f f' g' hf hf' hg'
  have e4 := F.dt f f' (-g') hf hf' (hg'.neg hK)
  simp only [dd, neg_ip, a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3] at e1 e2 e3 e4
  ring_nf at e1 e2 e3 e4
  have ht : t = 1 / 2 := by linarith
  exact ⟨f', hf', b1, by rw [b2, ht]; norm_num, by rw [b3, ht]⟩

/-! ### Tilted sign directions -/

/-- The direction opposite to the sign vector `(a,b,c)`, with one weight changed by `ε`. -/
noncomputable def dir (p₁ p₂ p₃ : E) (a b c ε : ℝ) : E :=
  -((a * (1 - ε * ((1 + a * b) / 2 * (a * c)))) • p₁ + b • p₂ + c • p₃)

def Good (K : Set E) (p₁ p₂ p₃ : E) (ε : ℝ) (x : E) : Prop :=
  ∃ a b c : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧
    Lit K x (dir p₁ p₂ p₃ a b c ε)

lemma Body.int_neg (hK : Body K) {y : E} (h : y ∈ interior K) : -y ∈ interior K := by
  have e : K = (Homeomorph.neg E) ⁻¹' K := by
    ext z
    exact ⟨fun hz => hK.symm z hz, fun hz => by simpa using hK.symm _ hz⟩
  rw [e, ← (Homeomorph.neg E).preimage_interior]
  simpa using h

lemma Good.neg (hK : Body K) {ε : ℝ} {x : E} (h : Good K p₁ p₂ p₃ ε (-x)) :
    Good K p₁ p₂ p₃ ε x := by
  obtain ⟨a, b, c, ha, hb, hc, t, ht, h⟩ := h
  refine ⟨-a, -b, -c, by rcases ha with rfl | rfl <;> simp, by rcases hb with rfl | rfl <;> simp,
    by rcases hc with rfl | rfl <;> simp, t, ht, ?_⟩
  have := hK.int_neg h
  convert this using 1
  simp only [dir]
  module

lemma ip_dir (f : E) (a b c ε : ℝ) : ip f (dir p₁ p₂ p₃ a b c ε) =
    -(a * (1 - ε * ((1 + a * b) / 2 * (a * c))) * ip f p₁ + b * ip f p₂ + c * ip f p₃) := by
  simp only [dir, ip_neg, ip_add, ip_smul]

/-- Points close to the exceptional edge point. -/
lemma edge_local (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) {ε : ℝ} (e0 : 0 < ε)
    (e1 : ε < 1 / 2) {x : E} (hx : x ∈ K) (h1 : |ip q₁ x| < 1 / 100)
    (h2 : 99 / 100 < ip q₂ x) (h3 : 99 / 100 < ip q₃ x) : Good K p₁ p₂ p₃ ε x := by
  by_contra hno
  obtain ⟨f, hf, ef, sf⟩ := hK.sep hx (fun h => hno ⟨1, 1, 1, .inl rfl, .inl rfl, .inl rfl, h⟩)
  obtain ⟨g, hg, eg, sg⟩ := hK.sep hx (fun h => hno ⟨-1, 1, 1, .inr rfl, .inl rfl, .inl rfl, h⟩)
  rw [ip_dir] at sf sg
  rw [F.pair] at ef eg
  have b2 := (F.P₂.abs hK hx).2
  have b3 := (F.P₃.abs hK hx).2
  -- the second and third weights nearly add up to one
  have low : ∀ f, Pol K f → ip q₁ x * ip f p₁ + ip q₂ x * ip f p₂ + ip q₃ x * ip f p₃ = 1 →
      1 - ip q₁ x * ip f p₁ - 1 / 20 * |ip q₁ x| ≤ ip f p₂ + ip f p₃ := by
    intro f hf e
    have f1 := hf.abs hK F.k₁
    have f2 := hf.abs hK F.k₂
    have f3 := hf.abs hK F.k₃
    have m : ip q₁ x * ip f p₁ ≤ |ip q₁ x| := by
      calc _ ≤ |ip q₁ x * ip f p₁| := le_abs_self _
        _ = |ip q₁ x| * |ip f p₁| := abs_mul _ _
        _ ≤ |ip q₁ x| * 1 := by gcongr; exact abs_le.mpr f1
        _ = _ := mul_one _
    have n := abs_nonneg (ip q₁ x)
    have t2 : ip q₂ x * ip f p₂ ≤ 1 := by nlinarith
    have t3 : ip q₃ x * ip f p₃ ≤ 1 := by nlinarith
    have g2 : -(2 * |ip q₁ x|) ≤ ip f p₂ := by nlinarith
    have g3 : -(2 * |ip q₁ x|) ≤ ip f p₃ := by nlinarith
    have k2 : -(1 / 50 * |ip q₁ x|) ≤ (1 - ip q₂ x) * ip f p₂ := by nlinarith
    have k3 : -(1 / 50 * |ip q₁ x|) ≤ (1 - ip q₃ x) * ip f p₃ := by nlinarith
    linarith
  have lf := low f hf ef
  have lg := low g hg eg
  have f1 := hf.abs hK F.k₁
  have g1 := hg.abs hK F.k₁
  obtain ⟨c1, c2⟩ := abs_lt.mp h1
  have sf' : (1 - ε) * ip f p₁ + ip f p₂ + ip f p₃ ≤ 0 := by linarith
  have sg' : -ip g p₁ + ip g p₂ + ip g p₃ ≤ 0 := by linarith
  have r1 : ε + ip q₁ x - 1 / 20 * |ip q₁ x| ≤ 0 := by
    have : -(1 - ε - ip q₁ x) ≤ (1 - ε - ip q₁ x) * ip f p₁ := by nlinarith
    linarith
  have r2 : -ip q₁ x - 1 / 20 * |ip q₁ x| ≤ 0 := by
    have : (1 + ip q₁ x) * ip g p₁ ≤ 1 + ip q₁ x := by nlinarith
    linarith
  rcases abs_cases (ip q₁ x) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at r1 r2 <;> linarith

/-- Extra bounds on the polar body next to an exceptional axis. -/
lemma Axis.bound (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (A : Axis K p₁ p₂ p₃) {f : E}
    (hf : Pol K f) : |ip f p₂| ≤ 1 - ip f p₁ / 2 ∧ |ip f p₃| ≤ 1 - ip f p₁ / 2 := by
  obtain ⟨u, hu, u1, u2, u3⟩ := A 1 1 (.inl rfl) (.inl rfl)
  obtain ⟨w, hw, w1, w2, w3⟩ := A 1 (-1) (.inl rfl) (.inr rfl)
  obtain ⟨m, hm, m1, m2, m3⟩ := A (-1) 1 (.inr rfl) (.inl rfl)
  obtain ⟨n, hn, n1, n2, n3⟩ := A (-1) (-1) (.inr rfl) (.inr rfl)
  have hf' := hf.neg hK
  have t1 := F.dt u w f hu hw hf
  have t2 := F.dt u w (-f) hu hw hf'
  have t3 := F.dt m n f hm hn hf
  have t4 := F.dt m n (-f) hm hn hf'
  have t5 := F.dt u m f hu hm hf
  have t6 := F.dt u m (-f) hu hm hf'
  have t7 := F.dt w n f hw hn hf
  have t8 := F.dt w n (-f) hw hn hf'
  simp only [dd, neg_ip, u1, u2, u3, w1, w2, w3, m1, m2, m3, n1, n2, n3] at t1 t2 t3 t4 t5 t6 t7 t8
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma Axis.mass (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (A : Axis K p₁ p₂ p₃) {x : E}
    (hx : x ∈ K) : |ip q₂ x| + |ip q₃ x| ≤ 2 * (1 - ip q₁ x) := by
  have key : ∀ b c : ℝ, (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      ip q₁ x + ip q₂ x * (b / 2) + ip q₃ x * (c / 2) ≤ 1 := by
    intro b c hb hc
    obtain ⟨u, hu, u1, u2, u3⟩ := A b c hb hc
    have := hu x hx
    rwa [F.pair, u1, u2, u3, mul_one] at this
  have k1 := key 1 1 (.inl rfl) (.inl rfl)
  have k2 := key 1 (-1) (.inl rfl) (.inr rfl)
  have k3 := key (-1) 1 (.inr rfl) (.inl rfl)
  have k4 := key (-1) (-1) (.inr rfl) (.inr rfl)
  rcases abs_cases (ip q₂ x) with ⟨a, _⟩ | ⟨a, _⟩ <;>
    rcases abs_cases (ip q₃ x) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith

/-- Numerical core of the axis case. -/
lemma ar3 {x₁ x₂ x₃ f₁ f₂ f₃ : ℝ} (h : 1 / 2 < x₁) (hm : |x₂| + |x₃| ≤ 2 * (1 - x₁))
    (f1 : f₁ ≤ 1) (b2 : |f₂| ≤ 1) (b3 : |f₃| ≤ 1) (c2 : |f₂| ≤ 1 - f₁ / 2)
    (c3 : |f₃| ≤ 1 - f₁ / 2) (e : x₁ * f₁ + x₂ * f₂ + x₃ * f₃ = 1) : f₁ = 1 := by
  have pr : ∀ y z B : ℝ, |z| ≤ B → y * z ≤ |y| * B := by
    intro y z B hz
    calc y * z ≤ |y * z| := le_abs_self _
      _ = |y| * |z| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have pos : 0 < f₁ := by
    by_contra! hneg
    have r2 := pr x₂ f₂ 1 b2
    have r3 := pr x₃ f₃ 1 b3
    have r1 : x₁ * f₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    linarith
  have r2 := pr x₂ f₂ _ c2
  have r3 := pr x₃ f₃ _ c3
  have r4 : (|x₂| + |x₃|) * (1 - f₁ / 2) ≤ 2 * (1 - x₁) * (1 - f₁ / 2) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  refine le_antisymm f1 ?_
  by_contra! hlt
  nlinarith [mul_pos (show 0 < 2 * x₁ - 1 by linarith) (show 0 < 1 - f₁ by linarith)]

/-- Points close to an exceptional axis point. -/
lemma axis_local (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (A : Axis K p₁ p₂ p₃) {ε : ℝ}
    (e0 : 0 < ε) {x : E} (hx : x ∈ K) (h1 : 1 / 2 < ip q₁ x) : Good K p₁ p₂ p₃ ε x := by
  by_contra hno
  obtain ⟨h, hh, eh, sh⟩ := hK.sep hx (fun h => hno ⟨1, 1, -1, .inl rfl, .inl rfl, .inr rfl, h⟩)
  obtain ⟨k, hk, ek, sk⟩ := hK.sep hx (fun h => hno ⟨1, -1, 1, .inl rfl, .inr rfl, .inl rfl, h⟩)
  rw [ip_dir] at sh sk
  rw [F.pair] at eh ek
  have one : ∀ f, Pol K f → ip q₁ x * ip f p₁ + ip q₂ x * ip f p₂ + ip q₃ x * ip f p₃ = 1 →
      ip f p₁ = 1 := by
    intro f hf e
    exact ar3 h1 (A.mass F hx) (hf.abs hK F.k₁).2 (abs_le.mpr (hf.abs hK F.k₂))
      (abs_le.mpr (hf.abs hK F.k₃)) (A.bound hK F hf).1 (A.bound hK F hf).2 e
  have h1' := one h hh eh
  have k1' := one k hk ek
  have t1 := F.dt h k q₃ hh hk F.P₃
  have t2 := F.dt h k q₂ hh hk F.P₂
  simp only [dd, F.du₂, F.du₃, h1', k1'] at t1 t2
  rw [h1'] at sh
  rw [k1'] at sk
  linarith

lemma finish (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃)
    (H : ∀ x ∈ K, Bad K p₁ p₂ p₃ x →
      (x = p₂ + p₃ ∨ -x = p₂ + p₃) ∨ ((x = p₁ ∨ -x = p₁) ∧ Axis K p₁ p₂ p₃)) :
    ∃ D : Finset E, D.card ≤ 8 ∧ ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K := by
  classical
  have key : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ K, x ∈ K → Good K p₁ p₂ p₃ ε x := by
    refine hK.comp.induction_on (p := fun S => ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      ∀ x ∈ S, x ∈ K → Good K p₁ p₂ p₃ ε x) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, fun _ _ _ x hx => hx.elim⟩
    · rintro s t hst ⟨e, he, h⟩
      exact ⟨e, he, fun ε a b x hx => h ε a b x (hst hx)⟩
    · rintro s t ⟨e, he, h⟩ ⟨e', he', h'⟩
      refine ⟨min e e', lt_min he he', fun ε a b x hx => ?_⟩
      rcases hx with hx | hx
      · exact h ε a (b.trans_le (min_le_left _ _)) x hx
      · exact h' ε a (b.trans_le (min_le_right _ _)) x hx
    · intro x₀ hx₀
      have edgeN : ∀ s : ℝ, (s = 1 ∨ s = -1) → s • x₀ = p₂ + p₃ → ∃ t ∈ nhdsWithin x₀ K,
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ t, x ∈ K → Good K p₁ p₂ p₃ ε x := by
        intro s hs e
        let U : Set E := {x | |ip q₁ (s • x)| < 1 / 100 ∧ 99 / 100 < ip q₂ (s • x) ∧
          99 / 100 < ip q₃ (s • x)}
        have c : ∀ q, Continuous fun x => ip q (s • x) := fun q =>
          (ip_cont q).comp (continuous_const_smul s)
        have oU : IsOpen U := (isOpen_lt (c q₁).abs continuous_const).inter
          ((isOpen_lt continuous_const (c q₂)).inter (isOpen_lt continuous_const (c q₃)))
        refine ⟨U, mem_nhdsWithin_of_mem_nhds (oU.mem_nhds ?_), 1 / 2, by norm_num,
          fun ε a b x hx hxK => ?_⟩
        · simp only [U, mem_ofPred_eq, e, ip_add, F.du₁, F.du₂, F.du₃]
          norm_num
        · rcases hs with rfl | rfl
          · simp only [U, one_smul] at hx
            exact edge_local hK F a b hxK hx.1 hx.2.1 hx.2.2
          · simp only [U, neg_smul, one_smul] at hx
            exact (edge_local hK F a b (hK.symm x hxK) hx.1 hx.2.1 hx.2.2).neg hK
      have axisN : Axis K p₁ p₂ p₃ → ∀ s : ℝ, (s = 1 ∨ s = -1) → s • x₀ = p₁ →
          ∃ t ∈ nhdsWithin x₀ K, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
            ∀ x ∈ t, x ∈ K → Good K p₁ p₂ p₃ ε x := by
        intro A s hs e
        let U : Set E := {x | 1 / 2 < ip q₁ (s • x)}
        have oU : IsOpen U := isOpen_lt continuous_const
          ((ip_cont q₁).comp (continuous_const_smul s))
        refine ⟨U, mem_nhdsWithin_of_mem_nhds (oU.mem_nhds ?_), 1, one_pos,
          fun ε a b x hx hxK => ?_⟩
        · simp only [U, mem_ofPred_eq, e, F.du₁]
          norm_num
        · rcases hs with rfl | rfl
          · simp only [U, one_smul] at hx
            exact axis_local hK F A a hxK hx
          · simp only [U, neg_smul, one_smul] at hx
            exact (axis_local hK F A a (hK.symm x hxK) hx).neg hK
      by_cases hb : Bad K p₁ p₂ p₃ x₀
      · rcases H x₀ hx₀ hb with (e | e) | ⟨e | e, A⟩
        · exact edgeN 1 (.inl rfl) (by rw [one_smul, e])
        · exact edgeN (-1) (.inr rfl) (by rw [neg_smul, one_smul, e])
        · exact axisN A 1 (.inl rfl) (by rw [one_smul, e])
        · exact axisN A (-1) (.inr rfl) (by rw [neg_smul, one_smul, e])
      · unfold Bad at hb
        push Not at hb
        obtain ⟨a, b, c, ha, hb, hc, h⟩ := hb
        have lit : Lit K x₀ (dir p₁ p₂ p₃ a b c 0) := by
          by_contra hno
          obtain ⟨f, hf, e, s⟩ := hK.sep hx₀ hno
          rw [ip_dir] at s
          have := h f hf e
          linarith
        obtain ⟨t, ht, hmem⟩ := lit
        have cont : Continuous fun y : E × ℝ => y.1 + t • dir p₁ p₂ p₃ a b c y.2 := by
          unfold dir; fun_prop
        have nb := (isOpen_interior.preimage cont).mem_nhds (show (x₀, (0 : ℝ)) ∈ _ from hmem)
        obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp nb
        obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hV
        refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, e, he, fun ε e1 e2 x hx _ => ?_⟩
        refine ⟨a, b, c, ha, hb, hc, t, ht, ?_⟩
        exact hUV (mk_mem_prod hx (hball (by
          rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos e1]; exact e2)))
  obtain ⟨ε₀, h0, h⟩ := key
  let S : Finset ℝ := {1, -1}
  refine ⟨(S ×ˢ S ×ˢ S).image fun s => dir p₁ p₂ p₃ s.1 s.2.1 s.2.2 (ε₀ / 2), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    have : S.card ≤ 2 := Finset.card_le_two
    rw [Finset.card_product, Finset.card_product]
    calc _ ≤ 2 * (2 * 2) := by gcongr
      _ = 8 := by norm_num
  · intro x hx
    obtain ⟨a, b, c, ha, hb, hc, t, ht, hm⟩ := h (ε₀ / 2) (by linarith) (by linarith) x hx hx
    refine ⟨_, Finset.mem_image.mpr ⟨(a, b, c), ?_, rfl⟩, t, ht, hm⟩
    simp only [S, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨ha, hb, hc⟩

/-! ### Choice of the frame -/

lemma case_edge (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) (h : Edge K p₁ p₂ p₃)
    (h' : ¬ Edge K p₁ p₂ (-p₃)) :
    ∃ D : Finset E, D.card ≤ 8 ∧ ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K := by
  refine finish hK F fun x hx hb => ?_
  rcases hb.all hK F hx with (a | a | a | a) | (a | a | a | a) | (a | a | a | a)
  · exact .inl a.1
  · exact (h' a.2).elim
  · exact (h.ex5 a.2).elim
  · exact (h.ex6 a.2).elim
  · exact (h.ex1 hK F a.2).elim
  · exact (h.ex2 hK F a.2).elim
  · exact (h.ex6 a.2).elim
  · exact .inr a
  · exact (h.ex3 hK F a.2).elim
  · exact (h.ex4 hK F a.2).elim
  · exact .inr a
  · exact (h.ex5 a.2).elim

lemma case_axis (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃)
    (n1 : ¬ Edge K p₁ p₂ p₃) (n1' : ¬ Edge K p₁ p₂ (-p₃))
    (n2 : ¬ Edge K p₂ p₃ p₁) (n2' : ¬ Edge K p₂ p₃ (-p₁))
    (n3 : ¬ Edge K p₃ p₁ p₂) (n3' : ¬ Edge K p₃ p₁ (-p₂))
    (a2 : ¬ Axis K p₂ p₃ p₁) (a3 : ¬ Axis K p₃ p₁ p₂) :
    ∃ D : Finset E, D.card ≤ 8 ∧ ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K := by
  refine finish hK F fun x hx hb => ?_
  rcases hb.all hK F hx with (a | a | a | a) | (a | a | a | a) | (a | a | a | a)
  · exact (n1 a.2).elim
  · exact (n1' a.2).elim
  · exact (a2 a.2).elim
  · exact (a3 a.2).elim
  · exact (n2 a.2).elim
  · exact (n2' a.2).elim
  · exact (a3 a.2).elim
  · exact .inr a
  · exact (n3 a.2).elim
  · exact (n3' a.2).elim
  · exact .inr a
  · exact (a2 a.2).elim

lemma solve (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃)
    (d1 : ¬ (Edge K p₁ p₂ p₃ ∧ Edge K p₁ p₂ (-p₃)))
    (d2 : ¬ (Edge K p₂ p₃ p₁ ∧ Edge K p₂ p₃ (-p₁)))
    (d3 : ¬ (Edge K p₃ p₁ p₂ ∧ Edge K p₃ p₁ (-p₂))) :
    ∃ D : Finset E, D.card ≤ 8 ∧ ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K := by
  by_cases n1 : Edge K p₁ p₂ p₃
  · exact case_edge hK F n1 fun h => d1 ⟨n1, h⟩
  by_cases n1' : Edge K p₁ p₂ (-p₃)
  · exact case_edge hK (F.ref hK) n1' (by rwa [neg_neg])
  by_cases n2 : Edge K p₂ p₃ p₁
  · exact case_edge hK F.rot n2 fun h => d2 ⟨n2, h⟩
  by_cases n2' : Edge K p₂ p₃ (-p₁)
  · exact case_edge hK (F.rot.ref hK) n2' (by rwa [neg_neg])
  by_cases n3 : Edge K p₃ p₁ p₂
  · exact case_edge hK F.rot.rot n3 fun h => d3 ⟨n3, h⟩
  by_cases n3' : Edge K p₃ p₁ (-p₂)
  · exact case_edge hK (F.rot.rot.ref hK) n3' (by rwa [neg_neg])
  by_cases a1 : Axis K p₁ p₂ p₃
  · exact case_axis hK F n1 n1' n2 n2' n3 n3' (fun h => a1.ex F h)
      (fun h => h.ex F.rot.rot a1)
  by_cases a2 : Axis K p₂ p₃ p₁
  · exact case_axis hK F.rot n2 n2' n3 n3' n1 n1' (fun h => a2.ex F.rot h) a1
  · exact case_axis hK F.rot.rot n3 n3' n1 n1' n2 n2' a1 a2

/-- The dual basis of a triple of largest determinant lies in the body. -/
lemma mkFr (hK : Body K) (P₁ : Pol K q₁) (P₂ : Pol K q₂) (P₃ : Pol K q₃)
    (dec : ∀ x : E, x = ip q₁ x • p₁ + ip q₂ x • p₂ + ip q₃ x • p₃)
    (du₁ : ip q₁ p₁ = 1 ∧ ip q₁ p₂ = 0 ∧ ip q₁ p₃ = 0)
    (du₂ : ip q₂ p₁ = 0 ∧ ip q₂ p₂ = 1 ∧ ip q₂ p₃ = 0)
    (du₃ : ip q₃ p₁ = 0 ∧ ip q₃ p₂ = 0 ∧ ip q₃ p₃ = 1)
    (dt : ∀ f g h : E, Pol K f → Pol K g → Pol K h →
      dd (ip f p₁) (ip f p₂) (ip f p₃) (ip g p₁) (ip g p₂) (ip g p₃)
        (ip h p₁) (ip h p₂) (ip h p₃) ≤ 1) : Fr K q₁ q₂ q₃ p₁ p₂ p₃ := by
  refine ⟨P₁, P₂, P₃, hK.bip _ fun f hf => ?_, hK.bip _ fun f hf => ?_,
    hK.bip _ fun f hf => ?_, dec, du₁, du₂, du₃, dt⟩
  · have := dt f q₂ q₃ hf P₂ P₃
    simp only [dd, du₂, du₃] at this
    linarith
  · have := dt q₁ f q₃ P₁ hf P₃
    simp only [dd, du₁, du₃] at this
    linarith
  · have := dt q₁ q₂ f P₁ P₂ hf
    simp only [dd, du₁, du₂] at this
    linarith

/-- In the doubly exceptional case another frame has no doubly exceptional axis. -/
lemma double (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃)
    (h : Edge K p₁ p₂ p₃) (h' : Edge K p₁ p₂ (-p₃)) :
    ∃ D : Finset E, D.card ≤ 8 ∧ ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K := by
  obtain ⟨c, hc, c1, c2, c3⟩ := h.dbl hK F h'
  have G : Fr K c q₂ q₃ p₁ (p₂ - (1 / 2 : ℝ) • p₁) (p₃ - (1 / 2 : ℝ) • p₁) := by
    refine mkFr hK hc F.P₂ F.P₃ (fun x => ?_) ?_ ?_ ?_ (fun f g h hf hg hh => ?_)
    · rw [F.pair c x, c1, c2, c3]
      conv_lhs => rw [F.dec x]
      module
    · simp only [ip_sub, ip_smul, c1, c2, c3]; norm_num
    · simp only [ip_sub, ip_smul, F.du₂]; norm_num
    · simp only [ip_sub, ip_smul, F.du₃]; norm_num
    · have := F.dt f g h hf hg hh
      simp only [ip_sub, ip_smul]
      unfold dd at *
      linarith
  have no : ∀ g a b d, Pol K g → a + b + d = p₂ + p₃ → ip g a = 1 → ip g b = 1 / 2 →
      ip g d = 1 / 2 → False := by
    intro g a b d hg e h1 h2 h3
    have := hg _ h.1
    rw [← e, ip_add, ip_add, h1, h2, h3] at this
    linarith
  refine solve hK G ?_ ?_ ?_
  · rintro ⟨k, k'⟩
    obtain ⟨g, hg, g1, g2, g3⟩ := k.dbl hK G k'
    exact no g _ _ _ hg (by module) g1 g2 g3
  · rintro ⟨k, k'⟩
    obtain ⟨g, hg, g1, g2, g3⟩ := k.dbl hK G.rot k'
    exact no g _ _ _ hg (by module) g1 g2 g3
  · rintro ⟨k, k'⟩
    obtain ⟨g, hg, g1, g2, g3⟩ := k.dbl hK G.rot.rot k'
    exact no g _ _ _ hg (by module) g1 g2 g3

lemma any_frame (hK : Body K) (F : Fr K q₁ q₂ q₃ p₁ p₂ p₃) :
    ∃ D : Finset E, D.card ≤ 8 ∧ ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K := by
  by_cases d1 : Edge K p₁ p₂ p₃ ∧ Edge K p₁ p₂ (-p₃)
  · exact double hK F d1.1 d1.2
  by_cases d2 : Edge K p₂ p₃ p₁ ∧ Edge K p₂ p₃ (-p₁)
  · exact double hK F.rot d2.1 d2.2
  by_cases d3 : Edge K p₃ p₁ p₂ ∧ Edge K p₃ p₁ (-p₂)
  · exact double hK F.rot.rot d3.1 d3.2
  exact solve hK F d1 d2 d3

/-! ### Existence of a frame -/

lemma ip_eq (f x : E) : ip f x = f 0 * x 0 + f 1 * x 1 + f 2 * x 2 := by
  simp only [ip, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- Determinant in the standard coordinates. -/
noncomputable def T (f g h : E) : ℝ :=
  dd (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) (h 0) (h 1) (h 2)

lemma exists_frame (hK : Body K) : ∃ q₁ q₂ q₃ p₁ p₂ p₃ : E, Fr K q₁ q₂ q₃ p₁ p₂ p₃ := by
  let L : Set E := {f | Pol K f}
  have cL : IsCompact L := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : L = ⋂ x ∈ K, {f : E | ip f x ≤ 1} := by ext f; simp [L, Pol]
      rw [this]
      refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
      unfold ip; fun_prop
    · refine (isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun f hf => ?_
      rw [mem_closedBall_zero_iff]
      by_contra! hlt
      have p : 0 < ‖f‖ := by linarith
      have := hf (‖f‖⁻¹ • f) (hK.ball (by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']))
      rw [ip_smul, ip, real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ p.ne'] at this
      linarith
  obtain ⟨R, hR⟩ := hK.comp.isBounded.subset_closedBall (0 : E)
  let r : ℝ := (max R 1)⁻¹
  have rp : 0 < r := inv_pos.mpr (by positivity)
  let s : Fin 3 → E := fun i => EuclideanSpace.single i r
  have sL : ∀ i, s i ∈ L := by
    intro i x hx
    have h1 : ip (s i) x = r * x i := by
      simp [ip, s, EuclideanSpace.inner_single_left]
    have h2 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    have h3 : ‖x‖ ≤ max R 1 := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left _ _)
    rw [h1, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (le_abs_self _).trans (h2.trans h3)
  have cT : Continuous fun z : E × E × E => T z.1 z.2.1 z.2.2 := by unfold T dd; fun_prop
  obtain ⟨⟨q₁, q₂, q₃⟩, ⟨h1, h2, h3⟩, hmax⟩ := (cL.prod (cL.prod cL)).exists_isMaxOn
    ⟨(s 0, s 1, s 2), sL 0, sL 1, sL 2⟩ cT.continuousOn
  have hmax : ∀ f g h, Pol K f → Pol K g → Pol K h → T f g h ≤ T q₁ q₂ q₃ :=
    fun f g h a b c => hmax (show (f, g, h) ∈ L ×ˢ L ×ˢ L from ⟨a, b, c⟩)
  have T0 : 0 < T q₁ q₂ q₃ := by
    refine lt_of_lt_of_le ?_ (hmax _ _ _ (sL 0) (sL 1) (sL 2))
    have : T (s 0) (s 1) (s 2) = r * r * r := by simp [T, dd, s, mul_assoc]
    rw [this]; positivity
  let D := T q₁ q₂ q₃
  let cr : E → E → E := fun f g =>
    !₂[f 1 * g 2 - f 2 * g 1, f 2 * g 0 - f 0 * g 2, f 0 * g 1 - f 1 * g 0]
  have ic : ∀ f g h, ip f (D⁻¹ • cr g h) = T f g h / D := by
    intro f g h
    rw [ip_smul, ip_eq, div_eq_inv_mul]
    simp only [cr, T, dd]
    simp
    left; ring
  have D0 : D ≠ 0 := T0.ne'
  refine ⟨q₁, q₂, q₃, D⁻¹ • cr q₂ q₃, D⁻¹ • cr q₃ q₁, D⁻¹ • cr q₁ q₂,
    mkFr hK h1 h2 h3 (fun x => ?_) ?_ ?_ ?_ (fun f g h hf hg hh => ?_)⟩
  · have : D • x = ip q₁ x • cr q₂ q₃ + ip q₂ x • cr q₃ q₁ + ip q₃ x • cr q₁ q₂ := by
      ext i
      simp only [ip_eq]
      fin_cases i <;> simp [cr, D, T, dd] <;> ring
    calc x = D⁻¹ • (D • x) := by rw [smul_smul, inv_mul_cancel₀ D0, one_smul]
      _ = _ := by rw [this]; module
  · simp only [ic]
    refine ⟨div_self D0, ?_, ?_⟩ <;> · rw [div_eq_zero_iff]; left; unfold T dd; ring
  · simp only [ic]
    refine ⟨?_, (div_eq_one_iff_eq D0).mpr ?_, ?_⟩
    · rw [div_eq_zero_iff]; left; unfold T dd; ring
    · simp only [D, T, dd]; ring
    · rw [div_eq_zero_iff]; left; unfold T dd; ring
  · simp only [ic]
    refine ⟨?_, ?_, (div_eq_one_iff_eq D0).mpr ?_⟩
    · rw [div_eq_zero_iff]; left; unfold T dd; ring
    · rw [div_eq_zero_iff]; left; unfold T dd; ring
    · simp only [D, T, dd]; ring
  · -- Cramer's rule
    have cra : ∀ (f : E) (i : Fin 3), f i = T f q₂ q₃ / D * q₁ i + T f q₃ q₁ / D * q₂ i +
        T f q₁ q₂ / D * q₃ i := by
      intro f i
      have : D * f i = T f q₂ q₃ * q₁ i + T f q₃ q₁ * q₂ i + T f q₁ q₂ * q₃ i := by
        fin_cases i <;> simp [D, T, dd] <;> ring
      field_simp
      linarith
    simp only [ic]
    have e : T f g h = dd (T f q₂ q₃ / D) (T f q₃ q₁ / D) (T f q₁ q₂ / D)
        (T g q₂ q₃ / D) (T g q₃ q₁ / D) (T g q₁ q₂ / D)
        (T h q₂ q₃ / D) (T h q₃ q₁ / D) (T h q₁ q₂ / D) * D := by
      conv_lhs => rw [T, cra f 0, cra f 1, cra f 2, cra g 0, cra g 1, cra g 2, cra h 0, cra h 1,
        cra h 2]
      generalize T f q₂ q₃ / D = a1
      generalize T f q₃ q₁ / D = a2
      generalize T f q₁ q₂ / D = a3
      generalize T g q₂ q₃ / D = b1
      generalize T g q₃ q₁ / D = b2
      generalize T g q₁ q₂ / D = b3
      generalize T h q₂ q₃ / D = c1
      generalize T h q₃ q₁ / D = c2
      generalize T h q₁ q₂ / D = c3
      simp only [D, T, dd]
      ring
    have := hmax f g h hf hg hh
    rw [e] at this
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact this) T0

theorem symmetric_body (hK : Body K) :
    ∃ D : Finset E, D.card ≤ 8 ∧ ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K := by
  obtain ⟨_, _, _, _, _, _, F⟩ := exists_frame hK
  exact any_frame hK F

end OMA.Ill

open Metric in
theorem OMA.solution : OMA.R_arxiv_2103_10004_R2_H1_R1_H1_R1.H1 := by
  intro K _ hc hk hb hs _
  exact OMA.Ill.symmetric_body ⟨hc, hk, hb, hs⟩
