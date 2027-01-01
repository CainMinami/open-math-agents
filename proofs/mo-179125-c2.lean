import OMAStatements.S_mo_179125_c2

namespace OMA.S_mo_179125_c2

variable {i j k a x c y b : ℝ}

lemma rotate (h : (a,x,c,y,b) ∈ leaf i j k) : (a,x,c,y,b) ∈ leaf j k i := by
  rwa [show leaf j k i = leaf i j k by unfold leaf; ring_nf]

lemma revPath (h : (a,x,c,y,b) ∈ leaf i j k) : (b,y,c,x,a) ∈ leaf i j k := by
  obtain ⟨hx, hy, ht, he, hd⟩ := h
  exact ⟨hy, hx, by linarith, by linarith, by linarith⟩

lemma den (ij : i ≠ j) (ki : k ≠ i) : (i-j)*(i-k) ≠ 0 :=
  mul_ne_zero (sub_ne_zero.2 ij) (sub_ne_zero.2 ki.symm)

lemma cancelW (ij : i ≠ j) (ki : k ≠ i) (a x : ℝ) :
    (i-j)*(i-k) * weight i j k a x = (a-j)*(a-k) + x^2 :=
  mul_div_cancel₀ _ (den ij ki)

lemma total (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (a x : ℝ) :
    weight i j k a x + weight j k i a x + weight k i j a x = 1 := by
  unfold weight
  grind

lemma fromWeights (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {a' x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (hi : weight i j k a x = weight i j k a' x')
    (hj : weight j k i a x = weight j k i a' x') : a = a' ∧ x = x' := by
  simp only [weight, div_left_inj' (den ij ki), div_left_inj' (den jk ij)] at hi hj
  obtain rfl : a = a' := mul_right_cancel₀ (sub_ne_zero.2 ij) (by linear_combination hi - hj)
  exact ⟨rfl, (sq_eq_sq₀ hx hx').1 (by linarith)⟩

lemma residual (h : (a,x,c,y,b) ∈ leaf i j k) :
    (a-i)*((a-j)*(a-k) + x^2) + (i-b)*x^2 = 0 := by
  linear_combination a^2 * h.2.2.1 - a * h.2.2.2.1 + h.2.2.2.2

lemma positiveW (ij : i ≠ j) (ki : k ≠ i) (h : (a,x,c,y,b) ∈ leaf i j k) :
    0 ≤ weight i j k a x := by
  have e : ((a-j)*(a-k) + x^2) * ((i-j)*(i-k)) =
      ((a-j)*(a-k) + x^2)^2 + (x*(i-b))^2 + (x*y)^2 := by
    linear_combination -(a+i-j-k) * residual h - (a+b)*x^2 * h.2.2.1 + x^2 * h.2.2.2.1
  rw [weight, ← mul_div_mul_right _ _ (den ij ki), e]
  exact div_nonneg (by positivity) (mul_self_nonneg _)

lemma boundW (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : (a,x,c,y,b) ∈ leaf i j k) : weight i j k a x ≤ 1 := by
  linarith [total ij jk ki a x, positiveW jk ij (rotate h), positiveW ki jk (rotate (rotate h))]

lemma side (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : (a,x,c,y,b) ∈ leaf i j k) :
    weight i j k a x - weight i j k b y = 1 ↔ x = 0 ∧ a = i := by
  constructor
  · intro hh
    have hi : weight i j k a x = 1 := by
      linarith [boundW ij jk ki h, positiveW ij ki (revPath h)]
    have hj : weight j k i a x = 0 := by
      linarith [total ij jk ki a x, positiveW jk ij (rotate h),
        positiveW ki jk (rotate (rotate h))]
    refine (fromWeights ij jk ki h.1 le_rfl (hi.trans ?_) (hj.trans ?_)).symm <;> simp [weight, den ij ki]
  · rintro ⟨rfl, rfl⟩
    have e : (b-j)*(b-k)+y^2 = 0 := by
      linear_combination (a+b) * h.2.2.1 - h.2.2.2.1
    simp [weight, den ij ki, e]

lemma absW (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (h : (a,x,c,y,b) ∈ leaf i j k) :
    |weight i j k a x - weight i j k b y| ≤ 1 :=
  Real.dist_le_of_mem_Icc_01 ⟨positiveW ij ki h, boundW ij jk ki h⟩
    ⟨positiveW ij ki (revPath h), boundW ij jk ki (revPath h)⟩

lemma inHex (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : (a,x,c,y,b) ∈ leaf i j k) : plot i j k (a,x,c,y,b) ∈ hexagon := by
  refine ⟨?_, absW ij jk ki h, absW jk ki ij (rotate h), absW ki ij jk (rotate (rotate h))⟩
  dsimp only [plot, coord]
  linarith [total ij jk ki a x, total ij jk ki b y]

lemma productId (ij : i ≠ j) (ki : k ≠ i) (ht : a+c+b = i+j+k) (x y : ℝ) :
    ((i-j)*(i-k))^2 * (weight i j k a x * weight i j k b y) =
    x^2*y^2 + (a+b-j-k)*(i*j*k - (a*c*b - x^2*b - a*y^2)) +
      (j*k-a*b)*(i*j+i*k+j*k - (a*c+a*b+c*b-x^2-y^2)) := by
  rw [show c = i+j+k-a-b by linarith, sq, mul_mul_mul_comm ((i-j)*(i-k)), cancelW ij ki,
    cancelW ij ki]
  ring

lemma productW (ij : i ≠ j) (ki : k ≠ i) (h : (a,x,c,y,b) ∈ leaf i j k) :
    ((i-j)*(i-k))^2 * (weight i j k a x * weight i j k b y) = x^2*y^2 := by
  rw [productId ij ki h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  ring

lemma toLeaf (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : a+c+b = i+j+k) {m : ℝ}
    (hi : ((i-j)*(i-k))^2 * (weight i j k a x * weight i j k b y) = m)
    (hj : ((j-k)*(j-i))^2 * (weight j k i a x * weight j k i b y) = m)
    (hk : ((k-i)*(k-j))^2 * (weight k i j a x * weight k i j b y) = m) :
    (a,x,c,y,b) ∈ leaf i j k := by
  rw [productId ij ki ht] at hi
  rw [productId jk ij (ht.trans (by ring))] at hj
  rw [productId ki jk (ht.trans (by ring))] at hk
  have he : a*c+a*b+c*b-x^2-y^2 = i*j+i*k+j*k := by
    apply mul_left_cancel₀ (mul_ne_zero (den ij ki) (sub_ne_zero.2 jk))
    linear_combination -((j-k)*hi + (k-i)*hj + (i-j)*hk)
  refine ⟨hx, hy, ht, he, mul_left_cancel₀ (sub_ne_zero.2 ij) ?_⟩
  linear_combination hj - hi + k*(i-j)*he

lemma compareW (ij : i ≠ j) (ki : k ≠ i) {a' x' c' y' b' : ℝ}
    (h : (a,x,c,y,b) ∈ leaf i j k) (g : (a',x',c',y',b') ∈ leaf i j k)
    (e : coord i j k (a,x,c,y,b) = coord i j k (a',x',c',y',b'))
    (hle : x^2*y^2 ≤ x'^2*y'^2) : weight i j k a x ≤ weight i j k a' x' := by
  rw [← productW ij ki h, ← productW ij ki g] at hle
  have := le_of_mul_le_mul_left hle (sq_pos_of_ne_zero (den ij ki))
  have := positiveW ij ki g
  have := positiveW ij ki (revPath g)
  dsimp only [coord] at e
  by_contra! hh
  nlinarith

lemma orderedInj (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {a' x' c' y' b' : ℝ}
    (h : (a,x,c,y,b) ∈ leaf i j k) (g : (a',x',c',y',b') ∈ leaf i j k)
    (e : plot i j k (a,x,c,y,b) = plot i j k (a',x',c',y',b'))
    (hle : x^2*y^2 ≤ x'^2*y'^2) : (a,x,c,y,b) = (a',x',c',y',b') := by
  simp only [plot, coord, Prod.mk.injEq] at e
  obtain ⟨ei, ej, ek⟩ := e
  have li := compareW ij ki h g ei hle
  have lj := compareW jk ij (rotate h) (rotate g) ej hle
  have lk := compareW ki jk (rotate (rotate h)) (rotate (rotate g)) ek hle
  have si := total ij jk ki a x
  have sj := total ij jk ki a' x'
  have pi : weight i j k a x = weight i j k a' x' := by linarith
  have pj : weight j k i a x = weight j k i a' x' := by linarith
  obtain ⟨rfl, rfl⟩ := fromWeights ij jk ki h.1 g.1 pi pj
  obtain ⟨rfl, rfl⟩ := fromWeights ij jk ki h.2.1 g.2.1
    (by linarith only [ei]) (by linarith only [ej])
  simpa using h.2.2.1.trans g.2.2.1.symm

lemma recoverOne {p q r : ℝ} (ij : i ≠ j) (ki : k ≠ i)
    (s : p+q+r = 1) (m : a = i*p+j*q+k*r)
    (v : x^2 = i^2*p+j^2*q+k^2*r-a^2) : weight i j k a x = p := by
  apply mul_left_cancel₀ (den ij ki)
  rw [cancelW ij ki]
  linear_combination v - (j+k)*m - j*k*s

lemma recover (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (s : p+q+r = 1) :
    ∃ a x : ℝ, 0 ≤ x ∧ weight i j k a x = p ∧ weight j k i a x = q ∧
      weight k i j a x = r := by
  obtain ⟨a, ha⟩ : ∃ a, a = i*p+j*q+k*r := ⟨_, rfl⟩
  have var : 0 ≤ i^2*p+j^2*q+k^2*r-a^2 := by
    rw [show i^2*p+j^2*q+k^2*r-a^2 = (i-a)^2*p+(j-a)^2*q+(k-a)^2*r by
      linear_combination -2*a*ha - a^2*s]
    positivity
  obtain ⟨x, hx, v⟩ : ∃ x : ℝ, 0 ≤ x ∧ x^2 = i^2*p+j^2*q+k^2*r-a^2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt var⟩
  refine ⟨a, x, hx, recoverOne ij ki s ha v, recoverOne (q := r) (r := p) jk ij ?_ ?_ ?_,
    recoverOne (q := p) (r := q) ki jk ?_ ?_ ?_⟩ <;> linarith

noncomputable def mass (z D t : ℝ) : ℝ := √(z^2 + 4*t/D^2)

lemma splitMass {t D : ℝ} (h : D ≠ 0) (ht : 0 ≤ t) (z : ℝ) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p-q = z ∧ p+q = mass z D t ∧ D^2*(p*q) = t := by
  have hl : |z| ≤ mass z D t := Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hh : mass z D t^2 = z^2+4*t/D^2 := Real.sq_sqrt (by positivity)
  rw [abs_le] at hl
  refine ⟨(mass z D t + z)/2, (mass z D t - z)/2, by linarith, by linarith, by ring, by ring, ?_⟩
  linear_combination D^2/4 * hh + t * div_self (pow_ne_zero 2 h)

lemma normalizeMass {u v w D : ℝ} (hz : (u,v,w) ∈ hexagon) (hd : D ≠ 0) (E F : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ mass u D t + mass v E t + mass w F t = 2 := by
  obtain ⟨s, hu, hv, hw⟩ := hz
  let f := fun t => mass u D t + mass v E t + mass w F t
  have lo : f 0 ≤ 2 := by
    norm_num [f, mass, Real.sqrt_sq_eq_abs]
    grind [abs_cases]
  have hi : 2 ≤ f (D^2) := le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (Real.le_sqrt_of_sq_le (by rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hd)]; nlinarith))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (f := f) (sq_nonneg D) (by unfold f mass; fun_prop)
    ⟨lo, hi⟩
  exact ⟨t, ht.1, he⟩

lemma onto (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {z : Point} (hz : z ∈ hexagon) : ∃ s ∈ leaf i j k, plot i j k s = z := by
  rcases z with ⟨u,v,w⟩
  have sum : u+v+w = 0 := hz.1
  obtain ⟨t, ht, eq⟩ := normalizeMass hz (den ij ki) ((j-k)*(j-i)) ((k-i)*(k-j))
  obtain ⟨p, p', hp, hp', dp, sp, ep⟩ := splitMass (den ij ki) ht u
  obtain ⟨q, q', hq, hq', dq, sq, eq'⟩ := splitMass (den jk ij) ht v
  obtain ⟨r, r', hr, hr', dr, sr, er⟩ := splitMass (den ki jk) ht w
  obtain ⟨a, x, hx, i₁, j₁, k₁⟩ := recover ij jk ki hp hq hr (by linarith)
  obtain ⟨b, y, hy, i₂, j₂, k₂⟩ := recover ij jk ki hp' hq' hr' (by linarith)
  refine ⟨(a,x,i+j+k-a-b,y,b), toLeaf ij jk ki hx hy (by ring) (m := t)
    (i₁ ▸ i₂ ▸ ep) (j₁ ▸ j₂ ▸ eq') (k₁ ▸ k₂ ▸ er), ?_⟩
  simp only [plot, coord, i₁, j₁, k₁, i₂, j₂, k₂, dp, dq, dr]

lemma compactLeaf (i j k : ℝ) : IsCompact (leaf i j k) := by
  have closed : IsClosed (leaf i j k) := by
    repeat' first
      | apply IsClosed.and
      | apply isClosed_le
      | apply isClosed_eq
      | fun_prop
  refine Metric.isCompact_of_isClosed_isBounded closed (isBounded_iff_forall_norm_le.2
    ⟨√(i^2+j^2+k^2), ?_⟩)
  rintro ⟨a,x,c,y,b⟩ ⟨_, _, ht, he, _⟩
  have norm : a^2+x^2+c^2+y^2+b^2+x^2+y^2 = i^2+j^2+k^2 := by
    linear_combination (a+c+b+i+j+k)*ht - 2*he
  simp only [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Real.abs_le_sqrt <;>
    linarith [sq_nonneg a, sq_nonneg x, sq_nonneg c, sq_nonneg y, sq_nonneg b]

lemma conserved (f : ℝ → ℝ) (t u : ℝ) (hf : ∀ r, HasDerivAt f 0 r) : f t = f u :=
  is_const_of_deriv_eq_zero (fun r => (hf r).differentiableAt) (fun r => (hf r).deriv) t u

/- Integrating factors preserve nonnegativity even on a split block. -/
lemma keepSign {f g : ℝ → ℝ} {u : ℝ} (hg : Continuous g)
    (hf : ∀ r, HasDerivAt f (f r * g r) r) (hu : 0 ≤ f u) (t : ℝ) : 0 ≤ f t := by
  let F := fun r => ∫ z in u..r, g z
  exact nonneg_of_mul_nonneg_left ((mul_nonneg hu (Real.exp_pos (-F u)).le).trans_eq
    (conserved (fun r => f r * Real.exp (-F r)) u t fun r =>
      ((hf r).fun_mul (hg.integral_hasStrictDerivAt u r).hasDerivAt.neg.exp).congr_deriv
        (by simp only [Pi.neg_apply]; ring))) (Real.exp_pos (-F t))

lemma stays {s : ℝ → State} {u : ℝ} (hs : Toda s)
    (h : s u ∈ leaf i j k) (t : ℝ) : s t ∈ leaf i j k := by
  let A := fun r => (s r).1
  let X := fun r => (s r).2.1
  let C := fun r => (s r).2.2.1
  let Y := fun r => (s r).2.2.2.1
  let B := fun r => (s r).2.2.2.2
  have ha : Continuous A := continuous_iff_continuousAt.2 fun r => (hs r).1.continuousAt
  have hc : Continuous C := continuous_iff_continuousAt.2 fun r => (hs r).2.2.1.continuousAt
  have hb : Continuous B := continuous_iff_continuousAt.2 fun r => (hs r).2.2.2.2.continuousAt
  obtain ⟨hx,hy,ht,he,hd⟩ := h
  refine ⟨keepSign (f := X) (hc.sub ha) (fun r => (hs r).2.1) hx t,
    keepSign (f := Y) (hb.sub hc) (fun r => (hs r).2.2.2.1) hy t,
    (conserved (fun r => A r + C r + B r) t u fun r => ?_).trans ht,
    (conserved (fun r => A r*C r + A r*B r + C r*B r - X r^2 - Y r^2) t u fun r => ?_).trans he,
    (conserved (fun r => A r*C r*B r - X r^2*B r - A r*Y r^2) t u fun r => ?_).trans hd⟩
  all_goals
    obtain ⟨da,dx,dc,dy,db⟩ := hs r
    apply HasDerivAt.congr_deriv
    · repeat' first
        | assumption
        | apply HasDerivAt.fun_sub
        | apply HasDerivAt.fun_pow
        | apply HasDerivAt.fun_add
        | apply HasDerivAt.fun_mul
    · norm_num [A, X, C, Y, B]
      ring

/- Reversing the path changes the sign of time. Use a single derivative
calculation for both endpoints. -/
lemma evolve {A X : ℝ → ℝ} {t σ : ℝ}
    (h : (A t,X t,c,y,b) ∈ leaf i j k)
    (ha : HasDerivAt A (σ * (2 * X t ^ 2)) t)
    (hx : HasDerivAt X (σ * (X t * (c - A t))) t) :
    HasDerivAt (fun u => weight i j k (A u) (X u))
      (σ * (2 * (i - A t) * weight i j k (A t) (X t))) t := by
  simp only [weight, pow_two (X _)]
  refine ((((ha.sub_const j).fun_mul (ha.sub_const k)).fun_add
    (hx.fun_mul hx)).div_const _).congr_deriv ?_
  have ht : A t + c + b = i + j + k := h.2.2.1
  linear_combination (2*σ*residual h + 2*σ*(X t)^2*ht) / ((i-j)*(i-k))

end OMA.S_mo_179125_c2

open OMA.S_mo_179125_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_179125_c2.main := by
  intro i j k ij jk ki
  refine ⟨?_, ?_, ?_⟩
  · let f : leaf i j k → hexagon := fun s => ⟨plot i j k s.1, inHex ij jk ki s.2⟩
    have bij : f.Bijective := by
      refine ⟨fun ⟨⟨a,x,c,y,b⟩, h⟩ ⟨⟨a',x',c',y',b'⟩, g⟩ e => Subtype.ext ?_, fun z => ?_⟩
      · have e := congrArg Subtype.val e
        exact (le_total (x^2*y^2) (x'^2*y'^2)).elim (orderedInj ij jk ki h g e)
          fun hle => (orderedInj ij jk ki g h e.symm hle).symm
      · obtain ⟨s, hs, he⟩ := onto ij jk ki z.2
        exact ⟨⟨s,hs⟩, Subtype.ext he⟩
    have := isCompact_iff_compactSpace.1 (compactLeaf i j k)
    exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨by unfold f plot coord weight; fun_prop,
      bij⟩).homeomorph f, fun _ => rfl⟩
  · rintro ⟨a,x,c,y,b⟩ h
    refine ⟨side ij jk ki h, ?_⟩
    rw [← side ij jk ki (revPath h)]
    simp only [coord]
    constructor <;> intro <;> linarith
  · intro s hs t₀ h₀ t
    have h := stays hs h₀ t
    refine ⟨h, inHex ij jk ki h, ?_⟩
    obtain ⟨ha,hx,_,hy,hb⟩ := hs t
    have d₁ := evolve (A := fun u => (s u).1) (X := fun u => (s u).2.1) (σ := 1) h
      (ha.congr_deriv (by ring)) (hx.congr_deriv (by ring))
    have d₂ := evolve (A := fun u => (s u).2.2.2.2) (X := fun u => (s u).2.2.2.1) (σ := -1)
      (revPath h) (hb.congr_deriv (by ring)) (hy.congr_deriv (by ring))
    exact (d₁.fun_sub d₂).congr_deriv (by ring)
