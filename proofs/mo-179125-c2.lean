import OMAStatements.S_mo_179125_c2

namespace OMA.S_mo_179125_c2

variable {i j k a x c y b : ℝ}

private lemma rotate (h : (a,x,c,y,b) ∈ leaf i j k) :
    (a,x,c,y,b) ∈ leaf j k i := by
  rcases h with ⟨hx, hy, ht, he, hd⟩
  exact ⟨hx, hy, ht.trans (by ring), he.trans (by ring), hd.trans (by ring)⟩

private lemma revPath (h : (a,x,c,y,b) ∈ leaf i j k) :
    (b,y,c,x,a) ∈ leaf i j k := by
  simp only [leaf, Set.mem_ofPred_eq] at h ⊢
  obtain ⟨hx, hy, ht, he, hd⟩ := h
  exact ⟨hy, hx, by linarith, by linarith, by linarith⟩

private lemma den (ij : i ≠ j) (ki : k ≠ i) : (i-j)*(i-k) ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr ij) (sub_ne_zero.mpr ki.symm)

private lemma cancelW (ij : i ≠ j) (ki : k ≠ i) (a x : ℝ) :
    weight i j k a x * ((i-j)*(i-k)) = (a-j)*(a-k) + x^2 :=
  div_mul_cancel₀ _ (den ij ki)

private lemma total (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (a x : ℝ) :
    weight i j k a x + weight j k i a x + weight k i j a x = 1 := by
  apply mul_right_cancel₀ (mul_ne_zero (den ij ki) (sub_ne_zero.mpr jk))
  linear_combination (j-k) * cancelW ij ki a x - (i-k) * cancelW jk ij a x +
    (i-j) * cancelW ki jk a x

private lemma fromWeights (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {a' x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (hi : weight i j k a x = weight i j k a' x')
    (hj : weight j k i a x = weight j k i a' x') : a = a' ∧ x = x' := by
  have ei := cancelW ij ki a x
  have ej := cancelW jk ij a x
  rw [hi, cancelW ij ki] at ei
  rw [hj, cancelW jk ij] at ej
  have ha : a = a' := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ij)
    linear_combination ej - ei
  subst a'
  exact ⟨rfl, (sq_eq_sq₀ hx hx').mp (by linarith)⟩

private lemma residual (h : (a,x,c,y,b) ∈ leaf i j k) :
    (a-i)*((a-j)*(a-k) + x^2) + (i-b)*x^2 = 0 := by
  simp only [leaf, Set.mem_ofPred_eq] at h
  obtain ⟨_, _, ht, he, hd⟩ := h
  linear_combination a^2 * ht - a * he + hd

private lemma positiveW (ij : i ≠ j) (ki : k ≠ i) (h : (a,x,c,y,b) ∈ leaf i j k) :
    0 ≤ weight i j k a x := by
  have e : ((a-j)*(a-k) + x^2) * ((i-j)*(i-k)) =
      ((a-j)*(a-k) + x^2)^2 + (x*(i-b))^2 + (x*y)^2 := by
    have hr := residual h
    simp only [leaf, Set.mem_ofPred_eq] at h
    obtain ⟨_, _, ht, he, _⟩ := h
    linear_combination -(a+i-j-k) * hr - (a+b)*x^2 * ht + x^2 * he
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero (den ij ki))
  rw [pow_two, ← mul_assoc, cancelW ij ki, e]
  positivity

private lemma boundW (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : (a,x,c,y,b) ∈ leaf i j k) : weight i j k a x ≤ 1 := by
  linarith only [total ij jk ki a x, positiveW jk ij (rotate h),
    positiveW ki jk (rotate (rotate h))]

private lemma side (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : (a,x,c,y,b) ∈ leaf i j k) :
    weight i j k a x - weight i j k b y = 1 ↔ x = 0 ∧ a = i := by
  constructor
  · intro hh
    have hi : weight i j k a x = 1 := by
      linarith only [boundW ij jk ki h, positiveW ij ki (revPath h), hh]
    have hj : weight j k i a x = 0 := by
      linarith only [hi, total ij jk ki a x, positiveW jk ij (rotate h),
        positiveW ki jk (rotate (rotate h))]
    have u : weight i j k i 0 = 1 := by
      simp [weight, den ij ki]
    have v : weight j k i i 0 = 0 := by simp [weight]
    exact (fromWeights ij jk ki h.1 le_rfl (hi.trans u.symm) (hj.trans v.symm)).symm
  · rintro ⟨rfl, rfl⟩
    have e : (b-j)*(b-k)+y^2 = 0 := by
      simp only [leaf, Set.mem_ofPred_eq] at h
      obtain ⟨_, _, ht, he, _⟩ := h
      linear_combination (a+b) * ht - he
    simp [weight, den ij ki, e]

private lemma inHex (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : (a,x,c,y,b) ∈ leaf i j k) : plot i j k (a,x,c,y,b) ∈ hexagon := by
  have aux : ∀ {u v w : ℝ}, u ≠ v → v ≠ w → w ≠ u →
      (a,x,c,y,b) ∈ leaf u v w → |weight u v w a x - weight u v w b y| ≤ 1 := by
    intro u v w uv vw wu g
    have g' := revPath g
    exact abs_le.mpr ⟨by linarith only [positiveW uv wu g, boundW uv vw wu g'],
      by linarith only [positiveW uv wu g', boundW uv vw wu g]⟩
  simp only [hexagon, Set.mem_ofPred_eq, plot, coord]
  exact ⟨by linarith only [total ij jk ki a x, total ij jk ki b y],
    aux ij jk ki h, aux jk ki ij (rotate h), aux ki ij jk (rotate (rotate h))⟩

/- The scaled product of the two endpoint weights is independent of the
eigenvalue. Conversely the differences between these three products
recover the two missing coefficients once the trace has been fixed. -/
private lemma productId (ij : i ≠ j) (ki : k ≠ i) (ht : a+c+b = i+j+k) (x y : ℝ) :
    ((i-j)*(i-k))^2 * (weight i j k a x * weight i j k b y) =
    x^2*y^2 + (a+b-j-k)*(i*j*k - (a*c*b - x^2*b - a*y^2)) +
      (j*k-a*b)*(i*j+i*k+j*k - (a*c+a*b+c*b-x^2-y^2)) := by
  rw [show c = i+j+k-a-b by linarith only [ht]]
  calc
    _ = (weight i j k a x * ((i-j)*(i-k))) *
        (weight i j k b y * ((i-j)*(i-k))) := by ring
    _ = _ := by rw [cancelW ij ki, cancelW ij ki]; ring

private lemma productW (ij : i ≠ j) (ki : k ≠ i) (h : (a,x,c,y,b) ∈ leaf i j k) :
    ((i-j)*(i-k))^2 * (weight i j k a x * weight i j k b y) = x^2*y^2 := by
  simp only [leaf, Set.mem_ofPred_eq] at h
  obtain ⟨_, _, ht, he, hd⟩ := h
  rw [productId ij ki ht, he, hd]
  ring

private lemma coeffs {d e r : ℝ} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hi : r + (a+b-j-k)*d + (j*k-a*b)*e = 0)
    (hj : r + (a+b-k-i)*d + (k*i-a*b)*e = 0)
    (hk : r + (a+b-i-j)*d + (i*j-a*b)*e = 0) : e = 0 ∧ d = 0 := by
  have hu : d = k*e := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ij)
    linear_combination hi - hj
  have hv : d = i*e := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr jk)
    linear_combination hj - hk
  have he : e = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ki)
    linear_combination hv - hu
  exact ⟨he, by rw [hu, he, mul_zero]⟩

private lemma toLeaf (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : a+c+b = i+j+k) {m : ℝ}
    (hi : ((i-j)*(i-k))^2 * (weight i j k a x * weight i j k b y) = m)
    (hj : ((j-k)*(j-i))^2 * (weight j k i a x * weight j k i b y) = m)
    (hk : ((k-i)*(k-j))^2 * (weight k i j a x * weight k i j b y) = m) :
    (a,x,c,y,b) ∈ leaf i j k := by
  rw [productId ij ki ht] at hi
  rw [productId jk ij (ht.trans (show i+j+k = j+k+i by ring)),
      show j*k*i = i*j*k by ring, show j*k+j*i+k*i = i*j+i*k+j*k by ring] at hj
  rw [productId ki jk (ht.trans (show i+j+k = k+i+j by ring)),
      show k*i*j = i*j*k by ring, show k*i+k*j+i*j = i*j+i*k+j*k by ring] at hk
  obtain ⟨he,hd⟩ := coeffs (a := a) (b := b) (r := x^2*y^2-m)
    (d := i*j*k - (a*c*b - x^2*b - a*y^2))
    (e := i*j+i*k+j*k - (a*c+a*b+c*b-x^2-y^2)) ij jk ki
    (by linear_combination hi) (by linear_combination hj) (by linear_combination hk)
  exact ⟨hx, hy, ht, (sub_eq_zero.mp he).symm, (sub_eq_zero.mp hd).symm⟩

/- For a given coordinate p-q, increasing the common product parameter
increases both p and q. Their normalization therefore forces uniqueness. -/
private lemma compareW {p q u v D : ℝ} (hD : D ≠ 0)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : p-q = u-v)
    (hle : D^2*(p*q) ≤ D^2*(u*v)) : p ≤ u := by
  by_contra! h
  have f : 0 < p+v := by linarith
  have h' := le_of_mul_le_mul_left hle (sq_pos_of_ne_zero hD)
  have e : p*(p-q) = p*(u-v) := congrArg (p * ·) he
  linarith only [h', mul_pos (sub_pos.mpr h) f, e]

private lemma orderedInj (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {a' x' c' y' b' : ℝ}
    (h : (a,x,c,y,b) ∈ leaf i j k) (g : (a',x',c',y',b') ∈ leaf i j k)
    (e : plot i j k (a,x,c,y,b) = plot i j k (a',x',c',y',b'))
    (hle : x^2*y^2 ≤ x'^2*y'^2) : (a,x,c,y,b) = (a',x',c',y',b') := by
  simp only [plot, coord, Prod.mk.injEq] at e
  obtain ⟨ei, ej, ek⟩ := e
  have li := compareW (den ij ki) (positiveW ij ki g) (positiveW ij ki (revPath g)) ei
    (by rw [productW ij ki h, productW ij ki g]; exact hle)
  have lj := compareW (den jk ij) (positiveW jk ij (rotate g))
    (positiveW jk ij (revPath (rotate g))) ej
    (by rw [productW jk ij (rotate h), productW jk ij (rotate g)]; exact hle)
  have lk := compareW (den ki jk) (positiveW ki jk (rotate (rotate g)))
    (positiveW ki jk (revPath (rotate (rotate g)))) ek
    (by rw [productW ki jk (rotate (rotate h)), productW ki jk (rotate (rotate g))]; exact hle)
  have si := total ij jk ki a x
  have sj := total ij jk ki a' x'
  have pi : weight i j k a x = weight i j k a' x' := by linarith only [li, lj, lk, si, sj]
  have pj : weight j k i a x = weight j k i a' x' := by linarith only [li, lj, lk, si, sj]
  obtain ⟨rfl, rfl⟩ := fromWeights ij jk ki h.1 g.1 pi pj
  obtain ⟨rfl, rfl⟩ := fromWeights ij jk ki h.2.1 g.2.1
    (by linarith only [ei]) (by linarith only [ej])
  have hc : c = c' := by
    have t : a+c+b = i+j+k := h.2.2.1
    have t' : a+c'+b = i+j+k := g.2.2.1
    linarith only [t,t']
  rw [hc]

private lemma uniquePlot (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {s t : State} (h : s ∈ leaf i j k) (g : t ∈ leaf i j k)
    (e : plot i j k s = plot i j k t) : s = t := by
  rcases s with ⟨a,x,c,y,b⟩
  rcases t with ⟨a',x',c',y',b'⟩
  rcases le_total (x^2*y^2) (x'^2*y'^2) with hle | hle
  · exact orderedInj ij jk ki h g e hle
  · exact (orderedInj ij jk ki g h e.symm hle).symm

/- Reconstruction of one endpoint from three probabilities using its
mean and variance. There is no restriction on the support. -/
private lemma recoverOne {p q r : ℝ} (ij : i ≠ j) (ki : k ≠ i)
    (s : p+q+r = 1) (m : a = i*p+j*q+k*r)
    (v : x^2 = i^2*p+j^2*q+k^2*r-a^2) : weight i j k a x = p := by
  apply mul_right_cancel₀ (den ij ki)
  rw [cancelW ij ki]
  linear_combination v - (j+k)*m - j*k*s

private lemma recover (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (s : p+q+r = 1) :
    ∃ a x : ℝ, 0 ≤ x ∧ weight i j k a x = p ∧ weight j k i a x = q ∧
      weight k i j a x = r := by
  let a := i*p+j*q+k*r
  have ha : a = i*p+j*q+k*r := rfl
  have var : 0 ≤ i^2*p+j^2*q+k^2*r-a^2 := by
    rw [show i^2*p+j^2*q+k^2*r-a^2 = (i-a)^2*p+(j-a)^2*q+(k-a)^2*r by
      linear_combination -2*a*ha - a^2*s]
    positivity
  refine ⟨a, _, Real.sqrt_nonneg _, recoverOne ij ki s ha (Real.sq_sqrt var), ?_, ?_⟩
  · exact recoverOne (q := r) (r := p) jk ij (by linarith only [s]) (by linarith only [ha])
      (by linarith only [Real.sq_sqrt var])
  · exact recoverOne (q := p) (r := q) ki jk (by linarith only [s]) (by linarith only [ha])
      (by linarith only [Real.sq_sqrt var])

/- If z = p-q and D²pq = t then p+q is the following square root.
Select t so that the sum of the three square roots is two. -/
private noncomputable def mass (z D t : ℝ) : ℝ := Real.sqrt (z^2 + 4*t/D^2)

private lemma splitMass {t D : ℝ} (h : D ≠ 0) (ht : 0 ≤ t) (z : ℝ) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p-q = z ∧ p+q = mass z D t ∧ D^2*(p*q) = t := by
  have hl : |z| ≤ mass z D t := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hh : (mass z D t)^2 = z^2+4*t/D^2 := Real.sq_sqrt (by positivity)
  have he : (mass z D t)^2 * D^2 = z^2 * D^2 + 4*t := by
    rw [hh, add_mul, div_mul_cancel₀ _ (pow_ne_zero _ h)]
  refine ⟨(mass z D t + z)/2, (mass z D t - z)/2, ?_, ?_, by ring, by ring, ?_⟩
  · linarith only [(abs_le.mp hl).1]
  · linarith only [(abs_le.mp hl).2]
  · linear_combination he / 4

private lemma normalizeMass {u v w : ℝ} (hz : (u,v,w) ∈ hexagon)
    {D : ℝ} (hd : D ≠ 0) (E F : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ mass u D t + mass v E t + mass w F t = 2 := by
  simp only [hexagon, Set.mem_ofPred_eq] at hz
  obtain ⟨s, hu, hv, hw⟩ := hz
  let f := fun t => mass u D t + mass v E t + mass w F t
  have lo : f 0 ≤ 2 := by
    simp only [f, mass, mul_zero, zero_div, add_zero, Real.sqrt_sq_eq_abs]
    rw [abs_le] at hu hv hw
    rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
    simp only [max_def]
    split_ifs <;> linarith
  have hi : 2 ≤ f (D^2) := by
    have hh : 2 ≤ mass u D (D^2) := by
      have e : 4*D^2/D^2 = 4 := mul_div_cancel_right₀ _ (pow_ne_zero _ hd)
      unfold mass
      rw [e]
      nlinarith only [Real.sq_sqrt (show 0 ≤ u^2+4 by positivity),
        Real.sqrt_nonneg (u^2+4), sq_nonneg u]
    exact le_trans (le_trans hh (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hf : Continuous f := by unfold f mass; fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (sq_nonneg D) hf.continuousOn
    (show (2 : ℝ) ∈ Set.Icc (f 0) (f (D^2)) from ⟨lo, hi⟩)
  exact ⟨t, ht.1, he⟩

private lemma onto (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {z : Point} (hz : z ∈ hexagon) : ∃ s ∈ leaf i j k, plot i j k s = z := by
  rcases z with ⟨u,v,w⟩
  have sum : u+v+w = 0 := hz.1
  obtain ⟨t, ht, eq⟩ := normalizeMass hz (den ij ki) ((j-k)*(j-i)) ((k-i)*(k-j))
  obtain ⟨p, p', hp, hp', dp, sp, ep⟩ := splitMass (den ij ki) ht u
  obtain ⟨q, q', hq, hq', dq, sq, eq'⟩ := splitMass (den jk ij) ht v
  obtain ⟨r, r', hr, hr', dr, sr, er⟩ := splitMass (den ki jk) ht w
  obtain ⟨a, x, hx, i₁, j₁, k₁⟩ := recover ij jk ki hp hq hr
    (by linarith only [sum, eq, dp, sp, dq, sq, dr, sr])
  obtain ⟨b, y, hy, i₂, j₂, k₂⟩ := recover ij jk ki hp' hq' hr'
    (by linarith only [sum, eq, dp, sp, dq, sq, dr, sr])
  refine ⟨(a,x,i+j+k-a-b,y,b), toLeaf ij jk ki hx hy (by ring) (m := t)
    (by rw [i₁, i₂]; exact ep) (by rw [j₁, j₂]; exact eq') (by rw [k₁, k₂]; exact er), ?_⟩
  simp only [plot, coord, i₁, j₁, k₁, i₂, j₂, k₂, dp, dq, dr]

private lemma compactLeaf (i j k : ℝ) : IsCompact (leaf i j k) := by
  have closed : IsClosed (leaf i j k) := by
    unfold leaf
    simp only [Set.ofPred_and]
    refine (isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter
      ((isClosed_eq ?_ ?_).inter ((isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_)))) <;>
      fun_prop
  let R := Real.sqrt (i^2+j^2+k^2)
  refine (isCompact_Icc (a := ((-R,-R,-R,-R,-R) : State))
    (b := (R,R,R,R,R))).of_isClosed_subset closed ?_
  rintro ⟨a,x,c,y,b⟩ h
  simp only [leaf, Set.mem_ofPred_eq] at h
  obtain ⟨_, _, ht, he, _⟩ := h
  have norm : a^2+x^2+c^2+y^2+b^2+x^2+y^2 = i^2+j^2+k^2 := by
    linear_combination (a+c+b+i+j+k)*ht - 2*he
  have bound : ∀ z : ℝ, z^2 ≤ i^2+j^2+k^2 → -R ≤ z ∧ z ≤ R := by
    intro z hz
    apply abs_le.mp
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hz
  have ha := bound a (by nlinarith only [norm, sq_nonneg x, sq_nonneg c, sq_nonneg y, sq_nonneg b])
  have hx := bound x (by nlinarith only [norm, sq_nonneg a, sq_nonneg c, sq_nonneg y, sq_nonneg b, sq_nonneg x])
  have hc := bound c (by nlinarith only [norm, sq_nonneg a, sq_nonneg x, sq_nonneg y, sq_nonneg b])
  have hy := bound y (by nlinarith only [norm, sq_nonneg a, sq_nonneg c, sq_nonneg x, sq_nonneg b, sq_nonneg y])
  have hb := bound b (by nlinarith only [norm, sq_nonneg a, sq_nonneg c, sq_nonneg y, sq_nonneg x])
  exact ⟨⟨ha.1,hx.1,hc.1,hy.1,hb.1⟩, ⟨ha.2,hx.2,hc.2,hy.2,hb.2⟩⟩

private lemma chart (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∃ h : (leaf i j k) ≃ₜ hexagon, ∀ s, (h s).val = plot i j k s.val := by
  let f : leaf i j k → hexagon := fun s => ⟨plot i j k s.val, inHex ij jk ki s.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro s t e
      exact Subtype.ext (uniquePlot ij jk ki s.property t.property (congrArg Subtype.val e))
    · intro z
      obtain ⟨s, hs, he⟩ := onto ij jk ki z.property
      exact ⟨⟨s,hs⟩, Subtype.ext he⟩
  let _ : CompactSpace (leaf i j k) := isCompact_iff_compactSpace.mp (compactLeaf i j k)
  have cont : Continuous (Equiv.ofBijective f bij) := by
    change Continuous f
    unfold f plot coord weight
    fun_prop
  exact ⟨cont.homeoOfEquivCompactToT2, fun _ => rfl⟩

private lemma conserved (f : ℝ → ℝ) (t u : ℝ) (hf : ∀ r, HasDerivAt f 0 r) :
    f t = f u :=
  is_const_of_deriv_eq_zero (fun r => (hf r).differentiableAt) (fun r => (hf r).deriv) t u

/- Integrating factors preserve nonnegativity even on a split block. -/
private lemma keepSign {f g : ℝ → ℝ} {u : ℝ} (hg : Continuous g)
    (hf : ∀ r, HasDerivAt f (f r * g r) r) (hu : 0 ≤ f u) (t : ℝ) : 0 ≤ f t := by
  let F := fun r => ∫ z in u..r, g z
  have hF : ∀ r, HasDerivAt F (g r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable u r)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have e : f t * Real.exp (-F t) = f u * Real.exp (-F u) := by
    apply conserved (fun r => f r * Real.exp (-F r)) t u
    intro r
    exact ((hf r).fun_mul (hF r).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  apply nonneg_of_mul_nonneg_left _ (Real.exp_pos (-F t))
  rw [e]
  exact mul_nonneg hu (Real.exp_pos _).le

private lemma stays {s : ℝ → State} {u : ℝ} (hs : Toda s)
    (h : s u ∈ leaf i j k) (t : ℝ) : s t ∈ leaf i j k := by
  let A := fun r => (s r).1
  let X := fun r => (s r).2.1
  let C := fun r => (s r).2.2.1
  let Y := fun r => (s r).2.2.2.1
  let B := fun r => (s r).2.2.2.2
  have ha : Continuous A := continuous_iff_continuousAt.mpr fun r => (hs r).1.continuousAt
  have hc : Continuous C := continuous_iff_continuousAt.mpr fun r => (hs r).2.2.1.continuousAt
  have hb : Continuous B := continuous_iff_continuousAt.mpr fun r => (hs r).2.2.2.2.continuousAt
  obtain ⟨hx,hy,ht,he,hd⟩ := h
  refine ⟨keepSign (f := X) (hc.sub ha) (fun r => (hs r).2.1) hx t,
    keepSign (f := Y) (hb.sub hc) (fun r => (hs r).2.2.2.1) hy t,
    Eq.trans ?_ ht, Eq.trans ?_ he, Eq.trans ?_ hd⟩
  · apply conserved (fun r => A r + C r + B r) t u
    intro r
    obtain ⟨da,_,dc,_,db⟩ := hs r
    exact ((da.fun_add dc).fun_add db).congr_deriv (by ring)
  · apply conserved (fun r => A r*C r + A r*B r + C r*B r - X r^2 - Y r^2) t u
    intro r
    obtain ⟨da,dx,dc,dy,db⟩ := hs r
    have d := ((da.fun_mul dc).fun_add (da.fun_mul db)).fun_add (dc.fun_mul db)
    exact ((d.fun_sub (dx.fun_pow 2)).fun_sub (dy.fun_pow 2)).congr_deriv (by norm_num; ring)
  · apply conserved (fun r => A r*C r*B r - X r^2*B r - A r*Y r^2) t u
    intro r
    obtain ⟨da,dx,dc,dy,db⟩ := hs r
    have d := ((da.fun_mul dc).fun_mul db).fun_sub ((dx.fun_pow 2).fun_mul db)
    exact (d.fun_sub (da.fun_mul (dy.fun_pow 2))).congr_deriv (by norm_num; ring)

/- Reversing the path changes the sign of time. Use a single derivative
calculation for both endpoints. -/
private lemma evolve {A X : ℝ → ℝ} {t σ : ℝ}
    (h : (A t,X t,c,y,b) ∈ leaf i j k)
    (ha : HasDerivAt A (σ * (2 * X t ^ 2)) t)
    (hx : HasDerivAt X (σ * (X t * (c - A t))) t) :
    HasDerivAt (fun u => weight i j k (A u) (X u))
      (σ * (2 * (i - A t) * weight i j k (A t) (X t))) t := by
  have d := (((ha.sub_const j).fun_mul (ha.sub_const k)).fun_add
    (hx.fun_mul hx)).div_const ((i-j)*(i-k))
  have hr := residual h
  have ht : A t + c + b = i + j + k := h.2.2.1
  have e : σ * (2 * X t ^ 2) * (A t - k) + (A t - j) * (σ * (2 * X t ^ 2)) +
      (σ * (X t * (c - A t)) * X t + X t * (σ * (X t * (c - A t)))) =
      σ * (2 * (i - A t) * ((A t - j)*(A t - k) + X t^2)) := by
    linear_combination 2*σ*hr + 2*σ*(X t)^2*ht
  rw [e, mul_div_assoc, mul_div_assoc] at d
  simpa only [weight, pow_two] using d

end OMA.S_mo_179125_c2

open OMA.S_mo_179125_c2

theorem OMA.solution : type_of% @OMA.S_mo_179125_c2.main := by
  intro i j k ij jk ki
  refine ⟨chart ij jk ki, ?_, ?_⟩
  · rintro ⟨a,x,c,y,b⟩ h
    refine ⟨side ij jk ki h, ?_⟩
    rw [← side ij jk ki (revPath h)]
    simp only [coord]
    constructor <;> intro e <;> linarith
  · intro s hs t₀ h₀ t
    have h := stays hs h₀ t
    refine ⟨h, inHex ij jk ki h, ?_⟩
    obtain ⟨ha,hx,_,hy,hb⟩ := hs t
    have d₁ := evolve (A := fun u => (s u).1) (X := fun u => (s u).2.1)
      (c := (s t).2.2.1) (y := (s t).2.2.2.1) (b := (s t).2.2.2.2)
      (i := i) (j := j) (k := k) (σ := 1) (t := t) h
      (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hx)
    have d₂ := evolve (A := fun u => (s u).2.2.2.2) (X := fun u => (s u).2.2.2.1)
      (c := (s t).2.2.1) (y := (s t).2.1) (b := (s t).1)
      (i := i) (j := j) (k := k) (σ := -1) (t := t) (revPath h)
      (by simpa only [neg_one_mul] using hb)
      (by simpa only [neg_one_mul, ← mul_neg, neg_sub] using hy)
    simpa only [coord, one_mul, neg_one_mul, sub_neg_eq_add] using d₁.fun_sub d₂
