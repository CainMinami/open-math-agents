import OMAStatements.S_mo_147288_c2
open MeasureTheory Set
open scoped Real
open OMA.S_mo_147288_c2

noncomputable section
namespace DiskFFT

lemma turn_add (a b : ℝ) : turn (a+b) = turn a * turn b := by
  simp only [turn, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma unit_turn (a : ℝ) : ‖turn a‖ = 1 := by
  rw [turn, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma period (a : ℝ) (m : ℕ) : turn (a + 2 * π * m) = turn a := by
  rw [turn_add, show turn (2 * π * m) = 1 from ?_, mul_one]
  unfold turn
  push_cast
  rw [show Complex.I * (2 * (π : ℂ) * m) = (m : ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_nat_mul_two_pi_mul_I]

def character {n : ℕ} (i j : Grid n) :=
  turn (2 * π * ((dst Prod.fst n j : ℝ) * src Prod.fst n i +
    (dst Prod.snd n j : ℝ) * src Prod.snd n i) / 2^n)

def direct {n : ℕ} (v : Grid n → ℂ) (j : Grid n) := ∑ i, v i * character i j

lemma radix {n : ℕ} (s : Digit) (i : Grid n) (j : Grid (n+1)) :
    character (Fin.cons s i) j = tw (j 0) (Fin.cons s i) * character i (Fin.tail j) := by
  unfold character tw
  rw [← turn_add, ← period (_ + _) (s.1.val * dst Prod.fst n (Fin.tail j) +
    s.2.val * dst Prod.snd n (Fin.tail j))]
  congr 1
  simp only [src, dst, Fin.cons_zero, Fin.tail_cons]
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma split_sum {R : Type} [AddCommMonoid R] {n : ℕ} (f : Grid (n+1) → R) :
    ∑ i, f i = ∑ i : Grid n, ∑ s : Digit, f (Fin.cons s i) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun z : Digit × Grid n => f (Fin.cons z.1 z.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n+1) => Digit) _ f (by intro; rfl)).symm

def stage {n : ℕ} (op : Butterfly) (v : Grid (n+1) → ℂ) (b : Digit) (i : Grid n) :=
  op (fun s => v (Fin.cons s i)) (fun s => tw b (Fin.cons s i))

lemma stage_error {n : ℕ} (op : Butterfly) (δ : ℝ)
    (hop : ∀ u z : Digit → ℂ, (∀ a, ‖z a‖ = 1) → ‖op u z - ∑ a, u a * z a‖ ≤ δ * ∑ a, ‖u a‖)
    (v : Grid (n+1) → ℂ) (j : Grid (n+1)) :
    ‖direct (stage op v (j 0)) (Fin.tail j) - direct v j‖ ≤ δ * ∑ i, ‖v i‖ := by
  unfold direct
  rw [split_sum (fun i => v i * character i j), ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Grid n, δ * ∑ s : Digit, ‖v (Fin.cons s i)‖ := by
      apply norm_sum_le_of_le
      intro i _
      simp_rw [radix, ← mul_assoc, ← Finset.sum_mul]
      rw [← sub_mul, norm_mul, show ‖character i (Fin.tail j)‖ = 1 from unit_turn _, mul_one]
      exact hop _ _ (fun _ => unit_turn _)
    _ = _ := by rw [← Finset.mul_sum, ← split_sum (fun i => ‖v i‖)]

lemma magnitude {x y : ℂ} {a b : ℝ} (he : ‖x - y‖ ≤ (a-1)*b) (hy : ‖y‖ ≤ b) :
    ‖x‖ ≤ a * b := by
  have h := norm_add_le_of_le he hy
  rw [sub_add_cancel, sub_mul, one_mul, sub_add_cancel] at h
  exact h

lemma stage_size {n : ℕ} (op : Butterfly) (δ : ℝ)
    (hop : ∀ u z : Digit → ℂ, (∀ a, ‖z a‖ = 1) → ‖op u z - ∑ a, u a * z a‖ ≤ δ * ∑ a, ‖u a‖)
    (v : Grid (n+1) → ℂ) (b : Digit) :
    ∑ i, ‖stage op v b i‖ ≤ (1+δ) * ∑ i, ‖v i‖ := by
  rw [split_sum (fun i => ‖v i‖), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply magnitude (y := ∑ s : Digit, v (Fin.cons s i) * tw b (Fin.cons s i))
  · rw [add_sub_cancel_left]
    exact hop _ _ (fun _ => unit_turn _)
  · apply norm_sum_le_of_le
    intro s _
    rw [norm_mul, tw, unit_turn, mul_one]

lemma triangle {x y z : ℂ} {a b : ℝ} (h : ‖x - y‖ ≤ a) (g : ‖y - z‖ ≤ b) :
    ‖x - z‖ ≤ a + b :=
  (show ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ by simpa only [dist_eq_norm] using dist_triangle x y z).trans (add_le_add h g)

lemma growth {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : 0 ≤ (1+δ)^n - 1 :=
  sub_nonneg.mpr (one_le_pow₀ (by linarith))

lemma cascade {δ a b : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (ha : a ≤ (1+δ)*b) :
    ((1+δ)^n - 1) * a + δ*b ≤ ((1+δ)^(n+1) - 1) * b := by
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (growth hδ n)) (le_refl (δ*b))).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

lemma fft_error (op : Butterfly) (δ : ℝ) (hδ : 0 ≤ δ)
    (hop : ∀ u z : Digit → ℂ, (∀ a, ‖z a‖ = 1) → ‖op u z - ∑ a, u a * z a‖ ≤ δ * ∑ a, ‖u a‖)
    (n : ℕ) (v : Grid n → ℂ) (j : Grid n) :
    ‖(fft op n v).1 j - direct v j‖ ≤ ((1+δ)^n - 1) * ∑ i, ‖v i‖ := by
  induction n with
  | zero =>
    have h : ∀ i : Grid 0, v i = v j := fun i => congrArg v (Subsingleton.elim i j)
    rw [direct, Fintype.sum_unique, h]
    simp [fft, character, dst, src, turn]
  | succ n ih =>
    rw [fft]
    exact (triangle (ih (stage op v (j 0)) (Fin.tail j)) (stage_error op δ hop v j)).trans
      (cascade hδ n (stage_size op δ hop v (j 0)))

lemma grid_size (n : ℕ) : Fintype.card (Grid n) = 4^n := by
  simp [Grid, Digit, show (2:ℕ)*2 = 4 by rfl]

lemma fft_cost (op : Butterfly) (n : ℕ) (v : Grid n → ℂ) :
    (fft op n v).2 = 4*n*4^n := by
  induction n with
  | zero => simp [fft]
  | succ n ih =>
    rw [fft]
    simp only [ih, grid_size, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      show Fintype.card Digit = 4 by simp [Digit], pow_succ]
    ring

lemma cost (op : Butterfly) (g : Mesh) (p : ℕ) (fl : ℂ → ℂ) (mix : DotRule (Mode p))
    {n m b : ℕ}
    (v : Fin b → Grid n → ℂ) (k : Fin m → Pt) (j : Fin m → Grid n) :
    (batch op g p fl mix v k j).2 = b * p^2 * ((4*n+1)*4^n + m) := by
  simp only [batch, transform, fft_cost, grid_size, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Mode, Fintype.card_prod, Fintype.card_fin]
  ring

lemma tail_pos (p : ℕ) : 0 ≤ tailBound p := by
  unfold tailBound
  positivity

def poly (p : ℕ) (d x : ℝ) : ℂ := ∑ a : Fin p, coeff d a.val * (x : ℂ)^a.val

lemma poly_error {p : ℕ} (hp : 0 < p) {d x : ℝ} (hd : ‖d‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖turn (d * x) - poly p d x‖ ≤ tailBound p := by
  let z := Complex.I * ((d * x : ℝ) : ℂ)
  have hz : ‖z‖ ≤ 1 := by
    unfold z
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_mul]
    exact mul_le_one₀ hd (norm_nonneg _) hx
  have hpoly : poly p d x = ∑ a ∈ Finset.range p, z^a / a.factorial := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => z^a / a.factorial)]
    apply Finset.sum_congr rfl
    intro a _
    dsimp [coeff, z]
    rw [Complex.ofReal_mul, ← mul_assoc, mul_pow]
    ring
  rw [hpoly]
  refine (Complex.exp_bound hz hp).trans ?_
  change ‖z‖ ^ p * tailBound p ≤ tailBound p
  exact mul_le_of_le_one_left (tail_pos p) (pow_le_one₀ (norm_nonneg _) hz)

lemma coeff_sum {d : ℝ} (hd : ‖d‖ ≤ 1) (p : ℕ) :
    ∑ a : Fin p, ‖coeff d a.val‖ ≤ Real.exp 1 := by
  simp only [coeff, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun a => ‖d‖^a / a.factorial)]
  exact (Real.sum_le_exp_of_nonneg (norm_nonneg d) p).trans (Real.exp_le_exp.mpr hd)

lemma factor_sum {g : Mesh} {n : ℕ} {j : Grid n} {k : Pt}
    (hd : ‖offset g j k‖ ≤ 1) (p : ℕ) :
    ∑ q : Mode p, ‖factor g j k q‖ ≤ (Real.exp 1)^2 := by
  simp only [factor, weight, norm_mul, wave, unit_turn, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  exact mul_le_mul (coeff_sum ((norm_fst_le _).trans hd) p)
    (coeff_sum ((norm_snd_le _).trans hd) p) (by positivity) (by positivity)

def interp (p : ℕ) (d x : Pt) := ∑ q : Mode p, weight d q * mono q x

lemma tensor (p : ℕ) (d x : Pt) :
    interp p d x = poly p d.1 x.1 * poly p d.2 x.2 := by
  unfold interp poly
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  dsimp [mono, weight]
  ring

lemma interp_error {p : ℕ} (hp : 0 < p) {d x : Pt} (hd : ‖d‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖wave d x - interp p d x‖ ≤ kernelError p := by
  have h₁ := poly_error hp ((norm_fst_le d).trans hd) ((norm_fst_le x).trans hx)
  have h₂ := poly_error hp ((norm_snd_le d).trans hd) ((norm_snd_le x).trans hx)
  have hb : ‖poly p d.1 x.1‖ ≤ 1 + tailBound p := by
    rw [norm_sub_rev] at h₁
    simpa only [sub_add_cancel, add_sub_cancel, unit_turn, add_comm] using
      norm_add_le_of_le h₁ (unit_turn (d.1 * x.1)).le
  rw [wave, turn_add, tensor]
  have ha : ‖turn (d.1*x.1) * turn (d.2*x.2) - poly p d.1 x.1 * turn (d.2*x.2)‖ ≤
      tailBound p := by
    rw [← sub_mul, norm_mul, unit_turn, mul_one]
    exact h₁
  have hc : ‖poly p d.1 x.1 * turn (d.2*x.2) - poly p d.1 x.1 * poly p d.2 x.2‖ ≤
      (1 + tailBound p) * tailBound p := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul hb h₂ (norm_nonneg _) (add_nonneg zero_le_one (tail_pos p))
  exact (triangle ha hc).trans (by unfold kernelError; exact le_of_eq (by ring))

lemma phase (g : Mesh) (hh : 0 < g.h) {n : ℕ} (i j : Grid n) (k : Pt) :
    wave (angular k) (node g i) =
      wave (binFreq g j) g.origin * wave g.anchor (node g i) * character i j *
        wave (offset g j k) (node g i) := by
  unfold wave character
  simp only [← turn_add]
  congr 1
  simp only [offset, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, node, binFreq]
  field_simp
  ring

def approxWave (g : Mesh) (p : ℕ) {n : ℕ} (j : Grid n) (k : Pt) (i : Grid n) :=
  wave (binFreq g j) g.origin * wave g.anchor (node g i) * character i j *
    interp p (offset g j k) (node g i)

lemma approx_error {g : Mesh} (hh : 0 < g.h) {p n : ℕ} (hp : 0 < p)
    {j i : Grid n} {k : Pt} (hd : ‖offset g j k‖ ≤ 1) (hx : ‖node g i‖ ≤ 1) :
    ‖wave (angular k) (node g i) - approxWave g p j k i‖ ≤ kernelError p := by
  rw [phase g hh i j k, approxWave, ← mul_sub]
  simp only [norm_mul, character, wave, unit_turn, one_mul]
  exact interp_error hp hd hx

def ideal (g : Mesh) (p : ℕ) {n : ℕ} (v : Grid n → ℂ) (k : Pt) (j : Grid n) :=
  ∑ i, v i * approxWave g p j k i

lemma rearrange (g : Mesh) (p : ℕ) {n : ℕ} (v : Grid n → ℂ) (k : Pt) (j : Grid n) :
    ideal g p v k j = ∑ q : Mode p, direct (load g v q) j * factor g j k q := by
  simp only [ideal, direct, approxWave, interp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro i _
  unfold load factor
  ring

lemma load_le {g : Mesh} {n p : ℕ} {v : Grid n → ℂ}
    (hs : ∀ i, v i ≠ 0 → ‖node g i‖ ≤ 1) (q : Mode p) (i : Grid n) :
    ‖load g v q i‖ ≤ ‖v i‖ := by
  by_cases h : v i = 0
  · simp [load, h]
  have hx := hs i h
  simp only [load, norm_mul, wave, unit_turn, mul_one]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [mono, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ((norm_fst_le _).trans hx))
    (by positivity) (pow_le_one₀ (norm_nonneg _) ((norm_snd_le _).trans hx))

lemma direct_le {n : ℕ} (v : Grid n → ℂ) (j : Grid n) :
    ‖direct v j‖ ≤ ∑ i, ‖v i‖ := by
  apply norm_sum_le_of_le
  intro i _
  rw [norm_mul, character, unit_turn, mul_one]

lemma rounded_fft (op : Butterfly) (δ : ℝ) (hδ : 0 ≤ δ)
    (hop : ∀ u z : Digit → ℂ, (∀ a, ‖z a‖ = 1) → ‖op u z - ∑ a, u a * z a‖ ≤ δ * ∑ a, ‖u a‖)
    (fl : ℂ → ℂ) (hfl : ∀ x, ‖fl x - x‖ ≤ δ * ‖x‖)
    {n : ℕ} (v : Grid n → ℂ) (j : Grid n) :
    ‖(fft op n (fl ∘ v)).1 j - direct v j‖ ≤ ((1+δ)^(n+1)-1) * ∑ i, ‖v i‖ := by
  have ha : ∑ i, ‖fl (v i)‖ ≤ (1+δ) * ∑ i, ‖v i‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply magnitude (y := v i) _ le_rfl
    rw [add_sub_cancel_left]
    exact hfl _
  have he : ‖direct (fl ∘ v) j - direct v j‖ ≤ δ * ∑ i, ‖v i‖ := by
    unfold direct
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply norm_sum_le_of_le
    intro i _
    rw [← sub_mul, norm_mul, character, unit_turn, mul_one]
    exact hfl _
  exact (triangle (fft_error op δ hδ hop n (fl ∘ v) j) he).trans (cascade hδ n ha)

lemma turn_diff (a b : ℝ) : ‖turn a - turn b‖ ≤ ‖a - b‖ := by
  calc
    _ = ‖(turn (a-b) - 1) * turn b‖ := by rw [sub_mul, ← turn_add, sub_add_cancel, one_mul]
    _ ≤ _ := by
      rw [norm_mul, unit_turn, mul_one]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma wave_diff (w : Pt) {x y : Pt} {r : ℝ} (hr : ‖x-y‖ ≤ r) :
    ‖wave w x - wave w y‖ ≤ (|w.1| + |w.2|) * r := by
  apply (turn_diff _ _).trans
  rw [show w.1*x.1 + w.2*x.2 - (w.1*y.1 + w.2*y.2) =
      w.1*(x-y).1 + w.2*(x-y).2 by simp only [Prod.fst_sub, Prod.snd_sub]; ring, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hr) (abs_nonneg _)
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hr) (abs_nonneg _)

lemma sample_error {g : Mesh} (hh : 0 < g.h) {p n : ℕ} (hp : 0 < p)
    {j i : Grid n} {k : Pt} (hd : ‖offset g j k‖ ≤ 1)
    {x : Pt} {u s : ℂ} {r e : ℝ} (hs : s ≠ 0 → ‖node g i‖ ≤ 1)
    (hr : ‖x - node g i‖ ≤ r) (he : ‖u - s‖ ≤ e) :
    ‖u * wave (angular k) x - s * approxWave g p j k i‖ ≤
      e + ‖s‖ * ((|(angular k).1| + |(angular k).2|) * r + kernelError p) := by
  refine triangle (y := s * wave (angular k) x) ?_ ?_
  · rw [← sub_mul, norm_mul, show ‖wave (angular k) x‖ = 1 from unit_turn _, mul_one]
    exact he
  · by_cases h : s = 0
    · simp [h]
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (triangle (wave_diff (angular k) hr) (approx_error hh hp hd (hs h))) (norm_nonneg _)

lemma integrate {g : Mesh} (hh : 0 < g.h) {p n : ℕ} (hp : 0 < p)
    {j : Grid n} {k : Pt} (hd : ‖offset g j k‖ ≤ 1)
    (μ : Grid n → Measure Pt) [∀ i, IsFiniteMeasure (μ i)] (hcover : disk = ∑ i, μ i)
    (f : Pt → ℂ) (s : Grid n → ℂ) (r e : Grid n → ℝ)
    (hint : ∀ i, Integrable (fun x => f x * wave (angular k) x) (μ i))
    (hdata : ∀ i, ∀ᵐ x ∂μ i, ‖x - node g i‖ ≤ r i ∧ ‖f x - s i‖ ≤ e i)
    (hs : ∀ i, s i ≠ 0 → ‖node g i‖ ≤ 1) :
    ‖field f k - ideal g p (mass μ s) k j‖ ≤ budget μ s r e k p := by
  unfold field ideal budget
  rw [hcover, integral_finsetSum_measure (fun i _ => hint i), ← Finset.sum_sub_distrib]
  apply norm_sum_le_of_le
  intro i _
  have hc : mass μ s i * approxWave g p j k i =
      ∫ _x : Pt, s i * approxWave g p j k i ∂μ i := by
    rw [integral_const, Complex.real_smul, mass, mul_assoc]
  rw [hc, ← integral_sub (hint i) (integrable_const _)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hdata i] with x hx
  exact sample_error hh hp hd (hs i) hx.1 hx.2

lemma mixing {p : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (mix : DotRule (Mode p))
    (hmix : ∀ u z : Mode p → ℂ,
      ‖mix u z - ∑ q, u q * z q‖ ≤ δ * ∑ q, ‖u q‖ * ‖z q‖)
    (n : ℕ) (u w z : Mode p → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∑ q, ‖z q‖ ≤ (Real.exp 1)^2)
    (hw : ∀ q, ‖w q‖ ≤ B) (hu : ∀ q, ‖u q - w q‖ ≤ ((1+δ)^n - 1)*B) :
    ‖mix u z - ∑ q, w q * z q‖ ≤ ((1+δ)^(n+1)-1) * (Real.exp 1)^2 * B := by
  have h₁ : ‖mix u z - ∑ q, u q * z q‖ ≤ δ * ((1+δ)^n * B * (Real.exp 1)^2) := by
    refine (hmix u z).trans (mul_le_mul_of_nonneg_left ?_ hδ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_right (magnitude (hu q) (hw q)) (norm_nonneg _)
  have h₂ : ‖(∑ q, u q * z q) - ∑ q, w q * z q‖ ≤
      ((1+δ)^n - 1) * B * (Real.exp 1)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (mul_nonneg (growth hδ n) hB))
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply norm_sum_le_of_le
    intro q _
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hu q) (norm_nonneg _)
  refine (triangle h₁ h₂).trans (le_of_eq ?_)
  rw [pow_succ]
  ring

lemma arithmetic (op : Butterfly) (δ : ℝ) (hδ : 0 ≤ δ)
    (hop : ∀ u z : Digit → ℂ, (∀ a, ‖z a‖ = 1) → ‖op u z - ∑ a, u a * z a‖ ≤ δ * ∑ a, ‖u a‖)
    (fl : ℂ → ℂ) (hfl : ∀ x, ‖fl x - x‖ ≤ δ * ‖x‖)
    (g : Mesh) (p : ℕ) (mix : DotRule (Mode p))
    (hmix : ∀ u z : Mode p → ℂ,
      ‖mix u z - ∑ q, u q * z q‖ ≤ δ * ∑ q, ‖u q‖ * ‖z q‖)
    {n m : ℕ} (v : Grid n → ℂ) (hs : ∀ i, v i ≠ 0 → ‖node g i‖ ≤ 1)
    (k : Fin m → Pt) (j : Fin m → Grid n) (t : Fin m)
    (hd : ‖offset g (j t) (k t)‖ ≤ 1) :
    ‖ideal g p v (k t) (j t) - (transform op g p fl mix v k j).1 t‖ ≤
      ((1 + δ)^(n+2) - 1) * (Real.exp 1)^2 * ∑ i, ‖v i‖ := by
  have hl (q : Mode p) : ∑ i, ‖load g v q i‖ ≤ ∑ i, ‖v i‖ :=
    Finset.sum_le_sum fun i _ => load_le hs q i
  rw [norm_sub_rev, rearrange]
  exact mixing δ hδ mix hmix (n+1)
    (fun q => (fft op n (fl ∘ load g v q)).1 (j t))
    (fun q => direct (load g v q) (j t)) (factor g (j t) (k t)) (∑ i, ‖v i‖)
    (by positivity) (factor_sum hd p) (fun q => (direct_le _ _).trans (hl q))
    (fun q => (rounded_fft op δ hδ hop fl hfl (load g v q) (j t)).trans
      (mul_le_mul_of_nonneg_left (hl q) (growth hδ (n+1))))

end DiskFFT

theorem OMA.solution : type_of% @OMA.S_mo_147288_c2.main := by
  intro n m b p g op δ fl mix f s k j μ inst r e hh hp hδ hfl hop hmix hcover hint hdata hs hj
  refine ⟨DiskFFT.cost op g p fl mix (fun l => mass μ (s l)) k j, ?_⟩
  intro l t
  have ha : ∀ i, mass μ (s l) i ≠ 0 → ‖node g i‖ ≤ 1 := by
    intro i hi
    apply hs l i
    intro hz
    exact hi (by simp [mass, hz])
  exact DiskFFT.triangle
    (DiskFFT.integrate hh hp (hj t) μ hcover (f l) (s l) r (e l) (hint l t) (hdata l) (hs l))
    (DiskFFT.arithmetic op δ hδ hop fl hfl g p mix hmix (mass μ (s l)) ha k j t (hj t))
