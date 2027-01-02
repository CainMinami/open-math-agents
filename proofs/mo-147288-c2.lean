import OMAStatements.S_mo_147288_c2

noncomputable section
open MeasureTheory
open scoped Real
open OMA.S_mo_147288_c2

lemma disk_turn_add (a b : ℝ) : turn (a+b) = turn a * turn b := by
  simp [turn, mul_add, Complex.exp_add]

lemma disk_unit (a : ℝ) : ‖turn a‖ = 1 := Complex.norm_exp_I_mul_ofReal a

def disk_char {n : ℕ} (i j : Grid n) :=
  turn (2 * π * ((dst Prod.fst n j : ℝ) * src Prod.fst n i +
    (dst Prod.snd n j : ℝ) * src Prod.snd n i) / 2^n)

def disk_direct {n : ℕ} (v : Grid n → ℂ) (j : Grid n) := ∑ i, v i * disk_char i j

lemma disk_radix {n : ℕ} (s : Digit) (i : Grid n) (j : Grid (n+1)) :
    disk_char (Fin.cons s i) j = tw (j 0) (Fin.cons s i) * disk_char i (Fin.tail j) := by
  unfold disk_char tw turn
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  use s.1.val * dst Prod.fst n (Fin.tail j) + s.2.val * dst Prod.snd n (Fin.tail j)
  simp [src, dst, pow_succ]
  field_simp
  ring

lemma disk_split {R : Type} [AddCommMonoid R] {n : ℕ} (f : Grid (n+1) → R) :
    ∑ i, f i = ∑ i : Grid n, ∑ s : Digit, f (Fin.cons s i) :=
  ((Fin.consEquiv fun _ => Digit).sum_comp f).symm.trans (Fintype.sum_prod_type_right _)

lemma disk_magnitude {x y : ℂ} {a b : ℝ} (he : ‖x - y‖ ≤ (a-1)*b) (hy : ‖y‖ ≤ b) :
    ‖x‖ ≤ a * b :=
  (norm_le_norm_add_norm_sub' x y).trans (by linarith)

lemma disk_triangle {x y z : ℂ} {a b : ℝ} (h : ‖x - y‖ ≤ a) (g : ‖y - z‖ ≤ b) :
    ‖x - z‖ ≤ a + b :=
  (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add h g)

lemma disk_growth {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : 0 ≤ (1+δ)^n - 1 :=
  sub_nonneg.mpr (one_le_pow₀ (by linarith))

lemma disk_cascade {δ a b : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (ha : a ≤ (1+δ)*b) :
    ((1+δ)^n - 1) * a + δ*b ≤ ((1+δ)^(n+1) - 1) * b := by
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left ha (disk_growth hδ n)]

lemma disk_fft_error (op : Butterfly) (δ : ℝ) (hδ : 0 ≤ δ)
    (hop : ∀ u z : Digit → ℂ, (∀ a, ‖z a‖ = 1) → ‖op u z - ∑ a, u a * z a‖ ≤ δ * ∑ a, ‖u a‖)
    (n : ℕ) (v : Grid n → ℂ) (j : Grid n) :
    ‖(fft op n v).1 j - disk_direct v j‖ ≤ ((1+δ)^n - 1) * ∑ i, ‖v i‖ := by
  induction n with
  | zero => simp [fft, disk_direct, disk_char, dst, src, turn, Unique.eq_default j]
  | succ n ih =>
    rw [fft]
    refine (disk_triangle (ih _ (Fin.tail j)) ?_).trans (disk_cascade hδ n ?_)
    · unfold disk_direct
      rw [disk_split fun i => v i * disk_char i j, ← Finset.sum_sub_distrib,
        disk_split fun i => ‖v i‖, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun i _ => ?_
      simp_rw [disk_radix, ← mul_assoc, ← Finset.sum_mul]
      rw [← sub_mul, norm_mul, disk_char, disk_unit, mul_one]
      exact hop _ _ fun _ => disk_unit _
    · rw [disk_split fun i => ‖v i‖, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => disk_magnitude
        (by rw [add_sub_cancel_left]; exact hop _ _ fun _ => disk_unit _)
        (norm_sum_le_of_le _ fun s _ => by rw [norm_mul, tw, disk_unit, mul_one])

lemma disk_fft_cost (op : Butterfly) (n : ℕ) (v : Grid n → ℂ) :
    (fft op n v).2 = 4*n*4^n := by
  induction n <;> simp [fft, *, pow_succ]
  ring

lemma disk_tail (p : ℕ) : 0 ≤ tailBound p := by
  unfold tailBound
  positivity

def disk_poly (p : ℕ) (d x : ℝ) : ℂ := ∑ a : Fin p, coeff d a.val * (x : ℂ)^a.val

lemma disk_poly_error {p : ℕ} (hp : 0 < p) {d x : ℝ} (hd : ‖d‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖turn (d * x) - disk_poly p d x‖ ≤ tailBound p := by
  let z := Complex.I * ((d * x : ℝ) : ℂ)
  have hz : ‖z‖ ≤ 1 := by simpa [z] using mul_le_one₀ hd (norm_nonneg _) hx
  rw [show disk_poly p d x = ∑ a ∈ Finset.range p, z^a / a.factorial by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => by
      simp [coeff, z, mul_pow]
      ring]
  exact (Complex.exp_bound hz hp).trans
    (mul_le_of_le_one_left (disk_tail p) (pow_le_one₀ (norm_nonneg _) hz))

lemma disk_coeff_sum {d : ℝ} (hd : ‖d‖ ≤ 1) (p : ℕ) :
    ∑ a : Fin p, ‖coeff d a.val‖ ≤ Real.exp 1 := by
  simp [coeff]
  rw [Fin.sum_univ_eq_sum_range fun a => |d|^a / a.factorial]
  exact (Real.sum_le_exp_of_nonneg (abs_nonneg d) p).trans (Real.exp_le_exp.mpr hd)

def disk_interp (p : ℕ) (d x : Pt) := ∑ q : Mode p, weight d q * mono q x

lemma disk_interp_error {p : ℕ} (hp : 0 < p) {d x : Pt} (hd : ‖d‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖wave d x - disk_interp p d x‖ ≤ kernelError p := by
  have h₁ := disk_poly_error hp ((norm_fst_le d).trans hd) ((norm_fst_le x).trans hx)
  have h₂ := disk_poly_error hp ((norm_snd_le d).trans hd) ((norm_snd_le x).trans hx)
  have hb : ‖disk_poly p d.1 x.1‖ ≤ 1 + tailBound p :=
    (norm_le_norm_add_norm_sub _ _).trans (add_le_add (disk_unit _).le h₁)
  rw [wave, disk_turn_add, show disk_interp p d x = disk_poly p d.1 x.1 * disk_poly p d.2 x.2 by
    rw [disk_interp, Fintype.sum_prod_type, disk_poly, disk_poly, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_mul_mul_comm ..]
  exact (disk_triangle (y := disk_poly p d.1 x.1 * turn (d.2*x.2))
    (by rewrite [← sub_mul]; exact norm_mul_le_of_le h₁ (disk_unit _).le)
    (by rewrite [← mul_sub]; exact norm_mul_le_of_le hb h₂)).trans_eq (by unfold kernelError; ring)

lemma disk_wave_diff (w : Pt) {x y : Pt} {r : ℝ} (hr : ‖x-y‖ ≤ r) :
    ‖wave w x - wave w y‖ ≤ (|w.1| + |w.2|) * r := by
  unfold wave
  rw [← sub_add_cancel (w.1*x.1 + w.2*x.2) (w.1*y.1 + w.2*y.2), disk_turn_add, ← sub_one_mul,
    norm_mul, disk_unit, mul_one, add_sub_add_comm, ← mul_sub, ← mul_sub, add_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (norm_add_le_of_le
    (norm_mul_le_of_le le_rfl ((norm_fst_le _).trans hr))
    (norm_mul_le_of_le le_rfl ((norm_snd_le _).trans hr)))

def disk_approx (g : Mesh) (p : ℕ) {n : ℕ} (j : Grid n) (k : Pt) (i : Grid n) :=
  wave (binFreq g j) g.origin * wave g.anchor (node g i) * disk_char i j *
    disk_interp p (offset g j k) (node g i)

theorem OMA.solution : type_of% @OMA.S_mo_147288_c2.main := by
  intro n _ _ p g op δ fl mix _ s k j μ _ _ _ hh hp hδ hfl hop hmix hcover hint hdata hs hj
  refine ⟨by
    simp [batch, transform, disk_fft_cost]
    ring, fun l t => ?_⟩
  set v := mass μ (s l)
  refine disk_triangle (y := ∑ i, v i * disk_approx g p (j t) (k t) i) ?_ ?_
  · unfold field budget
    rw [hcover, integral_finsetSum_measure fun i _ => hint l t i, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun i _ => ?_
    simp only [v, mass]
    rw [mul_assoc, ← Complex.real_smul, ← integral_const,
      ← integral_sub (hint l t i) (integrable_const _)]
    refine norm_integral_le_of_norm_le_const ((hdata l i).mono fun x hx => ?_)
    refine disk_triangle (y := s l i * wave (angular (k t)) x) ?_ ?_
    · rw [wave, ← sub_mul, norm_mul, disk_unit, mul_one]
      exact hx.2
    by_cases h : s l i = 0
    · simp [h]
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left
      (disk_triangle (disk_wave_diff (angular (k t)) hx.1) ?_) (norm_nonneg _)
    rw [show wave (angular (k t)) (node g i) = wave (binFreq g (j t)) g.origin *
        wave g.anchor (node g i) * disk_char i (j t) * wave (offset g (j t) (k t)) (node g i) by
      unfold wave disk_char
      simp only [← disk_turn_add]
      congr 1
      simp [offset, node, binFreq]
      field_simp
      ring, disk_approx, ← mul_sub]
    simp [disk_char, wave, disk_unit]
    exact disk_interp_error hp (hj t) (hs l i h)
  · let u (q : Mode p) := (fft op n (fl ∘ load g v q)).1 (j t)
    let w (q : Mode p) := disk_direct (load g v q) (j t)
    let z (q : Mode p) := factor g (j t) (k t) q
    have hl (q : Mode p) : ∑ i, ‖load g v q i‖ ≤ ∑ i, ‖v i‖ := Finset.sum_le_sum fun i _ => by
      by_cases h : s l i = 0
      · simp [load, v, mass, h]
      rw [load, mul_assoc, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      simp [wave, disk_unit, mono]
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ((norm_fst_le _).trans (hs l i h)))
        (by positivity) (pow_le_one₀ (abs_nonneg _) ((norm_snd_le _).trans (hs l i h)))
    have hu (q) : ‖u q - w q‖ ≤ ((1+δ)^(n+1)-1) * ∑ i, ‖v i‖ := by
      refine (disk_triangle (disk_fft_error op δ hδ hop n _ _) (by
        simp only [w, disk_direct, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [← sub_mul, norm_mul, disk_char, disk_unit, mul_one]
          exact hfl _)).trans ((disk_cascade hδ n ?_).trans
            (mul_le_mul_of_nonneg_left (hl q) (disk_growth hδ _)))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        disk_magnitude (by rw [add_sub_cancel_left]; exact hfl _) le_rfl
    have hw (q) : ‖w q‖ ≤ ∑ i, ‖v i‖ :=
      (norm_sum_le_of_le _ fun i _ => by rw [norm_mul, disk_char, disk_unit, mul_one]).trans (hl q)
    have hz : ∑ q, ‖z q‖ ≤ (Real.exp 1)^2 := by
      simp only [z, factor, weight, norm_mul, wave, disk_unit, one_mul, Fintype.sum_prod_type,
        ← Finset.mul_sum, ← Finset.sum_mul, sq]
      exact mul_le_mul (disk_coeff_sum ((norm_fst_le _).trans (hj t)) p)
        (disk_coeff_sum ((norm_snd_le _).trans (hj t)) p) (by positivity) (by positivity)
    have h : ∑ q, ‖u q‖ * ‖z q‖ ≤ (1+δ)^(n+1) * (∑ i, ‖v i‖) * ∑ q, ‖z q‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_right (disk_magnitude (hu q) (hw q)) (norm_nonneg _)
    have h' : ‖∑ q, u q * z q - ∑ q, w q * z q‖ ≤
        ((1+δ)^(n+1)-1) * (∑ i, ‖v i‖) * ∑ q, ‖z q‖ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact norm_sum_le_of_le _ fun q _ => by
        rw [← sub_mul]
        exact norm_mul_le_of_le (hu q) le_rfl
    rw [norm_sub_rev, show ∑ i, v i * disk_approx g p (j t) (k t) i = ∑ q, w q * z q by
      simp only [disk_approx, disk_interp, w, disk_direct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by
        simp only [load, factor, z]
        ring]
    refine (disk_triangle (hmix u z) h').trans ?_
    have := mul_le_mul_of_nonneg_left hz
      (mul_nonneg (disk_growth hδ (n+2)) (by positivity : 0 ≤ ∑ i, ‖v i‖))
    rw [pow_succ _ (n+1)] at this ⊢
    linarith [mul_le_mul_of_nonneg_left h hδ]

end
