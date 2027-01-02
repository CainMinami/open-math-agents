import OMAStatements.S_mo_255146_c2

open Filter Topology OMA.S_mo_255146_c2

namespace ClementBlock

noncomputable section

-- Solve the rows successively, starting at the top with entry one.
def v (n : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x / (n - 1)
  | i + 2 => (x * v n x (i + 1) - ((i : ℝ) + 1) * v n x i) / (n - 1 - ((i : ℝ) + 1))

variable {n r i : ℕ} {x : ℝ}

lemma vcont (n i : ℕ) : Continuous (fun x => v n x i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp only [v]; fun_prop
    | 1 => simp only [v]; fun_prop
    | i+2 =>
      have h₁ := ih (i+1) (by omega)
      have h₀ := ih i (by omega)
      simp only [v]
      fun_prop

lemma coeff_pos (hn : 2*r ≤ n) (hi : i < r) : 0 < (n : ℝ) - 1 - i := by
  have h : (i : ℝ) + 1 < n := by exact_mod_cast (show i+1 < n by omega)
  linarith

lemma row (hn : 2*r ≤ n) (hi : i < r) (x : ℝ) :
    ((n : ℝ) - 1 - i) * v n x (i+1) + i * v n x (i-1) = x * v n x i := by
  have h : v n x (i+1) = (x * v n x i - i * v n x (i-1)) / ((n : ℝ) - 1 - i) := by
    cases i <;> simp [v]
  rw [h, mul_div_cancel₀ _ (coeff_pos hn hi).ne', sub_add_cancel]

-- At the upper endpoint the entries grow at least geometrically.
lemma trial (hr : 1 < r) (hn : 2*r ≤ n) :
    ∀ i ≤ r, 0 ≤ v n (2 * Real.sqrt ((r : ℝ) * (n - (r : ℝ)))) i := by
  let s := Real.sqrt ((r : ℝ) * (n - (r : ℝ)))
  let t := s / ((n : ℝ) - r)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn' : 2 * (r : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - r := by linarith
  have hs : s ^ 2 = (r : ℝ) * (n - (r : ℝ)) := Real.sq_sqrt (by positivity)
  have ht : 0 < t := by unfold t s; positivity
  have ht₁ : t * ((n : ℝ) - r) = s := div_mul_cancel₀ _ hd.ne'
  have ht₂ : s * t = r := by
    apply mul_right_cancel₀ hd.ne'
    rw [mul_assoc, ht₁, ← sq, hs]
  have ht₃ : ((n : ℝ) - r) * t^2 = r := by
    rw [sq, ← mul_assoc, mul_comm ((n : ℝ) - r) t, ht₁, ht₂]
  have ht₄ : t^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hd
    rw [ht₃, mul_one]
    linarith
  suffices h : ∀ i ≤ r, 0 ≤ v n (2*s) i ∧ (i ≠ 0 → t * v n (2*s) (i-1) ≤ v n (2*s) i) from
    fun i hi => (h i hi).1
  intro i hi
  induction i with
  | zero => simp [v]
  | succ i ih =>
    obtain ⟨hp, hprev⟩ := ih (by omega)
    have hprev' : (i : ℝ) * (t * v n (2*s) (i-1)) ≤ i * v n (2*s) i := by
      by_cases hz : i = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (hprev hz) (by positivity)
    have hi' : (i : ℝ) ≤ r := by exact_mod_cast (show i ≤ r by omega)
    have hcoef : ((n : ℝ) - 1 - i)*t^2 + i ≤ 2*s*t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr ht₄), sq_nonneg t]
    have hstep : t * v n (2*s) i ≤ v n (2*s) (i+1) := by
      apply le_of_mul_le_mul_left _ (mul_pos (coeff_pos hn (show i < r by omega)) ht)
      have he := row hn (show i < r by omega) (2*s)
      linarith only [mul_le_mul_of_nonneg_right hcoef hp, hprev', congrArg (fun a => t*a) he]
    exact ⟨(mul_nonneg ht.le hp).trans hstep, fun _ => by simpa using hstep⟩

-- The least parameter keeping all entries nonnegative has its first zero at r.
lemma boundary (hr : 1 < r) (hn : 2*r ≤ n) :
    ∃ x : ℝ, x ≤ 2 * Real.sqrt ((r : ℝ) * (n - (r : ℝ))) ∧
      (∀ i < r, 0 < v n x i) ∧ v n x r = 0 ∧ 0 < x := by
  let S := {y : ℝ | ∀ i ≤ r, 0 ≤ v n y i}
  have hS : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (vcont n i)
  have B : BddBelow S := by
    refine ⟨0, fun y hy => ?_⟩
    have h := row hn (show 0 < r by omega) y
    have p := mul_nonneg (coeff_pos hn (show 0 < r by omega)).le (hy 1 hr.le)
    simpa [v] using (show 0 ≤ y * v n y 0 by rw [← h]; simpa using p)
  let x := sInf S
  have hx : x ∈ S := hS.csInf_mem ⟨_, trial hr hn⟩ B
  have hp : ∀ i < r, 0 < v n x i := by
    intro i hi
    induction i with
    | zero => simp [v]
    | succ i ih =>
      apply lt_of_le_of_ne (hx _ hi.le)
      intro hz
      have he := row hn hi x
      rw [← hz, mul_zero, Nat.succ_sub_one] at he
      have h₁ := mul_nonneg (coeff_pos hn hi).le (hx _ hi)
      have h₂ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos i) : (0 : ℝ) < i.succ) (ih (by omega))
      linarith
  refine ⟨x, csInf_le B (trial hr hn), hp, ?_, ?_⟩
  · by_contra hne
    have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ Set.Iic r, 0 < v n y i := by
      rw [eventually_all_finite (Set.finite_Iic r)]
      intro i hi
      apply (vcont n i).continuousAt.tendsto.eventually_const_lt
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hi) with h | rfl
      · exact hp i h
      · exact lt_of_le_of_ne (hx _ le_rfl) (Ne.symm hne)
    obtain ⟨y, hy, hyx⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[<] x, y < x)).exists
    exact hyx.not_ge (csInf_le B (show y ∈ S from fun i hi => (hy i hi).le))
  · have h := row hn (show 0 < r by omega) x
    have p := mul_pos (coeff_pos hn (show 0 < r by omega)) (hp 1 hr)
    simpa [v] using (show 0 < x * v n x 0 by rw [← h]; simpa using p)

-- All entries are nonnegative reals. Split each row into its two possible terms.
lemma entries (hn : 2*r ≤ n) (i j : Fin r) :
    (‖clement n r i j‖ : ℂ) = clement n r i j ∧
    ‖clement n r i j‖ =
      (if j.val = i.val + 1 then (n : ℝ) - 1 - i.val else 0) +
      (if i.val = j.val + 1 then (i.val : ℝ) else 0) := by
  have h := (coeff_pos hn i.isLt).le
  have hc : (n : ℂ) - 1 - i.val = ↑((n : ℝ) - 1 - i.val) := by push_cast; rfl
  simp only [clement, Matrix.of_apply]
  by_cases he : j.val = i.val + 1
  · simp only [if_pos he, if_neg (show i.val ≠ j.val + 1 by omega), hc,
      Complex.norm_of_nonneg h, add_zero, and_self]
  · simp only [if_neg he]
    split <;> simp

lemma row_sum (hn : 2*r ≤ n) (hz : v n x r = 0) (i : Fin r) :
    ∑ j : Fin r, ‖clement n r i j‖ * v n x j.val = x * v n x i.val := by
  simp_rw [(entries hn i _).2, add_mul]
  rw [Finset.sum_add_distrib, ← row hn i.isLt]
  congr 1
  · by_cases h : i.val + 1 < r
    · let j : Fin r := ⟨i.val + 1, h⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [j]
      · intro b _ hb
        simp [show b.val ≠ i.val + 1 from fun e => hb (Fin.ext e)]
    · have e : i.val + 1 = r := by omega
      rw [e, hz, mul_zero]
      apply Finset.sum_eq_zero
      intro b _
      simp [b.isLt.ne]
  · by_cases h : i.val = 0
    · simp [h]
    · let j : Fin r := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [if_pos (show i.val = j.val + 1 by dsimp [j]; omega)]
      · intro b _ hb
        have e : i.val ≠ b.val + 1 := by
          intro he
          apply hb
          apply Fin.ext
          dsimp [j]
          omega
        simp [e]

lemma eigen (hr : 1 < r) (hn : 2*r ≤ n) (hz : v n x r = 0) :
    Module.End.HasEigenvalue (clement n r).toLin' (x : ℂ) := by
  let w : Fin r → ℂ := fun i => v n x i.val
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    funext i
    change ∑ j : Fin r, clement n r i j * (v n x j.val : ℂ) = (x : ℂ) * v n x i.val
    have h := congrArg Complex.ofReal (row_sum hn hz i)
    push_cast at h
    simpa only [(entries hn i _).1] using h
  · intro hw
    have := congrFun hw ⟨0, by omega⟩
    simp [w, v] at this

-- Compare a complex eigenvector with the positive one at a maximal ratio.
lemma dominates (hr : 1 < r) (hn : 2*r ≤ n) (hp : ∀ i < r, 0 < v n x i)
    (hz : v n x r = 0) (z : ℂ) (he : Module.End.HasEigenvalue (clement n r).toLin' z) :
    ‖z‖ ≤ x := by
  obtain ⟨u, hu, hne⟩ := he.exists_hasEigenvector
  let f := fun i : Fin r => ‖u i‖ / v n x i.val
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hle (j : Fin r) : ‖u j‖ ≤ f i * v n x j.val :=
    (div_le_iff₀ (hp _ j.isLt)).mp (hi j (Finset.mem_univ j))
  have hfi : f i * v n x i.val = ‖u i‖ := div_mul_cancel₀ _ (hp _ i.isLt).ne'
  have hpos : 0 < ‖u i‖ := by
    by_contra! h
    have hf : f i ≤ 0 := nonpos_of_mul_nonpos_left (hfi.trans_le h) (hp _ i.isLt)
    apply hne
    funext j
    exact norm_le_zero_iff.mp ((hle j).trans (mul_nonpos_of_nonpos_of_nonneg hf (hp _ j.isLt).le))
  have eq : ∑ j : Fin r, clement n r i j * u j = z * u i :=
    congrFun (Module.End.mem_eigenspace_iff.mp hu) i
  apply le_of_mul_le_mul_right _ hpos
  calc
    ‖z‖ * ‖u i‖ = ‖∑ j : Fin r, clement n r i j * u j‖ := by rw [eq, norm_mul]
    _ ≤ ∑ j : Fin r, ‖clement n r i j * u j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin r, f i * (‖clement n r i j‖ * v n x j.val) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, mul_left_comm (f i)]
      exact mul_le_mul_of_nonneg_left (hle j) (norm_nonneg _)
    _ = x * ‖u i‖ := by rw [← Finset.mul_sum, row_sum hn hz, mul_left_comm, hfi]


-- Divide each row by its positive entry. Contributions from the two ends
-- of one edge have product (i+1)(n-1-i), so their sum has a uniform lower
-- bound on the last k edges. The remaining two endpoint terms are nonnegative.
lemma lower (hn : 2*r ≤ n) (hp : ∀ i < r, 0 < v n x i)
    (hz : v n x r = 0) (k : ℕ) (hk : k < r) :
    2 * k * Real.sqrt (((r : ℝ) - k) * (n - (r : ℝ) + k)) ≤ ((k : ℝ) + 1) * x := by
  let a := r - 1 - k
  have ha : a + k + 1 = r := by dsimp [a]; omega
  let s := Real.sqrt (((r : ℝ) - k) * (n - (r : ℝ) + k))
  have hnr : 2 * (r : ℝ) ≤ n := by exact_mod_cast hn
  have hkr : (k : ℝ) < r := by exact_mod_cast hk
  have hs : s^2 = ((r : ℝ) - k) * (n - (r : ℝ) + k) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  let b := fun i : ℕ => ((n : ℝ) - 1 - i) * v n x (i+1) / v n x i
  let c := fun i : ℕ => (i : ℝ) * v n x (i-1) / v n x i
  have hb (i : ℕ) (hi : i < r) : 0 ≤ b i := by
    have hv : 0 ≤ v n x (i+1) := by
      rcases lt_or_eq_of_le (show i+1 ≤ r from hi) with h | h
      · exact (hp _ h).le
      · rw [h, hz]
    exact div_nonneg (mul_nonneg (coeff_pos hn hi).le hv) (hp i hi).le
  have hc (i : ℕ) (hi : i < r) : 0 ≤ c i :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp _ (by omega)).le) (hp _ hi).le
  have he (i : ℕ) (hi : i < r) : b i + c i = x := by
    unfold b c
    rw [← add_div, row hn hi, mul_div_cancel_right₀ _ (hp i hi).ne']
  have hedge (i : ℕ) (hia : a ≤ i) (hi : i+1 < r) : 2*s ≤ b i + c (i+1) := by
    have hi' : i < r := by omega
    have hprod : b i * c (i+1) = ((i : ℝ) + 1) * (n - 1 - (i : ℝ)) := by
      unfold b c
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have h₁ := (hp i hi').ne'
      have h₂ := (hp (i+1) hi).ne'
      field_simp
    have hle : s^2 ≤ b i * c (i+1) := by
      rw [hs, hprod]
      have hi₁ : (r : ℝ) ≤ i + 1 + (k : ℝ) := by
        exact_mod_cast (show r ≤ i + 1 + k by omega)
      have hi₂ : (i : ℝ) + 1 < r := by exact_mod_cast hi
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi₁)
        (show 0 ≤ (n : ℝ) - r + k - (i + 1 : ℝ) by linarith)]
    have hsq : (2*s)^2 ≤ (b i + c (i+1))^2 := by
      nlinarith only [hle, sq_nonneg (b i - c (i+1))]
    exact le_of_sq_le_sq hsq (add_nonneg (hb _ hi') (hc _ hi))
  have htel (d : ℕ) (hd : d ≤ k) :
      2 * d * s + b (a+d) ≤ ((d : ℝ) + 1) * x := by
    induction d with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.add_zero, one_mul]
      linarith [he a (by omega), hc a (by omega)]
    | succ d ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith only [ih (by omega), hedge (a+d) (by omega) (by omega), he (a+d+1) (by omega)]
  exact (le_add_of_nonneg_right (hb (a+k) (by omega))).trans (htel k le_rfl)


def edge (t : ℝ) := 2 * Real.sqrt (t * (1 - t))

lemma scaled {m : ℝ} (hm : 0 < m) (y : ℝ) :
    edge (y / m) = 2 * Real.sqrt (y * (m - y)) / m := by
  have h : y / m * (1 - y / m) = y * (m - y) / m^2 := by field_simp
  rw [edge, h, Real.sqrt_div' _ (sq_nonneg m), Real.sqrt_sq hm.le, mul_div_assoc]

lemma scaled_lower {m y : ℝ} (hm : 0 < m) (hy : y ≤ m) (hx : 0 ≤ x) (k : ℕ)
    (h : (k : ℝ) < y →
      2 * k * Real.sqrt ((y - k) * (m - y + k)) ≤ ((k : ℝ) + 1) * x) :
    (1 - 1 / ((k : ℝ) + 1)) * edge (y / m - k / m) ≤ x / m := by
  rw [← sub_div, scaled hm, show m - (y - k) = m - y + k by ring,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hm]
  by_cases hk : (k : ℝ) < y
  · have hp : 0 < (k : ℝ) + 1 := by positivity
    rw [show 1 - 1 / ((k : ℝ) + 1) = k / ((k : ℝ) + 1) by field_simp; ring,
      div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith only [h hk]
  · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_gt hk)) (add_nonneg (sub_nonneg.mpr hy) (Nat.cast_nonneg k))), mul_zero, mul_zero]
    exact hx

lemma edge_cont : Continuous edge := by
  unfold edge
  fun_prop

end
end ClementBlock

open ClementBlock

theorem OMA.solution : type_of% @OMA.S_mo_255146_c2.main := by
  choose! ρ hρ using fun (n r : ℕ) (hr : 1 < r) (hn : 2*r ≤ n) => boundary hr hn
  refine ⟨ρ, ?_, ?_⟩
  · intro n r hr hn
    obtain ⟨hu, hp, hz, hx⟩ := hρ n r hr hn
    exact ⟨hx, eigen hr hn hz, dominates hr hn hp hz, hu, lower hn hp hz⟩
  intro r γ _ hadm hlim
  change Tendsto _ _ (𝓝 (edge γ))
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Nat.cast_pos.mpr hn
  rw [tendsto_order]
  constructor
  · -- First fix k so the loss at the endpoints is small, then let n grow.
    intro t ht
    have hfactor : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1)) * edge γ)
        atTop (𝓝 (edge γ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const (edge γ)
    obtain ⟨k, hk⟩ := (hfactor.eventually_const_lt ht).exists
    have hk0 : Tendsto (fun n : ℕ => (k : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hshift : Tendsto (fun n => (r n : ℝ) / n - (k : ℝ) / n) atTop (𝓝 γ) := by
      simpa only [sub_zero] using hlim.sub hk0
    have ht' := ((edge_cont.continuousAt.tendsto.comp hshift).const_mul
      (1 - 1 / ((k : ℝ) + 1))).eventually_const_lt hk
    filter_upwards [hadm, hpos, ht'] with n hn hn' htn
    obtain ⟨_, hp, hz, hx⟩ := hρ n (r n) hn.1 hn.2
    apply lt_of_lt_of_le htn
    have hy : (r n : ℝ) ≤ n := by exact_mod_cast (show r n ≤ n by omega)
    exact scaled_lower hn' hy hx.le k fun hk' => lower hn.2 hp hz k (by exact_mod_cast hk')
  · intro t ht
    have ht' := (edge_cont.continuousAt.tendsto.comp hlim).eventually_lt_const ht
    filter_upwards [hadm, hpos, ht'] with n hn hn' htn
    apply lt_of_le_of_lt _ htn
    change ρ n (r n) / n ≤ edge ((r n : ℝ) / n)
    rw [scaled hn']
    exact div_le_div_of_nonneg_right (hρ n (r n) hn.1 hn.2).1 hn'.le
