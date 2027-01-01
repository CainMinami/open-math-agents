import OMAStatements.S_mo_364174_c2

open OMA.S_mo_364174_c2 Filter Topology

namespace Grid364174

variable {n k m : ℕ}

lemma raw_pos (hm : 0 < m) (a : Fin n → Fin (m+1)) (j : Fin n) :
    0 < raw a j := by
  change 0 < ((a j).val + 1 : ℝ) / m
  positivity

lemma nz [NeZero n] (hm : 0 < m) (a : Fin n → Fin (m+1)) : raw a ≠ 0 := by
  intro h
  have hp := raw_pos hm a 0
  rw [h] at hp
  exact lt_irrefl (0 : ℝ) hp

lemma valid [NeZero n] (hm : 0 < m) (a : Fin n → Fin (m+1)) :
    ‖point a‖ = 1 ∧ ∀ j, 0 < point a j := by
  have h := norm_pos_iff.mpr (nz hm a)
  constructor
  · rw [point, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  · intro j
    exact mul_pos (inv_pos.mpr h) (raw_pos hm a j)

lemma approx [NeZero n] (hm : 0 < m) (x : E n) (hx : ‖x‖ = 1)
    (hp : ∀ j, 0 < x j) :
    ∃ a : Fin n → Fin (m+1), dist x (point a) ≤ 2 * Real.sqrt n / m := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have hf (j : Fin n) := Nat.floor_le (mul_nonneg h.le (hp j).le)
  let a : Fin n → Fin (m+1) := fun j => ⟨⌊(m : ℝ) * x j⌋₊, by
    apply Nat.lt_succ_of_le
    have hj : x j ≤ 1 := (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x j).trans hx.le)
    have hb := (hf j).trans (mul_le_of_le_one_right h.le hj)
    exact_mod_cast hb⟩
  refine ⟨a, ?_⟩
  have hd : dist x (raw a) ≤ Real.sqrt n / m := by
    rw [EuclideanSpace.dist_eq]
    calc
      _ ≤ Real.sqrt (∑ _j : Fin n, (1 / (m : ℝ))^2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro j _
        apply pow_le_pow_left₀ dist_nonneg
        rw [dist_comm, Real.dist_eq]
        change |((⌊(m : ℝ) * x j⌋₊ : ℝ) + 1) / m - x j| ≤ _
        have hl : x j < ((⌊(m : ℝ) * x j⌋₊ : ℝ) + 1) / m := by
          rw [lt_div_iff₀ h, mul_comm]
          exact Nat.lt_floor_add_one _
        rw [abs_of_pos (sub_pos.mpr hl), sub_le_iff_le_add, div_le_iff₀ h, add_mul,
          div_mul_cancel₀ _ h.ne', mul_comm (x j)]
        linarith [hf j]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring
  have he : raw a = ‖raw a‖ • point a := by
    rw [point, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nz hm a)), one_smul]
  have hr : dist (raw a) (point a) ≤ dist x (raw a) := by
    rw [dist_eq_norm, show raw a - point a = (‖raw a‖ - 1) • point a by
      rw [sub_smul, one_smul, ← he], norm_smul, (valid hm a).1, mul_one,
      Real.norm_eq_abs, dist_comm, dist_eq_norm]
    simpa only [hx] using abs_norm_sub_norm_le (raw a) x
  exact (dist_triangle x (raw a) (point a)).trans (by rw [mul_div_assoc, two_mul]; exact add_le_add hd (hr.trans hd))

lemma member [NeZero n] (hm : 0 < m) : term n k m ∈ values n k := by
  unfold term
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a : Fin (k+3) → Fin n → Fin (m+1) => sep (fun i => point (a i)))
  exact ⟨_, fun i => valid hm (a i), ha⟩

lemma compareInf {ι : Type} {s : Finset ι} (hs : s.Nonempty)
    (f g : ι → ℝ) (r t : ℝ) (h : ∀ i, f i ≤ r + g i + r)
    (ht : s.inf' hs g ≤ t) : s.inf' hs f ≤ t + 2*r := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hs g
  rw [he] at ht
  exact (Finset.inf'_le f hi).trans (by linarith [h i])

lemma compareSep (p q : Fin (k+3) → E n) (r t : ℝ)
    (ha : ∀ i, dist (p i) (q i) ≤ r) (ht : sep q ≤ t) :
    sep p ≤ t + 2*r := by
  unfold sep at ht ⊢
  have hs : (Finset.univ : Finset (Fin (k+3))).offDiag.Nonempty :=
    ⟨(0,1), by simp [Finset.mem_offDiag]⟩
  let f := fun z : Fin (k+3) × Fin (k+3) => dist (p z.1) (p z.2)
  let g := fun z : Fin (k+3) × Fin (k+3) => dist (q z.1) (q z.2)
  suffices h : ∀ z, f z ≤ r + g z + r from compareInf hs f g r t h ht
  rintro ⟨i,j⟩
  have hj := ha j
  rw [dist_comm] at hj
  exact (dist_triangle4 (p i) (q i) (q j) (p j)).trans
    (add_le_add (add_le_add (ha i) le_rfl) hj)

lemma below (a : Fin (k+3) → Fin n → Fin (m+1)) :
    sep (fun i => point (a i)) ≤ term n k m := by
  unfold term
  exact Finset.le_sup' (fun b : Fin (k+3) → Fin n → Fin (m+1) => sep (fun i => point (b i))) (Finset.mem_univ a)

lemma bound [NeZero n] (hm : 0 < m) :
    term n k m + 4 * Real.sqrt n / m ∈ upperBounds (values n k) := by
  rintro _ ⟨p, hp, rfl⟩
  choose a ha using fun i => approx hm (p i) (hp i).1 (hp i).2
  have hh := compareSep p (fun i => point (a i)) _ _ ha (below a)
  rw [← mul_div_assoc, ← mul_assoc, show (2:ℝ)*2 = 4 by norm_num] at hh
  exact hh

end Grid364174
open Grid364174

theorem OMA.solution : type_of% @OMA.S_mo_364174_c2.main := by
  intro n k
  have hn : (values (n+3) k).Nonempty := ⟨_, member (m := 1) Nat.zero_lt_one⟩
  have hb : BddAbove (values (n+3) k) := ⟨_, bound (m := 1) Nat.zero_lt_one⟩
  let x := sSup (values (n+3) k)
  have hx : IsLUB (values (n+3) k) x := isLUB_csSup hn hb
  have he (m : ℕ) (hm : 0 < m) : term (n+3) k m ≤ x ∧
      x ≤ term (n+3) k m + 4 * Real.sqrt (n+3) / m := by
    refine ⟨hx.1 (member hm), hx.2 ?_⟩
    simpa using (bound (n := n+3) (k := k) hm)
  refine ⟨x, hx, ?_, he⟩
  have hl : Tendsto (fun m : ℕ => x - 4 * Real.sqrt (n+3) / m) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (4 * Real.sqrt (n+3)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun m hm => sub_le_iff_le_add.mpr (he m hm).2)
    ((eventually_gt_atTop 0).mono fun m hm => (he m hm).1)

