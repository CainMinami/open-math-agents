import OMAStatements.S_mo_255902_c2

open Matrix MatrixGroups Filter Topology
open scoped commutatorElement

namespace SwinnertonDyer

variable {p : ℕ} [Fact p.Prime]

private abbrev M (R : Type) := Matrix (Fin 2) (Fin 2) R
private abbrev S (R : Type) [CommRing R] := SpecialLinearGroup (Fin 2) R
private noncomputable def red : M ℤ_[p] →+* M (ZMod p) :=
  RingHom.mapMatrix PadicInt.toZMod

/- 在约化前先取交换子，保证提升后的行列式在 ℤ_[p] 中就等于 1。 -/
private lemma initial (hp : 3 < p) (G : Subgroup (GL (Fin 2) ℤ_[p]))
    (hG : (SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod p)).range ≤
      G.map (GeneralLinearGroup.map PadicInt.toZMod)) :
    ∀ A : M (ZMod p), A.det = 1 →
      ∃ g ∈ G.comap SpecialLinearGroup.toGL, red g.val = A := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h3 : (3 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 p).mp h)
  have hs : (2 : ZMod p) ^ 2 ≠ 1 := by
    intro h
    apply h3
    linear_combination h
  let i := SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod p)
  have hi : ⁅i.range, i.range⁆ = i.range := by
    have h := congrArg (Subgroup.map i) (Matrix.SL2.commutator_eq_top h2 hs)
    rwa [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map] at h
  have hle : i.range ≤ (⁅G, G⁆ : Subgroup _).map (GeneralLinearGroup.map PadicInt.toZMod) :=
    hi.ge.trans (Subgroup.commutator_le_map_commutator hG hG)
  have hd : ⁅G, G⁆ ≤ (GeneralLinearGroup.det (n := Fin 2) (R := ℤ_[p])).ker := by
    refine Subgroup.commutator_le.mpr fun x _ y _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def]
    rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  intro A hA
  obtain ⟨g, hg, he⟩ := hle (show i ⟨A, hA⟩ ∈ i.range from ⟨_, rfl⟩)
  have hg1 : GeneralLinearGroup.det g = 1 := hd hg
  let s : S ℤ_[p] := ⟨g.val, congrArg Units.val hg1⟩
  have eq : SpecialLinearGroup.toGL s = g := Units.ext rfl
  exact ⟨s, show SpecialLinearGroup.toGL s ∈ G by
    rw [eq]
    exact G.commutator_le_self hg, congrArg Units.val he⟩

private lemma red_apply (A : M ℤ_[p]) (i j : Fin 2) :
    red A i j = PadicInt.toZMod (A i j) := rfl

private lemma red_smul (t : ℤ_[p]) (A : M ℤ_[p]) :
    red (t • A) = PadicInt.toZMod t • red A := by
  ext i j
  simp only [red_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

private lemma factor {A : M ℤ_[p]} (h : red A = 0) :
    ∃ B : M ℤ_[p], A = (p : ℤ_[p]) • B := by
  have he : ∀ i j, (p : ℤ_[p]) ∣ A i j := by
    intro i j
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, ← red_apply, h]
    rfl
  choose B hB using he
  exact ⟨Matrix.of B, Matrix.ext hB⟩

/- 若 D² 含因子 tp，则展开 (1+D)^p 时，中间项由二项式系数再提供
一个 p，末项则由 D⁴ 提供两个 tp。这也覆盖 t = 1 的首次提升。 -/
private lemma tail (hp : 3 < p) (t : ℤ_[p]) (D W : M ℤ_[p])
    (hD : D ^ 2 = (t * p) • W) (k : ℕ) (hk : 2 ≤ k) (hkp : k ≤ p) :
    ∃ Z : M ℤ_[p], (p.choose k : ℤ_[p]) • D ^ k = (t * p * p) • Z := by
  rcases hkp.eq_or_lt with heq | hlt
  · subst k
    refine ⟨t • ((W * W) * D ^ (p - 4)), ?_⟩
    have he : D ^ p = (D ^ 2 * D ^ 2) * D ^ (p - 4) := by
      rw [← pow_add, ← pow_add, show 2 + 2 + (p - 4) = p by omega]
    rw [Nat.choose_self, Nat.cast_one, one_smul, he, hD,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        smul_smul, smul_smul]
    congr 1
    ring
  · obtain ⟨m, hm⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega : k ≠ 0) hlt
    refine ⟨(m : ℤ_[p]) • (W * D ^ (k - 2)), ?_⟩
    have he : D ^ k = D ^ 2 * D ^ (k - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hm, Nat.cast_mul, he, hD, Matrix.smul_mul, smul_smul, smul_smul]
    congr 1
    ring

private lemma power_step (hp : 3 < p) (t : ℤ_[p]) (Y : M ℤ_[p])
    (hy : red Y ^ 2 = 0) :
    ∃ V : M ℤ_[p], (1 + t • Y) ^ p = 1 + (t * p) • V ∧ red V = red Y := by
  let D := t • Y
  obtain ⟨B, hb⟩ := factor (A := Y ^ 2) (by rw [map_pow, hy])
  have hD : D ^ 2 = (t * p) • (t • B) := by
    unfold D
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, ← sq, hb, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  let f (k : ℕ) := (p.choose k : ℤ_[p]) • D ^ k
  have hsum : (1 + D) ^ p = ∑ k ∈ Finset.range (p + 1), f k := by
    rw [add_comm, (Commute.one_right D).add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f, one_pow, mul_one, Nat.cast_smul_eq_nsmul ℤ_[p], nsmul_eq_mul,
      Nat.cast_comm]
  have ht : ∃ Z : M ℤ_[p], (∑ i ∈ Finset.range (p - 1), f (2 + i)) =
      (t * p * p) • Z := by
    refine Finset.sum_induction _ (fun A => ∃ Z, A = (t * p * p) • Z) ?_ ?_ ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, (smul_add _ _ _).symm⟩
    · exact ⟨0, (smul_zero _).symm⟩
    · intro i hi
      have := Finset.mem_range.mp hi
      exact tail hp t D (t • B) hD (2 + i) (by omega) (by omega)
  obtain ⟨Z, hz⟩ := ht
  refine ⟨Y + (p : ℤ_[p]) • Z, ?_, ?_⟩
  · change (1 + D) ^ p = _
    rw [hsum, show p + 1 = 2 + (p - 1) by omega, Finset.sum_range_add, hz,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [f, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
      one_smul, pow_zero, pow_one, D, smul_add, smul_smul, mul_comm (p : ℤ_[p]) t,
      add_assoc]
  · simp [red_smul]

private lemma val_mul (g k : S ℤ_[p]) : (g * k).val = g.val * k.val := rfl

private lemma val_pow (g : S ℤ_[p]) (n : ℕ) : (g ^ n).val = g.val ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, val_mul, ih, pow_succ]

/-- 第 n 阶可实现的修正方向，记录除去 p^n 后的首项。 -/
private def Direction (H : Subgroup (S ℤ_[p])) (n : ℕ) (X : M (ZMod p)) : Prop :=
  ∃ g ∈ H, ∃ Y : M ℤ_[p], g.val = 1 + (p : ℤ_[p]) ^ n • Y ∧ red Y = X

private lemma square_zero_dir (hp : 3 < p) (H : Subgroup (S ℤ_[p]))
    (hH : ∀ A : M (ZMod p), A.det = 1 → ∃ g ∈ H, red g.val = A)
    (X : M (ZMod p)) (hs : X ^ 2 = 0) (hd : (1 + X).det = 1) (n : ℕ) :
    Direction H n X := by
  induction n with
  | zero =>
    obtain ⟨g, hg, he⟩ := hH (1 + X) hd
    exact ⟨g, hg, g.val - 1, by simp, by rw [map_sub, he, map_one, add_sub_cancel_left]⟩
  | succ n ih =>
    obtain ⟨g, hg, Y, he, hy⟩ := ih
    obtain ⟨V, hv, hred⟩ := power_step hp ((p : ℤ_[p]) ^ n) Y (by rw [hy, hs])
    exact ⟨g ^ p, H.pow_mem hg p, V, by rw [val_pow, he, hv, pow_succ],
      hred.trans hy⟩

private lemma add_dir {H : Subgroup (S ℤ_[p])} {n : ℕ} (hn : n ≠ 0)
    {X Y : M (ZMod p)} (hx : Direction H n X) (hy : Direction H n Y) :
    Direction H n (X + Y) := by
  obtain ⟨g, hg, A, ha, rfl⟩ := hx
  obtain ⟨k, hk, B, hb, rfl⟩ := hy
  refine ⟨g * k, H.mul_mem hg hk, A + B + (p : ℤ_[p]) ^ n • (A * B), ?_, ?_⟩
  · rw [val_mul, ha, hb, add_mul, one_mul, mul_add, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_add]
    abel
  · simp [red_smul, zero_pow hn]

/- 任意迹零矩阵是三个平方为零矩阵之和。 -/
private lemma trace_dir (hp : 3 < p) (H : Subgroup (S ℤ_[p]))
    (hH : ∀ A : M (ZMod p), A.det = 1 → ∃ g ∈ H, red g.val = A)
    (n : ℕ) (hn : n ≠ 0) (X : M (ZMod p)) (ht : X 0 0 + X 1 1 = 0) :
    Direction H n X := by
  let a := X 0 0
  let b := X 0 1 - a
  let c := X 1 0 + a
  have he : X = !![a, a; -a, -a] + !![0, b; 0, 0] + !![0, 0; c, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c]
    linear_combination ht
  rw [he]
  refine add_dir hn (add_dir hn ?_ ?_) ?_
  all_goals
    apply square_zero_dir hp H hH
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two] <;> ring

private lemma first_order (n : ℕ) (hn : n ≠ 0) (Y : M ℤ_[p])
    (hd : (1 + (p : ℤ_[p]) ^ n • Y).det = 1) :
    red Y 0 0 + red Y 1 1 = 0 := by
  let t := (p : ℤ_[p]) ^ n
  have ht : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have he : (1 + t • Y).det = 1 + t * (Y 0 0 + Y 1 1 + t * Y.det) := by
    simp [Matrix.det_fin_two]
    ring
  have hz : Y 0 0 + Y 1 1 + t * Y.det = 0 := by
    exact (mul_eq_zero.mp (show t * (Y 0 0 + Y 1 1 + t * Y.det) = 0 from
      add_left_cancel (show 1 + t * (Y 0 0 + Y 1 1 + t * Y.det) = 1 + 0 by
        rw [← he, hd, add_zero]))).resolve_left ht
  simpa [red_apply, t, zero_pow hn] using congrArg PadicInt.toZMod hz

/- 以 A g⁻¹ 的首项选取 k，再用 kg 将近似精度提高一阶。 -/
private lemma approximate (hp : 3 < p) (H : Subgroup (S ℤ_[p]))
    (hH : ∀ B : M (ZMod p), B.det = 1 → ∃ g ∈ H, red g.val = B)
    (A : S ℤ_[p]) (n : ℕ) :
    ∃ g ∈ H, ∃ Y : M ℤ_[p], A.val - g.val = (p : ℤ_[p]) ^ n • Y := by
  induction n with
  | zero => exact ⟨1, H.one_mem, A.val - (1 : S ℤ_[p]).val, by simp⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have hd : (red A.val).det = 1 := by
        unfold red
        rw [← RingHom.map_det, A.prop, map_one]
      obtain ⟨g, hg, he⟩ := hH _ hd
      obtain ⟨Y, hy⟩ := factor (A := A.val - g.val) (by rw [map_sub, he, sub_self])
      exact ⟨g, hg, Y, by rw [pow_one, hy]⟩
    obtain ⟨g, hg, E, he⟩ := ih
    let Y := E * (g⁻¹).val
    have hu : (A * g⁻¹).val = 1 + (p : ℤ_[p]) ^ n • Y := by
      have hgg : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
      rw [val_mul, ← sub_eq_iff_eq_add', ← hgg, ← sub_mul, he,
        Matrix.smul_mul]
    have hd := (A * g⁻¹).prop
    rw [hu] at hd
    obtain ⟨k, hk, V, hv, hv'⟩ := trace_dir hp H hH n hn _ (first_order n hn Y hd)
    obtain ⟨Z, hz⟩ := factor (A := Y - V) (by rw [map_sub, hv', sub_self])
    refine ⟨k * g, H.mul_mem hk hg, Z * g.val, ?_⟩
    calc
      _ = ((A * g⁻¹).val - k.val) * g.val := by
        rw [sub_mul, ← val_mul, ← val_mul,
          inv_mul_cancel_right]
      _ = _ := by
        rw [hu, hv, add_sub_add_left_eq_sub, ← smul_sub, hz, Matrix.smul_mul,
          Matrix.smul_mul, smul_smul, pow_succ]

private lemma limit (A : S ℤ_[p]) (g : ℕ → S ℤ_[p]) (Y : ℕ → M ℤ_[p])
    (he : ∀ n, A.val - (g n).val = (p : ℤ_[p]) ^ n • Y n) :
    Tendsto g atTop (𝓝 A) := by
  have hlt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt
  apply SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => norm_nonneg _) ?_
  intro n
  change ‖(g n).val i j - A.val i j‖ ≤ ‖(p : ℤ_[p])‖ ^ n
  rw [norm_sub_rev, ← Matrix.sub_apply, he, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

end SwinnertonDyer

open SwinnertonDyer in
theorem OMA.solution : type_of% @OMA.S_mo_255902_c2.main := by
  intro p inst hp G hclosed hG
  rintro _ ⟨A, rfl⟩
  choose g hg Y he using approximate hp _ (initial hp G hG) A
  have ht := SpecialLinearGroup.continuous_toGL.continuousAt.tendsto.comp (limit A g Y he)
  exact hclosed.mem_of_tendsto ht (Eventually.of_forall hg)
