import OMAStatements.S_mo_262980_c2

open Finset MvPolynomial OMA.S_mo_262980_c2

namespace CubeApprox

variable {n : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

noncomputable def lin (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i, a i * vertex x i

def flip (i : Fin n) : Equiv.Perm (Cube n) :=
  Equiv.piCongrRight fun j => if j = i then Equiv.boolNot else Equiv.refl Bool

lemma vertex_flip (x : Cube n) (i j : Fin n) :
    vertex (flip i x) j = if j = i then -vertex x j else vertex x j := by
  by_cases h : j = i
  · subst j
    cases hx : x i <;> simp [flip, vertex, Pi.map, hx]
  · simp [flip, vertex, Pi.map, h]

lemma lin_flip (a : Fin n → ℝ) (x : Cube n) (i : Fin n) :
    lin a (flip i x) = lin a x - 2 * (a i * vertex x i) := by
  unfold lin
  calc
    _ = ∑ j, (a j * vertex x j - if j = i then 2 * (a j * vertex x j) else 0) := by
      apply sum_congr rfl
      intro j _
      rw [vertex_flip]
      split <;> ring
    _ = _ := by rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _)]

lemma pairing (a : Fin n → ℝ) (F : Cube n → ℝ) :
    2 * (∑ x, F x * lin a x) =
      ∑ x, ∑ i, (F x - F (flip i x)) * (a i * vertex x i) := by
  simp only [lin, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Cube n))) (t := (univ : Finset (Fin n)))]
  apply sum_congr rfl
  intro i _
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  have h := Equiv.sum_comp (flip i) (fun x => F x * (a i * vertex x i))
  simp only [vertex_flip, if_true, mul_neg, sum_neg_distrib] at h
  linarith

lemma moment (a : Fin n → ℝ) :
    ∑ x, (lin a x)^2 = (2 : ℝ)^n * ∑ i, (a i)^2 := by
  have h := pairing a (lin a)
  have e (x : Cube n) (i : Fin n) :
      (lin a x - lin a (flip i x)) * (a i * vertex x i) = 2 * (a i)^2 := by
    rw [lin_flip]
    unfold vertex
    split <;> ring
  simp only [e, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  simp only [sq] at h ⊢
  linarith

noncomputable def cap (r : ℝ) (x : ℝ) := max (-r) (min r x)

lemma cap_mono (r : ℝ) : Monotone (cap r) := by
  intro x y h
  exact max_le_max le_rfl (min_le_min le_rfl h)

lemma cap_eq {r x : ℝ} (h : |x| ≤ r) : cap r x = x := by
  rw [cap, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

lemma cap_bound {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |cap r x| ≤ r := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma cap_neg (x : ℝ) : cap 1 (-x) = -cap 1 x := by
  unfold cap
  grind

lemma clip_step (s w : ℝ) :
    (if |s| ≤ 1 then (cap 1 w)^2 else 0) ≤
      (cap 2 s - cap 2 (s - 2 * w)) * cap 1 w := by
  have hc := abs_le.mp (cap_bound (r := 1) (by norm_num) w)
  by_cases hw : 0 ≤ w
  · have hv : 0 ≤ cap 1 w := le_trans (by norm_num [cap]) (cap_mono 1 hw)
    have hl : cap 1 w ≤ w := max_le (by linarith) (min_le_right _ _)
    split
    · rename_i hs
      have hs' := abs_le.mp hs
      rw [cap_eq (show |s| ≤ 2 by linarith), sq]
      apply mul_le_mul_of_nonneg_right _ hv
      have : cap 2 (s - 2 * w) ≤ s - cap 1 w :=
        max_le (by linarith) ((min_le_right _ _).trans (by linarith))
      linarith
    · exact mul_nonneg (sub_nonneg.mpr (cap_mono 2 (by linarith))) hv
  · have hv : cap 1 w ≤ 0 := le_trans (cap_mono 1 (le_of_not_ge hw)) (by norm_num [cap])
    have hl : w ≤ cap 1 w := le_max_of_le_right (le_min (by linarith) le_rfl)
    split
    · rename_i hs
      have hs' := abs_le.mp hs
      rw [cap_eq (show |s| ≤ 2 by linarith), sq]
      apply mul_le_mul_of_nonpos_right _ hv
      have : s - cap 1 w ≤ cap 2 (s - 2 * w) :=
        le_max_of_le_right (le_min (by linarith) (by linarith))
      linarith
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (cap_mono 2 (by linarith))) hv

lemma const_cube (n : ℕ) (r : ℝ) : (∑ _x : Cube n, r) = (2 : ℝ)^n * r := by
  simp [Cube]

/- 对每一条边配对，截断线性形式与截断权重的相关性控制阈值附近的质量。 -/
lemma near_bound (a : Fin n → ℝ) (b t : ℝ) (ht : 0 < t)
    (ha : ∑ i, (cap 1 (a i))^2 = t^2) :
    (∑ x, if |lin a x + b| ≤ 1 then (1 : ℝ) else 0) * t ≤ 4 * 2^n := by
  let c := fun i => cap 1 (a i)
  let F := fun x => cap 2 (lin a x + b)
  have hlow : (∑ x, if |lin a x + b| ≤ 1 then (1 : ℝ) else 0) * t^2 ≤
      2 * ∑ x, F x * lin c x := by
    rw [pairing, sum_mul]
    apply sum_le_sum
    intro x _
    rw [← ha, mul_sum]
    apply sum_le_sum
    intro i _
    have h := clip_step (lin a x + b) (a i * vertex x i)
    have e : cap 1 (a i * vertex x i) = c i * vertex x i := by
      unfold vertex c
      split <;> simp [cap_neg]
    have e' : (c i * vertex x i)^2 = (c i)^2 := by
      unfold vertex
      split <;> simp
    rw [e, e'] at h
    unfold F
    rw [lin_flip, sub_add_eq_add_sub, ite_mul, one_mul, zero_mul]
    exact h
  have hu : (∑ x, t * (F x * lin c x)) ≤ ∑ x, (t^2 + (lin c x)^2) := by
    apply sum_le_sum
    intro x _
    have h : |F x| ≤ 2 := cap_bound (by norm_num) _
    have hs : (F x)^2 ≤ (2 : ℝ)^2 := sq_le_sq.mpr (by simpa using h)
    nlinarith only [sq_nonneg (t * F x - 2 * lin c x),
      mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
  rw [← mul_sum, sum_add_distrib, const_cube, moment, show ∑ i, (c i)^2 = t^2 from ha] at hu
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  linarith only [hu, mul_le_mul_of_nonneg_left hlow ht.le]

lemma tail_bound (a : Fin n → ℝ) (r t : ℝ) (hr : 0 < r) (ht : 1 ≤ t)
    (ha : (∑ i, (a i)^2) * t^2 ≤ r^2) :
    (∑ x, if r < |lin a x| then (1 : ℝ) else 0) * t ≤ 2^n := by
  have h : (∑ x, if r < |lin a x| then (1 : ℝ) else 0) * r^2 ≤ ∑ x, (lin a x)^2 := by
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    split
    · rename_i hx
      rw [one_mul]
      exact sq_le_sq.mpr (by rw [abs_of_pos hr]; exact hx.le)
    · rw [zero_mul]
      exact sq_nonneg _
  rw [moment] at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  have he : (∑ i, (a i)^2) * t ≤ r^2 :=
    (mul_le_mul_of_nonneg_left (show t ≤ t^2 by nlinarith) (by positivity)).trans ha
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 2^n by positivity)]

lemma prod_degree {ι : Type} (S : Finset ι) (f : ι → Poly n)
    (h : ∀ i, (f i).totalDegree ≤ 1) :
    (∏ i ∈ S, f i).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i) ih)

lemma interpolate (z : Fin n → ℤ) (D : ℕ) (g : ℤ → ℝ) :
    ∃ p : Poly n, p.totalDegree ≤ 2 * D ∧
      ∀ (x : Cube n) (k : ℤ), |(k : ℝ)| ≤ D →
        lin (fun i => (z i : ℝ)) x = k → eval (vertex x) p = g k := by
  let S := Icc (-(D : ℤ)) (D : ℤ)
  let L : Poly n := ∑ i, C (z i : ℝ) * X i
  let B : ℤ → ℤ → Poly n := fun j i => C (((j : ℝ) - i)⁻¹) * (L - C (i : ℝ))
  have hL : L.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have hB (j i : ℤ) : (B j i).totalDegree ≤ 1 := by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (max_le hL (by rw [totalDegree_C]; decide))
  refine ⟨∑ j ∈ S, C (g j) * ∏ i ∈ S.erase j, B j i, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro j hj
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (prod_degree _ _ (hB j)).trans
    rw [card_erase_of_mem hj]
    unfold S
    rw [Int.card_Icc]
    omega
  · intro x k hk hx
    have hk' : k ∈ S := by
      apply mem_Icc.mpr
      exact_mod_cast abs_le.mp hk
    have hLx : eval (vertex x) L = k := by
      simpa [L, lin] using hx
    have hBx (j i : ℤ) : eval (vertex x) (B j i) =
        ((j : ℝ) - i)⁻¹ * ((k : ℝ) - i) := by simp [B, hLx]
    rw [map_sum, sum_eq_single_of_mem k hk']
    · rw [map_mul, eval_C, map_prod, prod_eq_one, mul_one]
      intro i hi
      rw [hBx]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hi).1.symm))
    · intro j _ hj
      rw [map_mul, map_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj, hk'⟩), mul_zero]
      simp [hBx]

/- 在指定坐标上逐个分支，每次只增加一次。 -/
lemma branch (H : Finset (Fin n)) (a : Fin n → ℝ) (z : Fin n → ℤ) (D : ℕ)
    (g : ℝ → ℤ → ℝ) :
    ∃ p : Poly n, p.totalDegree ≤ H.card + 2 * D ∧
      ∀ (x : Cube n) (k : ℤ), |(k : ℝ)| ≤ D →
        lin (fun i => (z i : ℝ)) x = k →
        eval (vertex x) p = g (∑ i ∈ H, a i * vertex x i) k := by
  induction H using Finset.induction_on generalizing g with
  | empty => simpa using interpolate z D (g 0)
  | @insert i H hi ih =>
    obtain ⟨p, hp, ep⟩ := ih (fun s => g (a i + s))
    obtain ⟨q, hq, eq⟩ := ih (fun s => g (-a i + s))
    let A : Poly n := C (1/2 : ℝ) * (X i - C (-1 : ℝ))
    have hA : A.totalDegree ≤ 1 := by
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub _ _).trans (by simp)
    refine ⟨A * p + (C 1 - A) * q, ?_, ?_⟩
    · have hA' : (C 1 - A).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (by simp) hA)
      rw [card_insert_of_notMem hi]
      apply (totalDegree_add _ _).trans
      apply max_le
      · exact (totalDegree_mul _ _).trans (by omega)
      · exact (totalDegree_mul _ _).trans (by omega)
    · intro x k hk hx
      rw [map_add, map_mul, map_mul _ (C 1 - A) q, ep x k hk hx, eq x k hk hx, sum_insert hi]
      cases he : x i <;> norm_num [A, vertex, he]

lemma mass (a : Fin n → ℝ) (S : Finset (Fin n)) (h : ∀ i ∈ S, 1 ≤ |a i|) :
    (S.card : ℝ) ≤ ∑ i, (cap 1 (a i))^2 := by
  calc
    _ = ∑ _i ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ S, (cap 1 (a i))^2 := by
      apply sum_le_sum
      intro i hi
      rcases le_abs.mp (h i hi) with hp | hn
      · rw [cap, min_eq_left hp]
        norm_num
      · have he : cap 1 (a i) = -1 :=
          max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [he]
        norm_num
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma scale (a : Fin n → ℝ) (t : ℝ) (ht : 0 < t)
    (h : ⌈t^2⌉₊ < (univ.filter fun i => a i ≠ 0).card) :
    ∃ u : ℝ, 0 < u ∧ (∑ i, (cap 1 (u * a i))^2) = t^2 := by
  let S := univ.filter fun i => a i ≠ 0
  let M := ∑ i, |a i|⁻¹
  have hM : 0 ≤ M := by unfold M; positivity
  let f := fun u : ℝ => ∑ i, (cap 1 (u * a i))^2
  have hf : Continuous f := by unfold f cap; fun_prop
  have hf0 : f 0 = 0 := by norm_num [f, cap]
  have hfm : t^2 ≤ f M := by
    have htS : t^2 ≤ (S.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h.le)
    apply htS.trans
    apply mass (fun i => M * a i)
    intro i hi
    have hi' : 0 < |a i| := abs_pos.mpr (mem_filter.mp hi).2
    have hm : |a i|⁻¹ ≤ M := single_le_sum (f := fun j => |a j|⁻¹)
      (fun _ _ => by positivity) (mem_univ i)
    rw [abs_mul, abs_of_nonneg hM]
    exact (inv_mul_cancel₀ hi'.ne').symm.le.trans (mul_le_mul_of_nonneg_right hm hi'.le)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hM hf.continuousOn
    (show t^2 ∈ Set.Icc (f 0) (f M) from ⟨hf0.trans_le (sq_nonneg _), hfm⟩)
  refine ⟨u, lt_of_le_of_ne hu.1 ?_, he⟩
  intro heq
  subst u
  exact (sq_pos_of_pos ht).ne (hf0.symm.trans he)

lemma lin_sub (a c : Fin n → ℝ) (x : Cube n) :
    lin (fun i => a i - c i) x = lin a x - lin c x := by
  simp only [lin, sub_mul, sum_sub_distrib]

lemma lin_mul (r : ℝ) (a : Fin n → ℝ) (x : Cube n) :
    lin (fun i => r * a i) x = r * lin a x := by
  simp only [lin, mul_sum, mul_assoc]

lemma lin_int (z : Fin n → ℤ) (x : Cube n) :
    ∃ k : ℤ, lin (fun i => (z i : ℝ)) x = k := by
  refine ⟨∑ i, z i * (if x i then 1 else -1), ?_⟩
  simp [lin, vertex, apply_ite]

lemma count_good (a c e : Fin n → ℝ) (b t R ε : ℝ) (ht : 1 ≤ t)
    (hε : 6 ≤ ε * t) (hR : 0 < R)
    (ha : (∑ i, (cap 1 (a i))^2) = t^2)
    (hc : (∑ i, (c i)^2) = t^2)
    (he : (∑ i, (e i)^2) * t^2 ≤ R^2)
    (P : Cube n → Prop) [DecidablePred P]
    (hP : ∀ x, 1 < |lin a x + b| → |lin c x| ≤ t^2 → |lin e x| ≤ R → P x) :
    (1 - ε) * (2 : ℝ)^n ≤ ((univ.filter P).card : ℝ) := by
  have ht' : 0 < t := by linarith
  have h₁ := near_bound a b t ht' ha
  have h₂ := tail_bound c (t^2) t (by positivity) ht (by rw [hc, sq (t^2)])
  have h₃ := tail_bound e R t hR ht he
  have h : (∑ _x : Cube n, (1 : ℝ)) ≤ ∑ x,
      ((if P x then (1 : ℝ) else 0) +
       (if |lin a x + b| ≤ 1 then 1 else 0) +
       (if t^2 < |lin c x| then 1 else 0) +
       (if R < |lin e x| then 1 else 0)) := by
    apply sum_le_sum
    intro x _
    by_cases hp : P x
    · rw [if_pos hp]
      exact le_trans (le_trans (le_add_of_nonneg_right (by split <;> norm_num))
        (le_add_of_nonneg_right (by split <;> norm_num))) (le_add_of_nonneg_right (by split <;> norm_num))
    rw [if_neg hp]
    specialize hP x
    split_ifs <;> first | norm_num; done | exfalso; apply hp; apply hP <;> linarith
  rw [const_cube, mul_one, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_boole P] at h
  apply le_of_mul_le_mul_right _ ht'
  linarith only [mul_le_mul_of_nonneg_right h ht'.le, h₁, h₂, h₃,
    mul_le_mul_of_nonneg_right hε (show (0 : ℝ) ≤ 2^n by positivity)]

lemma sparse (a : Fin n → ℝ) (b ε : ℝ) (hε : 0 < ε) (d : ℕ)
    (h : (univ.filter fun i => a i ≠ 0).card ≤ d) :
    ∃ p : Poly n, p.totalDegree ≤ d ∧
      (1 - ε) * (2 : ℝ)^n ≤ ((univ.filter fun x : Cube n =>
        eval (vertex x) p = threshold a b x).card : ℝ) := by
  let H := univ.filter fun i => a i ≠ 0
  obtain ⟨p, hp, ep⟩ := branch H a (fun _ => 0) 0
    (fun s _ => if 0 ≤ s + b then 1 else 0)
  have hex (x : Cube n) : eval (vertex x) p = threshold a b x := by
    have hh : ∑ i ∈ H, a i * vertex x i = lin a x := by
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      have : a i = 0 := by simpa [H] using hn
      rw [this, zero_mul]
    rw [ep x 0 (by norm_num) (by simp [lin]), hh]
    rfl
  refine ⟨p, by simpa using hp.trans (show H.card + 2 * 0 ≤ d by simpa using h), ?_⟩
  simp only [hex, filter_true, card_univ]
  have hcard : (Fintype.card (Cube n) : ℝ) = 2^n := by simp [Cube]
  rw [hcard]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

lemma threshold_scale (u : ℝ) (hu : 0 < u) (a : Fin n → ℝ) (b : ℝ) :
    threshold (fun i => u * a i) (u * b) = threshold a b := by
  funext x
  change (if 0 ≤ lin (fun i => u * a i) x + u * b then (1 : ℝ) else 0) =
    (if 0 ≤ lin a x + b then 1 else 0)
  simp only [lin_mul, ← mul_add, mul_nonneg_iff_of_pos_left hu]

/- 能量归一化后，超出截断值的部分只涉及至多 t² 个坐标。
截断部分乘以 R 后向下取整，两个二阶矩分别控制插值范围与取整误差。 -/
lemma normalized (a : Fin n → ℝ) (b ε t : ℝ) (ht : 1 ≤ t) (hε : 6 ≤ ε * t)
    (ha : (∑ i, (cap 1 (a i))^2) = t^2) :
    ∃ p : Poly n, p.totalDegree ≤ ⌈t^2⌉₊ + 2 * ⌈(t^2 + 1) * (t * Real.sqrt (n + 1))⌉₊ ∧
      (1 - ε) * (2 : ℝ)^n ≤ ((univ.filter fun x : Cube n =>
        eval (vertex x) p = threshold a b x).card : ℝ) := by
  let c := fun i => cap 1 (a i)
  let H := univ.filter fun i => 1 < |a i|
  let R := t * Real.sqrt (n + 1)
  let D := ⌈(t^2 + 1) * R⌉₊
  let z := fun i => ⌊R * c i⌋
  let Z := fun i => (z i : ℝ)
  let e := fun i => R * c i - Z i
  have ht' : 0 < t := by linarith
  have hR : 0 < R := by unfold R; positivity
  have hH : H.card ≤ ⌈t^2⌉₊ := by
    have hm := mass a H (fun i hi => (mem_filter.mp hi).2.le)
    exact_mod_cast (hm.trans_eq ha).trans (Nat.le_ceil (t^2))
  have he : (∑ i, (e i)^2) * t^2 ≤ R^2 := by
    have hsum : (∑ i, (e i)^2) ≤ n := by
      calc
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          apply sum_le_sum
          intro i _
          have h₀ : 0 ≤ e i := sub_nonneg.mpr (Int.floor_le _)
          have h₁ : e i ≤ 1 := by
            unfold e Z z
            linarith [Int.lt_floor_add_one (R * c i)]
          nlinarith
        _ = _ := by simp
    unfold R
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm (t^2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  obtain ⟨p, hp, ep⟩ := branch H (fun i => a i - c i) z D
    (fun s k => if 0 ≤ (s + b) * R + (k : ℝ) then 1 else 0)
  refine ⟨p, hp.trans (Nat.add_le_add_right hH _), ?_⟩
  apply count_good a c e b t R ε ht hε hR ha ha he
  intro x hx hc he'
  have hdiff : lin e x = R * lin c x - lin Z x := by
    unfold e
    rw [lin_sub, lin_mul]
  obtain ⟨k, hk⟩ := lin_int z x
  change lin Z x = k at hk
  rw [hk] at hdiff
  have hk' : |(k : ℝ)| ≤ D := by
    calc
      _ = |R * lin c x - lin e x| := by rw [hdiff]; ring_nf
      _ ≤ |R * lin c x| + |lin e x| := abs_sub _ _
      _ ≤ R * t^2 + R := by
        rw [abs_mul, abs_of_pos hR]
        exact add_le_add (mul_le_mul_of_nonneg_left hc hR.le) he'
      _ = (t^2 + 1) * R := by ring
      _ ≤ _ := Nat.le_ceil _
  have hpart : (∑ i ∈ H, (a i - c i) * vertex x i) = lin a x - lin c x := by
    rw [← lin_sub]
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hsmall : |a i| ≤ 1 := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi, h⟩)
    rw [show c i = a i from cap_eq hsmall, sub_self, zero_mul]
  rw [ep x k hk' hk, hpart]
  have hh : (lin a x - lin c x + b) * R + (k : ℝ) =
      (lin a x + b) * R - lin e x := by rw [hdiff]; ring
  rw [hh]
  change (if 0 ≤ (lin a x + b) * R - lin e x then (1 : ℝ) else 0) =
    (if 0 ≤ lin a x + b then 1 else 0)
  have he'' := abs_le.mp he'
  rcases lt_abs.mp hx with hpos | hneg
  · rw [if_pos (by linarith [mul_lt_mul_of_pos_right hpos hR]), if_pos (by linarith)]
  · rw [if_neg (by linarith [mul_lt_mul_of_pos_right hneg hR]), if_neg (by linarith)]

end CubeApprox

open CubeApprox

theorem OMA.solution : type_of% @OMA.S_mo_262980_c2.main := by
  intro n a b ε hε
  let t := max 1 (6 / ε)
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 < t := by linarith
  have hεt : 6 ≤ ε * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (le_max_right _ _)
  by_cases hs : (univ.filter fun i => a i ≠ 0).card ≤ ⌈t^2⌉₊
  · exact sparse a b ε hε (degreeBound n ε) (hs.trans (Nat.le_add_right _ _))
  obtain ⟨u, hu, he⟩ := scale a t ht' (lt_of_not_ge hs)
  have h := normalized (fun i => u * a i) (u * b) ε t ht hεt he
  simp only [threshold_scale u hu a b] at h
  exact h
