import OMAStatements.S_mo_463895_c2

open OMA.S_mo_463895_c2 Filter Asymptotics

namespace RelationSearch

variable {d : ℕ} {S : Finset (MatGroup d)} {w : List (MatGroup d)} {L : ℕ}

theorem words_mem : w ∈ words S L ↔ w.length ≤ L ∧ ∀ a ∈ w, a ∈ S := by
  induction L generalizing w with
  | zero => cases w <;> simp [words]
  | succ L ih =>
    cases w with
    | nil => simp [words]
    | cons a u =>
      simp [words, ih, and_comm, and_left_comm, and_assoc]

theorem words_bound (hs : S.card + 1 ≤ 1024) (n : ℕ) : (words S n).card ≤ 1024 ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, pow_succ]
    apply le_trans (Finset.card_insert_le _ _)
    apply le_trans (Nat.add_le_add_right Finset.card_image_le 1)
    rw [Finset.card_product]
    have h := Nat.mul_le_mul hs ih
    have hp : 0 < (words S n).card := Finset.card_pos.mpr ⟨[], words_mem.mpr (by simp)⟩
    rw [Nat.add_mul, one_mul] at h
    rw [Nat.mul_comm (1024 ^ n)]
    omega

theorem count_orbits (S : Finset (MatGroup d)) (L : ℕ) :
    (relations S L).card ≤ m S L * (2 * (L + 1)) := by
  classical
  let C := (relations S L).image orbit
  have hs : relations S L ⊆ C.biUnion id := by
    intro w hw
    refine Finset.mem_biUnion.mpr ⟨orbit w, Finset.mem_image_of_mem _ hw, ?_⟩
    show w ∈ orbit w
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, ?_, ?_⟩) <;> simp
  calc
    _ ≤ (C.biUnion id).card := Finset.card_le_card hs
    _ ≤ ∑ c ∈ C, (id c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, 2 * (L + 1) := by
      refine Finset.sum_le_sum ?_
      intro c hc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
      have hlen := (words_mem.mp (Finset.mem_filter.mp hv).1).1
      change (orbit v).card ≤ _
      unfold orbit
      apply le_trans (Finset.card_union_le _ _)
      apply le_trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      rw [Finset.card_range]
      omega
    _ = _ := by simp [C, m]

theorem possible (S : Finset (MatGroup d)) {ρ : ℝ} (hr : ρ ≤ 1) (L : ℕ) :
    ∃ out, valid S ρ L out := by
  classical
  have hf : ⌊ρ * m S L⌋₊ ≤ m S L :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hr)
  obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq (s := (relations S L).image orbit) hf
  have ex : ∀ c ∈ t, ∃ v ∈ relations S L, orbit v = c :=
    fun _ hc => Finset.mem_image.mp (ht hc)
  choose! f hmem heq using ex
  refine ⟨t.toList.map f, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
    exact hmem c (Finset.mem_toList.mp hc)
  · rw [List.map_map]
    apply List.Nodup.map_on _ t.nodup_toList
    intro a ha b hb hab
    simpa only [Function.comp_apply, heq a (Finset.mem_toList.mp ha),
      heq b (Finset.mem_toList.mp hb)] using hab
  · simpa using he

noncomputable def E (j : ℤ) : MatGroup 1 :=
  Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) (by norm_num) ^ j)

theorem E_inj : Function.Injective E := by
  intro i j h
  have hc := congrArg (fun u : MatGroup 1 => (u.val 0 0)) h
  simp only [E, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val, Units.val_mk0] at hc
  exact (zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective hc

theorem E_zero : E 0 = 1 := by simp [E]
theorem E_neg (i : ℤ) : E (-i) = (E i)⁻¹ := by simp [E, zpow_neg]
theorem E_step (i j : ℤ) : (E i)⁻¹ * E j = E (j - i) := by
  rw [← E_neg, sub_eq_neg_add]
  simp [E, zpow_add]

noncomputable def gens : Finset (MatGroup 1) :=
  ((Finset.Icc (-256 : ℤ) 256).erase 0).image E

theorem gens_size : gens.card = 512 := by
  rw [gens, Finset.card_image_of_injective _ E_inj,
      Finset.card_erase_of_mem (by norm_num : (0 : ℤ) ∈ Finset.Icc (-256) 256), Int.card_Icc]
  rfl

theorem gens_inv : ∀ a ∈ gens, a⁻¹ ∈ gens := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  refine Finset.mem_image.mpr ⟨-i, ?_, E_neg _⟩
  simp only [Finset.mem_erase, Finset.mem_Icc] at hi ⊢
  omega


/- 在指数直线上去程取偶数，回程取奇数。每一段宽度为 128 的区间中，
   每种奇偶性恰有 64 个选项。固定起点后其余 2n+1 个选择相互独立。 -/

abbrev Code (n : ℕ) := Fin (2*n+1) → Fin 64
variable {n : ℕ}

def digit (x : Code n) (i : ℕ) : ℕ :=
  if hi : 0 < i ∧ i < 2*n+2 then (x ⟨i-1, by omega⟩).val else 0

theorem digit_bound (x : Code n) (i : ℕ) : digit x i < 64 := by
  unfold digit
  split
  · exact Fin.isLt _
  · decide

def height (x : Code n) (i : ℕ) : ℤ :=
  if i ≤ n then 128 * (i : ℤ) + 2 * digit x i
  else if i < 2*n+2 then 128 * (2*(n : ℤ) + 1 - i) + 2 * digit x i + 1
  else 0

theorem start (x : Code n) : height x 0 = 0 := by simp [height, digit]
theorem finish (x : Code n) : height x (2*n+2) = 0 := by
  simp [height, show ¬2*n+2 ≤ n by omega]

theorem simple (x : Code n) {i j : ℕ} (hi : i < 2*n+2) (hj : j < 2*n+2)
    (he : height x i = height x j) : i = j := by
  have hi' := digit_bound x i
  have hj' := digit_bound x j
  simp only [height, if_pos hi, if_pos hj] at he
  split_ifs at he <;> omega

theorem step_bound (x : Code n) {i : ℕ} (hi : i < 2*n+2) :
    height x (i+1) - height x i ∈ (Finset.Icc (-256 : ℤ) 256).erase 0 := by
  simp only [Finset.mem_erase, Finset.mem_Icc]
  have hi' := digit_bound x i
  have hj' := digit_bound x (i+1)
  unfold height
  split_ifs <;> omega

noncomputable def pathWord (x : Code n) : List (MatGroup 1) :=
  List.ofFn (fun i : Fin (2*n+2) => E (height x (i.val+1) - height x i.val))

theorem path_length (x : Code n) : (pathWord x).length = 2*n+2 := by
  simp [pathWord]

theorem path_letter (x : Code n) (i : ℕ) (hi : i < (pathWord x).length) :
    (pathWord x)[i] = E (height x (i+1) - height x i) := by
  simp only [pathWord, List.getElem_ofFn]

theorem rel_mem : w ∈ relations S L ↔ w ∈ words S L ∧ primitive w := by
  classical
  exact Finset.mem_filter

theorem step_mem {z : ℤ} (h : z ∈ (Finset.Icc (-256 : ℤ) 256).erase 0) :
    E z ∈ gens := Finset.mem_image_of_mem E h

theorem path_relation (x : Code n) (hL : 2*n+2 ≤ L) : pathWord x ∈ relations gens L := by
  rw [rel_mem, words_mem]
  refine ⟨⟨(path_length x).le.trans hL, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [path_letter]
    exact step_mem (step_bound x (by rwa [path_length] at hi))
  · refine ⟨by rw [path_length]; omega, fun i => E (height x i), ?_, ?_, ?_, ?_⟩
    · simp only [start, E_zero]
    · simp only [path_length, finish, E_zero]
    · rw [path_length]
      intro i hi j hj he
      exact simple x hi hj (E_inj he)
    · intro i hi
      rw [path_letter, E_step]

theorem path_inj (n : ℕ) : Function.Injective (@pathWord n) := by
  intro x y h
  have hv : ∀ i, i ≤ 2*n+2 → height x i = height y i := by
    intro i
    induction i with
    | zero => simp [start]
    | succ i ih =>
      intro hi
      have ha := List.getElem_of_eq h (i := i) (by rw [path_length]; omega)
      rw [path_letter, path_letter] at ha
      have hb := E_inj ha
      have hc := ih (by omega)
      omega
  funext i
  have he := hv (i.val+1) (by omega)
  have h1 : i.val+1 < 2*n+2 := by omega
  have hd : digit x (i.val+1) = digit y (i.val+1) := by
    simp only [height, if_pos h1] at he
    split_ifs at he <;> omega
  apply Fin.ext
  simpa [digit, h1] using hd

theorem many (n : ℕ) (hL : 2*n+2 ≤ L) : 64 ^ (2*n+1) ≤ (relations gens L).card := by
  let f : Code n → ↥(relations gens L) := fun x => ⟨pathWord x, path_relation x hL⟩
  have hf : Function.Injective f := fun _ _ he => path_inj n (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hc
  simpa only [Code, Fintype.card_fun, Fintype.card_fin] using hc

theorem many_classes (n : ℕ) : 2048 ^ n ≤ m gens (2*n+2) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * (2*n+2+1) by omega)
  calc
    _ ≤ 2048 ^ n * (2 ^ n * 64) := Nat.mul_le_mul_left _ (by
      have := Nat.lt_two_pow_self (n := n)
      omega)
    _ = 64 ^ (2*n+1) := by rw [← mul_assoc, ← mul_pow, pow_succ, pow_mul]; rfl
    _ ≤ _ := (many n le_rfl).trans (count_orbits gens (2*n+2))

/- 任何不重复的输出都只有少数短字，故即使允许挑选最短的代表元，
   仍需要写出足够多的字母。 -/

theorem short_count (n : ℕ) (out : List (List (MatGroup d))) :
    n * out.length ≤ n * (out.filter (fun v => decide (v.length ≤ n))).length + letters out := by
  induction out with
  | nil => simp [letters]
  | cons v vs ih =>
    by_cases hv : v.length ≤ n
    · simp [List.filter, hv, letters, Nat.mul_succ] at ih ⊢
      omega
    · simp [List.filter, hv, letters, Nat.mul_succ] at ih ⊢
      omega

theorem letters_bound {ρ : ℝ} {out : List (List (MatGroup 1))} (h : valid gens ρ L out)
    (n : ℕ) : n * ⌊ρ * m gens L⌋₊ ≤ n * 1024 ^ n + letters out := by
  let small := out.filter (fun v => decide (v.length ≤ n))
  have hsub : small.toFinset ⊆ words gens n := by
    intro v hv
    obtain ⟨ha, hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
    exact words_mem.mpr ⟨of_decide_eq_true hb, (words_mem.mp (rel_mem.mp (h.1 v ha)).1).2⟩
  have hnd : small.Nodup := (List.Nodup.of_map orbit h.2.1).filter _
  have hsmall : small.length ≤ 1024 ^ n := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_card hsub).trans (words_bound (by rw [gens_size]; decide) n)
  rw [← h.2.2]
  exact (short_count n out).trans (Nat.add_le_add_right (Nat.mul_le_mul_left n hsmall) _)

theorem scale (n : ℕ) : ((n : ℝ) + 1) * 1024 ^ n ≤ (m gens (2*n+2) : ℝ) := by
  have h : (n+1) * 1024 ^ n ≤ m gens (2*n+2) := by
    calc
      _ ≤ 2 ^ n * 1024 ^ n := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n))
      _ = 2048 ^ n := by rw [← mul_pow]; rfl
      _ ≤ _ := many_classes n
  exact_mod_cast h

theorem bench_bound (hn : 1024 ≤ n) :
    benchmark gens (2*n+2) ≤ 5 * (n : ℝ) * m gens (2*n+2) := by
  have hr : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := scale n
  unfold benchmark
  rw [gens_size]
  generalize m gens (2*n+2) = M at hs ⊢
  have hsq : Real.sqrt (((512 - 1 : ℕ) : ℝ) ^ (2*n+2)) ≤ (M : ℝ) := by
    rw [show 2*n+2 = (n+1)*2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
    calc
      _ ≤ (1024 : ℝ) ^ (n+1) := by gcongr; norm_num
      _ = 1024 * (1024 : ℝ) ^ n := pow_succ' _ _
      _ ≤ ((n : ℝ)+1) * 1024 ^ n := by gcongr; linarith
      _ ≤ _ := hs
  push_cast at hsq ⊢
  linarith [mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith) (Nat.cast_nonneg (α := ℝ) M)]

theorem output_cost {ρ : ℝ} {M t : ℕ} (hr : 0 < ρ) (hn : 1024 ≤ n) (hρ : 4 ≤ ρ * n)
    (hm : ((n : ℝ)+1) * 1024 ^ n ≤ (M : ℝ))
    (hout : n * ⌊ρ * M⌋₊ ≤ n * 1024 ^ n + t) :
    ρ / 10 * (5 * (n : ℝ) * M) < t := by
  have h4 : 4 * (1024 : ℝ) ^ n ≤ ρ * M := by
    calc
      _ ≤ (ρ * (n+1 : ℝ)) * 1024 ^ n := by gcongr; linarith
      _ = ρ * (((n : ℝ)+1) * 1024 ^ n) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hr.le
  have h1 : (1 : ℝ) ≤ 1024 ^ n := one_le_pow₀ (by norm_num)
  have hfloor : ρ * M / 2 + 1024 ^ n < (⌊ρ * M⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (ρ * M)]
  have hlen : (n : ℝ) * ⌊ρ * M⌋₊ ≤ n * (1024 : ℝ) ^ n + t := by exact_mod_cast hout
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith [mul_lt_mul_of_pos_left hfloor hn']

theorem obstruction {ρ : ℝ} (hr : 0 < ρ) (T : ℕ → ℕ)
    (hT : ∀ᶠ L in atTop, ∃ out, valid gens ρ L out ∧ letters out ≤ T L) :
    ¬ IsLittleO atTop (fun L => (T L : ℝ)) (benchmark gens) := by
  intro h
  have hc : 0 < ρ / 10 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.and (h.bound hc))
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ρ)
  let j := N + k + 1024
  have hj : 1024 ≤ j := by unfold j; omega
  have hjρ : 4 ≤ ρ * j := by
    have hjk : (k : ℝ) ≤ j := by exact_mod_cast (show k ≤ j by unfold j; omega)
    rw [mul_comm]
    exact ((div_lt_iff₀ hr).mp (hk.trans_le hjk)).le
  obtain ⟨⟨out, hv, ht⟩, hu⟩ := hN (2*j+2) (by unfold j; omega)
  have hlow := output_cost hr hj hjρ (scale j) (letters_bound hv j)
  have hp (i : ℕ) : 0 ≤ benchmark gens i :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  simp only [Real.norm_of_nonneg (hp _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hu
  exact (not_lt_of_ge ((Nat.cast_le.mpr ht).trans
    (hu.trans (mul_le_mul_of_nonneg_left (bench_bound hj) hc.le)))) hlow

end RelationSearch

open RelationSearch

theorem OMA.solution : type_of% @OMA.S_mo_463895_c2.main := by
  refine ⟨1, gens, by decide, by rw [gens_size]; decide, gens_inv, ?_⟩
  intro ρ hr hr'
  exact ⟨possible gens hr', obstruction hr⟩
