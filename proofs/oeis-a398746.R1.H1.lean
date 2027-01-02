import OMAReductions.R_oeis_a398746_R1

-- Step oeis-a398746.R1.H1: hypothesis H1 of reduction oeis-a398746.R1
-- Credit: @granaria
-- Exact binary-period halting frequency equals finite-horizon ruin probability.

open OMA.S_oeis_a398746 Function

private theorem advance_iter_none (t : ℕ) : advance^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih => simp [iterate_succ_apply, advance, ih]

private theorem shift_halts (t x b j : ℕ) :
    advance^[t] (some (x + 2 ^ t * j, b)) = none ↔
      advance^[t] (some (x, b)) = none := by
  induction t generalizing x b j with
  | zero => simp
  | succ t ih =>
    let q := 2 ^ t * j
    have hx : x + 2 ^ (t + 1) * j = x + 2 * q := by simp [q, pow_succ]; ring
    have hp : (x + 2 * q) % 2 = x % 2 := by omega
    have hstep : x + 2 * q + (x + 2 * q) / 2 = x + x / 2 + 3 * q := by omega
    have hshift : 3 * q = 2 ^ t * (3 * j) := by dsimp [q]; ring
    rw [hx]
    simp only [iterate_succ_apply, advance, hp, hstep, hshift]
    by_cases he : x % 2 = 0
    · simpa only [if_pos he] using ih (x + x / 2) (b + 2) (3 * j)
    · by_cases hb : b = 0
      · simp only [if_neg he, if_pos hb]
      · simpa only [if_neg he, if_neg hb] using ih (x + x / 2) (b - 1) (3 * j)

private theorem mod_halts (t x b : ℕ) :
    advance^[t] (some (x, b)) = none ↔ advance^[t] (some (x % 2 ^ t, b)) = none := by
  have h := shift_halts t (x % 2 ^ t) b (x / 2 ^ t)
  rwa [Nat.mod_add_div] at h

private theorem card_filter_affine_three (t c : ℕ) (P : ℕ → Prop)
    [DecidablePred P] [DecidablePred (fun m => P (3 * m + c))]
    (hmod : ∀ x, P x ↔ P (x % 2 ^ t)) :
    ((Finset.range (2 ^ t)).filter (fun m => P (3 * m + c))).card =
      ((Finset.range (2 ^ t)).filter P).card := by
  let φ : ℕ → ℕ := fun m => (3 * m + c) % 2 ^ t
  have hφ_mem : ∀ m ∈ Finset.range (2 ^ t), φ m ∈ Finset.range (2 ^ t) := fun m _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hφ_inj : Set.InjOn φ (Finset.range (2 ^ t) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
    have hcop : Nat.Coprime (2 ^ t) 3 := (show Nat.Coprime 2 3 by decide).pow_left t
    have hmod_eq : 3 * m₁ + c ≡ 3 * m₂ + c [MOD 2 ^ t] := heq
    rcases le_total m₁ m₂ with hle | hle
    · have hdvd : 2 ^ t ∣ (3 * m₂ + c) - (3 * m₁ + c) :=
        (Nat.modEq_iff_dvd' (by omega)).mp hmod_eq
      have hdvd' : 2 ^ t ∣ 3 * (m₂ - m₁) := by
        convert hdvd using 1
        omega
      have hd : 2 ^ t ∣ m₂ - m₁ := hcop.dvd_of_dvd_mul_left hdvd'
      have h0 : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hdvd : 2 ^ t ∣ (3 * m₁ + c) - (3 * m₂ + c) :=
        (Nat.modEq_iff_dvd' (by omega)).mp hmod_eq.symm
      have hdvd' : 2 ^ t ∣ 3 * (m₁ - m₂) := by
        convert hdvd using 1
        omega
      have hd : 2 ^ t ∣ m₁ - m₂ := hcop.dvd_of_dvd_mul_left hdvd'
      have h0 : m₁ - m₂ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  have himg : (Finset.range (2 ^ t)).image φ = Finset.range (2 ^ t) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
      exact hφ_mem m hm
    · rw [Finset.card_image_of_injOn hφ_inj]
  have hbij :
      ((Finset.range (2 ^ t)).filter (fun m => P (3 * m + c))).image φ =
        (Finset.range (2 ^ t)).filter P := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨m, ⟨hm, hPm⟩, rfl⟩
      exact ⟨hφ_mem m hm, (hmod _).mp hPm⟩
    · rintro ⟨hy, hPy⟩
      have hy' : y ∈ (Finset.range (2 ^ t)).image φ := by rwa [himg]
      rcases Finset.mem_image.mp hy' with ⟨m, hm, rfl⟩
      exact ⟨m, ⟨hm, (hmod _).mpr hPy⟩, rfl⟩
  rw [← hbij]
  exact (Finset.card_image_of_injOn (hφ_inj.mono (by
    intro m hm
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp hm).1))).symm

private noncomputable def haltCount (t b : ℕ) : ℕ :=
  open Classical in ((Finset.range (2 ^ t)).filter (fun x => advance^[t] (some (x, b)) = none)).card

private theorem haltCount_succ (t b : ℕ) :
    haltCount (t + 1) b = haltCount t (b + 2) + (if b = 0 then 2 ^ t else haltCount t (b - 1)) := by
  classical
  unfold haltCount
  let E := (Finset.range (2 ^ t)).image (fun m => 2 * m)
  let O := (Finset.range (2 ^ t)).image (fun m => 2 * m + 1)
  have hdisj : Disjoint E O := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxE hxO
    rcases Finset.mem_image.mp hxE with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hxO with ⟨m₂, _, h⟩
    omega
  have hunion : E ∪ O = Finset.range (2 ^ (t + 1)) := by
    ext x
    simp only [E, O, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> rw [pow_succ] <;> omega
    · intro hx
      rw [pow_succ] at hx
      by_cases he : x % 2 = 0
      · exact Or.inl ⟨x / 2, by omega, by omega⟩
      · exact Or.inr ⟨x / 2, by omega, by omega⟩
  let Q : ℕ → Prop := fun x => advance^[t + 1] (some (x, b)) = none
  rw [← hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hE : (E.filter Q).card =
      ((Finset.range (2 ^ t)).filter (fun x => advance^[t] (some (x, b + 2)) = none)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    have hEq :
        (Finset.range (2 ^ t)).filter (fun m => Q (2 * m)) =
          (Finset.range (2 ^ t)).filter (fun m => advance^[t] (some (3 * m + 0, b + 2)) = none) := by
      apply Finset.filter_congr
      intro m _
      have hev : (2 * m) % 2 = 0 := by omega
      have h3 : 2 * m + 2 * m / 2 = 3 * m + 0 := by omega
      simp only [Q, iterate_succ_apply, advance, hev, if_true, h3]
    rw [hEq]
    exact card_filter_affine_three t 0 (fun x => advance^[t] (some (x, b + 2)) = none)
      (fun x => mod_halts t x (b + 2))
  have hO : (O.filter Q).card =
      if b = 0 then 2 ^ t
      else ((Finset.range (2 ^ t)).filter (fun x => advance^[t] (some (x, b - 1)) = none)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    by_cases hb : b = 0
    · rw [if_pos hb]
      have hAll : (Finset.range (2 ^ t)).filter (fun m => Q (2 * m + 1)) = Finset.range (2 ^ t) := by
        apply Finset.filter_true_of_mem
        intro m _
        have hodd : ¬ (2 * m + 1) % 2 = 0 := by omega
        simp only [Q, iterate_succ_apply, advance, hodd, if_false, hb, if_true, advance_iter_none]
      rw [hAll, Finset.card_range]
    · rw [if_neg hb]
      have hEq :
          (Finset.range (2 ^ t)).filter (fun m => Q (2 * m + 1)) =
            (Finset.range (2 ^ t)).filter (fun m => advance^[t] (some (3 * m + 1, b - 1)) = none) := by
        apply Finset.filter_congr
        intro m _
        have hodd : ¬ (2 * m + 1) % 2 = 0 := by omega
        have h3 : 2 * m + 1 + (2 * m + 1) / 2 = 3 * m + 1 := by omega
        simp only [Q, iterate_succ_apply, advance, hodd, if_false, hb, h3]
      rw [hEq]
      exact card_filter_affine_three t 1 (fun x => advance^[t] (some (x, b - 1)) = none)
        (fun x => mod_halts t x (b - 1))
  rw [hE, hO]

private theorem haltCount_div_eq (f : ℕ → ℕ → ℝ)
    (hf0 : ∀ b, f 0 b = 0)
    (hfs : ∀ t b, f (t + 1) b = (f t (b + 2) + (if b = 0 then 1 else f t (b - 1))) / 2) :
    ∀ t b, (haltCount t b : ℝ) / (2 ^ t : ℕ) = f t b := by
  intro t
  induction t with
  | zero =>
    intro b
    classical
    have h0 : haltCount 0 b = 0 := by
      unfold haltCount
      simp
    rw [h0, hf0]
    simp
  | succ t ih =>
    intro b
    rw [haltCount_succ, hfs, Nat.cast_add, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hpos : ((2 ^ t : ℕ) : ℝ) ≠ 0 := by positivity
    by_cases hb : b = 0
    · simp only [if_pos hb]
      rw [← ih (b + 2)]
      field_simp [hpos]
    · simp only [if_neg hb]
      rw [← ih (b + 2), ← ih (b - 1)]
      field_simp [hpos]

private theorem shortCount_eq_haltCount (t : ℕ)
    (dec : DecidablePred (fun k => advance^[t + 1] (some (2 * (k + 1), 0)) = none)) :
    @Finset.card ℕ (@Finset.filter ℕ (fun k => advance^[t + 1] (some (2 * (k + 1), 0)) = none)
      dec (Finset.range (2 ^ t))) = haltCount t 2 := by
  classical
  rw [Finset.filter_congr_decidable]
  have hEq :
      (Finset.range (2 ^ t)).filter (fun k => advance^[t + 1] (some (2 * (k + 1), 0)) = none) =
        (Finset.range (2 ^ t)).filter (fun k => advance^[t] (some (3 * k + 3, 2)) = none) := by
    apply Finset.filter_congr
    intro k _
    have hev : (2 * (k + 1)) % 2 = 0 := by omega
    have h3 : 2 * (k + 1) + 2 * (k + 1) / 2 = 3 * k + 3 := by omega
    simp only [iterate_succ_apply, advance, hev, if_true, h3]
  rw [hEq]
  exact card_filter_affine_three t 3 (fun x => advance^[t] (some (x, 2)) = none)
    (fun x => mod_halts t x 2)

private theorem main_eq (sc : ℕ → ℕ → ℕ)
    (dec : ∀ t, DecidablePred (fun k => advance^[t + 1] (some (2 * (k + 1), 0)) = none))
    (hsc : ∀ t, sc t (2 ^ t) = @Finset.card ℕ (@Finset.filter ℕ
      (fun k => advance^[t + 1] (some (2 * (k + 1), 0)) = none)
      (dec t) (Finset.range (2 ^ t))))
    (f : ℕ → ℕ → ℝ) (hf0 : ∀ b, f 0 b = 0)
    (hfs : ∀ t b, f (t + 1) b = (f t (b + 2) + (if b = 0 then 1 else f t (b - 1))) / 2)
    (t : ℕ) : (sc t (2 ^ t) : ℝ) / (2 ^ t : ℕ) = f t 2 := by
  rw [hsc t, shortCount_eq_haltCount t (dec t)]
  exact haltCount_div_eq f hf0 hfs t 2

theorem OMA.solution : OMA.R_oeis_a398746_R1.H1 :=
  fun t => main_eq _ (fun _ _ => Classical.propDecidable _) (fun _ => rfl)
    _ (fun _ => rfl) (fun _ _ => rfl) t
