import OMAStatements.S_mo_431236_c2

-- Problem: mo-431236-c2 (closest-point decoding and exact coset decomposition for Λ ⊆ D₉)
-- Upstream: open-math-agents statements/mo-431236-c2.lean (declaration OMA.S_mo_431236_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. Membership in `Λ` is the five parity checks (`memΛ`): the generators pass them, and a
vector that passes them is an explicit integer combination of the generators. Every statement
about cosets then depends only on coordinates mod 2, so it reduces to the 512 vectors in
`{0,1}^9`, checked by `decide +kernel`. The 16 cosets are distinct, so any covering family has
at least 16 members (an injection from `reps16`). Rounding to `c + 2ℤ⁹` is optimal coordinatewise,
and minimizing over the 16 classes of `inner16` gives the closest point of `Λ`. For `D_n`,
rounding is optimal in `ℤⁿ`. If the parity is odd, every `v ∈ D_n` differs from the rounding in
some coordinate. That costs at least `1 - 2|x_i - round x_i|`, which is least at the coordinate
flipped. The coset-union reduction picks the best shift.
-/

namespace OMA.X431236
open OMA.S_mo_431236_c2

open Classical in
def pc (v : Fin 9 → ℤ) : Prop :=
  (v 0 + v 1 + v 4) % 2 = 0 ∧ (v 0 + v 5) % 2 = 0 ∧ (v 0 + v 2 + v 6) % 2 = 0 ∧
  (v 0 + v 2 + v 3 + v 7) % 2 = 0 ∧ (v 0 + v 2 + v 8) % 2 = 0

instance : DecidablePred pc := fun v => by unfold pc; infer_instance

lemma zmod2_eq_zero (a : ℤ) : ((a : ℤ) : ZMod 2) = 0 ↔ a % 2 = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega

lemma parity_eq_zero (v : Fin 9 → ℤ) : parity v = 0 ↔ pc v := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3; have h4 := congrFun h 4
    simp only [parity, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3 h4
    rw [zmod2_eq_zero] at h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    funext k
    fin_cases k
    · exact (zmod2_eq_zero _).mpr h0
    · exact (zmod2_eq_zero _).mpr h1
    · exact (zmod2_eq_zero _).mpr h2
    · exact (zmod2_eq_zero _).mpr h3
    · exact (zmod2_eq_zero _).mpr h4

lemma gens_pc : ∀ i, pc (gens i) := by decide

lemma pc_add {v w : Fin 9 → ℤ} (hv : pc v) (hw : pc w) : pc (v + w) := by
  simp only [pc, Pi.add_apply] at *; omega

lemma pc_neg {v : Fin 9 → ℤ} (hv : pc v) : pc (-v) := by
  simp only [pc, Pi.neg_apply] at *; omega

lemma memΛ (v : Fin 9 → ℤ) : v ∈ Λ ↔ pc v := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact gens_pc i
    | zero => decide
    | add x y _ _ hx hy => exact pc_add hx hy
    | neg x _ hx => exact pc_neg hx
  · rintro ⟨h0, h1, h2, h3, h4⟩
    obtain ⟨b4, hb4⟩ : ∃ b, v 4 = v 1 - v 0 + 2 * b := ⟨(v 4 - v 1 + v 0) / 2, by omega⟩
    obtain ⟨b5, hb5⟩ : ∃ b, v 5 = v 0 + 2 * b := ⟨(v 5 - v 0) / 2, by omega⟩
    obtain ⟨b6, hb6⟩ : ∃ b, v 6 = v 2 - v 0 + 2 * b := ⟨(v 6 - v 2 + v 0) / 2, by omega⟩
    obtain ⟨b7, hb7⟩ : ∃ b, v 7 = v 2 - v 0 + v 3 + 2 * b :=
      ⟨(v 7 - v 2 + v 0 - v 3) / 2, by omega⟩
    obtain ⟨b8, hb8⟩ : ∃ b, v 8 = v 2 - v 0 + 2 * b := ⟨(v 8 - v 2 + v 0) / 2, by omega⟩
    have hv : v = v 0 • gens 0 + (v 1 - v 0) • gens 1 + (v 2 - v 0) • gens 2 + v 3 • gens 3 +
        b4 • gens 4 + b5 • gens 5 + b6 • gens 6 + b7 • gens 7 + b8 • gens 8 := by
      funext i
      fin_cases i <;> simp [gens] <;> omega
    rw [hv]
    have g : ∀ i, gens i ∈ Λ := fun i => AddSubgroup.subset_closure ⟨i, rfl⟩
    refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
      exact AddSubgroup.zsmul_mem _ (g _) _

def toZ (b : Fin 9 → Bool) : Fin 9 → ℤ := fun i => if b i then 1 else 0

lemma exists_toZ (v : Fin 9 → ℤ) : ∃ b, ∀ i, v i % 2 = toZ b i := by
  refine ⟨fun i => decide (v i % 2 = 1), fun i => ?_⟩
  simp only [toZ]
  split_ifs with h
  · simpa using h
  · simp at h; omega

lemma sum9 (v : Fin 9 → ℤ) : ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 := by
  simp [Fin.sum_univ_succ]; ring

lemma dec3 : ∀ b : Fin 9 → Bool, (∑ i, toZ b i) % 2 = 0 → ∃ r ∈ reps16, pc (toZ b - r) := by
  decide +kernel

lemma part1 : D9 ≠ {v | ∃ r ∈ reps, v - r ∈ Λ} := by
  intro h
  have hv : (![0, 0, 0, 0, 0, 0, 0, 1, 1] : Fin 9 → ℤ) ∈ D9 := by
    simp only [D9, Set.mem_setOf_eq, sum9]; decide
  rw [h] at hv
  obtain ⟨r, hr, hm⟩ := hv
  rw [memΛ] at hm
  simp only [reps, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> revert hm <;> decide

lemma pc_sum {w : Fin 9 → ℤ} (h : pc w) : (∑ i, w i) % 2 = 0 := by
  rw [sum9]; obtain ⟨h0, h1, h2, h3, h4⟩ := h; omega

lemma reps16_sum : ∀ r ∈ reps16, (∑ i, r i) % 2 = 0 := by decide +kernel

lemma reps16_inj : ∀ r₁ ∈ reps16, ∀ r₂ ∈ reps16, pc (r₁ - r₂) → r₁ = r₂ := by decide +kernel

lemma D9_eq : D9 = {v | ∃ r ∈ reps16, v - r ∈ Λ} := by
  ext v
  simp only [D9, Set.mem_setOf_eq, Int.even_iff, memΛ]
  constructor
  · intro hv
    obtain ⟨b, hb⟩ := exists_toZ v
    have hs : (∑ i, toZ b i) % 2 = 0 := by
      rw [sum9] at hv ⊢
      have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4
      have := hb 5; have := hb 6; have := hb 7; have := hb 8
      omega
    obtain ⟨r, hr, hp⟩ := dec3 b hs
    refine ⟨r, hr, ?_⟩
    simp only [pc, Pi.sub_apply] at hp ⊢
    have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4
    have := hb 5; have := hb 6; have := hb 7; have := hb 8
    omega
  · rintro ⟨r, hr, hp⟩
    have h1 := pc_sum hp
    have h2 := reps16_sum r hr
    rw [sum9] at h1 h2 ⊢
    simp only [Pi.sub_apply] at h1
    omega

lemma part3 : reps16.card = 16 ∧
      D9 = {v | ∃ r ∈ reps16, v - r ∈ Λ} ∧
      (∀ r₁ ∈ reps16, ∀ r₂ ∈ reps16, r₁ - r₂ ∈ Λ → r₁ = r₂) ∧
      (∀ S : Finset (Fin 9 → ℤ), D9 ⊆ {v | ∃ r ∈ S, v - r ∈ Λ} → 16 ≤ S.card) := by
  refine ⟨by decide +kernel, D9_eq, fun r₁ h₁ r₂ h₂ h => reps16_inj r₁ h₁ r₂ h₂ ((memΛ _).mp h), ?_⟩
  intro S hS
  have hmem : ∀ r ∈ reps16, ∃ s ∈ S, r - s ∈ Λ := by
    intro r hr
    apply hS
    rw [D9_eq]
    exact ⟨r, hr, by simp⟩
  choose! f hfS hf using hmem
  have hc : reps16.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro r hr; exact hfS r hr
    · intro r₁ h₁ r₂ h₂ he
      apply reps16_inj r₁ h₁ r₂ h₂
      rw [← memΛ]
      have := sub_mem (hf r₁ h₁) (hf r₂ h₂)
      have he' : f r₁ = f r₂ := he
      rw [he'] at this
      simpa using this
  have : reps16.card = 16 := by decide +kernel
  omega

lemma inner16_pc : ∀ c ∈ inner16, pc c := by decide +kernel

lemma dec4 : ∀ b : Fin 9 → Bool, pc (toZ b) ↔ ∃ c ∈ inner16, ∀ i, (toZ b i - c i) % 2 = 0 := by
  decide +kernel

lemma memΛ_inner (v : Fin 9 → ℤ) : v ∈ Λ ↔ ∃ c ∈ inner16, ∀ i : Fin 9, Even (v i - c i) := by
  obtain ⟨b, hb⟩ := exists_toZ v
  have e1 : pc v ↔ pc (toZ b) := by
    simp only [pc]
    have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4
    have := hb 5; have := hb 6; have := hb 7; have := hb 8
    omega
  rw [memΛ, e1, dec4]
  simp only [Int.even_iff]
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, fun i => by have := h i; have := hb i; omega⟩
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, fun i => by have := h i; have := hb i; omega⟩
lemma round_le (t : ℝ) (m : ℤ) : (t - (roundHalfDown t : ℝ)) ^ 2 ≤ (t - m) ^ 2 := by
  unfold roundHalfDown
  set f := ⌊t + 1 / 2⌋ with hf
  have h1 : (f : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have h2 : t + 1 / 2 < f + 1 := Int.lt_floor_add_one _
  rcases lt_trichotomy m f with h | h | h
  · have : (m : ℝ) ≤ f - 1 := by exact_mod_cast (by omega : m ≤ f - 1)
    nlinarith
  · subst h; exact le_rfl
  · have : (f : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : f + 1 ≤ m)
    nlinarith

noncomputable def g2 (t : ℝ) : ℤ :=
  if t ≥ (roundHalfDown t : ℝ) then roundHalfDown t + 1 else roundHalfDown t - 1

lemma flip_le (t : ℝ) (m : ℤ) (hm : m ≠ roundHalfDown t) : (t - (g2 t : ℝ)) ^ 2 ≤ (t - m) ^ 2 := by
  unfold g2
  have h1 : (roundHalfDown t : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have h2 : t + 1 / 2 < roundHalfDown t + 1 := Int.lt_floor_add_one _
  set f := roundHalfDown t
  rcases lt_or_gt_of_ne hm with h | h
  · have : (m : ℝ) ≤ f - 1 := by exact_mod_cast (by omega : m ≤ f - 1)
    split_ifs with ht <;> push_cast <;> nlinarith
  · have : (f : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : f + 1 ≤ m)
    split_ifs with ht <;> push_cast <;> nlinarith

lemma inc_eq (t : ℝ) : (t - (g2 t : ℝ)) ^ 2 - (t - (roundHalfDown t : ℝ)) ^ 2 =
    1 - 2 * |t - (roundHalfDown t : ℝ)| := by
  unfold g2
  split_ifs with ht
  · rw [abs_of_nonneg (by linarith)]; push_cast; ring
  · rw [abs_of_neg (by linarith)]; push_cast; ring

lemma sum_ite_add {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (c : ℝ) :
    ∑ i, (a i + if i = j then c else 0) = ∑ i, a i + c := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

lemma sum_ite_addZ {n : ℕ} (a : Fin n → ℤ) (j : Fin n) (c : ℤ) :
    ∑ i, (a i + if i = j then c else 0) = ∑ i, a i + c := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

lemma part5 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) :
    decodeDn hn x ∈ Dn n ∧ ∀ v ∈ Dn n, distSq x (decodeDn hn x) ≤ distSq x v := by
  have hround : ∀ v : Fin n → ℤ, distSq x (nearestInt x) ≤ distSq x v := by
    intro v
    apply Finset.sum_le_sum
    intro i _
    exact round_le (x i) (v i)
  unfold decodeDn
  split_ifs with he
  · exact ⟨he, fun v _ => hround v⟩
  · set j := Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun i => |x i - (nearestInt x i : ℝ)|) ⟨⟨0, hn⟩, Finset.mem_univ _⟩) with hj
    have hjmax : ∀ i, |x i - (nearestInt x i : ℝ)| ≤ |x j - (nearestInt x j : ℝ)| := by
      intro i
      exact (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (fun i => |x i - (nearestInt x i : ℝ)|) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)).2 i
        (Finset.mem_univ _)
    have hflip : ∀ i, flipCoord x j i =
        nearestInt x i + if i = j then (g2 (x j) - nearestInt x j) else 0 := by
      intro i
      unfold flipCoord g2
      by_cases hi : i = j
      · subst hi; simp [nearestInt]
      · simp [hi]
    have hdist : distSq x (flipCoord x j) = distSq x (nearestInt x) +
        ((x j - (g2 (x j) : ℝ)) ^ 2 - (x j - (nearestInt x j : ℝ)) ^ 2) := by
      unfold distSq
      rw [← sum_ite_add _ j]
      apply Finset.sum_congr rfl
      intro i _
      rw [hflip i]
      by_cases hi : i = j
      · rw [if_pos hi, if_pos hi, hi]; push_cast; ring
      · rw [if_neg hi, if_neg hi]; simp
    refine ⟨?_, ?_⟩
    · unfold Dn
      simp only [Set.mem_setOf_eq]
      have hs : ∑ i, flipCoord x j i = ∑ i, nearestInt x i + (g2 (x j) - nearestInt x j) := by
        rw [← sum_ite_addZ]; exact Finset.sum_congr rfl (fun i _ => hflip i)
      rw [hs]
      have hg : g2 (x j) - nearestInt x j = 1 ∨ g2 (x j) - nearestInt x j = -1 := by
        unfold g2 nearestInt; split_ifs <;> omega
      rw [Int.even_iff] at he ⊢
      omega
    · intro v hv
      unfold Dn at hv
      simp only [Set.mem_setOf_eq] at hv
      obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ nearestInt x i0 := by
        by_contra hc
        push_neg at hc
        have : v = nearestInt x := funext hc
        rw [this] at hv
        exact he hv
      rw [hdist]
      have hinc : ∀ i, (x i - (g2 (x i) : ℝ)) ^ 2 - (x i - (nearestInt x i : ℝ)) ^ 2 =
          1 - 2 * |x i - (nearestInt x i : ℝ)| := fun i => inc_eq (x i)
      have hlow : distSq x (nearestInt x) +
          ((x i0 - (g2 (x i0) : ℝ)) ^ 2 - (x i0 - (nearestInt x i0 : ℝ)) ^ 2) ≤ distSq x v := by
        unfold distSq
        rw [← sum_ite_add _ i0]
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i = i0
        · rw [if_pos hi, hi]
          have := flip_le (x i0) (v i0) hi0
          linarith
        · rw [if_neg hi, add_zero]
          exact round_le (x i) (v i)
      have := hinc i0; have := hinc j; have := hjmax i0
      linarith

lemma coset_round (t : ℝ) (c v : ℤ) (h : Even (v - c)) :
    (t - ((c + 2 * ⌊(t - (c : ℝ) + 1) / 2⌋ : ℤ) : ℝ)) ^ 2 ≤ (t - v) ^ 2 := by
  obtain ⟨m, hm⟩ := h
  have hv : v = c + 2 * m := by omega
  subst hv
  set k := ⌊(t - (c : ℝ) + 1) / 2⌋
  have h1 : (k : ℝ) ≤ (t - c + 1) / 2 := Int.floor_le _
  have h2 : (t - c + 1) / 2 < k + 1 := Int.lt_floor_add_one _
  push_cast
  rcases lt_trichotomy m k with h | h | h
  · have : (m : ℝ) ≤ k - 1 := by exact_mod_cast (by omega : m ≤ k - 1)
    nlinarith
  · subst h; exact le_rfl
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : k + 1 ≤ m)
    nlinarith

lemma part4c (x : Fin 9 → ℝ) : ∃ c ∈ inner16,
    roundCoset2 x c ∈ Λ ∧ ∀ v ∈ Λ, distSq x (roundCoset2 x c) ≤ distSq x v := by
  have hne : inner16.Nonempty := by
    rw [← Finset.card_pos]; have : inner16.card = 16 := by decide +kernel
    omega
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image inner16
    (fun c => distSq x (roundCoset2 x c)) hne
  refine ⟨c, hc, ?_, ?_⟩
  · rw [memΛ]
    have := inner16_pc c hc
    simp only [pc, roundCoset2] at this ⊢
    omega
  · intro v hv
    obtain ⟨c', hc', he⟩ := (memΛ_inner v).mp hv
    have h1 : distSq x (roundCoset2 x c') ≤ distSq x v := by
      apply Finset.sum_le_sum
      intro i _
      exact coset_round (x i) (c' i) (v i) (he i)
    exact le_trans (hmin c' hc') h1

lemma distSq_shift {n : ℕ} (x : Fin n → ℝ) (w s : Fin n → ℤ) :
    distSq x (w + s) = distSq (fun i => x i - (s i : ℝ)) w := by
  unfold distSq
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply]; push_cast; ring

lemma part6 (n : ℕ) (L : AddSubgroup (Fin n → ℤ)) (R : Finset (Fin n → ℤ))
    (Φ : (Fin n → ℝ) → Fin n → ℤ) (hR : R.Nonempty)
    (hΦ : ∀ x : Fin n → ℝ, Φ x ∈ L ∧ ∀ v ∈ L, distSq x (Φ x) ≤ distSq x v)
    (x : Fin n → ℝ) : ∃ r ∈ R,
        (Φ (fun i => x i - (r i : ℝ)) + r) ∈ {v | ∃ s ∈ R, v - s ∈ L} ∧
        ∀ v : Fin n → ℤ, (∃ s ∈ R, v - s ∈ L) →
          distSq x (Φ (fun i => x i - (r i : ℝ)) + r) ≤ distSq x v := by
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image R
    (fun r => distSq x (Φ (fun i => x i - (r i : ℝ)) + r)) hR
  refine ⟨r, hr, ⟨r, hr, by simpa using (hΦ _).1⟩, ?_⟩
  rintro v ⟨s, hs, hvs⟩
  have h1 := (hΦ (fun i => x i - (s i : ℝ))).2 (v - s) hvs
  have h2 : distSq x v = distSq (fun i => x i - (s i : ℝ)) (v - s) := by
    rw [← distSq_shift]; simp
  calc distSq x (Φ (fun i => x i - (r i : ℝ)) + r)
      ≤ distSq x (Φ (fun i => x i - (s i : ℝ)) + s) := hmin s hs
    _ = distSq (fun i => x i - (s i : ℝ)) (Φ (fun i => x i - (s i : ℝ))) := distSq_shift _ _ _
    _ ≤ _ := h1
    _ = distSq x v := h2.symm

end OMA.X431236

open OMA.S_mo_431236_c2 OMA.X431236 in
theorem OMA.solution : type_of% @OMA.S_mo_431236_c2.main :=
  ⟨part1, fun v => (memΛ v).trans (parity_eq_zero v).symm, part3,
    ⟨by decide +kernel, memΛ_inner, part4c⟩, part5, part6⟩
