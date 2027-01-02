import OMAStatements.S_mo_272622
import Mathlib.Tactic.NormNum

section
open OMA.S_mo_272622

private theorem weight_pos (s : State) : 0 < weight s := by
  cases s <;> simp only [weight, layerWeight] <;> positivity

private theorem weight_normalized :
    weight base + (∑' n : ℕ, (weight (leaf n) + weight (hub n))) = 1 := by
  simp only [weight, base, leaf, hub, layerWeight, ← two_mul, tsum_mul_left, tsum_geometric_two]
  norm_num

private theorem row_mass_mean (r : List (State × ℝ)) (f : State → ℝ) :
    HasSum (fun t => rowMass r t * f t) (rowMean r f) := by
  induction r with
  | nil => simp [rowMass, rowMean]
  | cons a r ih =>
    refine ((hasSum_ite_eq a.1 (a.2 * f a.1)).add ih).congr_fun fun t => ?_
    by_cases h : t = a.1 <;> simp [rowMass, h, add_mul]

private theorem orient_involutive (V : State → ℝ) : Function.Involutive (orient V) := fun s => by
  rcases s with _ | ⟨n, b⟩ <;> simp [orient] <;> split_ifs <;> simp

private theorem expected_value (V f : State → ℝ) (s : State) :
    HasSum (fun t => kernel V s t * f t) (kernelMean V f s) := by
  have h := ((orient_involutive V).toPerm _).hasSum_iff.2
    (row_mass_mean (row (orient V s)) (f ∘ orient V))
  simp only [Function.comp_def, Function.Involutive.coe_toPerm, orient_involutive V _] at h
  exact h

private theorem kernel_rows (V : State → ℝ) (s : State) : HasSum (kernel V s) 1 := by
  have h : kernelMean V 1 s = 1 := by
    unfold kernelMean canonMean
    rcases orient V s with _ | ⟨n, _|_⟩ <;> norm_num [rowMean, row]
  simpa [h] using expected_value V 1 s

private theorem canon_nonneg (s t : State) : 0 ≤ canon s t := by
  rcases s with _ | ⟨n, _|_⟩ <;> simp [canon, row, rowMass] <;> split_ifs <;> norm_num

private theorem canon_mem {s t : State} (h : canon s t ≠ 0) : ∃ a ∈ row s, a.1 = t := by
  contrapose! h
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact if_neg (h a ha).symm

private theorem canon_balance (s t : State) : weight s * canon s t = weight t * canon t s := by
  have h : ∀ s, ∀ a ∈ row s, weight s * canon s a.1 = weight a.1 * canon a.1 s := by
    rintro (_ | ⟨_|_|n, _|_⟩) <;>
      simp [canon, row, rowMass, base, leaf, hub, down, weight, layerWeight, pow_succ, add_assoc] <;>
      ring_nf <;> simp
  by_cases h1 : canon s t = 0
  · by_cases h2 : canon t s = 0
    · simp [h1, h2]
    obtain ⟨a, ha, rfl⟩ := canon_mem h2
    exact (h _ a ha).symm
  obtain ⟨a, ha, rfl⟩ := canon_mem h1
  exact h _ a ha

private theorem kernel_balance (V : State → ℝ) (s t : State) :
    weight s * kernel V s t = weight t * kernel V t s := by
  have := canon_balance (orient V s) (orient V t)
  cases s <;> cases t <;> exact this

private theorem canon_hold (s : State) : 0 < canon s s := by
  rcases s with _ | ⟨_|n, _|_⟩ <;> simp [canon, row, rowMass, base, leaf, hub, down]

private theorem connected (P : State → Prop) (h : ∀ x y, 0 < canon x y → (P x ↔ P y))
    (s : State) : P s ↔ P base := by
  have h' : ∀ n, P (down n) ↔ P base := Nat.rec .rfl fun n ih =>
    (h (hub n) (down n) (by cases n <;> simp [canon, row, rowMass, hub, leaf, down, base, add_assoc])).trans ih
  rcases s with _ | ⟨n, _|_⟩
  exacts [.rfl, (h (leaf n) (hub n) (by norm_num [canon, row, rowMass, hub, leaf])).trans (h' (n + 1)),
    h' (n + 1)]

private theorem kernel_irreducible (V : State → ℝ) (s t : State) : ∃ k, Reach (kernel V) k s t := by
  have step (x y) (h : 0 < canon x y) (hy : ∃ k, Reach (kernel V) k (orient V y) t) :
      ∃ k, Reach (kernel V) k (orient V x) t :=
    hy.elim fun k hk => ⟨k + 1, orient V y, by simpa only [kernel, orient_involutive V _], hk⟩
  have h := connected (fun x => ∃ k, Reach (kernel V) k (orient V x) t) fun x y h =>
    ⟨step y x (pos_of_mul_pos_right (canon_balance x y ▸ mul_pos (weight_pos x) h) (weight_pos y).le),
      step x y h⟩
  simpa only [orient_involutive V _] using
    (h (orient V s)).2 ((h (orient V t)).1 ⟨0, orient_involutive V t⟩)

private theorem canonW_ge_one (s : State) : 1 ≤ canonW s := by
  have h (n : ℕ) : 1 ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rcases s with _ | ⟨n, _|_⟩
  exacts [le_rfl, one_le_mul_of_one_le_of_one_le (by norm_num) (h _), h _]

private theorem canonW_drift (s : State) :
    canonMean canonW s ≤ (191 / 192) * canonW s + if s = base then 7 / 192 else 0 := by
  rcases s with _ | ⟨_|n, _|_⟩ <;>
    simp [canonMean, row, rowMean, canonW, hub, leaf, down, base, pow_succ] <;> norm_num <;>
    linarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 2) n]

private theorem witness_drift (V : State → ℝ) (s : State) :
    1 ≤ witnessW V s ∧
      kernelMean V (witnessW V) s ≤ (191 / 192) * witnessW V s + if s = base then 7 / 192 else 0 := by
  have h : orient V s = base ↔ s = base := (orient_involutive V).eq_iff
  refine ⟨canonW_ge_one _, ?_⟩
  simpa only [kernelMean, Function.comp_def, witnessW, orient_involutive V _, h]
    using canonW_drift (orient V s)

private theorem kernel_speed (V : State → ℝ) (s t : State) (h : kernel V s t ≠ 0) :
    layer s ≤ layer t + 1 := by
  have row_layer : ∀ s, ∀ a ∈ row s, layer s ≤ layer a.1 + 1 := by
    rintro (_ | ⟨_|n, _|_⟩) <;> simp [row, layer, leaf, hub, down, base]; omega
  obtain ⟨a, ha, h'⟩ := canon_mem h
  have := h' ▸ row_layer _ a ha
  cases s <;> cases t <;> exact this

private theorem power_zero (V : State → ℝ) (k : ℕ) (s t : State) (hFar : layer t + k < layer s) :
    powered (kernel V) k s t = 0 := by
  induction k generalizing s with
  | zero => exact if_neg fun h => by subst h; omega
  | succ k ih =>
    refine (tsum_congr fun z => ?_).trans tsum_zero
    by_cases h : kernel V s z = 0
    · simp [h]
    have := kernel_speed V s z h
    rw [ih z (by omega), mul_zero]

private theorem small_bounded (V : State → ℝ) (C : Set State) (hC : KernelSmall (kernel V) C) :
    ∃ bound : ℕ, ∀ s ∈ C, layer s ≤ bound := by
  obtain ⟨k, mass, ⟨z, hz⟩, h⟩ := hC
  refine ⟨layer z + k, fun s hs => ?_⟩
  by_contra! hFar
  exact hz.not_ge (power_zero V k s z hFar ▸ h s hs z)

private theorem leaf_no_drift (V : State → ℝ) (n : ℕ) :
    V (orient V (leaf n)) ≤ kernelMean V V (orient V (leaf n)) := by
  have h : V (orient V (leaf n)) ≤ V (orient V (hub n)) := by
    by_cases h : V (leaf n) ≤ V (hub n) <;> simp_all [orient, leaf, hub, le_of_lt, not_le_of_gt]
  rw [kernelMean, orient_involutive V]
  change _ ≤ 3 / 4 * V (orient V (leaf n)) + (1 / 4 * V (orient V (hub n)) + 0)
  linarith

private theorem no_drift_from_law (V : State → ℝ) (hV : ∀ s, 1 ≤ V s) (rho b : ℝ) (hRho : rho < 1)
    (C : Set State) (hC : KernelSmall (kernel V) C) :
    ¬ ∀ s, kernelMean V V s ≤ rho * V s + C.indicator (fun _ => b) s := by
  intro hD
  obtain ⟨n, hn⟩ := small_bounded V C hC
  have h : orient V (leaf n) ∉ C := fun h => Nat.not_succ_le_self n (hn _ h)
  have hAt := hD (orient V (leaf n))
  rw [Set.indicator_of_notMem h, add_zero] at hAt
  nlinarith [leaf_no_drift V n, hV (orient V (leaf n))]

theorem OMA.solution : type_of% @OMA.S_mo_272622.main := by
  exact ⟨weight_pos, weight_normalized, fun V => ⟨fun _ _ => canon_nonneg _ _, kernel_rows V,
    kernel_balance V,
    fun t => by simpa only [← kernel_balance V, mul_one] using (kernel_rows V t).mul_left (weight t),
    expected_value V, fun _ => canon_hold _, kernel_irreducible V,
    ⟨1, kernel V base, ⟨base, canon_hold base⟩, fun s hs z => by simp_all [powered]⟩,
    witness_drift V, small_bounded V, leaf_no_drift V, no_drift_from_law V⟩⟩

end
