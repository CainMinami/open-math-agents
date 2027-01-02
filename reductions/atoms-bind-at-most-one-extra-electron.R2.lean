import OMAStatements.S_atoms_bind_at_most_one_extra_electron

-- Reduction atoms-bind-at-most-one-extra-electron.R2 of Can an atom ever hold two extra electrons?
-- Credit: @TheBeems
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_atoms_bind_at_most_one_extra_electron_R2

open OMA.S_atoms_bind_at_most_one_extra_electron

private lemma optimum_eq (T V : ℝ) (hT : 0 < T) (hV : V < 0) :
    let r := -V / (2 * T)
    r ^ 2 * T + r * V = -((max 0 (-V) / Real.sqrt T) ^ 2) / 4 := by
  simp only [max_eq_right (neg_nonneg.mpr hV.le), div_pow, Real.sq_sqrt hT.le]
  field_simp [hT.ne'] <;> ring

/-- Minimize the quadratic at each shape and then take the infimum over
shapes. An attractive trial ensures the infimum is nonpositive. -/
private lemma dilation_optimum {ι : Type*} (A : Set ι) (T V : ι → ℝ)
    (hneg : ∃ i ∈ A, V i < 0) (hT : ∀ i ∈ A, 0 < T i)
    (hB : BddAbove ((fun i => max 0 (-V i) / Real.sqrt (T i)) '' A))
    (hscale : ∀ i ∈ A, ∀ t : ℝ, 0 < t →
      t ^ 2 * T i + t * V i ∈ (fun j => T j + V j) '' A) :
    sInf ((fun i => T i + V i) '' A) =
      -((sSup ((fun i => max 0 (-V i) / Real.sqrt (T i)) '' A)) ^ 2) / 4 := by
  let q : ι → ℝ := fun i => max 0 (-V i) / Real.sqrt (T i)
  let S : Set ℝ := q '' A
  let E : Set ℝ := (fun i => T i + V i) '' A
  let C := sSup S
  change BddAbove S at hB
  change sInf E = -(C ^ 2) / 4
  obtain ⟨i₀, hi₀, hv₀⟩ := hneg
  have hS : S.Nonempty := ⟨q i₀, i₀, hi₀, rfl⟩
  have hE : E.Nonempty := ⟨T i₀ + V i₀, i₀, hi₀, rfl⟩
  have hq (i : ι) : 0 ≤ q i := div_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  have hqC (i : ι) (hi : i ∈ A) : q i ≤ C := le_csSup hB ⟨i, hi, rfl⟩
  have hC : 0 ≤ C := (hq i₀).trans (hqC i₀ hi₀)
  have lower (e : ℝ) (he : e ∈ E) : -(C ^ 2) / 4 ≤ e := by
    obtain ⟨i, hi, rfl⟩ := he
    have hTi := hT i hi
    have hroot : 0 < Real.sqrt (T i) := Real.sqrt_pos.mpr hTi
    have hd : q i * Real.sqrt (T i) = max 0 (-V i) := by
      dsimp [q]
      exact div_mul_cancel₀ _ hroot.ne'
    have hv : -V i ≤ q i * Real.sqrt (T i) := by
      rw [hd]
      exact le_max_right _ _
    have hqSq : q i ^ 2 ≤ C ^ 2 := (sq_le_sq₀ (hq i) hC).mpr (hqC i hi)
    nlinarith only [sq_nonneg (Real.sqrt (T i) - q i / 2), Real.sq_sqrt hTi.le, hv, hqSq]
  have hEb : BddBelow E := ⟨-(C ^ 2) / 4, lower⟩
  have attain (i : ι) (hi : i ∈ A) (hv : V i < 0) : sInf E ≤ -((q i) ^ 2) / 4 := by
    have hTi := hT i hi
    let t := -V i / (2 * T i)
    have ht : 0 < t := div_pos (neg_pos.mpr hv) (by positivity)
    have htE : t ^ 2 * T i + t * V i ∈ E := hscale i hi t ht
    exact (csInf_le hEb htE).trans_eq (optimum_eq (T i) (V i) hTi hv)
  have hE0 : sInf E ≤ 0 := by
    have h := attain i₀ hi₀ hv₀
    linarith only [h, sq_nonneg (q i₀)]
  have hqopt (i : ι) (hi : i ∈ A) : sInf E ≤ -((q i) ^ 2) / 4 := by
    by_cases hv : V i < 0
    · exact attain i hi hv
    · simpa [q, max_eq_left (neg_nonpos.mpr (le_of_not_gt hv))] using hE0
  let K := Real.sqrt (-4 * sInf E)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = -4 * sInf E := Real.sq_sqrt (by linarith)
  have hCK : C ≤ K := by
    apply csSup_le hS
    rintro _ ⟨i, hi, rfl⟩
    apply (sq_le_sq₀ (hq i) hK).mp
    linarith only [hqopt i hi, hKsq]
  have hCKsq : C ^ 2 ≤ K ^ 2 := (sq_le_sq₀ hC hK).mpr hCK
  exact le_antisymm (by linarith only [hCKsq, hKsq]) (le_csInf hE lower)

private lemma atomEnergy_profile (N Z : ℕ) :
    let A := {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ | Admissible ψ ∧ normSq ψ ≠ 0}
    let T := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ => kinetic ψ / normSq ψ
    let V := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ =>
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ / normSq ψ
    atomEnergy N Z = sInf ((fun ψ => T ψ + V ψ) '' A) := by
  intro A T V
  unfold atomEnergy groundEnergy
  congr 1
  ext e
  constructor
  · rintro ⟨ψ, hA, hN, rfl⟩
    exact ⟨ψ, ⟨hA, hN⟩, by simp only [T, V, add_div]⟩
  · rintro ⟨ψ, ⟨hA, hN⟩, rfl⟩
    exact ⟨ψ, hA, hN, by simp only [T, V, add_div]⟩

/-- Averaged electron deletion pays for the extra particle when repulsion
is at least half of the magnitude of the attractive potential quotient. -/
private lemma high_repulsion (n : ℕ) (hn : 1 ≤ n) (T V b E : ℝ)
    (hT : 0 < T) (hV : V < 0) (hb : -V ≤ 2 * b)
    (hslice : ∀ t : ℝ, 0 < t →
      (n : ℝ) * E ≤ ((n - 1 : ℕ) : ℝ) * (t ^ 2 * T + t * V) - t * b) :
    E ≤ -((max 0 (-V) / Real.sqrt T) ^ 2) / 4 := by
  let r := -V / (2 * T)
  have hr : 0 < r := div_pos (neg_pos.mpr hV) (by positivity)
  have hrv : 2 * r * T = -V := by
    dsimp [r]
    field_simp [hT.ne'] <;> ring
  have hmul := congrArg (r * ·) hrv
  have hcost : r ^ 2 * T ≤ r * b := by
    nlinarith only [hmul, mul_le_mul_of_nonneg_left hb hr.le]
  have hopt : r ^ 2 * T + r * V = -(r ^ 2 * T) := by nlinarith only [hmul]
  have hn' : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n = n - 1 + 1 by omega)
  have hmulE : (n : ℝ) * E ≤ (n : ℝ) * (r ^ 2 * T + r * V) := by
    calc
      _ ≤ ((n - 1 : ℕ) : ℝ) * (r ^ 2 * T + r * V) - r * b := hslice r hr
      _ ≤ _ := by rw [hn']; nlinarith only [hopt, hcost]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (le_of_mul_le_mul_left hmulE hnpos).trans_eq (optimum_eq T V hT hV)

/-- Atomic dilation realizes the quadratic in the scale on admissible trials. -/
def H1 : Prop :=
  ∀ Z N : ℕ, 1 ≤ Z → 1 ≤ N →
    let A := {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ | Admissible ψ ∧ normSq ψ ≠ 0}
    let T := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ => kinetic ψ / normSq ψ
    let V := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ =>
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ / normSq ψ
    ∀ ψ ∈ A, ∀ t : ℝ, 0 < t → t ^ 2 * T ψ + t * V ψ ∈ (fun φ => T φ + V φ) '' A

/-- Positive kinetic quotients, an attractive trial, and bounded ratios. -/
def H2 : Prop :=
  ∀ Z N : ℕ, 1 ≤ Z → 1 ≤ N →
    let A := {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ | Admissible ψ ∧ normSq ψ ≠ 0}
    let T := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ => kinetic ψ / normSq ψ
    let V := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ =>
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ / normSq ψ
    (∀ ψ ∈ A, 0 < T ψ) ∧ (∃ ψ ∈ A, V ψ < 0) ∧
      BddAbove ((fun ψ => max 0 (-V ψ) / Real.sqrt (T ψ)) '' A)

/-- Delete each electron in turn, fix its spin and position, and average
the energies of the remaining scaled trials. Each repulsive pair is omitted
twice and each kinetic or nuclear term is omitted once. -/
def H3 : Prop :=
  ∀ Z N : ℕ, 1 ≤ Z → Z + 2 ≤ N →
    let A := {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ | Admissible ψ ∧ normSq ψ ≠ 0}
    let T := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ => kinetic ψ / normSq ψ
    let V := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ =>
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ / normSq ψ
    let B := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ =>
      potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ / normSq ψ
    ∀ ψ ∈ A, ∀ t : ℝ, 0 < t →
      (N : ℝ) * atomEnergy (N - 1) Z ≤
        ((N - 1 : ℕ) : ℝ) * (t ^ 2 * T ψ + t * V ψ) - t * B ψ

/-- Adding an electron permits the old sharp ratio. The other comparison is
needed only for trials below the repulsion threshold for averaged deletion. -/
def H4 : Prop :=
  ∀ Z N : ℕ, 1 ≤ Z → Z + 2 ≤ N →
    let A (n : ℕ) := {ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ | Admissible ψ ∧ normSq ψ ≠ 0}
    let T {n : ℕ} (ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ) := kinetic ψ / normSq ψ
    let V {n : ℕ} (ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ) :=
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ / normSq ψ
    let B := fun ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ =>
      potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ / normSq ψ
    let C (n : ℕ) := sSup ((fun ψ => max 0 (-V ψ) / Real.sqrt (T ψ)) '' A n)
    C (N - 1) ≤ C N ∧ ∀ ψ ∈ A N, 2 * B ψ < -V ψ →
      max 0 (-V ψ) / Real.sqrt (T ψ) ≤ C (N - 1)

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_atoms_bind_at_most_one_extra_electron.main := by
  intro h₁ h₂ h₃ h₄ Z N hZ hN
  let A (n : ℕ) := {ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ | Admissible ψ ∧ normSq ψ ≠ 0}
  let T {n : ℕ} (ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ) := kinetic ψ / normSq ψ
  let V {n : ℕ} (ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ) :=
    potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ / normSq ψ
  let B (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) :=
    potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ / normSq ψ
  let q {n : ℕ} (ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ) := max 0 (-V ψ) / Real.sqrt (T ψ)
  let C (n : ℕ) := sSup ((fun ψ => q ψ) '' A n)
  have henergy (n : ℕ) (hn : 1 ≤ n) : atomEnergy n Z = -((C n) ^ 2) / 4 := by
    obtain ⟨hT, hneg, hB⟩ := h₂ Z n hZ hn
    exact (atomEnergy_profile n Z).trans
      (dilation_optimum (A n) (T (n := n)) (V (n := n)) hneg hT hB (h₁ Z n hZ hn))
  have hnonneg {n : ℕ} (ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ) : 0 ≤ q ψ :=
    div_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  have hPred : 1 ≤ N - 1 := by omega
  have hPred0 : 0 ≤ C (N - 1) := by
    obtain ⟨_, ⟨ψ, hψ, _⟩, hb⟩ := h₂ Z (N - 1) hZ hPred
    exact (hnonneg ψ).trans (le_csSup hb ⟨ψ, hψ, rfl⟩)
  obtain ⟨hmono, hlow⟩ := h₄ Z N hZ hN
  obtain ⟨hT, ⟨ψ₀, hψ₀, _⟩, _⟩ := h₂ Z N hZ (by omega)
  have hle : C N ≤ C (N - 1) := by
    have hne : ((fun ψ => q ψ) '' A N).Nonempty := ⟨q ψ₀, ψ₀, hψ₀, rfl⟩
    apply csSup_le hne
    rintro _ ⟨ψ, hψ, rfl⟩
    by_cases hv : V ψ < 0
    · by_cases hb : 2 * B ψ < -V ψ
      · exact hlow ψ hψ hb
      · have hslice := h₃ Z N hZ hN ψ hψ
        have h := high_repulsion N (by omega) (T ψ) (V ψ) (B ψ)
          (atomEnergy (N - 1) Z) (hT ψ hψ) hv (le_of_not_gt hb) hslice
        change atomEnergy (N - 1) Z ≤ -((q ψ) ^ 2) / 4 at h
        rw [henergy (N - 1) hPred] at h
        apply (sq_le_sq₀ (hnonneg ψ) hPred0).mp
        linarith only [h]
    · simpa only [q, max_eq_left (neg_nonpos.mpr (le_of_not_gt hv)), zero_div] using hPred0
  have hC : C N = C (N - 1) := le_antisymm hle hmono
  rw [henergy N (by omega), henergy (N - 1) hPred, hC]

end OMA.R_atoms_bind_at_most_one_extra_electron_R2
