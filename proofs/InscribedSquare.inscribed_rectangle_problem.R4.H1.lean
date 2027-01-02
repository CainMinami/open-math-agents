import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R4

/-
Step InscribedSquare.inscribed_rectangle_problem.R4.H1:
Biaxial (D2-)symmetric Jordan curves for every aspect ratio `r > 0`:
every continuous Jordan curve invariant under reflections across two perpendicular lines
admits an inscribed rectangle of every aspect ratio `r > 0`, even if the curve passes
through the intersection of the two axes.
-/

namespace OMA.Proof_InscribedSquare_inscribed_rectangle_problem_R4_H1

open Topology InscribedSquare
open OMA.R_InscribedSquare_inscribed_rectangle_problem_R4

/-- If a continuous real-valued function on a connected set takes both a positive and a
    negative value, then it vanishes at some point of the set. -/
private lemma exists_zero_of_isConnected {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsConnected S) {f : α → ℝ} (hf : Continuous f)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hfa : f a < 0) (hfb : 0 < f b) :
    ∃ x ∈ S, f x = 0 := by
  have himg : IsPreconnected (f '' S) := hS.isPreconnected.image f hf.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨hfa.le, hfb.le⟩
  have hzero : (0 : ℝ) ∈ f '' S :=
    himg.Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hmem
  rcases hzero with ⟨x, hxS, hfx⟩
  exact ⟨x, hxS, hfx⟩

end OMA.Proof_InscribedSquare_inscribed_rectangle_problem_R4_H1

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_rectangle_problem_R4.H1 := by
  intro γ hγ r hr hsymm
  open Topology InscribedSquare
    OMA.R_InscribedSquare_inscribed_rectangle_problem_R4
    OMA.Proof_InscribedSquare_inscribed_rectangle_problem_R4_H1 in
  obtain ⟨c, θ, href_x, href_y⟩ := hsymm
  let u : Circle → ℝ := fun z =>
    Real.cos θ * (γ z 0 - c 0) + Real.sin θ * (γ z 1 - c 1)
  let v : Circle → ℝ := fun z =>
    -Real.sin θ * (γ z 0 - c 0) + Real.cos θ * (γ z 1 - c 1)
  have hcont0 : Continuous (fun z : Circle => γ z 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp hγ.continuous
  have hcont1 : Continuous (fun z : Circle => γ z 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp hγ.continuous
  have hcont_u : Continuous u := by
    dsimp [u]; fun_prop
  have hcont_v : Continuous v := by
    dsimp [v]; fun_prop
  have huv_eq_zero : ∀ z : Circle, u z = 0 ∧ v z = 0 ↔ γ z = c := by
    intro z
    constructor
    · rintro ⟨hu, hv⟩
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h0 : γ z 0 - c 0 = 0 := by
        linear_combination Real.cos θ * hu - Real.sin θ * hv - (γ z 0 - c 0) * hcs
      have h1 : γ z 1 - c 1 = 0 := by
        linear_combination Real.sin θ * hu + Real.cos θ * hv - (γ z 1 - c 1) * hcs
      ext i; fin_cases i
      · exact sub_eq_zero.mp h0
      · exact sub_eq_zero.mp h1
    · intro h
      have h0 : γ z 0 = c 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
      have h1 : γ z 1 = c 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
      simp [u, v, h0, h1]
  let S : Set Circle := {z : Circle | γ z ≠ c}
  have h1ne : (1 : Circle) ≠ -1 := by
    intro h
    have hc : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h
    norm_num at hc
  have hSne : S.Nonempty := by
    by_cases h1 : γ 1 = c
    · exact ⟨-1, fun h2 => h1ne (hγ.injective (h1.trans h2.symm))⟩
    · exact ⟨1, h1⟩
  have hSconn : IsConnected S := by
    by_cases hall : ∃ z₀ : Circle, γ z₀ = c
    · obtain ⟨z₀, hz₀⟩ := hall
      have hSeq : S = {z₀}ᶜ := by
        ext z
        simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
        constructor
        · intro hne heq; exact hne (heq ▸ hz₀)
        · intro hne heq; exact hne (hγ.injective (heq.trans hz₀.symm))
      rw [hSeq]
      exact (Circle.isPathConnected_compl_singleton z₀).isConnected
    · push Not at hall
      have hSeq : S = Set.univ := by
        ext z; simp [S, hall z]
      rw [hSeq]
      exact isConnected_univ
  have hdiag : ∃ z ∈ S, (u z) ^ 2 = r ^ 2 * (v z) ^ 2 := by
    by_contra hno
    push Not at hno
    let f : Circle → ℝ := fun z => (u z) ^ 2 - r ^ 2 * (v z) ^ 2
    have hcont_f : Continuous f := by
      dsimp [f]; fun_prop
    have hf_ne : ∀ z ∈ S, f z ≠ 0 := fun z hz h0 => hno z hz (sub_eq_zero.mp h0)
    obtain ⟨z₁, hz₁⟩ := hSne
    rcases lt_or_gt_of_ne (hf_ne z₁ hz₁) with hlt | hgt
    · have hall_neg : ∀ z ∈ S, f z < 0 := by
        intro z hz
        rcases lt_or_gt_of_ne (hf_ne z hz) with hlt' | hgt'
        · exact hlt'
        · obtain ⟨z', hz', hfz'⟩ := exists_zero_of_isConnected hSconn hcont_f hz₁ hz hlt hgt'
          exact absurd hfz' (hf_ne z' hz')
      have hv_ne : ∀ z ∈ S, v z ≠ 0 := by
        intro z hz hv0
        have hfz := hall_neg z hz
        have : (u z) ^ 2 < 0 := by
          dsimp [f] at hfz; rw [hv0] at hfz; nlinarith
        nlinarith [sq_nonneg (u z)]
      obtain ⟨z₂, hu2, hv2⟩ := href_x z₁
      have hz₂ : z₂ ∈ S := by
        intro h2
        have hv20 : v z₂ = 0 := ((huv_eq_zero z₂).mpr h2).2
        have hv10 : v z₁ = 0 := by
          have : v z₂ = -(v z₁) := hv2
          linarith
        exact hv_ne z₁ hz₁ hv10
      rcases lt_or_gt_of_ne (hv_ne z₁ hz₁) with hv1_lt | hv1_gt
      · have hv2_gt : 0 < v z₂ := by
          have : v z₂ = -(v z₁) := hv2
          linarith
        obtain ⟨z₃, hz₃, hv3⟩ := exists_zero_of_isConnected hSconn hcont_v hz₁ hz₂ hv1_lt hv2_gt
        exact hv_ne z₃ hz₃ hv3
      · have hv2_lt : v z₂ < 0 := by
          have : v z₂ = -(v z₁) := hv2
          linarith
        obtain ⟨z₃, hz₃, hv3⟩ := exists_zero_of_isConnected hSconn hcont_v hz₂ hz₁ hv2_lt hv1_gt
        exact hv_ne z₃ hz₃ hv3
    · have hall_pos : ∀ z ∈ S, 0 < f z := by
        intro z hz
        rcases lt_or_gt_of_ne (hf_ne z hz) with hlt' | hgt'
        · obtain ⟨z', hz', hfz'⟩ := exists_zero_of_isConnected hSconn hcont_f hz hz₁ hlt' hgt
          exact absurd hfz' (hf_ne z' hz')
        · exact hgt'
      have hu_ne : ∀ z ∈ S, u z ≠ 0 := by
        intro z hz hu0
        have hfz := hall_pos z hz
        have : 0 < -(r ^ 2 * (v z) ^ 2) := by
          dsimp [f] at hfz; rw [hu0] at hfz; nlinarith
        nlinarith [sq_nonneg (r * v z)]
      obtain ⟨z₂, hu2, hv2⟩ := href_y z₁
      have hz₂ : z₂ ∈ S := by
        intro h2
        have hu20 : u z₂ = 0 := ((huv_eq_zero z₂).mpr h2).1
        have hu10 : u z₁ = 0 := by
          have : u z₂ = -(u z₁) := hu2
          linarith
        exact hu_ne z₁ hz₁ hu10
      rcases lt_or_gt_of_ne (hu_ne z₁ hz₁) with hu1_lt | hu1_gt
      · have hu2_gt : 0 < u z₂ := by
          have : u z₂ = -(u z₁) := hu2
          linarith
        obtain ⟨z₃, hz₃, hu3⟩ := exists_zero_of_isConnected hSconn hcont_u hz₁ hz₂ hu1_lt hu2_gt
        exact hu_ne z₃ hz₃ hu3
      · have hu2_lt : u z₂ < 0 := by
          have : u z₂ = -(u z₁) := hu2
          linarith
        obtain ⟨z₃, hz₃, hu3⟩ := exists_zero_of_isConnected hSconn hcont_u hz₂ hz₁ hu2_lt hu1_gt
        exact hu_ne z₃ hz₃ hu3
  obtain ⟨t₁, ht₁S, hsq⟩ := hdiag
  have hb_ne : v t₁ ≠ 0 := by
    intro hv0
    have hu0 : u t₁ = 0 := sq_eq_zero_iff.mp (by rw [hsq, hv0]; ring)
    exact ht₁S ((huv_eq_zero t₁).mp ⟨hu0, hv0⟩)
  obtain ⟨t₂, hu2, hv2⟩ := href_y t₁
  obtain ⟨t₃, hu3, hv3⟩ := href_x t₂
  obtain ⟨t₄, hu4, hv4⟩ := href_x t₁
  let p : Circle → EuclideanSpace ℝ (Fin 2) := fun z => WithLp.toLp 2 ![u z, v z]
  have hp_rect : IsRectangle (p t₁) (p t₂) (p t₃) (p t₄) r := by
    refine isRectangle_of_coords (p t₁) (p t₂) (p t₃) (p t₄) r hr ?_ ?_ ?_ ?_
    · ext i; fin_cases i
      · change u t₁ + u t₃ = u t₂ + u t₄; linarith
      · change v t₁ + v t₃ = v t₂ + v t₄; linarith
    · intro heq
      have h1 : v t₂ = v t₃ := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) heq
      have ev2 : v t₂ = v t₁ := hv2
      have ev3 : v t₃ = -(v t₂) := hv3
      exact hb_ne (by linarith)
    · rw [dist_sq_fin2, dist_sq_fin2]
      change (u t₁ - u t₂) ^ 2 + (v t₁ - v t₂) ^ 2 =
        r ^ 2 * ((u t₂ - u t₃) ^ 2 + (v t₂ - v t₃) ^ 2)
      have eu2 : u t₂ = -(u t₁) := hu2
      have ev2 : v t₂ = v t₁ := hv2
      have eu3 : u t₃ = -(u t₁) := by linarith
      have ev3 : v t₃ = -(v t₁) := by linarith
      rw [eu2, ev2, eu3, ev3]
      linear_combination 4 * hsq
    · rw [dist_sq_fin2, dist_sq_fin2]
      change (u t₁ - u t₃) ^ 2 + (v t₁ - v t₃) ^ 2 = (u t₂ - u t₄) ^ 2 + (v t₂ - v t₄) ^ 2
      have eu2 : u t₂ = -(u t₁) := hu2
      have ev2 : v t₂ = v t₁ := hv2
      have eu3 : u t₃ = -(u t₁) := by linarith
      have ev3 : v t₃ = -(v t₁) := by linarith
      have eu4 : u t₄ = u t₁ := hu4
      have ev4 : v t₄ = -(v t₁) := hv4
      rw [eu2, ev2, eu3, ev3, eu4, ev4]
      ring
  have hinv : ∀ z : Circle,
      WithLp.toLp 2 ![c 0 + (Real.cos θ * p z 0 - Real.sin θ * p z 1),
        c 1 + (Real.sin θ * p z 0 + Real.cos θ * p z 1)] = γ z := by
    intro z
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    ext i; fin_cases i
    · change c 0 + (Real.cos θ * u z - Real.sin θ * v z) = γ z 0
      dsimp [u, v]
      linear_combination (γ z 0 - c 0) * hcs
    · change c 1 + (Real.sin θ * u z + Real.cos θ * v z) = γ z 1
      dsimp [u, v]
      linear_combination (γ z 1 - c 1) * hcs
  refine ⟨t₁, t₂, t₃, t₄, ?_⟩
  have hrot_rect := isRectangle_of_rigid_motion c θ hp_rect
  rwa [hinv t₁, hinv t₂, hinv t₃, hinv t₄] at hrot_rect
