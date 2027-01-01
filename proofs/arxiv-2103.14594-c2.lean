import OMAStatements.S_arxiv_2103_14594_c2
import Mathlib

namespace CommAux
open OMA.S_arxiv_2103_14594_c2

/-- the four entries of an element of `Γ(2)` -/
lemma gam_entries {g : SL} (h : g ∈ Gam) : ∃ i j k l : ℤ, g 0 0 = 1 + 2 * i ∧ g 0 1 = 2 * j ∧
    g 1 0 = 2 * k ∧ g 1 1 = 1 + 2 * l ∧ i + l + 2 * i * l = 2 * (j * k) := by
  rw [CongruenceSubgroup.Gamma_mem] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : ((g 0 0 - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [h1]; ring
  have e4 : ((g 1 1 - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [h4]; ring
  obtain ⟨i, hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 e1
  obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h3
  obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 e4
  push_cast at hi hj hk hl
  have hd := Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)
  rw [g.det_coe] at hd
  have a1 : g 0 0 = 1 + 2 * i := by linarith
  have a4 : g 1 1 = 1 + 2 * l := by linarith
  refine ⟨i, j, k, l, a1, hj, hk, a4, ?_⟩
  rw [a1, hj, hk, a4] at hd
  linarith

lemma comm_mat (X Y : SL) : ((comm X Y : SL) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![X 0 0, X 0 1; X 1 0, X 1 1] * !![Y 0 0, Y 0 1; Y 1 0, Y 1 1] *
    !![X 1 1, -X 0 1; -X 1 0, X 0 0] * !![Y 1 1, -Y 0 1; -Y 1 0, Y 0 0] := by
  have h0 : comm X Y = X * Y * X⁻¹ * Y⁻¹ := rfl
  rw [h0]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  rw [← Matrix.eta_fin_two (X : Matrix (Fin 2) (Fin 2) ℤ), ← Matrix.eta_fin_two (Y : Matrix (Fin 2) (Fin 2) ℤ)]

/-- elements congruent to the commutator subgroup modulo 16 -/
def K16 : Subgroup SL where
  carrier := {g | ∃ a b c d : ℤ, g 0 0 = 1 + 4 * a ∧ g 0 1 = 8 * (a + 2 * b) ∧ g 1 0 = 8 * (a + 2 * c) ∧
    g 1 1 = 1 + 4 * d}
  one_mem' := ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro g h ⟨a, b, c, d, h1, h2, h3, h4⟩ ⟨a', b', c', d', k1, k2, k3, k4⟩
    have hd := Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)
    have hd' := Matrix.det_fin_two (h : Matrix (Fin 2) (Fin 2) ℤ)
    rw [Matrix.SpecialLinearGroup.det_coe, h1, h2, h3, h4] at hd
    rw [Matrix.SpecialLinearGroup.det_coe, k1, k2, k3, k4] at hd'
    have sd : a + d = 2 * (8 * (a + 2 * b) * (a + 2 * c) - 2 * a * d) := by linarith
    have sd' : a' + d' = 2 * (8 * (a' + 2 * b') * (a' + 2 * c') - 2 * a' * d') := by linarith
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, h2, h3, h4, k1, k2, k3, k4]
    refine ⟨a + a' + 4 * a * a' + 16 * (a + 2 * b) * (a' + 2 * c'), b + b' + 2 * a * (a' + 2 * b')
        + 2 * (a + 2 * b) * d' - 2 * a * a' - 8 * (a + 2 * b) * (a' + 2 * c'),
      c + c' + 2 * (a + 2 * c) * a' + 2 * d * (a' + 2 * c') - 2 * a * a' - 8 * (a + 2 * b) * (a' + 2 * c'),
      d + d' + 4 * d * d' + 16 * (a + 2 * c) * (a' + 2 * b'), by ring, by ring, by ring, by ring⟩
  inv_mem' := by
    rintro g ⟨a, b, c, d, h1, h2, h3, h4⟩
    have hd := Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)
    rw [Matrix.SpecialLinearGroup.det_coe, h1, h2, h3, h4] at hd
    have sd : d = -a + 2 * (8 * (a + 2 * b) * (a + 2 * c) - 2 * a * d) := by linarith
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    refine ⟨d, -b - (8 * (a + 2 * b) * (a + 2 * c) - 2 * a * d),
      -c - (8 * (a + 2 * b) * (a + 2 * c) - 2 * a * d), a, by simpa using h4, ?_, ?_, by simpa using h1⟩
    · have : -(g 0 1) = 8 * (d + 2 * (-b - (8 * (a + 2 * b) * (a + 2 * c) - 2 * a * d))) := by
        rw [h2]; linarith
      simpa using this
    · have : -(g 1 0) = 8 * (d + 2 * (-c - (8 * (a + 2 * b) * (a + 2 * c) - 2 * a * d))) := by
        rw [h3]; linarith
      simpa using this

lemma parity (N : ℤ) (h : (N : ZMod 2) = 0) : ∃ m, N = 2 * m := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd N 2).1 h
  exact ⟨m, by simpa using hm⟩

lemma comm_K16 : ⁅Gam, Gam⁆ ≤ K16 := by
  rw [Subgroup.commutator_le]
  intro X hX Y hY
  change X * Y * X⁻¹ * Y⁻¹ ∈ K16
  obtain ⟨i, j, k, l, x1, x2, x3, x4, hx⟩ := gam_entries hX
  obtain ⟨i', j', k', l', y1, y2, y3, y4, hy⟩ := gam_entries hY
  have hm := comm_mat X Y
  rw [x1, x2, x3, x4, y1, y2, y3, y4] at hm
  -- half of `i - l`
  obtain ⟨e, he⟩ : ∃ e, e = j * k - i * l - l := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = j' * k' - i' * l' - l' := ⟨_, rfl⟩
  have hi : i = l + 2 * e := by rw [he]; linarith
  have hi' : i' = l' + 2 * e' := by rw [he']; linarith
  have e2 : (e : ZMod 2) = j * k := by
    have h1 := congrArg (fun z : ℤ => (z : ZMod 2)) he
    have h2 := congrArg (fun z : ℤ => (z : ZMod 2)) hi
    have two : (2 : ZMod 2) = 0 := rfl
    push_cast at h1 h2
    rw [two, zero_mul, add_zero] at h2
    rw [h1, h2]
    generalize (l : ZMod 2) = a; generalize (j : ZMod 2) = b; generalize (k : ZMod 2) = c
    revert a b c; decide
  have e2' : (e' : ZMod 2) = j' * k' := by
    have h1 := congrArg (fun z : ℤ => (z : ZMod 2)) he'
    have h2 := congrArg (fun z : ℤ => (z : ZMod 2)) hi'
    have two : (2 : ZMod 2) = 0 := rfl
    push_cast at h1 h2
    rw [two, zero_mul, add_zero] at h2
    rw [h1, h2]
    generalize (l' : ZMod 2) = a; generalize (j' : ZMod 2) = b; generalize (k' : ZMod 2) = c
    revert a b c; decide
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = j * k' - j' * k := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = j' * e - j * e' := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = k * e' - k' * e := ⟨_, rfl⟩
  have tw : (2 : ZMod 2) = 0 := rfl
  have hmem : (X * Y * X⁻¹ * Y⁻¹ : SL) = comm X Y := rfl
  rw [hmem]
  clear he he'
  subst hi hi'
  -- entries of `[X,Y] = 1 + (XY - YX)(YX)⁻¹`
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + 2 * (l' + 2 * e')) * j + j' * (1 + 2 * l) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = k' * (1 + 2 * (l + 2 * e)) + (1 + 2 * l') * k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = 4 * k' * j + (1 + 2 * l') * (1 + 2 * l) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 + 2 * (l' + 2 * e')) * (1 + 2 * (l + 2 * e)) + 4 * j' * k := ⟨_, rfl⟩
  have z00 : (comm X Y) 0 0 = 1 + 4 * (δ * u - 4 * β * R) := by
    have := congrFun (congrFun hm 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    rw [this, hδ, hβ, hu, hR]
    linear_combination (2 + 4 * (l' + 2 * e' + l' + 2 * (l' + 2 * e') * l' - 2 * (j' * k'))) * hx + 2 * hy
  have z01 : (comm X Y) 0 1 = 8 * (-δ * P + β * v) := by
    have := congrFun (congrFun hm 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    rw [this, hδ, hβ, hv, hP]; ring
  have z10 : (comm X Y) 1 0 = 8 * (γ * u + δ * R) := by
    have := congrFun (congrFun hm 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    rw [this, hδ, hγ, hu, hR]; ring
  have z11 : (comm X Y) 1 1 = 1 + 4 * (-4 * γ * P - δ * v) := by
    have := congrFun (congrFun hm 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    rw [this, hδ, hγ, hv, hP]
    linear_combination (2 + 4 * (l' + 2 * e' + l' + 2 * (l' + 2 * e') * l' - 2 * (j' * k'))) * hx + 2 * hy
  have four : (4 : ZMod 2) = 0 := rfl
  have p1 : (((-δ * P + β * v) - (δ * u - 4 * β * R) : ℤ) : ZMod 2) = 0 := by
    rw [hδ, hβ, hP, hu, hv]
    push_cast
    rw [e2, e2', tw, four]
    generalize (l : ZMod 2) = a1; generalize (l' : ZMod 2) = a2
    generalize (j : ZMod 2) = a3; generalize (j' : ZMod 2) = a4
    generalize (k : ZMod 2) = a5; generalize (k' : ZMod 2) = a6
    generalize (R : ZMod 2) = a7
    clear * -
    revert a1 a2 a3 a4 a5 a6 a7; decide
  have p2 : (((γ * u + δ * R) - (δ * u - 4 * β * R) : ℤ) : ZMod 2) = 0 := by
    rw [hδ, hγ, hR, hu]
    push_cast
    rw [e2, e2', tw, four]
    generalize (l : ZMod 2) = a1; generalize (l' : ZMod 2) = a2
    generalize (j : ZMod 2) = a3; generalize (j' : ZMod 2) = a4
    generalize (k : ZMod 2) = a5; generalize (k' : ZMod 2) = a6
    generalize (β : ZMod 2) = a7
    clear * -
    revert a1 a2 a3 a4 a5 a6 a7; decide
  obtain ⟨m1, hm1⟩ := parity _ p1
  obtain ⟨m2, hm2⟩ := parity _ p2
  exact ⟨δ * u - 4 * β * R, m1, m2, -4 * γ * P - δ * v, z00, by rw [z01]; linarith, by rw [z10]; linarith, z11⟩

lemma tr_eq (g : SL) : tr g = g 0 0 + g 1 1 := Matrix.trace_fin_two _

lemma mod256 {g : SL} (h : g ∈ K16) : tr g % 256 ∈ ({2, 18, 66, 146} : Finset ℤ) := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := h
  have hd := Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)
  rw [Matrix.SpecialLinearGroup.det_coe, h1, h2, h3, h4] at hd
  have sd : a + d = 16 * ((a + 2 * b) * (a + 2 * c)) - 4 * a * d := by linarith
  have ht : tr g = 2 + 16 * (4 * ((a + 2 * b) * (a + 2 * c)) - a * d) := by rw [tr_eq, h1, h4]; linarith
  obtain ⟨U, hU⟩ : ∃ U, U = 4 * ((a + 2 * b) * (a + 2 * c)) - a * d := ⟨_, rfl⟩
  rw [ht, ← hU]
  have key : (U : ZMod 16) = 0 ∨ (U : ZMod 16) = 1 ∨ (U : ZMod 16) = 4 ∨ (U : ZMod 16) = 9 := by
    have k1 : ∀ a d : ZMod 16, a + d = -4 * a * d → ∀ q : ZMod 16, (4 * q = 4 * a * a ∨ 4 * q = 4 * a * a + 8 * a) →
        4 * q - a * d = 0 ∨ 4 * q - a * d = 1 ∨ 4 * q - a * d = 4 ∨ 4 * q - a * d = 9 := by
      decide +kernel
    have k2 : ∀ a b c : ZMod 16, 4 * ((a + 2 * b) * (a + 2 * c)) = 4 * a * a ∨
        4 * ((a + 2 * b) * (a + 2 * c)) = 4 * a * a + 8 * a := by decide +kernel
    have s1 := congrArg (fun z : ℤ => (z : ZMod 16)) sd
    push_cast at s1
    have sixteen : (16 : ZMod 16) = 0 := rfl
    rw [sixteen, zero_mul, zero_sub] at s1
    rw [hU]; push_cast
    exact k1 a d (by rw [s1]; ring) _ (k2 a b c)
  have conv : ∀ n : ℤ, (U : ZMod 16) = (n : ZMod 16) → U % 16 = n % 16 := fun n hn =>
    (ZMod.intCast_eq_intCast_iff' U n 16).1 hn
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases key with h | h | h | h
  · have := conv 0 (by rw [h]; rfl); omega
  · have := conv 1 (by rw [h]; rfl); omega
  · have := conv 4 (by rw [h]; rfl); omega
  · have := conv 9 (by rw [h]; rfl); omega

/-- elements whose image modulo 3 lies in the quaternion group -/
def good (a b c d : ZMod 3) : Prop :=
  a * d - b * c = 1 ∧ (a + d = 0 ∨ (b = 0 ∧ c = 0))

instance (a b c d : ZMod 3) : Decidable (good a b c d) := by unfold good; infer_instance

lemma good_mul : ∀ a b c d a' b' c' d' : ZMod 3, good a b c d → good a' b' c' d' →
    good (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by decide +kernel

lemma good_comm : ∀ a b c d a' b' c' d' : ZMod 3, a * d - b * c = 1 → a' * d' - b' * c' = 1 →
    good (((a * a' + b * c') * d - (a * b' + b * d') * c) * d' - (-(a * a' + b * c') * b + (a * b' + b * d') * a) * c')
      (-((a * a' + b * c') * d - (a * b' + b * d') * c) * b' + (-(a * a' + b * c') * b + (a * b' + b * d') * a) * a')
      (((c * a' + d * c') * d - (c * b' + d * d') * c) * d' - (-(c * a' + d * c') * b + (c * b' + d * d') * a) * c')
      (-((c * a' + d * c') * d - (c * b' + d * d') * c) * b' + (-(c * a' + d * c') * b + (c * b' + d * d') * a) * a') := by
  decide +kernel

lemma det3 (g : SL) : ((g 0 0 : ℤ) : ZMod 3) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (g 1 0 : ℤ) = 1 := by
  have hd := Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)
  rw [Matrix.SpecialLinearGroup.det_coe] at hd
  have := congrArg (fun z : ℤ => (z : ZMod 3)) hd
  push_cast at this
  exact this.symm

def K3 : Subgroup SL where
  carrier := {g | good (g 0 0 : ℤ) (g 0 1 : ℤ) (g 1 0 : ℤ) (g 1 1 : ℤ)}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_one]
    simp [good]
  mul_mem' := by
    intro g h hg hh
    have := good_mul _ _ _ _ _ _ _ _ hg hh
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    exact this
  inv_mem' := by
    intro g hg
    obtain ⟨h1, h2⟩ := hg
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    refine ⟨?_, ?_⟩
    · simp; linear_combination h1
    · rcases h2 with h2 | ⟨h2, h3⟩
      · left; simp; rw [add_comm]; exact h2
      · right; simp; exact ⟨by simpa using h2, by simpa using h3⟩

lemma comm_K3 : ⁅Gam, Gam⁆ ≤ K3 := by
  rw [Subgroup.commutator_le]
  intro X _ Y _
  change X * Y * X⁻¹ * Y⁻¹ ∈ K3
  have hmem : (X * Y * X⁻¹ * Y⁻¹ : SL) = comm X Y := rfl
  rw [hmem]
  have := good_comm _ _ _ _ _ _ _ _ (det3 X) (det3 Y)
  have hm := comm_mat X Y
  have e : ∀ i j, (comm X Y) i j = (!![X 0 0, X 0 1; X 1 0, X 1 1] * !![Y 0 0, Y 0 1; Y 1 0, Y 1 1] *
    !![X 1 1, -X 0 1; -X 1 0, X 0 0] * !![Y 1 1, -Y 0 1; -Y 1 0, Y 0 0] : Matrix (Fin 2) (Fin 2) ℤ) i j :=
    fun i j => congrFun (congrFun hm i) j
  change good _ _ _ _
  rw [e, e, e, e]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  convert! this using 1 <;> ring

lemma mod9 {g : SL} (h : g ∈ K3) : tr g % 9 ∈ ({0, 2, 3, 6, 7} : Finset ℤ) := by
  obtain ⟨h1, h2⟩ := h
  have hd := Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)
  rw [Matrix.SpecialLinearGroup.det_coe] at hd
  rw [tr_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h2 with h2 | ⟨h2, h3⟩
  · have : ((g 0 0 + g 1 1 : ℤ) : ZMod 3) = 0 := by push_cast; exact h2
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 this
    omega
  · obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h2
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h3
    push_cast at hx hy
    rw [hx, hy] at hd
    generalize g 0 0 = a at *
    generalize g 1 1 = d at *
    have had : a * d = 1 + 9 * (x * y) := by linarith
    have hmod : (a * d) % 9 = 1 := by rw [had]; omega
    have a1 : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨
      a % 9 = 7 ∨ a % 9 = 8 := by omega
    have d1 : d % 9 = 0 ∨ d % 9 = 1 ∨ d % 9 = 2 ∨ d % 9 = 3 ∨ d % 9 = 4 ∨ d % 9 = 5 ∨ d % 9 = 6 ∨
      d % 9 = 7 ∨ d % 9 = 8 := by omega
    rw [Int.mul_emod] at hmod
    rcases a1 with h | h | h | h | h | h | h | h | h <;> rcases d1 with k | k | k | k | k | k | k | k | k <;>
      rw [h, k] at hmod <;> omega

/-- descent for the Markoff type equation, `x ≤ y ≤ z ≤ n` -/
lemma descent (k : ℤ) (hk : 0 < k) : ∀ n : ℕ, ∀ x y z : ℤ, 0 < x → x ≤ y → y ≤ z → z ≤ n →
    x % 4 = 2 → y % 4 = 2 → z % 4 = 2 → x ^ 2 + y ^ 2 + z ^ 2 - x * y * z = k →
    (∃ a : ℤ, k = 16 * a ^ 2 + 4) ∨
      ∃ u v w : ℤ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u % 4 = 2 ∧ v % 4 = 2 ∧ w % 4 = 2 ∧
        k = u ^ 2 + v ^ 2 + w ^ 2 + u * v * w := by
  intro n
  induction n with
  | zero => intro x y z h1 h2 h3 h4; push_cast at h4; omega
  | succ n ih =>
    intro x y z h1 h2 h3 h4 hx hy hz h
    by_cases hx2 : x = 2
    · left
      subst hx2
      refine ⟨(z - y) / 4, ?_⟩
      obtain ⟨a, ha⟩ : ∃ a, z - y = 4 * a := ⟨(z - y) / 4, by omega⟩
      have hz' : z = y + 4 * a := by linarith
      rw [ha, Int.mul_ediv_cancel_left _ (by norm_num), ← h, hz']; ring
    have hx6 : 6 ≤ x := by omega
    obtain ⟨z', hz'⟩ : ∃ z', z' = x * y - z := ⟨_, rfl⟩
    have heq : x ^ 2 + y ^ 2 + z' ^ 2 - x * y * z' = k := by rw [hz', ← h]; ring
    have hmod : z' % 4 = 2 := by
      have : (x * y) % 4 = 0 := by rw [Int.mul_emod, hx, hy]; rfl
      omega
    rcases lt_or_gt_of_ne (show z' ≠ 0 by omega) with hneg | hpos
    · right
      exact ⟨x, y, -z', h1, by linarith, by linarith, hx, hy, by omega, by rw [← heq]; ring⟩
    · have hyz : y < z := by
        rcases h3.lt_or_eq with h5 | h5
        · exact h5
        · exfalso; subst h5; nlinarith [mul_pos (h1.trans_le h2) (h1.trans_le h2)]
      have hlt : z' < z := by
        by_contra hge
        push Not at hge
        have h5 : 2 * z ≤ x * y := by linarith
        have h6 : 0 ≤ (z - y) * (x * y - y - z) := by
          apply mul_nonneg (by linarith)
          nlinarith
        have h7 : 0 < y := by linarith
        nlinarith [mul_pos h7 h7, mul_nonneg (sub_nonneg.2 hx6) (mul_pos h7 h7).le]
      have hn : z ≤ n + 1 := by exact_mod_cast h4
      rcases le_total z' x with h5 | h5
      · exact ih z' x y hpos h5 h2 (by linarith [Int.lt_add_one_iff.1 (hyz.trans_le hn)]) hmod hx hy
          (by rw [← heq]; ring)
      · rcases le_total z' y with h6 | h6
        · exact ih x z' y h1 h5 h6 (by linarith [Int.lt_add_one_iff.1 (hyz.trans_le hn)]) hx hmod hy
            (by rw [← heq]; ring)
        · exact ih x y z' h1 h2 h6 (by linarith [Int.lt_add_one_iff.1 (hlt.trans_le hn)]) hx hy hmod heq

lemma markoff (k : ℤ) (hk : 0 < k) (x y z : ℤ) (hx : x % 4 = 2) (hy : y % 4 = 2) (hz : z % 4 = 2)
    (h : x ^ 2 + y ^ 2 + z ^ 2 - x * y * z = k) :
    (∃ a : ℤ, k = 16 * a ^ 2 + 4) ∨
      ∃ u v w : ℤ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u % 4 = 2 ∧ v % 4 = 2 ∧ w % 4 = 2 ∧
        k = u ^ 2 + v ^ 2 + w ^ 2 + u * v * w := by
  have pos : ∀ x y z : ℤ, 0 < x → 0 < y → 0 < z → x % 4 = 2 → y % 4 = 2 → z % 4 = 2 →
      x ^ 2 + y ^ 2 + z ^ 2 - x * y * z = k → (∃ a : ℤ, k = 16 * a ^ 2 + 4) ∨
      ∃ u v w : ℤ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u % 4 = 2 ∧ v % 4 = 2 ∧ w % 4 = 2 ∧
        k = u ^ 2 + v ^ 2 + w ^ 2 + u * v * w := by
    intro x y z px py pz hx hy hz h
    have D := descent k hk (x + y + z).toNat
    have hn : ((x + y + z).toNat : ℤ) = x + y + z := Int.toNat_of_nonneg (by linarith)
    rw [hn] at D
    rcases le_total x y with a | a <;> rcases le_total y z with b | b <;> rcases le_total x z with c | c
    · exact D x y z px a b (by linarith) hx hy hz h
    · exact D x y z px a b (by linarith) hx hy hz h
    · exact D x z y px c b (by linarith) hx hz hy (by rw [← h]; ring)
    · exact D z x y pz c a (by linarith) hz hx hy (by rw [← h]; ring)
    · exact D y x z py a c (by linarith) hy hx hz (by rw [← h]; ring)
    · exact D y z x py b c (by linarith) hy hz hx (by rw [← h]; ring)
    · exact D z y x pz b a (by linarith) hz hy hx (by rw [← h]; ring)
    · exact D z y x pz b a (by linarith) hz hy hx (by rw [← h]; ring)
  have m : ∀ t : ℤ, t % 4 = 2 → -t % 4 = 2 := fun t ht => by omega
  rcases lt_or_gt_of_ne (show x ≠ 0 by omega) with a | a <;>
    rcases lt_or_gt_of_ne (show y ≠ 0 by omega) with b | b <;>
    rcases lt_or_gt_of_ne (show z ≠ 0 by omega) with c | c
  · exact Or.inr ⟨-x, -y, -z, by linarith, by linarith, by linarith, m x hx, m y hy, m z hz, by rw [← h]; ring⟩
  · exact pos (-x) (-y) z (by linarith) (by linarith) c (m x hx) (m y hy) hz (by rw [← h]; ring)
  · exact pos (-x) y (-z) (by linarith) b (by linarith) (m x hx) hy (m z hz) (by rw [← h]; ring)
  · exact Or.inr ⟨-x, y, z, by linarith, b, c, m x hx, hy, hz, by rw [← h]; ring⟩
  · exact pos x (-y) (-z) a (by linarith) (by linarith) hx (m y hy) (m z hz) (by rw [← h]; ring)
  · exact Or.inr ⟨x, -y, z, a, by linarith, c, hx, m y hy, hz, by rw [← h]; ring⟩
  · exact Or.inr ⟨x, y, -z, a, b, by linarith, hx, hy, m z hz, by rw [← h]; ring⟩
  · exact pos x y z a b c hx hy hz h

lemma tr_mod4 {g : SL} (h : g ∈ Gam) : tr g % 4 = 2 := by
  obtain ⟨i, j, k, l, h1, h2, h3, h4, hx⟩ := gam_entries h
  rw [tr_eq, h1, h4]
  have : i + l = 2 * (j * k - i * l) := by linarith
  omega

/-- Fricke's identity -/
lemma fricke (X Y : SL) : tr (comm X Y) + 2 = tr X ^ 2 + tr Y ^ 2 + tr (X * Y) ^ 2 - tr X * tr Y * tr (X * Y) := by
  have dX := Matrix.det_fin_two (X : Matrix (Fin 2) (Fin 2) ℤ)
  have dY := Matrix.det_fin_two (Y : Matrix (Fin 2) (Fin 2) ℤ)
  rw [Matrix.SpecialLinearGroup.det_coe] at dX dY
  have hm := comm_mat X Y
  have e : ∀ i j, (comm X Y) i j = (!![X 0 0, X 0 1; X 1 0, X 1 1] * !![Y 0 0, Y 0 1; Y 1 0, Y 1 1] *
    !![X 1 1, -X 0 1; -X 1 0, X 0 0] * !![Y 1 1, -Y 0 1; -Y 1 0, Y 0 0] : Matrix (Fin 2) (Fin 2) ℤ) i j :=
    fun i j => congrFun (congrFun hm i) j
  rw [tr_eq, tr_eq, tr_eq, tr_eq, e, e]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  generalize X 0 0 = a at *; generalize X 0 1 = b at *; generalize X 1 0 = c at *; generalize X 1 1 = d at *
  generalize Y 0 0 = p at *; generalize Y 0 1 = q at *; generalize Y 1 0 = r at *; generalize Y 1 1 = s at *
  linear_combination (-(p^2 + 2*p*s + s^2 - 2)) * dX + (-(a^2 + 2*b*c + d^2)) * dY

lemma one_comm {t : ℤ} (ht : -2 < t) (h : OneComm t) : (∃ a : ℤ, t = 16 * a ^ 2 + 2) ∨
      ∃ u v w : ℤ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u % 4 = 2 ∧ v % 4 = 2 ∧ w % 4 = 2 ∧
        t + 2 = u ^ 2 + v ^ 2 + w ^ 2 + u * v * w := by
  obtain ⟨X, hX, Y, hY, rfl⟩ := h
  rcases markoff _ (by linarith) _ _ _ (tr_mod4 hX) (tr_mod4 hY) (tr_mod4 (mul_mem hX hY))
    (fricke X Y).symm with ⟨a, ha⟩ | h
  · exact Or.inl ⟨a, by linarith⟩
  · exact Or.inr h

lemma not_1554 : ¬ OneComm 1554 := by
  intro h
  rcases one_comm (by norm_num) h with ⟨a, ha⟩ | ⟨u, v, w, hu, hv, hw, mu, mv, mw, h⟩
  · have h1 : a ^ 2 = 97 := by linarith
    have h2 : a < 10 := by nlinarith
    have h3 : -10 < a := by nlinarith
    interval_cases a <;> omega
  · obtain ⟨p, hp⟩ : ∃ p, u = 4 * p + 2 := ⟨u / 4, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, v = 4 * q + 2 := ⟨v / 4, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, w = 4 * r + 2 := ⟨w / 4, by omega⟩
    have huv := mul_pos (mul_pos hu hv) hw
    have b1 : u < 40 := by nlinarith
    have b2 : v < 40 := by nlinarith
    have b3 : w < 40 := by nlinarith
    have c : ∀ p ∈ Finset.Icc (0 : ℤ) 9, ∀ q ∈ Finset.Icc (0 : ℤ) 9, ∀ r ∈ Finset.Icc (0 : ℤ) 9,
        (4 * p + 2) ^ 2 + (4 * q + 2) ^ 2 + (4 * r + 2) ^ 2 + (4 * p + 2) * (4 * q + 2) * (4 * r + 2) ≠ 1556 := by
      decide +kernel
    refine c p (Finset.mem_Icc.2 (by omega)) q (Finset.mem_Icc.2 (by omega)) r (Finset.mem_Icc.2 (by omega)) ?_
    rw [← hp, ← hq, ← hr]; linarith

lemma two_mem {t : ℤ} (h : TwoComm t) : ∃ g ∈ ⁅Gam, Gam⁆, tr g = t := by
  obtain ⟨X, hX, Y, hY, Z, hZ, W, hW, h⟩ := h
  exact ⟨_, mul_mem (Subgroup.commutator_mem_commutator hX hY) (Subgroup.commutator_mem_commutator hZ hW), h⟩


lemma wm750 : TwoComm (-750) :=
  ⟨(⟨!![5, -2; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![9, 4; 2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma wm702 : TwoComm (-702) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![9, -4; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma wm510 : TwoComm (-510) :=
  ⟨(⟨!![5, -2; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 6; -2, -11], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma wm366 : TwoComm (-366) :=
  ⟨(⟨!![-3, 2; 4, -3], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![9, 4; 2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma wm254 : TwoComm (-254) :=
  ⟨(⟨!![5, -2; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![5, 2; 2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma wm110 : TwoComm (-110) :=
  ⟨(⟨!![5, -2; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![-3, 2; 4, -3], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w2 : TwoComm (2) :=
  ⟨(⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w18 : TwoComm (18) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w66 : TwoComm (66) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 4, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w146 : TwoComm (146) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 6, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w258 : TwoComm (258) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 8, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w322 : TwoComm (322) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w402 : TwoComm (402) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![-7, 2; 10, -3], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w578 : TwoComm (578) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![5, -2; -12, 5], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w786 : TwoComm (786) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![-3, 2; -14, 9], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w834 : TwoComm (834) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![5, -2; -12, 5], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![9, -2; 14, -3], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w1026 : TwoComm (1026) :=
  ⟨(⟨!![1, -4; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 8, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w1042 : TwoComm (1042) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; -2, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 4, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w1170 : TwoComm (1170) :=
  ⟨(⟨!![-3, 2; 4, -3], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![-7, -10; -2, -3], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w1298 : TwoComm (1298) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![5, -2; 18, -7], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩

lemma w1554 : TwoComm (1554) :=
  ⟨(⟨!![1, 2; 0, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![1, 0; -4, 1], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![-3, 10; 2, -7], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), (⟨!![5, 12; 2, 5], by decide⟩ : SL), CongruenceSubgroup.Gamma_mem.2 (by decide), by decide +kernel⟩


end CommAux

open CommAux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14594_c2.main := by
  have cond := fun (g : OMA.S_arxiv_2103_14594_c2.SL) (hg : g ∈ ⁅OMA.S_arxiv_2103_14594_c2.Gam, OMA.S_arxiv_2103_14594_c2.Gam⁆) =>
    And.intro (mod256 (comm_K16 hg)) (mod9 (comm_K3 hg))
  refine ⟨cond, ?_, fun t ht h => one_comm ht h, two_mem w1554, not_1554⟩
  intro g hg h1 h2
  obtain ⟨c1, c2⟩ := cond g hg
  have hlist : ∀ t ∈ Finset.Icc (-1000 : ℤ) 1600, t % 256 ∈ ({2, 18, 66, 146} : Finset ℤ) →
      t % 9 ∈ ({0, 2, 3, 6, 7} : Finset ℤ) → t ∈ ([-750, -702, -510, -366, -254, -110, 2, 18, 66, 146, 258, 322, 402, 578, 786, 834, 1026, 1042, 1170, 1298, 1554] : List ℤ) := by decide +kernel
  have := hlist _ (Finset.mem_Icc.2 ⟨h1, h2⟩) c1 c2
  generalize OMA.S_arxiv_2103_14594_c2.tr g = t at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wm750
  · exact wm702
  · exact wm510
  · exact wm366
  · exact wm254
  · exact wm110
  · exact w2
  · exact w18
  · exact w66
  · exact w146
  · exact w258
  · exact w322
  · exact w402
  · exact w578
  · exact w786
  · exact w834
  · exact w1026
  · exact w1042
  · exact w1170
  · exact w1298
  · exact w1554
