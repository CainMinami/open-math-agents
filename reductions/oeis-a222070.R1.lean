import OMAStatements.S_oeis_a222070
import Mathlib

/-!
# A finite integer formulation of the six-dimensional upper bound

H1 uses parallel translates of the scaled D₅ lattice, separated by √(3/2)
in the sixth direction. Consecutive layers shift all five horizontal
coordinates by √2/2. H2 handles the observation ball boundary.

H3 asks only about finite subsets of the integer grid. For radius R take
n = ⌈R⌉ and scale by n+3 before flooring each coordinate. Each point moves
less than 3, so separation is still at least 2n. The original finite
configuration thus injects into a grid ball of radius n(n+6).
-/

namespace OMA.R_oeis_a222070_R1
open OMA.S_oeis_a222070 MeasureTheory Metric Set

def H1 : Prop :=
  ∃ C : Set (EuclideanSpace ℝ (Fin 6)), IsSpherePacking 6 C ∧
    ∃ W : EuclideanSpace ℝ (Fin 6) → Set (EuclideanSpace ℝ (Fin 6)),
      (∀ x, volume (W x) = ENNReal.ofReal (Real.sqrt 192)) ∧
      ∀ x, ∃ y ∈ C, x ∈ W y ∧ dist x y < 5

def H2 : Prop :=
  ∀ C : Set (EuclideanSpace ℝ (Fin 6)), IsSpherePacking 6 C →
    ((∀ (s : Finset (EuclideanSpace ℝ (Fin 6))) (R : ℝ), 0 < R →
      (s : Set (EuclideanSpace ℝ (Fin 6))) ⊆ C ∩ ball 0 R →
      (s.card : ℝ)*Real.sqrt 192 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin 6)) (R+9))) →
    upperDensity 6 C ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin 6)) 1) / Real.sqrt 192) ∧
      ((∃ W : EuclideanSpace ℝ (Fin 6) → Set (EuclideanSpace ℝ (Fin 6)),
        (∀ x, volume (W x) = ENNReal.ofReal (Real.sqrt 192)) ∧
        ∀ x, ∃ y ∈ C, x ∈ W y ∧ dist x y < 5) → volume.real (ball (0 : EuclideanSpace ℝ (Fin 6)) 1) / Real.sqrt 192 ≤ upperDensity 6 C)

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ s : Finset (Fin 6 → ℤ),
    (∀ x ∈ s, ∑ i, x i ^ 2 ≤ ((n:ℤ)*(n+6))^2) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → (2*(n:ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (s.card:ℝ) * Real.sqrt 192 ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin 6)) (n+8))

lemma discretize (bound : H3) (s : Finset (EuclideanSpace ℝ (Fin 6))) (R : ℝ) (hr : 0 < R)
    (sep : IsSpherePacking 6 (s : Set (EuclideanSpace ℝ (Fin 6)))) (mem : (s : Set (EuclideanSpace ℝ (Fin 6))) ⊆ ball 0 R) :
    (s.card : ℝ) * Real.sqrt 192 ≤ volume.real (ball (0:(EuclideanSpace ℝ (Fin 6))) (R+9)) := by
  classical
  let n := ⌈R⌉₊
  have h0 : R ≤ (n:ℝ) := Nat.le_ceil _
  have hn : 1 ≤ n := Nat.ceil_pos.mpr hr
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := (n:ℝ)+3
  have ha : 0 < a := by unfold a; positivity
  let f : (EuclideanSpace ℝ (Fin 6)) → Fin 6 → ℤ := fun x i => ⌊a * x i⌋
  let g : (Fin 6 → ℤ) → (EuclideanSpace ℝ (Fin 6)) := fun z => WithLp.toLp 2 (fun i => (z i:ℝ))
  have err (x : (EuclideanSpace ℝ (Fin 6))) : dist (g (f x)) (a • x) < 3 := by
    rw [EuclideanSpace.dist_eq,Real.sqrt_lt' (by norm_num)]
    calc
      _ ≤ ∑ _ : Fin 6, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change dist ((⌊a * x i⌋:ℤ):ℝ) (a*x i)^2 ≤ 1
        rw [Real.dist_eq,sq_abs]
        have lo := Int.floor_le (a * x i)
        have hi := Int.lt_floor_add_one (a * x i)
        nlinarith
      _ < _ := by norm_num
  have space (x : (EuclideanSpace ℝ (Fin 6))) (hx : x ∈ s) (y : (EuclideanSpace ℝ (Fin 6))) (hy : y ∈ s) (ne : x ≠ y) :
      2*(n:ℝ) ≤ dist (g (f x)) (g (f y)) := by
    have h := dist_triangle (a • x) (g (f x)) (a • y)
    rw [dist_comm (a • x) (g (f x)),dist_eq_norm (a • x) (a • y),← smul_sub,norm_smul,← dist_eq_norm,Real.norm_eq_abs,abs_of_pos ha] at h
    have sh := mul_le_mul_of_nonneg_left (sep x hx y hy ne) ha.le
    have h' := dist_triangle (g (f x)) (g (f y)) (a • y)
    have ax : a = (n:ℝ)+3 := rfl
    linarith [err x,err y]
  have inj : Set.InjOn f (s : Set (EuclideanSpace ℝ (Fin 6))) := by
    intro x hx y hy eq
    by_contra h
    have hh := space x hx y hy h
    rw [eq,dist_self] at hh
    linarith
  have close (z : Fin 6 → ℤ) (hz : z ∈ s.image f) :
      ∑ i, z i ^ 2 ≤ ((n:ℤ)*(n+6))^2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have h := dist_triangle (g (f x)) (a • x) 0
    rw [dist_zero_right,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at h
    have hnorm : ‖x‖ < R := by simpa using mem hx
    have hbd : ‖g (f x)‖ ≤ (n:ℝ)*(n+6) := by
      have b := mul_le_mul_of_nonneg_left (hnorm.le.trans h0) ha.le
      have he := err x
      unfold a at b h he
      linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    simp only [g,Real.norm_eq_abs,sq_abs] at h2
    exact_mod_cast h2
  have grid := bound n hn (s.image f) close (by
    intro u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have d := space x hx y hy (fun e => ne (congrArg f e))
    have h2 := pow_le_pow_left₀ (by positivity) d 2
    rw [EuclideanSpace.dist_sq_eq] at h2
    simp only [g,Real.dist_eq,sq_abs] at h2
    exact_mod_cast h2)
  rw [Finset.card_image_of_injOn inj] at grid
  refine grid.trans (measureReal_mono (ball_subset_ball ?_) measure_ball_ne_top)
  have hh : (n:ℝ) < R+1 := Nat.ceil_lt_add_one hr.le
  linarith

lemma vol : volume.real (ball (0:(EuclideanSpace ℝ (Fin 6))) 1) = Real.pi ^ 3 / 6 := by
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin,Nat.cast_ofNat,ENNReal.ofReal_one,one_pow,one_mul]
  rw [show (6:ℝ)/2+1=(3:ℕ)+1 by norm_num,Real.Gamma_nat_eq_factorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  rw [show Real.sqrt Real.pi ^ 6 = (Real.sqrt Real.pi ^ 2)^3 by ring,
    Real.sq_sqrt Real.pi_pos.le]
  norm_num [Nat.factorial]

lemma constant : volume.real (ball (0:(EuclideanSpace ℝ (Fin 6))) 1) / Real.sqrt 192 =
    Real.sqrt 3 * Real.pi ^ 3 / 144 := by
  have eq : Real.sqrt 192 = 8 * Real.sqrt 3 := by
    rw [show (192:ℝ) = 8^2*3 by norm_num, Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  rw [vol,eq]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a222070.main := by
  intro layers transfer grid
  have h (C : Set (EuclideanSpace ℝ (Fin 6))) (hc : IsSpherePacking 6 C) :=
    (transfer C hc).1 (fun s R hr hs => discretize grid s R hr
      (fun x hx y hy => hc x (hs hx).1 y (hs hy).1) fun _ hx => (hs hx).2)
  rw [← constant]
  unfold spherePackingDensity
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨C,hc,cov⟩ := layers
    exact ⟨C,hc,le_antisymm ((transfer C hc).2 cov) (h C hc)⟩
  · rintro _ ⟨C,hc,rfl⟩
    exact h C hc

end OMA.R_oeis_a222070_R1

