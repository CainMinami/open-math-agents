import OMAStatements.S_mo_74053_c2
import Mathlib

namespace TransportDistAux

open OMA.S_mo_74053_c2

variable {X V : Type} [MetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma symm_D (P : X → X → V ≃ₗᵢ[ℝ] V) (hinv : ∀ x y v, P x y (P y x v) = v) (p q : X × V) :
    D P p q = D P q p := by
  unfold D
  rw [dist_comm]
  congr 1
  calc ‖p.2 - P p.1 q.1 q.2‖ = ‖P q.1 p.1 (p.2 - P p.1 q.1 q.2)‖ := (LinearIsometryEquiv.norm_map _ _).symm
    _ = ‖P q.1 p.1 p.2 - q.2‖ := by rw [map_sub, hinv]
    _ = ‖q.2 - P q.1 p.1 p.2‖ := norm_sub_rev _ _

lemma zero_D (P : X → X → V ≃ₗᵢ[ℝ] V) (hid : ∀ x v, P x x v = v) (p q : X × V) :
    D P p q = 0 ↔ p = q := by
  unfold D
  constructor
  · intro h
    have h1 := dist_nonneg (x := p.1) (y := q.1)
    have h2 := norm_nonneg (p.2 - P p.1 q.1 q.2)
    have e1 : dist p.1 q.1 = 0 := by linarith
    have e2 : ‖p.2 - P p.1 q.1 q.2‖ = 0 := by linarith
    rw [dist_eq_zero] at e1
    rw [norm_eq_zero, e1, hid, sub_eq_zero] at e2
    exact Prod.ext e1 e2
  · rintro rfl
    simp [hid]

lemma tri_of_cocycle (P : X → X → V ≃ₗᵢ[ℝ] V) (hc : ∀ x y z v, P x y (P y z v) = P x z v)
    (p q r : X × V) : D P p r ≤ D P p q + D P q r := by
  unfold D
  have h1 := dist_triangle p.1 q.1 r.1
  have h2 : ‖p.2 - P p.1 r.1 r.2‖ ≤ ‖p.2 - P p.1 q.1 q.2‖ + ‖q.2 - P q.1 r.1 r.2‖ := by
    rw [← hc p.1 q.1 r.1 r.2]
    calc ‖p.2 - P p.1 q.1 (P q.1 r.1 r.2)‖
        = ‖(p.2 - P p.1 q.1 q.2) + P p.1 q.1 (q.2 - P q.1 r.1 r.2)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖p.2 - P p.1 q.1 q.2‖ + ‖P p.1 q.1 (q.2 - P q.1 r.1 r.2)‖ := norm_add_le _ _
      _ = ‖p.2 - P p.1 q.1 q.2‖ + ‖q.2 - P q.1 r.1 r.2‖ := by rw [LinearIsometryEquiv.norm_map]
  linarith

lemma cocycle_of_tri (P : X → X → V ≃ₗᵢ[ℝ] V) (ht : ∀ p q r, D P p r ≤ D P p q + D P q r)
    (x y z : X) (v : V) : P x y (P y z v) = P x z v := by
  set Δ := P x y (P y z v) - P x z v
  set C := dist x y + dist y z - dist x z
  have key : ∀ t : ℝ, |t| * ‖Δ‖ ≤ C := by
    intro t
    have h := ht (x, P x y (P y z (t • v))) (y, P y z (t • v)) (z, t • v)
    unfold D at h
    simp only [sub_self, norm_zero, add_zero] at h
    have : P x y (P y z (t • v)) - P x z (t • v) = t • Δ := by
      simp only [map_smul, Δ, smul_sub]
    rw [this, norm_smul, Real.norm_eq_abs] at h
    simp only [C]
    linarith
  by_contra hne
  have hpos : 0 < ‖Δ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h := key ((|C| + 1) / ‖Δ‖)
  rw [abs_of_pos (by positivity), div_mul_cancel₀ _ hpos.ne'] at h
  have := le_abs_self C
  linarith

end TransportDistAux

theorem OMA.solution : type_of% @OMA.S_mo_74053_c2.main := by
  intro X V _ _ _ P hid hinv
  exact ⟨TransportDistAux.symm_D P hinv, TransportDistAux.zero_D P hid,
    ⟨TransportDistAux.cocycle_of_tri P, TransportDistAux.tri_of_cocycle P⟩⟩
