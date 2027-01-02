import OMAStatements.S_mo_371880_c2
import Mathlib

namespace W371880

open OMA.S_mo_371880_c2

/-- The inverse of `Phi` on numerical classes of `A_X`. -/
def Psi (w : Ch) : Ch :=
  ⟨17 / 6 * w.h - w.l / 2 + w.p, -11 / 6 * w.h + w.l / 2 - w.p,
    25 / 6 * w.h - 3 / 2 * w.l + 5 * w.p, 5 / 18 * w.h - w.l / 6 - 2 / 3 * w.p⟩

lemma ku_iff (v : Ch) : Ku v ↔
    5 * v.r + 35 / 3 * v.h + 2 * v.l + 2 * v.p = 0 ∧ v.r + 17 / 6 * v.h + v.l / 2 + v.p = 0 := by
  obtain ⟨r, h, l, p⟩ := v
  simp only [Ku, chi, hrr, mul, dual, chE, chO]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

lemma ax_iff (v : Ch) : Ax v ↔
    v.r + 17 / 6 * v.h + v.l / 2 + v.p = 0 ∧ 5 / 3 * v.h + 2 * v.p = 0 := by
  obtain ⟨r, h, l, p⟩ := v
  simp only [Ax, chi, hrr, mul, dual, chE, chO]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

lemma phi_eq (v : Ch) : Phi v =
    ⟨-77 / 6 * v.h - 3 / 2 * v.l - v.p - 7 * v.r, v.h + v.r, 10 * v.h + v.l + 5 * v.r,
      5 * v.h + v.l + v.p + 5 / 3 * v.r⟩ := by
  obtain ⟨r, h, l, p⟩ := v
  simp only [Phi, chi, hrr, mul, dual, chO, chH, Ch.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma chi_eq (v w : Ch) : chi v w =
    v.r * w.r + 17 / 6 * (v.r * w.h - v.h * w.r) + (v.r * w.l - 10 * v.h * w.h + v.l * w.r) / 2
      + (v.r * w.p - v.h * w.l + v.l * w.h - v.p * w.r) := by
  obtain ⟨r, h, l, p⟩ := v
  obtain ⟨R, H, L, P⟩ := w
  simp only [chi, hrr, mul, dual]
  ring

lemma maps_to (v : Ch) (hv : Ku v) : Ax (Phi v) := by
  rw [ku_iff] at hv
  rw [ax_iff, phi_eq]
  obtain ⟨r, h, l, p⟩ := v
  obtain ⟨h1, h2⟩ := hv
  simp only at h1 h2 ⊢
  exact ⟨by ring, by linear_combination h1⟩

lemma psi_ku (w : Ch) (hw : Ax w) : Ku (Psi w) := by
  rw [ax_iff] at hw
  rw [ku_iff]
  obtain ⟨R, H, L, P⟩ := w
  obtain ⟨h1, h2⟩ := hw
  simp only [Psi] at h1 h2 ⊢
  exact ⟨by linear_combination h2, by ring⟩

lemma phi_psi (w : Ch) (hw : Ax w) : Phi (Psi w) = w := by
  rw [ax_iff] at hw
  rw [phi_eq]
  obtain ⟨R, H, L, P⟩ := w
  obtain ⟨h1, h2⟩ := hw
  simp only [Psi, Ch.mk.injEq] at h1 h2 ⊢
  refine ⟨by linear_combination (-1 : ℚ) * h1, by ring, by ring, by ring⟩

lemma psi_phi (v : Ch) (hv : Ku v) : Psi (Phi v) = v := by
  rw [ku_iff] at hv
  rw [phi_eq]
  obtain ⟨r, h, l, p⟩ := v
  obtain ⟨h1, h2⟩ := hv
  simp only [Psi, Ch.mk.injEq] at h1 h2 ⊢
  refine ⟨by linear_combination h2, by linear_combination (-1 : ℚ) * h2,
    by linear_combination (5 : ℚ) * h2, by linear_combination (-5 / 3 : ℚ) * h2⟩

lemma iso (v w : Ch) (hv : Ku v) (hw : Ku w) : chi (Phi v) (Phi w) = chi v w := by
  rw [ku_iff] at hv hw
  rw [chi_eq, chi_eq, phi_eq, phi_eq]
  obtain ⟨r, h, l, p⟩ := v
  obtain ⟨R, H, L, P⟩ := w
  obtain ⟨h1, h2⟩ := hv
  obtain ⟨h3, h4⟩ := hw
  simp only at h1 h2 h3 h4 ⊢
  linear_combination (77 / 6 * H + 3 / 2 * L + P + 8 * R) * h2

lemma symm (v w : Ch) (hv : Ku v) (hw : Ku w) : chi v w = chi w v := by
  rw [ku_iff] at hv hw
  rw [chi_eq, chi_eq]
  obtain ⟨r, h, l, p⟩ := v
  obtain ⟨R, H, L, P⟩ := w
  obtain ⟨h1, h2⟩ := hv
  obtain ⟨h3, h4⟩ := hw
  simp only at h1 h2 h3 h4 ⊢
  linear_combination (2 * H + R) * h1 + (-4 * H - 4 * R) * h2 + (-2 * h - r) * h3
    + (4 * h + 4 * r) * h4

end W371880

open OMA.S_mo_371880_c2 W371880 in
theorem OMA.solution : type_of% @OMA.S_mo_371880_c2.main := by
  refine ⟨maps_to, fun w hw => ⟨Psi w, ⟨psi_ku w hw, phi_psi w hw⟩, ?_⟩, iso, symm, ?_⟩
  · rintro v ⟨hv, rfl⟩
    exact (psi_phi v hv).symm
  · refine ⟨⟨1, -3, 15, 0⟩, ?_, ?_⟩
    · rw [ku_iff]
      norm_num
    · rw [ax_iff]
      norm_num
