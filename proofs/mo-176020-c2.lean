import OMAStatements.S_mo_176020_c2

open OMA.S_mo_176020_c2 MvPolynomial
noncomputable section
namespace Counterexamples

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Point (n : ℕ) := Poly n →ₐ[ℂ] ℂ

abbrev affineChart (n : ℕ) : Chart (Point n) where
  A := { R := Poly n, domain := inferInstance, ft := inferInstance }
  incl := id
  inj := Function.injective_id

def origin (n : ℕ) : Point n := aeval (fun _ => 0)

theorem diag (n : ℕ) : ClosedDiagonal (affineChart n) (affineChart n) := by
  intro x y h
  change (x : Point n) ≠ y at h
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x (X i) ≠ y (X i) := by
    by_contra! he
    exact h (MvPolynomial.algHom_ext he)
  refine ⟨2, ![X i, -1], ![1, X i], ?_, ?_⟩
  · simpa [Fin.sum_univ_two, sub_eq_add_neg] using sub_ne_zero.mpr hi
  · intro z w hw
    change z = w at hw
    subst w
    simp [Fin.sum_univ_two]

abbrev space (n : ℕ) : Variety where
  carrier := Point n
  charts := {affineChart n}
  finite := Set.finite_singleton _
  inhabited := Set.singleton_nonempty _
  cover := fun s => ⟨_, rfl, s, rfl⟩
  overlap := by
    rintro _ rfl _ rfl
    exact ⟨origin n, origin n, rfl⟩
  transition := by
    rintro _ rfl _ rfl x y _ r
    exact ⟨r, 1, by simp, fun z _ => ⟨z, rfl, by simp⟩⟩
  separated := by
    rintro _ rfl _ rfl
    exact diag n

abbrev u : Poly 2 := X 0
abbrev t : Poly 2 := X 1
def axis : Set (Point 2) := {z | z u = 0}
def retract : Poly 2 →ₐ[ℂ] Poly 2 := aeval ![0, t]

theorem zero_of_pts {n : ℕ} {a : Poly n} (h : ∀ z : Point n, z a = 0) : a = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact h (aeval x)

theorem on_axis (a : Poly 2) : Vanishes (affineChart 2) axis a ↔ retract a = 0 := by
  change (∀ z : Point 2, z u = 0 → z a = 0) ↔ _
  constructor
  · intro h
    apply zero_of_pts
    intro z
    exact h (z.comp retract) (by simp [retract, u])
  · intro h z hz
    have he : z.comp retract = z := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [retract, t, ← show X (0 : Fin 2) = u from rfl, hz]
    rw [← he, AlgHom.comp_apply, h, map_zero]

theorem axis_irred : Irred (space 2) axis := by
  refine ⟨⟨origin 2, show origin 2 u = 0 by simp [origin, u]⟩, ?_⟩
  intro U hU V hV
  obtain rfl : U = affineChart 2 := hU
  obtain rfl : V = affineChart 2 := hV
  intro a b ha hb
  have h : ¬ Vanishes (affineChart 2) axis (a * b) := by
    rw [on_axis, map_mul]
    exact mul_ne_zero (mt (on_axis a).mpr ha) (mt (on_axis b).mpr hb)
  unfold Vanishes at h
  push Not at h
  obtain ⟨z, hz, hn⟩ := h
  rw [map_mul] at hn
  exact ⟨z, z, hz, rfl, left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩

theorem axis_dvd (a : Poly 2) (h : Vanishes (affineChart 2) axis a) : u ∣ a := by
  suffices hd : u ∣ a - retract a by simpa [(on_axis a).mp h] using hd
  clear h
  induction a using MvPolynomial.induction_on with
  | C c => simp [retract]
  | add a b ha hb =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X a i ha =>
    rw [map_mul]
    fin_cases i
    · simp [retract, u]
    · simpa [retract, t, sub_mul] using dvd_mul_of_dvd_left ha t

variable {n : ℕ}
abbrev induced (g : Poly n →ₐ[ℂ] Poly 2) (z : Point 2) : Point n := z.comp g

theorem pull_poly (g : Poly n →ₐ[ℂ] Poly 2) (x : Point 2) (r : Poly n) :
    Pull (affineChart 2) (affineChart n) (induced g) x r (g r) 1 := by
  exact ⟨by simp, fun z _ => ⟨induced g z, rfl, by simp [induced]⟩⟩

theorem birat (g : Poly n →ₐ[ℂ] Poly 2) (x : Point 2)
    (inv : ∀ i : Fin 2, ∃ a b : Poly n, x (g b) ≠ 0 ∧ X i * g b = g a) :
    BirationalOntoImage (space 2) (space n) (induced g) := by
  refine ⟨affineChart 2, rfl, affineChart n, rfl, x, induced g x, rfl, ?_⟩
  intro r
  have hr : ∃ a b : Poly n, x (g b) ≠ 0 ∧ r * g b = g a := by
    change Poly 2 at r
    induction r using MvPolynomial.induction_on with
    | C c => exact ⟨C c, 1, by simp, by simp [MvPolynomial.algebraMap_eq]⟩
    | add p q hp hq =>
      obtain ⟨a, b, hb, ha⟩ := hp
      obtain ⟨c, d, hd, hc⟩ := hq
      refine ⟨a * d + c * b, b * d, by simpa using mul_ne_zero hb hd, ?_⟩
      rw [map_mul, map_add, map_mul, map_mul, ← ha, ← hc]
      ring
    | mul_X p i hp =>
      obtain ⟨a, b, hb, ha⟩ := hp
      obtain ⟨c, d, hd, hc⟩ := inv i
      refine ⟨a * c, b * d, by simpa using mul_ne_zero hb hd, ?_⟩
      rw [map_mul, map_mul, ← ha, ← hc]
      ring
  obtain ⟨a, b, hb, ha⟩ := hr
  refine ⟨a, b, hb, ?_⟩
  intro z w hw
  change induced g z = w at hw
  subst w
  exact (map_mul z r (g b)).symm.trans (congrArg z ha)


theorem contraction (g : Poly n →ₐ[ℂ] Poly 2)
    (inv : ∀ i : Fin 2, ∃ a b : Poly n,
      (aeval (fun _ => (1 : ℂ)) : Point 2) (g b) ≠ 0 ∧ X i * g b = g a)
    (fiber : ∀ z, z ∈ axis ↔ induced g z = origin n) :
    Contracts (space 2) (space n) (induced g) axis (origin n) := by
  refine ⟨?_, birat g _ inv, axis_irred, fiber⟩
  intro U hU V hV
  obtain rfl : U = affineChart 2 := hU
  obtain rfl : V = affineChart n := hV
  intro x y _ r
  exact ⟨_, _, pull_poly g x r⟩

/-- 两个收缩分别为 (u³,u²,u²t) 和 (u,u²t)。 -/
def cusp : Poly 3 →ₐ[ℂ] Poly 2 := aeval ![u ^ 3, u ^ 2, u ^ 2 * t]
def plane : Poly 2 →ₐ[ℂ] Poly 2 := aeval ![u, u ^ 2 * t]

theorem cusp_contracts : Contracts (space 2) (space 3) (induced cusp) axis (origin 3) := by
  apply contraction
  · intro i
    fin_cases i
    · refine ⟨X 0, X 1, by simp [cusp, u], ?_⟩
      simp [cusp, u]
      ring
    · refine ⟨X 2, X 1, by simp [cusp, u], ?_⟩
      simp [cusp, t, mul_comm]
  · intro z
    change z (X 0) = 0 ↔ _
    constructor
    · intro h
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [induced, cusp, origin, u, h]
    · intro h
      have he := DFunLike.congr_fun h (X 1)
      simpa [induced, cusp, origin, u] using he

theorem plane_contracts : Contracts (space 2) (space 2) (induced plane) axis (origin 2) := by
  apply contraction
  · intro i
    fin_cases i
    · exact ⟨X 0, 1, by simp, by simp [plane, u]⟩
    · exact ⟨X 1, X 0 ^ 2, by simp [plane, u], by simp [plane, t, mul_comm]⟩
  · intro z
    change z (X 0) = 0 ↔ _
    constructor
    · intro h
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [induced, plane, origin, u, h]
    · intro h
      have he := DFunLike.congr_fun h (X 0)
      simpa [induced, plane, origin, u] using he

/-- 主开集上的等式清分母。 -/
theorem numerator (g : Poly n →ₐ[ℂ] Poly 2) (x : Point 2) (r : Poly n) (a d : Poly 2)
    (h : Pull (affineChart 2) (affineChart n) (induced g) x r a d) :
    a = d * g r := by
  have hd : d ≠ 0 := by
    intro he
    exact h.1 (by rw [he, map_zero])
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show d * (a - d * g r) = 0 from ?_)).resolve_left hd
  apply zero_of_pts
  intro z
  rw [map_mul]
  by_cases hz : z d = 0
  · rw [hz, zero_mul]
  obtain ⟨w, hw, ha⟩ := h.2 z hz
  change induced g z = w at hw
  subst w
  change z a = z d * z (g r) at ha
  rw [map_sub, map_mul, ha, sub_self, mul_zero]

def direction (i : Fin n) : Poly n →ₗ[ℂ] ℂ :=
  (origin n).toLinearMap.comp (pderiv i).toLinearMap

theorem deriv_rule (i : Fin n) : Tangent (affineChart n) (origin n) (direction i) := by
  intro a b
  change origin n (pderiv i (a * b)) =
    origin n a * origin n (pderiv i b) + origin n b * origin n (pderiv i a)
  rw [pderiv_mul, map_add, map_mul, map_mul]
  ring

theorem cusp_flat (r : Poly 3) : direction 0 (cusp r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [cusp, direction]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a i ha =>
    rw [map_mul, deriv_rule 0, ha]
    fin_cases i <;> simp [cusp, direction, origin, u]

theorem cusp_fails : ¬ Projectivizes (space 2) (space 3) (induced cusp) axis (origin 3) := by
  intro H
  have ho : origin 2 ∈ axis := show origin 2 u = 0 by simp [origin, u]
  have hv : Normal (affineChart 2) axis (origin 2) (direction 0) := by
    intro a b hb
    rw [deriv_rule 0, hb (origin 2) ho, zero_mul, add_zero]
  obtain ⟨r, a, d, hr, hp, hn⟩ :=
    H (affineChart 2) rfl (affineChart 3) rfl (origin 2) (origin 3) ho rfl
      (direction 0) hv ⟨u, fun _ h => h, by simp [direction, u]⟩
  have he : origin 2 (cusp r) = 0 :=
    (DFunLike.congr_fun ((cusp_contracts.2.2.2 _).mp ho) r).trans hr
  apply hn
  rw [numerator cusp _ _ _ _ hp, deriv_rule 0, cusp_flat, he, mul_zero, zero_mul, add_zero]


/-- 第二个收缩的第一坐标生成纤维理想，因此没有基点。 -/
theorem plane_projects :
    Projectivizes (space 2) (space 2) (induced plane) axis (origin 2) := by
  intro U hU V hV
  obtain rfl : U = affineChart 2 := hU
  obtain rfl : V = affineChart 2 := hV
  intro x y hx hy v hv hn
  change y = origin 2 at hy
  subst y
  refine ⟨u, plane u, 1, show origin 2 u = 0 by simp [origin, u], pull_poly plane x u, ?_⟩
  rw [show plane u = u by simp [plane, u]]
  intro hu
  obtain ⟨b, hb, hn⟩ := hn
  obtain ⟨q, hq⟩ := axis_dvd b hb
  apply hn
  rw [hq, mul_comm, hv q u (fun _ h => h), hu, mul_zero]

/-- 像包含 D(u)，故像的消失理想为零。 -/
theorem dense_plane (r : Poly 2)
    (hr : Vanishes (affineChart 2) (Set.range (induced plane)) r) : r = 0 := by
  have h : u * r = 0 := by
    apply zero_of_pts
    intro z
    rw [map_mul]
    by_cases hz : z u = 0
    · rw [hz, zero_mul]
    let x : Point 2 := aeval ![z u, z t / z u ^ 2]
    have he : induced plane x = z := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [induced, plane, x, u]
      · change induced plane x t = z t
        have hx : x u = z u := by simp [x, u]
        have ht : x t = z t / z u ^ 2 := by simp [x, t]
        rw [induced, AlgHom.comp_apply, show plane t = u ^ 2 * t by simp [plane, t],
          map_mul, map_pow, hx, ht]
        field_simp
    rw [hr z ⟨x, he⟩, mul_zero]
  exact (mul_eq_zero.mp h).resolve_left (X_ne_zero _)

/-- 射影像的锥完全落在第二坐标为零的超平面内。 -/
theorem cone_horizontal (w : Poly 2 →ₗ[ℂ] ℂ)
    (hw : w ∈ Cone (space 2) (affineChart 2) (induced plane) axis (origin 2)) :
    w t = 0 := by
  obtain ⟨_, U, hU, x, hx, v, hv, hd⟩ := hw
  obtain rfl : U = affineChart 2 := hU
  change x u = 0 at hx
  have he := hd t _ 1 (show origin 2 t = 0 by simp [origin, t]) (pull_poly plane x t)
  have hp : plane t = (u * t) * u := by simp [plane, t]; ring
  rw [map_one, one_mul, hp, hv _ _ (fun _ h => h), map_mul, hx, zero_mul, zero_mul] at he
  exact he

theorem plane_fails : ¬ Spans (space 2) (space 2) (induced plane) axis (origin 2) := by
  intro H
  have hm := (H (affineChart 2) rfl (origin 2) rfl (direction 1)).mp
    ⟨deriv_rule 1, fun r hr => by rw [dense_plane r hr, map_zero]⟩
  have hspan : ∀ w : Functional (affineChart 2).A,
      w ∈ Submodule.span ℂ (Cone (space 2) (affineChart 2) (induced plane) axis (origin 2)) →
      w t = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact cone_horizontal w hw
    | zero => rfl
    | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
  have hz : direction 1 t = 0 := hspan _ hm
  simp [direction, t] at hz

end Counterexamples

open Counterexamples

theorem OMA.solution : type_of% @OMA.S_mo_176020_c2.main := by
  constructor
  · intro H
    exact cusp_fails (H _ _ _ _ _ cusp_contracts)
  · intro H
    exact plane_fails (H _ _ _ _ _ plane_contracts plane_projects)

end
