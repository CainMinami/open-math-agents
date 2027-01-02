import OMAStatements.S_mo_84850_c2
import Mathlib

namespace W3hCoh
open OMA.S_mo_84850_c2

variable {G : Type} [Group G]

lemma free {V : Type} [LinearOrder V] {Γ : SimpleGraph V} (hc : Γ.Connected) (v : V)
    (g h : V → G) (f : Edge Γ → G) (hv : g v = h v) (ha : act Γ g f = act Γ h f) : g = h := by
  have key : ∀ x y, Γ.Adj x y → g x = h x → g y = h y := by
    intro x y hxy hx
    rcases lt_or_gt_of_ne hxy.ne with hl | hl
    · have := congrFun ha ⟨(y, x), hl, hxy.symm⟩
      simpa [act, hx] using this
    · have := congrFun ha ⟨(x, y), hl, hxy⟩
      simpa [act, hx] using this
  funext w
  obtain ⟨p⟩ := hc.preconnected v w
  induction p with
  | nil => exact hv
  | cons hxy _ ih => exact ih (key _ _ hxy hv)

abbrev Tri := (⊤ : SimpleGraph (Fin 3))

def e10 : Edge Tri := ⟨(1, 0), by decide, by simp⟩
def e20 : Edge Tri := ⟨(2, 0), by decide, by simp⟩
def e21 : Edge Tri := ⟨(2, 1), by decide, by simp⟩

lemma cases3 (e : Edge Tri) : e = e10 ∨ e = e20 ∨ e = e21 := by
  obtain ⟨⟨a, b⟩, h, h'⟩ := e
  simp only [e10, e20, e21, Subtype.mk.injEq, Prod.mk.injEq]
  clear h'
  revert a b
  decide

/-- Holonomy around the triangle, based at the vertex 0. -/
def hol (f : Edge Tri → G) : G := (f e20)⁻¹ * f e21 * f e10

lemma hol_act (g : Fin 3 → G) (f : Edge Tri → G) :
    hol (act Tri g f) = g 0 * hol f * (g 0)⁻¹ := by
  simp only [hol, act, e10, e20, e21]
  group

lemma orbit_of_conj (f f' : Edge Tri → G) (c : G) (h : hol f' = c * hol f * c⁻¹) :
    ∃ g : Fin 3 → G, f' = act Tri g f := by
  refine ⟨![c, f' e10 * c * (f e10)⁻¹, f' e20 * c * (f e20)⁻¹], ?_⟩
  funext e
  rcases cases3 e with rfl | rfl | rfl
  · change _ = f' e10 * c * (f e10)⁻¹ * f e10 * c⁻¹
    group
  · change _ = f' e20 * c * (f e20)⁻¹ * f e20 * c⁻¹
    group
  · change _ = f' e20 * c * (f e20)⁻¹ * f e21 * (f' e10 * c * (f e10)⁻¹)⁻¹
    have h1 : f' e21 = f' e20 * hol f' * (f' e10)⁻¹ := by
      unfold hol; group
    rw [h1, h]
    unfold hol
    group

/-- The cochain with holonomy `x` concentrated on the edge 21. -/
def sec (x : G) : Edge Tri → G := fun e => if e = e21 then x else 1

lemma hol_sec (x : G) : hol (sec x) = x := by
  have h1 : e10 ≠ e21 := by decide
  have h2 : e20 ≠ e21 := by decide
  simp [hol, sec, h1, h2]

def homeo [TopologicalSpace G] [IsTopologicalGroup G] :
    H1 Tri G ≃ₜ Quot (IsConj : G → G → Prop) where
  toFun := Quot.map hol (by
    rintro f _ ⟨g, rfl⟩
    exact isConj_iff.mpr ⟨g 0, (hol_act g f).symm⟩)
  invFun := Quot.map sec (by
    intro x y h
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    exact orbit_of_conj _ _ c (by rw [hol_sec, hol_sec, hc]))
  left_inv := by
    rintro ⟨f⟩
    exact Quot.sound (orbit_of_conj _ _ 1 (by rw [hol_sec]; group))
  right_inv := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (hol_sec x)
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    unfold hol
    fun_prop
  continuous_invFun := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp (continuous_pi fun e => ?_))
    unfold sec
    split_ifs <;> fun_prop

end W3hCoh

open OMA.S_mo_84850_c2 W3hCoh in
theorem OMA.solution : type_of% @OMA.S_mo_84850_c2.main := by
  intro G _ _ _
  refine ⟨fun V _ Γ => ⟨fun f => ?_, fun g h f => ?_, ?_, fun hc g f e => ?_,
    fun hc v g h f => free hc v g h f⟩, ⟨homeo⟩⟩
  · funext e; simp [act]
  · funext e; simp [act, mul_assoc]
  · unfold act
    fun_prop
  · simp only [act]
    rw [mul_assoc, hc (f e), ← mul_assoc]
