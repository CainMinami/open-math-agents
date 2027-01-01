import OMAStatements.S_mo_176020_c2

noncomputable section
open OMA.S_mo_176020_c2 MvPolynomial
namespace Counterexamples

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Point (n : ℕ) := Poly n →ₐ[ℂ] ℂ

abbrev affineChart (n : ℕ) : Chart (Point n) where
  A := ⟨Poly n, inferInstance, inferInstance⟩
  incl := id
  inj := Function.injective_id

def origin (n : ℕ) : Point n := aeval 0

abbrev space (n : ℕ) : Variety where
  carrier := Point n
  charts := {affineChart n}
  finite := by simp
  inhabited := by simp
  cover := fun s => ⟨_, rfl, s, rfl⟩
  overlap := by
    rintro _ rfl _ rfl
    exact ⟨origin n, _, rfl⟩
  transition := fun _ h _ k => h ▸ k ▸ fun _ _ _ r => ⟨r, 1, by simp, fun z _ => ⟨z, rfl, by simp⟩⟩
  separated := by
    rintro _ rfl _ rfl x y h
    obtain ⟨i, hi⟩ := not_forall.1 fun e => h (algHom_ext e)
    refine ⟨2, ![X i, -1], ![1, X i], ?_, fun z w (e : z = w) => by simp [e, Fin.sum_univ_two]⟩
    simpa [Fin.sum_univ_two, add_neg_eq_zero] using hi

def axis : Set (Point 2) := {z | z (X 0) = 0}

variable {n : ℕ}

theorem on_axis (a : Poly 2) : Vanishes (affineChart 2) axis a ↔ X 0 ∣ a := by
  have := (Ideal.span_singleton_prime (X_ne_zero (R := ℂ) (0 : Fin 2))).2 X_prime
  rw [← Ideal.mem_span_singleton, ← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (.span {(X 0 : Poly 2)})]
  exact ⟨fun h x hx => h (aeval x) (hx _ (Ideal.mem_span_singleton_self _)),
    fun h z hz => by rw [aeval_unique z]; exact h _ (by simpa [zeroLocus_span, axis] using hz)⟩

abbrev induced (g : Poly n →ₐ[ℂ] Poly 2) (z : Point 2) : Point n := z.comp g

theorem pull_poly (g : Poly n →ₐ[ℂ] Poly 2) (x : Point 2) (r : Poly n) :
    Pull (affineChart 2) (affineChart n) (induced g) x r (g r) 1 :=
  ⟨by simp, fun z _ => ⟨induced g z, rfl, by simp⟩⟩

theorem contraction (g : Poly n →ₐ[ℂ] Poly 2) (A B : Fin 2 → Poly n)
    (inv : ∀ i, eval 1 (g (B i)) ≠ 0 ∧ X i * g (B i) = g (A i))
    (fiber : ∀ z : Point 2, z (X 0) = 0 ↔ ∀ j, z (g (X j)) = 0) :
    Contracts (space 2) (space n) (induced g) axis (origin n) := by
  have hr : ∀ r : Poly 2, ∃ a b : Poly n, eval 1 (g b) ≠ 0 ∧ r * g b = g a := fun r => by
    induction r using MvPolynomial.induction_on with
    | C c => exact ⟨C c, 1, by simp, by simp [algebraMap_eq]⟩
    | add p q hp hq =>
      obtain ⟨a, b, hb, ha⟩ := hp
      obtain ⟨c, d, hd, hc⟩ := hq
      exact ⟨a * d + c * b, b * d, by simpa using mul_ne_zero hb hd, by simp [← ha, ← hc]; ring⟩
    | mul_X p i hp =>
      obtain ⟨a, b, hb, ha⟩ := hp
      exact ⟨a * A i, b * B i, by simpa using mul_ne_zero hb (inv i).1, by simp [← ha, ← (inv i).2]; ring⟩
  refine ⟨fun _ h _ k => h ▸ k ▸ fun x _ _ r => ⟨_, _, pull_poly g x r⟩,
    ⟨_, rfl, _, rfl, aeval 1, _, rfl, fun r => ?_⟩, ⟨⟨origin 2, aeval_X _ _⟩, ?_⟩,
    fun z => (fiber z).trans ⟨fun h => algHom_ext fun j => by simp [origin, h],
      fun e j => by simpa [origin] using congr($e (X j))⟩⟩
  · obtain ⟨a, b, hb, ha⟩ := hr r
    exact ⟨a, b, hb, fun z w (e : induced g z = w) => e ▸ by simp [← ha]⟩
  · rintro _ rfl _ rfl a b ha hb
    obtain ⟨z, hz, hn⟩ := not_forall₂.1 (mt (on_axis _).1
      (X_prime.not_dvd_mul (mt (on_axis a).2 ha) (mt (on_axis b).2 hb)))
    exact ⟨z, z, hz, rfl, by simpa using hn⟩

def cusp : Poly 3 →ₐ[ℂ] Poly 2 := aeval ![X 0 ^ 3, X 0 ^ 2, X 0 ^ 2 * X 1]
def plane : Poly 2 →ₐ[ℂ] Poly 2 := aeval ![X 0, X 0 ^ 2 * X 1]

theorem cusp_contracts : Contracts (space 2) (space 3) (induced cusp) axis (origin 3) :=
  contraction cusp ![X 0, X 2] ![X 1, X 1] (fun i => by fin_cases i <;> simp [cusp] <;> ring)
    fun z => by simp +contextual [cusp, Fin.forall_fin_succ]

theorem plane_contracts : Contracts (space 2) (space 2) (induced plane) axis (origin 2) :=
  contraction plane ![X 0, X 1] ![1, X 0 ^ 2] (fun i => by fin_cases i <;> simp [plane] <;> ring)
    fun z => by simp +contextual [plane, Fin.forall_fin_succ]

def direction (i : Fin n) : Poly n →ₗ[ℂ] ℂ :=
  (origin n).toLinearMap ∘ₗ ↑(pderiv (R := ℂ) i)

theorem deriv_rule (i : Fin n) : Tangent (affineChart n) (origin n) (direction i) := fun a b => by
  simp [direction]

theorem cusp_flat (r : Poly 3) : direction 0 (cusp r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [cusp, direction]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha =>
    rw [map_mul, deriv_rule 0, ha]
    fin_cases i <;> simp [cusp, direction, origin]

theorem cusp_fails : ¬ Projectivizes (space 2) (space 3) (induced cusp) axis (origin 3) := fun H => by
  have ho : origin 2 ∈ axis := aeval_X _ _
  obtain ⟨r, a, d, hr, hp, hn⟩ :=
    H _ rfl _ rfl (origin 2) (origin 3) ho rfl (direction 0)
      (fun a b hb => by simp [deriv_rule 0 a, hb (origin 2) ho]) ⟨X 0, fun _ h => h, by simp [direction]⟩
  have key : a = d * cusp r := mul_left_cancel₀ (fun h => hp.1 (by simp [h]) : d ≠ 0) <|
    MvPolynomial.funext fun x => by
      by_cases hz : eval x d = 0
      · simp [hz]
      obtain ⟨w, rfl, e⟩ := hp.2 (aeval x) hz
      simp [← aeval_eq_eval, e]
  have he : origin 2 (cusp r) = 0 := congr($((cusp_contracts.2.2.2 _).1 ho) r).trans hr
  exact hn (by rw [key, deriv_rule 0, cusp_flat, he]; simp)

theorem plane_projects : Projectivizes (space 2) (space 2) (induced plane) axis (origin 2) := by
  rintro _ rfl _ rfl x _ - rfl v hv ⟨b, hb, hn⟩
  refine ⟨X 0, _, 1, aeval_X _ _, pull_poly plane x _, fun hu => hn ?_⟩
  obtain ⟨q, rfl⟩ := (on_axis b).1 hb
  simp [plane] at hu
  rw [mul_comm, hv q _ fun _ h => h, hu, mul_zero]

theorem dense_plane (r : Poly 2) (hr : Vanishes (affineChart 2) (Set.range (induced plane)) r) : r = 0 :=
  funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun x hx => by
    rw [map_zero]
    exact hr (aeval x) ⟨aeval ![x 0, x 1 / x 0 ^ 2],
      algHom_ext fun i => by fin_cases i <;> simp [plane, mul_div_cancel₀, show x 0 ≠ 0 from hx 0 trivial]⟩

theorem plane_fails : ¬ Spans (space 2) (space 2) (induced plane) axis (origin 2) := fun H => by
  have : direction 1 ∈ LinearMap.ker (LinearMap.applyₗ (X 1 : Poly 2)) := by
    refine Submodule.span_le.2 ?_ ((H _ rfl (origin 2) rfl _).1
      ⟨deriv_rule 1, fun r hr => by rw [dense_plane r hr, map_zero]⟩)
    rintro w ⟨_, _, rfl, x, hx : x (X 0) = 0, v, hv, hd⟩
    have he := hd (X 1) _ 1 (aeval_X _ _) (pull_poly plane x _)
    rw [show plane (X 1) = X 0 * X 1 * X 0 by simp [plane]; ring, hv _ _ fun _ h => h] at he
    simpa [hx] using he
  simp [direction] at this

end Counterexamples

open Counterexamples

theorem OMA.solution : type_of% @OMA.S_mo_176020_c2.main := by
  exact ⟨fun H => cusp_fails (H _ _ _ _ _ cusp_contracts),
    fun H => plane_fails (H _ _ _ _ _ plane_contracts plane_projects)⟩

end
