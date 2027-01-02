import OMAStatements.S_mo_460490
import Mathlib

/-! New: the quotient in the statement is, by definition, Mathlib's `DirectLimit`, so its ring structure and universal property are used directly. The
composition bound is three short recursions on lists (`A`: sum, `B`: `D ∘ op`, `E`: composition). For the faithful symbol, the operator is applied to
`X m` with `m` beyond the variables of the leading coefficient `c`; the substitution `X j ↦ 0` for `j > m` leaves `c * X m = 0`. -/

open OMA.S_mo_460490 MvPolynomial
open OMA.S_mo_460490 renaming totalOp → O, totalDeriv → D
open DirectLimit.Ring

variable {k} [CommRing k]

theorem A : ∀ a b : List (MvPolynomial ℕ k), ∃ c, c.length ≤ max a.length b.length ∧ O k c = O k a + O k b
  | [], b => ⟨b, by simp [O]⟩
  | a, [] => ⟨a, by simp [O]⟩
  | x :: a, y :: b => by
    have ⟨c, h, i⟩ := A a b
    refine ⟨(x + y) :: c, by grind, LinearMap.ext fun f ↦ ?_⟩
    simp [O, i]
    ring

theorem B : ∀ b : List (MvPolynomial ℕ k), ∃ c, c.length ≤ b.length + 1 ∧ O k c = (D k).toLinearMap ∘ₗ O k b
  | [] => ⟨[], by simp [O]⟩
  | y :: b => by
    have ⟨c, h, i⟩ := B b
    have ⟨d, j, l⟩ := A [y] c
    refine ⟨D k y :: d, by grind, ?_⟩
    ext
    simp [O, i, l]
    ring

theorem E : ∀ a b : List (MvPolynomial ℕ k), ∃ c, c.length ≤ a.length + b.length ∧ O k a ∘ₗ O k b = O k c
  | [], b => ⟨[], by simp [O]⟩
  | x :: a, b => by
    have ⟨c, h, i⟩ := B b
    have ⟨d, j, l⟩ := E a c
    have ⟨e, m, n⟩ := A (b.map (x * ·)) d
    refine ⟨e, by grind, ?_⟩
    have : O k (b.map (x * ·)) = LinearMap.mulLeft k x ∘ₗ O k b := by
      clear * -
      induction b <;> ext <;> simp_all [O, mul_add, mul_assoc]
    rw [n, this, ← l, i]
    rfl

@[simp]
theorem d n : D k (X n) = X (n + 1) := mkDerivation_X ..

theorem T : ∀ (a : List (MvPolynomial ℕ k)) M, (∀ m, O k a (X (M + m)) = 0) → ∀ x ∈ a, x = 0
  | [], _, _ => by simp
  | c :: a, M, h => by
    have z : c = 0 := by
      let m := M + c.vars.sup id
      let φ := aeval (R := k) fun j ↦ if j ∈ Set.Iic m then X j else (0 : MvPolynomial ℕ k)
      have t a : ∀ n > m, φ (O k a (X n)) = 0 := by
        induction a <;> simp_all [O, φ]
        grind
      have : φ (O k (c :: a) (X m)) = 0 := by simp only [m, h, map_zero]
      have i : φ c = c := aeval_ite_mem_eq_self _ fun j i ↦ by grind [Finset.le_sup (f := id) i]
      have := t a (m + 1)
      clear h
      simp_all [O, φ]
    exact List.forall_mem_cons.2 ⟨z, T a (M + 1) fun m ↦ by simpa [O, z, add_right_comm] using h m⟩

theorem OMA.solution : type_of% @OMA.S_mo_460490.main := by
  refine ⟨?_, fun R _ E _ _ η M _ _ ↦ ⟨⟨fun g ↦ ⟨fun r ↦ .proj r ∘ₗ Submodule.subtype _ ∘ₗ g, fun h ↦ LinearMap.ext (g · |>.2 h)⟩, fun f ↦ .codRestrict _ (.pi f.1) fun m _ _ h ↦ LinearMap.congr_fun (f.2 h) m, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩, fun k _ ↦ ⟨fun r f h n i ↦ ?_, E, fun a ↦ ⟨fun h ↦ T a 0 (by simp [h]), fun h ↦ ?_⟩⟩⟩
  · intro F _ ι e c
    have : DirectedSystem F fun _ _ h ↦ ι h := ⟨fun r x ↦ by simp [e], fun i j k h l x ↦ by simp [c h l]⟩
    exact ⟨(inferInstance : CommRing (DirectLimit F fun _ _ h ↦ ι h)), of F fun _ _ h ↦ ι h, fun _ _ ↦ rfl, fun h ↦ RingHom.ext fun x ↦ of_f (f := fun _ _ h ↦ ι h) h x, fun S _ g h ↦ ⟨lift F (fun _ _ h ↦ ι h) S g fun i j l x ↦ congr($(h l) x), fun _ ↦ rfl, fun G i ↦ hom_ext _ i⟩, fun h ↦ DirectLimit.mk_injective _ fun _ _ ↦ h⟩
  · have : f ∈ supported k {j | j < r} := mem_supported.2 h
    let S := supported k {j | j < r + 1}
    suffices f ∈ S ∧ D k f ∈ S from mem_supported.1 this.2 i
    refine Algebra.adjoin_induction (fun _ ⟨i, h, j⟩ ↦ ?_) (fun c ↦ ⟨algebraMap_mem _ c, by simp⟩) (fun _ _ _ _ h i ↦ ⟨add_mem h.1 i.1, by simpa using add_mem h.2 i.2⟩) (fun _ _ _ _ h i ↦ ⟨mul_mem h.1 i.1, by simpa using add_mem (mul_mem h.1 i.2) (mul_mem i.1 h.2)⟩) this
    · have : i < r := h
      rw [← j, d]
      exact ⟨Algebra.subset_adjoin ⟨i, by grind, rfl⟩, Algebra.subset_adjoin ⟨i + 1, by grind, rfl⟩⟩
  · induction a <;> simp_all [O]
