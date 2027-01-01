import OMAStatements.S_mo_456046_c2

open OMA.S_mo_456046_c2 Module.End
namespace Hypercomplex456046
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A B C : Module.End ℂ V}

private theorem decompose {x : V} (h : Split A) :
    ∃ u ∈ A.eigenspace Complex.I, ∃ v ∈ A.eigenspace (-Complex.I), u + v = x :=
  Submodule.mem_sup.mp (Submodule.eq_top_iff'.mp h.codisjoint.eq_top x)

private theorem recover (sA : Split A) (sB : Split B) (h : Incidence A B C)
    (cc : ∀ x, C (C x) = -x) : ∀ x, A (B (C x)) = -x := by
  have step (t : ℂ) (ht : t = Complex.I ∨ t = -Complex.I)
      (x : V) (hx : x ∈ B.eigenspace t) : C x = A (B x) := by
    obtain ⟨u, hu, v, hv, rfl⟩ := decompose (x := x) sA
    obtain ⟨_, hp, hm⟩ := h t ht u hu v hv hx
    simp only [mem_eigenspace_iff, map_add, map_sub] at hp hm
    rw [mem_eigenspace_iff.mp hx, map_smul, map_add A,
      mem_eigenspace_iff.mp hu, mem_eigenspace_iff.mp hv, map_add]
    linear_combination (norm := module) (1/2 : ℂ) • hp + (1/2 : ℂ) • hm
  intro x
  rw [← cc x]
  obtain ⟨u, hu, v, hv, he⟩ := decompose (x := C x) sB
  rw [← he, map_add, map_add, map_add, step _ (.inl rfl) u hu, step _ (.inr rfl) v hv]

/-- If P-Q is invertible, it intertwines P with -Q. -/
private theorem transverse [FiniteDimensional ℂ V] (P Q : Module.End ℂ V)
    (pp : ∀ x, P (P x) = -x) (qq : ∀ x, Q (Q x) = -x)
    (inj : Function.Injective (P - Q)) :
    IsCompl (P.eigenspace Complex.I) (Q.eigenspace Complex.I) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    apply inj
    rw [map_zero, LinearMap.sub_apply, mem_eigenspace_iff.mp hx,
      mem_eigenspace_iff.mp hy, sub_self]
  · apply codisjoint_iff.mpr
    apply Submodule.eq_top_iff'.mpr
    intro x
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp inj) (Complex.I • x - Q x)
    have pu : P u = Complex.I • u := by
      apply inj
      calc
        _ = -Q ((P - Q) u) := by simp only [LinearMap.sub_apply, map_sub, pp, qq]; abel
        _ = _ := by
          rw [map_smul, hu, map_sub, map_smul, qq, smul_sub, smul_smul,
            Complex.I_mul_I, neg_one_smul]
          abel
    refine Submodule.mem_sup.mpr ⟨u, mem_eigenspace_iff.mpr pu, x-u,
      mem_eigenspace_iff.mpr ?_, by abel⟩
    rw [LinearMap.sub_apply, pu] at hu
    rw [map_sub, smul_sub]
    linear_combination (norm := module) hu

private theorem family [FiniteDimensional ℂ V]
    (sq : ∀ (a b c : ℝ) (x : V), pencil A B C a b c (pencil A B C a b c x) =
      -((↑(a^2 + b^2 + c^2) : ℂ) • x)) : SphereSplitting A B C := by
  have unit (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) (x : V) :
      pencil A B C a b c (pencil A B C a b c x) = -x := by
    rw [sq, h, Complex.ofReal_one, one_smul]
  intro a b c h
  have pair (d e f : ℝ) (g : d^2 + e^2 + f^2 = 1) (ne : (a,b,c) ≠ (d,e,f)) :
      IsCompl ((pencil A B C a b c).eigenspace Complex.I)
        ((pencil A B C d e f).eigenspace Complex.I) := by
    apply transverse _ _ (unit a b c h) (unit d e f g)
    have pos : (a-d)^2 + (b-e)^2 + (c-f)^2 ≠ 0 := by
      intro z
      apply ne
      have ha : a = d := by nlinarith [sq_nonneg (b-e), sq_nonneg (c-f)]
      have hb : b = e := by nlinarith [sq_nonneg (a-d), sq_nonneg (c-f)]
      have hc : c = f := by nlinarith [sq_nonneg (a-d), sq_nonneg (b-e)]
      rw [ha, hb, hc]
    have diff : pencil A B C a b c - pencil A B C d e f =
        pencil A B C (a-d) (b-e) (c-f) := by
      simp only [pencil, Complex.ofReal_sub, sub_smul]
      abel
    rw [diff]
    intro x y he
    have hh := congrArg (pencil A B C (a-d) (b-e) (c-f)) he
    rw [sq, sq, neg_inj] at hh
    exact smul_right_injective V (Complex.ofReal_ne_zero.mpr pos) hh
  refine ⟨unit a b c h, ?_, pair⟩
  have anti : (a,b,c) ≠ (-a,-b,-c) := by
    simp only [ne_eq, Prod.mk.injEq]
    rintro ⟨ha, hb, hc⟩
    have za : a = 0 := by linarith
    have zb : b = 0 := by linarith
    have zc : c = 0 := by linarith
    norm_num [za, zb, zc] at h
  have eq : (pencil A B C (-a) (-b) (-c)).eigenspace Complex.I =
      (pencil A B C a b c).eigenspace (-Complex.I) := by
    ext x
    simp only [mem_eigenspace_iff, pencil, Complex.ofReal_neg, neg_smul,
      LinearMap.add_apply, LinearMap.neg_apply, ← neg_add, neg_eq_iff_eq_neg]
  unfold Split
  rw [← eq]
  exact pair _ _ _ (by simpa only [neg_sq] using h) anti

end Hypercomplex456046
open Hypercomplex456046

theorem OMA.solution : type_of% @OMA.S_mo_456046_c2.main := by
  intro V _ _ _ _ A B C aa bb cc sA sB _sC
  suffices forward : (∀ x, A (B (C x)) = -x) → Incidence A B C ∧ SphereSplitting A B C from
    ⟨⟨fun h => (forward h).1, fun h => recover sA sB h cc⟩, fun h => (forward h).2⟩
  intro h
  have ab (x : V) : A (B x) = C x := by
    simpa only [cc, map_neg, neg_inj] using h (C x)
  have bc (x : V) : B (C x) = A x := by
    simpa only [aa, map_neg, neg_inj] using congrArg A (h x)
  have cb (x : V) : C (B x) = -A x := by rw [← ab, bb, map_neg]
  have ca (x : V) : C (A x) = B x := by simpa only [cc, map_neg, neg_inj] using (congrArg C (cb x)).symm
  have ba (x : V) : B (A x) = -C x := by rw [← bc, bb]
  have ac (x : V) : A (C x) = -B x := by rw [← ab, aa]
  constructor
  · intro t _ u hu v hv hx
    have hw : Complex.I • u + (-Complex.I) • v = A (u + v) := by
      rw [map_add, mem_eigenspace_iff.mp hu, mem_eigenspace_iff.mp hv]
    rw [mem_eigenspace_iff] at hx
    have diagonal (x : V) (he : B x = t • x) :
        A x ∈ B.eigenspace (-t) ∧ x + A x ∈ C.eigenspace t ∧
          x - A x ∈ C.eigenspace (-t) := by
      have hc : C x = t • A x := by rw [← ab, he, map_smul]
      simp only [mem_eigenspace_iff, ba, hc, neg_smul, map_sub, map_add, ca, he,
        smul_sub, smul_add]
      exact ⟨True.intro, add_comm _ _, by abel⟩
    dsimp only
    rw [hw]
    exact diagonal _ hx
  · apply family
    intro a b c x
    simp only [pencil, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      aa, bb, cc, ab, bc, ca, ba, cb, ac, Complex.ofReal_add, Complex.ofReal_pow]
    module
