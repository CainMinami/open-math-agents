import OMAStatements.S_mo_479364_c2

open CategoryTheory OMA.S_mo_479364_c2 Polynomial

namespace ArtinSchreierExample

variable {k : Type} [Field k]

theorem affine : AffineAlgebraic (ga k) := by
  refine ⟨CommAlgCat.of k k[X], inferInstance, fun R => aevalEquiv k R, ?_⟩
  intro R S f x
  change R at x
  apply Polynomial.algHom_ext
  change aeval (f.hom (x : R)) X = f.hom (aeval (x : R) X)
  simp

/-- 用迹为一的元素对余循环加权求和。 -/
theorem h90 : Hilbert90 (ga k) := by
  intro K L _ _ _ _ _ _ _ _
  dsimp only
  intro c hc
  change (L ≃ₐ[K] L) → L at c
  change ∀ σ τ : L ≃ₐ[K] L, c (σ * τ) = c σ + σ (c τ) at hc
  obtain ⟨a, ha⟩ := Algebra.trace_surjective K L 1
  have hs : (∑ τ : L ≃ₐ[K] L, τ a) = 1 := by
    rw [← trace_eq_sum_automorphisms, ha, map_one]
  change ∃ b : L, ∀ σ : L ≃ₐ[K] L, c σ + σ b = b
  refine ⟨∑ τ : L ≃ₐ[K] L, c τ * τ a, ?_⟩
  intro σ
  have ht : (∑ τ : L ≃ₐ[K] L, (σ * τ) a) = 1 :=
    (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => τ a)).trans hs
  calc
    _ = (∑ τ : L ≃ₐ[K] L, c σ * (σ * τ) a) +
        ∑ τ : L ≃ₐ[K] L, σ (c τ * τ a) := by rw [← Finset.mul_sum, ht, mul_one, map_sum]
    _ = ∑ τ : L ≃ₐ[K] L, c (σ * τ) * (σ * τ) a := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro τ _
      rw [hc, add_mul, map_mul]
      rfl
    _ = _ := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => c τ * τ a)

/-- 若多项式在某一点取零值，则它在有理函数域中给出原点局部环的点。
在该点取值可以检测所有在原点不消失的正则函数。 -/
theorem germ_of_root {f : k[X]} {a : k} (ha : aeval a f = 0) :
    algebraMap k[X] (FractionRing k[X]) f ∈
      germ (ga k) (CommAlgCat.of k (FractionRing k[X])) := by
  intro u hu h0
  let i := IsScalarTower.toAlgHom k k[X] (FractionRing k[X])
  rw [show u (CommAlgCat.of k (FractionRing k[X])) (algebraMap k[X] (FractionRing k[X]) f) =
        i (u (CommAlgCat.of k k[X]) f) from hu (CommAlgCat.ofHom i) f]
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hz := (IsFractionRing.injective k[X] (FractionRing k[X]))
    (h.trans (map_zero (algebraMap k[X] (FractionRing k[X]))).symm)
  have he := hu (CommAlgCat.ofHom (aeval a)) f
  change u (CommAlgCat.of k k) (aeval a f) = aeval a (u (CommAlgCat.of k k[X]) f) at he
  rw [ha, hz, map_zero] at he
  exact h0 he

/-- 有理函数 X 和 1-X 都属于局部环点集，但其和 1 不属于。 -/
theorem no_local : ¬ HasLocalLaw (ga k) := by
  rintro ⟨L, j, hj⟩
  let R := CommAlgCat.of k (FractionRing k[X])
  let i := algebraMap k[X] (FractionRing k[X])
  have hX : i X ∈ germ (ga k) R := germ_of_root (a := 0) (by simp)
  have hY : i (1 - X) ∈ germ (ga k) R := germ_of_root (a := 1) (by simp)
  rw [← (hj R).2] at hX hY
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  have hs : (1 : FractionRing k[X]) ∈ germ (ga k) R := by
    rw [← (hj R).2]
    refine ⟨x + y, ?_⟩
    rw [map_add, hx, hy]
    change i X + i (1 - X) = 1
    rw [← map_add, add_sub_cancel, map_one]
  have h := hs (fun S => fun z : S => 1 - z) (by
    intro S T f z
    change S at z
    change 1 - f.hom z = f.hom (1 - z)
    rw [map_sub, map_one]) (by change (1 : k) - 0 ≠ 0; simp)
  change IsUnit ((1 : FractionRing k[X]) - 1) at h
  simp at h

variable (p : ℕ) [hp : Fact p.Prime]

private theorem freshman (R : CommAlgCat.{0} (ZMod p)) (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have : CharP R p := charP_of_injective_algebraMap (algebraMap (ZMod p) R).injective p
    exact add_pow_char x y p

def artin : ga (ZMod p) ⟶ ga (ZMod p) where
  app R := AddGrpCat.ofHom (show R →+ R from
    { toFun := fun x => x - x ^ p
      map_zero' := by simp [hp.out.ne_zero]
      map_add' := by intro x y; rw [freshman p R]; abel })
  naturality R S f := by
    apply AddGrpCat.ext
    intro x
    change R at x
    change f.hom x - (f.hom x) ^ p = f.hom (x - x ^ p)
    rw [map_sub, map_pow]

theorem not_iso : ¬ IsIso (artin p) := by
  intro h
  have hi := (ConcreteCategory.bijective_of_isIso
    ((artin p).app (CommAlgCat.of (ZMod p) (ZMod p)))).1
  apply one_ne_zero (α := ZMod p)
  apply hi
  change (1 : ZMod p) - 1 ^ p = 0 - 0 ^ p
  simp [hp.out.ne_zero]

private theorem killed {R : Type} [CommRing R] {x : R} (hx : IsNilpotent x) :
    ∃ n : ℕ, x ^ (p ^ n) = 0 := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, pow_eq_zero_of_le
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.out.two_le n)) hn⟩

private theorem fixed_zero {R : Type} [CommRing R] {x : R}
    (hx : IsNilpotent x) (he : x = x ^ p) : x = 0 := by
  obtain ⟨n, hn⟩ := killed p hx
  have hpow : ∀ m : ℕ, x ^ (p ^ m) = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, ← he]
  exact (hpow n).symm.trans hn

/-- 逐步求解，逆像为 x + x^p + ...，在每个幂零元上都是有限和。 -/
private theorem solve_nil (R : CommAlgCat.{0} (ZMod p)) (ε : R →ₐ[ZMod p] ZMod p)
    (x : R) (hx : ε x = 0) (n : ℕ) (hn : x ^ (p ^ n) = 0) :
    ∃ y : R, ε y = 0 ∧ y - y ^ p = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hn
    exact ⟨0, map_zero ε, by simp [this, hp.out.ne_zero]⟩
  | succ n ih =>
    rw [pow_succ', pow_mul] at hn
    obtain ⟨y, hy, he⟩ := ih (x ^ p) (by rw [map_pow, hx, zero_pow hp.out.ne_zero]) hn
    refine ⟨x + y, by rw [map_add, hx, hy, add_zero], ?_⟩
    rw [freshman p R, ← he]
    abel

theorem formal_iso : IsIso (formalMap (artin p)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro A
  rw [ConcreteCategory.isIso_iff_bijective]
  let R := A.obj.left
  let ε : R →ₐ[ZMod p] ZMod p := A.obj.hom.hom
  have nil : ∀ z : R, ε z = 0 → IsNilpotent z := A.property
  have nz : Nontrivial R := ⟨0, 1, fun h => zero_ne_one (α := ZMod p)
    (by simpa using congrArg ε h)⟩
  have : CharP R p := charP_of_injective_algebraMap (algebraMap (ZMod p) R).injective p
  constructor
  · intro x y he
    apply Subtype.ext
    let a : R := x.val
    let b : R := y.val
    have ha : ε a = 0 := x.property
    have hb : ε b = 0 := y.property
    have he' : a - a ^ p = b - b ^ p := congrArg Subtype.val he
    change a = b
    apply sub_eq_zero.mp
    apply fixed_zero p (nil (a - b) (by rw [map_sub, ha, hb, sub_self]))
    rw [sub_pow_char]
    linear_combination he'
  · intro x
    obtain ⟨n, hn⟩ := killed p (nil x.val x.property)
    obtain ⟨y, hy, he⟩ := solve_nil p R ε x.val x.property n hn
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩

end ArtinSchreierExample

open ArtinSchreierExample

theorem OMA.solution : type_of% @OMA.S_mo_479364_c2.main := by
  intro p hp
  refine ⟨affine, h90, no_local, ?_⟩
  intro P hG
  let F := P.ι ⋙ completion (ZMod p)
  let G : P.FullSubcategory := ⟨ga (ZMod p), hG⟩
  let f : G ⟶ G := ObjectProperty.homMk (artin p)
  have hn : ¬ F.ReflectsIsomorphisms := by
    intro h
    have hi : IsIso (F.map f) := formal_iso p
    have hf : IsIso f := isIso_of_reflects_iso f F
    exact not_iso p (P.ι.map_isIso f)
  refine ⟨hn, ?_⟩
  intro Q h
  rintro ⟨R, ⟨e⟩⟩
  have h₁ := reflectsIsomorphisms_of_iso e.symm
  have h₂ := reflectsIsomorphisms_of_comp (Q.lift F h) R
  exact hn (reflectsIsomorphisms_of_iso (Q.liftCompιIso F h))
