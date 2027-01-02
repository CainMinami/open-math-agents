import OMAStatements.S_arxiv_2106_11587_c2
import Mathlib

namespace QChar
open OMA.S_arxiv_2106_11587_c2 Finset

section Count
variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]

/-- tuples of cyclic generators of a submodule of Jordan type `l` -/
def Gen (N : V →ₗ[F] V) {k : ℕ} (l : Fin k → ℕ) : Type :=
  {v : Fin k → V // (∀ i, (N ^ l i) (v i) = 0) ∧ LinearIndependent F (fun i => (N ^ (l i - 1)) (v i))}

/-- number of elements of the kernel of `N ^ a` -/
noncomputable def Y (N : V →ₗ[F] V) (a : ℕ) : ℕ := Nat.card (LinearMap.ker (N ^ a))

instance (N : V →ₗ[F] V) {k : ℕ} (l : Fin k → ℕ) : Finite (Gen N l) := by unfold Gen; infer_instance

lemma card_comap (f : V →ₗ[F] V) (U : Submodule F V) (h : U ≤ LinearMap.range f) :
    Nat.card (U.comap f) = Nat.card U * Nat.card (LinearMap.ker f) := by
  let g : U.comap f →ₗ[F] U := f.restrict (fun x hx => hx)
  have hg : Function.Surjective g := by
    rintro ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := h hu
    exact ⟨⟨x, hu⟩, rfl⟩
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker g),
    Nat.card_congr (g.quotKerEquivOfSurjective hg).toEquiv, mul_comm]
  congr 1
  refine Nat.card_congr ⟨fun x => ⟨x.1.1, ?_⟩, fun x => ⟨⟨x.1, ?_⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have := x.2
    rw [LinearMap.mem_ker] at this ⊢
    exact congrArg Subtype.val this
  · have := x.2
    rw [LinearMap.mem_ker] at this
    rw [Submodule.mem_comap, this]; exact zero_mem _
  · rw [LinearMap.mem_ker]; exact Subtype.ext x.2

lemma fiber_card (N : V →ₗ[F] V) {k : ℕ} (l : Fin k → ℕ) (a : ℕ) (ha : 0 < a) (hl : ∀ i, a ≤ l i)
    (v : Gen N l) :
    Nat.card {w : V // (N ^ a) w = 0 ∧
      (N ^ (a - 1)) w ∉ Submodule.span F (Set.range fun i => (N ^ (l i - 1)) (v.1 i))} +
      Nat.card F ^ k * Y N (a - 1) = Y N a := by
  set U := Submodule.span F (Set.range fun i => (N ^ (l i - 1)) (v.1 i)) with hU
  have hUr : U ≤ LinearMap.range (N ^ (a - 1)) := by
    rw [hU, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(N ^ (l i - a)) (v.1 i), ?_⟩
    rw [← Module.End.mul_apply, ← pow_add]
    congr 2; have := hl i; omega
  have hUk : ∀ u ∈ U, N u = 0 := by
    intro u hu
    have : U ≤ LinearMap.ker N := by
      rw [hU, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change N _ = 0
      rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by have := hl i; omega)]
      exact v.2.1 i
    exact this hu
  have hUc : Nat.card U = Nat.card F ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_span_eq_card v.2.2, Fintype.card_fin]
  have h1 := card_comap (N ^ (a - 1)) U hUr
  rw [hUc] at h1
  unfold Y
  rw [← h1]
  have hle : ∀ w, (N ^ (a - 1)) w ∈ U → (N ^ a) w = 0 := by
    intro w hw
    have := hUk _ hw
    rwa [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel ha] at this
  rw [← Nat.card_sum]
  classical
  refine Nat.card_congr ⟨fun x => x.elim (fun w => ⟨w.1, w.2.1⟩) (fun w => ⟨w.1, hle _ w.2⟩),
    fun w => if h : (N ^ (a - 1)) w.1 ∈ U then Sum.inr ⟨w.1, h⟩ else Sum.inl ⟨w.1, w.2, h⟩, ?_, ?_⟩
  · rintro (w | w)
    · simp [w.2.2]
    · have : (N ^ (a - 1)) w.1 ∈ U := w.2
      simp [this]
  · intro w
    by_cases h : (N ^ (a - 1)) w.1 ∈ U <;> simp [h]

omit [Finite F] [Module F V] [AddCommGroup V] [Field F] [Finite V] in
lemma sig_ext {α : Type} {P : α → V → Prop} (p q : Σ a, {w : V // P a w}) (h : p.1 = q.1)
    (h' : p.2.1 = q.2.1) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  obtain rfl : a = a' := h
  exact congrArg _ (Subtype.ext h')

lemma gen_card (N : V →ₗ[F] V) : ∀ (k : ℕ) (l : Fin k → ℕ), Antitone l → (∀ i, 0 < l i) →
    (Nat.card (Gen N l) : ℚ) =
      ∏ i, ((Y N (l i) : ℚ) - (Nat.card F : ℚ) ^ (i : ℕ) * Y N (l i - 1)) := by
  intro k
  induction k with
  | zero =>
    intro l _ _
    have : Nat.card (Gen N l) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩,
        ⟨⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩⟩⟩
    simp [this]
  | succ k ih =>
    intro l hl h0
    let l' : Fin k → ℕ := fun i => l i.castSucc
    let a := l (Fin.last k)
    have e : Gen N l ≃ Σ v : Gen N l', {w : V // (N ^ a) w = 0 ∧
        (N ^ (a - 1)) w ∉ Submodule.span F (Set.range fun i => (N ^ (l' i - 1)) (v.1 i))} :=
      { toFun := fun v => ⟨⟨fun i => v.1 i.castSucc, fun i => v.2.1 _,
            ((linearIndependent_fin_succ').1 v.2.2).1⟩,
          ⟨v.1 (Fin.last k), v.2.1 _, ((linearIndependent_fin_succ').1 v.2.2).2⟩⟩
        invFun := fun p => ⟨Fin.snoc (α := fun _ => V) p.1.1 p.2.1, by
            intro i
            refine Fin.lastCases ?_ (fun i => ?_) i
            · simpa using p.2.2.1
            · simpa using p.1.2.1 i, by
            have key : Fin.init (fun i => (N ^ (l i - 1)) (Fin.snoc (α := fun _ => V) p.1.1 p.2.1 i)) =
                fun i => (N ^ (l' i - 1)) (p.1.1 i) := by
              funext i; simp [Fin.init, l']
            rw [linearIndependent_fin_succ', key]
            refine ⟨p.1.2.2, ?_⟩
            have := p.2.2.2
            rwa [Fin.snoc_last]⟩
        left_inv := fun v => Subtype.ext (by
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp)
        right_inv := fun p => by
          apply sig_ext
          · apply Subtype.ext; funext i; simp
          · simp }
    have ha : 0 < a := h0 _
    have hla : ∀ i, a ≤ l' i := fun i => hl (Fin.le_last _)
    haveI : Fintype (Gen N l') := Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_sigma, Fin.prod_univ_castSucc]
    have hf : ∀ v : Gen N l', (Nat.card {w : V // (N ^ a) w = 0 ∧
        (N ^ (a - 1)) w ∉ Submodule.span F (Set.range fun i => (N ^ (l' i - 1)) (v.1 i))} : ℚ) =
        (Y N a : ℚ) - (Nat.card F : ℚ) ^ k * Y N (a - 1) := by
      intro v
      have := fiber_card N l' a ha hla v
      rw [← this]; push_cast; ring
    rw [Nat.cast_sum, sum_congr rfl fun v _ => hf v, sum_const, card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, ih l' (fun i j h => hl (by simpa using h)) (fun i => h0 _)]
    rfl
end Count

section Mat
variable {F : Type} [Field F]

/-- injective intertwiners -/
def Inj {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m F) (C : Matrix n n F) : Type :=
  {f : (m → F) →ₗ[F] (n → F) // Function.Injective f ∧ ∀ x, f (A.mulVec x) = C.mulVec (f x)}

lemma inj_card {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m F) (C : Matrix n n F) :
    Nat.card (Inj A C) = stat A C * Nat.card (Inj A A) := by
  unfold stat
  rw [← Nat.card_prod]
  symm
  let W := {W : Submodule F (n → F) //
    ∃ e : (m → F) ≃ₗ[F] W, ∀ x, (e (A.mulVec x) : n → F) = C.mulVec (e x)}
  let ε : ∀ w : W, (m → F) ≃ₗ[F] w.1 := fun w => w.2.choose
  have hε : ∀ (w : W) x, (ε w (A.mulVec x) : n → F) = C.mulVec (ε w x) := fun w => w.2.choose_spec
  let Ψ : W × Inj A A → Inj A C := fun p =>
    ⟨p.1.1.subtype ∘ₗ (ε p.1).toLinearMap ∘ₗ p.2.1,
      Subtype.val_injective.comp ((ε p.1).injective.comp p.2.2.1), fun x => by
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe]
        rw [p.2.2.2, hε]⟩
  have hr : ∀ p, LinearMap.range (Ψ p).1 = p.1.1 := by
    intro p
    have hs : Function.Surjective p.2.1 := LinearMap.injective_iff_surjective.1 p.2.2.1
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact Subtype.prop _
    · intro hy
      obtain ⟨z, hz⟩ := (ε p.1).surjective ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hs z
      exact ⟨x, congrArg Subtype.val hz⟩
  refine Nat.card_eq_of_bijective Ψ ⟨?_, ?_⟩
  · rintro ⟨w, a⟩ ⟨w', a'⟩ h
    have h1 : w = w' := Subtype.ext (by rw [← hr (w, a), ← hr (w', a'), h])
    subst h1
    have h2 : a = a' := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      have := LinearMap.congr_fun (congrArg Subtype.val h) x
      exact (ε w).injective (Subtype.ext this)
    rw [h2]
  · rintro ⟨f, hf, hc⟩
    let e := LinearEquiv.ofInjective f hf
    let w : W := ⟨LinearMap.range f, e, fun x => hc x⟩
    have ha : ∀ x, ((ε w ((ε w).symm (e x))) : n → F) = f x := by
      intro x; rw [LinearEquiv.apply_symm_apply]; rfl
    refine ⟨⟨w, ⟨(ε w).symm.toLinearMap ∘ₗ e.toLinearMap,
      (ε w).symm.injective.comp e.injective, fun x => ?_⟩⟩, ?_⟩
    · apply (ε w).injective
      apply Subtype.ext
      rw [hε]
      change ((ε w ((ε w).symm (e (A.mulVec x)))) : n → F) = C.mulVec (ε w ((ε w).symm (e x)))
      rw [ha, ha, hc]
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      exact ha x

variable {k : ℕ} {l : Fin k → ℕ}

/-- `A - 1` as a linear map -/
noncomputable def nil {n : Type} [Fintype n] (C : Matrix n n F) : (n → F) →ₗ[F] (n → F) :=
  C.mulVecLin - 1

lemma nil_jordan (x : (Σ i, Fin (l i)) → F) (i : Fin k) (j : Fin (l i)) :
    nil (jordan F l) x ⟨i, j⟩ = if h : j.1 + 1 < l i then x ⟨i, ⟨j.1 + 1, h⟩⟩ else 0 := by
  classical
  have h1 : (jordan F l).mulVec x ⟨i, j⟩ =
      x ⟨i, j⟩ + if h : j.1 + 1 < l i then x ⟨i, ⟨j.1 + 1, h⟩⟩ else 0 := by
    have : ∀ p : Σ i, Fin (l i), jordan F l ⟨i, j⟩ p * x p =
        (if p = ⟨i, j⟩ then x p else 0) +
          (if (p.1 = i ∧ j.1 + 1 = p.2.1) then x p else 0) := by
      intro p
      unfold jordan
      by_cases h : p = ⟨i, j⟩
      · subst h; simp
      · rw [if_neg h]
        simp only [eq_comm (a := (⟨i, j⟩ : Σ i, Fin (l i))), h, false_or, eq_comm (a := i)]
        split_ifs <;> simp
    rw [Matrix.mulVec, dotProduct, sum_congr rfl fun p _ => this p, sum_add_distrib, sum_ite_eq',
      if_pos (mem_univ _)]
    congr 1
    split_ifs with h
    · rw [sum_eq_single ⟨i, ⟨j.1 + 1, h⟩⟩]
      · simp
      · rintro ⟨i', j'⟩ _ hne
        rw [if_neg]
        rintro ⟨h1, h2⟩
        simp only at h1 h2
        subst h1
        exact hne (by congr; ext; exact h2.symm)
      · simp
    · refine sum_eq_zero ?_
      rintro ⟨i', j'⟩ _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      simp only at h1 h2
      subst h1
      exact h (by rw [h2]; exact j'.2)
  simp only [nil, LinearMap.sub_apply, Matrix.mulVecLin_apply, Module.End.one_apply, Pi.sub_apply, h1]
  ring

lemma nil_jordan_pow (a : ℕ) : ∀ (x : (Σ i, Fin (l i)) → F) (i : Fin k) (j : Fin (l i)),
    (nil (jordan F l) ^ a) x ⟨i, j⟩ = if h : j.1 + a < l i then x ⟨i, ⟨j.1 + a, h⟩⟩ else 0 := by
  induction a with
  | zero => intro x i j; simp
  | succ a ih =>
    intro x i j
    rw [pow_succ, Module.End.mul_apply, ih]
    by_cases h : j.1 + a < l i
    · rw [dif_pos h, nil_jordan]; simp only [add_assoc]
    · rw [dif_neg h, dif_neg (by omega)]

lemma Y_jordan [Finite F] (a : ℕ) :
    Y (nil (jordan F l)) a = Nat.card F ^ (∑ i, min a (l i)) := by
  classical
  unfold Y
  have e : LinearMap.ker (nil (jordan F l) ^ a) ≃ ((Σ i, Fin (min a (l i))) → F) :=
    { toFun := fun x p => x.1 ⟨p.1, ⟨p.2.1, by have := p.2.2; omega⟩⟩
      invFun := fun y => ⟨fun p => if h : p.2.1 < a then y ⟨p.1, ⟨p.2.1, by have := p.2.2; omega⟩⟩ else 0, by
        rw [LinearMap.mem_ker]
        funext ⟨i, j⟩
        rw [nil_jordan_pow]; simp⟩
      left_inv := fun x => Subtype.ext (by
        funext ⟨i, j⟩
        by_cases h : j.1 < a
        · simp [h]
        · have hj := j.2
          have h2 := congrFun (LinearMap.mem_ker.1 x.2) ⟨i, ⟨j.1 - a, by omega⟩⟩
          rw [nil_jordan_pow, dif_pos (show j.1 - a + a < l i by omega)] at h2
          simp only [h, dif_neg, not_false_eq_true]
          rw [Pi.zero_apply] at h2
          rw [← h2]; apply congrArg x.1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_)); change j.1 - a + a = j.1; omega)
      right_inv := fun y => by
        funext ⟨i, j⟩
        have : j.1 < a := by have := j.2; omega
        simp [this] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Σ i, _)]
  simp

lemma nil_single (a : ℕ) (i : Fin k) (j : Fin (l i)) :
    (nil (jordan F l) ^ a) (Pi.single ⟨i, j⟩ 1) =
      if h : a ≤ j.1 then Pi.single ⟨i, ⟨j.1 - a, by omega⟩⟩ 1 else 0 := by
  classical
  funext ⟨i', j'⟩
  rw [nil_jordan_pow]
  by_cases h : i' = i
  · subst h
    split_ifs with h1 h2 h2
    · simp only [Pi.single_apply, Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff]
      congr 1; apply propext; omega
    · simp only [Pi.single_apply, Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff, Pi.zero_apply]
      rw [if_neg (by omega)]
    · simp only [Pi.single_apply, Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff]
      rw [if_neg (by omega)]
    · rfl
  · split_ifs <;> simp [Pi.single_apply, h]

lemma inter_pow {m n : Type} [Fintype m] [Fintype n] {A : Matrix m m F} {C : Matrix n n F}
    (f : (m → F) →ₗ[F] (n → F)) (hf : ∀ x, f (A.mulVec x) = C.mulVec (f x)) (a : ℕ) :
    ∀ x, (nil C ^ a) (f x) = f ((nil A ^ a) x) := by
  induction a with
  | zero => intro x; simp
  | succ a ih =>
    intro x
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
    congr 1
    simp [nil, hf]

/-- the intertwiner with prescribed generators -/
noncomputable def build {n : Type} [Fintype n] (C : Matrix n n F) (l : Fin k → ℕ)
    (v : Fin k → (n → F)) : ((Σ i, Fin (l i)) → F) →ₗ[F] (n → F) :=
  Fintype.linearCombination F (fun p => (nil C ^ (l p.1 - 1 - p.2.1)) (v p.1))

lemma build_single {n : Type} [Fintype n] (C : Matrix n n F) (v : Fin k → (n → F)) (p : Σ i, Fin (l i)) :
    build C l v (Pi.single p 1) = (nil C ^ (l p.1 - 1 - p.2.1)) (v p.1) := by
  unfold build; rw [Fintype.linearCombination_apply_single, one_smul]

lemma build_inter {n : Type} [Fintype n] (C : Matrix n n F) (v : Fin k → (n → F))
    (hv : ∀ i, (nil C ^ l i) (v i) = 0) :
    ∀ x, build C l v ((jordan F l).mulVec x) = C.mulVec (build C l v x) := by
  classical
  have h : build C l v ∘ₗ nil (jordan F l) = nil C ∘ₗ build C l v := by
    refine (Pi.basisFun F _).ext ?_
    rintro ⟨i, j⟩
    have hj := j.2
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, build_single,
      ← pow_one (nil (jordan F l)), nil_single, ← Module.End.mul_apply, ← pow_succ']
    split_ifs with h
    · rw [build_single]; dsimp only; congr 2; omega
    · rw [map_zero]; dsimp only
      rw [show l i - 1 - j.1 + 1 = l i by omega, hv]
  intro x
  have h1 := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply, nil, LinearMap.sub_apply, Matrix.mulVecLin_apply,
    Module.End.one_apply, map_sub] at h1
  exact sub_left_inj.1 h1

lemma build_injective {n : Type} [Fintype n] (C : Matrix n n F) (v : Fin k → (n → F))
    (h0 : ∀ i, 0 < l i) (hv : ∀ i, (nil C ^ l i) (v i) = 0)
    (hi : LinearIndependent F (fun i => (nil C ^ (l i - 1)) (v i))) :
    Function.Injective (build C l v) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have step : ∀ m, (∀ i (j : Fin (l i)), m + 1 ≤ j.1 → x ⟨i, j⟩ = 0) →
      ∀ i (j : Fin (l i)), m ≤ j.1 → x ⟨i, j⟩ = 0 := by
    intro m hm i j hj
    have h1 := inter_pow (build C l v) (build_inter C v hv) m x
    rw [hx, map_zero] at h1
    have h2 : build C l v ((nil (jordan F l) ^ m) x) =
        ∑ i, (if h : m < l i then x ⟨i, ⟨m, h⟩⟩ else 0) • (nil C ^ (l i - 1)) (v i) := by
      unfold build
      rw [Fintype.linearCombination_apply, Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single ⟨0, h0 i⟩]
      · rw [nil_jordan_pow]; simp
      · intro j _ hj
        have hj' : 0 < j.1 := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        rw [nil_jordan_pow]
        split_ifs with h
        · rw [hm i _ (by simp; omega), zero_smul]
        · rw [zero_smul]
      · simp
    rw [← h1] at h2
    have h3 := Fintype.linearIndependent_iff.1 hi _ h2.symm i
    by_cases hjm : j.1 = m
    · rw [dif_pos (by rw [← hjm]; exact j.2)] at h3
      rw [← h3]; congr 2; exact Fin.ext hjm
    · exact hm i j (by omega)
  have all : ∀ s, ∀ i (j : Fin (l i)), (∑ i, l i) - s ≤ j.1 → x ⟨i, j⟩ = 0 := by
    intro s
    induction s with
    | zero =>
      intro i j hj
      have := single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have := j.2; omega
    | succ s ih =>
      by_cases h : s < ∑ i, l i
      · apply step
        intro i j hj
        exact ih i j (by omega)
      · intro i j hj; exact ih i j (by omega)
  funext ⟨i, j⟩
  exact all (∑ i, l i) i j (by omega)

lemma inj_gen {n : Type} [Fintype n] (C : Matrix n n F) (h0 : ∀ i, 0 < l i) :
    Nat.card (Inj (jordan F l) C) = Nat.card (Gen (nil C) l) := by
  classical
  have hw : ∀ (f : Inj (jordan F l) C) i (j : Fin (l i)), (nil C ^ (l i - 1 - j.1))
      (f.1 (Pi.single ⟨i, ⟨l i - 1, by have := h0 i; omega⟩⟩ 1)) = f.1 (Pi.single ⟨i, j⟩ 1) := by
    intro f i j
    have hj := j.2
    rw [inter_pow f.1 f.2.2, nil_single, dif_pos (by simp)]
    congr; simp; omega
  refine Nat.card_eq_of_bijective (fun f => ⟨fun i =>
    f.1 (Pi.single ⟨i, ⟨l i - 1, by have := h0 i; omega⟩⟩ 1), fun i => ?_, ?_⟩) ⟨?_, ?_⟩
  · rw [inter_pow f.1 f.2.2, nil_single, dif_neg (by have := h0 i; simp; omega), map_zero]
  · have : (fun i => (nil C ^ (l i - 1)) (f.1 (Pi.single ⟨i, ⟨l i - 1, by have := h0 i; omega⟩⟩ 1))) =
        f.1 ∘ (fun p : Σ i, Fin (l i) => Pi.single p (1 : F)) ∘ fun i => ⟨i, ⟨0, h0 i⟩⟩ := by
      funext i
      exact hw f i ⟨0, h0 i⟩
    rw [this]
    have h1 : LinearIndependent F (fun p : Σ i, Fin (l i) => (Pi.single p (1 : F) : (Σ i, Fin (l i)) → F)) := by
      have := (Pi.basisFun F (Σ i, Fin (l i))).linearIndependent
      convert this using 1
      funext p; simp
    exact (h1.comp _ (fun a b h => by simpa using congrArg Sigma.fst h)).map' f.1
      (LinearMap.ker_eq_bot.2 f.2.1)
  · intro f g h
    apply Subtype.ext
    refine (Pi.basisFun F _).ext ?_
    rintro ⟨i, j⟩
    rw [Pi.basisFun_apply, ← hw f, ← hw g]
    exact congrArg _ (congrFun (congrArg Subtype.val h) i)
  · rintro ⟨v, hv, hi⟩
    refine ⟨⟨build C l v, build_injective C v h0 hv hi, build_inter C v hv⟩, ?_⟩
    apply Subtype.ext
    funext i
    change build C l v _ = _
    rw [build_single]; simp

lemma count [Finite F] {n : Type} [Fintype n] (C : Matrix n n F) (hl : Antitone l) (h0 : ∀ i, 0 < l i) :
    (stat (jordan F l) C : ℚ) * Nat.card (Inj (jordan F l) (jordan F l)) =
      ∏ i, ((Y (nil C) (l i) : ℚ) - (Nat.card F : ℚ) ^ (i : ℕ) * Y (nil C) (l i - 1)) := by
  classical
  haveI : Finite (n → F) := Pi.finite
  rw [← gen_card (nil C) k l hl h0, ← inj_gen C h0, inj_card _ C]; push_cast; ring

lemma aut_card [Finite F] (hl : Antitone l) (h0 : ∀ i, 0 < l i) :
    (Nat.card (Inj (jordan F l) (jordan F l)) : ℚ) =
      ∏ i : Fin k, ((Nat.card F : ℚ) ^ (∑ j, min (l i) (l j)) -
        (Nat.card F : ℚ) ^ ((i : ℕ) + ∑ j, min (l i - 1) (l j))) := by
  classical
  rw [inj_gen _ h0, gen_card (nil (jordan F l)) k l hl h0]
  refine prod_congr rfl fun i _ => ?_
  rw [Y_jordan, Y_jordan]; push_cast; rw [pow_add]

lemma aut_pos [Finite F] : 0 < Nat.card (Inj (jordan F l) (jordan F l)) := by
  classical
  haveI : Finite (Inj (jordan F l) (jordan F l)) := by
    haveI : Finite (((Σ i, Fin (l i)) → F) →ₗ[F] ((Σ i, Fin (l i)) → F)) :=
      Finite.of_injective (fun f => (f : ((Σ i, Fin (l i)) → F) → ((Σ i, Fin (l i)) → F)))
        DFunLike.coe_injective
    unfold Inj; infer_instance
  haveI : Nonempty (Inj (jordan F l) (jordan F l)) :=
    ⟨⟨LinearMap.id, Function.injective_id, fun _ => rfl⟩⟩
  exact Nat.card_pos

lemma Y_zero {n : Type} [Fintype n] (C : Matrix n n F) : Y (nil C) 0 = 1 := by
  unfold Y
  rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]; simp

lemma Y_succ [Finite F] {n : Type} [Fintype n] (C : Matrix n n F) (a : ℕ) :
    (Y (nil C) (a + 1) : ℚ) = Y (nil C) a +
      ((Nat.card F : ℚ) ^ (a + 1) - (Nat.card F : ℚ) ^ a) * blockStat C (a + 1) := by
  have h1 := count (l := fun _ : Fin 1 => a + 1) C (fun _ _ _ => le_rfl) (fun _ => Nat.succ_pos a)
  rw [aut_card (fun _ _ _ => le_rfl) (fun _ => Nat.succ_pos a)] at h1
  simp at h1
  unfold blockStat
  linear_combination -h1
end Mat

section Poly
open MvPolynomial

/-- kernel sizes as linear polynomials in the single-block statistics -/
noncomputable def L (a : ℕ) : MvPolynomial ℕ (Polynomial ℚ) :=
  1 + ∑ b ∈ range a, C (Polynomial.X ^ (b + 1) - Polynomial.X ^ b) * X (b + 1)

/-- one factor -/
noncomputable def R (i a : ℕ) : MvPolynomial ℕ (Polynomial ℚ) := L a - C (Polynomial.X ^ i) * L (a - 1)

lemma eval_L {F : Type} [Field F] [Finite F] {n : Type} [Fintype n] (M : Matrix n n F) (a : ℕ) :
    eval₂ (Polynomial.evalRingHom (Nat.card F : ℚ)) (fun a => (blockStat M a : ℚ)) (L a) =
      Y (nil M) a := by
  induction a with
  | zero => simp [L, Y_zero]
  | succ a ih =>
    rw [Y_succ, ← ih]
    unfold L
    rw [sum_range_succ, ← add_assoc, eval₂_add]
    congr 1
    simp

lemma L_deg (a : ℕ) : (L a).totalDegree ≤ 1 := by
  unfold L
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finsetSum_le fun b _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

lemma coeff_L (a c : ℕ) (h : a < c) : coeff (Finsupp.single c 1) (L a) = 0 := by
  unfold L
  rw [coeff_add, coeff_one, if_neg (by
    intro h; have := congrArg (fun f => f c) h; simp at this), coeff_sum, zero_add]
  refine sum_eq_zero fun b hb => ?_
  have := mem_range.1 hb
  rw [coeff_C_mul, coeff_X, if_neg, mul_zero]
  rw [Finsupp.single_left_inj one_ne_zero]; omega

lemma R_deg (i a : ℕ) (ha : 0 < a) : (R i a).totalDegree = 1 := by
  apply le_antisymm
  · unfold R
    refine (totalDegree_sub _ _).trans (max_le (L_deg _) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact L_deg (a - 1)
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h1 : coeff (Finsupp.single (b + 1) 1) (R i (b + 1)) = Polynomial.X ^ (b + 1) - Polynomial.X ^ b := by
      have h2 : L (b + 1) = L b + C (Polynomial.X ^ (b + 1) - Polynomial.X ^ b) * X (b + 1) := by
        unfold L; rw [sum_range_succ, add_assoc]
      unfold R
      rw [coeff_sub, h2, coeff_add, coeff_C_mul, coeff_C_mul, Nat.add_sub_cancel,
        coeff_L b _ (by omega), coeff_X]
      simp
    have h3 : Finsupp.single (b + 1) 1 ∈ (R i (b + 1)).support := by
      rw [mem_support_iff, h1, sub_ne_zero]
      intro h
      have := congrArg Polynomial.natDegree h
      simp at this
    have := le_totalDegree h3
    simpa using this

lemma prod_deg {k : ℕ} (l : Fin k → ℕ) (h0 : ∀ i, 0 < l i) (s : Finset (Fin k)) :
    (∏ i ∈ s, R (i : Fin k).val (l i)).totalDegree = #s ∧ ∏ i ∈ s, R (i : Fin k).val (l i) ≠ 0 := by
  classical
  have hne : ∀ i : Fin k, R i (l i) ≠ 0 := fun i h => by
    have := R_deg i (l i) (h0 i)
    rw [h] at this; simp at this
  refine ⟨?_, prod_ne_zero_iff.2 fun i _ => hne i⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, totalDegree_mul_of_isDomain (hne i) (prod_ne_zero_iff.2 fun i _ => hne i), ih,
      R_deg _ _ (h0 i), card_insert_of_notMem hi, add_comm]

lemma L_supp {S : Set ℕ} (a : ℕ) (h : ∀ b, b < a → b + 1 ∈ S) : L a ∈ supported (Polynomial ℚ) S := by
  unfold L
  refine add_mem (one_mem _) (sum_mem fun b hb => mul_mem ?_ ?_)
  · exact Subalgebra.algebraMap_mem _ _
  · exact X_mem_supported.2 (h b (mem_range.1 hb))
end Poly

end QChar

open QChar Finset OMA.S_arxiv_2106_11587_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11587_c2.main := by
  intro k l hl h0
  refine ⟨∏ i : Fin k, R i (l i), ∏ i : Fin k, (Polynomial.X ^ (∑ j, min (l i) (l j)) -
    Polynomial.X ^ ((i : ℕ) + ∑ j, min (l i - 1) (l j))), ?_, ?_, ?_⟩
  · rw [(prod_deg l h0 univ).1]; simp
  · have h : ∏ i : Fin k, R i (l i) ∈ MvPolynomial.supported (Polynomial ℚ) {a | 1 ≤ a ∧ ∃ i, a ≤ l i} := by
      refine prod_mem fun i _ => sub_mem (L_supp _ fun b hb => ⟨by omega, i, hb⟩)
        (mul_mem (Subalgebra.algebraMap_mem _ _) (L_supp _ fun b hb => ⟨by omega, i, by omega⟩))
    intro a ha
    exact MvPolynomial.mem_supported.1 h ha
  · intro F _ _
    have hD : Polynomial.eval (Nat.card F : ℚ) (∏ i : Fin k, (Polynomial.X ^ (∑ j, min (l i) (l j)) -
        Polynomial.X ^ ((i : ℕ) + ∑ j, min (l i - 1) (l j)))) =
          Nat.card (Inj (jordan F l) (jordan F l)) := by
      rw [aut_card hl h0, Polynomial.eval_prod]; simp
    rw [hD]
    refine ⟨by exact_mod_cast aut_pos.ne', fun n C => ?_⟩
    rw [mul_comm, count C hl h0, MvPolynomial.eval₂_prod]
    refine prod_congr rfl fun i _ => ?_
    unfold R
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, eval_L, eval_L]
    simp
