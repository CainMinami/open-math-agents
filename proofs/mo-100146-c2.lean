import OMAStatements.S_mo_100146_c2

noncomputable section
namespace OMA.S_mo_100146_c2

open CategoryTheory TensorProduct
open scoped Simplicial

variable {S : SSet.{0}} {A : Type} [AddCommGroup A] {p q n : ℕ}

private theorem zero_iff (w : Cochains S A n) (hw : diff w = 0) :
    cl w hw = 0 ↔ ∃ v : Cochains S A (n-1), v.comp (boundary S n) = w :=
  Submodule.Quotient.mk_eq_zero _

private theorem eq_iff (g f : Cochains S A n) (hg : diff g = 0) (hf : diff f = 0) :
    cl g hg = cl f hf ↔ ∃ v : Cochains S A (n-1), v.comp (boundary S n) = g - f :=
  Submodule.Quotient.eq _

/- 取商后，系数映射的核恰好是所有整数闭链取值组成的子群。 -/
private theorem kernel_test (w : Cochains S A n) (a : A) :
    coeffMap w a = 0 ↔ ∃ c, w c = a ∧ boundary S n c = 0 := by
  change (Submodule.Quotient.mk (a, (0 : Chains S (n-1))) :
    _ ⧸ relations w) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (∃ c, (w c, -boundary S n c) = (a, 0)) ↔ _
  simp only [Prod.mk.injEq, neg_eq_zero]

private theorem complement_of_zero (w : Cochains S A n) (hw : diff w = 0)
    (h : cl w hw = 0) : ∃ U, IsCompl (LinearMap.range (coeffMap w)) U := by
  obtain ⟨v, hv⟩ := (zero_iff w hw).mp h
  let L := (LinearMap.id : A →ₗ[ℤ] A).coprod v
  have hl : relations w ≤ LinearMap.ker L := by
    rintro _ ⟨c, rfl⟩
    change w c + v (-boundary S n c) = 0
    rw [map_neg, ← LinearMap.comp_apply, hv, add_neg_cancel]
  let r := (relations w).liftQ L hl
  let P := (coeffMap w).rangeRestrict.comp r
  refine ⟨LinearMap.ker P, LinearMap.isCompl_of_proj ?_⟩
  rintro ⟨_, a, rfl⟩
  apply Subtype.ext
  change coeffMap w (a + v 0) = coeffMap w a
  rw [map_zero, add_zero]

private theorem detection (w : Cochains S A n) (hw : diff w = 0) :
    cl w hw ≠ 0 ↔ (∃ c, boundary S n c = 0 ∧ w c ≠ 0) ∨
      ¬ ∃ U, IsCompl (LinearMap.range (coeffMap w)) U := by
  constructor
  · intro hn
    by_cases h : ∃ c, boundary S n c = 0 ∧ w c ≠ 0
    · exact Or.inl h
    right
    rintro ⟨U, hu⟩
    have hi : Function.Injective (coeffMap w) := by
      intro a b hab
      have h0 : coeffMap w (a-b) = 0 := by rw [map_sub, hab, sub_self]
      obtain ⟨c, hc, hd⟩ := (kernel_test w _).mp h0
      exact sub_eq_zero.mp (hc ▸ show w c = 0 from by_contra fun he => h ⟨c, hd, he⟩)
    let r := LinearMap.linearProjOfIsCompl U (coeffMap w) hi hu
    let j := (relations w).mkQ.comp (LinearMap.inr ℤ A (Chains S (n-1)))
    apply hn
    apply (zero_iff w hw).mpr
    refine ⟨r.comp j, ?_⟩
    apply LinearMap.ext
    intro c
    have e : j (boundary S n c) = coeffMap w (w c) := by
      symm
      change (Submodule.Quotient.mk (w c, (0 : Chains S (n-1))) : _ ⧸ relations w) =
        Submodule.Quotient.mk (0, boundary S n c)
      rw [Submodule.Quotient.eq]
      refine ⟨c, ?_⟩
      change (w c, -boundary S n c) = (w c - 0, 0 - boundary S n c)
      rw [sub_zero, zero_sub]
    change r (j (boundary S n c)) = w c
    rw [e]
    exact LinearMap.linearProjOfIsCompl_apply_left U (coeffMap w) hi hu _
  · rintro (⟨c, hc, he⟩ | h) hz
    · obtain ⟨v, hv⟩ := (zero_iff w hw).mp hz
      exact he (by rw [← hv, LinearMap.comp_apply, hc, map_zero])
    · exact h (complement_of_zero w hw hz)

private theorem modular (w : Cochains S A n) (hw : diff w = 0)
    (m : ℕ) (c : Chains S n) (hc : ∃ b : Chains S (n-1), boundary S n c = m • b)
    (ha : ¬ ∃ a : A, w c = m • a) : cl w hw ≠ 0 := by
  intro hz
  obtain ⟨v, hv⟩ := (zero_iff w hw).mp hz
  obtain ⟨b, hb⟩ := hc
  exact ha ⟨v b, by rw [← hv, LinearMap.comp_apply, hb, map_nsmul]⟩

private def ev (f : Cochains S A n) (s : S _⦋n⦌) := f (Finsupp.single s 1)

private theorem ext_ev {f g : Cochains S A n} (h : ∀ s, ev f s = ev g s) : f = g := by
  apply Finsupp.lhom_ext
  intro s b
  have e := congrArg (fun z => b • z) (h s)
  simpa only [ev, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] using e

private theorem ev_diff (f : Cochains S A n) (s : S _⦋n+1⦌) :
    ev (diff f) s = ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • ev f (S.δ i s) := by
  simp only [ev, diff, LinearMap.comp_apply, boundary, Finsupp.linearCombination_single,
    one_smul, map_sum, map_smul]

variable {T : SSet.{0}} (π₁ π₂ : T ⟶ S)

private theorem ev_cross (f : Cochains S A p) (g : Cochains S A q) (h : p+q=n)
    (s : T _⦋n⦌) :
    ev (cross π₁ π₂ f g h) s =
      ev f (S.map (segment 0 p n (by omega)).op (π₁.app _ s)) ⊗ₜ[ℤ]
      ev g (S.map (segment p q n h.le).op (π₂.app _ s)) := by
  simp only [ev, cross, Finsupp.linearCombination_single, one_smul]

/- 前后两段各多出一个面，两项在交界处恰好抵消。 -/
private theorem split_alt (h : p + q = n)
    (d : Fin (n+2) → A) (l : Fin (p+2) → A) (r : Fin (q+2) → A)
    (hl : ∀ i : Fin (p+1), d ⟨i.val, by omega⟩ = l i.castSucc)
    (hr : ∀ i : Fin (q+1), d ⟨p+1+i.val, by omega⟩ = r i.succ)
    (he : l (Fin.last (p+1)) = r 0) :
    (∑ i, (-1 : ℤ) ^ i.val • d i) =
      (∑ i, (-1 : ℤ) ^ i.val • l i) +
        (-1 : ℤ) ^ p • ∑ i, (-1 : ℤ) ^ i.val • r i := by
  have e : p+1+(q+1) = n+2 := by omega
  rw [← Fin.sum_congr' (fun i => (-1 : ℤ) ^ i.val • d i) e,
    Fin.sum_univ_add, Fin.sum_univ_castSucc (fun i => (-1 : ℤ) ^ i.val • l i),
    Fin.sum_univ_succ (fun i => (-1 : ℤ) ^ i.val • r i)]
  have h₁ : ∀ i : Fin (p+1), d ((i.castAdd (q+1)).cast e) = l i.castSucc := hl
  have h₂ : ∀ i : Fin (q+1), d ((i.natAdd (p+1)).cast e) = r i.succ := hr
  simp only [h₁, h₂, he, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc,
    Fin.val_succ, Fin.val_last, Fin.val_zero, pow_zero, one_smul, smul_add, Finset.smul_sum]
  have sign : ∀ i : ℕ, (-1 : ℤ) ^ (p+1+i) = (-1 : ℤ) ^ p * (-1 : ℤ) ^ (i+1) := by
    intro i
    rw [← pow_add, show p+1+i = p+(i+1) by omega]
  simp only [sign, ← mul_smul, pow_succ _ p, mul_neg_one, neg_smul]
  abel

open SimplexCategory

private theorem seg_apply (a p n : ℕ) (h : a+p ≤ n) (i : Fin (p+1)) :
    (segment a p n h).toOrderHom i = ⟨a + i.val, by change a + i.val < n+1; omega⟩ := rfl

private theorem left_front (h : p+q=n) (i : Fin (p+1)) :
    segment 0 p n (by omega) ≫ δ (n := n) ⟨i.val, by omega⟩ =
      δ i.castSucc ≫ segment 0 (p+1) (n+1) (by omega) := by
  ext k
  simp [seg_apply, δ, Fin.succAbove]
  split_ifs <;> simp_all

private theorem left_back (h : p+q=n) (i : Fin (p+1)) :
    segment p q n h.le ≫ δ (n := n) ⟨i.val, by omega⟩ =
      segment (p+1) q (n+1) (by omega) := by
  ext k
  simp [seg_apply, δ, Fin.succAbove]
  split_ifs <;> simp_all <;> omega

private theorem right_front (h : p+q=n) (i : Fin (q+1)) :
    segment 0 p n (by omega) ≫ δ (n := n) ⟨p+1+i.val, by omega⟩ =
      segment 0 p (n+1) (by omega) := by
  ext k
  simp [seg_apply, δ, Fin.succAbove]
  split_ifs <;> simp_all; omega

private theorem right_back (h : p+q=n) (i : Fin (q+1)) :
    segment p q n h.le ≫ δ (n := n) ⟨p+1+i.val, by omega⟩ =
      δ i.succ ≫ segment p (q+1) (n+1) (by omega) := by
  ext k
  simp [seg_apply, δ, Fin.succAbove]
  split_ifs <;> simp_all <;> omega

private theorem last_front (h : p+q=n) :
    δ (Fin.last (p+1)) ≫ segment 0 (p+1) (n+1) (by omega) =
      segment 0 p (n+1) (by omega) := by
  ext k
  simp [seg_apply, δ, Fin.succAbove]

private theorem first_back (h : p+q=n) :
    δ (0 : Fin (q+2)) ≫ segment p (q+1) (n+1) (by omega) =
      segment (p+1) q (n+1) (by omega) := by
  ext k
  simp [seg_apply, δ, Fin.succAbove]
  omega

private theorem restrict_twice {a b c : ℕ} (i : ⦋a⦌ ⟶ ⦋b⦌) (j : ⦋b⦌ ⟶ ⦋c⦌)
    (x : S _⦋c⦌) : S.map i.op (S.map j.op x) = S.map (i ≫ j).op x := by
  rw [op_comp, Functor.map_comp_apply]

private theorem proj_face (π : T ⟶ S) (i : Fin (n+2)) (s : T _⦋n+1⦌) :
    π.app _ (T.map (δ i).op s) = S.map (δ i).op (π.app _ s) :=
  ConcreteCategory.congr_hom (π.naturality (δ i).op) s

private theorem leibniz (f : Cochains S A p) (g : Cochains S A q) (h : p+q=n) :
    diff (cross π₁ π₂ f g h) =
      cross π₁ π₂ (diff f) g (n := n+1) (by omega) +
      (-1 : ℤ) ^ p • cross π₁ π₂ f (diff g) (n := n+1) (by omega) := by
  apply ext_ev
  intro s
  change ev (diff (cross π₁ π₂ f g h)) s =
    ev (cross π₁ π₂ (diff f) g (n := n+1) (by omega)) s +
      (-1 : ℤ) ^ p • ev (cross π₁ π₂ f (diff g) (n := n+1) (by omega)) s
  simp only [ev_diff, ev_cross, sum_tmul, tmul_sum, ← smul_tmul', tmul_smul]
  apply split_alt h
  · intro i
    simp only [proj_face, SimplicialObject.δ_def,
      restrict_twice, left_front h i, left_back h i]
  · intro i
    simp only [proj_face, SimplicialObject.δ_def,
      restrict_twice, right_front h i, right_back h i]
  · simp only [SimplicialObject.δ_def, restrict_twice, last_front h, first_back h]

private theorem zero_cross (g : Cochains S A q) (h : p+q=n) :
    cross π₁ π₂ (0 : Cochains S A p) g h = 0 := by
  apply ext_ev
  intro s
  rw [ev_cross]
  simp [ev]

private theorem cross_zero (f : Cochains S A p) (h : p+q=n) :
    cross π₁ π₂ f (0 : Cochains S A q) h = 0 := by
  apply ext_ev
  intro s
  rw [ev_cross]
  simp [ev]

private def sq (f : Cochains S A n) : Cochains T (A ⊗[ℤ] A) (n+n) :=
  cross π₁ π₂ f f rfl

private theorem closed_square (f : Cochains S A n) (hf : diff f = 0) :
    diff (sq π₁ π₂ f) = 0 := by
  unfold sq
  rw [leibniz, hf, zero_cross, cross_zero, smul_zero, add_zero]

private theorem expand_square (g f : Cochains S A n) :
    cross π₁ π₂ (g-f) g rfl + cross π₁ π₂ f (g-f) rfl = sq π₁ π₂ g - sq π₁ π₂ f := by
  apply ext_ev
  intro s
  change ev (cross π₁ π₂ (g-f) g rfl) s + ev (cross π₁ π₂ f (g-f) rfl) s =
    ev (cross π₁ π₂ g g rfl) s - ev (cross π₁ π₂ f f rfl) s
  simp only [ev_cross]
  simp only [ev, LinearMap.sub_apply, sub_tmul, tmul_sub]
  abel

private theorem diff_add_smul (u v : Cochains S A n) (a : ℤ) :
    diff (u + a • v) = diff u + a • diff v := rfl

private theorem square_eq (g f : Cochains S A n) (hg : diff g = 0) (hf : diff f = 0)
    (he : cl g hg = cl f hf) :
    cl (sq π₁ π₂ g) (closed_square π₁ π₂ g hg) = cl (sq π₁ π₂ f) (closed_square π₁ π₂ f hf) := by
  obtain ⟨v, hv⟩ := (eq_iff g f hg hf).mp he
  apply (eq_iff _ _ _ _).mpr
  cases n with
  | zero =>
    have hgf : g = f := sub_eq_zero.mp (hv.symm.trans (by simp [boundary]))
    subst g
    exact ⟨0, by rw [sub_self]; rfl⟩
  | succ t =>
    change diff v = g - f at hv
    let u := cross π₁ π₂ v g (n := t+1+t) (by omega)
    let z := cross π₁ π₂ f v (n := t+1+t) rfl
    refine ⟨u + (-1 : ℤ) ^ (t+1) • z, ?_⟩
    change diff (u + (-1 : ℤ) ^ (t+1) • z) = sq π₁ π₂ g - sq π₁ π₂ f
    rw [diff_add_smul]
    unfold u z
    rw [leibniz, leibniz, hg, hf, hv, zero_cross, cross_zero, smul_zero, add_zero,
      zero_add, ← mul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    exact expand_square π₁ π₂ g f

end OMA.S_mo_100146_c2

open CategoryTheory OMA.S_mo_100146_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_100146_c2.main := by
  intro X _ _ _ _ A _ k f hf _
  let π₁ : sing (X × X) ⟶ sing X := TopCat.toSSet.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
  let π₂ : sing (X × X) ⟶ sing X := TopCat.toSSet.map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)
  have hw : diff (square f) = 0 := closed_square π₁ π₂ f hf
  refine ⟨hw, ?_, detection _ hw, modular _ hw⟩
  intro g hg he
  exact ⟨closed_square π₁ π₂ g hg, square_eq π₁ π₂ g f hg hf he⟩
