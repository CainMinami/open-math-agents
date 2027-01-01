import OMAStatements.S_mo_247177_c2

open CategoryTheory PowerSeries OMA.S_mo_247177_c2
namespace ArrowRigidity
noncomputable section
open scoped Classical

variable (C : Type) [SmallCategory C] [FinCategory C]

lemma log_zero : constantCoeff (logZeta C) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, logZeta, coeff_mk, if_pos rfl]

lemma valid : HasSubst (logZeta C) := HasSubst.of_constantCoeff_zero' (log_zero C)

lemma nz : zeta C ≠ 0 := by
  have h : coeff 0 (zeta C) = 1 := by
    rw [zeta, coeff_subst' (valid C), finsum_eq_single _ 0]
    · simp
    · intro i hi
      simp [coeff_zero_eq_constantCoeff, log_zero, zero_pow hi]
  intro e
  simp [e] at h

variable {C} {D : Type} [SmallCategory D] [FinCategory D]

lemma counts (h : zeta C = zeta D) (m : ℕ) :
    chainCount C (m+1) = chainCount D (m+1) := by
  have e := congrArg (derivative ℚ) h
  unfold zeta at e h
  rw [derivative_subst (valid C), derivative_subst (valid D), derivative_exp, h] at e
  have t := congrArg (coeff m) (mul_left_cancel₀ (nz D) e)
  rw [coeff_derivative, coeff_derivative, logZeta, logZeta, coeff_mk, coeff_mk,
    if_neg (Nat.succ_ne_zero m), if_neg (Nat.succ_ne_zero m)] at t
  push_cast at t
  have hn : (m : ℚ) + 1 ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn] at t
  exact_mod_cast t

def extra (x y : C) := Fintype.card (x ⟶ y) - if x = y then 1 else 0

lemma splitCard (x y : C) :
    Fintype.card (x ⟶ y) = (if x = y then 1 else 0) + extra x y := by
  unfold extra
  split
  · subst y
    have : 0 < Fintype.card (x ⟶ x) := Fintype.card_pos_iff.mpr ⟨𝟙 x⟩
    omega
  · omega

lemma step (x : C) (m : ℕ) :
    paths C (m+1) x = paths C m x + ∑ y : C, extra x y * paths C m y := by
  rw [paths]
  simp_rw [splitCard, add_mul, Finset.sum_add_distrib]
  simp [ite_mul]

lemma pos (x : C) : 1 ≤ paths C 1 x := by
  rw [step, paths]
  omega

def weight (x y : C) := extra x y * paths C 1 y

lemma two (I : Type) [SmallCategory I] [FinCategory I] :
    chainCount I 2 = chainCount I 1 + ∑ x : I, ∑ y : I, weight x y := by
  unfold chainCount weight
  simp_rw [show 2 = 1 + 1 from rfl, step (m := 1), Finset.sum_add_distrib]

lemma one (h : singleArrow C) :
    chainCount C 1 = Fintype.card C + 1 ∧ chainCount C 2 = chainCount C 1 + 1 := by
  obtain ⟨a,b,hab,H⟩ := h
  have he (x y : C) : extra x y = if x = a ∧ y = b then 1 else 0 := by
    exact Nat.add_left_cancel ((splitCard x y).symm.trans (H x y))
  have hp (x : C) : paths C 1 x = 1 + if x = a then 1 else 0 := by
    rw [step]
    simp [paths, he, ite_and, Finset.sum_ite_irrel]
  constructor
  · unfold chainCount
    simp [hp, Finset.sum_add_distrib]
  · rw [two]
    simp [weight, he, ite_and, ite_mul, Finset.sum_ite_irrel, hp, Ne.symm hab]

lemma uniqueTerm {α : Type} [Fintype α] (f : α → ℕ) (h : ∑ x, f x = 1) :
    ∃ a, f a = 1 ∧ ∀ x, x ≠ a → f x = 0 := by
  obtain ⟨a, ha, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ x, f x ≠ 0 by omega)
  have e := Finset.add_sum_erase _ f ha
  refine ⟨a, by omega, ?_⟩
  have z : ∑ x ∈ Finset.univ.erase a, f x = 0 := by omega
  intro x hx
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z x
    (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)

lemma recover (h : chainCount C 2 = chainCount C 1 + 1) : singleArrow C := by
  rw [two] at h
  obtain ⟨a,ha,za⟩ := uniqueTerm (fun x : C => ∑ y : C, weight x y) (Nat.add_left_cancel h)
  obtain ⟨b,hb,zb⟩ := uniqueTerm (weight a) ha
  unfold weight at hb
  have he : extra a b = 1 := Nat.eq_one_of_dvd_one ⟨_, hb.symm⟩
  have hp : paths C 1 b = 1 := by simpa [he] using hb
  have hab : a ≠ b := by
    rintro rfl
    have u := Finset.single_le_sum (f := fun y : C => extra a y * paths C 0 y)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [step, paths] at hp
    simp only [paths, he] at u
    simp only [paths] at hp
    omega
  refine ⟨a,b,hab,fun x y => ?_⟩
  rw [splitCard]
  congr 1
  split
  · next hxy => rw [hxy.1, hxy.2, he]
  · next hxy =>
      have w : weight x y = 0 := by
        by_cases hx : x = a
        · subst x
          exact zb y (fun hy => hxy ⟨rfl,hy⟩)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
          (za x hx) y (Finset.mem_univ _)
      exact (Nat.mul_eq_zero.mp w).resolve_right (Nat.ne_of_gt (pos y))

structure Vertex (n : ℕ) where
  val : Fin (n+2)

def enumeration (n : ℕ) : Vertex n ≃ Fin (n+2) where
  toFun := Vertex.val
  invFun := Vertex.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (Vertex n) := Fintype.ofEquiv _ (enumeration n).symm

def arrowCat {I : Type} (a b : I) : SmallCategory I where
  Hom x y := ULift (PLift (x = y ∨ x = a ∧ y = b))
  id _ := ⟨⟨Or.inl rfl⟩⟩
  comp f g := ⟨⟨by
    have u := f.down.down
    have v := g.down.down
    grind⟩⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

lemma examples (n : ℕ) : ∃ (I : Type) (_ : SmallCategory I) (_ : FinCategory I),
    Fintype.card I = n + 2 ∧ singleArrow I := by
  let a : Vertex n := ⟨0⟩
  let b : Vertex n := ⟨1⟩
  have hab : a ≠ b := by
    intro e
    have t := congrArg (fun x : Vertex n => x.val.val) e
    exact Nat.zero_ne_one t
  let := arrowCat a b
  have thin (x y : Vertex n) : Subsingleton (x ⟶ y) := by
    change Subsingleton (ULift (PLift (x = y ∨ x = a ∧ y = b)))
    infer_instance
  let : FinCategory (Vertex n) := ⟨inferInstance, fun x y => Fintype.ofFinite _⟩
  refine ⟨Vertex n, inferInstance, inferInstance, ?_, a,b,hab,fun x y => ?_⟩
  · rw [Fintype.card_congr (enumeration n), Fintype.card_fin]
  by_cases h : x = y ∨ x = a ∧ y = b
  · have t : Fintype.card (x ⟶ y) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨⟨h⟩⟩,fun _ => Subsingleton.elim _ _⟩
    rw [t]
    split_ifs <;> grind
  · have : IsEmpty (x ⟶ y) := ⟨fun f => h f.down.down⟩
    rw [Fintype.card_eq_zero]
    split_ifs <;> grind

lemma rigidity (hc : singleArrow C) : determined C := by
  intro D _ _ h
  have h1 : chainCount C 1 = chainCount D 1 := counts h 0
  have h2 : chainCount C 2 = chainCount D 2 := counts h 1
  have hd : singleArrow D := recover (by rw [← h2, ← h1, (one hc).2])
  have size : Fintype.card C = Fintype.card D := by
    rw [(one hc).1, (one hd).1] at h1
    omega
  obtain ⟨a,b,hab,H⟩ := hc
  obtain ⟨u,v,huv,K⟩ := hd
  let f := Fintype.equivOfCardEq size
  let g := f.trans (Equiv.swap (f a) u)
  have ga : g a = u := by simp [g]
  let e := g.trans (Equiv.swap (g b) v)
  have ea : e a = u := by
    have ne : u ≠ g b := by rw [← ga]; exact g.injective.ne hab
    simp [e, ga, Equiv.swap_apply_of_ne_of_ne ne huv]
  have eb : e b = v := by simp [e]
  have card (x y : C) : Fintype.card (x ⟶ y) = Fintype.card (e x ⟶ e y) := by
    rw [H, K, ← ea, ← eb]
    simp
  have thin (x y : D) : Subsingleton (x ⟶ y) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [K]
    split_ifs <;> grind
  let F : C ⥤ D := {
    obj := e
    map := fun {x y} => Fintype.equivOfCardEq (card x y)
    map_id := fun _ => Subsingleton.elim _ _
    map_comp := fun _ _ => Subsingleton.elim _ _ }
  exact ⟨F, e.bijective, fun x y => (Fintype.equivOfCardEq (card x y)).bijective⟩

end
end ArrowRigidity

theorem OMA.solution : type_of% @OMA.S_mo_247177_c2.main :=
  ⟨ArrowRigidity.examples, fun _ _ _ => ArrowRigidity.rigidity⟩
