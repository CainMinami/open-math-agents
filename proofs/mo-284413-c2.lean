import OMAStatements.S_mo_284413_c2
import Mathlib

namespace P284413
open OMA.S_mo_284413_c2 Module End

variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

lemma mg {p : A →ₗ[ℂ] B} {T : End ℂ A} {S : End ℂ B} {μ : ℂ} {x : A}
    (hx : x ∈ T.maxGenEigenspace μ) (h : S ∘ₗ p = p ∘ₗ T) : p x ∈ S.maxGenEigenspace μ := by
  simp only [mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  have e : (S - μ • 1) ∘ₗ p = p ∘ₗ (T - μ • 1) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, h]; ext; simp
  exact ⟨k, by rw [← LinearMap.comp_apply, commute_pow_left_of_commute e, LinearMap.comp_apply, hk, map_zero]⟩

lemma nil0 {N : End ℂ A} (hN : IsNilpotent N) (x : A) : x ∈ N.maxGenEigenspace 0 := by
  obtain ⟨k, hk⟩ := hN
  exact (mem_maxGenEigenspace _ _ _).2 ⟨k, by simp [hk]⟩

lemma surj_of (T : End ℂ A) {μ : ℂ} (hμ : μ ≠ 0) (k : ℕ) : ∀ v, ((T - μ • 1) ^ k) v = 0 →
    ∃ w, ((T - μ • 1) ^ k) w = 0 ∧ T w = v := by
  induction k with
  | zero => exact fun v hv => ⟨0, map_zero _, by simpa using hv.symm⟩
  | succ k ih =>
    intro v hv
    obtain ⟨w, hw, hw2⟩ := ih ((T - μ • 1) v) hv
    refine ⟨μ⁻¹ • (v - w), ?_, by simp [hw2, hμ]⟩
    rw [map_smul, map_sub, hv, pow_succ', mul_apply, hw]; simp

lemma bij_g (S T : End ℂ A) {μ : ℂ} (hμ : μ ≠ 0) :
    Set.BijOn S ((T * S).maxGenEigenspace μ) ((S * T).maxGenEigenspace μ) := by
  refine ⟨fun _ h => mg h rfl, fun a ha b hb hab => sub_eq_zero.1 ?_, fun y hy => ?_⟩
  · exact Submodule.disjoint_def.1 (disjoint_genEigenspace (T * S) hμ ⊤ 1) _ (sub_mem ha hb)
      (by simp [hab])
  · obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hy
    obtain ⟨w, hw, hw2⟩ := surj_of _ hμ k y hk
    exact ⟨T w, mg ((mem_maxGenEigenspace _ _ _).2 ⟨k, hw⟩) rfl, hw2⟩

lemma neg0 (T : End ℂ A) : (-T).maxGenEigenspace 0 = T.maxGenEigenspace 0 := by
  ext
  simp only [mem_maxGenEigenspace, zero_smul, sub_zero]
  exact exists_congr fun k => by rcases k.even_or_odd with h | h <;> simp [h.neg_pow]

lemma W_eq {X D : End ℂ A} (h : D * X - X * D = 1) (μ : ℂ) :
    W X D (μ - 1) = (D * X).maxGenEigenspace μ := by
  have e : X * D - (μ - 1) • 1 = D * X - μ • 1 := by
    rw [sub_eq_iff_eq_add.1 h, sub_smul, one_smul]; abel
  ext; simp only [W, mem_maxGenEigenspace, e]

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  (u : E →ₗ[ℂ] F) (v : F →ₗ[ℂ] E)

abbrev M (E F : Type) [AddCommGroup E] [AddCommGroup F] := (ℕ →₀ E) × (ℕ →₀ F)

noncomputable def iE (n : ℕ) : E →ₗ[ℂ] M E F := LinearMap.inl ℂ _ _ ∘ₗ Finsupp.lsingle n
noncomputable def iF (n : ℕ) : F →ₗ[ℂ] M E F := LinearMap.inr ℂ _ _ ∘ₗ Finsupp.lsingle n
noncomputable def XX : End ℂ (M E F) :=
  LinearMap.coprod (Finsupp.lsum ℂ fun n => iE (n + 1))
    (Finsupp.lsum ℂ fun
      | 0 => iE 0 ∘ₗ v
      | n + 1 => iF n ∘ₗ (u ∘ₗ v - ((n : ℂ) + 1) • LinearMap.id))
noncomputable def DD : End ℂ (M E F) :=
  LinearMap.coprod
    (Finsupp.lsum ℂ fun
      | 0 => iF 0 ∘ₗ u
      | n + 1 => iE n ∘ₗ (v ∘ₗ u + ((n : ℂ) + 1) • LinearMap.id))
    (Finsupp.lsum ℂ fun n => iF (n + 1))

lemma XX_E (n : ℕ) (e : E) : XX u v (iE n e) = iE (n + 1) e := by simp [XX, iE]
lemma XX_F0 (f : F) : XX u v (iF 0 f) = iE 0 (v f) := by simp [XX, iF]
lemma XX_F (n : ℕ) (f : F) : XX u v (iF (n + 1) f) = iF n (u (v f) - ((n : ℂ) + 1) • f) := by
  simp [XX, iF]
lemma DD_E0 (e : E) : DD u v (iE 0 e) = iF 0 (u e) := by simp [DD, iE]
lemma DD_E (n : ℕ) (e : E) : DD u v (iE (n + 1) e) = iE n (v (u e) + ((n : ℂ) + 1) • e) := by
  simp [DD, iE]
lemma DD_F (n : ℕ) (f : F) : DD u v (iF n f) = iF (n + 1) f := by simp [DD, iF]

lemma M_ext {P : Type} [AddCommGroup P] [Module ℂ P] {f g : M E F →ₗ[ℂ] P}
    (h1 : ∀ n e, f (iE n e) = g (iE n e)) (h2 : ∀ n e, f (iF n e) = g (iF n e)) : f = g :=
  LinearMap.prod_ext (Finsupp.lhom_ext h1) (Finsupp.lhom_ext h2)

lemma weyl : DD u v * XX u v - XX u v * DD u v = 1 := by
  apply M_ext <;> rintro (_ | n) x <;>
    simp only [LinearMap.sub_apply, mul_apply, one_apply, XX_E, DD_E0, DD_E, XX_F0, DD_F, XX_F,
      ← map_sub] <;> congr 1 <;> push_cast <;> module

noncomputable def pE (n : ℕ) : M E F →ₗ[ℂ] E := Finsupp.lapply n ∘ₗ LinearMap.fst ℂ _ _
noncomputable def pF (n : ℕ) : M E F →ₗ[ℂ] F := Finsupp.lapply n ∘ₗ LinearMap.snd ℂ _ _

lemma th (n : ℕ) : (v ∘ₗ u + (n : ℂ) • 1) ∘ₗ pE n = pE n ∘ₗ (XX u v * DD u v) ∧
    (u ∘ₗ v + (-((n : ℂ) + 1)) • 1) ∘ₗ pF n = pF n ∘ₗ (XX u v * DD u v) := by
  constructor <;> apply M_ext <;> rintro (_ | m) x <;>
    simp only [LinearMap.comp_apply, mul_apply, DD_E0, DD_E, DD_F, XX_E, XX_F0, XX_F] <;>
    simp [pE, pF, iE, iF, Finsupp.single_apply] <;> split_ifs <;> subst_vars <;> simp <;> module

lemma kill {P : Type} [AddCommGroup P] [Module ℂ P] {p : M E F →ₗ[ℂ] P} {N : End ℂ P}
    (hN : IsNilpotent N) {d μ : ℂ} (h : (N + d • 1) ∘ₗ p = p ∘ₗ (XX u v * DD u v))
    (hc : μ ≠ d) {x} (hx : x ∈ W (XX u v) (DD u v) μ) : p x = 0 :=
  Submodule.disjoint_def.1 (disjoint_genEigenspace N (sub_ne_zero.2 hc) ⊤ ⊤) _
    (by simpa [sub_smul, sub_sub_eq_add_sub] using mg hx h) (nil0 hN _)

lemma ext_M {x y : M E F} (h1 : ∀ n, pE n x = pE n y) (h2 : ∀ n, pF n x = pF n y) : x = y :=
  Prod.ext (Finsupp.ext h1) (Finsupp.ext h2)
end P284413

open P284413 OMA.S_mo_284413_c2 Module End in
theorem OMA.solution : type_of% @OMA.S_mo_284413_c2.main := by
  constructor
  · intro V _ _ X D h
    have h' : -X * D - D * -X = 1 := by simpa [neg_add_eq_sub]
    refine ⟨fun μ => ?_, fun μ hμ => ?_,
      ⟨fun v hv => (mem_maxGenEigenspace _ _ _).2 ⟨1, by simp_all⟩, fun v hv => ?_⟩, h', ?_, ?_⟩
    · rw [W_eq h]; exact ⟨fun _ h => mg h rfl, fun _ h => mg h rfl⟩
    · rw [W_eq h]; exact ⟨bij_g D X hμ, bij_g X D hμ⟩
    · rw [← zero_sub (1 : ℂ), W_eq h]
      exact (mem_maxGenEigenspace _ _ _).2 ⟨1, by simp_all⟩
    · rw [← zero_sub (1 : ℂ), W_eq h, W, mul_neg, neg0]
    · rw [← zero_sub (1 : ℂ), W_eq h', neg_mul, neg0]; rfl
  · intro E F _ _ _ _ u v hN
    have hN' : IsNilpotent (u ∘ₗ v : End ℂ F) := by
      obtain ⟨k, hk⟩ := hN
      have h : (u ∘ₗ v : End ℂ F) ∘ₗ u = u ∘ₗ (v ∘ₗ u : End ℂ E) := rfl
      exact ⟨k + 1, (pow_succ ..).trans ((congrArg (· ∘ₗ v) (commute_pow_left_of_commute h k)).trans
        (by simp [hk]))⟩
    have e0 : ∀ x, iE 0 x ∈ W (XX u v) (DD u v) 0 := fun x =>
      mg (T := v ∘ₗ u) (nil0 hN x) (LinearMap.ext fun y => by simp [DD_E0, XX_F0])
    have f0 : ∀ y, iF 0 y ∈ W (XX u v) (DD u v) (-1) := fun y => by
      rw [← zero_sub (1 : ℂ), W_eq (weyl u v)]
      exact mg (T := u ∘ₗ v) (nil0 hN' y) (LinearMap.ext fun z => by simp [XX_F0, DD_E0])
    refine ⟨M E F, _, _, XX u v, DD u v,
      .ofBijective ((iE 0).codRestrict _ e0) (Function.bijective_iff_has_inverse.2
        ⟨fun z => pE 0 z.1, fun a => by simp [pE, iE], fun z =>
          Subtype.ext (ext_M (fun n => ?_) fun n => ?_)⟩),
      .ofBijective ((iF 0).codRestrict _ f0) (Function.bijective_iff_has_inverse.2
        ⟨fun z => pF 0 z.1, fun a => by simp [pF, iF], fun z =>
          Subtype.ext (ext_M (fun n => ?_) fun n => ?_)⟩),
      weyl u v, DD_E0 u v, XX_F0 u v⟩
    · rcases n with _ | n
      · simp [pE, iE]
      · rw [kill u v hN (th u v _).1 (by norm_cast) z.2]; simp [pE, iE]
    · rw [kill u v hN' (th u v n).2 (by norm_cast) z.2]; simp [pF, iE]
    · rw [kill u v hN (th u v n).1 (by norm_cast) z.2]; simp [pE, iF]
    · rcases n with _ | n
      · simp [pF, iF]
      · rw [kill u v hN' (th u v _).2 (by norm_cast; omega) z.2]; simp [pF, iF]
