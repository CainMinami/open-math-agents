import OMAStatements.S_mo_284413_c2
import Mathlib

namespace P284413
open OMA.S_mo_284413_c2

section gen
variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma inj_of (T : Module.End ℂ V) {μ : ℂ} (hμ : μ ≠ 0) {v : V}
    (hv : ∃ k : ℕ, ((T - μ • (1 : Module.End ℂ V)) ^ k) v = 0) (h : T v = 0) : v = 0 := by
  obtain ⟨k, hk⟩ := hv
  have : ∀ j : ℕ, ((T - μ • (1 : Module.End ℂ V)) ^ j) v = (-μ) ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      simp [h, pow_succ, mul_smul]
  rw [this] at hk
  exact (smul_eq_zero.1 hk).resolve_left (pow_ne_zero _ (neg_ne_zero.2 hμ))

lemma surj_of (T : Module.End ℂ V) {μ : ℂ} (hμ : μ ≠ 0) (k : ℕ) : ∀ v : V,
    ((T - μ • (1 : Module.End ℂ V)) ^ k) v = 0 →
      ∃ w, ((T - μ • (1 : Module.End ℂ V)) ^ k) w = 0 ∧ T w = v := by
  induction k with
  | zero => intro v hv; exact ⟨0, by simp, by simpa using hv.symm⟩
  | succ k ih =>
    intro v hv
    obtain ⟨w, hw, hw2⟩ := ih ((T - μ • (1 : Module.End ℂ V)) v) (by
      rw [← Module.End.mul_apply, ← pow_succ, hv])
    refine ⟨μ⁻¹ • (v - w), ?_, ?_⟩
    · rw [map_smul, map_sub, hv, pow_succ', Module.End.mul_apply, hw]; simp
    · rw [map_smul, map_sub, hw2]
      simp [smul_smul, hμ]

variable {X D : Module.End ℂ V}

lemma mem_W {μ : ℂ} {v : V} :
    v ∈ W X D μ ↔ ∃ k : ℕ, ((X * D - μ • (1 : Module.End ℂ V)) ^ k) v = 0 :=
  Module.End.mem_maxGenEigenspace _ _ _

lemma mem_W' (h : D * X - X * D = 1) {μ : ℂ} {v : V} :
    v ∈ W X D (μ - 1) ↔ ∃ k : ℕ, ((D * X - μ • (1 : Module.End ℂ V)) ^ k) v = 0 := by
  rw [mem_W]
  have : X * D - (μ - 1) • (1 : Module.End ℂ V) = D * X - μ • 1 := by
    rw [sub_eq_iff_eq_add.1 h, sub_smul, one_smul]; abel
  rw [this]

lemma map_D (h : D * X - X * D = 1) (μ : ℂ) {v : V} (hv : v ∈ W X D μ) : D v ∈ W X D (μ - 1) := by
  rw [mem_W' h]
  obtain ⟨k, hk⟩ := mem_W.1 hv
  refine ⟨k, ?_⟩
  have s : SemiconjBy D (X * D - μ • (1 : Module.End ℂ V)) (D * X - μ • 1) := by
    simp [SemiconjBy, mul_sub, sub_mul, mul_assoc]
  have := congrArg (fun f : Module.End ℂ V => f v) (s.pow_right k).eq
  simp only [Module.End.mul_apply] at this
  rw [← this, hk, map_zero]

lemma map_X (h : D * X - X * D = 1) (μ : ℂ) {v : V} (hv : v ∈ W X D (μ - 1)) : X v ∈ W X D μ := by
  rw [mem_W]
  obtain ⟨k, hk⟩ := (mem_W' h).1 hv
  refine ⟨k, ?_⟩
  have s : SemiconjBy X (D * X - μ • (1 : Module.End ℂ V)) (X * D - μ • 1) := by
    simp [SemiconjBy, mul_sub, sub_mul, mul_assoc]
  have := congrArg (fun f : Module.End ℂ V => f v) (s.pow_right k).eq
  simp only [Module.End.mul_apply] at this
  rw [← this, hk, map_zero]

lemma bij_D (h : D * X - X * D = 1) {μ : ℂ} (hμ : μ ≠ 0) :
    Set.BijOn D (W X D μ) (W X D (μ - 1)) := by
  refine ⟨fun v hv => map_D h μ hv, ?_, ?_⟩
  · intro a ha b hb hab
    rw [← sub_eq_zero]
    refine inj_of (X * D) hμ (mem_W.1 (Submodule.sub_mem _ ha hb)) ?_
    have : D (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
    rw [Module.End.mul_apply, this, map_zero]
  · intro y hy
    obtain ⟨k, hk⟩ := (mem_W' h).1 hy
    obtain ⟨w, hw, hw2⟩ := surj_of _ hμ k y hk
    exact ⟨X w, map_X h μ ((mem_W' h).2 ⟨k, hw⟩), hw2⟩

lemma bij_X (h : D * X - X * D = 1) {μ : ℂ} (hμ : μ ≠ 0) :
    Set.BijOn X (W X D (μ - 1)) (W X D μ) := by
  refine ⟨fun v hv => map_X h μ hv, ?_, ?_⟩
  · intro a ha b hb hab
    rw [← sub_eq_zero]
    refine inj_of (D * X) hμ ((mem_W' h).1 (Submodule.sub_mem _ ha hb)) ?_
    have : X (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
    rw [Module.End.mul_apply, this, map_zero]
  · intro y hy
    obtain ⟨k, hk⟩ := mem_W.1 hy
    obtain ⟨w, hw, hw2⟩ := surj_of _ hμ k y hk
    exact ⟨D w, map_D h μ (mem_W.2 ⟨k, hw⟩), hw2⟩

lemma neg_pow_app (T : Module.End ℂ V) (k : ℕ) (v : V) : ((-T) ^ k) v = 0 ↔ (T ^ k) v = 0 := by
  rw [neg_pow]
  rcases neg_one_pow_eq_or (Module.End ℂ V) k with h | h <;> simp [h]

end gen

section model
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  (u : E →ₗ[ℂ] F) (v : F →ₗ[ℂ] E)

abbrev M (E F : Type) [AddCommGroup E] [AddCommGroup F] := (ℕ →₀ E) × (ℕ →₀ F)

noncomputable def iE (n : ℕ) : E →ₗ[ℂ] M E F := LinearMap.inl ℂ _ _ ∘ₗ Finsupp.lsingle n
noncomputable def iF (n : ℕ) : F →ₗ[ℂ] M E F := LinearMap.inr ℂ _ _ ∘ₗ Finsupp.lsingle n

noncomputable def XE : (n : ℕ) → E →ₗ[ℂ] M E F := fun n => iE (n + 1)
noncomputable def XF : (n : ℕ) → F →ₗ[ℂ] M E F
  | 0 => iE 0 ∘ₗ v
  | n + 1 => iF n ∘ₗ (u ∘ₗ v - ((n : ℂ) + 1) • LinearMap.id)
noncomputable def DE : (n : ℕ) → E →ₗ[ℂ] M E F
  | 0 => iF 0 ∘ₗ u
  | n + 1 => iE n ∘ₗ (v ∘ₗ u + ((n : ℂ) + 1) • LinearMap.id)
noncomputable def DF : (n : ℕ) → F →ₗ[ℂ] M E F := fun n => iF (n + 1)

noncomputable def XX : Module.End ℂ (M E F) :=
  LinearMap.coprod (Finsupp.lsum ℂ XE) (Finsupp.lsum ℂ (XF u v))
noncomputable def DD : Module.End ℂ (M E F) :=
  LinearMap.coprod (Finsupp.lsum ℂ (DE u v)) (Finsupp.lsum ℂ DF)

lemma XX_E (n : ℕ) (e : E) : XX u v (iE n e) = iE (n + 1) e := by simp [XX, iE, XE]
lemma XX_F0 (f : F) : XX u v (iF 0 f) = iE 0 (v f) := by simp [XX, iF, XF]
lemma XX_F (n : ℕ) (f : F) : XX u v (iF (n + 1) f) = iF n (u (v f) - ((n : ℂ) + 1) • f) := by
  simp [XX, iF, XF]
lemma DD_E0 (e : E) : DD u v (iE 0 e) = iF 0 (u e) := by simp [DD, iE, DE]
lemma DD_E (n : ℕ) (e : E) : DD u v (iE (n + 1) e) = iE n (v (u e) + ((n : ℂ) + 1) • e) := by
  simp [DD, iE, DE]
lemma DD_F (n : ℕ) (f : F) : DD u v (iF n f) = iF (n + 1) f := by simp [DD, iF, DF]

lemma M_ext {P : Type} [AddCommGroup P] [Module ℂ P] {f g : M E F →ₗ[ℂ] P}
    (h1 : ∀ n e, f (iE n e) = g (iE n e)) (h2 : ∀ n e, f (iF n e) = g (iF n e)) : f = g := by
  apply LinearMap.prod_ext
  · ext n e; simpa [iE] using h1 n e
  · ext n e; simpa [iF] using h2 n e

lemma weyl : DD u v * XX u v - XX u v * DD u v = 1 := by
  apply M_ext
  · rintro (_ | n) e
    · simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, XX_E, DD_E0,
        DD_E, XX_F0, ← map_sub]
      congr 1; simp
    · simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, XX_E, DD_E, ← map_sub]
      congr 1; push_cast; module
  · rintro (_ | n) f
    · simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, XX_F0, DD_E0,
        DD_F, XX_F, ← map_sub]
      congr 1; simp
    · simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, XX_F, DD_F, ← map_sub]
      congr 1; push_cast; module

noncomputable def pE (n : ℕ) : M E F →ₗ[ℂ] E := Finsupp.lapply n ∘ₗ LinearMap.fst ℂ _ _
noncomputable def pF (n : ℕ) : M E F →ₗ[ℂ] F := Finsupp.lapply n ∘ₗ LinearMap.snd ℂ _ _

lemma pE_th (n : ℕ) (x : M E F) :
    pE n (XX u v (DD u v x)) = v (u (pE n x)) + (n : ℂ) • pE n x := by
  have : pE n ∘ₗ (XX u v * DD u v) = (v ∘ₗ u + (n : ℂ) • LinearMap.id) ∘ₗ pE n := by
    apply M_ext
    · rintro (_ | m) e
      · simp only [LinearMap.comp_apply, Module.End.mul_apply, DD_E0, XX_F0]
        by_cases h : n = 0 <;> simp [pE, iE, Finsupp.single_apply, h, eq_comm]
      · simp only [LinearMap.comp_apply, Module.End.mul_apply, DD_E, XX_E]
        by_cases h : m + 1 = n
        · subst h; simp [pE, iE]
        · simp [pE, iE, Finsupp.single_apply, h]
    · intro m f
      simp only [LinearMap.comp_apply, Module.End.mul_apply, DD_F, XX_F]
      simp [pE, iF]
  exact congrArg (fun g : M E F →ₗ[ℂ] E => g x) this

lemma pF_th (n : ℕ) (x : M E F) :
    pF n (XX u v (DD u v x)) = u (v (pF n x)) - ((n : ℂ) + 1) • pF n x := by
  have : pF n ∘ₗ (XX u v * DD u v) = (u ∘ₗ v - ((n : ℂ) + 1) • LinearMap.id) ∘ₗ pF n := by
    apply M_ext
    · rintro (_ | m) e
      · simp only [LinearMap.comp_apply, Module.End.mul_apply, DD_E0, XX_F0]
        simp [pF, iE]
      · simp only [LinearMap.comp_apply, Module.End.mul_apply, DD_E, XX_E]
        simp [pF, iE]
    · intro m f
      simp only [LinearMap.comp_apply, Module.End.mul_apply, DD_F, XX_F]
      by_cases h : m = n
      · subst h; simp [pF, iF]
      · simp [pF, iF, Finsupp.single_apply, h]
  exact congrArg (fun g : M E F →ₗ[ℂ] F => g x) this

lemma tr {P : Type} [AddCommGroup P] [Module ℂ P] (p : M E F →ₗ[ℂ] P) (T : Module.End ℂ (M E F))
    (S : Module.End ℂ P) (h : ∀ x, p (T x) = S (p x)) (k : ℕ) (x : M E F) :
    p ((T ^ k) x) = (S ^ k) (p x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

lemma nil_inj {P : Type} [AddCommGroup P] [Module ℂ P] (N : Module.End ℂ P) (hN : IsNilpotent N)
    {c : ℂ} (hc : c ≠ 0) (k : ℕ) (x : P) (h : ((N + c • (1 : Module.End ℂ P)) ^ k) x = 0) : x = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply] at h
    apply ih
    obtain ⟨m, hm⟩ := hN
    refine inj_of (N + c • (1 : Module.End ℂ P)) hc ⟨m, ?_⟩ h
    rw [add_sub_cancel_right, hm]; rfl

lemma ext_M {x y : M E F} (h1 : ∀ n, pE n x = pE n y) (h2 : ∀ n, pF n x = pF n y) : x = y :=
  Prod.ext (Finsupp.ext h1) (Finsupp.ext h2)

end model
end P284413

open P284413 OMA.S_mo_284413_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_284413_c2.main := by
  constructor
  · intro V _ _ X D h
    refine ⟨fun μ => ⟨fun v hv => map_D h μ hv, fun v hv => map_X h μ hv⟩,
      fun μ hμ => ⟨bij_D h hμ, bij_X h hμ⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      exact mem_W.2 ⟨1, by simp [hv]⟩
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      rw [show (-1 : ℂ) = 0 - 1 by ring, mem_W' h]
      exact ⟨1, by simp [hv]⟩
    · rw [← h]; simp only [neg_mul, mul_neg]; abel
    · ext v
      rw [show (-1 : ℂ) = 0 - 1 by ring, mem_W' h, mem_W]
      simp only [zero_smul, sub_zero, mul_neg, neg_pow_app]
    · ext v
      rw [mem_W, mem_W]
      have : D * -X - (-1 : ℂ) • (1 : Module.End ℂ V) = -(X * D) := by
        rw [mul_neg, sub_eq_iff_eq_add.1 h, neg_smul, one_smul]; abel
      simp only [this, zero_smul, sub_zero, neg_pow_app]
  · intro E F _ _ _ _ u v hN
    have hN' : IsNilpotent (u ∘ₗ v : Module.End ℂ F) := by
      obtain ⟨k, hk⟩ := hN
      refine ⟨k + 1, ?_⟩
      have : ∀ j : ℕ, ∀ y, v (((u ∘ₗ v : Module.End ℂ F) ^ j) y) =
          ((v ∘ₗ u : Module.End ℂ E) ^ j) (v y) := by
        intro j y
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
      ext y
      rw [pow_succ', Module.End.mul_apply, LinearMap.comp_apply, this, hk]; simp
    have e0 : ∀ x : E, iE 0 x ∈ W (XX u v) (DD u v) 0 := by
      intro x
      obtain ⟨k, hk⟩ := hN
      refine mem_W.2 ⟨k, ?_⟩
      have : ∀ j : ℕ, ((XX u v * DD u v) ^ j) (iE 0 x) = iE 0 (((v ∘ₗ u : Module.End ℂ E) ^ j) x) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
            Module.End.mul_apply, DD_E0, XX_F0]; rfl
      rw [zero_smul, sub_zero, this, hk]; simp
    have f0 : ∀ y : F, iF 0 y ∈ W (XX u v) (DD u v) (-1) := by
      intro y
      obtain ⟨k, hk⟩ := hN'
      rw [show (-1 : ℂ) = 0 - 1 by ring, mem_W' (weyl u v)]
      refine ⟨k, ?_⟩
      have : ∀ j : ℕ, ((DD u v * XX u v) ^ j) (iF 0 y) = iF 0 (((u ∘ₗ v : Module.End ℂ F) ^ j) y) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
            Module.End.mul_apply, XX_F0, DD_E0]; rfl
      rw [zero_smul, sub_zero, this, hk]; simp
    have be : Function.Bijective ((iE 0).codRestrict (W (XX u v) (DD u v) 0) e0) := by
      constructor
      · intro a b hab
        have := congrArg (fun z : W (XX u v) (DD u v) 0 => pE 0 (z : M E F)) hab
        simpa [pE, iE] using this
      · rintro ⟨x, hx⟩
        refine ⟨pE 0 x, Subtype.ext (ext_M (fun n => ?_) fun n => ?_)⟩
        · rcases n with _ | n
          · simp [pE, iE]
          · obtain ⟨k, hk⟩ := mem_W.1 hx
            have h1 := tr (pE (n + 1)) (XX u v * DD u v - (0 : ℂ) • 1)
              ((v ∘ₗ u : Module.End ℂ E) + ((n + 1 : ℕ) : ℂ) • (1 : Module.End ℂ E))
              (fun x => by simpa using pE_th u v (n + 1) x) k x
            rw [hk, map_zero] at h1
            have := nil_inj _ hN (Nat.cast_ne_zero.2 n.succ_ne_zero) k _ h1.symm
            simp [this]; simp [pE, iE]
        · obtain ⟨k, hk⟩ := mem_W.1 hx
          have h1 := tr (pF n) (XX u v * DD u v - (0 : ℂ) • 1)
            ((u ∘ₗ v : Module.End ℂ F) + (-((n : ℂ) + 1)) • (1 : Module.End ℂ F))
            (fun x => by
              have := pF_th u v n x
              simp only [zero_smul, sub_zero, Module.End.mul_apply, this]
              simp; module) k x
          rw [hk, map_zero] at h1
          have := nil_inj _ hN' (neg_ne_zero.2 (Nat.cast_add_one_ne_zero n)) k _ h1.symm
          simp [this]; simp [pF, iE]
    have bf : Function.Bijective ((iF 0).codRestrict (W (XX u v) (DD u v) (-1)) f0) := by
      constructor
      · intro a b hab
        have := congrArg (fun z : W (XX u v) (DD u v) (-1) => pF 0 (z : M E F)) hab
        simpa [pF, iF] using this
      · rintro ⟨x, hx⟩
        refine ⟨pF 0 x, Subtype.ext (ext_M (fun n => ?_) fun n => ?_)⟩
        · obtain ⟨k, hk⟩ := mem_W.1 hx
          have h1 := tr (pE n) (XX u v * DD u v - (-1 : ℂ) • 1)
            ((v ∘ₗ u : Module.End ℂ E) + ((n : ℂ) + 1) • (1 : Module.End ℂ E))
            (fun x => by
              have := pE_th u v n x
              simp only [LinearMap.sub_apply, map_sub, Module.End.mul_apply, this]
              simp; module) k x
          rw [hk, map_zero] at h1
          have := nil_inj _ hN (Nat.cast_add_one_ne_zero n) k _ h1.symm
          simp [this]; simp [pE, iF]
        · rcases n with _ | n
          · simp [pF, iF]
          · obtain ⟨k, hk⟩ := mem_W.1 hx
            have h1 := tr (pF (n + 1)) (XX u v * DD u v - (-1 : ℂ) • 1)
              ((u ∘ₗ v : Module.End ℂ F) + (-((n : ℂ) + 1)) • (1 : Module.End ℂ F))
              (fun x => by
                have := pF_th u v (n + 1) x
                simp only [LinearMap.sub_apply, map_sub, Module.End.mul_apply, this]
                simp; module) k x
            rw [hk, map_zero] at h1
            have := nil_inj _ hN' (neg_ne_zero.2 (Nat.cast_add_one_ne_zero n)) k _ h1.symm
            simp [this]; simp [pF, iF]
    exact ⟨M E F, inferInstance, inferInstance, XX u v, DD u v, LinearEquiv.ofBijective _ be,
      LinearEquiv.ofBijective _ bf, weyl u v, fun x => DD_E0 u v x, fun y => XX_F0 u v y⟩
