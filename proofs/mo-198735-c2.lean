import OMAStatements.S_mo_198735_c2

open OMA.S_mo_198735_c2 TrivSqZeroExt IsLocalRing
namespace Counterexample
noncomputable section

abbrev R := PowerSeries ℚ
abbrev K := FractionRing R
abbrev S := TrivSqZeroExt R K

instance : IsLocalRing S := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (R := S) ?_
  intro a
  erw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst, fst_sub, fst_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

def t : S := inl PowerSeries.X
def u (n : ℕ) : S := inr ((algebraMap R K PowerSeries.X)⁻¹ ^ n)

lemma ht : t ∈ maximalIdeal S := by
  change ¬ IsUnit (inl (PowerSeries.X : R) : S)
  intro h
  have e := PowerSeries.isUnit_iff_constantCoeff.mp (isUnit_inl_iff (M := K) (r := (PowerSeries.X : R)) |>.mp h)
  simp at e

lemma hu (n : ℕ) : t * u (n + 1) = u n := by
  have h : algebraMap R K PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr PowerSeries.X_ne_zero
  unfold t u
  refine (inl_mul_inr (PowerSeries.X : R) ((algebraMap R K PowerSeries.X)⁻¹ ^ (n+1))).trans ?_
  rw [Algebra.smul_def, pow_succ', ← mul_assoc, mul_inv_cancel₀ h, one_mul]

lemma hu0 : u 0 ≠ 0 := by
  intro h
  have e := congrArg TrivSqZeroExt.snd h
  simp [u] at e

lemma not_noetherian {A : Type} [CommRing A] [IsLocalRing A] (x : A)
    (hx : x ≠ 0) (hd : ∀ n : ℕ, x ∈ maximalIdeal A ^ n) : ¬ IsNoetherianRing A := by
  intro h
  have he : x ∈ ⨅ n : ℕ, maximalIdeal A ^ n := Ideal.mem_iInf.mpr hd
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top] at he
  exact hx he

lemma obstruction {A : Type} [CommRing A] [IsLocalRing A] (t : A) (ht : t ∈ maximalIdeal A)
    (u : ℕ → A) (hu : ∀ n, t * u (n+1) = u n) (hu0 : u 0 ≠ 0)
    (B : Type) [CommRing B] [Algebra A B] (hb : DerivedComplete A B) :
    ¬ (algebraMap A B).FaithfullyFlat := by
  intro hf
  have e : (fun (n : ℕ) => (algebraMap A B) (u n)) = (fun _ : ℕ => (0 : B)) := by
    apply (hb t ht).injective
    funext n
    simp only [Algebra.smul_def, ← map_mul, hu, sub_self, mul_zero]
  apply hu0
  apply hf.injective
  rw [map_zero]
  exact congrFun e 0

section Tower
variable {A : Type} [CommRing A] (I : Ideal A)

lemma cycles (v : ∀ n, Level I n) : v ∈ roosH0 I ↔ differential I v = 0 :=
  (sub_eq_zero (a := v) (b := shift I v)).symm

lemma tower_failure (x : A) (hx : x ≠ 0) (hd : ∀ n : ℕ, x ∈ I ^ n) :
    ¬ (unitMap I).FaithfullyFlat := by
  intro hf
  apply hx
  apply hf.injective
  rw [map_zero]
  apply Subtype.ext
  funext n
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hd n)

end Tower

open PowerSeries

/-- Each iteration determines one more coefficient. -/
def approxSeq (f : R) (b : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 0
  | k+1, i => b i + f * approxSeq f b k (i+1)

lemma gain {f a b : R} (hf : X ∣ f) (k : ℕ)
    (h : ∀ j < k, coeff j a = coeff j b) : coeff k (f * a) = coeff k (f * b) := by
  have hd : X ^ k ∣ a - b := X_pow_dvd_iff.mpr fun j hj => by
    rw [map_sub, h j hj, sub_self]
  have he : X ^ (k+1) ∣ f * a - f * b := by
    rw [← mul_sub, pow_succ']
    exact mul_dvd_mul hf hd
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp he k k.lt_succ_self

lemma telescope (f : R) (hf : X ∣ f) :
    Function.Bijective (fun u : ℕ → R => fun n => u n - f * u (n+1)) := by
  constructor
  · intro u v h
    funext i
    apply PowerSeries.ext
    intro k
    induction k using Nat.strong_induction_on generalizing i with
    | h k ih =>
      have he := congrArg (coeff k (R := ℚ)) (congrFun h i)
      change coeff k (u i - f * u (i+1)) = coeff k (v i - f * v (i+1)) at he
      rw [map_sub, map_sub, gain hf k (fun j hj => ih j hj (i+1))] at he
      exact sub_left_inj.mp he
  · intro b
    let u : ℕ → R := fun i => PowerSeries.mk fun k => coeff k (approxSeq f b (k+1) i)
    have stable (k : ℕ) (m : ℕ) (hm : k < m) (i : ℕ) :
        coeff k (u i) = coeff k (approxSeq f b m i) := by
      induction k using Nat.strong_induction_on generalizing m i with
      | h k ih =>
        cases m with
        | zero => omega
        | succ m =>
          unfold u
          simp only [coeff_mk, approxSeq, map_add]
          congr 1
          apply gain hf
          intro j hj
          exact (ih j hj k hj (i+1)).symm.trans (ih j hj m (by omega) (i+1))
    refine ⟨u, ?_⟩
    funext i
    change u i - f * u (i+1) = b i
    rw [sub_eq_iff_eq_add]
    apply PowerSeries.ext
    intro k
    rw [stable k (k+1) k.lt_succ_self, approxSeq, map_add, map_add]
    congr 1
    exact gain hf k fun j hj => (stable j k hj (i+1)).symm

local instance : Algebra S R := TrivSqZeroExt.algebraBase R K

lemma divisible (f : S) (hf : f ∈ maximalIdeal S) : X ∣ f.fst := by
  apply X_dvd_iff.mpr
  by_contra hn
  exact hf (isUnit_iff_isUnit_fst.mpr (PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr hn)))

lemma completeR : DerivedComplete S R :=
  fun f hf => telescope f.fst (divisible f hf)

def v (z : K) (n : ℕ) : S := inr ((algebraMap R K X)⁻¹ ^ n * z)

lemma hv (z : K) (n : ℕ) : t * v z (n+1) = v z n := by
  have hn : algebraMap R K X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr X_ne_zero
  refine (inl_mul_inr (X : R) ((algebraMap R K X)⁻¹ ^ (n+1) * z)).trans ?_
  unfold v
  rw [Algebra.smul_def, ← mul_assoc, pow_succ', ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

lemma principal_of_divides {A : Type} [CommRing A] (I : Ideal A) (x : A) (hx : x ∈ I)
    (h : ∀ a ∈ I, x ∣ a) : I = Ideal.span {x} :=
  le_antisymm (fun a ha => Ideal.mem_span_singleton.mpr (h a ha))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))

lemma distribute {A : Type} [CommRing A] (x y z : A) : x * (y + z) = x*y + x*z :=
  mul_add x y z

lemma principal : maximalIdeal S = Ideal.span {t} := by
  refine principal_of_divides _ t ht ?_
  intro f hf
  obtain ⟨r, hr⟩ := divisible f hf
  refine ⟨inl r + v f.snd 1, ?_⟩
  have e : t * v f.snd 1 = inr f.snd := by simpa [v] using hv f.snd 0
  rw [distribute t (inl r) (v f.snd 1), e]
  refine (inl_fst_add_inr_snd_eq f).symm.trans ?_
  exact congrArg (fun a : S => a + inr f.snd)
    ((congrArg (fun x : R => (inl x : S)) hr).trans (inl_mul K _ _))

lemma universal : IsDerivedCompletionH0 S R := by
  refine ⟨completeR, ?_⟩
  intro M _ _ hm
  constructor
  · intro g h e
    apply LinearMap.ext
    intro r
    exact DFunLike.congr_fun e (inl r : S)
  · intro g
    have kill (z : K) : g (inr z) = 0 := by
      have e : (fun n => g (v z n)) = (fun _ : ℕ => (0 : M)) := by
        apply (hm t ht).injective
        funext n
        change g (v z n) - t • g (v z (n+1)) = 0 - t • (0 : M)
        rw [← g.map_smul, smul_eq_mul, hv, sub_self, smul_zero, sub_self]
      simpa [v] using congrFun e 0
    have agree (s : S) : g (inl s.fst) = g s := by
      calc
        _ = g (inl s.fst + inr s.snd) := by rw [map_add, kill, add_zero]
        _ = _ := by rw [inl_fst_add_inr_snd_eq]
    refine ⟨{ toFun := fun r => g (inl r)
              map_add' := fun r s => by rw [← map_add, inl_add]
              map_smul' := fun a r => ?_ }, ?_⟩
    · change g (inl (a.fst * r)) = a • g (inl r)
      rw [← g.map_smul]
      exact agree (a * inl r)
    · exact LinearMap.ext agree

lemma combine {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
    (t : A) (ht : t ∈ maximalIdeal A) (u : ℕ → A)
    (hu : ∀ n, t * u (n+1) = u n) (hu0 : u 0 ≠ 0)
    (hp : maximalIdeal A = Ideal.span {t})
    (hb : IsDerivedCompletionH0 A B) :
    type_of% @OMA.S_mo_198735_c2.main := by
  have deep (n i : ℕ) : u i ∈ maximalIdeal A ^ n := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← hu i]
      exact Ideal.mul_mem_mul ht (ih _)
  have hd := fun n => deep n 0
  exact ⟨A, inferInstance, inferInstance, not_noetherian _ hu0 hd, ⟨t, hp⟩,
    ⟨B, inferInstance, inferInstance, hb, obstruction t ht u hu hu0 B hb.1⟩,
    tower_failure _ _ hu0 hd⟩

end
end Counterexample

open Counterexample in
theorem OMA.solution : type_of% @OMA.S_mo_198735_c2.main := by
  let : Algebra S R := TrivSqZeroExt.algebraBase R K
  exact combine t ht u hu hu0 principal universal
