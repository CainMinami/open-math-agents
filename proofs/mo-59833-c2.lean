import OMAStatements.S_mo_59833_c2

open OMA.S_mo_59833_c2
open Filter Matrix
open scoped Topology MatrixGroups
noncomputable section
namespace BinaryForms

def shift (g : G₂) : Func →ₐ[ℂ] Func where
  toFun f v := f (vecMul v g.val)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma shift_one (f : Func) : shift 1 f = f := by
  funext v
  change f (vecMul v (1 : Matrix (Fin 2) (Fin 2) ℂ)) = f v
  rw [vecMul_one]

lemma shift_mul (g k : G₂) (f : Func) : shift (g * k) f = shift g (shift k f) := by
  funext v
  change f (vecMul v (g.val * k.val)) = f (vecMul (vecMul v g.val) k.val)
  rw [vecMul_vecMul]

def actOn (S : Subalgebra ℂ Func) (hs : ∀ g f, f ∈ S → shift g f ∈ S) :
    Action G₂ S where
  toFun g := ((shift g).comp S.val).codRestrict S (fun f => hs g f f.property)
  map_one' := by
    apply AlgHom.ext
    intro f
    exact Subtype.ext (shift_one f.val)
  map_mul' g k := by
    apply AlgHom.ext
    intro f
    exact Subtype.ext (shift_mul g k f.val)

lemma sx (g : G₂) : shift g x = g.val 0 0 • x + g.val 1 0 • y := by
  funext v
  change (vecMul v g.val) 0 = g.val 0 0 * v 0 + g.val 1 0 * v 1
  simp [vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

lemma sy (g : G₂) : shift g y = g.val 0 1 • x + g.val 1 1 • y := by
  funext v
  change (vecMul v g.val) 1 = g.val 0 1 * v 0 + g.val 1 1 * v 1
  simp [vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

lemma xin : x ∈ plane := Algebra.subset_adjoin (by simp)
lemma yin : y ∈ plane := Algebra.subset_adjoin (by simp)
lemma xx : x ^ 2 ∈ veronese := Algebra.subset_adjoin (by simp)
lemma xy : x * y ∈ veronese := Algebra.subset_adjoin (by simp)
lemma yy : y ^ 2 ∈ veronese := Algebra.subset_adjoin (by simp)

lemma sub : veronese ≤ plane := by
  apply Algebra.adjoin_le
  rintro f (rfl | rfl | rfl)
  · exact pow_mem xin _
  · exact mul_mem xin yin
  · exact pow_mem yin _

lemma plane_stable (g : G₂) : ∀ f, f ∈ plane → shift g f ∈ plane := by
  suffices h : plane ≤ plane.comap (shift g) from fun _ hf => h hf
  apply Algebra.adjoin_le
  rintro f (rfl | rfl)
  · change shift g x ∈ plane
    rw [sx]
    exact add_mem (plane.smul_mem xin _) (plane.smul_mem yin _)
  · change shift g y ∈ plane
    rw [sy]
    exact add_mem (plane.smul_mem xin _) (plane.smul_mem yin _)

lemma quadratic (a b c d : ℂ) :
    (a • x + b • y) * (c • x + d • y) ∈ veronese := by
  have he : (a • x + b • y) * (c • x + d • y) =
      (a*c) • x^2 + (a*d+b*c) • (x*y) + (b*d) • y^2 := by
    funext v
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    ring
  rw [he]
  exact add_mem (add_mem (veronese.smul_mem xx _) (veronese.smul_mem xy _))
    (veronese.smul_mem yy _)

lemma ver_stable (g : G₂) : ∀ f, f ∈ veronese → shift g f ∈ veronese := by
  suffices h : veronese ≤ veronese.comap (shift g) from fun _ hf => h hf
  apply Algebra.adjoin_le
  rintro f (rfl | rfl | rfl)
  · change shift g (x^2) ∈ veronese
    rw [map_pow, sx, sq]
    apply quadratic
  · change shift g (x*y) ∈ veronese
    rw [map_mul, sx, sy]
    apply quadratic
  · change shift g (y^2) ∈ veronese
    rw [map_pow, sy, sq]
    apply quadratic

def α := actOn plane plane_stable
def β := actOn veronese ver_stable

def e : Pt := ![1,0]

lemma cont {f : Func} (hf : f ∈ plane) : Continuous f := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl
    · exact continuous_apply 0
    · exact continuous_apply 1
  | algebraMap c => exact continuous_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

def upper (a b : ℂ) (ha : a ≠ 0) : G₂ :=
  ⟨!![a, b; 0, a⁻¹], by simp [det_fin_two, ha]⟩

lemma orbit (a b : ℂ) (ha : a ≠ 0) :
    vecMul e (upper a b ha).val = ![a,b] := by
  funext i
  fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, e, upper]

/- 上三角子群的轨道包含第一坐标非零的所有点。在每条水平直线上用连续性延拓。 -/
lemma rigid {n : ℕ} {f : Func} (hf : f ∈ plane)
    (hw : ∀ g ∈ upperB, shift g f = charOf n g • f) :
    f = f e • x^n := by
  have line (b : ℂ) : (fun a : ℂ => f ![a,b]) = fun a => f e * a^n := by
    refine Continuous.ext_on (dense_compl_singleton 0) ?_ ?_ ?_
    · apply (cont hf).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_id
      · exact continuous_const
    · fun_prop
    · intro a ha
      change a ≠ 0 at ha
      have hg := congrFun (hw (upper a b ha) rfl) e
      change f (vecMul e (upper a b ha).val) = a ^ n * f e at hg
      rw [orbit, mul_comm] at hg
      exact hg
  funext v
  have eqv : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  have hv := congrFun (line (v 1)) (v 0)
  rw [eqv] at hv
  exact hv

lemma xweight (n : ℕ) (g : G₂) (hg : g ∈ upperB) :
    shift g (x^n) = charOf n g • x^n := by
  change g.val 1 0 = 0 at hg
  rw [map_pow, sx, hg, zero_smul, add_zero, smul_pow]
  rfl

lemma xne (n : ℕ) : x^n ≠ (0 : Func) := by
  intro h0
  have := congrFun h0 e
  simp [x, e] at this

lemma dim_one {V : Type} [AddCommGroup V] [Module ℂ V] (v : V)
    (hne : v ≠ 0) (hs : ∀ w : V, ∃ c : ℂ, c • v = w) : Module.finrank ℂ V = 1 :=
  finrank_eq_one_iff'.mpr ⟨v,hne,hs⟩

lemma small {V : Type} [AddCommGroup V] [Module ℂ V]
    (hd : Module.finrank ℂ V = 1) : FiniteDimensional ℂ V :=
  Module.finite_of_finrank_pos (by rw [hd]; decide)

lemma trivial_finite {V : Type} [AddCommGroup V] [Module ℂ V]
    (ht : Subsingleton V) : FiniteDimensional ℂ V := by
  exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] V) (fun v => ⟨0, ht.elim _ v⟩)

lemma rank1 {S : Subalgebra ℂ Func} (hs : ∀ g f, f ∈ S → shift g f ∈ S)
    (hle : S ≤ plane) (n : ℕ) (hx : x^n ∈ S) : h (actOn S hs) n = 1 := by
  let a : S := ⟨x^n, hx⟩
  have ha : a ∈ weight (actOn S hs) upperB (charOf n) :=
    fun g hg => Subtype.ext (xweight n g hg)
  unfold h
  refine dim_one (⟨a,ha⟩ : weight (actOn S hs) upperB (charOf n)) ?_ ?_
  · intro hz
    exact xne n (congrArg (fun t => t.val.val) hz)
  · intro f
    have hf : ∀ g ∈ upperB, shift g f.val.val = charOf n g • f.val.val :=
      fun g hg => congrArg Subtype.val (f.property g hg)
    exact ⟨f.val.val e, Subtype.ext (Subtype.ext (rigid (hle f.val.property) hf).symm)⟩

lemma ha (n : ℕ) : h α n = 1 := rank1 plane_stable le_rfl n (pow_mem xin n)

lemma parity {f : Func} (hf : f ∈ veronese) : f (-e) = f e := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl | rfl <;> simp [x,y]
  | algebraMap _ => rfl
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
  | mul _ _ _ _ h₁ h₂ => simp [h₁,h₂]

lemma odd_zero {n : ℕ} (hn : ¬ Even n) :
    Subsingleton (weight β upperB (charOf n)) := by
  suffices hz : ∀ f : weight β upperB (charOf n), f = 0 from
    ⟨fun f g => (hz f).trans (hz g).symm⟩
  intro f
  have hf : ∀ g ∈ upperB, shift g f.val.val = charOf n g • f.val.val :=
    fun g hg => congrArg Subtype.val (f.property g hg)
  have he := rigid (sub f.val.property) hf
  have he' := parity f.val.property
  rw [he] at he'
  have ho := Nat.not_even_iff_odd.mp hn
  have hv : -f.val.val e = f.val.val e := by
    simpa [x, e, ho.neg_one_pow] using he'
  have hz : f.val.val e = 0 := by linear_combination -hv / 2
  apply Subtype.ext
  apply Subtype.ext
  change f.val.val = 0
  rw [he, hz, zero_smul]

lemma hb (n : ℕ) : h β n = if Even n then 1 else 0 := by
  split
  · rename_i hn
    apply rank1 ver_stable sub
    obtain ⟨k,hk⟩ := hn
    rw [hk, ← two_mul, pow_mul]
    exact pow_mem xx k
  · rename_i hn
    have := odd_zero hn
    exact Module.finrank_zero_of_subsingleton

lemma finiteA : finiteMult α := fun n => small (ha n)

lemma finiteB : finiteMult β := by
  intro n
  by_cases he : Even n
  · exact small ((hb n).trans (if_pos he))
  · exact trivial_finite (odd_zero he)

lemma ratA : rational (h α) := by
  refine ⟨1, 1 - Polynomial.X ^ 1, by simp, ?_⟩
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
    sub_mul, one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  cases n <;> simp [series, ha]

lemma ratB : rational (h β) := by
  refine ⟨1, 1 - Polynomial.X ^ 2, by simp [Polynomial.coeff_X_pow], ?_⟩
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
    sub_mul, one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  by_cases hn : 2 ≤ n
  · have he : Even (n - 2) ↔ Even n := by rw [Nat.even_sub hn]; simp
    simp [series, hb, hn, he, show n ≠ 0 by omega]
  · interval_cases n <;> simp [series, hb]

lemma oscillates :
    ¬ ∃ L : ℝ, Tendsto (fun n => (h β n : ℝ) / h α n) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  have ev : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have od : Tendsto (fun n : ℕ => n+n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (n+n)) ev
  have a : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 L) := by
    simpa [Function.comp_def, ha, hb, show ∀ n : ℕ, Even (n+n) from fun n => ⟨n,rfl⟩] using
      hL.comp ev
  have b : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L) := by
    have odd : ∀ n : ℕ, ¬ Even (n+n+1) := by
      intro n
      rw [Nat.not_even_iff_odd]
      exact ⟨n, by omega⟩
    simpa [Function.comp_def, ha, hb, odd] using hL.comp od
  exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds a).trans
    (tendsto_nhds_unique b tendsto_const_nhds))

lemma forms_plane : forms ≤ plane.toSubmodule := by
  apply Submodule.span_le.mpr
  rintro f ⟨a,b,k,rfl⟩
  exact pow_mem (add_mem (plane.smul_mem xin a) (plane.smul_mem yin b)) _

lemma forms_stable (g : G₂) : ∀ f, f ∈ forms → shift g f ∈ forms := by
  suffices ht : forms ≤ forms.comap (shift g).toLinearMap from fun _ hf => ht hf
  apply Submodule.span_le.mpr
  rintro f ⟨a,b,k,rfl⟩
  change shift g ((a • x + b • y) ^ (2^k : ℕ)) ∈ forms
  rw [map_pow, map_add, map_smul, map_smul, sx, sy]
  apply Submodule.subset_span
  refine ⟨a*g.val 0 0 + b*g.val 0 1, a*g.val 1 0 + b*g.val 1 1, k, ?_⟩
  congr 1
  simp only [smul_add, smul_smul, add_smul]
  abel

def actForms (g : G₂) : forms →ₗ[ℂ] forms :=
  (shift g).toLinearMap.restrict (forms_stable g)

def τ : Action G₂ Base where
  toFun g := TrivSqZeroExt.map (actForms g)
  map_one' := by
    have he : actForms 1 = LinearMap.id := by
      apply LinearMap.ext
      intro f
      exact Subtype.ext (shift_one f.val)
    rw [he, TrivSqZeroExt.map_id]
    rfl
  map_mul' g k := by
    have he : actForms (g*k) = (actForms g).comp (actForms k) := by
      apply LinearMap.ext
      intro f
      exact Subtype.ext (shift_mul g k f.val)
    rw [he, TrivSqZeroExt.map_comp_map]
    rfl

lemma fst_τ (g : G₂) (a : Base) : (τ g a).fst = a.fst :=
  TrivSqZeroExt.fst_map (actForms g) a
lemma snd_τ (g : G₂) (a : Base) : (τ g a).snd.val = shift g a.snd.val :=
  congrArg Subtype.val (TrivSqZeroExt.snd_map (actForms g) a)

/- 限制到横轴后可用一元多项式系数检测缺失的次数。 -/
lemma gap {n : ℕ} (hn : ¬ ∃ k : ℕ, n = 2^k) {f : Func} (hf : f ∈ forms) :
    ∃ p : Polynomial ℂ, p.coeff n = 0 ∧ ∀ t : ℂ, p.eval t = f ![t,0] := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,b,k,rfl⟩ := hf
    refine ⟨Polynomial.C (a^(2^k : ℕ)) * Polynomial.X^(2^k : ℕ), ?_, ?_⟩
    · have hne : (2^k : ℕ) ≠ n := fun he => hn ⟨k,he.symm⟩
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hne.symm]
    · intro t
      simp [x,y,mul_pow]
  | zero => exact ⟨0, by simp, by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨p,hp,ep⟩ := ihf
    obtain ⟨q,hq,eq⟩ := ihg
    exact ⟨p+q, by simp [hp,hq], by simp [ep,eq]⟩
  | smul a f _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    exact ⟨Polynomial.C a * p, by simp [Polynomial.coeff_C_mul,hp], by simp [ep]⟩

lemma absent {n : ℕ} (hn : ¬ ∃ k : ℕ, n = 2^k) : x^n ∉ forms := by
  intro hx
  obtain ⟨p,hp,ep⟩ := gap hn hx
  have he : p = Polynomial.X^n := by
    apply Polynomial.funext
    intro t
    simp [ep, x]
  rw [he] at hp
  simp at hp

abbrev E (n : ℕ) := weight τ upperB (charOf n)

lemma second {n : ℕ} (f : E n) :
    f.val.snd.val = f.val.snd.val e • x^n := by
  apply rigid (forms_plane f.val.snd.property)
  intro g hg
  rw [← snd_τ, f.property g hg]
  rfl

lemma no_second {n : ℕ} (hn : ¬ ∃ k : ℕ, n = 2^k) (f : E n) : f.val.snd = 0 := by
  have hz : f.val.snd.val e = 0 := by
    by_contra hnz
    have hm : f.val.snd.val e • x^n ∈ forms := by rw [← second f]; exact f.val.snd.property
    have hmem := forms.smul_mem (f.val.snd.val e)⁻¹ hm
    rw [inv_smul_smul₀ hnz] at hmem
    exact absent hn hmem
  apply Subtype.ext
  change f.val.snd.val = 0
  rw [second f, hz, zero_smul]

lemma no_first {n : ℕ} (hn : 0 < n) (f : E n) : f.val.fst = 0 := by
  let g := upper 2 0 (by norm_num)
  have he : f.val.fst = (2 : ℂ)^n * f.val.fst := by
    exact (fst_τ g f.val).symm.trans (congrArg TrivSqZeroExt.fst (f.property g rfl))
  have hpow : (2 : ℂ)^n ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ (by decide : (1:ℕ) < 2) hn.ne').ne'
  exact (mul_eq_zero.mp (show ((2 : ℂ)^n - 1) * f.val.fst = 0 by
    rw [sub_mul, one_mul, ← he, sub_self])).resolve_left (sub_ne_zero.mpr hpow)

lemma dim_at_zero : h τ 0 = 1 := by
  have hm : (1 : Base) ∈ E 0 := by
    intro g _
    simp [charOf]
  refine dim_one (⟨1, hm⟩ : E 0) ?_ ?_
  · intro he
    exact one_ne_zero (show (1:ℂ) = 0 from congrArg (fun a : E 0 => a.val.fst) he)
  · intro f
    refine ⟨f.val.fst, Subtype.ext (TrivSqZeroExt.ext ?_ ?_)⟩
    · change f.val.fst * 1 = _
      exact mul_one _
    · change f.val.fst • (0 : forms) = f.val.snd
      rw [smul_zero]
      exact (no_second (by rintro ⟨k,hk⟩; exact (pow_ne_zero k (by decide : (2:ℕ) ≠ 0)) hk.symm) f).symm

lemma dim_present {n : ℕ} (hp : ∃ k : ℕ, n = 2^k) : h τ n = 1 := by
  obtain ⟨k,rfl⟩ := hp
  have hx : x^(2^k : ℕ) ∈ forms := by
    apply Submodule.subset_span
    exact ⟨1, 0, k, by simp⟩
  let a : Base := TrivSqZeroExt.inr (⟨_,hx⟩ : forms)
  have hm : a ∈ E (2^k) := by
    intro g hg
    apply TrivSqZeroExt.ext
    · rw [fst_τ, TrivSqZeroExt.fst_smul]
      exact (smul_zero _).symm
    · apply Subtype.ext
      rw [snd_τ]
      exact xweight _ g hg
  refine dim_one (⟨a, hm⟩ : E (2^k)) ?_ ?_
  · intro he
    exact xne (2^k) (congrArg (fun b : E (2^k) => b.val.snd.val) he)
  · intro f
    refine ⟨f.val.snd.val e, Subtype.ext (TrivSqZeroExt.ext ?_ ?_)⟩
    · change f.val.snd.val e • (0 : ℂ) = f.val.fst
      rw [smul_zero, no_first (by positivity) f]
    · exact Subtype.ext (second f).symm

lemma empty_weight {n : ℕ} (hn : 0 < n) (hp : ¬ ∃ k : ℕ, n = 2^k) :
    Subsingleton (E n) := by
  have hz (f : E n) : f = 0 :=
    Subtype.ext (TrivSqZeroExt.ext (no_first hn f) (no_second hp f))
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

lemma finiteBase : finiteMult τ := by
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · exact small dim_at_zero
  by_cases hp : ∃ k : ℕ, n = 2^k
  · exact small (dim_present hp)
  · exact trivial_finite (empty_weight hn hp)

def twice {A : Type} [CommRing A] [Algebra ℂ A] (ρ : Action G₂ A) :
    Action G₂ (A × A) where
  toFun g := (ρ g).prodMap (ρ g)
  map_one' := by rw [map_one]; rfl
  map_mul' g k := by rw [map_mul]; rfl

def splitWeight {A : Type} [CommRing A] [Algebra ℂ A] (ρ : Action G₂ A) (n : ℕ) :
    weight (twice ρ) upperB (charOf n) ≃ₗ[ℂ]
      (weight ρ upperB (charOf n) × weight ρ upperB (charOf n)) where
  toFun f :=
    (⟨f.val.1, fun g hg => congrArg Prod.fst (f.property g hg)⟩,
     ⟨f.val.2, fun g hg => congrArg Prod.snd (f.property g hg)⟩)
  invFun f := ⟨(f.1.val, f.2.val),
    fun g hg => Prod.ext (f.1.property g hg) (f.2.property g hg)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma twice_dim {A : Type} [CommRing A] [Algebra ℂ A] (ρ : Action G₂ A)
    (hf : finiteMult ρ) (n : ℕ) :
    FiniteDimensional ℂ (weight (twice ρ) upperB (charOf n)) ∧
      h (twice ρ) n = h ρ n + h ρ n := by
  have := hf n
  refine ⟨Module.Finite.of_injective (splitWeight ρ n).toLinearMap
    (splitWeight ρ n).injective, ?_⟩
  unfold h
  rw [(splitWeight ρ n).finrank_eq, Module.finrank_prod]

open Classical in
lemma sparse (n : ℕ) (hn : 0 < n) :
    h (twice τ) n = if ∃ k : ℕ, n = 2^k then 2 else 0 := by
  rw [(twice_dim τ finiteBase n).2]
  split
  · rename_i hp
    rw [dim_present hp]
  · rename_i hp
    have := empty_weight hn hp
    have hz : h τ n = 0 := Module.finrank_zero_of_subsingleton
    rw [hz]

lemma no_powers_between {m k : ℕ} (hl : 2^k < m) (hr : m < 2^(k+1)) :
    ¬ ∃ j : ℕ, m = 2^j := by
  rintro ⟨j,rfl⟩
  rcases le_or_gt j k with hj | hj
  · exact hl.not_ge (pow_le_pow_right₀ (by decide) hj)
  · exact hr.not_ge (pow_le_pow_right₀ (by decide) hj)

/- 在远大于分子和分母次数的 2 的幂处比较系数。卷积中只有分母常数项能贡献。 -/
lemma irrationalSeries : ¬ rational (h (twice τ)) := by
  classical
  rintro ⟨p,q,hq,eq⟩
  let k := p.natDegree + q.natDegree
  have hk : k < 2^k := Nat.lt_two_pow_self
  have hqk : q.natDegree < 2^k := lt_of_le_of_lt (Nat.le_add_left _ _) hk
  have hpk : p.natDegree < 2^k := lt_of_le_of_lt (Nat.le_add_right _ _) hk
  let N := 2^(k+1)
  have hN : N = 2^k * 2 := pow_succ _ _
  have hp : p.natDegree < N := by omega
  have he := congrArg (PowerSeries.coeff N) eq
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hp,
    PowerSeries.coeff_mul, Finset.sum_eq_single (0,N)] at he
  · change PowerSeries.coeff 0 (q : PowerSeries ℂ) *
      PowerSeries.coeff N (series (h (twice τ))) = 0 at he
    unfold series at he
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, sparse N (by omega),
      if_pos (show ∃ j : ℕ, N = 2^j from ⟨k+1,rfl⟩)] at he
    exact (mul_ne_zero hq (by norm_num)) he
  · rintro ⟨i,j⟩ hij hne
    have hij' : i+j=N := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change PowerSeries.coeff i (q : PowerSeries ℂ) *
      PowerSeries.coeff j (series (h (twice τ))) = 0
    rw [Polynomial.coeff_coe]
    by_cases hi : q.natDegree < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    have hi' : i ≠ 0 := by
      intro h0
      exact hne (Prod.ext h0 (show j = N by omega))
    have hgap := no_powers_between (m := j) (k := k) (by omega) (show j < N by omega)
    unfold series
    rw [PowerSeries.coeff_mk, sparse j (by omega), if_neg hgap, Nat.cast_zero, mul_zero]
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add N))).elim

lemma compareWeight {G A A' : Type} [Group G] [CommRing A] [CommRing A']
    [Algebra ℂ A] [Algebra ℂ A'] (ρ : Action G A) (σ : Action G A')
    (i : A' →ₗ[ℂ] A) (hi : Function.Injective i)
    (he : ∀ g a, i (σ g a) = ρ g (i a))
    (B : Set G) (χ : G → ℂ) (hf : FiniteDimensional ℂ (weight ρ B χ)) :
    FiniteDimensional ℂ (weight σ B χ) ∧
    Module.finrank ℂ (weight σ B χ) ≤ Module.finrank ℂ (weight ρ B χ) := by
  have hw : ∀ a, a ∈ weight σ B χ → i a ∈ weight ρ B χ := by
    intro a ha g hg
    rw [← he, ha g hg, map_smul]
  let j : weight σ B χ →ₗ[ℂ] weight ρ B χ :=
    (i.comp (weight σ B χ).subtype).codRestrict _ (fun a => hw a.val a.property)
  have inj : Function.Injective j :=
    fun _ _ h0 => Subtype.ext (hi (congrArg Subtype.val h0))
  exact ⟨Module.Finite.of_injective j inj, LinearMap.finrank_le_finrank_of_injective inj⟩

lemma limitCoeff {l : ℕ} (a : Index l → ℕ) (n : Index l) :
    ∀ᶠ D in atTop, MvPolynomial.coeff n (trunc a D) = (a n : ℂ) := by
  filter_upwards [eventually_ge_atTop ({n} : Finset (Index l))] with D hD
  have hn : n ∈ D := hD (Finset.mem_singleton_self n)
  simp [trunc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hn]


/- 让对角矩阵作用后再按次数缩放，取极限从任意非零不变子空间中提取纯幂。 -/

lemma cyclic (n : ℕ) : binary n = Submodule.span ℂ
    (Set.range fun g : G₂ => shift g (x^n)) := by
  rfl

lemma genMem (n : ℕ) : x^n ∈ binary n := by
  rw [cyclic]
  exact Submodule.subset_span ⟨1, shift_one _⟩

lemma binary_stable (n : ℕ) (g : G₂) :
    ∀ f, f ∈ binary n → shift g f ∈ binary n := by
  suffices h : binary n ≤ (binary n).comap (shift g).toLinearMap from fun _ hf => h hf
  rw [cyclic]
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact Submodule.subset_span ⟨g*k, shift_mul g k _⟩

def π (n : ℕ) : Representation ℂ G₂ (binary n) where
  toFun g := (shift g).toLinearMap.restrict (binary_stable n g)
  map_one' := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (shift_one _)
  map_mul' g k := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (shift_mul g k _)

lemma finite_binary (n : ℕ) : FiniteDimensional ℂ (binary n) := by
  induction n with
  | zero =>
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ({1} : Set Func))
    rw [cyclic]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    dsimp only
    rw [pow_zero, map_one]
    exact Submodule.subset_span (Set.mem_singleton _)
  | succ n ih =>
    let L := LinearMap.mul ℂ (A := Func) x
    let K := LinearMap.mul ℂ (A := Func) y
    apply Submodule.finiteDimensional_of_le
      (S₂ := (binary n).map L ⊔ (binary n).map K)
    rw [cyclic]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    let f := shift g (x^n)
    have hf : f ∈ binary n := binary_stable n g _ (genMem n)
    dsimp only
    rw [pow_succ', map_mul, sx, add_mul, smul_mul_assoc, smul_mul_assoc]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem _ (g.val 0 0)
        (Submodule.mem_map_of_mem (f := L) hf),
      _, Submodule.smul_mem _ (g.val 1 0) (Submodule.mem_map_of_mem (f := K) hf), rfl⟩

lemma binary_plane (n : ℕ) : binary n ≤ plane.toSubmodule := by
  rw [cyclic]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact plane_stable g _ (pow_mem xin _)

lemma homo {n : ℕ} {f : Func} (hf : f ∈ binary n) (a : ℂ) (v : Pt) :
    f (a • v) = a^n * f v := by
  rw [cyclic] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,rfl⟩ := hf
    dsimp only
    rw [map_pow, sx]
    simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x,y]
    rw [← mul_pow]
    congr 1
    ring
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂,mul_add]
  | smul _ _ _ ih => simp [ih, mul_left_comm]


lemma nonzero_at {n : ℕ} {f : Func} (hf : f ∈ binary n) (hne : f ≠ 0) :
    ∃ g : G₂, shift g f e ≠ 0 := by
  by_contra! hz
  apply hne
  funext v
  have hl : (fun t : ℂ => f ![t, v 1]) = fun _ => (0:ℂ) := by
    refine Continuous.ext_on (dense_compl_singleton 0) ?_ continuous_const ?_
    · apply (cont (binary_plane n hf)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_id
      · exact continuous_const
    · intro a ha
      change a ≠ 0 at ha
      change f ![a, v 1] = 0
      rw [← orbit a (v 1) ha]
      exact hz _
  have he := congrFun hl (v 0)
  rw [show ![v 0, v 1] = v by funext i; fin_cases i <;> rfl] at he
  exact he

def squeeze (f : Func) (z : ℂ) : Func := fun v => f ![v 0, z^2 * v 1]

lemma squeeze_ne {n : ℕ} {f : Func} (hf : f ∈ binary n) (z : ℂ) (hz : z ≠ 0) :
    squeeze f z = z^n • shift (upper z⁻¹ 0 (inv_ne_zero hz)) f := by
  funext v
  change f ![v 0, z^2 * v 1] = z^n * f (vecMul v (upper z⁻¹ 0 (inv_ne_zero hz)).val)
  rw [← homo hf]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, Fin.sum_univ_two, upper]
  fin_cases i <;> simp <;> field_simp

lemma squeeze_zero {n : ℕ} {f : Func} (hf : f ∈ binary n) :
    squeeze f 0 = f e • x^n := by
  funext v
  change f ![v 0, (0:ℂ)^2 * v 1] = f e * (v 0)^n
  rw [mul_comm (f e), ← homo hf]
  congr 1
  funext i
  fin_cases i <;> simp [e]

lemma squeeze_cont {n : ℕ} {f : Func} (hf : f ∈ binary n) : Continuous (squeeze f) := by
  apply continuous_pi
  intro v
  apply (cont (binary_plane n hf)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · change Continuous (fun z : ℂ => z^2 * v 1)
    fun_prop


lemma all_binary {n : ℕ} (W : Submodule ℂ Func) (hW : W ≤ binary n)
    (hs : ∀ g f, f ∈ W → shift g f ∈ W) {f : Func} (hf : f ∈ W) (hne : f ≠ 0) :
    binary n ≤ W := by
  obtain ⟨g,hg⟩ := nonzero_at (hW hf) hne
  let u := shift g f
  have hu : u ∈ W := hs g f hf
  have hb := hW hu
  have fd := finite_binary n
  have fw := Submodule.finiteDimensional_of_le hW
  have hz : squeeze u 0 ∈ W := by
    have hc := W.closed_of_finiteDimensional.preimage (squeeze_cont hb)
    have hi : ({0}ᶜ : Set ℂ) ⊆ squeeze u ⁻¹' (W : Set Func) := by
      intro z hz
      change z ≠ 0 at hz
      change squeeze u z ∈ W
      rw [squeeze_ne hb z hz]
      exact W.smul_mem _ (hs _ _ hu)
    exact closure_minimal hi hc ((dense_compl_singleton 0) 0)
  rw [squeeze_zero hb] at hz
  have hx := W.smul_mem (u e)⁻¹ hz
  change u e ≠ 0 at hg
  rw [inv_smul_smul₀ hg] at hx
  rw [cyclic]
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact hs k _ hx

def high (n : ℕ) : binary n := ⟨x^n,genMem n⟩

lemma high_ne (n : ℕ) : high n ≠ 0 := fun hz => xne n (congrArg Subtype.val hz)

lemma simple (n : ℕ) : (π n).IsIrreducible := by
  have nt : Nontrivial (Subrepresentation (π n)) := by
    refine ⟨⊤, ⊥, ?_⟩
    intro he
    have ht : high n ∈ (⊤ : Subrepresentation (π n)).toSubmodule := Submodule.mem_top
    rw [he] at ht
    exact high_ne n ht
  apply IsSimpleOrder.of_forall_eq_top
  intro S hS
  have hne : S.toSubmodule ≠ ⊥ := fun he => hS (Subrepresentation.ext he)
  obtain ⟨f,hf,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let W := S.toSubmodule.map (binary n).subtype
  have hw : W ≤ binary n := Submodule.map_subtype_le _ _
  have hs : ∀ g p, p ∈ W → shift g p ∈ W := by
    rintro g _ ⟨w,hmem,rfl⟩
    exact ⟨π n g w, S.apply_mem_toSubmodule g hmem, rfl⟩
  have hall : binary n ≤ W := all_binary W hw hs
    (f := f.val) ⟨f,hf,rfl⟩ (fun hh => h0 (Subtype.ext hh))
  apply Subrepresentation.ext
  apply top_unique
  intro p _
  obtain ⟨w,hw,he⟩ := hall p.property
  exact (show w = p from Subtype.ext he) ▸ hw


section Multiplicity
variable {A : Type} [CommRing A] [Algebra ℂ A]

def evalHigh (ρ : Action G₂ A) (n : ℕ) :
    (π n).IntertwiningMap (rep ρ) →ₗ[ℂ] weight ρ upperB (charOf n) where
  toFun F := ⟨F (high n), by
    intro g hg
    change rep ρ g (F (high n)) = _
    have he : π n g (high n) = charOf n g • high n := Subtype.ext (xweight n g hg)
    rw [← F.isIntertwining, he, map_smul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eval_inj (ρ : Action G₂ A) (n : ℕ) : Function.Injective (evalHigh ρ n) := by
  have hs := simple n
  apply (injective_iff_map_eq_zero _).mpr
  intro F hF
  rcases Representation.IsIrreducible.injective_or_eq_zero F with hi | hz
  · exfalso
    apply high_ne n
    apply hi
    rw [map_zero]
    exact congrArg Subtype.val hF
  · exact hz

def covers (ρ : Action G₂ A) : Prop := ∀ n, ∀ a ∈ weight ρ upperB (charOf n),
    ∃ F : (π n).IntertwiningMap (rep ρ), F (high n) = a

lemma realizes_of {ρ : Action G₂ A} (hc : covers ρ) : realizes π ρ := by
  intro n
  have hs : Function.Surjective (evalHigh ρ n) := by
    intro a
    obtain ⟨F,hF⟩ := hc n a.val a.property
    exact ⟨F,Subtype.ext hF⟩
  refine ⟨LinearEquiv.ofBijective (evalHigh ρ n) ⟨eval_inj ρ n, hs⟩, ?_⟩
  intro F p hp
  have he : p = high n := Subtype.ext hp
  rw [he]
  rfl

lemma covers_subalg {S : Subalgebra ℂ Func} (hs : ∀ g f, f ∈ S → shift g f ∈ S)
    (hle : S ≤ plane) : covers (actOn S hs) := by
  intro n a ha
  have hw : ∀ g ∈ upperB, shift g a.val = charOf n g • a.val :=
    fun g hg => congrArg Subtype.val (ha g hg)
  have he := rigid (hle a.property) hw
  by_cases hz : a.val e = 0
  · rw [hz,zero_smul] at he
    exact ⟨0, Subtype.ext he.symm⟩
  have hm : a.val e • x^n ∈ S := by rw [← he]; exact a.property
  have hx := S.smul_mem hm (a.val e)⁻¹
  rw [inv_smul_smul₀ hz] at hx
  have hle' : binary n ≤ S.toSubmodule := by
    rw [cyclic]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hs g _ hx
  let F := (Submodule.inclusion hle').intertwiningMap_of_isIntertwiningMap
    (π n) (rep (actOn S hs)) (fun _ _ => rfl)
  exact ⟨a.val e • F, Subtype.ext he.symm⟩

lemma covers_twice {ρ : Action G₂ A} (hc : covers ρ) : covers (twice ρ) := by
  intro n a ha
  obtain ⟨F,hF⟩ := hc n a.1 (fun g hg => congrArg Prod.fst (ha g hg))
  obtain ⟨J,hJ⟩ := hc n a.2 (fun g hg => congrArg Prod.snd (ha g hg))
  exact ⟨F.prod J, Prod.ext hF hJ⟩
end Multiplicity


lemma constant_binary (p : binary 0) (v : Pt) : p.val v = p.val e := by
  have hm := p.property
  generalize p.val = f at *
  rw [cyclic] at hm
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,rfl⟩ := hf
    simp
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
  | smul _ _ _ ih => simp [ih]

lemma covers_base : covers τ := by
  intro n a ha
  rcases n.eq_zero_or_pos with rfl | hn
  · let L : binary 0 →ₗ[ℂ] Base :=
      { toFun := fun p => p.val e • a
        map_add' := fun p q => add_smul (p.val e) (q.val e) a
        map_smul' := fun c p => mul_smul c (p.val e) a }
    have he : ∀ g p, L (π 0 g p) = rep τ g (L p) := by
      intro g p
      change p.val (vecMul e g.val) • a = τ g (p.val e • a)
      rw [constant_binary p, map_smul]
      have heq : τ g a = a := by
        have hz := no_second (n := 0)
          (by rintro ⟨k,hk⟩; exact (pow_ne_zero k (by decide : (2:ℕ) ≠ 0)) hk.symm) ⟨a,ha⟩
        change a.snd = 0 at hz
        apply TrivSqZeroExt.ext (fst_τ g a)
        apply Subtype.ext
        rw [snd_τ, hz]
        exact map_zero _
      rw [heq]
    refine ⟨L.intertwiningMap_of_isIntertwiningMap (π 0) (rep τ) he, ?_⟩
    change (x^0 : Func) e • a = a
    simp
  have hu : a.fst = 0 := no_first hn (⟨a,ha⟩ : E n)
  by_cases hp : ∃ k : ℕ, n = 2^k
  · have hx : x^n ∈ forms := by
      obtain ⟨k,rfl⟩ := hp
      apply Submodule.subset_span
      exact ⟨1, 0, k, by simp⟩
    have hs : binary n ≤ forms := by
      rw [cyclic]
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact forms_stable g _ hx
    let L := (TrivSqZeroExt.inrHom ℂ forms).comp (Submodule.inclusion hs)
    have he : ∀ g p, L (π n g p) = rep τ g (L p) := by
      intro g p
      exact (TrivSqZeroExt.map_inr (actForms g) (Submodule.inclusion hs p)).symm
    let F := L.intertwiningMap_of_isIntertwiningMap (π n) (rep τ) he
    refine ⟨a.snd.val e • F, TrivSqZeroExt.ext ?_ ?_⟩
    · change a.snd.val e • (0:ℂ) = a.fst
      rw [smul_zero, hu]
    · exact Subtype.ext (second (⟨a,ha⟩ : E n)).symm
  · exact ⟨0, (TrivSqZeroExt.ext hu (no_second hp (⟨a,ha⟩ : E n)) : a = 0).symm⟩


/- 有限维商空间只能出现有限多个不同的共同特征标。逐个消去特征向量，
   这里无需假设作用算子两两交换。 -/
section Common
variable {I J Q : Type} [AddCommGroup Q] [Module ℂ Q]
    (T : J → Module.End ℂ Q) (c : I → J → ℂ) (P : I → Submodule ℂ Q)
    (hP : ∀ i j, ∀ u ∈ P i, T j u = c i j • u)
    (sep : ∀ i k, i ≠ k → ∃ j, c i j ≠ c k j)

include hP sep in
lemma separate (i : I) (s : Finset I) (hi : i ∉ s) {u : Q}
    (hu : u ∈ P i) (hm : u ∈ s.sup P) : u = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty] at hm
    exact hm
  | @insert k s _ ih =>
    rw [Finset.mem_insert, not_or] at hi
    rw [Finset.sup_insert] at hm
    obtain ⟨j,hj⟩ := sep i k hi.1
    let L := T j - (c k j) • LinearMap.id
    have act (m : I) (v : Q) (hv : v ∈ P m) : L v = (c m j - c k j) • v := by
      change T j v - c k j • v = _
      rw [hP m j v hv, sub_smul]
    have stable : s.sup P ≤ (s.sup P).comap L := by
      apply Finset.sup_le
      intro m hms v hv
      change L v ∈ s.sup P
      rw [act m v hv]
      exact Submodule.smul_mem _ _ (Finset.le_sup (f := P) hms hv)
    have hL : L u ∈ s.sup P := by
      obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hm
      rw [← he, map_add, act k v hv, sub_self, zero_smul, zero_add]
      exact stable hw
    rw [act i u hu] at hL
    have hc := (s.sup P).smul_mem (c i j - c k j)⁻¹ hL
    rw [inv_smul_smul₀ (sub_ne_zero.mpr hj)] at hc
    exact ih hi.2 hc

include hP sep in
lemma few [FiniteDimensional ℂ Q] : ∀ᶠ i in cofinite, P i = ⊥ := by
  have hc : IsCompactElement (⨆ i, P i) :=
    (Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian _)
  obtain ⟨s,hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup
    (Submodule ℂ Q) hc P le_rfl
  rw [← Finset.sup_eq_iSup] at hs
  filter_upwards [s.eventually_cofinite_notMem] with i hi
  rw [Submodule.eq_bot_iff]
  intro v hv
  exact separate T c P hP sep i s hi hv (hs (le_iSup P i hv))
end Common


lemma finiteQuotient {G A A' : Type} [Group G] [CommRing A] [CommRing A']
    [Algebra ℂ A] [Algebra ℂ A'] (ρ : Action G A) (σ : Action G A')
    (i : A' →ₗ[ℂ] A) (hi : Function.Injective i)
    (he : ∀ g a, i (σ g a) = ρ g (i a))
    {l : ℕ} (B : Set G) (χ : Index l → G → ℂ)
    (hfin : FiniteDimensional ℂ (A ⧸ LinearMap.range i))
    (hs : ∀ n m, n ≠ m → ∃ g ∈ B, χ n g ≠ χ m g) :
    (∀ᶠ n in cofinite, hilbert σ B χ n = hilbert ρ B χ n) ∧
    ((∀ᶠ n in cofinite, hilbert ρ B χ n ≠ 0) →
      Tendsto (fun n => (hilbert σ B χ n : ℝ) / hilbert ρ B χ n) cofinite (𝓝 1)) := by
  let U := LinearMap.range i
  have hu (g : G) : U ≤ U.comap (ρ g).toLinearMap := by
    rintro _ ⟨a,rfl⟩
    exact ⟨σ g a,he g a⟩
  let T : B → Module.End ℂ (A ⧸ U) := fun g => U.mapQ U (ρ g.val).toLinearMap (hu g.val)
  let c : Index l → B → ℂ := fun n g => χ n g.val
  let P := fun n => (weight ρ B (χ n)).map U.mkQ
  have sep : ∀ n m, n ≠ m → ∃ g, c n g ≠ c m g := by
    intro n m hne
    obtain ⟨g,hg,he'⟩ := hs n m hne
    exact ⟨⟨g,hg⟩,he'⟩
  have hP : ∀ n g, ∀ u ∈ P n, T g u = c n g • u := by
    rintro n g _ ⟨a,ha,rfl⟩
    change U.mkQ (ρ g.val a) = χ n g.val • U.mkQ a
    rw [ha g.val g.property, map_smul]
  have hev : ∀ᶠ n in cofinite, hilbert σ B χ n = hilbert ρ B χ n := by
    filter_upwards [few T c P hP sep] with n hn
    let j : weight σ B (χ n) →ₗ[ℂ] weight ρ B (χ n) :=
      (i.comp (weight σ B (χ n)).subtype).codRestrict _ (by
        intro a g hg
        change ρ g (i a.val) = χ n g • i a.val
        rw [← he, a.property g hg, map_smul])
    have inj : Function.Injective j := fun _ _ h0 => Subtype.ext (hi (congrArg Subtype.val h0))
    have surj : Function.Surjective j := by
      intro a
      have hz : U.mkQ a.val ∈ P n := ⟨a.val, a.property, rfl⟩
      rw [hn, Submodule.mem_bot] at hz
      have ha : a.val ∈ U := Submodule.Quotient.mk_eq_zero U |>.mp hz
      obtain ⟨u,hu⟩ := ha
      have hw : u ∈ weight σ B (χ n) := by
        intro g hg
        apply hi
        rw [he, map_smul, hu, a.property g hg]
      exact ⟨⟨u,hw⟩, Subtype.ext hu⟩
    exact (LinearEquiv.ofBijective j ⟨inj, surj⟩).finrank_eq
  refine ⟨hev, fun hp => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hev, hp] with n hn hne
  simp only [hn]
  exact (div_self (Nat.cast_ne_zero.mpr hne : (hilbert ρ B χ n : ℝ) ≠ 0)).symm

end BinaryForms
open BinaryForms

theorem OMA.solution : type_of% @OMA.S_mo_59833_c2.main := by
  refine ⟨?_, π, fun n => ⟨finite_binary n, simple n, genMem n, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · intro G R A A' _ _ _ _ _ _ _ _ _ _ _ τ₀ ρ σ _ _ i hi _ he l B χ hf
    exact ⟨fun n => compareWeight ρ σ i hi he B (χ n) (hf n), limitCoeff _,
      finiteQuotient ρ σ i hi he B χ⟩
  · refine ⟨α, β, Subalgebra.inclusion sub, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ => rfl, Subalgebra.inclusion_injective sub, fun _ _ => rfl,
      ?_, ?_, realizes_of (covers_subalg plane_stable le_rfl),
      realizes_of (covers_subalg ver_stable sub), finiteA, finiteB, ha, hb, ratA, ratB, oscillates⟩
    · unfold plane
      exact Algebra.FiniteType.adjoin_of_finite (by simp)
    · unfold veronese
      exact Algebra.FiniteType.adjoin_of_finite (by simp)
  · refine ⟨τ, twice τ, ?_, fun _ _ => rfl, fun _ _ => rfl, inferInstance,
      realizes_of (covers_twice covers_base), fun n => (twice_dim τ finiteBase n).1, sparse, irrationalSeries⟩
    intro g a
    exact ⟨fst_τ g a, fun v => congrFun (snd_τ g a) v⟩
