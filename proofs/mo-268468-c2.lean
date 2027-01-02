import OMAStatements.S_mo_268468_c2
import Mathlib

/-!
Proof of mo-268468-c2. The description of the class is the one given by Qiaochu Yuan in the comments under
https://mathoverflow.net/questions/268468 ; the proof follows his indication (partial fractions, and the
antiderivative of `(z - r) ^ n * log (z - r)` is again a combination of the listed functions).
Linear independence: differentiating a relation lowers the degree of the coefficients of the logarithms, and a
simple pole is not a derivative because its integral over a small circle is not zero.
-/

open Polynomial Set Metric OMA.S_mo_268468_c2

namespace OMA.Pf_mo_268468_c2

/-- the points outside `U` -/
abbrev Co (U : Set ℂ) := {r : ℂ // r ∉ U}

/-- a log branch is holomorphic -/
theorem logBranch_hasDerivAt {U : Set ℂ} (hU : IsOpen U) {r : ℂ} {l : ℂ → ℂ} (h : IsLogBranch U r l) {z : ℂ}
    (hz : z ∈ U) : HasDerivAt l (1 / (z - r)) z := by
  have h1 : HasDerivAt (fun w => Complex.exp w + r) (Complex.exp (l z)) (l z) :=
    (Complex.hasDerivAt_exp _).add_const r
  have := HasDerivAt.of_local_left_inverse (h.1.continuousAt (hU.mem_nhds hz)) h1 (Complex.exp_ne_zero _)
    (by filter_upwards [hU.mem_nhds hz] with y hy; rw [h.2 y hy]; ring)
  rw [h.2 z hz] at this
  simpa [one_div] using this

theorem exists_logBranch {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U) (r : Co U) :
    ∃ l : ℂ → ℂ, IsLogBranch U r l := by
  obtain ⟨f, hf, hf'⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU (g := fun z => z - r.1)
    (by fun_prop) (by rintro ⟨z, hz, h⟩; exact r.2 (by rw [← sub_eq_zero.1 h]; exact hz))
  exact ⟨f, hf, fun z hz => hf' hz⟩

theorem sub_ne {U : Set ℂ} (r : Co U) {z : ℂ} (hz : z ∈ U) : z - r.1 ≠ 0 := by
  intro h; exact r.2 (by rw [← sub_eq_zero.1 h]; exact hz)

section span
variable {U : Set ℂ} (L : Co U → ℂ → ℂ)

/-- Every element of the span has an antiderivative in the span. -/
theorem exists_antideriv (hU : IsOpen U) (hL : ∀ r : Co U, IsLogBranch U r (L r)) (g : U → ℂ)
    (hg : g ∈ Submodule.span ℂ (Set.range (basisFun U L))) :
    ∃ G : ℂ → ℂ, (fun z : U => G z) ∈ Submodule.span ℂ (Set.range (basisFun U L)) ∧
      ∀ z : U, HasDerivAt G (g z) z := by
  have mem : ∀ i, basisFun U L i ∈ Submodule.span ℂ (Set.range (basisFun U L)) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  induction hg using Submodule.span_induction with
  | zero => exact ⟨fun _ => 0, Submodule.zero_mem _, fun z => by simpa using hasDerivAt_const (z : ℂ) (0 : ℂ)⟩
  | add x y _ _ hx hy =>
    obtain ⟨X, hX, hX'⟩ := hx
    obtain ⟨Y, hY, hY'⟩ := hy
    exact ⟨fun z => X z + Y z, Submodule.add_mem _ hX hY, fun z => (hX' z).add (hY' z)⟩
  | smul a x _ hx =>
    obtain ⟨X, hX, hX'⟩ := hx
    exact ⟨fun z => a * X z, Submodule.smul_mem _ a hX, fun z => (hX' z).const_mul a⟩
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    cases i with
    | pow n =>
      refine ⟨fun z => (1 / ((n : ℂ) + 1)) * z ^ (n + 1), Submodule.smul_mem _ _ (mem (.pow (n + 1))), fun z => ?_⟩
      have h := (hasDerivAt_pow (n + 1) (z : ℂ)).const_mul (1 / ((n : ℂ) + 1))
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      refine h.congr_deriv ?_
      simp only [basisFun, Nat.add_sub_cancel]
      push_cast
      field_simp
    | pole r n =>
      cases n with
      | zero =>
        refine ⟨L r, ?_, fun z => ?_⟩
        · have := mem (.log r 0)
          simpa [basisFun] using this
        · simpa [basisFun] using logBranch_hasDerivAt hU (hL r) z.2
      | succ n =>
        refine ⟨fun z => (-1 / ((n : ℂ) + 1)) * (1 / (z - r) ^ (n + 1)),
          Submodule.smul_mem _ _ (mem (.pole r n)), fun z => ?_⟩
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hz := sub_ne r z.2
        have h := ((((hasDerivAt_id (z : ℂ)).sub_const r.1).pow (n + 1)).inv (pow_ne_zero _ hz)).const_mul
          (-1 / ((n : ℂ) + 1))
        simp only [one_div]
        refine h.congr_deriv ?_
        simp only [basisFun, id, Pi.pow_apply, Nat.add_sub_cancel]
        push_cast
        field_simp
        try ring
    | log r n =>
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hpow : ∀ m, (fun z : U => ((z : ℂ) - r) ^ m) ∈ Submodule.span ℂ (Set.range (basisFun U L)) := by
        intro m
        have : (fun z : U => ((z : ℂ) - r) ^ m) = ∑ k ∈ Finset.range (m + 1),
            (((-r.1) ^ (m - k) * (m.choose k : ℂ)) • basisFun U L (.pow k)) := by
          funext z
          rw [sub_eq_add_neg, add_pow, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [basisFun]; ring
        rw [this]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem _)
      refine ⟨fun z => (1 / ((n : ℂ) + 1)) * ((z - r) ^ (n + 1) * L r z) +
        (-1 / ((n : ℂ) + 1) ^ 2) * (z - r) ^ (n + 1),
        Submodule.add_mem _ (Submodule.smul_mem _ _ (mem (.log r (n + 1))))
          (Submodule.smul_mem _ _ (hpow (n + 1))), fun z => ?_⟩
      have hz := sub_ne r z.2
      have h0 := ((hasDerivAt_id (z : ℂ)).sub_const r.1).pow (n + 1)
      have h := ((h0.mul (logBranch_hasDerivAt hU (hL r) z.2)).const_mul (1 / ((n : ℂ) + 1))).add
        (h0.const_mul (-1 / ((n : ℂ) + 1) ^ 2))
      refine h.congr_deriv ?_
      simp only [basisFun, id, Pi.pow_apply, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

end span

section rat
variable {U : Set ℂ}

/-- span of the rational basis functions -/
def RS (U : Set ℂ) : Submodule ℂ (U → ℂ) :=
  Submodule.span ℂ ({g | ∃ n : ℕ, g = fun z : U => (z : ℂ) ^ n} ∪
    {g | ∃ (r : Co U) (n : ℕ), g = fun z : U => 1 / ((z : ℂ) - r) ^ (n + 1)})

theorem RS_le (L : Co U → ℂ → ℂ) : RS U ≤ Submodule.span ℂ (Set.range (basisFun U L)) := by
  refine Submodule.span_le.2 ?_
  rintro g (⟨n, rfl⟩ | ⟨r, n, rfl⟩)
  · exact Submodule.subset_span ⟨.pow n, rfl⟩
  · exact Submodule.subset_span ⟨.pole r n, rfl⟩

theorem RS_pow (n : ℕ) : (fun z : U => (z : ℂ) ^ n) ∈ RS U := Submodule.subset_span (Or.inl ⟨n, rfl⟩)
theorem RS_pole (r : Co U) (n : ℕ) : (fun z : U => 1 / ((z : ℂ) - r) ^ (n + 1)) ∈ RS U :=
  Submodule.subset_span (Or.inr ⟨r, n, rfl⟩)

theorem RS_pow_div (s : Co U) (n : ℕ) : (fun z : U => (z : ℂ) ^ n * (1 / (z - s.1))) ∈ RS U := by
  induction n with
  | zero => simpa using RS_pole s 0
  | succ n ih =>
    have := Submodule.add_mem _ (RS_pow (U := U) n) (Submodule.smul_mem _ s.1 ih)
    convert this using 1
    funext z
    have := sub_ne s z.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

theorem RS_pole_div (s r : Co U) (n : ℕ) :
    (fun z : U => 1 / ((z : ℂ) - r) ^ (n + 1) * (1 / (z - s.1))) ∈ RS U := by
  by_cases h : r = s
  · subst h
    convert RS_pole r (n + 1) using 1
    funext z
    have := sub_ne r z.2
    field_simp
    try ring
  · have hrs : r.1 - s.1 ≠ 0 := fun e => h (Subtype.ext (sub_eq_zero.1 e))
    induction n with
    | zero =>
      have := Submodule.smul_mem _ (1 / (r.1 - s.1)) (Submodule.sub_mem _ (RS_pole r 0) (RS_pole s 0))
      convert this using 1
      funext z
      have h1 := sub_ne r z.2
      have h2 := sub_ne s z.2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_add, pow_one]
      field_simp
      ring
    | succ n ih =>
      have := Submodule.smul_mem _ (1 / (r.1 - s.1)) (Submodule.sub_mem _ (RS_pole r (n + 1)) ih)
      convert this using 1
      funext z
      have h1 := sub_ne r z.2
      have h2 := sub_ne s z.2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

theorem RS_div (s : Co U) (g : U → ℂ) (hg : g ∈ RS U) : (fun z : U => g z * (1 / (z - s.1))) ∈ RS U := by
  induction hg using Submodule.span_induction with
  | zero => simp only [Pi.zero_apply, zero_mul]; exact Submodule.zero_mem (RS U)
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1
    funext z; simp only [Pi.add_apply]; ring
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩ | ⟨r, n, rfl⟩
    · exact RS_pow_div s n
    · exact RS_pole_div s r n

theorem RS_poly (P : ℂ[X]) : (fun z : U => P.eval (z : ℂ)) ∈ RS U := by
  have : (fun z : U => P.eval (z : ℂ)) = ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i • (fun z : U => (z : ℂ) ^ i) := by
    funext z
    rw [eval_eq_sum_range, Finset.sum_apply]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (RS_pow i)

theorem RS_rat (P Q : ℂ[X]) (hQ : ∀ z ∈ U, Q.eval z ≠ 0) (hU : U.Nonempty) :
    (fun z : U => P.eval (z : ℂ) / Q.eval (z : ℂ)) ∈ RS U := by
  have hQ0 : Q ≠ 0 := by rintro rfl; obtain ⟨z, hz⟩ := hU; exact hQ z hz (by simp)
  have key : ∀ m : Multiset ℂ, (∀ r ∈ m, r ∉ U) →
      (fun z : U => P.eval (z : ℂ) * ((m.map (fun r => 1 / ((z : ℂ) - r))).prod)) ∈ RS U := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simpa using RS_poly P
    | cons a m ih =>
      intro h
      have := RS_div ⟨a, h a (by simp)⟩ _ (ih fun r hr => h r (by simp [hr]))
      convert this using 1
      funext z
      simp only [Multiset.map_cons, Multiset.prod_cons]
      ring
  have := Submodule.smul_mem _ (1 / Q.leadingCoeff) (key Q.roots (by
    intro r hr hrU
    exact hQ r hrU ((mem_roots hQ0).1 hr)))
  convert this using 1
  funext z
  have h1 := (IsAlgClosed.splits Q).eval_eq_prod_roots (z : ℂ)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h1]
  simp only [one_div, Multiset.prod_map_inv]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- The class is contained in the span. -/
theorem class_sub_span (L : Co U → ℂ → ℂ) (hU : IsOpen U) (hpre : IsPreconnected U)
    (hL : ∀ r : Co U, IsLogBranch U r (L r)) (n : ℕ) :
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      (fun z : U => iteratedDeriv n f z) ∈ Submodule.span ℂ (Set.range (basisFun U L)) →
      (fun z : U => f z) ∈ Submodule.span ℂ (Set.range (basisFun U L)) := by
  induction n with
  | zero => intro f _ h; simpa using h
  | succ n ih =>
    intro f hf h
    rw [iteratedDeriv_succ'] at h
    have h1 := ih (deriv f) (hf.deriv hU) h
    obtain ⟨G, hG, hG'⟩ := exists_antideriv L hU hL _ h1
    obtain ⟨a, ha⟩ := hU.exists_eq_add_of_deriv_eq hpre hf
      (fun z hz => (hG' ⟨z, hz⟩).differentiableAt.differentiableWithinAt)
      (fun z hz => (hG' ⟨z, hz⟩).deriv.symm)
    have hc : (fun z : U => a) ∈ Submodule.span ℂ (Set.range (basisFun U L)) := by
      have := Submodule.smul_mem _ a (Submodule.subset_span (s := Set.range (basisFun U L)) ⟨.pow 0, rfl⟩)
      convert this using 1
      funext z; simp [basisFun]
    convert Submodule.add_mem _ hG hc using 1
    funext z
    exact ha z.2

end rat

section cls
variable {U : Set ℂ}

/-- the `n`-th derivative is rational on `U` -/
def ClN (U : Set ℂ) (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ P Q : ℂ[X], (∀ z ∈ U, Q.eval z ≠ 0) ∧ ∀ z ∈ U, iteratedDeriv n f z = P.eval z / Q.eval z

/-- the class, for functions on the plane -/
def Cl (U : Set ℂ) (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f U ∧ ∃ n, ClN U n f

theorem ClN_succ (hU : IsOpen U) {n : ℕ} {f : ℂ → ℂ} (h : ClN U n f) : ClN U (n + 1) f := by
  obtain ⟨P, Q, hQ, h⟩ := h
  refine ⟨derivative P * Q - P * derivative Q, Q ^ 2, fun z hz => by simpa using hQ z hz, fun z hz => ?_⟩
  rw [iteratedDeriv_succ]
  have h1 : iteratedDeriv n f =ᶠ[nhds z] fun z => P.eval z / Q.eval z := by
    filter_upwards [hU.mem_nhds hz] with y hy using h y hy
  rw [h1.deriv_eq, ((P.hasDerivAt z).fun_div (Q.hasDerivAt z) (hQ z hz)).deriv]
  simp

theorem ClN_le (hU : IsOpen U) {n m : ℕ} (hnm : n ≤ m) {f : ℂ → ℂ} (h : ClN U n f) : ClN U m f := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ClN_succ hU ih

theorem cda (hU : IsOpen U) {f : ℂ → ℂ} (h : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) (n : ℕ) :
    ContDiffAt ℂ n f z := (h.contDiffOn hU).contDiffAt (hU.mem_nhds hz)

theorem Cl_add (hU : IsOpen U) {f g : ℂ → ℂ} (hf : Cl U f) (hg : Cl U g) : Cl U (fun z => f z + g z) := by
  obtain ⟨df, n, hn⟩ := hf
  obtain ⟨dg, m, hm⟩ := hg
  refine ⟨df.add dg, max n m, ?_⟩
  obtain ⟨P, Q, hQ, h⟩ := ClN_le hU (le_max_left n m) hn
  obtain ⟨P', Q', hQ', h'⟩ := ClN_le hU (le_max_right n m) hm
  refine ⟨P * Q' + Q * P', Q * Q', fun z hz => by simpa using ⟨hQ z hz, hQ' z hz⟩, fun z hz => ?_⟩
  rw [iteratedDeriv_fun_add (cda hU df hz _) (cda hU dg hz _), h z hz, h' z hz,
    div_add_div _ _ (hQ z hz) (hQ' z hz)]
  simp

theorem Cl_smul {f : ℂ → ℂ} (a : ℂ) (hf : Cl U f) : Cl U (fun z => a * f z) := by
  obtain ⟨df, n, P, Q, hQ, h⟩ := hf
  refine ⟨df.const_mul a, n, C a * P, Q, hQ, fun z hz => ?_⟩
  rw [iteratedDeriv_const_mul_field, h z hz]
  simp [mul_div_assoc]

theorem Cl_congr (hU : IsOpen U) {f g : ℂ → ℂ} (hfg : EqOn f g U) (hf : Cl U f) : Cl U g := by
  obtain ⟨df, n, P, Q, hQ, h⟩ := hf
  refine ⟨df.congr fun z hz => (hfg hz).symm, n, P, Q, hQ, fun z hz => ?_⟩
  rw [← h z hz]
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hU.mem_nhds hz] with y hy using (hfg hy).symm

theorem Cl_rat (P Q : ℂ[X]) (hQ : ∀ z ∈ U, Q.eval z ≠ 0) : Cl U (fun z => P.eval z / Q.eval z) :=
  ⟨fun z hz => ((P.differentiable z).fun_div (Q.differentiable z) (hQ z hz)).differentiableWithinAt,
    0, P, Q, hQ, fun z _ => by simp⟩

theorem Cl_of_deriv (hU : IsOpen U) {f f' : ℂ → ℂ} (h : ∀ z ∈ U, HasDerivAt f (f' z) z) (hf : Cl U f') : Cl U f := by
  have h1 : Cl U (deriv f) := Cl_congr hU (fun z hz => (h z hz).deriv.symm) hf
  obtain ⟨_, n, P, Q, hQ, h2⟩ := h1
  refine ⟨fun z hz => (h z hz).differentiableAt.differentiableWithinAt, n + 1, P, Q, hQ, fun z hz => ?_⟩
  rw [iteratedDeriv_succ']
  exact h2 z hz

theorem Cl_log (hU : IsOpen U) (r : Co U) {l : ℂ → ℂ} (hl : IsLogBranch U r l) (n : ℕ) :
    Cl U (fun z => (z - r) ^ n * l z) := by
  induction n with
  | zero =>
    refine Cl_of_deriv hU (f' := fun z => (1 : ℂ[X]).eval z / (X - C r.1).eval z) (fun z hz => ?_)
      (Cl_rat _ _ fun z hz => by simpa using sub_ne r hz)
    simpa using logBranch_hasDerivAt hU hl hz
  | succ n ih =>
    have h1 : Cl U (fun z => ((X - C r.1) ^ n : ℂ[X]).eval z / (1 : ℂ[X]).eval z) :=
      Cl_rat _ _ fun z hz => by simp
    refine Cl_of_deriv hU (fun z hz => ?_) (Cl_add hU (Cl_smul ((n : ℂ) + 1) ih) h1)
    have h := (((hasDerivAt_id z).sub_const r.1).fun_pow (n + 1)).fun_mul (logBranch_hasDerivAt hU hl hz)
    refine h.congr_deriv ?_
    have hz' := sub_ne r hz
    simp only [id, Nat.add_sub_cancel, eval_pow, eval_sub, eval_X, eval_C, eval_one]
    push_cast
    field_simp
    try ring

theorem span_sub_class (L : Co U → ℂ → ℂ) (hU : IsOpen U)
    (hL : ∀ r : Co U, IsLogBranch U r (L r)) (g : U → ℂ)
    (hg : g ∈ Submodule.span ℂ (Set.range (basisFun U L))) : ∃ f : ℂ → ℂ, (∀ z : U, f z = g z) ∧ Cl U f := by
  induction hg using Submodule.span_induction with
  | zero =>
    refine ⟨_, fun z => ?_, Cl_rat 0 1 fun z _ => by simp⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨X, hX, hX'⟩ := hx
    obtain ⟨Y, hY, hY'⟩ := hy
    exact ⟨_, fun z => by simp [hX, hY], Cl_add hU hX' hY'⟩
  | smul a x _ hx =>
    obtain ⟨X, hX, hX'⟩ := hx
    exact ⟨_, fun z => by simp [hX], Cl_smul a hX'⟩
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    cases i with
    | pow n =>
      refine ⟨_, fun z => ?_, Cl_rat (X ^ n) 1 fun z _ => by simp⟩
      simp [basisFun]
    | pole r n =>
      refine ⟨_, fun z => ?_, Cl_rat 1 ((X - C r.1) ^ (n + 1)) fun z hz => by simpa using sub_ne r hz⟩
      simp [basisFun]
    | log r n => exact ⟨_, fun z => rfl, Cl_log hU r (hL r) n⟩

end cls

section indep
variable {U : Set ℂ}

/-- the plane without the finitely many points of `F` -/
def V (F : Finset (Co U)) : Set ℂ := ((fun r : Co U => r.1) '' (F : Set (Co U)))ᶜ

theorem V_ne {F : Finset (Co U)} {z : ℂ} (hz : z ∈ V F) {r : Co U} (hr : r ∈ F) : z - r.1 ≠ 0 := by
  intro h
  exact hz ⟨r, hr, (sub_eq_zero.1 h).symm⟩

theorem V_open (F : Finset (Co U)) : IsOpen (V F) := (F.finite_toSet.image _).isClosed.isOpen_compl

theorem sub_V (F : Finset (Co U)) : U ⊆ V F := by
  rintro z hz ⟨r, _, rfl⟩
  exact r.2 hz

theorem ext_V (hU : IsOpen U) (hne : U.Nonempty) (F : Finset (Co U)) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (V F))
    (h0 : ∀ z ∈ U, H z = 0) : ∀ z ∈ V F, H z = 0 := by
  obtain ⟨z0, hz0⟩ := hne
  have hc : IsPreconnected (V F) :=
    ((F.finite_toSet.image (fun r : Co U => r.1)).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have := (hH.analyticOnNhd (V_open F)).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (sub_V F hz0)
    (by filter_upwards [hU.mem_nhds hz0] with z hz using h0 z hz)
  exact fun z hz => this hz

theorem exists_radius (F : Finset (Co U)) (r0 : Co U) :
    ∃ ρ > 0, ∀ z ∈ closedBall r0.1 ρ, ∀ r ∈ F, r ≠ r0 → z - r.1 ≠ 0 := by
  classical
  have h : V (F.erase r0) ∈ nhds r0.1 := by
    refine (V_open _).mem_nhds ?_
    rintro ⟨r, hr, h⟩
    exact (Finset.mem_erase.1 hr).1 (Subtype.ext h)
  obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
  exact ⟨ρ, hρ, fun z hz r hr hne => V_ne (h hz) (Finset.mem_erase.2 ⟨hne, hr⟩)⟩

theorem residue (r0 : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (c : ℂ) {A A' B : ℂ → ℂ}
    (hA : ∀ z ∈ sphere r0 ρ, HasDerivAt A (A' z) z) (hA' : ContinuousOn A' (sphere r0 ρ))
    (hB : ∀ z ∈ closedBall r0 ρ, DifferentiableAt ℂ B z)
    (h : ∀ z ∈ sphere r0 ρ, c * (z - r0)⁻¹ + A' z + B z = 0) : c = 0 := by
  have iA : (∮ z in C(r0, ρ), A' z) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hρ.le fun z hz => (hA z hz).hasDerivWithinAt
  have iB : (∮ z in C(r0, ρ), B z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le countable_empty
      (fun z hz => (hB z hz).continuousAt.continuousWithinAt) fun z hz => hB z (ball_subset_closedBall hz.1)
  have cB : ContinuousOn B (sphere r0 ρ) :=
    fun z hz => (hB z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hs : ∀ z ∈ sphere r0 ρ, z - r0 ≠ 0 := by
    intro z hz h
    rw [sub_eq_zero] at h
    subst h
    simp at hz
    exact hρ.ne hz
  have cC : ContinuousOn (fun z => c * (z - r0)⁻¹) (sphere r0 ρ) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ hs)
  have i0 : (∮ z in C(r0, ρ), (c * (z - r0)⁻¹ + A' z + B z)) = 0 := by
    rw [circleIntegral.integral_congr (g := fun _ => (0 : ℂ)) hρ.le (fun z hz => h z hz)]
    simp [circleIntegral]
  have cCA : ContinuousOn (fun z => c * (z - r0)⁻¹ + A' z) (sphere r0 ρ) := cC.add hA'
  rw [circleIntegral.integral_add (cCA.circleIntegrable hρ.le) (cB.circleIntegrable hρ.le),
    circleIntegral.integral_add (cC.circleIntegrable hρ.le) (hA'.circleIntegrable hρ.le), iA, iB,
    circleIntegral.integral_const_mul, circleIntegral.integral_sub_center_inv _ hρ.ne'] at i0
  simpa [Real.pi_ne_zero, Complex.I_ne_zero] using i0

theorem sphere_V {F : Finset (Co U)} {r0 : Co U} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ z ∈ closedBall r0.1 ρ, ∀ r ∈ F, r ≠ r0 → z - r.1 ≠ 0) : ∀ z ∈ sphere r0.1 ρ, z ∈ V F := by
  rintro z hz ⟨r, hr, rfl⟩
  by_cases e : r = r0
  · subst e
    simp at hz
    exact hρ.ne hz
  · exact h _ (sphere_subset_closedBall hz) r hr e (sub_self _)

/-- simple poles against a derivative -/
theorem indep_simple (hU : IsOpen U) (hne : U.Nonempty) (F : Finset (Co U)) {R : ℂ → ℂ}
    (hR : DifferentiableOn ℂ R (V F)) (c : Co U → ℂ)
    (h : ∀ z ∈ U, deriv R z + ∑ r ∈ F, c r * (z - r.1)⁻¹ = 0) : ∀ r ∈ F, c r = 0 := by
  classical
  intro r0 hr0
  have h1 : ∀ z ∈ V F, deriv R z + ∑ r ∈ F, c r * (z - r.1)⁻¹ = 0 := by
    refine ext_V hU hne F ((hR.deriv (V_open F)).add ?_) h
    refine DifferentiableOn.fun_sum fun r hr => ?_
    exact ((differentiableOn_id.sub_const _).inv fun z hz => V_ne hz hr).const_mul _
  obtain ⟨ρ, hρ, hb⟩ := exists_radius F r0
  have hs := sphere_V hρ hb
  refine residue r0.1 hρ (c r0) (A := R) (A' := deriv R) (B := fun z => ∑ r ∈ F.erase r0, c r * (z - r.1)⁻¹)
    (fun z hz => (hR.differentiableAt ((V_open F).mem_nhds (hs z hz))).hasDerivAt)
    ((hR.deriv (V_open F)).continuousOn.mono hs) ?_ ?_
  · intro z hz
    refine DifferentiableAt.fun_sum fun r hr => ?_
    have := hb z hz r (Finset.mem_erase.1 hr).2 (Finset.mem_erase.1 hr).1
    have h3 : DifferentiableAt ℂ (fun z : ℂ => z - r.1) z := differentiableAt_id.sub_const _
    exact (h3.fun_inv this).const_mul _
  · intro z hz
    have := h1 z (hs z hz)
    rw [← Finset.add_sum_erase _ _ hr0] at this
    rw [← this]; ring

/-- independence of the logarithmic functions over the functions holomorphic off finitely many points -/
theorem indep_log (hU : IsOpen U) (hne : U.Nonempty) (F : Finset (Co U)) (L : Co U → ℂ → ℂ)
    (hL : ∀ r : Co U, IsLogBranch U r (L r)) (N : ℕ) : ∀ (d : Co U → ℕ → ℂ) (R : ℂ → ℂ),
    DifferentiableOn ℂ R (V F) →
    (∀ z ∈ U, R z + ∑ r ∈ F, ∑ n ∈ Finset.range N, d r n * ((z - r.1) ^ n * L r z) = 0) →
    ∀ r ∈ F, ∀ n < N, d r n = 0 := by
  induction N with
  | zero => intro d R _ _ r _ n hn; omega
  | succ N ih =>
    intro d R hR h
    have hd : ∀ z ∈ U, deriv R z + ∑ r ∈ F, ∑ n ∈ Finset.range (N + 1),
        d r n * ((n : ℂ) * (z - r.1) ^ (n - 1) * 1 * L r z + (z - r.1) ^ n * (1 / (z - r.1))) = 0 := by
      intro z hz
      have h1 : HasDerivAt (fun z => R z + ∑ r ∈ F, ∑ n ∈ Finset.range (N + 1), d r n * ((z - r.1) ^ n * L r z))
          (deriv R z + ∑ r ∈ F, ∑ n ∈ Finset.range (N + 1),
            d r n * ((n : ℂ) * (z - r.1) ^ (n - 1) * 1 * L r z + (z - r.1) ^ n * (1 / (z - r.1)))) z := by
        refine ((hR.differentiableAt ((V_open F).mem_nhds (sub_V F hz))).hasDerivAt).fun_add ?_
        refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun n _ => ?_
        exact ((((hasDerivAt_id z).sub_const r.1).fun_pow n).fun_mul
          (logBranch_hasDerivAt hU (hL r) hz)).const_mul _
      have h2 : HasDerivAt (fun z => R z + ∑ r ∈ F, ∑ n ∈ Finset.range (N + 1), d r n * ((z - r.1) ^ n * L r z))
          0 z := by
        refine (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds hz] with y hy using h y hy
      exact h1.unique h2
    have hs : ∀ r ∈ F, ∀ n < N, d r (n + 1) = 0 := by
      intro r hr n hn
      have := ih (fun r n => ((n : ℂ) + 1) * d r (n + 1))
        (fun z => deriv R z + ∑ r ∈ F, ∑ n ∈ Finset.range (N + 1), d r n * ((z - r.1) ^ n * (1 / (z - r.1)))) ?_ ?_ r hr n hn
      · have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simpa [hn'] using this
      · refine (hR.deriv (V_open F)).add (DifferentiableOn.fun_sum fun r hr => DifferentiableOn.fun_sum fun n _ => ?_)
        have h3 : DifferentiableOn ℂ (fun z : ℂ => z - r.1) (V F) := differentiableOn_id.sub_const _
        exact ((h3.pow n).mul ((differentiableOn_const 1).div h3 fun z hz => V_ne hz hr)).const_mul _
      · intro z hz
        rw [← hd z hz, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [mul_add, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        rw [Finset.sum_range_succ' (fun n => d r n * ((n : ℂ) * (z - r.1) ^ (n - 1) * 1 * L r z))]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast; ring
    have h0 := indep_simple hU hne F hR (fun r => d r 0) (by
      intro z hz
      rw [← hd z hz]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp
      · intro n hn
        rw [hs r hr n (Finset.mem_range.1 hn)]; ring)
    intro r hr n hn
    cases n with
    | zero => exact h0 r hr
    | succ n => exact hs r hr n (by omega)

/-- independence of the polar parts over the entire functions -/
theorem indep_pole (hU : IsOpen U) (hne : U.Nonempty) (F : Finset (Co U)) (N : ℕ) (b : Co U → ℕ → ℂ) {P : ℂ → ℂ}
    (hP : Differentiable ℂ P)
    (h : ∀ z ∈ U, P z + ∑ r ∈ F, ∑ n ∈ Finset.range N, b r n * (1 / (z - r.1) ^ (n + 1)) = 0) :
    ∀ r ∈ F, ∀ n < N, b r n = 0 := by
  classical
  intro r0 hr0 n0 hn0
  have hdt : ∀ r : Co U, ∀ n : ℕ, ∀ z : ℂ, z - r.1 ≠ 0 →
      DifferentiableAt ℂ (fun z => b r n * (1 / (z - r.1) ^ (n + 1))) z := by
    intro r n z hz
    have h3 : DifferentiableAt ℂ (fun z : ℂ => (z - r.1) ^ (n + 1)) z := (differentiableAt_id.sub_const _).fun_pow _
    exact ((differentiableAt_const (1 : ℂ)).fun_div h3 (pow_ne_zero _ hz)).const_mul _
  have h1 : ∀ z ∈ V F, P z + ∑ r ∈ F, ∑ n ∈ Finset.range N, b r n * (1 / (z - r.1) ^ (n + 1)) = 0 := by
    refine ext_V hU hne F (hP.differentiableOn.add ?_) h
    refine DifferentiableOn.fun_sum fun r hr => DifferentiableOn.fun_sum fun n _ => ?_
    exact fun z hz => (hdt r n z (V_ne hz hr)).differentiableWithinAt
  obtain ⟨ρ, hρ, hb⟩ := exists_radius F r0
  have hs := sphere_V hρ hb
  have hs0 : ∀ z ∈ sphere r0.1 ρ, z - r0.1 ≠ 0 := fun z hz => V_ne (hs z hz) hr0
  refine residue r0.1 hρ (b r0 n0)
    (A := fun z => ∑ n ∈ (Finset.range N).erase n0, b r0 n * ((z - r0.1) ^ ((n0 : ℤ) - n) / (((n0 : ℤ) - n : ℤ) : ℂ)))
    (A' := fun z => ∑ n ∈ (Finset.range N).erase n0, b r0 n * (z - r0.1) ^ ((n0 : ℤ) - n - 1))
    (B := fun z => (z - r0.1) ^ n0 * (P z + ∑ r ∈ F.erase r0, ∑ n ∈ Finset.range N, b r n * (1 / (z - r.1) ^ (n + 1))))
    ?_ ?_ ?_ ?_
  · intro z hz
    refine HasDerivAt.fun_sum fun n hn => ?_
    have hn' : (((n0 : ℤ) - n : ℤ) : ℂ) ≠ 0 := by
      have := (Finset.mem_erase.1 hn).1
      exact_mod_cast (by omega : (n0 : ℤ) - n ≠ 0)
    have h3 := (hasDerivAt_zpow ((n0 : ℤ) - n) (z - r0.1) (Or.inl (hs0 z hz))).comp z
      ((hasDerivAt_id z).sub_const r0.1)
    refine ((h3.div_const (((n0 : ℤ) - n : ℤ) : ℂ)).const_mul (b r0 n)).congr_deriv ?_
    field_simp
  · refine continuousOn_finsetSum _ fun n _ => continuousOn_const.mul ?_
    exact (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz => Or.inl (hs0 z hz)
  · intro z hz
    refine ((differentiableAt_id.sub_const _).fun_pow _).fun_mul (hP.differentiableAt.fun_add ?_)
    refine DifferentiableAt.fun_sum fun r hr => DifferentiableAt.fun_sum fun n _ => ?_
    exact hdt r n z (hb z hz r (Finset.mem_erase.1 hr).2 (Finset.mem_erase.1 hr).1)
  · intro z hz
    have h4 := h1 z (hs z hz)
    have hz0 := hs0 z hz
    rw [← Finset.add_sum_erase _ _ hr0, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hn0)] at h4
    have h5 : ∑ n ∈ (Finset.range N).erase n0, b r0 n * (z - r0.1) ^ ((n0 : ℤ) - n - 1) =
        (z - r0.1) ^ n0 * ∑ n ∈ (Finset.range N).erase n0, b r0 n * (1 / (z - r0.1) ^ (n + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show (n0 : ℤ) - n - 1 = (n0 : ℤ) - ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ hz0, zpow_natCast,
        zpow_natCast]
      ring
    have h6 : b r0 n0 * (z - r0.1)⁻¹ = (z - r0.1) ^ n0 * (b r0 n0 * (1 / (z - r0.1) ^ (n0 + 1))) := by
      field_simp
      try ring
    rw [h5, h6]
    linear_combination (z - r0.1) ^ n0 * h4

theorem indep_pow (hU : IsOpen U) (hne : U.Nonempty) (N : ℕ) (a : ℕ → ℂ)
    (h : ∀ z ∈ U, ∑ n ∈ Finset.range N, a n * z ^ n = 0) : ∀ n < N, a n = 0 := by
  intro n hn
  obtain ⟨z0, hz0⟩ := hne
  have h1 : (∑ n ∈ Finset.range N, C (a n) * X ^ n : ℂ[X]) = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((infinite_of_mem_nhds z0 (hU.mem_nhds hz0)).mono fun z hz => ?_)
    have := h z hz
    simpa [IsRoot, eval_finsetSum] using this
  have h2 := congrArg (fun p => p.coeff n) h1
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, hn] using h2

/-- the labels as a disjoint sum -/
def eqv (U : Set ℂ) : ℕ ⊕ ((Co U × ℕ) ⊕ (Co U × ℕ)) ≃ Index U where
  toFun
    | .inl n => .pow n
    | .inr (.inl p) => .pole p.1 p.2
    | .inr (.inr p) => .log p.1 p.2
  invFun
    | .pow n => .inl n
    | .pole r n => .inr (.inl (r, n))
    | .log r n => .inr (.inr (r, n))
  left_inv := by rintro (n | p | p) <;> rfl
  right_inv := by rintro (n | ⟨r, n⟩ | ⟨r, n⟩) <;> rfl

theorem indep (hU : IsOpen U) (hne : U.Nonempty) (L : Co U → ℂ → ℂ)
    (hL : ∀ r : Co U, IsLogBranch U r (L r)) : LinearIndependent ℂ (basisFun U L) := by
  classical
  rw [← linearIndependent_equiv (eqv U), linearIndependent_iff'']
  intro s g hg hsum
  obtain ⟨F, N, hFN⟩ : ∃ (F : Finset (Co U)) (N : ℕ),
      s ⊆ (Finset.range N).disjSum ((F ×ˢ Finset.range N).disjSum (F ×ˢ Finset.range N)) := by
    let rOf : ℕ ⊕ ((Co U × ℕ) ⊕ (Co U × ℕ)) → Finset (Co U) :=
      Sum.elim (fun _ => ∅) (Sum.elim (fun p => {p.1}) (fun p => {p.1}))
    let nOf : ℕ ⊕ ((Co U × ℕ) ⊕ (Co U × ℕ)) → ℕ := Sum.elim id (Sum.elim Prod.snd Prod.snd)
    obtain ⟨N, hN⟩ := (s.image nOf).exists_nat_subset_range
    have hN' : ∀ i ∈ s, nOf i < N := fun i hi => Finset.mem_range.1 (hN (Finset.mem_image_of_mem _ hi))
    refine ⟨s.biUnion rOf, N, fun i hi => ?_⟩
    have h1 := hN' i hi
    rcases i with n | ⟨r, n⟩ | ⟨r, n⟩
    · simpa [nOf] using h1
    · simp only [Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨⟨_, hi, by simp [rOf]⟩, h1⟩
    · simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨⟨_, hi, by simp [rOf]⟩, h1⟩
  rw [Finset.sum_subset hFN (fun i _ hi => by rw [hg i hi, zero_smul])] at hsum
  have key : ∀ z ∈ U, (∑ n ∈ Finset.range N, g (.inl n) * z ^ n +
      ∑ r ∈ F, ∑ n ∈ Finset.range N, g (.inr (.inl (r, n))) * (1 / (z - r.1) ^ (n + 1))) +
      ∑ r ∈ F, ∑ n ∈ Finset.range N, g (.inr (.inr (r, n))) * ((z - r.1) ^ n * L r z) = 0 := by
    intro z hz
    have := congrFun hsum ⟨z, hz⟩
    rw [Finset.sum_disjSum, Finset.sum_disjSum, Finset.sum_product, Finset.sum_product] at this
    simpa [Finset.sum_apply, eqv, basisFun, add_assoc] using this
  have hP : Differentiable ℂ (fun z : ℂ => ∑ n ∈ Finset.range N, g (.inl n) * z ^ n) := by fun_prop
  have k1 := indep_log hU hne F L hL N (fun r n => g (.inr (.inr (r, n)))) _ (by
    refine hP.differentiableOn.add (DifferentiableOn.fun_sum fun r hr => DifferentiableOn.fun_sum fun n _ => ?_)
    have h3 : DifferentiableOn ℂ (fun z : ℂ => z - r.1) (V F) := differentiableOn_id.sub_const _
    exact ((differentiableOn_const 1).div (h3.pow (n + 1)) fun z hz => pow_ne_zero _ (V_ne hz hr)).const_mul _) key
  have key2 : ∀ z ∈ U, ∑ n ∈ Finset.range N, g (.inl n) * z ^ n +
      ∑ r ∈ F, ∑ n ∈ Finset.range N, g (.inr (.inl (r, n))) * (1 / (z - r.1) ^ (n + 1)) = 0 := by
    intro z hz
    rw [← key z hz, left_eq_add]
    refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun n hn => ?_
    rw [k1 r hr n (Finset.mem_range.1 hn), zero_mul]
  have k2 := indep_pole hU hne F N (fun r n => g (.inr (.inl (r, n)))) hP key2
  have k3 := indep_pow hU hne N (fun n => g (.inl n)) (by
    intro z hz
    rw [← key2 z hz, left_eq_add]
    refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun n hn => ?_
    rw [k2 r hr n (Finset.mem_range.1 hn), zero_mul])
  intro i
  by_cases hi : i ∈ s
  · have := hFN hi
    rcases i with n | ⟨r, n⟩ | ⟨r, n⟩
    · exact k3 n (by simpa using this)
    · have h7 : r ∈ F ∧ n < N := by simpa using this
      exact k2 r h7.1 n h7.2
    · have h7 : r ∈ F ∧ n < N := by simpa using this
      exact k1 r h7.1 n h7.2
  · exact hg i hi

end indep

theorem final (U : Set ℂ) (hU : IsOpen U) (hsc : IsSimplyConnected U) :
    (∀ r : Co U, ∃ l : ℂ → ℂ, IsLogBranch U r l) ∧
    ∀ L : Co U → ℂ → ℂ, (∀ r : Co U, IsLogBranch U r (L r)) →
      LinearIndependent ℂ (basisFun U L) ∧
      ∀ g : U → ℂ, IsIteratedAntiderivative U g ↔
        g ∈ Submodule.span ℂ (Set.range (basisFun U L)) := by
  refine ⟨exists_logBranch hU hsc, fun L hL => ⟨indep hU hsc.nonempty L hL, fun g => ⟨?_, fun hg => ?_⟩⟩⟩
  · rintro ⟨f, hfg, hf, n, P, Q, hQ, h⟩
    have h1 := class_sub_span L hU hsc.isPathConnected.isConnected.isPreconnected hL n f hf (by
      have := RS_le L (RS_rat P Q hQ hsc.nonempty)
      convert this using 1
      funext z
      exact h z z.2)
    convert h1 using 1
    funext z
    exact (hfg z).symm
  · obtain ⟨f, hf, h1, n, P, Q, hQ, h2⟩ := span_sub_class L hU hL g hg
    exact ⟨f, hf, h1, n, P, Q, hQ, h2⟩

end OMA.Pf_mo_268468_c2

theorem OMA.solution : type_of% @OMA.S_mo_268468_c2.main :=
  fun U hU hsc => OMA.Pf_mo_268468_c2.final U hU hsc
