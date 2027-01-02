import OMAStatements.S_mo_402020_c2
import Mathlib

open Module OMA.S_mo_402020_c2

namespace ChainLim

private lemma mm {R : Type} [Ring R] {N : ℕ → Type} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    {g : ∀ i j, i ≤ j → N i →ₗ[R] N j} [DirectedSystem N (fun i j h => g i j h)]
    {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (x : N i) : g j k h' (g i j h x) = g i k (h.trans h') x :=
  DirectedSystem.map_map (f := fun i j h => g i j h) h h' x

private lemma ms {R : Type} [Ring R] {N : ℕ → Type} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    {g : ∀ i j, i ≤ j → N i →ₗ[R] N j} [DirectedSystem N (fun i j h => g i j h)]
    {i : ℕ} (x : N i) : g i i le_rfl x = x :=
  DirectedSystem.map_self (f := fun i j h => g i j h) x

section
variable {R : Type} [Ring R] {N : ℕ → Type} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    {g : ∀ i j, i ≤ j → N i →ₗ[R] N j} [DirectedSystem N (fun i j h => g i j h)]
    {A : Type} [AddCommGroup A] [Module R A]

/-- two maps out of a finitely generated module that agree in the limit agree at a later stage -/
private lemma later [Module.Finite R A] {i : ℕ} (a b : A →ₗ[R] N i)
    (h : Module.DirectLimit.of R ℕ N g i ∘ₗ a = Module.DirectLimit.of R ℕ N g i ∘ₗ b) :
    ∃ j, ∃ h : i ≤ j, g i j h ∘ₗ a = g i j h ∘ₗ b := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := A)
  have p (x : A) : ∃ j, ∃ h : i ≤ j, g i j h (a x) = g i j h (b x) :=
    Module.DirectLimit.exists_eq_of_of_eq (LinearMap.congr_fun h x)
  choose j hj e using p
  refine ⟨max i (S.sup j), le_max_left _ _, LinearMap.ext_on hS ?_⟩
  intro x hx
  have hle : j x ≤ max i (S.sup j) := (Finset.le_sup hx).trans (le_max_right _ _)
  have := congrArg (g (j x) _ hle) (e x)
  rwa [mm (g := g), mm (g := g)] at this

/-- a map from a finitely presented module to the limit factors through a stage -/
private lemma factor [Module.FinitePresentation R A] (h : A →ₗ[R] Module.DirectLimit N g) :
    ∃ i, ∃ a : A →ₗ[R] N i, Module.DirectLimit.of R ℕ N g i ∘ₗ a = h := by
  obtain ⟨n, m, p, q, hp, hq⟩ := Module.FinitePresentation.exists_fin' R A
  have c (k : Fin n) : ∃ i, ∃ y : N i, Module.DirectLimit.of R ℕ N g i y = h (p (Pi.single k 1)) :=
    Module.DirectLimit.exists_of _
  choose i y hy using c
  let I := Finset.univ.sup i
  have hI (k : Fin n) : i k ≤ I := Finset.le_sup (Finset.mem_univ k)
  let ψ : (Fin n → R) →ₗ[R] N I := (Pi.basisFun R (Fin n)).constr ℕ (fun k => g _ _ (hI k) (y k))
  have hψ : Module.DirectLimit.of R ℕ N g I ∘ₗ ψ = h ∘ₗ p := by
    apply (Pi.basisFun R (Fin n)).ext
    intro k
    rw [LinearMap.comp_apply, Basis.constr_basis, Module.DirectLimit.of_f, hy, Pi.basisFun_apply]
    rfl
  obtain ⟨j, hj, e⟩ := later (g := g) (ψ ∘ₗ q) 0 (by
    rw [← LinearMap.comp_assoc, hψ, LinearMap.comp_assoc, hq.linearMap_comp_eq_zero]
    simp)
  have hk : LinearMap.ker p ≤ LinearMap.ker (g I j hj ∘ₗ ψ) := by
    intro x hx
    obtain ⟨z, rfl⟩ := (hq x).mp hx
    simpa using LinearMap.congr_fun e z
  refine ⟨j, (LinearMap.ker p).liftQ _ hk ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap, ?_⟩
  ext x
  obtain ⟨z, rfl⟩ := hp x
  have : (p.quotKerEquivOfSurjective hp).symm (p z) = (LinearMap.ker p).mkQ z := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.mkQ_apply,
    Submodule.liftQ_apply, Module.DirectLimit.of_f]
  exact LinearMap.congr_fun hψ z

end

section
variable {R : Type} [Ring R] {M N : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    {f : ∀ i j, i ≤ j → M i →ₗ[R] M j} {g : ∀ i j, i ≤ j → N i →ₗ[R] N j}

private lemma limMap_of (a : Pair R M N f g) (n : ℕ) (x : M n) :
    limMap a (Module.DirectLimit.of R ℕ M f n x) = Module.DirectLimit.of R ℕ N g (a.σ n) (a.φ n x) := by
  simp [limMap]

private lemma wd (a b : Pair R M N f g) (h : Equiv a b) : limMap a = limMap b := by
  apply Module.DirectLimit.hom_ext
  intro n
  ext x
  obtain ⟨m, h1, h2, e⟩ := h n
  have e' := congrArg (Module.DirectLimit.of R ℕ N g m) (LinearMap.congr_fun e x)
  simpa only [LinearMap.comp_apply, limMap_of, Module.DirectLimit.of_f] using e'

variable [DirectedSystem M (fun i j h => f i j h)] [DirectedSystem N (fun i j h => g i j h)]

private lemma faithful (hM : ∀ n, Module.Finite R (M n)) (a b : Pair R M N f g)
    (h : limMap a = limMap b) : Equiv a b := by
  intro n
  have := hM n
  obtain ⟨j, hj, e⟩ := later (g := g) (g _ _ (le_max_left (a.σ n) (b.σ n)) ∘ₗ a.φ n)
    (g _ _ (le_max_right (a.σ n) (b.σ n)) ∘ₗ b.φ n) (by
      ext x
      have := LinearMap.congr_fun h (Module.DirectLimit.of R ℕ M f n x)
      simpa only [LinearMap.comp_apply, limMap_of, Module.DirectLimit.of_f] using this)
  refine ⟨j, (le_max_left _ _).trans hj, (le_max_right _ _).trans hj, ?_⟩
  ext x
  have := LinearMap.congr_fun e x
  simpa only [LinearMap.comp_apply, mm (g := g)] using this

private lemma full (hM : ∀ n, Module.FinitePresentation R (M n))
    (h : Module.DirectLimit M f →ₗ[R] Module.DirectLimit N g) : ∃ a : Pair R M N f g, limMap a = h := by
  let T (n : ℕ) := {p : Σ i, (M n →ₗ[R] N i) //
    Module.DirectLimit.of R ℕ N g p.1 ∘ₗ p.2 = h ∘ₗ Module.DirectLimit.of R ℕ M f n}
  have start : Nonempty (T 0) := by
    have := hM 0
    obtain ⟨i, a, e⟩ := factor (h ∘ₗ Module.DirectLimit.of R ℕ M f 0)
    exact ⟨⟨⟨i, a⟩, e⟩⟩
  have next (n : ℕ) (t : T n) : ∃ t' : T (n + 1), ∃ hl : t.1.1 ≤ t'.1.1,
      t'.1.2 ∘ₗ f n (n + 1) n.le_succ = g _ _ hl ∘ₗ t.1.2 := by
    have := hM n
    have := hM (n + 1)
    obtain ⟨⟨i, a⟩, ha⟩ := t
    obtain ⟨k, b, hb⟩ := factor (h ∘ₗ Module.DirectLimit.of R ℕ M f (n + 1))
    obtain ⟨j, hj, e⟩ := later (g := g) (g _ _ (le_max_right i k) ∘ₗ b ∘ₗ f n (n + 1) n.le_succ)
      (g _ _ (le_max_left i k) ∘ₗ a) (by
        ext x
        have h1 := LinearMap.congr_fun ha x
        have h2 := LinearMap.congr_fun hb (f n (n + 1) n.le_succ x)
        simp only [LinearMap.comp_apply, Module.DirectLimit.of_f] at h1 h2 ⊢
        rw [h1, h2])
    refine ⟨⟨⟨j, g _ _ ((le_max_right i k).trans hj) ∘ₗ b⟩, ?_⟩, (le_max_left i k).trans hj, ?_⟩
    · ext x
      have h2 := LinearMap.congr_fun hb x
      simpa only [LinearMap.comp_apply, Module.DirectLimit.of_f] using h2
    · ext x
      have := LinearMap.congr_fun e x
      simpa only [LinearMap.comp_apply, mm (g := g)] using this
  choose s hl hs using next
  let t (n : ℕ) : T n := Nat.rec start.some s n
  have mono : Monotone fun n => (t n).1.1 := monotone_nat_of_le_succ fun n => hl n (t n)
  refine ⟨⟨fun n => (t n).1.1, mono, fun n => (t n).1.2, ?_⟩, ?_⟩
  · intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base =>
      ext x
      simp only [LinearMap.comp_apply]
      rw [ms (g := f), ms (g := g)]
    | succ m hm ih =>
      ext x
      have h1 := LinearMap.congr_fun ih x
      have h2 := LinearMap.congr_fun (hs m (t m)) (f n m hm x)
      simp only [LinearMap.comp_apply] at h1 h2 ⊢
      rw [mm (g := f), h1,
        mm (g := g)] at h2
      exact h2
  · apply Module.DirectLimit.hom_ext
    intro n
    ext x
    rw [LinearMap.comp_apply, limMap_of]
    exact LinearMap.congr_fun (t n).2 x

end

/-- the span of the first `n` basis vectors -/
private abbrev U (n : ℕ) : Submodule ℚ (ℕ →₀ ℚ) := Finsupp.supported ℚ ℚ {k | k < n}

private lemma U_le {i j : ℕ} (h : i ≤ j) : U i ≤ U j :=
  Finsupp.supported_mono fun _ hk => lt_of_lt_of_le hk h

end ChainLim

open ChainLim in
theorem OMA.solution : type_of% @OMA.S_mo_402020_c2.main := by
  refine ⟨fun R _ M N _ _ _ _ f g _ _ => ⟨wd, faithful, full⟩, ?_⟩
  have d1 : DirectedSystem (fun _ : ℕ => ℕ →₀ ℚ)
      (fun i j h => (fun _ _ _ => LinearMap.id : ∀ i j : ℕ, i ≤ j → (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)) i j h) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  have d2 : DirectedSystem (fun n : ℕ => (ℕ →₀ ℚ) ⧸ U n)
      (fun i j h => (fun i j h => Submodule.factor (U_le h) :
        ∀ i j : ℕ, i ≤ j → ((ℕ →₀ ℚ) ⧸ U i) →ₗ[ℚ] ((ℕ →₀ ℚ) ⧸ U j)) i j h) := by
    refine ⟨fun i x => ?_, fun i j k _ _ x => ?_⟩ <;>
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      rfl
  refine ⟨_, _, _, _, _, _, _, _, d1, d2,
    ⟨id, monotone_id, fun n => (U n).mkQ, fun n m h => rfl⟩,
    ⟨id, monotone_id, fun n => 0, fun n m h => by simp⟩, ?_, ?_⟩
  · apply Module.DirectLimit.hom_ext
    intro n
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, limMap_of, limMap_of]
    let m := max n (x.support.sup id + 1)
    have hx : (U m).mkQ x = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Finsupp.mem_supported]
      intro k hk
      have : k ≤ x.support.sup id := Finset.le_sup (f := id) hk
      exact lt_of_lt_of_le (Nat.lt_succ_of_le this) (le_max_right _ _)
    rw [LinearMap.zero_apply, map_zero]
    refine (Module.DirectLimit.of_f (hij := le_max_left n (x.support.sup id + 1))).symm.trans ?_
    change Module.DirectLimit.of ℚ ℕ (fun n => (ℕ →₀ ℚ) ⧸ U n)
      (fun i j h => Submodule.factor (U_le h)) m ((U m).mkQ x) = 0
    rw [hx, map_zero]
  · intro h
    obtain ⟨m, h1, h2, e⟩ := h 0
    have := LinearMap.congr_fun e (Finsupp.single m 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero] at this
    change (U m).mkQ (Finsupp.single m 1) = 0 at this
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Finsupp.mem_supported] at this
    have hm : m ∈ (Finsupp.single m (1 : ℚ)).support := by simp
    exact lt_irrefl m (this hm)
