import OMAStatements.S_mo_360350_c2
import Mathlib

/-!
Proof of the corrected edition of mo-360350, Serre's splitting theorem (see the statement file for the
question and the credits). The parts are rank and minors over a field, evaluation at a prime, the
simultaneous choice at finitely many primes, the step from `k + 1` to `k` vectors, and the module.
-/

open Module Submodule

namespace OMA.Aux360350c2

/-! ### Rank and minors over a field -/

lemma le_finrank_iff_minor {K ι : Type*} [Field K] [Finite ι] {N : ℕ} (w : ι → Fin N → K) (r : ℕ) :
    r ≤ finrank K (span K (Set.range w)) ↔
      ∃ (σ : Fin r → ι) (ρ : Fin r → Fin N),
        (Matrix.of fun a b => w (σ b) (ρ a)).det ≠ 0 := by
  have key : ∀ {κ : Type} {n : Type _} [Finite κ] [Fintype n] (u : κ → n → K),
      r ≤ finrank K (span K (Set.range u)) →
        ∃ σ : Fin r → κ, LinearIndependent K (u ∘ σ) := by
    intro κ n _ _ u h
    obtain ⟨s, a, ha, hs, hli⟩ := exists_linearIndependent' K u
    have : Finite s := Finite.of_injective a ha
    have := Fintype.ofFinite s
    rw [← hs, finrank_span_eq_card hli] at h
    obtain ⟨e⟩ : Nonempty (Fin r ↪ s) := by
      rw [Function.Embedding.nonempty_iff_card_le]; simpa using h
    exact ⟨a ∘ e, hli.comp e e.injective⟩
  constructor
  · intro h
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    have hr : Set.range (w ∘ e.symm) = Set.range w := e.symm.surjective.range_comp w
    rw [← hr] at h
    obtain ⟨σ, hσ⟩ := key (w ∘ e.symm) h
    set M : Matrix (Fin r) (Fin N) K := Matrix.of fun b j => w (e.symm (σ b)) j with hM
    have h1 : M.rank = r := by
      rw [Matrix.rank_eq_finrank_span_row]
      have : LinearIndependent K M.row := hσ
      rw [finrank_span_eq_card this]; simp
    rw [Matrix.rank_eq_finrank_span_cols] at h1
    obtain ⟨ρ, hρ⟩ := key M.col h1.ge
    refine ⟨e.symm ∘ σ, ρ, ?_⟩
    have h2 : LinearIndependent K
        (Matrix.of fun a b => w (e.symm (σ b)) (ρ a) : Matrix (Fin r) (Fin r) K).row := hρ
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h2
    exact h2.ne_zero
  · rintro ⟨σ, ρ, h⟩
    have h2 := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    rw [← Matrix.linearIndependent_cols_iff_isUnit] at h2
    have h3 : LinearIndependent K (w ∘ σ) :=
      LinearIndependent.of_comp (LinearMap.funLeft K K ρ) h2
    calc r = finrank K (span K (Set.range (w ∘ σ))) := by rw [finrank_span_eq_card h3]; simp
      _ ≤ _ := Submodule.finrank_mono (span_mono (Set.range_comp_subset_range σ w))

/-! ### Evaluation at a prime -/

variable {A : Type*} [CommRing A] {N : ℕ}

/-- Reduction of a vector at the prime `p`. -/
noncomputable def ev (p : PrimeSpectrum A) :
    (Fin N → A) →ₗ[A] (Fin N → p.asIdeal.ResidueField) :=
  (Algebra.linearMap A p.asIdeal.ResidueField).compLeft (Fin N)

lemma ev_apply (p : PrimeSpectrum A) (x : Fin N → A) (j : Fin N) :
    ev p x j = algebraMap A p.asIdeal.ResidueField (x j) := rfl

/-- The dimension of the span of a family of vectors at the prime `p`. -/
noncomputable def dl {ι : Type*} (p : PrimeSpectrum A) (v : ι → Fin N → A) : ℕ :=
  finrank p.asIdeal.ResidueField
    (span p.asIdeal.ResidueField (Set.range fun i => ev p (v i)))

/-- The ideal of `r`-minors. -/
def J {ι : Type*} (v : ι → Fin N → A) (r : ℕ) : Ideal A :=
  Ideal.span {x | ∃ (σ : Fin r → ι) (ρ : Fin r → Fin N),
    x = (Matrix.of fun a b => v (σ b) (ρ a)).det}

lemma J_le_iff {ι : Type*} [Finite ι] (v : ι → Fin N → A) (r : ℕ) (p : PrimeSpectrum A) :
    J v r ≤ p.asIdeal ↔ dl p v < r := by
  rw [← not_le, dl, le_finrank_iff_minor, J, Ideal.span_le]
  have h : ∀ (σ : Fin r → ι) (ρ : Fin r → Fin N),
      (Matrix.of fun a b => ev p (v (σ b)) (ρ a)).det =
        algebraMap A p.asIdeal.ResidueField (Matrix.of fun a b => v (σ b) (ρ a)).det := by
    intro σ ρ
    rw [RingHom.map_det]; rfl
  simp only [h]
  constructor
  · rintro H ⟨σ, ρ, hn⟩
    exact hn (Ideal.algebraMap_residueField_eq_zero.2 (H ⟨σ, ρ, rfl⟩))
  · rintro H x ⟨σ, ρ, rfl⟩
    by_contra hx
    exact H ⟨σ, ρ, fun h0 => hx (Ideal.algebraMap_residueField_eq_zero.1 h0)⟩

/-! ### Simultaneous choice at finitely many primes -/

lemma choice {k : ℕ} (c : ∀ p : PrimeSpectrum A, Fin (k + 1) → p.asIdeal.ResidueField)
    (S : Finset (PrimeSpectrum A)) (hc : ∀ p ∈ S, c p ≠ 0) :
    ∃ a : Fin k → A, ∀ p ∈ S,
      ∑ i, c p i.castSucc * algebraMap A p.asIdeal.ResidueField (a i) ≠ c p (Fin.last k) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨0, by simp⟩
    obtain ⟨p, hp⟩ := S.exists_minimal hS
    obtain ⟨a, ha⟩ := ih (S.erase p) (Finset.erase_ssubset hp.1)
      fun q hq => hc q (Finset.mem_of_mem_erase hq)
    by_cases hpa : ∑ i, c p i.castSucc * algebraMap A p.asIdeal.ResidueField (a i) =
        c p (Fin.last k)
    swap
    · refine ⟨a, fun q hq => ?_⟩
      by_cases hqp : q = p
      · subst hqp; exact hpa
      · exact ha q (Finset.mem_erase.2 ⟨hqp, hq⟩)
    obtain ⟨i, hi⟩ : ∃ i : Fin k, c p i.castSucc ≠ 0 := by
      by_contra! h
      refine hc p hp.1 (funext fun j => ?_)
      refine Fin.lastCases ?_ h j
      rw [← hpa]; simp [h]
    obtain ⟨r, hr, hrp⟩ : ∃ r, r ∈ (S.erase p).inf PrimeSpectrum.asIdeal ∧ r ∉ p.asIdeal := by
      by_contra! h
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' p.isPrime).1 h
      have h1 := Finset.mem_erase.1 hq
      exact h1.1 (le_antisymm hqp (hp.2 h1.2 hqp))
    have hsum : ∀ q : PrimeSpectrum A,
        ∑ j : Fin k, c q j.castSucc *
            algebraMap A q.asIdeal.ResidueField ((a + Pi.single i r : Fin k → A) j) =
        ∑ j, c q j.castSucc * algebraMap A q.asIdeal.ResidueField (a j) +
          c q i.castSucc * algebraMap A q.asIdeal.ResidueField r := by
      intro q
      simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    refine ⟨a + Pi.single i r, fun q hq => ?_⟩
    rw [hsum]
    by_cases hqp : q = p
    · subst hqp
      rw [hpa]
      intro h
      have := add_eq_left.1 h
      exact mul_ne_zero hi (fun h0 => hrp (Ideal.algebraMap_residueField_eq_zero.1 h0)) this
    · have hq' := Finset.mem_erase.2 ⟨hqp, hq⟩
      have : algebraMap A q.asIdeal.ResidueField r = 0 :=
        Ideal.algebraMap_residueField_eq_zero.2 ((Finset.inf_le hq' : _ ≤ q.asIdeal) hr)
      rw [this, mul_zero, add_zero]
      exact ha q hq'

/-! ### One step: from `k + 1` vectors to `k` vectors -/

/-- Add multiples of the last vector to the other ones. -/
def red {k : ℕ} (v : Fin (k + 1) → Fin N → A) (a : Fin k → A) : Fin k → Fin N → A :=
  fun i => v i.castSucc + a i • v (Fin.last k)

lemma ev_red {k : ℕ} (p : PrimeSpectrum A) (v : Fin (k + 1) → Fin N → A) (a : Fin k → A)
    (i : Fin k) : ev p (red v a i) = ev p (v i.castSucc) +
      algebraMap A p.asIdeal.ResidueField (a i) • ev p (v (Fin.last k)) := by
  simp [red, map_add, algebraMap_smul]

lemma span_le_red {k : ℕ} (p : PrimeSpectrum A) (v : Fin (k + 1) → Fin N → A) (a : Fin k → A) :
    span p.asIdeal.ResidueField (Set.range fun i => ev p (v i)) ≤
      span p.asIdeal.ResidueField (Set.range fun i => ev p (red v a i)) ⊔
        span p.asIdeal.ResidueField {ev p (v (Fin.last k))} := by
  rw [span_le]
  rintro _ ⟨i, rfl⟩
  have hw := mem_span_singleton_self (R := p.asIdeal.ResidueField) (ev p (v (Fin.last k)))
  refine Fin.lastCases (mem_sup_right hw) (fun i => ?_) i
  have h := ev_red p v a i
  have h' : ev p (v i.castSucc) = ev p (red v a i) -
      algebraMap A p.asIdeal.ResidueField (a i) • ev p (v (Fin.last k)) := by rw [h]; abel
  change ev p (v i.castSucc) ∈ _
  rw [h']
  exact sub_mem (mem_sup_left (subset_span ⟨i, rfl⟩)) (mem_sup_right (smul_mem _ _ hw))

lemma dl_le_red {k : ℕ} (p : PrimeSpectrum A) (v : Fin (k + 1) → Fin N → A) (a : Fin k → A) :
    dl p v ≤ dl p (red v a) + 1 := by
  refine (finrank_mono (span_le_red p v a)).trans ((finrank_add_le_finrank_add_finrank _ _).trans ?_)
  exact Nat.add_le_add_left (by
    simpa using finrank_span_le_card (R := p.asIdeal.ResidueField) {ev p (v (Fin.last k))}) _

lemma dl_le_red' {k : ℕ} (p : PrimeSpectrum A) (v : Fin (k + 1) → Fin N → A) (a : Fin k → A)
    (c : Fin (k + 1) → p.asIdeal.ResidueField) (hc : ∑ i, c i • ev p (v i) = 0)
    (ha : ∑ i, c i.castSucc * algebraMap A p.asIdeal.ResidueField (a i) ≠ c (Fin.last k)) :
    dl p v ≤ dl p (red v a) := by
  refine finrank_mono ((span_le_red p v a).trans (sup_le le_rfl ?_))
  rw [span_singleton_le_iff_mem]
  have h1 : ∑ i : Fin k, c i.castSucc • ev p (red v a i) =
      (∑ i, c i.castSucc * algebraMap A p.asIdeal.ResidueField (a i) - c (Fin.last k)) •
        ev p (v (Fin.last k)) := by
    rw [Fin.sum_univ_castSucc] at hc
    simp only [ev_red, smul_add, Finset.sum_add_distrib, sub_smul, Finset.sum_smul, smul_smul]
    rw [eq_neg_of_add_eq_zero_left hc]; abel
  refine (Submodule.smul_mem_iff _ (sub_ne_zero.2 ha)).1 ?_
  rw [← h1]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

lemma step [IsNoetherianRing A] (d : PrimeSpectrum A → ℕ) (hd : ∀ p q, p < q → d q < d p) {k : ℕ}
    (v : Fin (k + 1) → Fin N → A) (H : ∀ p, min (k + 1) (d p + 1) ≤ dl p v) :
    ∃ a : Fin k → A, ∀ p, min k (d p + 1) ≤ dl p (red v a) := by
  classical
  set C : Set (PrimeSpectrum A) := {p | d p + 1 ≤ k ∧ dl p v = d p + 1}
  have hfin : C.Finite := by
    have h1 : (⋃ e ∈ Finset.range (k + 1), (J v (e + 1)).minimalPrimes).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _)
        fun e _ => Ideal.finite_minimalPrimes_of_isNoetherianRing A _
    refine Set.Finite.of_finite_image (f := PrimeSpectrum.asIdeal) (h1.subset ?_)
      (fun p _ q _ h => PrimeSpectrum.ext h)
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    simp only [Set.mem_iUnion]
    refine ⟨d p + 1, Finset.mem_range.2 (by omega), ⟨p.isPrime, (J_le_iff _ _ _).2 (by omega)⟩, ?_⟩
    rintro q ⟨hq, hJ⟩ hqp
    by_contra hne
    have h3 := (J_le_iff v _ ⟨q, hq⟩).1 hJ
    have h4 := hd ⟨q, hq⟩ p (lt_of_le_not_ge hqp hne)
    have h5 := H ⟨q, hq⟩
    omega
  have hex : ∀ p : PrimeSpectrum A, ∃ c : Fin (k + 1) → p.asIdeal.ResidueField,
      p ∈ C → c ≠ 0 ∧ ∑ i, c i • ev p (v i) = 0 := by
    intro p
    by_cases hp : p ∈ C
    swap
    · exact ⟨0, fun h => (hp h).elim⟩
    have : ¬ LinearIndependent p.asIdeal.ResidueField fun i => ev p (v i) := by
      intro hli
      have h1 := finrank_span_eq_card hli
      have h2 : dl p v = k + 1 := by rw [dl, h1, Fintype.card_fin]
      have := hp.1; have := hp.2; omega
    obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 this
    exact ⟨c, fun _ => ⟨fun h => hi (by simp [h]), hc⟩⟩
  choose c hc using hex
  obtain ⟨a, ha⟩ := choice c hfin.toFinset fun p hp => (hc p (hfin.mem_toFinset.1 hp)).1
  refine ⟨a, fun p => ?_⟩
  have h1 := H p
  have h2 := dl_le_red p v a
  by_cases hp : p ∈ C
  · have := dl_le_red' p v a (c p) (hc p hp).2 (ha p (hfin.mem_toFinset.2 hp))
    omega
  · have : ¬ (d p + 1 ≤ k ∧ dl p v = d p + 1) := hp
    omega

/-- From a family that satisfies the rank condition to one vector that vanishes at no prime. -/
lemma exists_vector [IsNoetherianRing A] (d : PrimeSpectrum A → ℕ) (hd : ∀ p q, p < q → d q < d p) :
    ∀ {k : ℕ} (v : Fin (k + 1) → Fin N → A), (∀ p, min (k + 1) (d p + 1) ≤ dl p v) →
      ∃ x ∈ span A (Set.range v), ∀ p, ev p x ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro v H
    refine ⟨v 0, subset_span ⟨0, rfl⟩, fun p h0 => ?_⟩
    have h1 := H p
    have h2 : dl p v = 0 := by
      have : (Set.range fun i => ev p (v i)) = {0} := by
        ext y; simp [Fin.exists_fin_one, h0, eq_comm]
      rw [dl, this]; simp
    omega
  | succ k ih =>
    intro v H
    obtain ⟨a, ha⟩ := step d hd v H
    obtain ⟨x, hx, hx'⟩ := ih _ ha
    refine ⟨x, span_le.2 ?_ hx, hx'⟩
    rintro _ ⟨i, rfl⟩
    exact add_mem (subset_span ⟨_, rfl⟩) (smul_mem _ _ (subset_span ⟨_, rfl⟩))

/-! ### The module -/

lemma start {P : Type*} [AddCommGroup P] [Module A P] [Module.Finite A P] [Projective A P]
    (f : P →ₗ[A] Fin N → A)
    (s : (Fin N → A) →ₗ[A] P) (hs : s ∘ₗ f = LinearMap.id) {ι : Type*} (g : ι → P)
    (hg : span A (Set.range g) = ⊤) (p : PrimeSpectrum A) :
    dl p (fun i => f (g i)) = rankAtStalk (R := A) P p := by
  let K := p.asIdeal.ResidueField
  let F : TensorProduct A K P →ₗ[K] (Fin N → K) :=
    (TensorProduct.piScalarRight A K K (Fin N)).toLinearMap ∘ₗ f.baseChange K
  have hF : Function.Injective F := by
    refine (TensorProduct.piScalarRight A K K (Fin N)).injective.comp ?_
    refine Function.LeftInverse.injective (g := s.baseChange K) fun x => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs]; simp
  have hF1 : ∀ x : P, F ((1 : K) ⊗ₜ[A] x) = ev p (f x) := by
    intro x; ext j
    simp [F, ev_apply, Algebra.smul_def, K]
  rw [rankAtStalk_eq (R := A) (M := P), dl]
  have h1 : span K (Set.range fun i => (1 : K) ⊗ₜ[A] g i) = ⊤ := by
    have := Submodule.baseChange_span (R := A) (A := K) (Set.range g)
    rw [hg, Submodule.baseChange_top, ← Set.range_comp] at this
    exact this.symm
  have h2 : (Set.range fun i => ev p (f (g i))) = F '' (Set.range fun i => (1 : K) ⊗ₜ[A] g i) := by
    rw [← Set.range_comp]; congr 1; ext1 i; exact (hF1 _).symm
  rw [h2, span_image, h1, Submodule.map_top]
  exact LinearMap.finrank_range_of_inj hF

theorem serre (A : Type*) [CommRing A] [IsNoetherianRing A] (P : Type*) [AddCommGroup P]
    [Module A P] [Module.Finite A P] [Projective A P] (n : ℕ) (hn : ringKrullDim A = n)
    (hP : ∀ p : PrimeSpectrum A, n < rankAtStalk (R := A) P p) :
    ∃ (i : A →ₗ[A] P) (r : P →ₗ[A] A), Function.Injective i ∧ r ∘ₗ i = LinearMap.id := by
  have hle : ∀ p : PrimeSpectrum A, Order.coheight p ≤ n := fun p => by
    have := Order.coheight_le_krullDim p
    rw [show Order.krullDim (PrimeSpectrum A) = n from hn] at this
    exact_mod_cast this
  let d : PrimeSpectrum A → ℕ := fun p => (Order.coheight p).toNat
  have hdc : ∀ p, (d p : ℕ∞) = Order.coheight p := fun p =>
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (hle p))
  have hdn : ∀ p, d p ≤ n := fun p => by
    have := hle p; rw [← hdc] at this; exact_mod_cast this
  have hd : ∀ p q, p < q → d q < d p := fun p q h => by
    have := Order.coheight_add_one_le h
    rw [← hdc, ← hdc] at this; exact_mod_cast this
  obtain ⟨N, s, f, -, -, hsf⟩ := Finite.exists_comp_eq_id_of_projective A P
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := P)
  let g' : Fin (m + 1) → P := Fin.cons 0 g
  have hg' : span A (Set.range g') = ⊤ := by
    rw [Fin.range_cons, eq_top_iff, ← hg]; exact span_mono (Set.subset_insert _ _)
  obtain ⟨x, hx, hx'⟩ := exists_vector d hd (fun i => f (g' i)) fun p => by
    rw [start f s hsf g' hg' p]
    have := hdn p; have := hP p; omega
  obtain ⟨y, rfl⟩ : ∃ y, f y = x := by
    have : span A (Set.range fun i => f (g' i)) ≤ LinearMap.range f :=
      span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
    exact this hx
  have htop : Ideal.span (Set.range (f y)) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    refine hx' ⟨M, hM.isPrime⟩ (funext fun j => ?_)
    exact Ideal.algebraMap_residueField_eq_zero.2 (hle (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨t, ht⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
  let r : P →ₗ[A] A := (∑ j, t j • LinearMap.proj j) ∘ₗ f
  have hr : r y = 1 := by simpa [r] using ht
  refine ⟨LinearMap.toSpanSingleton A P y, r, fun a b h => ?_, ?_⟩
  · simpa [hr] using congrArg r h
  · ext; simp [hr]

end OMA.Aux360350c2

theorem OMA.solution : type_of% @OMA.S_mo_360350_c2.main := by
  intro A _ _ P _ _ _ _ n hn hP
  exact OMA.Aux360350c2.serre A P n hn hP
