import OMAStatements.S_mo_401288_c2
open LieAlgebra Module
namespace OMA.S_mo_401288_c2
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {h e f : L}

private lemma nilE (t : IsSl2Triple h e f) : IsNilpotent (ad ℂ L e) := by
  letI : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
  let E := ad ℂ L e
  let H := ad ℂ L h
  let D := ad ℂ (Module.End ℂ L) H
  have he : H * E - E * H = (2 : ℂ) • E := by
    change ⁅ad ℂ L h, ad ℂ L e⁆ = _
    rw [← LieHom.map_lie, t.lie_h_e_smul ℂ, map_smul]
  have hp (n : ℕ) : D (E ^ n) = (2 * (n : ℂ)) • E ^ n := by
    change H * E ^ n - E ^ n * H = _
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, mul_add, mul_one, add_smul, ← smul_mul_assoc,
        ← ih, ← mul_smul_comm, ← he]
      noncomm_ring
  by_contra hn
  have hsub : Set.range (fun n : ℕ => 2 * (n : ℂ)) ⊆ {μ | D.HasEigenvalue μ} := by
    rintro _ ⟨n, rfl⟩
    apply Module.End.hasEigenvalue_iff.mpr
    intro hz
    have hv := Module.End.mem_eigenspace_iff.mpr (hp n)
    rw [hz, Submodule.mem_bot] at hv
    exact hn ⟨n, hv⟩
  apply Set.infinite_range_of_injective _ (D.finite_hasEigenvalue.subset hsub)
  intro i j hij
  simpa using hij

private lemma reach_iff (t : IsSl2Triple h e f) (S : Set L) :
    Reaches h e f S ↔ Submodule.span ℂ ((known h e f).mkQ '' S) = ⊤ := by
  rw [← Submodule.map_span, Submodule.map_mkQ_eq_top]
  let E := ad ℂ L e
  let U := Submodule.span ℂ ({e, f, h} : Set L)
  have uW (W : Submodule ℂ L) (hh : h ∈ W) (he : e ∈ W) (hf : f ∈ W) : U ≤ W :=
    Submodule.span_le.mpr (by simp [Set.insert_subset_iff, he, hf, hh])
  have hU : U ≤ known h e f ⊔ Submodule.span ℂ S := le_sup_left.trans le_sup_left
  have hE : LinearMap.range E ≤ known h e f ⊔ Submodule.span ℂ S :=
    le_sup_right.trans le_sup_left
  constructor
  · intro r
    exact r _ (hU (Submodule.subset_span (by simp)))
      (hU (Submodule.subset_span (by simp))) (hU (Submodule.subset_span (by simp)))
      (fun x hx => Submodule.mem_sup_right (Submodule.subset_span hx))
      (fun x _ => hE ⟨x, rfl⟩)
  intro hs W hh he hf hS hclosed
  have hw : W ⊔ LinearMap.range E = ⊤ := by
    apply top_unique
    rw [← hs]
    exact sup_le (sup_le ((uW W hh he hf).trans le_sup_left) le_sup_right)
      ((Submodule.span_le.mpr hS).trans le_sup_left)
  have keep (n : ℕ) (x : L) (hx : x ∈ W) : (E ^ n) x ∈ W := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ']; exact hclosed _ ih
  have step (n : ℕ) (hn : ∀ x : L, (E ^ (n+1)) x ∈ W) (x : L) : (E ^ n) x ∈ W := by
    obtain ⟨w, hw', _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ W ⊔ LinearMap.range E by rw [hw]; trivial)
    rw [map_add]
    exact W.add_mem (keep n w hw') (by simpa only [pow_succ, Module.End.mul_apply] using hn y)
  obtain ⟨n, hn⟩ := nilE t
  have down (k : ℕ) (hk : ∀ x : L, (E ^ k) x ∈ W) : W = ⊤ := by
    induction k with
    | zero => exact top_unique fun x _ => by simpa using hk x
    | succ k ih => exact ih (step k hk)
  exact down n (by intro x; change E ^ n = 0 at hn; simp [hn])

omit [FiniteDimensional ℂ L] in
private lemma det (S : Set L) (r : Reaches h e f S) : Determines h e f S := by
  intro V _ _
  letI : LieRing (Module.End ℂ V) := LieRing.ofAssociativeRing
  intro ρ σ hh he hf hs
  have hw := r (ρ.toLinearMap.eqLocus σ.toLinearMap) hh he hf (fun x hx => hs hx)
    (by
      intro x hx
      change ρ x = σ x at hx
      change ρ ⁅e, x⁆ = σ ⁅e, x⁆
      rw [LieHom.map_lie, LieHom.map_lie, he, hx])
  apply LieHom.ext
  intro x
  change x ∈ ρ.toLinearMap.eqLocus σ.toLinearMap
  rw [hw]
  trivial

private lemma leastNum (t : IsSl2Triple h e f) :
    IsLeast {n : ℕ | ∃ s : Fin n → L, Reaches h e f (Set.range s)}
      (finrank ℂ (L ⧸ known h e f)) := by
  let K := known h e f
  let b := Module.finBasis ℂ (L ⧸ K)
  constructor
  · choose s hs using fun i => K.mkQ_surjective (b i)
    refine ⟨s, (reach_iff t _).mpr ?_⟩
    have heq : K.mkQ ∘ s = ⇑b := funext hs
    rw [← Set.range_comp, heq, b.span_eq]
  · rintro n ⟨s, hs⟩
    have H := (reach_iff t _).mp hs
    rw [← Set.range_comp] at H
    have hb := finrank_range_le_card (R := ℂ) (K.mkQ ∘ s)
    change finrank ℂ (Submodule.span ℂ (Set.range (K.mkQ ∘ s))) ≤ _ at hb
    rw [H, finrank_top, Fintype.card_fin] at hb
    exact hb

private lemma commuteAll (d : Determines h e f ∅) (P : Module.End ℂ L)
    (ch : ∀ y, P ⁅h, y⁆ = ⁅h, P y⁆)
    (ce : ∀ y, P ⁅e, y⁆ = ⁅e, P y⁆)
    (cf : ∀ y, P ⁅f, y⁆ = ⁅f, P y⁆) (x y : L) :
    P ⁅x, y⁆ = ⁅x, P y⁆ := by
  letI : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
  obtain ⟨μ, hμ⟩ := P.finite_hasEigenvalue.exists_notMem
  have hi : Function.Injective ⇑(P - μ • (1 : Module.End ℂ L)) := by
    rw [← LinearMap.ker_eq_bot, ← Module.End.eigenspace_def]
    exact not_ne_iff.mp (fun hn => hμ (Module.End.hasEigenvalue_iff.mpr hn))
  let A := LinearEquiv.ofInjectiveEndo _ hi
  let σ := A.lieConj.toLieHom.comp (ad ℂ L)
  have iffC (z : L) : σ z = ad ℂ L z ↔ ∀ w, P ⁅z, w⁆ = ⁅z, P w⁆ := by
    have aux (w : L) : σ z (A w) = A ⁅z, w⁆ := by
      change A.conj (ad ℂ L z) (A w) = _
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, ad_apply]
    have form (w : L) : A w = P w - μ • w := rfl
    constructor
    · intro hz w
      have eq := aux w
      rw [hz, ad_apply, form, form, lie_sub, lie_smul] at eq
      exact (sub_left_inj.mp eq).symm
    · intro hc
      apply LinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := A.surjective v
      rw [aux, ad_apply, form, form, lie_sub, lie_smul, hc]
  have eq := d L σ (ad ℂ L) ((iffC h).mpr ch) ((iffC e).mpr ce) ((iffC f).mpr cf)
    (by simp)
  exact (iffC x).mp (by rw [eq]) y

private lemma necessary [LieAlgebra.IsSimple ℂ L] (t : IsSl2Triple h e f)
    (d : Determines h e f ∅) : Submodule.span ℂ ({e, f, h} : Set L) = ⊤ := by
  let B := killingForm ℂ L
  let P : Module.End ℂ L := (B h).smulRight h +
    (2 : ℂ) • ((B f).smulRight e + (B e).smulRight f)
  have form (x : L) : P x = B h x • h + (2 : ℂ) • (B f x • e + B e x • f) := rfl
  have inv (a b c : L) : B a ⁅b, c⁆ = B ⁅a, b⁆ c :=
    (LieModule.traceForm_apply_lie_apply ℂ L L a b c).symm
  have he := t.lie_h_e_smul ℂ
  have hf := t.lie_lie_smul_f ℂ
  have ef := t.lie_e_f
  have eh : ⁅e, h⁆ = -((2 : ℂ) • e) := by rw [← lie_skew, he]
  have fh : ⁅f, h⁆ = (2 : ℂ) • f := by rw [← lie_skew, hf, neg_neg]
  have fe : ⁅f, e⁆ = -h := by rw [← lie_skew, ef]
  have comm : ∀ x y : L, P ⁅x, y⁆ = ⁅x, P y⁆ := by
    apply commuteAll d P <;> intro y <;>
      simp only [form, inv, lie_add, lie_smul, he, hf, ef, eh, fh, fe, lie_self,
        map_neg, map_smul, map_zero, LinearMap.zero_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_zero, zero_smul] <;> module
  let I : LieIdeal ℂ L := {
    toSubmodule := LinearMap.range P
    lie_mem := by
      rintro x _ ⟨y, rfl⟩
      exact ⟨⁅x, y⁆, comm x y⟩ }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hI | hI
  · exfalso
    apply t.h_ne_zero
    apply (IsKilling.killingForm_nondegenerate ℂ L).1
    intro y
    have hz : P y = 0 := by
      have hm : P y ∈ I := ⟨y, rfl⟩
      rwa [hI, LieSubmodule.mem_bot] at hm
    have aux : (4 : ℂ) • (B h y • h) = (4 : ℂ) • P y - ⁅h, ⁅h, P y⁆⁆ := by
      simp only [form, lie_add, lie_smul, he, hf, lie_self, lie_neg, lie_zero, smul_zero]
      module
    rw [hz, smul_zero, lie_zero, lie_zero, sub_zero] at aux
    exact (smul_eq_zero.mp ((smul_eq_zero.mp aux).resolve_left (by norm_num))).resolve_right
      t.h_ne_zero
  · apply top_unique
    intro x _
    have hx : x ∈ I := hI.symm ▸ LieSubmodule.mem_top x
    obtain ⟨y, rfl⟩ := (show x ∈ LinearMap.range P from hx)
    rw [form]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))

end OMA.S_mo_401288_c2

open OMA.S_mo_401288_c2

theorem OMA.solution : type_of% @OMA.S_mo_401288_c2.main := by
  intro L _ _ _ _ h e f t
  refine ⟨⟨necessary t, ?_⟩, reach_iff t, det, leastNum t, ?_⟩
  · intro hs
    apply det
    intro W hh he hf _ _
    apply top_unique
    rw [← hs]
    exact Submodule.span_le.mpr (by simp [Set.insert_subset_iff, he, hf, hh])
  · have a := (known h e f).finrank_quotient_add_finrank
    have b := (ad ℂ L e).finrank_range_add_finrank_ker
    have c := Submodule.finrank_mono
      (show LinearMap.range (ad ℂ L e) ≤ known h e f from le_sup_right)
    omega
