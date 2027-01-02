import OMAStatements.S_arxiv_2305_08580
import Mathlib

-- Reduction arxiv-2305.08580.R1 of Modules with finitely generated cohomology, and singularities of C*BG
-- Credit: @MonMothma1ABY

/-!
Benson and Greenlees, Conjecture 1.2. Both inputs are about countable sets.

For a fixed degree, a finite-dimensional space containing a representative
of each cohomology class expresses finite dimensionality of cohomology.
We use this description with the given inhomogeneous differential.

The proof passes from eventual bounds to bounds in every positive degree
by detecting any countable sequence of classes inside one small submodule.
A second such submodule then carries the entire positive cohomology.
Basis coefficients descend to a countable field. Extending scalars preserves
the acyclic objects, exact sequences, retracts and cup expressions.

Over the countable field we embed into an acyclic module with the same fixed
vectors, then remove the fixed vectors of the quotient at finite cost.
Shifting to the first nonzero degree reduces generation to a question about
a module bearing a nonprincipal one-cocycle.

The coinduced calculation and countable closure use ideas and code from the
public notes of @SirMacke and @kumagi on this problem, as indicated below.
-/

namespace OMA.R_arxiv_2305_08580_R1

open CategoryTheory OMA.S_arxiv_2305_08580 inhomogeneousCochains
universe u w

-- The finiteness input is the countable case of the criterion in
-- Benson and Carlson, arXiv 2308.09579, Lemma 2.1(2), with positive truncation.
/-- Eventual dimension bounds imply finite generation over a countable field. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F H : Type) [Field F] [Countable F] [CharP F p] [Group H] [Finite H]
    (N : Rep.{0} F H) [Countable N],
    (∃ m : ℕ, ∀ n ≥ m, ∃ V : Submodule F (Cochain N (n+1)), Module.Finite F V ∧
      ∀ c : Cochain N (n+1), IsCocycle N (n+1) c → ∃ b, c - d N n b ∈ V) →
    HasFiniteCohomologyGenerators N

/-- The remaining generation problem concerns only countable, infinite-dimensional
modules without fixed vectors and with a nonzero first cohomology class. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F H : Type) [Field F] [Countable F] [CharP F p] [Group H] [Finite H]
    (N : Rep.{0} F H) [Countable N],
    ¬ Module.Finite F N → (∀ x : N, (∀ g, N.ρ g x = x) → x = 0) →
    (∃ c : Cochain N 1, IsCocycle N 1 c ∧ ¬ IsCoboundary N 1 c) →
    HasFiniteCohomologyGenerators N → InGeneratedStableThickClass N

variable {k G : Type u} [Field k] [Group G]

/- The split linear map and countable closure construction are adapted from
   @kumagi's public notes 3434261-3434265 for this question. -/
lemma split_linear {X Y : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (f : X →ₗ[k] Y) :
    ∃ t : Y →ₗ[k] X, ∀ x, f (t (f x)) = f x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t,ht⟩ := s.exists_extend
  refine ⟨t,fun x => ?_⟩
  have h : f.rangeRestrict.comp (t.comp f.range.subtype) = LinearMap.id := ht.symm ▸ hs
  exact congrArg Subtype.val (DFunLike.congr_fun h (f.rangeRestrict x))

lemma stable_span {X : Type w} [AddCommGroup X] [Module k X]
    {I J : Type*} [Countable I] [Countable J] (v : I → X) (F : J → X →ₗ[k] X) :
    ∃ S : Set X, S.Countable ∧ (∀ i, v i ∈ Submodule.span k S) ∧
      ∀ j, ∀ x ∈ Submodule.span k S, F j x ∈ Submodule.span k S := by
  let orbit (z : List J × I) := z.1.foldr (fun j x => F j x) (v z.2)
  let S := Set.range orbit
  refine ⟨S, Set.countable_range _, fun i => Submodule.subset_span ⟨([],i),rfl⟩, ?_⟩
  intro j x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨l,i⟩,rfl⟩ := hy
    exact Submodule.subset_span ⟨(j :: l,i),rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul a _ _ b => rw [map_smul]; exact Submodule.smul_mem _ a b

variable [Finite G] (M : Rep.{w} k G)

/- Evaluating at each basis coordinate in a translated function module
   lets us use the usual complex identity at arbitrary module size. -/
omit [Finite G] in
lemma dd (n : ℕ) (c : Cochain M n) : d M (n+1) (d M n c) = 0 := by
  let ρ : Representation k G (G → k) :=
    { toFun := fun g => LinearMap.funLeft k k (fun x => x*g)
      map_one' := by ext f i; simp [LinearMap.funLeft_apply]
      map_mul' := fun g h => by ext f i; simp [LinearMap.funLeft_apply,mul_assoc] }
  let A := Rep.of ρ
  funext x
  let b := Module.Basis.ofVectorSpace k M
  apply b.repr.injective
  ext i
  let l := b.coord i
  change l (d M (n+1) (d M n c) x) = l (0 : M)
  let j : M →ₗ[k] (G → k) := LinearMap.pi (fun t => l.comp (M.ρ t))
  have comm (g : G) (v : M) : j (M.ρ g v) = A.ρ g (j v) := by
    funext t
    change l (M.ρ t (M.ρ g v)) = l (M.ρ (t*g) v)
    rw [map_mul,Module.End.mul_apply]
  have push (m) (b : Cochain M m) :
      (fun x => j (d M m b x)) = d A m (fun y => j (b y)) := by
    funext t
    change j ((d M m).hom b t) = (d A m).hom _ t
    simp only [d_hom_apply,map_add,map_sum,map_smul,comm]
  have z : (fun y => j (d M (n+1) (d M n c) y)) = (0 : Cochain A (n+2)) := by
    rw [push,push]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (groupCohomology.inhomogeneousCochains.d_comp_d n A)) (fun y => j (c y))
  have hh : l (M.ρ 1 (d M (n+1) (d M n c) x)) = 0 := congrFun (congrFun z x) 1
  simpa using hh

section
variable {M} {A B : Rep.{w} k G}
omit [Finite G] in
lemma pushD (f : A ⟶ B) (n : ℕ) (b : Cochain A n) :
    f.hom.toLinearMap.compLeft _ (d A n b) = d B n (f.hom.toLinearMap.compLeft _ b) := by
  funext x
  change f.hom ((d A n).hom b x) = (d B n).hom _ x
  simp only [d_hom_apply, map_add, map_sum, map_smul, Rep.hom_comm_apply]
  rfl

omit [Finite G] in
lemma closed_push (f : A ⟶ B) {n} {x : Cochain A n} (hx : IsCocycle A n x) :
    IsCocycle B n (f.hom.toLinearMap.compLeft _ x) := by
  unfold IsCocycle
  rw [← pushD,show d A n x = 0 from hx, map_zero]
end

/- Maximize a subrepresentation D without adding fixed vectors. A second
   maximality argument gives a subrepresentation K disjoint from D.
   A map fixing D and killing K then has image D. -/
section
variable (E : Rep.{w} k G)
omit [Finite G]
lemma max_avoid (p : E → Prop) (U : Submodule k E) (su : ∀ g, U ≤ U.comap (E.ρ g))
    (hp : ∀ x ∈ U, p x) :
    ∃ D : Submodule k E, U ≤ D ∧ (∀ g, D ≤ D.comap (E.ρ g)) ∧ (∀ x ∈ D, p x) ∧
    ∀ T : Submodule k E, D ≤ T → (∀ g, T ≤ T.comap (E.ρ g)) → (∀ x ∈ T, p x) → T ≤ D := by
  let A := {T : Submodule k E | (∀ g, T ≤ T.comap (E.ρ g)) ∧ ∀ x ∈ T, p x}
  have hc : ∀ c ⊆ A, IsChain (· ≤ ·) c → ∀ T ∈ c, ∃ D ∈ A, ∀ V ∈ c, V ≤ D := by
    intro c ac ch T hT
    have : Nonempty c := ⟨⟨T,hT⟩⟩
    have hd : Directed (· ≤ ·) (fun x : c => x.val) := by
      intro a b
      obtain ⟨v,hv,ha,hb⟩ := ch.directedOn a.val a.property b.val b.property
      exact ⟨⟨v,hv⟩,ha,hb⟩
    let D := ⨆ x : c, x.val
    have le (V) (hv : V ∈ c) : V ≤ D := le_iSup (fun x : c => x.val) ⟨V,hv⟩
    refine ⟨D,⟨?_,?_⟩,le⟩
    · intro g x hx
      obtain ⟨v,hv⟩ := (Submodule.mem_iSup_of_directed _ hd).mp hx
      exact le _ v.property ((ac v.property).1 g hv)
    · intro x hx
      obtain ⟨v,hv⟩ := (Submodule.mem_iSup_of_directed _ hd).mp hx
      exact (ac v.property).2 x hv
  obtain ⟨D,ud,⟨sd,pd⟩,mx⟩ := zorn_le_nonempty₀ A hc U ⟨su,hp⟩
  exact ⟨D,ud,sd,pd,fun _ le st pt => mx ⟨st,pt⟩ le⟩

lemma essential_projection (U : Submodule k E) (su : ∀ g, U ≤ U.comap (E.ρ g))
    (ext : ∀ (D K : Submodule k E), (∀ g, D ≤ D.comap (E.ρ g)) →
      (∀ g, K ≤ K.comap (E.ρ g)) → (∀ x ∈ K, x ∈ D → x = 0) →
      ∃ r : E ⟶ E, (∀ x ∈ D, r.hom x = x) ∧ ∀ x ∈ K, r.hom x = 0) :
    ∃ (D : Submodule k E) (_ : ∀ g, D ≤ D.comap (E.ρ g)), U ≤ D ∧
      (∀ x ∈ D, (∀ g, E.ρ g x = x) → x ∈ U) ∧
      ∃ r : E ⟶ E, (∀ x ∈ D, r.hom x = x) ∧ ∀ x, r.hom x ∈ D := by
  obtain ⟨D,ud,sd,pd,md⟩ := max_avoid E (fun x => (∀ g, E.ρ g x = x) → x ∈ U)
    U su (fun x hx _ => hx)
  obtain ⟨K,_,sk,pk,mk⟩ := max_avoid E (fun x => x ∈ D → x = 0)
    ⊥ (fun _ => bot_le) (fun x hx _ => hx)
  obtain ⟨r,rd,rk⟩ := ext D K sd sk pk
  refine ⟨D,sd,ud,pd,r,rd,?_⟩
  suffices r.hom.toLinearMap.range ≤ D from fun x => this ⟨x,rfl⟩
  apply md
  · exact fun x hx => ⟨x,rd x hx⟩
  · rintro g x ⟨y,rfl⟩
    exact ⟨E.ρ g y,Rep.hom_comm_apply r g y⟩
  · rintro _ ⟨x,rfl⟩ h
    change ∀ g, E.ρ g (r.hom x) = r.hom x at h
    apply pd _ _ h
    by_contra bad
    let T := (Submodule.span k {r.hom x}).comap r.hom.toLinearMap
    have tk : T ≤ K := by
      apply mk
      · intro y hy
        change r.hom y ∈ Submodule.span k {r.hom x}
        rw [rk y hy]
        exact Submodule.zero_mem _
      · intro g y hy
        obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
          (show r.hom y ∈ Submodule.span k {r.hom x} from hy)
        change r.hom (E.ρ g y) ∈ Submodule.span k {r.hom x}
        rw [Rep.hom_comm_apply,← ha,map_smul,h]
        exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
      · intro y hy yd
        obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
          (show r.hom y ∈ Submodule.span k {r.hom x} from hy)
        rw [rd y yd] at ha
        by_cases z : a = 0
        · simpa [z] using ha.symm
        apply False.elim
        apply bad
        have hm := D.smul_mem a⁻¹ yd
        rwa [← ha,inv_smul_smul₀ z] at hm
    have z := rk x (tk (Submodule.subset_span (Set.mem_singleton _)))
    exact bad (z.symm ▸ D.zero_mem)
end

omit [Finite G] in
lemma coind_ext {m : ℕ} (e : G ≃ Fin m) (P : Rep.{w} k G)
    (ρ : Representation k G (Fin m → P))
    (hρ : ∀ g f i, ρ g f i = f (e (e.symm i * g))) :
    let E := Rep.of ρ
    ∀ (D K : Submodule k E), (∀ g, D ≤ D.comap (E.ρ g)) →
      (∀ g, K ≤ K.comap (E.ρ g)) → (∀ x ∈ K, x ∈ D → x = 0) →
      ∃ r : E ⟶ E, (∀ x ∈ D, r.hom x = x) ∧ ∀ x ∈ K, r.hom x = 0 := by
  intro E D K sd sk pk
  let j := K.mkQ.comp D.subtype
  have hj : j.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact Subtype.ext (pk _ ((Submodule.Quotient.mk_eq_zero K).mp hx) x.property)
  obtain ⟨t,ht⟩ := j.exists_leftInverse_of_injective hj
  let f : E →ₗ[k] P := (LinearMap.proj (e 1)).comp (D.subtype.comp (t.comp K.mkQ))
  have fd (x : E) (hx : x ∈ D) : f x = x (e 1) := by
    have h : t (K.mkQ x) = ⟨x,hx⟩ := DFunLike.congr_fun ht ⟨x,hx⟩
    simp only [f,LinearMap.comp_apply,h]
    rfl
  have fk (x : E) (hx : x ∈ K) : f x = 0 := by
    simp [f,show K.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero K).mpr hx]
    rfl
  let r : E ⟶ E := Rep.ofHom
    { toLinearMap := LinearMap.pi fun i : Fin m => f.comp (ρ (e.symm i))
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro x
        funext i
        change f (ρ (e.symm i) (ρ g x)) = ρ g (fun a => f (ρ (e.symm a) x)) i
        rw [hρ,Equiv.symm_apply_apply,map_mul,Module.End.mul_apply] }
  refine ⟨r,?_,?_⟩
  · intro x hx
    funext i
    change f (ρ (e.symm i) x) = x i
    rw [fd _ (sd _ hx),hρ]
    simp
  · intro x hx
    exact funext fun i => fk _ (sk (e.symm i) hx)

/- Acyclic cover by functions on the group, adapted from @SirMacke,
   board notes 3146914 and 3146915. -/
section
omit [Finite G]
lemma contract_zero_cons {n : ℕ} (x : G) (g : Fin (n + 1) → G) :
    Fin.contractNth 0 (· * ·) (Fin.cons x g : Fin (n + 2) → G) =
      Fin.cons (x * g 0) (fun i => g i.succ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.contractNth]
  · simp [Fin.contractNth]

lemma contract_succ_cons {n : ℕ} (x : G) (g : Fin (n + 1) → G) (j : Fin (n + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons x g : Fin (n + 2) → G) =
      (Fin.cons x (Fin.contractNth j (· * ·) g) : Fin (n + 1) → G) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.contractNth]
  · simp only [Fin.contractNth, Fin.cons_succ, Fin.val_succ, Fin.castSucc_succ,
      Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- Functions on a finite copy of `G`, with translation, have a contracting homotopy. -/
lemma coind_acyclic {N : ℕ} (e : G ≃ Fin N) (P : Rep.{w} k G)
    (ρ : Representation k G (Fin N → P))
    (hρ : ∀ g f i, ρ g f i = f (e (e.symm i * g))) {n : ℕ}
    (F : Cochain (Rep.of ρ) (n + 1)) (hF : IsCocycle (Rep.of ρ) (n + 1) F) :
    IsCoboundary (Rep.of ρ) (n + 1) F := by
  let F' : (Fin (n + 1) → G) → Fin N → P := F
  let b : (Fin n → G) → Fin N → P := fun g i => F' (Fin.cons (e.symm i) g) (e 1)
  refine ⟨b, ?_⟩
  funext g
  refine funext fun i => ?_
  have h1 := congrFun (congrFun hF (Fin.cons (e.symm i) g)) (e 1)
  rw [inhomogeneousCochains.d_hom_apply] at h1 ⊢
  have h2 : (ρ (e.symm i) (F' g) (e 1)) +
      ∑ j : Fin (n + 2), (-1 : k) ^ ((j : ℕ) + 1) •
        F' (Fin.contractNth j (· * ·) (Fin.cons (e.symm i) g : Fin (n + 2) → G)) (e 1) = 0 := by
    change (ρ (e.symm i) (F' g) +
      ∑ j : Fin (n + 2), (-1 : k) ^ ((j : ℕ) + 1) •
        F' (Fin.contractNth j (· * ·) (Fin.cons (e.symm i) g : Fin (n + 2) → G))) (e 1) = 0 at h1
    rw [Pi.add_apply, Finset.sum_apply] at h1
    exact h1
  change ρ (g 0) (b fun i => g i.succ) i +
    (∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • b (Fin.contractNth j (· * ·) g)) i = F' g i
  rw [Fin.sum_univ_succ, contract_zero_cons] at h2
  simp only [contract_succ_cons] at h2
  simp only [hρ, Finset.sum_apply, Pi.smul_apply, b, Equiv.symm_apply_apply,
    one_mul, Equiv.apply_symm_apply, Fin.val_zero, zero_add, pow_one, Fin.val_succ] at h2 ⊢
  simp only [pow_succ _ (_ + 1), mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
    one_smul] at h2
  rw [← sub_eq_zero, ← neg_eq_zero, ← h2]
  abel

/-- Every representation of a finite group is a quotient and a submodule of one without
cohomology. -/
lemma exists_acyclic_cover [Finite G] (P : Rep.{w} k G) :
    ∃ (Q : Rep.{w} k G) (q : Q ⟶ P) (j : P ⟶ Q), Function.Surjective q.hom ∧
      Function.Injective j.hom ∧ HasNoTateCohomology Q ∧ (Countable P → Countable Q) ∧
      ∀ (D K : Submodule k Q), (∀ g, D ≤ D.comap (Q.ρ g)) →
        (∀ g, K ≤ K.comap (Q.ρ g)) → (∀ x ∈ K, x ∈ D → x = 0) →
        ∃ r : Q ⟶ Q, (∀ x ∈ D, r.hom x = x) ∧ ∀ x ∈ K, r.hom x = 0 := by
  classical
  let e : G ≃ Fin (Nat.card G) := Finite.equivFin G
  let ρ : Representation k G (Fin (Nat.card G) → P) :=
    { toFun := fun g => LinearMap.funLeft k P (fun i => e (e.symm i * g))
      map_one' := by
        ext f i
        simp [LinearMap.funLeft_apply]
      map_mul' := fun g h => by
        ext f i
        simp [LinearMap.funLeft_apply, mul_assoc] }
  have hρ : ∀ g f i, ρ g f i = f (e (e.symm i * g)) := fun _ _ _ => rfl
  let q : Rep.of ρ ⟶ P := Rep.ofHom
    { toLinearMap := ∑ i : Fin (Nat.card G), (P.ρ (e.symm i)⁻¹) ∘ₗ LinearMap.proj i
      isIntertwining' := by
        intro g
        ext f
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, map_sum, hρ]
        refine Fintype.sum_equiv ((e.symm.trans (Equiv.mulRight g)).trans e) _ _ fun i => ?_
        simp [← Module.End.mul_apply, ← map_mul] }
  let j : P ⟶ Rep.of ρ := Rep.ofHom
    { toLinearMap := LinearMap.pi fun i : Fin (Nat.card G) => P.ρ (e.symm i)
      isIntertwining' := by
        intro g
        ext m i
        simp [hρ] }
  refine ⟨Rep.of ρ, q, j, fun p => ⟨(Pi.single (e 1) p : Fin (Nat.card G) → P), ?_⟩, ?_, ?_, fun h => (inferInstance : Countable (Fin (Nat.card G) → P)),coind_ext e P ρ hρ⟩
  · change (∑ i : Fin (Nat.card G), (P.ρ (e.symm i)⁻¹) ∘ₗ LinearMap.proj i)
      (Pi.single (e 1) p : Fin (Nat.card G) → P) = p
    rw [LinearMap.sum_apply, Finset.sum_eq_single (e 1)]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  · intro x y hxy
    have h : P.ρ (e.symm (e 1)) x = P.ρ (e.symm (e 1)) y := congrFun hxy (e 1)
    simpa using h
  · intro n c hn hc
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact coind_acyclic e P ρ hρ c hc

end

lemma proj_acyclic {P : Rep.{w} k G} (hp : Projective P) : HasNoTateCohomology P := by
  obtain ⟨Q,q,_,sur,_,hq,_,_⟩ := exists_acyclic_cover P
  have := (Rep.epi_iff_surjective q).mpr sur
  let f := Projective.factorThru (𝟙 P) q
  have h (x : P) : q.hom (f.hom x) = x :=
    DFunLike.congr_fun (congrArg Rep.Hom.hom (Projective.factorThru_comp (𝟙 P) q)) x
  rintro (_|n) c hn hc
  · omega
  obtain ⟨b,hb⟩ := hq _ _ hn (closed_push f hc)
  refine ⟨q.hom.toLinearMap.compLeft _ b,?_⟩
  rw [← pushD,hb]
  exact funext fun x => h (c x)

/- The summand produced by the projection is still acyclic. -/
lemma essential_embed (M : Rep.{w} k G) [Countable M] :
    ∃ (A : Rep.{w} k G) (i : M ⟶ A), Countable A ∧ Function.Injective i.hom ∧
      HasNoTateCohomology A ∧ ∀ x : A, (∀ g, A.ρ g x = x) → ∃ y, i.hom y = x := by
  obtain ⟨E,_,f,_,hf,he,ce,ex⟩ := exists_acyclic_cover M
  have : Countable E := ce inferInstance
  let U := f.hom.toLinearMap.range
  have su : ∀ g, U ≤ U.comap (E.ρ g) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_, Rep.hom_comm_apply f g x⟩
  obtain ⟨D,sd,ud,pd,r,rd,rr⟩ := essential_projection E U su ex
  let A := E.subrepresentation D sd
  let i : M ⟶ A := Rep.ofHom
    { toLinearMap := f.hom.toLinearMap.codRestrict D fun x => ud ⟨x,rfl⟩
      isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext (Rep.hom_comm_apply f g x) }
  let q : E ⟶ A := Rep.ofHom
    { toLinearMap := r.hom.toLinearMap.codRestrict D rr
      isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext (Rep.hom_comm_apply r g x) }
  let a : A ⟶ E := E.subtype D sd
  refine ⟨A,i,(inferInstance : Countable D),fun x y h => hf (congrArg Subtype.val h),?_,?_⟩
  · rintro (_|n) c hn hc
    · omega
    obtain ⟨b,hb⟩ := he _ _ hn (closed_push a hc)
    refine ⟨q.hom.toLinearMap.compLeft _ b,?_⟩
    rw [← pushD,hb]
    exact funext fun x => Subtype.ext (rd _ (c x).property)
  · intro x hx
    obtain ⟨y,hy⟩ := pd x x.property (fun g => congrArg Subtype.val (hx g))
    exact ⟨y,Subtype.ext hy⟩

/- Close a countable family of vectors under the group and under every
   matrix entry of chosen linear generalized inverses to the differentials. -/
lemma closed_support {I : Type*} [Countable I] (v : I → M)
    (t : ∀ n, Cochain M (n+1) →ₗ[k] Cochain M n) :
    ∃ (W : Submodule k M) (_hw : ∀ g, W ≤ W.comap (M.ρ g)),
      (∃ S : Set W, S.Countable ∧ Submodule.span k S = ⊤) ∧ (∀ i, v i ∈ W) ∧
      ∀ n (c : Cochain M (n+1)), (∀ x, c x ∈ W) → ∀ y, t n c y ∈ W := by
  classical
  let J := Σ n : ℕ, (Fin (n+1) → G) × (Fin n → G)
  let T (u : J) : M →ₗ[k] M :=
    (LinearMap.proj u.2.2).comp ((t u.1).comp (LinearMap.single k (fun _ => M) u.2.1))
  let F : G ⊕ J → M →ₗ[k] M := Sum.elim M.ρ T
  obtain ⟨S,sc,hv,hF⟩ := stable_span v F
  let W := Submodule.span k S
  refine ⟨W,fun g x hx => hF (.inl g) x hx,?_,hv,?_⟩
  · let a : S → W := fun x => ⟨x,Submodule.subset_span x.property⟩
    have : Countable S := sc.to_subtype
    refine ⟨Set.range a,Set.countable_range _,?_⟩
    apply Submodule.map_injective_of_injective W.subtype_injective
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype]
    have h : W.subtype '' Set.range a = S := by
      rw [← Set.range_comp]
      exact Subtype.range_coe
    rw [h]
  intro n c hb y
  let _ := Fintype.ofFinite G
  have expn : c = ∑ x, (LinearMap.single k (fun _ => M) x) (c x) := by
    funext x
    simp [LinearMap.single_apply,Finset.sum_apply, Pi.single_apply]
  change t n c y ∈ W
  rw [expn,map_sum,Finset.sum_apply]
  exact Submodule.sum_mem W fun x _ => hF (.inr ⟨n,x,y⟩) _ (hb x)

section
variable {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

lemma fin_map (V : Submodule k X) [hV : Module.Finite k V] (f : X →ₗ[k] Y) :
    Module.Finite k (V.map f) := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hV).map f)

lemma fin_comap (V : Submodule k Y) [Module.Finite k V] (f : X →ₗ[k] Y)
    (hf : Function.Injective f) : Module.Finite k (V.comap f) :=
  Module.Finite.of_injective (f.submoduleComap V) (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))

lemma seq_finite (V : Submodule k X)
    (h : ∀ u : ℕ → V, ∃ U : Submodule k X, Module.Finite k U ∧ ∀ i, (u i).val ∈ U) :
    Module.Finite k V := by
  let b := Module.Basis.ofVectorSpace k V
  let I := Module.Basis.ofVectorSpaceIndex k V
  by_cases hf : Finite I
  · exact Module.Finite.of_basis b
  have : Infinite I := not_finite_iff_infinite.mp hf
  let e := Infinite.natEmbedding I
  obtain ⟨U,hu,hU⟩ := h (b ∘ e)
  let v : ℕ → U := fun n => ⟨b (e n), hU n⟩
  have hi : LinearIndependent k (U.subtype ∘ v) :=
    (b.linearIndependent.comp e e.injective).map' V.subtype V.ker_subtype
  have : Finite ℕ := (LinearIndependent.of_comp U.subtype hi).finite
  exact (not_finite ℕ).elim
end

omit [Finite G] in
lemma bounded_sub (W : Submodule k M) (hw : ∀ g, W ≤ W.comap (M.ρ g)) (n : ℕ)
    (t : Cochain M (n+1) →ₗ[k] Cochain M n)
    (ht : ∀ x, d M n (t (d M n x)) = d M n x)
    (stable : ∀ c, (∀ x, c x ∈ W) → ∀ y, t c y ∈ W)
    (hM : ∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
      ∀ c : Cochain M (n+1), IsCocycle M (n+1) c → ∃ b, c - d M n b ∈ V) :
    let N := M.subrepresentation W hw
    ∃ V : Submodule k (Cochain N (n+1)), Module.Finite k V ∧
      ∀ c : Cochain N (n+1), IsCocycle N (n+1) c → ∃ b, c - d N n b ∈ V := by
  intro N
  obtain ⟨V,hV,gen⟩ := hM
  let j : N ⟶ M := M.subtype W hw
  let l := j.hom.toLinearMap.compLeft (Fin (n+1) → G)
  let P : Module.End k (Cochain M (n+1)) := LinearMap.id - (d M n).hom.comp t
  have hi : Function.Injective l := fun a b h => funext fun x => Subtype.ext (congrFun h x)
  have := fin_map V P
  refine ⟨_,fin_comap (V.map P) l hi,fun c hc => ?_⟩
  obtain ⟨b,hb⟩ := gen _ (closed_push j hc)
  let a : Cochain N n := fun y => ⟨t (l c) y,stable _ (fun x => (c x).property) y⟩
  refine ⟨a,l c - d M n b,hb,?_⟩
  have zero : P (d M n b) = 0 := sub_eq_zero.mpr (ht b).symm
  rw [map_sub,zero,sub_zero,map_sub]
  change l c - d M n (t (l c)) = l c - j.hom.toLinearMap.compLeft _ (d N n a)
  rw [pushD]
  rfl

lemma bound_of_gen {M : Rep.{w} k G} (h : HasFiniteCohomologyGenerators M) (n : ℕ) :
    ∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
    ∀ c : Cochain M (n+1), IsCocycle M (n+1) c → ∃ b, c - d M n b ∈ V := by
  classical
  obtain ⟨m,r,g,hg,H⟩ := h
  let A := ∀ i : Fin m, (Fin (n+1 - r i) → G) → k
  let L : A →ₗ[k] Cochain M (n+1) :=
    { toFun := fun a => ∑ i, if h : r i ≤ n+1 then cup M (n+1) (r i) h (a i) (g i) else 0
      map_add' := by
        intro a b
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split
        · funext x
          apply add_smul
        · simp
      map_smul' := by
        intro a b
        simp only [RingHom.id_apply,Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split
        · funext x
          apply mul_smul
        · simp }
  have : Module.Finite k A := by unfold A; infer_instance
  refine ⟨L.range, inferInstance, fun c hc => ?_⟩
  obtain ⟨a,_,b,hb⟩ := H _ c n.succ_pos hc
  refine ⟨b,a,?_⟩
  change d M n b = c - L a at hb
  rw [hb,sub_sub_cancel]

/- Subtracting a chosen primitive projects cocycles onto representatives.
   If infinitely many representatives were independent, a countable family
   would already contradict the bound for its closed support. -/
lemma all_bounds (local_gen : ∀ (N : Rep.{w} k G),
    (∃ S : Set N, S.Countable ∧ Submodule.span k S = ⊤) →
    (∃ m : ℕ, ∀ n ≥ m, ∃ V : Submodule k (Cochain N (n+1)), Module.Finite k V ∧
      ∀ c : Cochain N (n+1), IsCocycle N (n+1) c → ∃ b, c - d N n b ∈ V) →
      HasFiniteCohomologyGenerators N)
    (h : ∃ m : ℕ, ∀ n ≥ m, ∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
      ∀ c : Cochain M (n+1), IsCocycle M (n+1) c → ∃ b, c - d M n b ∈ V) (n : ℕ) :
    ∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
      ∀ c : Cochain M (n+1), IsCocycle M (n+1) c →
        ∃ b, c - d M n b ∈ V ∧ IsCocycle M (n+1) (c - d M n b) := by
  obtain ⟨m,hm⟩ := h
  choose t ht using fun n => split_linear (d M n).hom
  let P : Module.End k (Cochain M (n+1)) := LinearMap.id - (d M n).hom.comp (t n)
  have zero (x : Cochain M n) : P (d M n x) = 0 := sub_eq_zero.mpr (ht n x).symm
  let V := (d M (n+1)).hom.ker.map P
  refine ⟨V,seq_finite V ?_,fun c hc => ⟨t n c,⟨c,hc,rfl⟩,?_⟩⟩
  · intro u
    choose c hc hu using fun i => (show ∃ c : Cochain M (n+1),
        IsCocycle M (n+1) c ∧ P c = (u i).val from (u i).property)
    let v : ℕ × (Fin (n+1) → G) → M := fun z => c z.1 z.2
    obtain ⟨W,hw,sc,sv,st⟩ := closed_support M v t
    let N := M.subrepresentation W hw
    let j : N ⟶ M := M.subtype W hw
    let l := j.hom.toLinearMap.compLeft (Fin (n+1) → G)
    have gen : HasFiniteCohomologyGenerators N :=
      local_gen N sc ⟨m,fun a ha => bounded_sub M W hw a (t a) (ht a) (st a) (hm a ha)⟩
    obtain ⟨U,uF,H⟩ := bound_of_gen gen n
    refine ⟨_,fin_map U (P.comp l),fun i => ?_⟩
    let x : Cochain N (n+1) := fun a => ⟨c i a,sv (i,a)⟩
    have xc : IsCocycle N (n+1) x := by
      funext a
      apply Subtype.ext
      have he : j.hom.toLinearMap.compLeft _ (d N (n+1) x) = 0 := by rw [pushD]; exact hc i
      exact congrFun he a
    obtain ⟨b,hb⟩ := H _ xc
    refine ⟨_,hb,?_⟩
    rw [LinearMap.comp_apply,map_sub,map_sub,show l (d N n b) = _ from pushD j n b,zero,sub_zero]
    exact hu i
  · unfold IsCocycle at hc ⊢
    rw [map_sub,dd,hc,sub_self]

omit [Finite G] in
lemma push_gen {N : Rep.{w} k G} (j : N ⟶ M)
    (sur : ∀ n (c : Cochain M (n+1)), IsCocycle M (n+1) c →
      ∃ (x : Cochain N (n+1)) (b : Cochain M n), IsCocycle N (n+1) x ∧
        j.hom.toLinearMap.compLeft _ x = c - d M n b)
    (h : HasFiniteCohomologyGenerators N) : HasFiniteCohomologyGenerators M := by
  obtain ⟨m,r,u,hu,H⟩ := h
  let g : ∀ i, Cochain M (r i) := fun i => j.hom.toLinearMap.compLeft _ (u i)
  refine ⟨m,r,g,fun i => ⟨(hu i).1,closed_push j (hu i).2⟩,?_⟩
  rintro (_|n) c hn hc
  · omega
  obtain ⟨x,b,hx,eq⟩ := sur n c hc
  obtain ⟨a,ha,y,hy⟩ := H _ x hn hx
  refine ⟨a,ha,b + j.hom.toLinearMap.compLeft _ y,?_⟩
  rw [map_add,← pushD,hy,map_sub,eq,map_sum]
  rw [← add_sub_assoc,show d M n b + (c - d M n b) = c by abel]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · funext z
    change j.hom (cup _ _ _ _ _ _ z) = _
    simp only [cup,map_smul,Rep.hom_comm_apply]
    rfl
  · exact map_zero _

section
variable {A B C : Rep.{w} k G}

omit [Finite G] in
lemma mkSE (f : A ⟶ B) (g : B ⟶ C) (hf : Function.Injective f.hom)
    (hg : Function.Surjective g.hom) (h : ∀ y, g.hom y = 0 ↔ ∃ x, f.hom x = y) :
    ∃ z : f ≫ g = 0, (ShortComplex.mk f g z).ShortExact := by
  have zero : f ≫ g = 0 := by
    apply Rep.hom_ext
    ext x
    exact (h _).mpr ⟨x,rfl⟩
  have mono := (Rep.mono_iff_injective f).mpr hf
  have epi := (Rep.epi_iff_surjective g).mpr hg
  refine ⟨zero,⟨?_⟩⟩
  obtain ⟨r,hr⟩ := f.hom.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hr' (y : B) (hy : g.hom y = 0) : f.hom (r y) = y := by
    obtain ⟨x,rfl⟩ := (h y).mp hy
    exact congrArg f.hom (DFunLike.congr_fun hr x)
  have lift_eq {Z : Rep.{w} k G} (t : Z ⟶ B) (ht : t ≫ g = 0) (x : Z) :
      f.hom (r (t.hom x)) = t.hom x :=
    hr' _ (DFunLike.congr_fun (congrArg Rep.Hom.hom ht) x)
  let lift {Z : Rep.{w} k G} (t : Z ⟶ B) (ht : t ≫ g = 0) : Z ⟶ A := Rep.ofHom
    { toLinearMap := r.comp t.hom.toLinearMap
      isIntertwining' := by
        intro a
        apply LinearMap.ext
        intro x
        apply hf
        change f.hom (r (t.hom (Z.ρ a x))) = f.hom (A.ρ a (r (t.hom x)))
        rw [lift_eq t ht,Rep.hom_comm_apply f, lift_eq t ht,Rep.hom_comm_apply t] }
  apply ShortComplex.exact_of_f_is_kernel
  refine Limits.KernelFork.IsLimit.ofι f zero (fun t ht => lift t ht) (fun t ht => ?_) ?_
  · apply Rep.hom_ext
    ext x
    exact lift_eq t ht x
  · intro Z t ht u hu
    apply (cancel_mono f).mp
    rw [hu]
    apply Rep.hom_ext
    ext x
    exact (lift_eq t ht x).symm

omit [Finite G] in
lemma readSE (S : ShortComplex (Rep.{w} k G)) (hs : S.ShortExact) (y : S.X₂) :
    S.g.hom y = 0 ↔ ∃ x, S.f.hom x = y := by
  refine ⟨fun hy => ?_,?_⟩
  · let W := LinearMap.ker S.g.hom.toLinearMap
    have hw : ∀ g, W ≤ W.comap (S.X₂.ρ g) := by
      intro g x hx
      change S.g.hom (S.X₂.ρ g x) = 0
      rw [Rep.hom_comm_apply,show S.g.hom x = 0 from hx,map_zero]
    let i := S.X₂.subtype W hw
    have hi : i ≫ S.g = 0 := by
      apply Rep.hom_ext
      ext x
      exact x.property
    let L := hs.fIsKernel.lift (Limits.KernelFork.ofι i hi)
    have hL : L ≫ S.f = i := hs.fIsKernel.fac _ Limits.WalkingParallelPair.zero
    exact ⟨L.hom ⟨y,hy⟩,DFunLike.congr_fun (congrArg Rep.Hom.hom hL) ⟨y,hy⟩⟩
  · rintro ⟨x,rfl⟩
    exact DFunLike.congr_fun (congrArg Rep.Hom.hom S.zero) x
end

/- Capture bases of all the spaces of representatives at once.
   Stability under generalized inverses lets us correct a lift of any quotient
   cocycle to an ambient cocycle, proving the quotient acyclic. -/
lemma recover (local_gen : ∀ (N : Rep.{w} k G),
    (∃ S : Set N, S.Countable ∧ Submodule.span k S = ⊤) →
    (∃ m : ℕ, ∀ n ≥ m, ∃ V : Submodule k (Cochain N (n+1)), Module.Finite k V ∧
      ∀ c : Cochain N (n+1), IsCocycle N (n+1) c → ∃ b, c - d N n b ∈ V) →
      HasFiniteCohomologyGenerators N)
    (h : ∃ m : ℕ, ∀ n ≥ m, ∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
      ∀ c : Cochain M (n+1), IsCocycle M (n+1) c → ∃ b, c - d M n b ∈ V) :
    HasFiniteCohomologyGenerators M ∧
    ((∀ (N : Rep.{w} k G), (∃ S : Set N, S.Countable ∧ Submodule.span k S = ⊤) →
        HasFiniteCohomologyGenerators N → InGeneratedStableThickClass N) →
      InGeneratedStableThickClass M) := by
  classical
  choose V hV H using all_bounds M local_gen h
  let I (n) := Module.Basis.ofVectorSpaceIndex k (V n)
  have : ∀ n, Finite (I n) := fun n => by unfold I; infer_instance
  let b (n) := Module.Basis.ofVectorSpace k (V n)
  let v : (Σ n : ℕ, I n × (Fin (n+1) → G)) → M := fun z => (b z.1 z.2.1).val z.2.2
  choose t ht using fun n => split_linear (d M n).hom
  obtain ⟨W,hw,small,sv,st⟩ := closed_support M v t
  let N := M.subrepresentation W hw
  let Q := M.quotient W hw
  let j : N ⟶ M := M.subtype W hw
  let q : M ⟶ Q := M.mkQ W hw
  have gen : HasFiniteCohomologyGenerators N := by
    obtain ⟨m,hm⟩ := h
    exact local_gen N small ⟨m,fun a ha => bounded_sub M W hw a (t a) (ht a) (st a) (hm a ha)⟩
  have hit (n) (c : Cochain M (n+1)) (hc : IsCocycle M (n+1) c) :
      ∃ y, q.hom.toLinearMap.compLeft _ (c - d M n y) = 0 ∧
        IsCocycle M (n+1) (c - d M n y) := by
    obtain ⟨y,hy,hc'⟩ := H n c hc
    let L := q.hom.toLinearMap.compLeft (Fin (n+1) → G)
    have zero : L.comp (V n).subtype = 0 := by
      apply (b n).ext
      intro i
      exact funext fun z => (Submodule.Quotient.mk_eq_zero W).mpr (sv ⟨n,i,z⟩)
    exact ⟨y,DFunLike.congr_fun zero ⟨_,hy⟩,hc'⟩
  constructor
  · refine push_gen M j ?_ gen
    intro n c hc
    obtain ⟨y,hy,hc'⟩ := hit n c hc
    let x : Cochain N (n+1) := fun z => ⟨(c - d M n y) z,
      (Submodule.Quotient.mk_eq_zero W).mp (congrFun hy z)⟩
    refine ⟨x,y,?_,rfl⟩
    have hz : j.hom.toLinearMap.compLeft _ (d N (n+1) x) = 0 := by rw [pushD]; exact hc'
    exact funext fun z => Subtype.ext (congrFun hz z)
  · intro build T th fi ac
    have no : HasNoTateCohomology Q := by
      rintro (_|n) c hn hc
      · omega
      choose x hx using fun z => W.mkQ_surjective (c z)
      have eq : q.hom.toLinearMap.compLeft _ x = c := funext hx
      have dz : q.hom.toLinearMap.compLeft _ (d M (n+1) x) = 0 := by
        rw [pushD,eq]; exact hc
      let a := t (n+1) (d M (n+1) x)
      have az : q.hom.toLinearMap.compLeft _ a = 0 := by
        funext z
        exact (Submodule.Quotient.mk_eq_zero W).mpr (st _ _ (fun y =>
          (Submodule.Quotient.mk_eq_zero W).mp (congrFun dz y)) z)
      have closed : IsCocycle M (n+1) (x-a) := by
        unfold IsCocycle
        rw [map_sub,show d M (n+1) a = d M (n+1) x from ht _ x,sub_self]
      obtain ⟨y,hy,_⟩ := hit _ _ closed
      rw [map_sub,map_sub,eq,az,sub_zero,pushD,sub_eq_zero] at hy
      exact ⟨_,hy.symm⟩
    obtain ⟨z,hz⟩ := mkSE j q (fun _ _ h => Subtype.ext h) W.mkQ_surjective
      (fun x => ⟨fun h => ⟨⟨x,(Submodule.Quotient.mk_eq_zero W).mp h⟩,rfl⟩,by
        rintro ⟨y,rfl⟩; exact (Submodule.Quotient.mk_eq_zero W).mpr y.property⟩)
    exact (th.2.2 _ hz).2.1 ⟨build N small gen T th fi ac,ac Q no⟩

/- To chase a short exact sequence, allow errors in finite-dimensional
   spaces. A generalized inverse turns a bound for cycles into a bound for
   cochains whose differentials lie in such a space. -/
section
variable {A B : Rep.{w} k G}
omit [Finite G] in
lemma sum_fin {X : Type*} [AddCommGroup X] [Module k X] (U V : Submodule k X)
    [hU : Module.Finite k U] [hV : Module.Finite k V] : Module.Finite k (U ⊔ V : Submodule k X) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hU).sup (Module.Finite.iff_fg.mp hV))

omit [Finite G] in
lemma lift_co (f : A ⟶ B) (hf : Function.Surjective f.hom) {n : ℕ} (c : Cochain B n) :
    ∃ b : Cochain A n, f.hom.toLinearMap.compLeft _ b = c := by
  choose b hb using fun x => hf (c x)
  exact ⟨b,funext hb⟩

omit [Finite G] in
lemma inject_co (f : A ⟶ B) (hf : Function.Injective f.hom) (n : ℕ) :
    Function.Injective (f.hom.toLinearMap.compLeft (Fin n → G)) :=
  fun _ _ h => funext fun x => hf (congrFun h x)

omit [Finite G] in
lemma near (n : ℕ) (h : (∃ V : Submodule k (Cochain A (n+1)), Module.Finite k V ∧
      ∀ c : Cochain A (n+1), IsCocycle A (n+1) c → ∃ b, c - d A n b ∈ V))
    (U : Submodule k (Cochain A (n+2))) [Module.Finite k U] :
    ∃ V : Submodule k (Cochain A (n+1)), Module.Finite k V ∧
      ∀ c : Cochain A (n+1), d A (n+1) c ∈ U → ∃ b, c - d A n b ∈ V := by
  obtain ⟨V,hV,hc⟩ := h
  obtain ⟨t,ht⟩ := split_linear (d A (n+1)).hom
  have := fin_map U t
  refine ⟨_,sum_fin V (U.map t),fun c h => ?_⟩
  let y := t (d A (n+1) c)
  have closed : IsCocycle A (n+1) (c-y) := by
    unfold IsCocycle
    rw [map_sub,show d A (n+1) y = d A (n+1) c from ht c,sub_self]
  obtain ⟨b,hb⟩ := hc _ closed
  exact ⟨b,Submodule.mem_sup.mpr ⟨_,hb,y,⟨_,h,rfl⟩,by abel⟩⟩

omit [Finite G] in
lemma near_ker (S : ShortComplex (Rep.{w} k G)) (hs : S.ShortExact) {n : ℕ}
    (V : Submodule k (Cochain S.X₃ n)) [Module.Finite k V] :
    ∃ U : Submodule k (Cochain S.X₂ n), Module.Finite k U ∧
      ∀ c : Cochain S.X₂ n, S.g.hom.toLinearMap.compLeft _ c ∈ V →
        ∃ x : Cochain S.X₁ n, c - S.f.hom.toLinearMap.compLeft _ x ∈ U := by
  let g := S.g.hom.toLinearMap.compLeft (Fin n → G)
  obtain ⟨t,ht⟩ := split_linear g
  refine ⟨_,fin_map V t,fun c hc => ?_⟩
  have hz : g (c - t (g c)) = 0 := by rw [map_sub,ht,sub_self]
  choose x hx using fun y => (readSE S hs ((c - t (g c)) y)).mp (congrFun hz y)
  have eq : S.f.hom.toLinearMap.compLeft _ x = c - t (g c) := funext hx
  exact ⟨x,g c,hc,by rw [eq,sub_sub_cancel]⟩

omit [Finite G] in
lemma zeroC (S : ShortComplex (Rep.{w} k G)) {n : ℕ} (x : Cochain S.X₁ n) :
    S.g.hom.toLinearMap.compLeft _ (S.f.hom.toLinearMap.compLeft _ x) = 0 :=
  funext fun y => DFunLike.congr_fun (congrArg Rep.Hom.hom S.zero) (x y)
end

section
variable (S : ShortComplex (Rep.{w} k G)) (hs : S.ShortExact)
include hs
omit [Finite G]
lemma middle_dim (n : ℕ) (h₁ : (∃ V : Submodule k (Cochain S.X₁ (n+1)), Module.Finite k V ∧
      ∀ c : Cochain S.X₁ (n+1), IsCocycle S.X₁ (n+1) c → ∃ b, c - d S.X₁ n b ∈ V)) (h₃ : (∃ V : Submodule k (Cochain S.X₃ (n+1)), Module.Finite k V ∧
      ∀ c : Cochain S.X₃ (n+1), IsCocycle S.X₃ (n+1) c → ∃ b, c - d S.X₃ n b ∈ V)) :
    (∃ V : Submodule k (Cochain S.X₂ (n+1)), Module.Finite k V ∧
      ∀ c : Cochain S.X₂ (n+1), IsCocycle S.X₂ (n+1) c → ∃ b, c - d S.X₂ n b ∈ V) := by
  obtain ⟨V,hV,hc⟩ := h₃
  obtain ⟨U,hU,hu⟩ := near_ker S hs V
  let f (n : ℕ) := S.f.hom.toLinearMap.compLeft (Fin n → G)
  let L := U.map (d S.X₂ (n+1)).hom
  have : Module.Finite k L := fin_map _ _
  have hi := inject_co S.f ((Rep.mono_iff_injective S.f).mp hs.mono_f)
  have := fin_comap L _ (hi (n+2))
  obtain ⟨W,hW,hw⟩ := near n h₁ (L.comap (f (n+2)))
  have := fin_map W (f (n+1))
  refine ⟨_,sum_fin U (W.map (f (n+1))), fun c h => ?_⟩
  obtain ⟨b,hb⟩ := hc _ (closed_push S.g h)
  obtain ⟨y,hy⟩ := lift_co S.g ((Rep.epi_iff_surjective S.g).mp hs.epi_g) b
  obtain ⟨x,hx⟩ := hu (c - d S.X₂ n y) (by rw [map_sub,pushD,hy]; exact hb)
  have hx' : d S.X₁ (n+1) x ∈ L.comap (f (n+2)) := by
    refine ⟨_,U.neg_mem hx,?_⟩
    change d S.X₂ (n+1) (-(c - d S.X₂ n y - f (n+1) x)) =
      S.f.hom.toLinearMap.compLeft _ (d S.X₁ (n+1) x)
    rw [map_neg,map_sub,map_sub,dd,show d S.X₂ (n+1) c = 0 from h,pushD,sub_zero,zero_sub,neg_neg]
  obtain ⟨a,ha⟩ := hw _ hx'
  refine ⟨y + f n a,Submodule.mem_sup.mpr ⟨_,hx,_,⟨_,ha,rfl⟩,?_⟩⟩
  unfold f
  rw [map_sub,pushD,map_add]
  abel

lemma last_dim (n : ℕ) (h₁ : (∃ V : Submodule k (Cochain S.X₁ (n+1+1)), Module.Finite k V ∧
      ∀ c : Cochain S.X₁ (n+1+1), IsCocycle S.X₁ (n+1+1) c → ∃ b, c - d S.X₁ (n+1) b ∈ V)) (h₂ : (∃ V : Submodule k (Cochain S.X₂ (n+1)), Module.Finite k V ∧
      ∀ c : Cochain S.X₂ (n+1), IsCocycle S.X₂ (n+1) c → ∃ b, c - d S.X₂ n b ∈ V)) :
    (∃ V : Submodule k (Cochain S.X₃ (n+1)), Module.Finite k V ∧
      ∀ c : Cochain S.X₃ (n+1), IsCocycle S.X₃ (n+1) c → ∃ b, c - d S.X₃ n b ∈ V) := by
  obtain ⟨V,hV,hc⟩ := h₁
  have := fin_map V (S.f.hom.toLinearMap.compLeft _)
  obtain ⟨U,hU,hu⟩ := near n h₂ (V.map (S.f.hom.toLinearMap.compLeft _))
  refine ⟨_,fin_map U (S.g.hom.toLinearMap.compLeft _),fun c h => ?_⟩
  obtain ⟨y,hy⟩ := lift_co S.g ((Rep.epi_iff_surjective S.g).mp hs.epi_g) c
  have hz : S.g.hom.toLinearMap.compLeft _ (d S.X₂ (n+1) y) = 0 := by rw [pushD,hy];exact h
  choose a ha using fun z => (readSE S hs ((d S.X₂ (n+1) y) z)).mp (congrFun hz z)
  have eq : S.f.hom.toLinearMap.compLeft _ a = d S.X₂ (n+1) y := funext ha
  have closed : IsCocycle S.X₁ (n+2) a := by
    apply inject_co S.f ((Rep.mono_iff_injective S.f).mp hs.mono_f) (n+3)
    rw [pushD,eq,dd,map_zero]
  obtain ⟨b,hb⟩ := hc _ closed
  obtain ⟨u,hv⟩ := hu (y - S.f.hom.toLinearMap.compLeft _ b)
    ⟨_,hb,by rw [map_sub,eq,pushD,map_sub]⟩
  refine ⟨S.g.hom.toLinearMap.compLeft _ u,_,hv,?_⟩
  rw [map_sub,map_sub,zeroC,sub_zero,hy,pushD]

lemma first_dim (n : ℕ) (h₂ : (∃ V : Submodule k (Cochain S.X₂ (n+1+1)), Module.Finite k V ∧
      ∀ c : Cochain S.X₂ (n+1+1), IsCocycle S.X₂ (n+1+1) c → ∃ b, c - d S.X₂ (n+1) b ∈ V)) (h₃ : (∃ V : Submodule k (Cochain S.X₃ (n+1)), Module.Finite k V ∧
      ∀ c : Cochain S.X₃ (n+1), IsCocycle S.X₃ (n+1) c → ∃ b, c - d S.X₃ n b ∈ V)) :
    (∃ V : Submodule k (Cochain S.X₁ (n+1+1)), Module.Finite k V ∧
      ∀ c : Cochain S.X₁ (n+1+1), IsCocycle S.X₁ (n+1+1) c → ∃ b, c - d S.X₁ (n+1) b ∈ V) := by
  obtain ⟨V,hV,hc⟩ := h₂
  have := fin_map V (S.g.hom.toLinearMap.compLeft _)
  obtain ⟨U,hU,hu⟩ := near n h₃ (V.map (S.g.hom.toLinearMap.compLeft _))
  obtain ⟨W,hW,hw⟩ := near_ker S hs U
  have := fin_map W (d S.X₂ (n+1)).hom
  have := sum_fin V (W.map (d S.X₂ (n+1)).hom)
  have hi := inject_co S.f ((Rep.mono_iff_injective S.f).mp hs.mono_f) (n+2)
  refine ⟨_,fin_comap (V ⊔ W.map (d S.X₂ (n+1)).hom) _ hi,fun c h => ?_⟩
  obtain ⟨b,hb⟩ := hc _ (closed_push S.f h)
  obtain ⟨z,hz⟩ := hu (S.g.hom.toLinearMap.compLeft _ b)
    ⟨_,V.neg_mem hb,by rw [map_neg,map_sub,zeroC,pushD,zero_sub,neg_neg]⟩
  obtain ⟨y,hy⟩ := lift_co S.g ((Rep.epi_iff_surjective S.g).mp hs.epi_g) z
  obtain ⟨a,ha⟩ := hw (b - d S.X₂ n y) (by rw [map_sub,pushD,hy];exact hz)
  refine ⟨a,Submodule.mem_sup.mpr ⟨_,hb,_,⟨_,ha,rfl⟩,?_⟩⟩
  change _ + d S.X₂ (n+1) (b - d S.X₂ n y - S.f.hom.toLinearMap.compLeft _ a) =
    S.f.hom.toLinearMap.compLeft _ (c - d S.X₁ (n+1) a)
  rw [map_sub,map_sub,dd,sub_zero,map_sub,pushD]
  abel
end

lemma stable_dim {A B : Rep.{w} k G} (ret : IsStableRetract A B) (n : ℕ)
    (h : (∃ V : Submodule k (Cochain B (n+1)), Module.Finite k V ∧
      ∀ c : Cochain B (n+1), IsCocycle B (n+1) c → ∃ b, c - d B n b ∈ V)) : (∃ V : Submodule k (Cochain A (n+1)), Module.Finite k V ∧
      ∀ c : Cochain A (n+1), IsCocycle A (n+1) c → ∃ b, c - d A n b ∈ V) := by
  obtain ⟨f,g,P,hp,i,j,he⟩ := ret
  obtain ⟨V,hV,hc⟩ := h
  refine ⟨_,fin_map V (g.hom.toLinearMap.compLeft _),fun c hx => ?_⟩
  obtain ⟨a,ha⟩ := hc _ (closed_push f hx)
  obtain ⟨b,hb⟩ := proj_acyclic hp _ _ (n.succ_pos) (closed_push i hx)
  have eq : g.hom.toLinearMap.compLeft _ (f.hom.toLinearMap.compLeft _ c) - c =
      j.hom.toLinearMap.compLeft _ (i.hom.toLinearMap.compLeft _ c) :=
    funext fun x => DFunLike.congr_fun (congrArg Rep.Hom.hom he) (c x)
  refine ⟨g.hom.toLinearMap.compLeft _ a - j.hom.toLinearMap.compLeft _ b,_,ha,?_⟩
  rw [map_sub,map_sub,← pushD,← pushD,hb,← eq]
  abel

lemma eventual_thick :
    IsStableThickClass (fun M : Rep.{w} k G => ∃ m : ℕ, ∀ n ≥ m, (∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
      ∀ c : Cochain M (n+1), IsCocycle M (n+1) c → ∃ b, c - d M n b ∈ V)) := by
  refine ⟨fun A hp => ⟨0,fun n _ => ?_⟩,?_,?_⟩
  · exact ⟨⊥,inferInstance,fun c hc => by
      obtain ⟨b,hb⟩ := proj_acyclic hp _ c n.succ_pos hc
      exact ⟨b,by rw [hb,sub_self];exact Submodule.zero_mem _⟩⟩
  · rintro A B ret ⟨m,hm⟩
    exact ⟨m,fun n hn => stable_dim ret n (hm n hn)⟩
  · intro S hs
    refine ⟨?_,?_,?_⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨a+b,fun n h => last_dim S hs n (ha _ (by omega)) (hb _ (by omega))⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨a+b,fun n h => middle_dim S hs n (ha _ (by omega)) (hb _ (by omega))⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨a+b+1,?_⟩
      rintro (_|n) h
      · omega
      exact first_dim S hs n (ha _ (by omega)) (hb _ (by omega))

lemma eventual_of_thick (h : InGeneratedStableThickClass M) :
    ∃ m : ℕ, ∀ n ≥ m, (∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
      ∀ c : Cochain M (n+1), IsCocycle M (n+1) c → ∃ b, c - d M n b ∈ V) := by
  refine h _ eventual_thick ?_ ?_
  · intro N hN
    exact ⟨0,fun n _ => ⟨⊤,inferInstance,fun c _ => ⟨0,Submodule.mem_top⟩⟩⟩
  · intro N hN
    refine ⟨0,fun n _ => ⟨⊥,inferInstance,fun c hc => ?_⟩⟩
    obtain ⟨b,hb⟩ := hN _ c n.succ_pos hc
    exact ⟨b,by rw [hb,sub_self]; exact Submodule.zero_mem _⟩

/- The fixed part of a quotient by an embedding that preserves all
   fixed vectors is bounded by first cohomology of the submodule. -/
omit [Finite G] in
lemma fixed_iff (A : Rep.{w} k G) (f : Cochain A 0) :
    d A 0 f = 0 ↔ ∀ g, A.ρ g (f Fin.elim0) = f Fin.elim0 := by
  have eq (x : Fin 1 → G) : d A 0 f x = A.ρ (x 0) (f Fin.elim0) - f Fin.elim0 := by
    change (d A 0).hom f x = _
    rw [d_hom_apply,Fin.sum_univ_one]
    have hh (a : Fin 0 → G) : f a = f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
    rw [hh,hh (Fin.contractNth _ _ x)]
    simp [sub_eq_add_neg]
  constructor
  · intro h g
    exact sub_eq_zero.mp ((eq (fun _ => g)).symm.trans (congrFun h _))
  · intro h; exact funext fun x => (eq x).trans (sub_eq_zero.mpr (h (x 0)))

omit [Finite G] in
lemma finite_fixed (S : ShortComplex (Rep.{w} k G)) (hs : S.ShortExact)
    (hi : ∀ x : S.X₂, (∀ g, S.X₂.ρ g x = x) → ∃ y, S.f.hom y = x)
    (h : (∃ V : Submodule k (Cochain S.X₁ 1), Module.Finite k V ∧
      ∀ c : Cochain S.X₁ 1, IsCocycle S.X₁ 1 c → ∃ b, c - d S.X₁ 0 b ∈ V)) :
    Module.Finite k S.X₃.ρ.invariants := by
  obtain ⟨V,hV,hc⟩ := h
  obtain ⟨t,ht⟩ := split_linear (d S.X₂ 0).hom
  let L := S.g.hom.toLinearMap.comp ((LinearMap.proj (Fin.elim0 : Fin 0 → G)).comp
    (t.comp (S.f.hom.toLinearMap.compLeft (Fin 1 → G))))
  have := fin_map V L
  suffices le : S.X₃.ρ.invariants ≤ V.map L from
    Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  intro x hx
  obtain ⟨y,rfl⟩ := (Rep.epi_iff_surjective S.g).mp hs.epi_g x
  let c : Cochain S.X₂ 0 := fun _ => y
  have z : S.g.hom.toLinearMap.compLeft _ (d S.X₂ 0 c) = 0 := by
    rw [pushD,fixed_iff]; exact hx
  choose a ha using fun i => (readSE S hs ((d S.X₂ 0 c) i)).mp (congrFun z i)
  have eq : S.f.hom.toLinearMap.compLeft _ a = d S.X₂ 0 c := funext ha
  have ca : IsCocycle S.X₁ 1 a := by
    apply inject_co S.f ((Rep.mono_iff_injective S.f).mp hs.mono_f) 2
    rw [pushD,eq,dd,map_zero]
  obtain ⟨b,hb⟩ := hc _ ca
  refine ⟨_,hb,?_⟩
  let u := c - S.f.hom.toLinearMap.compLeft _ b
  have eq' : S.f.hom.toLinearMap.compLeft _ (a - d S.X₁ 0 b) = d S.X₂ 0 u := by
    unfold u
    rw [map_sub,eq,pushD,map_sub]
  have closed : d S.X₂ 0 (u - t (d S.X₂ 0 u)) = 0 := by
    rw [map_sub,show d S.X₂ 0 (t (d S.X₂ 0 u)) = d S.X₂ 0 u from ht u,sub_self]
  have zero : S.g.hom ((u - t (d S.X₂ 0 u)) Fin.elim0) = 0 :=
    (readSE S hs _).mpr (hi _ ((fixed_iff _ _).mp closed))
  change S.g.hom (y - S.f.hom (b Fin.elim0) - t (d S.X₂ 0 u) Fin.elim0) = 0 at zero
  rw [map_sub,map_sub,(readSE S hs _).mpr ⟨_,rfl⟩,sub_zero,sub_eq_zero] at zero
  change S.g.hom (t (S.f.hom.toLinearMap.compLeft _ (a - d S.X₁ 0 b)) Fin.elim0) = S.g.hom y
  rw [eq',zero]

/- Project to the fixed part and take all translates of that projection.
   The common kernel has finite codimension and no fixed vector. -/
lemma peel (Q : Rep.{w} k G) [Module.Finite k Q.ρ.invariants] :
    ∃ (W : Submodule k Q) (sw : ∀ g, W ≤ W.comap (Q.ρ g)),
      Module.Finite k (Q.quotient W sw) ∧
      ∀ x : Q.subrepresentation W sw, (∀ g, (Q.subrepresentation W sw).ρ g x = x) → x = 0 := by
  let I := Q.ρ.invariants
  obtain ⟨p,hp⟩ := I.subtype.exists_leftInverse_of_injective (by simp)
  let L : Q →ₗ[k] (G → I) := LinearMap.pi fun g => p.comp (Q.ρ g)
  let W := L.ker
  have sw : ∀ g, W ≤ W.comap (Q.ρ g) := by
    intro g x hx
    change L (Q.ρ g x) = 0
    funext t
    change p (Q.ρ t (Q.ρ g x)) = 0
    rw [← Module.End.mul_apply,← map_mul]
    exact congrFun (show L x = 0 from hx) (t*g)
  refine ⟨W,sw,?_,?_⟩
  · change Module.Finite k (Q ⧸ L.ker)
    exact Module.Finite.of_injective L.quotKerEquivRange.toLinearMap L.quotKerEquivRange.injective
  · intro x hx
    let y : I := ⟨x.val,fun g => congrArg Subtype.val (hx g)⟩
    have z : p (Q.ρ 1 x.val) = 0 := congrFun (show L x.val = 0 from x.property) 1
    rw [map_one,Module.End.one_apply] at z
    have eq : p x.val = y := DFunLike.congr_fun hp y
    exact Subtype.ext (congrArg (fun a : I => a.val) (eq.symm.trans z))

omit [Finite G] in
lemma sub_seq (M : Rep.{w} k G) (W : Submodule k M) (sw : ∀ g, W ≤ W.comap (M.ρ g)) :
    ∃ z : M.subtype W sw ≫ M.mkQ W sw = 0, (ShortComplex.mk _ _ z).ShortExact :=
  mkSE _ _ (fun _ _ h => Subtype.ext h) W.mkQ_surjective
    (fun x => ⟨fun h => ⟨⟨x,(Submodule.Quotient.mk_eq_zero W).mp h⟩,rfl⟩,by
      rintro ⟨y,rfl⟩; exact (Submodule.Quotient.mk_eq_zero W).mpr y.property⟩)

omit [Finite G] in
lemma quotient_seq {N A : Rep.{w} k G} (i : N ⟶ A) (hi : Function.Injective i.hom)
    [Countable A] :
    ∃ (Q : Rep.{w} k G) (_ : Countable Q) (q : A ⟶ Q) (z : i ≫ q = 0),
      (ShortComplex.mk i q z).ShortExact := by
  let W := i.hom.toLinearMap.range
  have sw : ∀ g, W ≤ W.comap (A.ρ g) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,Rep.hom_comm_apply i g x⟩
  let Q := A.quotient W sw
  let q : A ⟶ Q := A.mkQ W sw
  have sq : Function.Surjective q.hom := W.mkQ_surjective
  exact ⟨Q,sq.countable,q,mkSE i q hi sq (fun _ => Submodule.Quotient.mk_eq_zero W)⟩

open CategoryTheory.Limits in
lemma ordinary {F H : Type} [Field F] [Group H] [Finite H] (N : Rep.{0} F H)
    (h : InGeneratedStableThickClass N) : ∀ U : Rep.{0} F H → Prop,
    (∀ X : Rep.{0} F H, Module.Finite F X → U X) →
    (∀ X : Rep.{0} F H, HasNoTateCohomology X → U X) →
    (∀ (X Y : Rep.{0} F H) (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X → U Y → U X) →
    (∀ S : ShortComplex (Rep.{0} F H), S.ShortExact →
      ((U S.X₁ ∧ U S.X₂) → U S.X₃) ∧ ((U S.X₁ ∧ U S.X₃) → U S.X₂) ∧
      ((U S.X₂ ∧ U S.X₃) → U S.X₁)) → U N := by
  intro U fin ac ret se
  apply h U _ fin ac
  refine ⟨fun P hp => ac P (proj_acyclic hp),?_,se⟩
  rintro A B ⟨f,g,P,hp,i,j,he⟩ hb
  have hu : U (B ⊞ P) := (se _ (ShortComplex.Splitting.ofHasBinaryBiproduct B P).shortExact).2.1
    ⟨hb,ac P (proj_acyclic hp)⟩
  refine ret A _ (biprod.lift f i) (biprod.desc g (-j)) ?_ hu
  rw [biprod.lift_desc,Preadditive.comp_neg,← he]
  abel

omit [Finite G] in
lemma shift_nonzero (S : ShortComplex (Rep.{w} k G)) (hs : S.ShortExact)
    (ha : HasNoTateCohomology S.X₂) (n : ℕ)
    (h : ∃ c : Cochain S.X₁ (n+2), IsCocycle S.X₁ (n+2) c ∧ ¬ IsCoboundary S.X₁ (n+2) c) :
    ∃ c : Cochain S.X₃ (n+1), IsCocycle S.X₃ (n+1) c ∧ ¬ IsCoboundary S.X₃ (n+1) c := by
  obtain ⟨c,hc,hn⟩ := h
  obtain ⟨b,hb⟩ := ha _ _ (Nat.succ_pos _) (closed_push S.f hc)
  refine ⟨S.g.hom.toLinearMap.compLeft _ b,?_,?_⟩
  · unfold IsCocycle
    rw [← pushD,hb,zeroC]
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := lift_co S.g ((Rep.epi_iff_surjective _).mp hs.epi_g) x
    have z : S.g.hom.toLinearMap.compLeft _ (b - d S.X₂ n y) = 0 := by
      rw [map_sub,pushD,hy,hx,sub_self]
    choose a ha using fun i => (readSE S hs ((b - d S.X₂ n y) i)).mp (congrFun z i)
    have eq : S.f.hom.toLinearMap.compLeft _ a = b - d S.X₂ n y := funext ha
    apply hn
    refine ⟨a,inject_co S.f ((Rep.mono_iff_injective _).mp hs.mono_f) (n+2) ?_⟩
    rw [pushD,eq,map_sub,dd,sub_zero,hb]

omit [Finite G] in
lemma shift_fixed (S : ShortComplex (Rep.{w} k G)) (hs : S.ShortExact)
    (hi : ∀ x : S.X₂, (∀ g, S.X₂.ρ g x = x) → ∃ y, S.f.hom y = x)
    (h : ¬ ∃ c : Cochain S.X₁ 1, IsCocycle S.X₁ 1 c ∧ ¬ IsCoboundary S.X₁ 1 c)
    (x : S.X₃) (hx : ∀ g, S.X₃.ρ g x = x) : x = 0 := by
  obtain ⟨y,rfl⟩ := (Rep.epi_iff_surjective S.g).mp hs.epi_g x
  let c : Cochain S.X₂ 0 := fun _ => y
  have z : S.g.hom.toLinearMap.compLeft _ (d S.X₂ 0 c) = 0 := by
    rw [pushD,fixed_iff]; exact hx
  choose a ha using fun i => (readSE S hs ((d S.X₂ 0 c) i)).mp (congrFun z i)
  have eq : S.f.hom.toLinearMap.compLeft _ a = d S.X₂ 0 c := funext ha
  have ca : IsCocycle S.X₁ 1 a := by
    apply inject_co S.f ((Rep.mono_iff_injective S.f).mp hs.mono_f) 2
    rw [pushD,eq,dd,map_zero]
  obtain ⟨b,hb⟩ : IsCoboundary S.X₁ 1 a := Classical.byContradiction fun hn => h ⟨a,ca,hn⟩
  have closed : d S.X₂ 0 (c - S.f.hom.toLinearMap.compLeft _ b) = 0 := by
    rw [map_sub,← pushD,hb,eq,sub_self]
  have zero := (readSE S hs _).mpr (hi _ ((fixed_iff _ _).mp closed))
  change S.g.hom (y - S.f.hom (b Fin.elim0)) = 0 at zero
  rwa [map_sub,(readSE S hs _).mpr ⟨_,rfl⟩,sub_zero] at zero

/- While degree one vanishes, shifting keeps the fixed space zero and
   lowers the degree of a specified nonzero class. -/
lemma first_nonzero (h₁ : H1) (h₂ : H2) (p : ℕ) (hp : p.Prime)
    (F H : Type) [Field F] [Countable F] [CharP F p] [Group H] [Finite H]
    (N : Rep.{0} F H) [Countable N] (gen : HasFiniteCohomologyGenerators N)
    (no : ∀ x : N, (∀ g, N.ρ g x = x) → x = 0)
    (n : ℕ) (hn : ∃ c : Cochain N (n+1), IsCocycle N (n+1) c ∧ ¬ IsCoboundary N (n+1) c) :
    InGeneratedStableThickClass N := by
  induction n generalizing N with
  | zero =>
    by_cases fi : Module.Finite F N
    · exact fun _ _ f _ => f N fi
    exact h₂ p hp F H N fi no hn gen
  | succ n ih =>
    by_cases fi : Module.Finite F N
    · exact fun _ _ f _ => f N fi
    by_cases t : ∃ c : Cochain N 1, IsCocycle N 1 c ∧ ¬ IsCoboundary N 1 c
    · exact h₂ p hp F H N fi no t gen
    obtain ⟨A,i,cA,hi,ha,fx⟩ := essential_embed N
    obtain ⟨Q,cQ,q,z,h⟩ := quotient_seq i hi
    let S := ShortComplex.mk i q z
    have gQ : HasFiniteCohomologyGenerators Q := by
      apply h₁ p hp F H Q
      refine ⟨0,fun a _ => last_dim S h a (bound_of_gen gen _) ?_⟩
      refine ⟨⊥,inferInstance,fun c hc => ?_⟩
      obtain ⟨b,hb⟩ := ha _ c (Nat.succ_pos _) hc
      exact ⟨b,by rw [hb,sub_self]; exact Submodule.zero_mem _⟩
    have done := ih Q gQ (shift_fixed S h fx t) (shift_nonzero S h ha n hn)
    intro T th f a
    exact (th.2.2 S h).2.2 ⟨a A ha,done T th f a⟩

lemma remove_fixed (h₁ : H1) (h₂ : H2) (p : ℕ) (hp : p.Prime)
    (F H : Type) [Field F] [Countable F] [CharP F p] [Group H] [Finite H]
    (N : Rep.{0} F H) [Countable N] (gen : HasFiniteCohomologyGenerators N) :
    ∀ U : Rep.{0} F H → Prop,
    (∀ X : Rep.{0} F H, Module.Finite F X → U X) →
    (∀ X : Rep.{0} F H, HasNoTateCohomology X → U X) →
    (∀ (X Y : Rep.{0} F H) (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X → U Y → U X) →
    (∀ S : ShortComplex (Rep.{0} F H), S.ShortExact →
      ((U S.X₁ ∧ U S.X₂) → U S.X₃) ∧ ((U S.X₁ ∧ U S.X₃) → U S.X₂) ∧
      ((U S.X₂ ∧ U S.X₃) → U S.X₁)) → U N := by
  intro U fin ac ret se
  obtain ⟨A,i,cA,hi,ha,fi⟩ := essential_embed N
  obtain ⟨Q,cQ,q,z,h⟩ := quotient_seq i hi
  let S := ShortComplex.mk i q z
  have : Module.Finite F Q.ρ.invariants := finite_fixed S h fi (bound_of_gen gen 0)
  obtain ⟨W,sw,small,no⟩ := peel Q
  obtain ⟨zz,hh⟩ := sub_seq Q W sw
  let K := Q.subrepresentation W sw
  let R := Q.quotient W sw
  let T := ShortComplex.mk _ _ zz
  refine (se S h).2.2 ⟨ac A ha,(se T hh).2.1 ⟨?_,fin R small⟩⟩
  by_cases ka : HasNoTateCohomology K
  · exact ac K ka
  have : Countable K := (inferInstance : Countable W)
  obtain ⟨n,hn⟩ : ∃ n, ∃ c : Cochain K (n+1), IsCocycle K (n+1) c ∧ ¬ IsCoboundary K (n+1) c := by
    by_contra h
    apply ka
    rintro (_|n) c hn hc
    · omega
    exact Classical.byContradiction fun hc' => h ⟨n,c,hc,hc'⟩
  refine ordinary K (first_nonzero h₁ h₂ p hp F H K ?_ no n hn) U fin ac ret se
  apply h₁ p hp F H K
  refine ⟨1,?_⟩
  rintro (_|n) hn
  · omega
  apply first_dim T hh n
  · apply last_dim S h (n+1) (bound_of_gen gen _)
    refine ⟨⊥,inferInstance,fun c hc => ?_⟩
    obtain ⟨b,hb⟩ := ha _ c (Nat.succ_pos _) hc
    exact ⟨b,by rw [hb,sub_self]; exact Submodule.zero_mem _⟩
  · exact ⟨⊤,(inferInstance : Module.Finite F (⊤ : Submodule F (Cochain R (n+1)))),
      fun _ _ => ⟨0,Submodule.mem_top⟩⟩

/- Descend the matrix entries of the action and transport the group to
   a finite type in the bottom universe. -/
open Cardinal in
lemma smallCoeffs (s : Set k) (hs : s.Countable) :
    ∃ (F : Type) (_ : Field F) (_ : Countable F) (_ : Algebra F k),
      s ⊆ Set.range (algebraMap F k) := by
  let K := Subfield.closure s
  have hc : Countable K := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max s).trans
      (max_le (Cardinal.mk_le_aleph0_iff.mpr hs.to_subtype) le_rfl)
  let e := (equivShrink.{0} K).symm
  let : Field (Shrink.{0} K) := e.field
  let f : Shrink.{0} K →+* k := K.subtype.comp e.ringEquiv.toRingHom
  let := f.toAlgebra
  refine ⟨Shrink.{0} K,inferInstance,e.injective.countable, f.toAlgebra, ?_⟩
  intro x hx
  let y : K := ⟨x,Subfield.subset_closure hx⟩
  exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩

section Models
variable {I : Type} [Countable I]
omit [Finite G] in
lemma smallBasis (small : ∃ S : Set M, S.Countable ∧ Submodule.span k S = ⊤) :
    ∃ (I : Type) (_ : Countable I), Nonempty (Module.Basis I k M) := by
  obtain ⟨S,hs,hS⟩ := small
  obtain ⟨s,ss,sp,li⟩ := exists_linearIndependent k S
  have : Countable s := (hs.mono ss).to_subtype
  let b : Module.Basis s k M := Module.Basis.mk li (by rw [Subtype.range_coe,sp,hS])
  let e := equivShrink.{0} s
  exact ⟨_,e.symm.injective.countable,⟨b.reindex e⟩⟩

lemma coefficients (b : Module.Basis I k M) :
    ∃ (F : Type) (_ : Field F) (_ : Countable F) (_ : Algebra F k),
    ∀ g i j, b.repr (M.ρ g (b i)) j ∈ Set.range (algebraMap F k) := by
  let f : G × I × I → k := fun x => b.repr (M.ρ x.1 (b x.2.1)) x.2.2
  obtain ⟨F,hF,hc,ha,h⟩ := smallCoeffs (Set.range f) (Set.countable_range f)
  exact ⟨F,hF,hc,ha, fun g i j => h ⟨(g,i,j), rfl⟩⟩

end Models

section
variable {F H : Type} [Field F] [Group H] [Algebra F k]
  {I : Type} [Countable F] [Countable I]
  [Module F M] [IsScalarTower F k M]
omit [Finite G] in
lemma smallRep (e : H ≃* G) (b : Module.Basis I k M)
    (coeff : ∀ g i j, b.repr (M.ρ g (b i)) j ∈ Set.range (algebraMap F k)) :
    ∃ (N : Rep.{0} F H) (j : N →ₗ[F] M), Countable N ∧ IsBaseChange k j ∧
      ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v) := by
  classical
  let j := Finsupp.linearCombination F (⇑b)
  have inj : Function.Injective j := b.linearIndependent.restrict_scalars' F
  have step (g : H) (i : I) : M.ρ (e g) (b i) ∈ j.range := by
    choose c hc using coeff (e g) i
    let v := M.ρ (e g) (b i)
    have dec := b.linearCombination_repr v
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at dec
    apply (show v ∈ j.range from ?_)
    rw [← dec]
    refine Submodule.sum_mem _ fun a _ => ?_
    refine ⟨Finsupp.single a (c a),?_⟩
    rw [show j = Finsupp.linearCombination F (⇑b) from rfl, Finsupp.linearCombination_single,
        ← IsScalarTower.algebraMap_smul k (c a), hc]
  have stab (g : H) (v : I →₀ F) : M.ρ (e g) (j v) ∈ j.range := by
    rw [show j = Finsupp.linearCombination F (⇑b) from rfl, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [← IsScalarTower.algebraMap_smul k, map_smul, IsScalarTower.algebraMap_smul]
    exact j.range.smul_mem _ (step g i)
  let B := LinearEquiv.ofInjective j inj
  let A (g : H) : Module.End F (I →₀ F) :=
    B.symm.toLinearMap.comp ((((M.ρ (e g)).restrictScalars F).comp j).codRestrict j.range (stab g))
  have act (g : H) (v) : j (A g v) = M.ρ (e g) (j v) :=
    congrArg Subtype.val (B.apply_symm_apply ⟨_,stab g v⟩)
  let R : Representation F H (I →₀ F) :=
    { toFun := A
      map_one' := by
        apply LinearMap.ext
        intro v
        apply inj
        rw [act,map_one,map_one]
        rfl
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        apply inj
        rw [act,Module.End.mul_apply,act,act,map_mul,map_mul,Module.End.mul_apply] }
  exact ⟨Rep.of R,j,(inferInstance : Countable (I →₀ F)),IsBaseChange.of_basis F b,act⟩
end

/- Linear algebra for extending scalars. Test independence by extending
   coordinate maps, and generate kernels using a generalized inverse. -/
section
variable {F : Type} [Field F] [Algebra F k]
  {X Y Z : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]
  {A B C : Type*} [AddCommGroup A] [Module k A] [Module F A] [IsScalarTower F k A]
    [AddCommGroup B] [Module k B] [Module F B] [IsScalarTower F k B]
    [AddCommGroup C] [Module k C] [Module F C] [IsScalarTower F k C]
  {j : X →ₗ[F] A} {l : Y →ₗ[F] B} {r : Z →ₗ[F] C}

lemma pull_fin (hj : IsBaseChange k j) (V : Submodule k A) [Module.Finite k V] :
    Module.Finite F ((V.restrictScalars F).comap j) := by
  let W := (V.restrictScalars F).comap j
  let b := Module.Basis.ofVectorSpace F W
  let I := Module.Basis.ofVectorSpaceIndex F W
  let a : Module.Basis I k (I →₀ k) := Finsupp.basisSingleOne
  obtain ⟨t,ht⟩ := W.subtype.exists_leftInverse_of_injective (by simp)
  let f := hj.lift ((b.constr F (⇑a)).comp t)
  have h (i : I) : f (j (b i)) = a i := by
    rw [IsBaseChange.lift_eq,LinearMap.comp_apply]
    have ht' : t ↑(b i) = b i := DFunLike.congr_fun ht (b i)
    rw [ht',Module.Basis.constr_basis]
  let v : I → V := fun i => ⟨j (b i), (b i).property⟩
  have li : LinearIndependent k v := by
    apply LinearIndependent.of_comp (f.comp V.subtype)
    rw [show (f.comp V.subtype) ∘ v = ⇑a from funext h]
    exact a.linearIndependent
  have : Finite I := li.finite
  exact Module.Finite.of_basis b

omit [Module F B] [IsScalarTower F k B] in
lemma bc_ext (hj : IsBaseChange k j) {f g : A →ₗ[k] B} (h : ∀ x, f (j x) = g (j x)) :
    f = g := by
  apply LinearMap.ext
  intro a
  induction a using hj.inductionOn with
  | zero => simp
  | tmul x => exact h x
  | smul t a ha => rw [map_smul,map_smul,ha]
  | add a b ha hb => rw [map_add,map_add,ha,hb]

lemma bc_kernel (hj : IsBaseChange k j) (hl : IsBaseChange k l)
    (f : X →ₗ[F] Y) (g : A →ₗ[k] B) (comm : ∀ x, g (j x) = l (f x))
    (P : A → Prop) (hs : ∀ (a : k) x, P x → P (a • x)) (ha : ∀ x y, P x → P y → P (x+y))
    (hp : ∀ x, f x = 0 → P (j x)) (x : A) (hx : g x = 0) : P x := by
  obtain ⟨t,ht⟩ := split_linear f
  let T := hl.lift (j.comp t)
  suffices ∀ y, P (y - T (g y)) by simpa [hx] using this x
  intro y
  induction y using hj.inductionOn with
  | zero => simpa using hp 0 (map_zero _)
  | tmul z =>
    rw [comm,IsBaseChange.lift_eq,LinearMap.comp_apply,← map_sub]
    exact hp _ (by rw [map_sub,ht,sub_self])
  | smul t y ih => rw [map_smul,map_smul,← smul_sub]; exact hs _ _ ih
  | add a b ia ib => rw [map_add,map_add,add_sub_add_comm]; exact ha _ _ ia ib
end

section
variable {F H : Type} [Field F] [Group H] [Algebra F k]
  {N : Rep.{0} F H} {M : Rep.{w} k G} [Module F M] [IsScalarTower F k M]
  (e : H ≃* G) (j : N →ₗ[F] M)

lemma bcC (hj : IsBaseChange k j) (n : ℕ) :
    ∃ f : Cochain N n →ₗ[F] Cochain M n, IsBaseChange k f ∧
    ∀ c x, f c x = j (c (e.symm ∘ x)) := by
  let L : Cochain N n ≃ₗ[F] ((Fin n → G) → N) :=
    { toFun := fun c x => c (e.symm ∘ x)
      invFun := fun c x => c (e ∘ x)
      left_inv := fun c => by funext x; simp [Function.comp_def]
      right_inv := fun c => by funext x; simp [Function.comp_def]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨_, IsBaseChange.comp_equiv L _ (hj.finitePow (Fin n → G)),fun _ _ => rfl⟩

omit [Finite G] in
lemma bcD (he : ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v)) (n : ℕ)
    (c : Cochain N n) (x : Fin (n+1) → G) :
    j (d N n c (e.symm ∘ x)) = d M n (fun z => j (c (e.symm ∘ z))) x := by
  change j ((d N n).hom c (e.symm ∘ x)) = (d M n).hom _ x
  simp only [d_hom_apply,map_add,map_sum,map_smul,he,Function.comp_apply,
    MulEquiv.apply_symm_apply,← IsScalarTower.algebraMap_smul k, map_pow,map_neg,map_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.comp_contractNth (· * ·) (· * ·) (map_mul e.symm)]

lemma bcBound (hj : IsBaseChange k j)
    (he : ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v)) (n : ℕ)
    (h : ∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
      ∀ c : Cochain M (n+1), IsCocycle M (n+1) c → ∃ b, c - d M n b ∈ V) :
    ∃ V : Submodule F (Cochain N (n+1)), Module.Finite F V ∧
      ∀ c : Cochain N (n+1), IsCocycle N (n+1) c → ∃ b, c - d N n b ∈ V := by
  obtain ⟨V,hV,h⟩ := h
  obtain ⟨i,hi,ie⟩ := bcC e j hj n
  obtain ⟨l,hl,le⟩ := bcC e j hj (n+1)
  have commute (x : Cochain N n) : l (d N n x) = d M n (i x) := by
    funext y
    rw [le,bcD e j he]
    simp_rw [show (fun z => j (x (e.symm ∘ z))) = i x from (funext (ie x)).symm]
  obtain ⟨t,ht⟩ := split_linear (d N n).hom
  let P := (LinearMap.id - (d N n).hom.comp t : Module.End F (Cochain N (n+1)))
  let L := hl.lift (l.comp P)
  have kill : L.comp (d M n).hom = 0 := by
    apply bc_ext hi
    intro x
    change L (d M n (i x)) = 0
    rw [← commute,IsBaseChange.lift_eq,LinearMap.comp_apply]
    change l (d N n x - d N n (t (d N n x))) = 0
    have eq : d N n (t (d N n x)) = d N n x := ht x
    rw [eq,sub_self,map_zero]
  have hh : Module.Finite k (V.map L) := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hV).map L)
  refine ⟨_,pull_fin hl (V.map L),fun c hc => ?_⟩
  have closed : IsCocycle M (n+1) (l c) := by
    funext y
    rw [show l c = fun x => j (c (e.symm ∘ x)) from funext (le c),← bcD e j he]
    rw [show d N (n+1) c = 0 from hc]
    exact map_zero j
  obtain ⟨a,ha⟩ := h _ closed
  refine ⟨t c,l c - d M n a,ha,?_⟩
  rw [map_sub,IsBaseChange.lift_eq,LinearMap.comp_apply,show L (d M n a) = 0 from DFunLike.congr_fun kill a,sub_zero]
  rfl

lemma c_kernel (hj : IsBaseChange k j)
    (he : ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v)) (n : ℕ)
    (P : Cochain M n → Prop)
    (hs : ∀ (a : k) c, P c → P (a • c)) (ha : ∀ c d, P c → P d → P (c+d))
    (hp : ∀ c, IsCocycle N n c → P (fun z => j (c (e.symm ∘ z)))) (c : Cochain M n)
    (hc : IsCocycle M n c) : P c := by
  obtain ⟨i,hi,ie⟩ := bcC e j hj n
  obtain ⟨l,hl,le⟩ := bcC e j hj (n+1)
  refine bc_kernel hi hl (d N n).hom (d M n).hom ?_ P hs ha ?_ c hc
  · intro x
    funext y
    change d M n (i x) y = l (d N n x) y
    rw [le,bcD e j he, show i x = _ from funext (ie x)]
  · intro x hx
    rw [show i x = _ from funext (ie x)]
    exact hp x hx

lemma bcAcyclic (hj : IsBaseChange k j)
    (he : ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v)) (h : HasNoTateCohomology N) :
    HasNoTateCohomology M := by
  rintro (_|n) c hn hc
  · omega
  apply c_kernel e j hj he (n+1) (IsCoboundary M (n+1)) _ _ _ c hc
  · rintro a c ⟨b,rfl⟩
    exact ⟨a • b, map_smul _ _ _⟩
  · rintro c d' ⟨b,rfl⟩ ⟨b',rfl⟩
    exact ⟨b + b',map_add _ _ _⟩
  · intro x hx
    obtain ⟨b,hb⟩ := h _ x hn hx
    exact ⟨fun z => j (b (e.symm ∘ z)),funext fun z => by rw [← bcD e j he,hb]⟩

omit [Finite G] in
lemma bcClosed (he : ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v)) {n : ℕ}
    {c : Cochain N n} (hc : IsCocycle N n c) :
    IsCocycle M n (fun x => j (c (e.symm ∘ x))) := by
  funext x
  rw [← bcD e j he, show d N n c = 0 from hc]
  exact map_zero j

omit [Finite G] in
lemma bcCup (he : ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v))
    {n r : ℕ} (hr : r ≤ n) (a : (Fin (n-r) → H) → F) (g : Cochain N r) (x : Fin n → G) :
    j (cup N n r hr a g (e.symm ∘ x)) =
      cup M n r hr (fun y => algebraMap F k (a (e.symm ∘ y)))
        (fun y => j (g (e.symm ∘ y))) x := by
  simp only [cup, map_smul,he, IsScalarTower.algebraMap_smul]
  simp only [map_list_prod,List.map_ofFn,Function.comp_def,MulEquiv.apply_symm_apply]

lemma bcGen (hj : IsBaseChange k j)
    (he : ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v)) (h : HasFiniteCohomologyGenerators N) :
    HasFiniteCohomologyGenerators M := by
  classical
  obtain ⟨m,r,u,hu,Hg⟩ := h
  let g : ∀ i, Cochain M (r i) := fun i z => j (u i (e.symm ∘ z))
  refine ⟨m,r,g,fun i => ⟨(hu i).1,bcClosed e j he (hu i).2⟩,?_⟩
  rintro (_|n) c hn hc
  · omega
  let A := ∀ i : Fin m, (Fin (n+1 - r i) → G) → k
  let L : A →ₗ[k] Cochain M (n+1) :=
    { toFun := fun a => ∑ i, if h : r i ≤ n+1 then cup M (n+1) (r i) h (a i) (g i) else 0
      map_add' := by
        intro a b
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split
        · funext x
          apply add_smul
        · simp
      map_smul' := by
        intro a b
        simp only [RingHom.id_apply,Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split
        · funext x
          apply mul_smul
        · simp }
  let P (c : Cochain M (n+1)) := ∃ a : A,
    (∀ i, IsCocycle (Rep.trivial k G k) (n+1-r i) (a i)) ∧
      ∃ b, d M n b = c - L a
  change P c
  refine c_kernel e j hj he _ P ?_ ?_ ?_ c hc
  · rintro t y ⟨a,ha,b,hb⟩
    refine ⟨t • a,fun i => ?_,t • b,?_⟩
    · change d (Rep.trivial k G k) (n+1-r i) (t • a i) = 0
      rw [map_smul,show d (Rep.trivial k G k) (n+1-r i) (a i) = 0 from ha i,smul_zero]
    · rw [map_smul,hb,smul_sub,map_smul]
  · rintro x y ⟨a,ha,b,hb⟩ ⟨a',ha',b',hb'⟩
    refine ⟨a+a',fun i => ?_,b+b',?_⟩
    · change d (Rep.trivial k G k) (n+1-r i) (a i + a' i) = 0
      rw [map_add,show d (Rep.trivial k G k) _ (a i) = 0 from ha i,
        show d (Rep.trivial k G k) _ (a' i) = 0 from ha' i,add_zero]
    · rw [map_add,hb,hb',map_add,add_sub_add_comm]
  · intro x hx
    obtain ⟨a,ha,b,hb⟩ := Hg _ x hn hx
    let a' : A := fun i z => algebraMap F k (a i (e.symm ∘ z))
    refine ⟨a',fun i => ?_, fun z => j (b (e.symm ∘ z)),?_⟩
    · exact bcClosed (N := Rep.trivial F H F) (M := Rep.trivial k G k) e
        (Algebra.linearMap F k) (fun _ _ => rfl) (ha i)
    · funext z
      rw [← bcD e j he,hb,Pi.sub_apply,map_sub,Pi.sub_apply,Finset.sum_apply,map_sum]
      congr 1
      dsimp only [L,LinearMap.coe_mk,AddHom.coe_mk]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      split
      · exact bcCup e j he _ (a i) (u i) z
      · exact map_zero j

/- Realize intermediate objects in the required universe. Only the
   nonzero case needs this construction, when the field fits by scalar
   multiplication on a nonzero vector. -/
omit [Finite G] in
lemma actBig {X : Type w} [AddCommGroup X] [Module k X] [Module F X]
    [IsScalarTower F k X] (i : N →ₗ[F] X) (hi : IsBaseChange k i) :
    ∃ R : Representation k G X, ∀ g v, i (N.ρ g v) = R (e g) (i v) := by
  let A (g : G) := hi.lift (i.comp (N.ρ (e.symm g)))
  have act (g : G) (v : N) : A g (i v) = i (N.ρ (e.symm g) v) := hi.lift_eq _ _
  let R : Representation k G X :=
    { toFun := A
      map_one' := by
        apply bc_ext hi
        intro v
        change A 1 (i v) = i v
        rw [act, map_one, map_one, Module.End.one_apply]
      map_mul' := by
        intro g h
        apply bc_ext hi
        intro v
        change A (g * h) (i v) = A g (A h (i v))
        rw [act,act,act,map_mul,map_mul,Module.End.mul_apply] }
  refine ⟨R,?_⟩
  intro g v
  change i (N.ρ g v) = A (e g) (i v)
  rw [act,MulEquiv.symm_apply_apply]

omit [Finite G] in
lemma modelBig (F : Type) [Field F] [Algebra F k] [Small.{w} k] (I : Type) :
    ∃ (X : Type w) (_ : AddCommGroup X) (_ : Module k X) (_ : Module F X)
      (_ : IsScalarTower F k X), Nonempty (Module.Basis I k X) := by
  obtain ⟨X,⟨q⟩⟩ : ∃ X : Type w, Nonempty (X ≃ (I →₀ k)) :=
    ⟨Shrink.{w} (I →₀ k),⟨(equivShrink _).symm⟩⟩
  let _ : AddCommGroup X := q.addCommGroup
  let _ : Module k X := q.module k
  let _ : Module F X := Module.compHom X (algebraMap F k)
  let _ : IsScalarTower F k X := IsScalarTower.of_compHom F k X
  let a : Module.Basis I k X := Finsupp.basisSingleOne.map (q.linearEquiv k).symm
  exact ⟨X,‹AddCommGroup X›,‹Module k X›,‹Module F X›,‹IsScalarTower F k X›,⟨a⟩⟩

omit [Finite G] in
lemma makeBig [Small.{w} k] (N : Rep.{0} F H) :
    ∃ (M : Rep.{w} k G) (_ : Module F M) (_ : IsScalarTower F k M) (j : N →ₗ[F] M),
      IsBaseChange k j ∧ ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v) := by
  let b := Module.Basis.ofVectorSpace F N
  let I := Module.Basis.ofVectorSpaceIndex F N
  obtain ⟨X,ag,m,m',s,⟨a⟩⟩ := modelBig.{u,w} (k := k) F I
  let i := (Finsupp.linearCombination F (⇑a)).comp b.repr.toLinearMap
  have hi : IsBaseChange k i := IsBaseChange.comp_equiv b.repr _ (IsBaseChange.of_basis F a)
  obtain ⟨R,act⟩ := actBig (N := N) e i hi
  exact ⟨Rep.of R,m',s,i,hi,act⟩

omit [Finite G] in
lemma bigHom {N' : Rep.{0} F H} {M' : Rep.{w} k G} [Module F M'] [IsScalarTower F k M']
    {j : N →ₗ[F] M} {l : N' →ₗ[F] M'} (hj : IsBaseChange k j)
    (h : ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v))
    (h' : ∀ g v, l (N'.ρ g v) = M'.ρ (e g) (l v))
    (f : N ⟶ N') : ∃ f' : M ⟶ M', ∀ x, f'.hom (j x) = l (f.hom x) := by
  let L := hj.lift (l.comp f.hom.toLinearMap)
  have H (x : N) : L (j x) = l (f.hom x) := hj.lift_eq _ _
  refine ⟨Rep.ofHom { toLinearMap := L, isIntertwining' := ?_ },H⟩
  intro g
  obtain ⟨g,rfl⟩ := e.surjective g
  apply bc_ext hj
  intro x
  simp only [LinearMap.comp_apply,← h,H, Rep.hom_comm_apply,h']

omit [Finite G] in
lemma bigSES {X Y Z : Rep.{0} F H} {A B C : Rep.{w} k G}
    [Module F A] [IsScalarTower F k A] [Module F B] [IsScalarTower F k B]
    [Module F C] [IsScalarTower F k C]
    {i : X →ₗ[F] A} {l : Y →ₗ[F] B} {r : Z →ₗ[F] C}
    (hi : IsBaseChange k i) (hl : IsBaseChange k l) (hr : IsBaseChange k r)
    (u : ∀ g v, i (X.ρ g v) = A.ρ (e g) (i v))
    (v : ∀ g x, l (Y.ρ g x) = B.ρ (e g) (l x))
    (w : ∀ g x, r (Z.ρ g x) = C.ρ (e g) (r x))
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Function.Injective f.hom) (hg : Function.Surjective g.hom)
    (he : ∀ y, g.hom y = 0 ↔ ∃ x, f.hom x = y) :
    ∃ (a : A ⟶ B) (b : B ⟶ C) (z : a ≫ b = 0), (ShortComplex.mk a b z).ShortExact := by
  obtain ⟨a,ha⟩ := bigHom e hi u v f
  obtain ⟨b,hb⟩ := bigHom e hl v w g
  refine ⟨a,b,mkSE a b ?_ ?_ ?_⟩
  · apply (injective_iff_map_eq_zero a.hom).mpr
    intro x hx
    apply bc_kernel hi hl f.hom.toLinearMap a.hom.toLinearMap ha (fun z => z = 0) _ _ _ _ hx
    · intro t z hz; simp [hz]
    · intro z y hz hy; simp [hz,hy]
    · intro x hx
      rw [hf (show f.hom x = f.hom 0 from hx.trans (map_zero _).symm),map_zero]
  · intro z
    induction z using hr.inductionOn with
    | zero => exact ⟨0,map_zero _⟩
    | tmul z =>
      obtain ⟨y,rfl⟩ := hg z
      exact ⟨l y,hb y⟩
    | smul t z h => obtain ⟨y,rfl⟩ := h; exact ⟨t • y,map_smul _ _ _⟩
    | add z z' h h' =>
      obtain ⟨y,rfl⟩ := h; obtain ⟨y',rfl⟩ := h'
      exact ⟨y+y',map_add _ _ _⟩
  · intro y
    constructor
    · intro h
      apply bc_kernel hl hr g.hom.toLinearMap b.hom.toLinearMap hb
        (fun z => ∃ x, a.hom x = z) _ _ _ _ h
      · rintro t z ⟨x,rfl⟩; exact ⟨t • x,map_smul _ _ _⟩
      · rintro x y ⟨z,rfl⟩ ⟨w,rfl⟩; exact ⟨z+w,map_add _ _ _⟩
      · intro x hx
        obtain ⟨t,rfl⟩ := (he x).mp hx
        exact ⟨i t,ha t⟩
    · rintro ⟨x,rfl⟩
      have hz : b.hom.toLinearMap.comp a.hom.toLinearMap = 0 := by
        apply bc_ext hi
        intro x
        change b.hom (a.hom (i x)) = 0
        rw [ha,hb,(he _).mpr ⟨x,rfl⟩,map_zero]
      exact DFunLike.congr_fun hz x

/- Pull a test class back along extension of scalars by asking for
   membership of every realization. -/
lemma ascend [Small.{w} k]
    (hj : IsBaseChange k j)
    (he : ∀ g v, j (N.ρ g v) = M.ρ (e g) (j v))
    (build : ∀ U : Rep.{0} F H → Prop,
    (∀ X : Rep.{0} F H, Module.Finite F X → U X) →
    (∀ X : Rep.{0} F H, HasNoTateCohomology X → U X) →
    (∀ (X Y : Rep.{0} F H) (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X → U Y → U X) →
    (∀ S : ShortComplex (Rep.{0} F H), S.ShortExact →
      ((U S.X₁ ∧ U S.X₂) → U S.X₃) ∧ ((U S.X₁ ∧ U S.X₃) → U S.X₂) ∧
      ((U S.X₂ ∧ U S.X₃) → U S.X₁)) → U N) :
    InGeneratedStableThickClass M := by
  intro T th fin ac
  let U (N : Rep.{0} F H) : Prop :=
    ∀ (M : Rep.{w} k G) [Module F M] [IsScalarTower F k M] (j : N →ₗ[F] M),
      IsBaseChange k j → (∀ g x, j (N.ρ g x) = M.ρ (e g) (j x)) → T M
  suffices U N from this M j hj he
  apply build U
  · intro X hX A _ _ i hi _
    exact fin A (Module.Finite.of_basis (hi.basis (Module.Basis.ofVectorSpace F X)))
  · intro X hX A _ _ i hi h
    exact ac A (bcAcyclic e i hi h hX)
  · intro X Y f g hfg hy A _ _ i hi ha
    obtain ⟨B,m,t,l,hl,hb⟩ := makeBig.{u,w} (k := k) e Y
    obtain ⟨a,ha'⟩ := bigHom e hi ha hb f
    obtain ⟨b,hb'⟩ := bigHom e hl hb ha g
    apply th.2.1 _ _ _ (hy B l hl hb)
    have ab : a ≫ b = 𝟙 A := by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.toLinearMap_injective
      apply bc_ext hi
      intro x
      change b.hom (a.hom (i x)) = i x
      rw [ha',hb']
      exact congrArg i (DFunLike.congr_fun (congrArg Rep.Hom.hom hfg) x)
    let Z := A.subrepresentation ⊥ (fun _ => bot_le)
    have proj : Projective Z := by
      constructor
      intro X Y f g _
      refine ⟨0,?_⟩
      apply Rep.hom_ext
      ext x
      have hx : x = (0 : Z) := Subtype.ext x.property
      rw [hx]
      exact (map_zero _).trans (map_zero _).symm
    exact ⟨a,b,Z,proj,0,0,by simp [ab]⟩
  · intro S hs
    have inj := (Rep.mono_iff_injective S.f).mp hs.mono_f
    have sur := (Rep.epi_iff_surjective S.g).mp hs.epi_g
    refine ⟨?_,?_,?_⟩
    · rintro ⟨hx,hy⟩ C _ _ r hr hc
      obtain ⟨A,m,t,i,hi,ha⟩ := makeBig.{u,w} (k := k) e S.X₁
      obtain ⟨B,m',t',l,hl,hb⟩ := makeBig.{u,w} (k := k) e S.X₂
      obtain ⟨a,b,z,h⟩ := bigSES e hi hl hr ha hb hc S.f S.g inj sur (readSE S hs)
      exact (th.2.2 _ h).1 ⟨hx A i hi ha, hy B l hl hb⟩
    · rintro ⟨hx,hz⟩ B _ _ l hl hb
      obtain ⟨A,m,t,i,hi,ha⟩ := makeBig.{u,w} (k := k) e S.X₁
      obtain ⟨C,m',t',r,hr,hc⟩ := makeBig.{u,w} (k := k) e S.X₃
      obtain ⟨a,b,z,h⟩ := bigSES e hi hl hr ha hb hc S.f S.g inj sur (readSE S hs)
      exact (th.2.2 _ h).2.1 ⟨hx A i hi ha, hz C r hr hc⟩
    · rintro ⟨hy,hz⟩ A _ _ i hi ha
      obtain ⟨B,m,t,l,hl,hb⟩ := makeBig.{u,w} (k := k) e S.X₂
      obtain ⟨C,m',t',r,hr,hc⟩ := makeBig.{u,w} (k := k) e S.X₃
      obtain ⟨a,b,z,h⟩ := bigSES e hi hl hr ha hb hc S.f S.g inj sur (readSE S hs)
      exact (th.2.2 _ h).2.2 ⟨hy B l hl hb, hz C r hr hc⟩

end

lemma countable_case {p : ℕ} [CharP k p] (hp : p.Prime)
    (small : ∃ S : Set M, S.Countable ∧ Submodule.span k S = ⊤) :
    (H1 → (∃ m : ℕ, ∀ n ≥ m, ∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
      ∀ c : Cochain M (n+1), IsCocycle M (n+1) c → ∃ b, c - d M n b ∈ V) →
      HasFiniteCohomologyGenerators M) ∧
    (H1 → H2 → HasFiniteCohomologyGenerators M → InGeneratedStableThickClass M) := by
  classical
  obtain ⟨I,cI,⟨b⟩⟩ := smallBasis M small
  obtain ⟨F,fF,cF,aF,coeff⟩ := coefficients M b
  let _ : CharP F p := ((algebraMap F k).charP_iff (algebraMap F k).injective p).mpr inferInstance
  obtain ⟨H,⟨eq⟩⟩ : ∃ H : Type, Nonempty (H ≃ G) :=
    ⟨Fin (Nat.card G),⟨(Finite.equivFin G).symm⟩⟩
  have : Finite H := Finite.of_injective eq eq.injective
  let _ : Group H := eq.group
  let e : H ≃* G := eq.mulEquiv
  let _ : Module F M := Module.compHom M (algebraMap F k)
  let _ : IsScalarTower F k M := IsScalarTower.of_compHom F k M
  obtain ⟨N,j,cN,hj,he⟩ := smallRep (F := F) M e b coeff
  have hsmall (h : H1) (hM : ∃ m : ℕ, ∀ n ≥ m, ∃ V : Submodule k (Cochain M (n+1)), Module.Finite k V ∧
      ∀ c : Cochain M (n+1), IsCocycle M (n+1) c → ∃ b, c - d M n b ∈ V) :
      HasFiniteCohomologyGenerators N := by
    obtain ⟨m,hm⟩ := hM
    exact h p hp F H N ⟨m,fun n hn => bcBound e j hj he n (hm n hn)⟩
  refine ⟨fun h hM => bcGen e j hj he (hsmall h hM),?_⟩
  intro h₁ h₂ hM
  by_cases h : Module.Finite k M
  · exact fun _ _ f _ => f M h
  have : Nontrivial M := by
    by_contra! Hs
    exact h inferInstance
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  have : Small.{w} k := small_of_injective (f := fun a : k => a • x) (smul_left_injective k hx)
  have gen := hsmall h₁ ⟨0,fun n _ => bound_of_gen hM n⟩
  exact ascend e j hj he (remove_fixed h₁ h₂ p hp F H N gen)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2305_08580.main := by
  intro h₁ h₂ p hp K L _ _ _ _ X
  constructor
  · intro h
    exact (recover X (fun N s => (countable_case N hp s).1 h₁)
      ⟨0,fun n _ => bound_of_gen h n⟩).2 (fun N s => (countable_case N hp s).2 h₁ h₂)
  · intro h
    exact (recover X (fun N s => (countable_case N hp s).1 h₁) (eventual_of_thick X h)).1

end OMA.R_arxiv_2305_08580_R1
