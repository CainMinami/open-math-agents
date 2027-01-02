import OMAStatements.S_arxiv_2407_09636
import Mathlib

-- Reduction arxiv-2407.09636.R1 of Bounding the degree of generic sharp transitivity
-- Credit: @MonMothma1ABY

open FirstOrder
open OMA.S_arxiv_2407_09636
universe u v w

namespace OMA.R_arxiv_2407_09636_R1

variable {L : FirstOrder.Language.{u,v}} {M : Type w} [L.Structure M] {X G : Type w} [Group G]
variable {t : ℕ} {J : InterpretedSort L M X} {I : InterpretedSort L M G}
variable {ρ : G →* Equiv.Perm X}

/- The three questions of Altınel and Wiscons, §1.1, for small permutation actions.
D n is a Boolean algebra of predicates on n-tuples. It has finite rank,
countable compactness, parameters, substitution, projection and orbit comparison.
A finite base codes each group element by the image of that base.
Comparing tuples with one more coordinate then recovers the action.

H1 asks for some base of length t. The base need not be specified in advance.
The final three common conditions on a express independent movement of each
entry, permutation symmetry, and the fact that all length-t bases lie in its orbit.
We prove these conditions during descent.
-/
def H1 : Prop := ∀ (X : Type) (G : Subgroup (Equiv.Perm X)) (D : ∀ n, Set (Set (Fin n → X))),
  (∀ n, (Set.univ ∈ D n) ∧ (∀ S ∈ D n, Sᶜ ∈ D n) ∧
    (∀ S ∈ D n, ∀ T ∈ D n, S ∩ T ∈ D n) ∧
    (∀ a : Fin n → X, {z | ∃ g : G, ∀ i, g.val (a i) = z i} ∈ D n) ∧
    (∃ k, ¬ RankAtLeast (D n) (k+1) Set.univ) ∧
    (∀ s : ℕ → Set (Fin n → X), (∀ i, s i ∈ D n) →
      (∀ u : Finset ℕ, ∃ z, ∀ i ∈ u, z ∈ s i) → ∃ z, ∀ i, z ∈ s i)) →
  (∀ x : X, {z | z 0 = x} ∈ D 1) →
  (∀ n m (f : Fin n → Fin m), ∀ S ∈ D n, {z | z ∘ f ∈ S} ∈ D m) →
  (∀ n m, ∀ S ∈ D (n+m), {z | ∃ b : Fin m → X, Fin.append z b ∈ S} ∈ D n) →
  (∀ n, {z : Fin (n+n) → X | ∃ g : G, ∀ i : Fin n,
    g.val (z (Fin.castAdd n i)) = z (Fin.natAdd n i)} ∈ D (n+n)) →
  (∀ x y, ∃ g : G, g.val x = y) →
  ∀ r t : ℕ, 1 ≤ r → r+2 ≤ t → RankAtLeast (D 1) r Set.univ →
  ¬ RankAtLeast (D 1) (r+1) Set.univ →
  ∀ a : Fin t → X, (∃ k, RankAtLeast (D t) k Set.univ ∧
    ¬ RankAtLeast (D t) k {b | ¬∃ g : G, ∀ i, g.val (a i) = b i}) →
  (∀ i, ∃ g : G, (∀ j, j ≠ i → g.val (a j) = a j) ∧ g.val (a i) ≠ a i) →
  (∀ σ : Equiv.Perm (Fin t), ∃ g : G, ∀ i, g.val (a i) = a (σ i)) →
  (∀ y : Fin t → X, (∀ g : G, (∀ i, g.val (y i) = y i) → g = 1) →
    ∃ g : G, ∀ i, g.val (a i) = y i) →
  (∃ m, ∃ b : Fin m → X, ∀ g : G, (∀ i, g.val (b i) = b i) → g = 1) →
  ∃ y : Fin t → X, ∀ g : G, (∀ i, g.val (y i) = y i) → g = 1

-- H2 asks for the degree bound when the pointwise stabilizer is trivial.
def H2 : Prop := ∀ (X : Type) (G : Subgroup (Equiv.Perm X)) (D : ∀ n, Set (Set (Fin n → X))),
  (∀ n, (Set.univ ∈ D n) ∧ (∀ S ∈ D n, Sᶜ ∈ D n) ∧
    (∀ S ∈ D n, ∀ T ∈ D n, S ∩ T ∈ D n) ∧
    (∀ a : Fin n → X, {z | ∃ g : G, ∀ i, g.val (a i) = z i} ∈ D n) ∧
    (∃ k, ¬ RankAtLeast (D n) (k+1) Set.univ) ∧
    (∀ s : ℕ → Set (Fin n → X), (∀ i, s i ∈ D n) →
      (∀ u : Finset ℕ, ∃ z, ∀ i ∈ u, z ∈ s i) → ∃ z, ∀ i, z ∈ s i)) →
  (∀ x : X, {z | z 0 = x} ∈ D 1) →
  (∀ n m (f : Fin n → Fin m), ∀ S ∈ D n, {z | z ∘ f ∈ S} ∈ D m) →
  (∀ n m, ∀ S ∈ D (n+m), {z | ∃ b : Fin m → X, Fin.append z b ∈ S} ∈ D n) →
  (∀ n, {z : Fin (n+n) → X | ∃ g : G, ∀ i : Fin n,
    g.val (z (Fin.castAdd n i)) = z (Fin.natAdd n i)} ∈ D (n+n)) →
  (∀ x y, ∃ g : G, g.val x = y) →
  ∀ r t : ℕ, 1 ≤ r → r+2 ≤ t → RankAtLeast (D 1) r Set.univ →
  ¬ RankAtLeast (D 1) (r+1) Set.univ →
  ∀ a : Fin t → X, (∃ k, RankAtLeast (D t) k Set.univ ∧
    ¬ RankAtLeast (D t) k {b | ¬∃ g : G, ∀ i, g.val (a i) = b i}) →
  (∀ i, ∃ g : G, (∀ j, j ≠ i → g.val (a j) = a j) ∧ g.val (a i) ≠ a i) →
  (∀ σ : Equiv.Perm (Fin t), ∃ g : G, ∀ i, g.val (a i) = a (σ i)) →
  (∀ y : Fin t → X, (∀ g : G, (∀ i, g.val (y i) = y i) → g = 1) →
    ∃ g : G, ∀ i, g.val (a i) = y i) →
  (∀ g : G, (∀ i, g.val (a i) = a i) → g = 1) → t = r+2

-- H3 asks for projective coordinates at the sharp extremal degree.
-- The proof below recovers surjectivity from inclusion alone.
def H3 : Prop := ∀ (X : Type) (G : Subgroup (Equiv.Perm X)) (D : ∀ n, Set (Set (Fin n → X))),
  (∀ n, (Set.univ ∈ D n) ∧ (∀ S ∈ D n, Sᶜ ∈ D n) ∧
    (∀ S ∈ D n, ∀ T ∈ D n, S ∩ T ∈ D n) ∧
    (∀ a : Fin n → X, {z | ∃ g : G, ∀ i, g.val (a i) = z i} ∈ D n) ∧
    (∃ k, ¬ RankAtLeast (D n) (k+1) Set.univ) ∧
    (∀ s : ℕ → Set (Fin n → X), (∀ i, s i ∈ D n) →
      (∀ u : Finset ℕ, ∃ z, ∀ i ∈ u, z ∈ s i) → ∃ z, ∀ i, z ∈ s i)) →
  (∀ x : X, {z | z 0 = x} ∈ D 1) →
  (∀ n m (f : Fin n → Fin m), ∀ S ∈ D n, {z | z ∘ f ∈ S} ∈ D m) →
  (∀ n m, ∀ S ∈ D (n+m), {z | ∃ b : Fin m → X, Fin.append z b ∈ S} ∈ D n) →
  (∀ n, {z : Fin (n+n) → X | ∃ g : G, ∀ i : Fin n,
    g.val (z (Fin.castAdd n i)) = z (Fin.natAdd n i)} ∈ D (n+n)) →
  (∀ x y, ∃ g : G, g.val x = y) →
  ∀ r t : ℕ, 1 ≤ r → r+2 ≤ t → RankAtLeast (D 1) r Set.univ →
  ¬ RankAtLeast (D 1) (r+1) Set.univ →
  ∀ a : Fin t → X, (∃ k, RankAtLeast (D t) k Set.univ ∧
    ¬ RankAtLeast (D t) k {b | ¬∃ g : G, ∀ i, g.val (a i) = b i}) →
  (∀ i, ∃ g : G, (∀ j, j ≠ i → g.val (a j) = a j) ∧ g.val (a i) ≠ a i) →
  (∀ σ : Equiv.Perm (Fin t), ∃ g : G, ∀ i, g.val (a i) = a (σ i)) →
  (∀ y : Fin t → X, (∀ g : G, (∀ i, g.val (y i) = y i) → g = 1) →
    ∃ g : G, ∀ i, g.val (a i) = y i) →
  (∀ g : G, (∀ i, g.val (a i) = a i) → g = 1) → t = r+2 →
  ∃ (F : Type) (_ : Field F), IsAlgClosed F ∧
  ∃ e : X ≃ Projectivization F (Fin (r+1) → F),
    ∀ g : G, e.permCongrHom g.val ∈ ProjectiveLinearGroup F r

section Basic
variable {Y : Type w} {D : Set Y → Prop} {S T : Set Y} {k : ℕ}

lemma monoR (h : RankAtLeast D k S) (hs : S ⊆ T) : RankAtLeast D k T := by
  cases k with
  | zero => exact Set.Nonempty.mono hs h
  | succ k =>
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, fun i => ⟨(h i).1.trans hs, (h i).2⟩⟩

lemma nonemptyR (h : RankAtLeast D k S) : S.Nonempty := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a, _, h⟩ := h
    exact (ih (h 0).2.2).mono (h 0).1
end Basic

section Basic
variable {Y : Type w} {D : Set Y → Prop} {S T : Set Y} {k : ℕ}

lemma subR (di : ∀ {U V}, D U → D V → D (U ∩ V))
    (dc : ∀ {U}, D U → D Uᶜ) (dt : D T) (h : RankAtLeast D k S) :
    RankAtLeast D k (S ∩ T) ∨ RankAtLeast D k (S ∩ Tᶜ) := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := h
    by_cases ht : x ∈ T
    · exact Or.inl ⟨x,hx,ht⟩
    · exact Or.inr ⟨x,hx,ht⟩
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := h
    have aux (U : Set Y) (du : D U) (hinf : {i | RankAtLeast D k (a i ∩ U)}.Infinite) :
        RankAtLeast D (k+1) (S ∩ U) := by
      let f := hinf.natEmbedding _
      refine ⟨fun i => a (f i) ∩ U, fun i j hij => ?_,
        fun i => ⟨Set.inter_subset_inter (h (f i)).1 (Set.Subset.refl _), di (h (f i)).2.1 du, (f i).property⟩⟩
      exact (ha (fun e => hij (f.injective (Subtype.ext e)))).mono
        Set.inter_subset_left Set.inter_subset_left
    have inf : ({i | RankAtLeast D k (a i ∩ T)} ∪ {i | RankAtLeast D k (a i ∩ Tᶜ)}).Infinite :=
      Set.infinite_univ.mono fun i _ => ih (h i).2.2
    exact (Set.infinite_union.mp inf).imp (aux T dt) (aux Tᶜ (dc dt))
end Basic

-- A relation that covers the source and determines its input from its output
-- transfers rank, provided the images of definable sets are definable.
section Transfer
variable {Y Z : Type*} {D : Set Y → Prop} {E : Set Z → Prop} {S : Set Y} {T : Set Z} {k : ℕ}
lemma rankViaRelation (R : Y → Z → Prop)
    (hdef : ∀ B, D B → E {y | y ∈ T ∧ ∃ x ∈ B, R x y})
    (htot : ∀ x ∈ S, ∃ y ∈ T, R x y)
    (hinj : ∀ x ∈ S, ∀ x' ∈ S, ∀ y, R x y → R x' y → x = x')
    (h : RankAtLeast D k S) : RankAtLeast E k T := by
  suffices ∀ A ⊆ S, RankAtLeast D k A → RankAtLeast E k {y | y ∈ T ∧ ∃ x ∈ A, R x y} from
    monoR (this S Set.Subset.rfl h) fun _ hy => hy.1
  clear h
  induction k with
  | zero =>
    intro A ha hA
    obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hy, hr⟩ := htot x (ha hx)
    exact ⟨y, hy, x, hx, hr⟩
  | succ k ih =>
    rintro A hA ⟨a, ha, h⟩
    refine ⟨fun i => {y | y ∈ T ∧ ∃ x ∈ a i, R x y}, ?_, fun i =>
      ⟨?_, hdef _ (h i).2.1, ih _ ((h i).1.trans hA) (h i).2.2⟩⟩
    · intro i j hij
      rw [Set.disjoint_left]
      rintro y ⟨_,x,hx,hxy⟩ ⟨_,z,hz,hzy⟩
      have he := hinj x (hA ((h i).1 hx)) z (hA ((h j).1 hz)) y hxy hzy
      subst z
      exact Set.disjoint_left.mp (ha hij) hx hz
    · rintro y ⟨hy,x,hx,hxy⟩
      exact ⟨hy,x,(h i).1 hx,hxy⟩
end Transfer

section Definability
variable {S T : Set (Fin t → X)}

lemma allDef (J : InterpretedSort L M X) (t : ℕ) :
    IsDefinablePower J (Set.univ : Set (Fin t → X)) := by
  let A (i : Fin t) := {z : Fin t × Fin J.arity → M | (fun j => z (i,j)) ∈ J.domain}
  have hA : ∀ i, Set.univ.Definable L (A i) :=
    fun i => Set.Definable.preimage_comp (fun j => (i,j)) J.definableDomain
  unfold IsDefinablePower
  convert! Set.definable_iInter_of_finite hA using 1
  ext z
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨a,ha,_⟩ i
    change (fun j => z (i,j)) ∈ J.domain
    simpa only [← ha] using (a i).property
  · intro hz
    exact ⟨fun i => ⟨fun j => z (i,j), hz i⟩, fun _ _ => rfl, trivial⟩

lemma sameRep (a b : Fin t → J.domain)
    (h : ∀ i j, (a i).val j = (b i).val j) : a = b :=
  funext fun i => Subtype.ext (funext (h i))

lemma interDef (hs : IsDefinablePower J S) (ht : IsDefinablePower J T) :
    IsDefinablePower J (S ∩ T) := by
  unfold IsDefinablePower at *
  convert! hs.inter ht using 1
  ext z
  constructor
  · rintro ⟨a,ha,hs',ht'⟩
    exact ⟨⟨a,ha,hs'⟩,⟨a,ha,ht'⟩⟩
  · rintro ⟨⟨a,ha,hs'⟩,⟨b,hb,ht'⟩⟩
    have : a = b := sameRep _ _ fun i j => (ha i j).trans (hb i j).symm
    subst b
    exact ⟨a,ha,hs',ht'⟩

lemma complDef (hs : IsDefinablePower J S) : IsDefinablePower J Sᶜ := by
  have hu := allDef J t
  unfold IsDefinablePower at *
  convert! hu.sdiff hs using 1
  ext z
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨⟨a,ha,trivial⟩, ?_⟩
    rintro ⟨b,hb,hb'⟩
    have : a = b := sameRep _ _ fun i j => (ha i j).trans (hb i j).symm
    subst b
    exact h hb'
  · rintro ⟨⟨a,ha,_⟩,h⟩
    exact ⟨a,ha,fun h' => h ⟨a,ha,h'⟩⟩

lemma cylDef (i : Fin t) (hs : IsDefinablePower J S) :
    IsDefinablePower J {b | ∃ a ∈ S, ∀ j, j ≠ i → a j = b j} := by
  let f : ({j : Fin t // j ≠ i} × Fin J.arity) → (Fin t × Fin J.arity) :=
    fun p => (p.1.val,p.2)
  have hu := allDef J t
  unfold IsDefinablePower at *
  convert! hu.inter ((hs.image_comp f).preimage_comp f) using 1
  ext z
  constructor
  · rintro ⟨b,hb,a,ha,h⟩
    obtain ⟨c,hc⟩ := J.onto (a i)
    let d : Fin t → J.domain := fun j => if j = i then c else b j
    refine ⟨⟨b,hb,trivial⟩, (fun p => (d p.1).val p.2), ⟨d,fun _ _ => rfl,?_⟩,?_⟩
    · have he : (fun j => J.decode (d j)) = a := by
        funext j
        by_cases hj : j = i
        · simpa [d, hj] using hc
        · simpa [d,hj] using (h j hj).symm
      rw [he]
      exact ha
    · funext p
      simpa [f,d,p.1.property] using hb p.1.val p.2
  · rintro ⟨⟨b,hb,_⟩,w,⟨a,ha,h⟩,hw⟩
    refine ⟨b,hb, _, h, fun j hj => ?_⟩
    apply congrArg J.decode
    apply Subtype.ext
    funext k
    exact (ha j k).trans ((congrFun hw (⟨j,hj⟩,k)).trans (hb j k).symm)

lemma reindexDef (f : Fin t → Fin t) (hs : IsDefinablePower J S) :
    IsDefinablePower J {b | b ∘ f ∈ S} := by
  have hu := allDef J t
  unfold IsDefinablePower at *
  convert! hu.inter (hs.preimage_comp (fun p : Fin t × Fin J.arity => (f p.1,p.2))) using 1
  ext z
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨⟨b,hb,trivial⟩, b ∘ f,fun i j => hb (f i) j,h⟩
  · rintro ⟨⟨b,hb,_⟩,a,ha,h⟩
    have : a = b ∘ f := sameRep _ _ fun i j => (ha i j).trans (hb (f i) j).symm
    subst a
    exact ⟨b,hb,h⟩

lemma constDef {α : Type} (k : α) (m : M) :
    (Set.univ : Set M).Definable L {z : α → M | z k = m} := by
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨(FirstOrder.Language.Term.var (.inr k)).equal (.var (.inl ⟨m,trivial⟩)), ?_⟩
  ext z
  simp [FirstOrder.Language.Formula.realize_equal]

lemma sliceDef {α β : Type} [Finite α] [Finite β] (p : β → M)
    {S : Set (α ⊕ β → M)} (hS : (Set.univ : Set M).Definable L S) :
    (Set.univ : Set M).Definable L {z : α → M | Sum.elim z p ∈ S} := by
  let B (i : β) := {z : α ⊕ β → M | z (.inr i) = p i}
  have dB : ∀ i, Set.univ.Definable L (B i) := fun i => constDef _ _
  convert! (hS.inter (Set.definable_iInter_of_finite dB)).image_comp Sum.inl using 1
  ext z
  constructor
  · intro h
    exact ⟨Sum.elim z p, ⟨h, Set.mem_iInter.mpr fun _ => rfl⟩, rfl⟩
  · rintro ⟨w,⟨hw,hw'⟩,rfl⟩
    have he : Sum.elim (w ∘ Sum.inl) p = w := by
      funext i
      cases i with
      | inl _ => rfl
      | inr j => exact (Set.mem_iInter.mp hw' j).symm
    change Sum.elim (w ∘ Sum.inl) p ∈ S
    rwa [he]

lemma orbitDef (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (a : Fin t → X) :
    IsDefinablePower J {b | ∃ g, ∀ i, ρ g (a i) = b i} := by
  classical
  choose p hp using fun i => J.onto (a i)
  let A := (Fin I.arity ⊕ (Fin t × Fin J.arity))
  let f (i : Fin t) : (Fin I.arity ⊕ (Fin J.arity ⊕ Fin J.arity)) → A ⊕ Fin J.arity :=
    Sum.elim (fun k => .inl (.inl k))
      (Sum.elim Sum.inr (fun k => .inl (.inr (i,k))))
  let B (i : Fin t) := {w : A → M | ∃ g : I.domain, ∃ x : J.domain,
    (∀ k, g.val k = w (.inl k)) ∧ (∀ k, x.val k = w (.inr (i,k))) ∧ ρ (I.decode g) (a i) = J.decode x}
  have hB : ∀ i, Set.univ.Definable L (B i) := by
    intro i
    unfold IsDefinableRelation at act
    convert! sliceDef (p i).val (act.preimage_comp (f i)) using 1
    ext w
    constructor
    · rintro ⟨g,x,hg,hx,h⟩
      exact ⟨g,p i,x,hg,fun _ => rfl,hx,by rw [hp]; exact h⟩
    · rintro ⟨g,y,x,hg,hy,hx,h⟩
      have he : y = p i := Subtype.ext (funext hy)
      subst y
      exact ⟨g,x,hg,hx,by rwa [hp] at h⟩
  have hI := I.definableDomain.preimage_comp (β := A) Sum.inl
  unfold IsDefinablePower
  convert! (hI.inter (Set.definable_iInter_of_finite hB)).image_comp Sum.inr using 1
  ext z
  constructor
  · rintro ⟨b,hb,g,hg⟩
    obtain ⟨c,hc⟩ := I.onto g
    refine ⟨Sum.elim c.val z,⟨c.property, Set.mem_iInter.mpr fun i => ?_⟩,rfl⟩
    exact ⟨c,b i,fun _ => rfl,hb i,by rw [hc]; exact hg i⟩
  · rintro ⟨w,⟨hw,h⟩,rfl⟩
    let c : I.domain := ⟨w ∘ Sum.inl,hw⟩
    have hx : ∀ i, ∃ x : J.domain, (∀ k, x.val k = w (.inr (i,k))) ∧
        ρ (I.decode c) (a i) = J.decode x := by
      intro i
      obtain ⟨g,x,hg,hx,hgx⟩ := Set.mem_iInter.mp h i
      have he : g = c := Subtype.ext (funext hg)
      subst g
      exact ⟨x,hx,hgx⟩
    choose b hb hb' using hx
    exact ⟨b,hb,I.decode c,hb'⟩

lemma uniformDef (act : IsDefinableRelation I J J (fun g a b => ρ g a = b)) (n : ℕ) :
    IsDefinablePower J {z : Fin (n+n) → X | ∃ g, ∀ i : Fin n,
      ρ g (z (Fin.castAdd n i)) = z (Fin.natAdd n i)} := by
  classical
  let A := Fin I.arity ⊕ (Fin (n+n) × Fin J.arity)
  let f (i : Fin n) : (Fin I.arity ⊕ (Fin J.arity ⊕ Fin J.arity)) → A :=
    Sum.elim Sum.inl (Sum.elim (fun k => .inr (Fin.castAdd n i,k))
      (fun k => .inr (Fin.natAdd n i,k)))
  unfold IsDefinableRelation at act
  have hu := allDef J (n+n)
  unfold IsDefinablePower at hu
  have hu' := hu.preimage_comp (β := A) Sum.inr
  have hI := I.definableDomain.preimage_comp (β := A) Sum.inl
  have hrel := Set.definable_iInter_of_finite (fun i => act.preimage_comp (f i))
  unfold IsDefinablePower
  convert! ((hI.inter hu').inter hrel).image_comp Sum.inr using 1
  ext z
  constructor
  · rintro ⟨b,hb,g,hg⟩
    obtain ⟨c,hc⟩ := I.onto g
    refine ⟨Sum.elim c.val z,⟨⟨c.property,⟨b,hb,trivial⟩⟩,Set.mem_iInter.mpr fun i => ?_⟩,rfl⟩
    exact ⟨c,b (Fin.castAdd n i),b (Fin.natAdd n i),fun _ => rfl,hb _,hb _,
      by rw [hc]; exact hg i⟩
  · rintro ⟨w,⟨⟨hw,⟨b,hb,_⟩⟩,h⟩,rfl⟩
    let c : I.domain := ⟨w ∘ Sum.inl,hw⟩
    refine ⟨b,hb,I.decode c,fun i => ?_⟩
    obtain ⟨g,x,y,hg,hx,hy,e⟩ := Set.mem_iInter.mp h i
    have eg : g = c := Subtype.ext (funext hg)
    have ex : x = b (Fin.castAdd n i) := Subtype.ext (funext fun k => (hx k).trans (hb _ k).symm)
    have ey : y = b (Fin.natAdd n i) := Subtype.ext (funext fun k => (hy k).trans (hb _ k).symm)
    subst g x y
    exact e

end Definability

-- The permutation symmetry was also observed by @kumagi on the board.
-- A forced entry would let the complement encode the whole generic orbit
-- by replacing that entry and leaving the remaining coordinates untouched.
section LargeOrbit

lemma infiniteOfRank (r : ℕ) (hr : 1 ≤ r)
    (h : RankAtLeast (IsDefinableSubset J) r Set.univ) : Infinite X := by
  obtain _|r := r
  · omega
  obtain ⟨a, ha, h⟩ := h
  choose f hf using fun i => nonemptyR (h i).2.2
  exact Infinite.of_injective f fun i j e => by
    by_contra hne
    exact Set.disjoint_left.mp (ha hne) (hf i) (e.symm ▸ hf j)

lemma genericProperties [Nontrivial X]
    (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (a : Fin t → X) (d : ℕ)
    (hu : RankAtLeast (IsDefinablePower J) d (Set.univ : Set (Fin t → X)))
    (hc : ¬ RankAtLeast (IsDefinablePower J) d
      {b : Fin t → X | ¬ ∃ g, ∀ i, ρ g (a i) = b i}) :
    (∀ i, ∃ g, (∀ j, j ≠ i → ρ g (a j) = a j) ∧ ρ g (a i) ≠ a i) ∧
    (∀ σ : Equiv.Perm (Fin t), ∃ g, ∀ i, ρ g (a i) = a (σ i)) := by
  classical
  let O := {b : Fin t → X | ∃ g, ∀ i, ρ g (a i) = b i}
  have hO : IsDefinablePower J O := orbitDef act a
  change ¬ RankAtLeast (IsDefinablePower J) d Oᶜ at hc
  have ho : RankAtLeast (IsDefinablePower J) d O := by
    rcases subR (D := IsDefinablePower J (n := t)) (fun h k => interDef h k) (fun h => complDef h) hO hu with h | h
    · exact monoR h Set.inter_subset_right
    · exact (hc (monoR h Set.inter_subset_right)).elim
  have transport (g h : G) (i j : Fin t) (e : ρ g (a i) = ρ h (a j)) :
      ρ (h⁻¹ * g) (a i) = a j := by
    simp [map_mul, e]
  constructor
  · intro i
    by_contra hfix
    have uniq : ∀ x ∈ O, ∀ y ∈ O, (∀ j, j ≠ i → x j = y j) → x = y := by
      rintro x ⟨g,hg⟩ y ⟨h,hh⟩ he
      funext j
      by_cases hj : j = i
      · subst j
        by_contra hne
        refine hfix ⟨h⁻¹ * g,fun k hk => transport _ _ _ _ (by rw [hg, hh, he k hk]), ?_⟩
        intro heq
        have he' := congrArg (ρ h) heq
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left, hg, hh] at he'
        exact hne he'
      · exact he j hj
    apply hc
    refine rankViaRelation (fun x y => ∀ j, j ≠ i → x j = y j)
      (fun B hB => interDef (complDef hO) (cylDef i hB)) ?_ ?_ ho
    · intro x hx
      obtain ⟨z,hz⟩ := exists_ne (x i)
      let y := Function.update x i z
      have hxy : ∀ j, j ≠ i → x j = y j := fun j hj => (Function.update_of_ne hj z x).symm
      refine ⟨y,fun hy => hz ?_, hxy⟩
      simpa [y] using congrFun (uniq _ hx _ hy hxy).symm i
    · intro x hx y hy z hxz hyz
      exact uniq _ hx _ hy fun j hj => (hxz j hj).trans (hyz j hj).symm
  · intro σ
    by_contra hσ
    apply hc
    refine rankViaRelation (fun x y => x = y ∘ σ) ?_ ?_ ?_ ho
    · intro B hB
      convert! interDef (complDef hO) (reindexDef σ hB) using 1
      ext y
      simp
    · rintro x ⟨g,hg⟩
      refine ⟨x ∘ σ.symm,?_,by ext i; simp⟩
      rintro ⟨h,hh⟩
      exact hσ ⟨h⁻¹ * g,fun i => transport _ _ _ _ (by rw [hg, hh]; simp)⟩
    · intro x _ y _ z h1 h2
      exact h1.trans h2.symm
end LargeOrbit

-- On a minimal dependent family the eigenvalues agree. Moving a single
-- point and interchanging two labels then force independence of subframes.
section Vector
variable {F : Type w} [Field F] {V : Type w} [AddCommGroup V] [Module F V]
variable {ι : Type} [Fintype ι]

lemma minimalRelation (v : ι → V) (h : ¬ LinearIndependent F v) :
    ∃ (s : Finset ι) (c : ι → F), s.Nonempty ∧ (∑ i ∈ s, c i • v i) = 0 ∧
      (∀ i ∈ s, c i ≠ 0) ∧
      (∀ b : ι → F, (∑ i ∈ s, b i • v i) = 0 → ∀ j ∈ s, b j = 0 → ∀ i ∈ s, b i = 0) := by
  classical
  let P (s : Finset ι) := ∃ c : ι → F, (∑ i ∈ s, c i • v i) = 0 ∧ ∃ i ∈ s, c i ≠ 0
  have hn : (Finset.univ.filter P).Nonempty := by
    rw [Fintype.linearIndependent_iff] at h
    push Not at h
    obtain ⟨c,hc,i,hi⟩ := h
    exact ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c,hc,i,Finset.mem_univ _,hi⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image _ Finset.card hn
  obtain ⟨c,hc,i,hi,hci⟩ := (Finset.mem_filter.mp hs).2
  have uniq : ∀ b : ι → F, (∑ i ∈ s, b i • v i) = 0 → ∀ j ∈ s, b j = 0 → ∀ k ∈ s, b k = 0 := by
    intro b hb j hj hz k hk
    by_contra hne
    have hsmall : P (s.erase j) := by
      refine ⟨b, ?_, k, Finset.mem_erase.mpr ⟨?_,hk⟩,hne⟩
      · rw [← Finset.add_sum_erase s _ hj] at hb
        simpa [hz] using hb
      · exact fun e => hne (e.symm ▸ hz)
    exact (Finset.card_erase_lt_of_mem hj).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsmall⟩))
  exact ⟨s,c,⟨i,hi⟩,hc,fun j hj hz => hci (uniq c hc j hj hz i hi),uniq⟩

lemma scalarOnSupport (v : ι → V) (A : V ≃ₗ[F] V)
    (hv : ∀ i, ∃ a : F, a • v i = A (v i))
    (h : ¬ LinearIndependent F v) :
    ∃ (s : Finset ι) (c : ι → F) (a : F), s.Nonempty ∧
      (∑ i ∈ s, c i • v i) = 0 ∧ (∀ i ∈ s, c i ≠ 0) ∧
      (∀ i ∈ s, A (v i) = a • v i) := by
  classical
  obtain ⟨s,c,hs,hc,hne,hu⟩ := minimalRelation v h
  obtain ⟨j,hj⟩ := hs
  choose d hd using hv
  let b := fun i => c i * d i - d j * c i
  have hb : ∑ i ∈ s, b i • v i = 0 := by
    calc
      _ = A (∑ i ∈ s, c i • v i) - d j • (∑ i ∈ s, c i • v i) := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [b, sub_smul, mul_smul, map_smul, hd]
      _ = 0 := by rw [hc]; simp
  refine ⟨s,c,d j,⟨j,hj⟩,hc,hne,fun i hi => ?_⟩
  have hh := sub_eq_zero.mp (hu b hb j hj (by simp [b, mul_comm]) i hi)
  rw [mul_comm (d j)] at hh
  rw [← hd, mul_left_cancel₀ (hne i hi) hh]

lemma moveImpliesIndependent (v : ι → V) (z : V) (A : V ≃ₗ[F] V)
    (hv : ∀ i, ∃ a : F, a • v i = A (v i))
    (hz : ¬ ∃ a : F, a • z = A z)
    (sw : ∀ j, ∃ B : V ≃ₗ[F] V, (∃ c : F, c ≠ 0 ∧ c • z = B (v j)) ∧
      ∀ k, k ≠ j → ∃ c : F, c • v k = B (v k)) :
    LinearIndependent F v := by
  classical
  by_contra h
  obtain ⟨s,c,a,hs,hc,hne,he⟩ := scalarOnSupport v A hv h
  obtain ⟨j,hj⟩ := hs
  obtain ⟨B,⟨d,hd,heq⟩,hsw⟩ := sw j
  let u := fun i => c i • (A (B (v i)) - a • B (v i))
  have hu : ∑ i ∈ s, u i = 0 := by
    calc
      _ = A (B (∑ i ∈ s, c i • v i)) - a • B (∑ i ∈ s, c i • v i) := by
        rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [u, smul_sub, map_smul, smul_comm a (c i)]
      _ = 0 := by rw [hc]; simp
  have u0 : ∀ i ∈ s, i ≠ j → u i = 0 := by
    intro i hi hij
    obtain ⟨b,hb⟩ := hsw i hij
    simp only [u, ← hb, map_smul, he i hi, smul_comm a b, sub_self, smul_zero]
  rw [Finset.sum_eq_single_of_mem j hj u0] at hu
  have hx := (smul_eq_zero.mp hu).resolve_left (hne j hj)
  rw [← heq, map_smul, smul_comm a d, ← smul_sub] at hx
  exact hz ⟨a, (sub_eq_zero.mp ((smul_eq_zero.mp hx).resolve_left hd)).symm⟩

lemma eigenProjective (A : V ≃ₗ[F] V) (p q : Projectivization F V) :
    A • p = q ↔ ∃ c : F, c • q.rep = A p.rep := by
  conv_lhs =>
    lhs
    rw [← p.mk_rep, Projectivization.smul_mk]
  conv_lhs => rhs; rw [← q.mk_rep]
  have hn : A p.rep ≠ 0 := fun h => p.rep_nonzero (A.injective (h.trans (map_zero A).symm))
  refine (Projectivization.mk_eq_mk_iff F (A p.rep) q.rep hn q.rep_nonzero).trans ?_
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a.val,h⟩
  · rintro ⟨a,h⟩
    have he : a ≠ 0 := fun e => hn (by rw [← h,e,zero_smul])
    exact ⟨Units.mk0 a he,h⟩

lemma eigenProjectiveNZ (A : V ≃ₗ[F] V) {p q : Projectivization F V}
    (h : A • p = q) : ∃ c : F, c ≠ 0 ∧ c • q.rep = A p.rep := by
  obtain ⟨c,hc⟩ := (eigenProjective A p q).mp h
  refine ⟨c,?_,hc⟩
  intro h0
  rw [h0,zero_smul] at hc
  exact p.rep_nonzero (A.injective (hc.symm.trans (map_zero A).symm))

lemma subframeLI (p : Fin t → Projectivization F V)
    (move : ∀ i, ∃ A : V ≃ₗ[F] V, (∀ j, j ≠ i → A • p j = p j) ∧ A • p i ≠ p i)
    (sym : ∀ σ : Equiv.Perm (Fin t), ∃ B : V ≃ₗ[F] V, ∀ i, B • p i = p (σ i))
    (i : Fin t) : LinearIndependent F (fun j : {j // j ≠ i} => (p j.val).rep) := by
  obtain ⟨A,ha,hn⟩ := move i
  apply moveImpliesIndependent _ (p i).rep A
  · exact fun j => (eigenProjective _ _ _).mp (ha j.val j.property)
  · exact fun h => hn ((eigenProjective _ _ _).mpr h)
  · intro j
    obtain ⟨B,hB⟩ := sym (Equiv.swap j.val i)
    refine ⟨B,eigenProjectiveNZ B (by simpa using hB j.val),?_⟩
    intro k hk
    apply (eigenProjective _ _ _).mp
    rw [hB,Equiv.swap_apply_of_ne_of_ne (fun e => hk (Subtype.ext e)) k.property]

lemma boundForFrame {r : ℕ} (p : Fin t → Projectivization F (Fin (r+1) → F))
    (hi : ∀ i, LinearIndependent F (fun j : {j // j ≠ i} => (p j.val).rep))
    (ht : r + 2 ≤ t) : t = r + 2 := by
  have h := (hi ⟨0,by omega⟩).fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_subtype_compl] at h
  simp at h
  omega

lemma frameRigid {r : ℕ} (p : Fin t → Projectivization F (Fin (r+1) → F))
    (hi : ∀ i, LinearIndependent F (fun j : {j // j ≠ i} => (p j.val).rep))
    (ht : t = r+2) (A : (Fin (r+1) → F) ≃ₗ[F] (Fin (r+1) → F))
    (ha : ∀ i, A • p i = p i) :
    ∀ q : Projectivization F (Fin (r+1) → F), A • q = q := by
  classical
  let v := fun i => (p i).rep
  have hdep : ¬ LinearIndependent F v := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hh
    omega
  obtain ⟨s,c,a,hs,hc,hne,he⟩ := scalarOnSupport v A
    (fun i => (eigenProjective _ _ _).mp (ha i)) hdep
  have hall : ∀ i, i ∈ s := by
    intro i
    by_contra h
    have li : LinearIndependent F (fun j : s => v j.val) :=
      (hi i).comp (fun j : s => ⟨j.val,fun e => h (e ▸ j.property)⟩)
        (fun j k e => Subtype.ext (congrArg (fun m : {j // j ≠ i} => m.val) e))
    obtain ⟨j,hj⟩ := hs
    refine hne j hj (Fintype.linearIndependent_iff.mp li (fun k => c k.val) ?_ ⟨j,hj⟩)
    rw [← Finset.sum_attach s (fun k => c k • v k)] at hc
    exact hc
  let i : Fin t := ⟨0,by omega⟩
  have hspan := (hi i).span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_subtype_compl]
    simp
    omega)
  intro q
  apply (eigenProjective _ _ _).mpr
  refine ⟨a,?_⟩
  have hh : (a • LinearMap.id : Module.End F (Fin (r+1) → F)) = A.toLinearMap :=
    LinearMap.ext_on_range hspan (fun j => (he j.val (hall _)).symm)
  exact DFunLike.congr_fun hh q.rep
end Vector

-- Pair two tuples and move both by the same group element. Inclusion of
-- stabilizers makes the first tuple recoverable from the second.
section Pairing
lemma pairDef {S : Set (Fin t → X)} {A : Set (Fin (t+t) → X)}
    (hs : IsDefinablePower J S) (hA : IsDefinablePower J A) :
    IsDefinablePower J {y | ∃ x ∈ S, Fin.append x y ∈ A} := by
  let f (p : Fin t × Fin J.arity) := (Fin.castAdd t p.1,p.2)
  let h (p : Fin t × Fin J.arity) := (Fin.natAdd t p.1,p.2)
  unfold IsDefinablePower at *
  convert! (hA.inter (hs.preimage_comp f)).image_comp h using 1
  ext z
  constructor
  · rintro ⟨b,hb,x,hx,hax⟩
    choose a ha using fun i => J.onto (x i)
    let c := Fin.append a b
    refine ⟨(fun p => (c p.1).val p.2),⟨⟨c,fun _ _ => rfl,?_⟩,a,?_,?_⟩,?_⟩
    · have he : (fun i => J.decode (c i)) = Fin.append x (fun i => J.decode (b i)) := by
        funext i
        induction i using Fin.addCases <;> simp only [c,Fin.append_left,Fin.append_right,ha]
      rwa [he]
    · intro i j
      simp [Function.comp,f,c]
    · simpa only [ha] using hx
    · funext p
      simpa only [Function.comp_apply,h,c,Fin.append_right] using hb p.1 p.2
  · rintro ⟨w, ⟨⟨c,hc,hA'⟩,⟨a,ha,hS'⟩⟩,rfl⟩
    let b := fun i : Fin t => c (Fin.natAdd t i)
    have hca : ∀ i, c (Fin.castAdd t i) = a i :=
      fun i => Subtype.ext (funext fun j => (hc _ _).trans (ha i j).symm)
    refine ⟨b,fun i j => hc (Fin.natAdd t i) j, _,hS',?_⟩
    have he : Fin.append (fun i => J.decode (a i)) (fun i => J.decode (b i)) =
        (fun i => J.decode (c i)) := by
      funext i
      induction i using Fin.addCases <;> simp only [b,Fin.append_left,Fin.append_right,hca]
    rwa [he]

lemma pairedOrbit (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (a b : Fin t → X) {S : Set (Fin t → X)} (hs : IsDefinablePower J S) :
    IsDefinablePower J {y | ∃ x ∈ S, ∃ g, (∀ i, ρ g (a i) = x i) ∧ (∀ i, ρ g (b i) = y i)} := by
  convert! pairDef hs (orbitDef act (Fin.append a b)) using 1
  ext y
  constructor
  · rintro ⟨x,hx,g,ha,hb⟩
    refine ⟨x,hx,g,?_⟩
    intro i
    induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,ha,hb]
  · rintro ⟨x,hx,g,hg⟩
    exact ⟨x,hx,g,fun i => by simpa using hg (Fin.castAdd t i),
      fun i => by simpa only [Fin.append_right] using hg (Fin.natAdd t i)⟩
end Pairing

lemma orbitMaximal (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (a : Fin t → X) (d : ℕ)
    (hu : RankAtLeast (IsDefinablePower J) d (Set.univ : Set (Fin t → X)))
    (hc : ¬ RankAtLeast (IsDefinablePower J) d
      {b : Fin t → X | ¬ ∃ g, ∀ i, ρ g (a i) = b i})
    (b : Fin t → X)
    (hb : ∀ g : G, (∀ i, ρ g (b i) = b i) → ∀ i, ρ g (a i) = a i) :
    ∃ g : G, ∀ i, ρ g (a i) = b i := by
  let O := {x : Fin t → X | ∃ g, ∀ i, ρ g (a i) = x i}
  have hO : IsDefinablePower J O := orbitDef act a
  change ¬ RankAtLeast (IsDefinablePower J) d Oᶜ at hc
  have ho : RankAtLeast (IsDefinablePower J) d O := by
    rcases subR (D := IsDefinablePower J (n := t)) (fun h k => interDef h k)
      (fun h => complDef h) hO hu with h | h
    · exact monoR h Set.inter_subset_right
    · exact (hc (monoR h Set.inter_subset_right)).elim
  by_contra h
  apply hc
  refine rankViaRelation (D := IsDefinablePower J (n := t)) (fun x y => ∃ g, (∀ i, ρ g (a i) = x i) ∧ (∀ i, ρ g (b i) = y i))
    (fun B hB => interDef (complDef hO) (pairedOrbit act a b hB)) ?_ ?_ ho
  · rintro x ⟨g,hg⟩
    refine ⟨fun i => ρ g (b i), ?_,g,hg,fun _ => rfl⟩
    rintro ⟨k,hk⟩
    exact h ⟨g⁻¹*k,fun i => by simp [map_mul,hk]⟩
  · rintro x _ y _ z ⟨g,hg,ug⟩ ⟨k,hk,uk⟩
    have hk' := hb (k⁻¹*g) (fun i => by
      rw [map_mul,Equiv.Perm.mul_apply,ug,← uk]
      simp)
    funext i
    have h' := congrArg (ρ k) (hk' i)
    rwa [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel_left,hg,hk] at h'

section Projective
variable {F : Type w} [Field F] {r : ℕ}

lemma genericFrame [Nontrivial X]
    (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (ht : r+2 ≤ t) (a : Fin t → X) (d : ℕ)
    (hu : RankAtLeast (IsDefinablePower J) d (Set.univ : Set (Fin t → X)))
    (hc : ¬ RankAtLeast (IsDefinablePower J) d
      {b : Fin t → X | ¬ ∃ g, ∀ i, ρ g (a i) = b i})
    (e : X ≃ Projectivization F (Fin (r+1) → F))
    (hg : ∀ g, ∃ p : ProjectiveLinearGroup F r, ∀ i, p.val (e (a i)) = e (ρ g (a i))) :
    t = r+2 ∧ ∀ p : (ProjectiveLinearGroup F r), (∀ i, p.val (e (a i)) = e (a i)) → p = 1 := by
  obtain ⟨move,sym⟩ := genericProperties act a d hu hc
  have lin (g : G) : ∃ A : (Fin (r+1) → F) ≃ₗ[F] (Fin (r+1) → F),
      ∀ i, A • e (a i) = e (ρ g (a i)) := by
    obtain ⟨⟨p,⟨A,hA⟩⟩,hh⟩ := hg g
    subst p
    exact ⟨A,hh⟩
  have hi := subframeLI (e ∘ a) (by
    intro i
    obtain ⟨g,hg',hg''⟩ := move i
    obtain ⟨A,hA⟩ := lin g
    exact ⟨A,fun j hj => by simp only [Function.comp_apply,hA,hg' j hj],
      by simpa only [Function.comp_apply,hA] using (e.injective.ne hg'')⟩) (by
    intro σ
    obtain ⟨g,hg'⟩ := sym σ
    obtain ⟨A,hA⟩ := lin g
    exact ⟨A,fun i => by simp only [Function.comp_apply,hA,hg']⟩)
  have he := boundForFrame _ hi ht
  refine ⟨he,?_⟩
  rintro ⟨p,⟨A,hA⟩⟩ hp
  subst p
  exact Subtype.ext (Equiv.Perm.ext (frameRigid _ hi he A hp))

lemma identificationFromContainment [Nontrivial X]
    (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (faithful : Function.Injective ρ)
    (ht : r+2 ≤ t) (hgeneric : IsGenericallyTransitive ρ J t)
    (e : X ≃ Projectivization F (Fin (r+1) → F))
    (hg : ∀ g, e.permCongrHom (ρ g) ∈ ProjectiveLinearGroup F r) :
    t = r+2 ∧ ∃ φ : G ≃* ProjectiveLinearGroup F r, ∀ g x, e (ρ g x) = (φ g).val (e x) := by
  obtain ⟨a,d,hu,hc⟩ := hgeneric
  obtain ⟨he,hfree⟩ := genericFrame act ht a d hu hc e (fun g =>
    ⟨⟨_,hg g⟩,fun i => by change e (ρ g (e.symm (e (a i)))) = _; simp⟩)
  let f : G →* ProjectiveLinearGroup F r :=
    (e.permCongrHom.toMonoidHom.comp ρ).codRestrict _ hg
  have hf (g : G) (x : X) : (f g).val (e x) = e (ρ g x) := by
    change e (ρ g (e.symm (e x))) = _
    simp
  have fi : Function.Injective f :=
    fun _ _ h => faithful (e.permCongrHom.injective (congrArg Subtype.val h))
  have fs : Function.Surjective f := by
    intro p
    let b := fun i => e.symm (p.val (e (a i)))
    have hb (i) : e (b i) = p.val (e (a i)) := e.apply_symm_apply _
    have aux (q : ProjectiveLinearGroup F r)
        (hq : ∀ i, q.val (e (a i)) = p.val (e (a i))) : q = p := by
      symm
      apply inv_mul_eq_one.mp
      apply hfree
      intro i
      change p.val.symm (q.val (e (a i))) = _
      rw [hq, Equiv.symm_apply_apply]
    have stab : ∀ g : G, (∀ i, ρ g (b i) = b i) → ∀ i, ρ g (a i) = a i := by
      intro g h
      have hp : f g * p = p := by
        apply aux
        intro i
        change (f g).val (p.val (e (a i))) = _
        rw [← hb,hf,h]
      have hg' : g = 1 := fi (by rw [map_one]; exact mul_right_cancel (hp.trans (one_mul p).symm))
      simp [hg']
    obtain ⟨g,hg'⟩ := orbitMaximal act a d hu hc b stab
    exact ⟨g,aux _ fun i => by rw [hf,hg',hb]⟩
  exact ⟨he,MulEquiv.ofBijective f ⟨fi,fs⟩,fun g x => (hf g x).symm⟩
end Projective

section AbstractOrbit
variable {D : ∀ n, Set (Set (Fin n → X))}
lemma abstractMaximal (ρ : G →* Equiv.Perm X)
    (neg : ∀ n, ∀ S ∈ D n, Sᶜ ∈ D n)
    (inter : ∀ n, ∀ S ∈ D n, ∀ T ∈ D n, S ∩ T ∈ D n)
    (orb : ∀ n, ∀ b : Fin n → X, {z | ∃ g, ∀ i, ρ g (b i) = z i} ∈ D n)
    (pull : ∀ n m (p : Fin n → Fin m), ∀ S ∈ D n, {z | z ∘ p ∈ S} ∈ D m)
    (proj : ∀ n m, ∀ S ∈ D (n+m), {z | ∃ b : Fin m → X, Fin.append z b ∈ S} ∈ D n)
    (a : Fin t → X) (d : ℕ)
    (hu : RankAtLeast (D t) d Set.univ)
    (hc : ¬ RankAtLeast (D t) d {x | ¬∃ g, ∀ i, ρ g (a i) = x i})
    (b : Fin t → X)
    (hb : ∀ g : G, (∀ i, ρ g (b i) = b i) → ∀ i, ρ g (a i) = a i) :
    ∃ g : G, ∀ i, ρ g (a i) = b i := by
  let O := {x : Fin t → X | ∃ g, ∀ i, ρ g (a i) = x i}
  have hO : O ∈ D t := orb _ a
  change ¬ RankAtLeast (D t) d Oᶜ at hc
  have ho : RankAtLeast (D t) d O := by
    rcases subR (D := D t) (fun h k => inter t _ h _ k) (fun h => neg t _ h) hO hu with h | h
    · exact monoR h Set.inter_subset_right
    · exact (hc (monoR h Set.inter_subset_right)).elim
  by_contra h
  apply hc
  refine rankViaRelation (D := D t) (fun x y => ∃ g, (∀ i, ρ g (a i) = x i) ∧ (∀ i, ρ g (b i) = y i))
    ?_ ?_ ?_ ho
  · intro B hB
    convert! inter t _ (neg _ _ hO) _ (proj t t _ (inter _ _ (pull t (t+t) (Fin.natAdd t) _ hB)
      _ (orb _ (Fin.append b a)))) using 1
    ext y
    constructor
    · rintro ⟨hy,x,hx,g,ha,hb'⟩
      refine ⟨hy,x,?_,g,?_⟩
      · have e : (Fin.append y x) ∘ Fin.natAdd t = x :=
          funext fun i => by simp only [Function.comp_apply,Fin.append_right]
        change (Fin.append y x) ∘ Fin.natAdd t ∈ B
        rwa [e]
      · intro i
        induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,ha,hb']
    · rintro ⟨hy,x,hx,g,hg⟩
      have e : (Fin.append y x) ∘ Fin.natAdd t = x := funext fun i => by simp only [Function.comp_apply,Fin.append_right]
      exact ⟨hy,x,by change (Fin.append y x) ∘ Fin.natAdd t ∈ B at hx; rwa [e] at hx,g,
        fun i => by simpa only [Fin.append_right] using hg (Fin.natAdd t i),
        fun i => by simpa only [Fin.append_left] using hg (Fin.castAdd t i)⟩
  · rintro x ⟨g,hg⟩
    refine ⟨fun i => ρ g (b i), ?_,g,hg,fun _ => rfl⟩
    rintro ⟨k,hk⟩
    exact h ⟨g⁻¹*k,fun i => by simp [map_mul,hk]⟩
  · rintro x _ y _ z ⟨g,hg,ug⟩ ⟨k,hk,uk⟩
    have hk' := hb (k⁻¹*g) (fun i => by
      rw [map_mul,Equiv.Perm.mul_apply,ug,← uk]
      simp)
    funext i
    have h' := congrArg (ρ k) (hk' i)
    rwa [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel_left,hg,hk] at h'

end AbstractOrbit

section Standard
variable {F : Type} [Field F] {r : ℕ}

lemma standardFrame (F : Type) [Field F] (r : ℕ) :
    ∃ a : Fin (r+2) → Projectivization F (Fin (r+1) → F),
    (∀ (i : Fin (r+2)) (v : Fin (r+1) → F) (hv : v ≠ 0),
      (∀ k, v k = if i.val = r+1 ∨ i.val = k.val then 1 else 0) →
      a i = Projectivization.mk _ v hv) ∧
    ∀ p : ProjectiveLinearGroup F r, (∀ i, p.val (a i) = a i) → p = 1 := by
  classical
  let v : Fin (r+2) → Fin (r+1) → F :=
    fun i k => if i.val = r+1 ∨ i.val = k.val then 1 else 0
  have last : v (Fin.last (r+1)) = 1 := by ext; simp [v]
  have first (i : Fin (r+1)) : v i.castSucc = Pi.single i 1 := by
    ext k
    simp [v,Pi.single_apply,ne_of_lt i.isLt,Fin.ext_iff,eq_comm]
  have hn (i) : v i ≠ 0 := by
    induction i using Fin.lastCases with
    | last => rw [last]; exact one_ne_zero
    | cast i =>
      rw [first]
      intro h
      simpa using congrFun h i
  refine ⟨fun i => Projectivization.mk F _ (hn i),?_,?_⟩
  · intro i w hw he
    have e : w = v i := funext he
    subst w
    rfl
  · rintro ⟨p,A,rfl⟩ h
    have he (i) : ∃ c : F, A (v i) = c • v i := by
      have hh : A • Projectivization.mk F (v i) (hn i) = Projectivization.mk F (v i) (hn i) := h i
      rw [Projectivization.smul_mk,Projectivization.mk_eq_mk_iff] at hh
      obtain ⟨a,ha⟩ := hh
      exact ⟨a.val,ha.symm⟩
    choose c hc using he
    have diag (x : Fin (r+1) → F) (k) : A x k = x k * c (Fin.castSucc k) := by
      have hx : x = ∑ i, x i • v (Fin.castSucc i) := by
        ext j
        simp [Finset.sum_apply,first,Pi.single_apply]
      conv_lhs => rw [hx,map_sum,Finset.sum_apply]
      simp only [map_smul,hc,Pi.smul_apply,smul_eq_mul]
      simp [first,Pi.single_apply]
    have cc (k : Fin (r+1)) : c (Fin.castSucc k) = c (Fin.last _) := by
      have hv := hc (Fin.last (r+1))
      rw [last] at hv
      simpa [diag] using congrFun hv k
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro z
    apply (eigenProjective A z z).mpr
    exact ⟨c (Fin.last _),funext fun k => by simp [diag,cc,mul_comm]⟩

set_option maxHeartbeats 1200000 in
lemma completeChart {Z : Type} (Q : Subgroup (Equiv.Perm Z)) (a : Fin t → Z) (ht : t = r+2)
    (hm : ∀ b : Fin t → Z, (∀ q : Q, (∀ i, q.val (b i) = b i) → q = 1) →
      ∃ q : Q, ∀ i, q.val (a i) = b i)
    (e : Z ≃ Projectivization F (Fin (r+1) → F))
    (inc : ∀ q : Q, e.permCongrHom q.val ∈ ProjectiveLinearGroup F r) :
    ∃ u : Z ≃ Projectivization F (Fin (r+1) → F),
      (∀ (i : Fin t) (v : Fin (r+1) → F) (hv : v ≠ 0),
       (∀ k, v k = if i.val = r+1 ∨ i.val = k.val then 1 else 0) →
        u (a i) = Projectivization.mk _ v hv) ∧
      ∀ p, p ∈ ProjectiveLinearGroup F r ↔ ∃ q : Q, ∀ x, u (q.val x) = p (u x) := by
  subst t
  obtain ⟨s,hs,free⟩ := standardFrame F r
  let L := fun q : Q => (⟨_,inc q⟩ : ProjectiveLinearGroup F r)
  have he (q : Q) (x : Z) : (L q).val (e x) = e (q.val x) := by
    change e (q.val (e.symm (e x))) = _
    simp
  have move (p : ProjectiveLinearGroup F r) : ∃ q : Q, ∀ i, e (q.val (a i)) = p.val (s i) := by
    let b := fun i => e.symm (p.val (s i))
    have eb (i) : e (b i) = p.val (s i) := e.apply_symm_apply _
    have stab (q : Q) (hq : ∀ i, q.val (b i) = b i) : q = 1 := by
      have eq : p⁻¹ * (L q * p) = 1 := by
        apply free
        intro i
        change p.val.symm ((L q).val (p.val (s i))) = _
        rw [← eb,he,hq,eb,Equiv.symm_apply_apply]
      have lq : L q = 1 := mul_right_cancel ((inv_mul_eq_one.mp eq).symm.trans (one_mul p).symm)
      exact Subtype.ext (Equiv.Perm.ext fun x => e.injective (by
        change e (q.val x) = e x
        rw [← he,lq]
        rfl))
    obtain ⟨q,hq⟩ := hm b stab
    exact ⟨q,fun i => by rw [hq,eb]⟩
  obtain ⟨q,hq⟩ := move 1
  let u := q.val.trans e
  refine ⟨u,fun i v hv hh => (hq i).trans (hs i v hv hh),fun p => ⟨?_,?_⟩⟩
  · intro hp
    obtain ⟨k,hk⟩ := move ⟨p,hp⟩
    let l := k * q⁻¹
    have el : (L l).val = p := by
      have eq : (⟨p,hp⟩ : ProjectiveLinearGroup F r)⁻¹ * L l = 1 := by
        apply free
        intro i
        change p.symm ((L l).val (s i)) = _
        have ha : e (q.val (a i)) = s i := hq i
        rw [← ha,he]
        change p.symm (e (k.val (q.val.symm (q.val (a i))))) = _
        rw [Equiv.symm_apply_apply,hk,ha]
        exact p.symm_apply_apply _
      exact congrArg Subtype.val (inv_mul_eq_one.mp eq).symm
    refine ⟨q⁻¹ * (l*q),fun x => ?_⟩
    change e (q.val (q.val.symm (l.val (q.val x)))) = p (e (q.val x))
    rw [Equiv.apply_symm_apply,← he,el]
  · rintro ⟨k,hk⟩
    have ep : (L (q*k*q⁻¹)).val = p := by
      ext y
      obtain ⟨x,rfl⟩ := u.surjective y
      change (L (q*k*q⁻¹)).val (e (q.val x)) = _
      rw [he]
      change e (q.val (k.val (q.val.symm (q.val x)))) = _
      rw [Equiv.symm_apply_apply]
      exact hk x
    exact ep ▸ (L (q*k*q⁻¹)).property
end Standard

-- Without a finite base every finite transporter condition could split again,
-- contradicting the finite rank of the space of representatives of G.
section Base
lemma actionSlice (act : IsDefinableRelation I J J (fun g a b => ρ g a = b)) (x y : X) :
    (Set.univ : Set M).Definable L
      {z : Fin I.arity → M | ∃ g : I.domain, g.val = z ∧ ρ (I.decode g) x = y} := by
  obtain ⟨p,rfl⟩ := J.onto x
  obtain ⟨q,rfl⟩ := J.onto y
  unfold IsDefinableRelation at act
  convert! sliceDef (Sum.elim p.val q.val) act using 1
  ext z
  constructor
  · rintro ⟨g,rfl,h⟩
    exact ⟨g,p,q,fun _ => rfl,fun _ => rfl,fun _ => rfl,h⟩
  · rintro ⟨g,a,b,hg,ha,hb,h⟩
    have ea : a = p := Subtype.ext (funext ha)
    have eb : b = q := Subtype.ext (funext hb)
    subst a b
    exact ⟨g,funext hg,h⟩

lemma rankOfBranching {Y : Type w} (D : Set Y → Prop) (P : Set Y → Prop)
    (ne : ∀ A, P A → A.Nonempty)
    (split : ∀ A, P A → ∃ B C, P B ∧ P C ∧ D B ∧ B ⊆ A ∧ C ⊆ A ∧ Disjoint B C)
    (n : ℕ) (A : Set Y) (h : P A) : RankAtLeast D n A := by
  classical
  induction n generalizing A with
  | zero => exact ne A h
  | succ n ih =>
    choose b c hb hc db sb sc hj using fun s : {s : Set Y // P s} => split s.val s.property
    let a : ℕ → {s : Set Y // P s} := Nat.rec ⟨A,h⟩ (fun _ s => ⟨c s,hc s⟩)
    have anti : Antitone (fun k => (a k).val) := antitone_nat_of_succ_le fun k => sc (a k)
    have hd (i j : ℕ) (hij : i < j) : Disjoint (b (a i)) (b (a j)) :=
      (hj (a i)).mono_right ((sb (a j)).trans (anti (Nat.succ_le_of_lt hij)))
    refine ⟨fun i => b (a i), ?_, fun i =>
      ⟨(sb (a i)).trans (anti (Nat.zero_le i)), db (a i), ih _ (hb (a i))⟩⟩
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (hd i j) fun hji => (hd j i hji).symm

lemma finiteBase (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (faithful : Function.Injective ρ) (finite : HasFiniteMorleyRank L M) :
    ∃ s : Finset X, ∀ g, (∀ x ∈ s, ρ g x = x) → g = 1 := by
  classical
  by_contra h
  push Not at h
  let W (s : Finset X) (g : G) : Set (Fin I.arity → M) :=
    {z | ∃ c : I.domain, c.val = z ∧ ∀ x ∈ s, ρ (I.decode c) x = ρ g x}
  have defW (s : Finset X) (g : G) : (Set.univ : Set M).Definable L (W s g) := by
    have HH := Set.definable_iInter_of_finite (fun i : s => actionSlice act i.val (ρ g i.val))
    convert! I.definableDomain.inter HH using 1
    ext z
    constructor
    · rintro ⟨p,rfl,hp⟩
      exact ⟨p.property, Set.mem_iInter.mpr fun i => ⟨p,rfl,hp _ i.property⟩⟩
    · rintro ⟨hz,hu⟩
      refine ⟨⟨z,hz⟩,rfl,?_⟩
      intro x hx
      obtain ⟨c,hc,hh⟩ := Set.mem_iInter.mp hu ⟨x,hx⟩
      have he : c = ⟨z,hz⟩ := Subtype.ext hc
      rwa [he] at hh
  let P (A : Set (Fin I.arity → M)) := ∃ s g, A = W s g
  have ne : ∀ A, P A → A.Nonempty := by
    rintro _ ⟨s,g,rfl⟩
    obtain ⟨p,rfl⟩ := I.onto g
    exact ⟨p.val,p,rfl,fun _ _ => rfl⟩
  obtain ⟨k,hk⟩ := finite I.arity
  apply hk
  apply monoR _ (Set.subset_univ (W ∅ 1))
  refine rankOfBranching _ P ne ?_ (k+1) _ ⟨∅,1,rfl⟩
  rintro _ ⟨s,g,rfl⟩
  obtain ⟨u,hu,hu'⟩ := h s
  have ex : ∃ x, ρ u x ≠ x := by
    by_contra! he
    exact hu' (faithful (Equiv.Perm.ext fun x => by rw [he,map_one]; rfl))
  obtain ⟨x,hx⟩ := ex
  let S := insert x s
  refine ⟨W S g, W S (g*u), ⟨_,_,rfl⟩, ⟨_,_,rfl⟩, defW _ _, ?_, ?_, ?_⟩
  · rintro z ⟨p,hp,hp'⟩
    exact ⟨p,hp,fun y hy => hp' _ (Finset.mem_insert_of_mem hy)⟩
  · rintro z ⟨p,hp,hp'⟩
    refine ⟨p,hp,fun y hy => ?_⟩
    rw [hp' y (Finset.mem_insert_of_mem hy),map_mul,Equiv.Perm.mul_apply,hu _ hy]
  · rw [Set.disjoint_left]
    rintro z ⟨p,hp,hp'⟩ ⟨q,hq,hq'⟩
    have eq : p = q := Subtype.ext (hp.trans hq.symm)
    subst q
    have e := (hq' x (Finset.mem_insert_self _ _)).symm.trans (hp' x (Finset.mem_insert_self _ _))
    rw [map_mul,Equiv.Perm.mul_apply] at e
    exact hx ((ρ g).injective e)
end Base

section CountableSat
lemma compactHome (hsat : IsCountablySaturated L M) {n : ℕ}
    (S : ℕ → Set (Fin n → M)) (hS : ∀ i, Set.univ.Definable L (S i))
    (h : ∀ t : Finset ℕ, ∃ x, ∀ i ∈ t, x ∈ S i) :
    ∃ x, ∀ i, x ∈ S i := by
  classical
  choose A _ hA using fun i => Set.definable_iff_finitely_definable.mp (hS i)
  let U : Set M := ⋃ i, (A i : Set M)
  have cu : U.Countable := Set.countable_iUnion fun i => (A i).countable_toSet
  have hu (i) : U.Definable L (S i) := (hA i).mono (Set.subset_iUnion (fun k => (A k : Set M)) i)
  choose φ hφ using fun i => show ∃ ψ : L[[U]].Formula (Fin n),
    S i = Set.ofPred ψ.Realize from hu i
  have hc : ∀ t : Finset (L[[U]].Formula (Fin n)), ↑t ⊆ Set.range φ →
      ∃ x : Fin n → M, ∀ ψ ∈ t, ψ.Realize x := by
    intro t ht
    choose i hi using fun ψ : t => ht ψ.property
    obtain ⟨x,hx⟩ := h (Finset.univ.image i)
    refine ⟨x,fun ψ hψ => ?_⟩
    let p : t := ⟨ψ,hψ⟩
    have hh := hx (i p) (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩)
    rw [hφ,hi] at hh
    exact hh
  obtain ⟨x,hx⟩ := hsat U cu n (Set.range φ) hc
  exact ⟨x,fun i => by rw [hφ]; exact hx _ ⟨i,rfl⟩⟩

lemma compactPower (J : InterpretedSort L M X) (hsat : IsCountablySaturated L M)
    (S : ℕ → Set (Fin t → X)) (hS : ∀ i, IsDefinablePower J (S i))
    (h : ∀ u : Finset ℕ, ∃ x, ∀ i ∈ u, x ∈ S i) :
    ∃ x, ∀ i, x ∈ S i := by
  classical
  let f := finProdFinEquiv (m := t) (n := J.arity)
  unfold IsDefinablePower at hS
  have d := fun i => (hS i).preimage_comp f
  obtain ⟨z,hz⟩ := compactHome hsat _ d (by
    intro u
    obtain ⟨x,hx⟩ := h u
    choose a ha using fun i => J.onto (x i)
    refine ⟨fun k => (a (f.symm k).1).val (f.symm k).2,fun i hi => ⟨a,?_,?_⟩⟩
    · intro i j
      simp
    · simpa only [ha] using hx i hi)
  obtain ⟨a,ha,_⟩ := hz 0
  refine ⟨fun i => J.decode (a i),fun i => ?_⟩
  obtain ⟨b,hb,h⟩ := hz i
  have e := sameRep a b fun j k => (ha j k).trans (hb j k).symm
  rwa [e]
end CountableSat

section Extra
lemma pullDef {n m : ℕ} (f : Fin n → Fin m) {S : Set (Fin n → X)}
    (hs : IsDefinablePower J S) : IsDefinablePower J {b | b ∘ f ∈ S} := by
  have hu := allDef J m
  unfold IsDefinablePower at *
  convert! hu.inter (hs.preimage_comp (fun p : Fin n × Fin J.arity => (f p.1,p.2))) using 1
  ext z
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨⟨b,hb,trivial⟩, b ∘ f,fun i j => hb (f i) j,h⟩
  · rintro ⟨⟨b,hb,_⟩,a,ha,h⟩
    have : a = b ∘ f := sameRep _ _ fun i j => (ha i j).trans (hb (f i) j).symm
    subst a
    exact ⟨b,hb,h⟩

lemma projectDef {n m : ℕ} {S : Set (Fin (n+m) → X)}
    (hs : IsDefinablePower J S) :
    IsDefinablePower J {b : Fin n → X | ∃ a : Fin m → X, Fin.append b a ∈ S} := by
  let f (p : Fin n × Fin J.arity) := (Fin.castAdd m p.1,p.2)
  unfold IsDefinablePower at *
  convert! hs.image_comp f using 1
  ext z
  constructor
  · rintro ⟨b,hb,x,hx⟩
    choose a ha using fun i => J.onto (x i)
    let c := Fin.append b a
    refine ⟨(fun p => (c p.1).val p.2),⟨c,fun _ _ => rfl,?_⟩,?_⟩
    · have he : (fun i => J.decode (c i)) = Fin.append (fun i => J.decode (b i)) x := by
        funext i
        induction i using Fin.addCases <;> simp only [c,Fin.append_left,Fin.append_right,ha]
      rwa [he]
    · funext p
      simpa only [Function.comp_apply,f,c,Fin.append_left] using hb p.1 p.2
  · rintro ⟨w, ⟨c,hc,hS⟩,rfl⟩
    refine ⟨fun i => c (Fin.castAdd m i),fun i j => hc _ _, fun i => J.decode (c (Fin.natAdd n i)),?_⟩
    have he : Fin.append (fun i => J.decode (c (Fin.castAdd m i)))
        (fun i => J.decode (c (Fin.natAdd n i))) = (fun i => J.decode (c i)) := by
      funext i
      induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
    rwa [he]

lemma pointDef (J : InterpretedSort L M X) (x : X) :
    IsDefinablePower J {b : Fin 1 → X | b 0 = x} := by
  obtain ⟨a,rfl⟩ := J.onto x
  have h := sliceDef a.val J.definableEquality
  unfold IsDefinablePower
  convert! h.preimage_comp (fun k => ((0 : Fin 1),k)) using 1
  ext z
  constructor
  · rintro ⟨b,hb,hx⟩
    exact ⟨b 0,a,hb 0,fun _ => rfl,hx⟩
  · rintro ⟨b,c,hb,hc,he⟩
    have e : c = a := Subtype.ext (funext hc)
    subst c
    exact ⟨fun _ => b,fun i => by fin_cases i; exact hb,he⟩
end Extra

section Trace
variable {Y Z : Type*} (f : Z → Y) {D B : Set Y → Prop} {k : ℕ}

lemma liftTrace (sub : ∀ U, B U → D U)
    (reflect : ∀ U V, B U → B V → f ⁻¹' U ⊆ f ⁻¹' V → U ⊆ V)
    (neg : ∀ U, B U → B Uᶜ)
    (S : Set Y) (hs : B S)
    (h : RankAtLeast (fun A => ∃ U, B U ∧ A = f ⁻¹' U) k (f ⁻¹' S)) :
    RankAtLeast D k S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := h
    exact ⟨f x,hx⟩
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := h
    choose u hu he using fun i => (h i).2.1
    refine ⟨u,?_,fun i => ⟨reflect _ _ (hu i) hs ?_,sub _ (hu i), ih _ (hu i) ?_⟩⟩
    · intro i j hij
      rw [Set.disjoint_left]
      have hd : f ⁻¹' u i ⊆ f ⁻¹' (u j)ᶜ := by
        rw [Set.preimage_compl,← he,← he]
        exact fun _ hi hj => Set.disjoint_left.mp (ha hij) hi hj
      exact fun _ hi hj => reflect _ _ (hu i) (neg _ (hu j)) hd hi hj
    · rw [← he]
      exact (h i).1
    · rw [← he]
      exact (h i).2.2

lemma countableRankWitness (S : Set Y) (h : RankAtLeast D k S) :
    ∃ A : Set (Set Y), A.Countable ∧ A ⊆ {U | D U} ∧
    ∀ (Z : Type) (g : Z → Y) (E : Set Z → Prop),
      (∀ U ∈ A, E (g ⁻¹' U)) →
      (∀ U ∈ A, U.Nonempty → (g ⁻¹' U).Nonempty) →
      (S.Nonempty → (g ⁻¹' S).Nonempty) →
      RankAtLeast E k (g ⁻¹' S) := by
  classical
  induction k generalizing S with
  | zero =>
    exact ⟨∅,Set.countable_empty,Set.empty_subset _,fun _ _ _ _ _ hs => hs h⟩
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := h
    choose W hw hw' hp using fun i => ih (a i) (h i).2.2
    let A := Set.range a ∪ ⋃ i, W i
    have am (i) : a i ∈ A := Or.inl ⟨i,rfl⟩
    have wm (i) : W i ⊆ A := fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩)
    refine ⟨A,(Set.countable_range a).union (Set.countable_iUnion hw),?_,?_⟩
    · rintro U (⟨i,rfl⟩|hU)
      · exact (h i).2.1
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hU
        exact hw' i hi
    · intro Z g E he hr _
      exact ⟨fun i => g ⁻¹' a i, fun i j hij => Disjoint.preimage _ (ha hij), fun i =>
        ⟨Set.preimage_mono (h i).1,he _ (am i),hp i Z g E
          (fun _ hu => he _ (wm i hu)) (fun _ hu => hr _ (wm i hu)) (hr _ (am i))⟩⟩
end Trace

section PowerRanks
lemma powerFinite (J : InterpretedSort L M X) (finite : HasFiniteMorleyRank L M)
    (t : ℕ) : ∃ k, ¬ RankAtLeast (IsDefinablePower J) (k+1)
      (Set.univ : Set (Fin t → X)) := by
  let f := finProdFinEquiv (m := t) (n := J.arity)
  obtain ⟨k,hk⟩ := finite (t*J.arity)
  refine ⟨k,fun h => hk ?_⟩
  let R (x : Fin t → X) (z : Fin (t*J.arity) → M) :=
    ∃ a : Fin t → J.domain, (∀ i j, (a i).val j = z (f (i,j))) ∧ (fun i => J.decode (a i)) = x
  refine rankViaRelation R ?_ ?_ ?_ h
  · intro S hS
    unfold IsDefinablePower at hS
    convert! hS.preimage_comp f using 1
    ext z
    constructor
    · rintro ⟨_, x, hx, a, ha, rfl⟩
      exact ⟨a,ha,hx⟩
    · rintro ⟨a,ha,hx⟩
      exact ⟨trivial,_,hx,a,ha,rfl⟩
  · intro x _
    choose a ha using fun i => J.onto (x i)
    refine ⟨(fun k => (a (f.symm k).1).val (f.symm k).2),trivial,a,?_,funext ha⟩
    intro i j
    simp
  · rintro _ _ _ _ z ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    have eq := sameRep a b fun i j => (ha i j).trans (hb i j).symm
    rw [eq]

lemma oneRank (J : InterpretedSort L M X) (k : ℕ) :
    RankAtLeast (IsDefinableSubset J) k Set.univ ↔
    RankAtLeast (IsDefinablePower J) k (Set.univ : Set (Fin 1 → X)) := by
  constructor
  · intro h
    refine rankViaRelation (fun (x : X) y => x = y 0) ?_
      (fun x _ => ⟨fun _ => x,trivial,rfl⟩) (fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm) h
    intro B hB
    unfold IsDefinableSubset at hB
    simpa only [Set.mem_univ, true_and, exists_eq_right] using hB
  · intro h
    refine rankViaRelation (fun (x : Fin 1 → X) y => x 0 = y) ?_ (fun x _ => ⟨x 0,trivial,rfl⟩) ?_ h
    · intro B hB
      unfold IsDefinableSubset
      convert! hB using 1
      ext z
      constructor
      · rintro ⟨_,x,hx,he⟩
        have eq : x = z := by
          funext i
          fin_cases i
          exact he
        rwa [eq] at hx
      · exact fun hz => ⟨trivial,z,hz,rfl⟩
    · intro x _ z _ y hx hz
      funext i
      fin_cases i
      exact hx.trans hz.symm
end PowerRanks

section Permutations
variable {Z : Type} {f : Z → X}

lemma restrictPermutations (hf : Function.Injective f) (ρ : G →* Equiv.Perm X)
    (closed : ∀ n (a b : Fin n → Z),
      (∃ g, ∀ i, ρ g (f (a i)) = f (b i)) →
      ∃ g, (∀ i, ρ g (f (a i)) = f (b i)) ∧
        ∀ x ∈ Set.range f, ρ g x ∈ Set.range f ∧ (ρ g).symm x ∈ Set.range f) :
    ∃ Q : Subgroup (Equiv.Perm Z),
      (∀ q : Q, ∃ g, ∀ x, ρ g (f x) = f (q.val x)) ∧
      (∀ n (a b : Fin n → Z),
       (∃ g, ∀ i, ρ g (f (a i)) = f (b i)) ↔ ∃ q : Q, ∀ i, q.val (a i) = b i) := by
  classical
  let Q : Subgroup (Equiv.Perm Z) := {
    carrier := {q | ∃ g, ∀ x, ρ g (f x) = f (q x)}
    one_mem' := ⟨1, by simp⟩
    mul_mem' := by
      rintro p q ⟨g,hg⟩ ⟨h,hh⟩
      exact ⟨g*h,fun x => by rw [map_mul,Equiv.Perm.mul_apply,hh,hg]; rfl⟩
    inv_mem' := by
      rintro q ⟨g,hg⟩
      refine ⟨g⁻¹,fun x => ?_⟩
      apply (ρ g).injective
      simp [hg]
  }
  refine ⟨Q,fun q => q.property,fun n a b => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨g,hg,hcl⟩ := closed n a b h
    choose p hp using fun x => (hcl (f x) (Set.mem_range_self x)).1
    choose q hq using fun x => (hcl (f x) (Set.mem_range_self x)).2
    let u : Equiv.Perm Z := {
      toFun := p
      invFun := q
      left_inv := fun x => hf (by rw [hq,hp,Equiv.symm_apply_apply])
      right_inv := fun x => hf (by rw [hp,hq,Equiv.apply_symm_apply])
    }
    exact ⟨⟨u,g,fun x => (hp x).symm⟩,fun i => hf ((hp (a i)).trans (hg i))⟩
  · rintro ⟨q,hq⟩
    obtain ⟨g,hg⟩ := q.property
    exact ⟨g,fun i => by rw [hg,hq]⟩
end Permutations

section TracedActions
variable {Z : Type} {f : Z → X} {D : ∀ n, Set (Set (Fin n → X))}

lemma traceReflect
    (hit : ∀ n, ∀ W : Set (Set (Fin n → X)), W.Countable → W ⊆ D n →
      (∃ z, ∀ S ∈ W, z ∈ S) → ∃ z : Fin n → Z, ∀ S ∈ W, f ∘ z ∈ S)
    (neg : ∀ n, ∀ S ∈ D n, Sᶜ ∈ D n)
    (n : ℕ) (U V : Set (Fin n → X)) (hU : U ∈ D n) (hV : V ∈ D n)
    (h : (fun z => f ∘ z) ⁻¹' U ⊆ (fun z => f ∘ z) ⁻¹' V) : U ⊆ V := by
  intro x hx
  by_contra hx'
  have ss : {U,Vᶜ} ⊆ D n := Set.insert_subset hU (Set.singleton_subset_iff.mpr (neg n _ hV))
  obtain ⟨z,hz⟩ := hit n _ ((Set.countable_singleton _).insert _) ss
    ⟨x,by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rintro _ (rfl|rfl) <;> assumption⟩
  exact hz _ (Set.mem_insert_of_mem _ rfl) (h (hz _ (Set.mem_insert _ _)))

lemma traceProjection
    (hit : ∀ n, ∀ W : Set (Set (Fin n → X)), W.Countable → W ⊆ D n →
      (∃ z, ∀ S ∈ W, z ∈ S) → ∃ z : Fin n → Z, ∀ S ∈ W, f ∘ z ∈ S)
    (pts : ∀ n, ∀ i : Fin n, ∀ x, {b | b i = f x} ∈ D n)
    (n m : ℕ) (S : Set (Fin (n+m) → X)) (hS : S ∈ D (n+m))
    (x : Fin n → Z) :
    (∃ y : Fin m → Z, f ∘ Fin.append x y ∈ S) ↔
    (∃ y : Fin m → X, Fin.append (f ∘ x) y ∈ S) := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨f ∘ y,?_⟩
    have he : Fin.append (f ∘ x) (f ∘ y) = f ∘ Fin.append x y := by
      funext i
      induction i using Fin.addCases <;> simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
    rwa [he]
  · rintro ⟨y,hy⟩
    let P (i : Fin n) := {b : Fin (n+m) → X | b (Fin.castAdd m i) = f (x i)}
    have hW : insert S (Set.range P) ⊆ D (n+m) :=
      Set.insert_subset hS (Set.range_subset_iff.mpr (fun i => pts _ _ _))
    obtain ⟨z,hz⟩ := hit _ _ ((Set.countable_range P).insert _) hW
      ⟨Fin.append (f ∘ x) y,by
        rintro _ (rfl|⟨i,rfl⟩)
        · exact hy
        · simp [P]⟩
    refine ⟨fun i => z (Fin.natAdd n i),?_⟩
    have he : f ∘ Fin.append x (fun i => z (Fin.natAdd n i)) = f ∘ z := by
      funext j
      induction j using Fin.addCases with
      | left i =>
        simp only [Function.comp_apply,Fin.append_left]
        exact (hz _ (Set.mem_insert_of_mem S (Set.mem_range_self i))).symm
      | right i => simp only [Function.comp_apply,Fin.append_right]
    rw [he]
    exact hz _ (Set.mem_insert _ _)
end TracedActions

section RankDescent
variable {Z : Type} {f : Z → X} {D : ∀ n, Set (Set (Fin n → X))}

set_option maxHeartbeats 1200000 in
lemma descendSets
    (sat : IsCountablySaturated L M) (finite : HasFiniteMorleyRank L M)
    (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (Q : Subgroup (Equiv.Perm Z))
    (orbits : ∀ n (a b : Fin n → Z),
       (∃ g, ∀ i, ρ g (f (a i)) = f (b i)) ↔ ∃ q : Q, ∀ i, q.val (a i) = b i)
    (top : ∀ n, Set.univ ∈ D n)
    (neg : ∀ n, ∀ S ∈ D n, Sᶜ ∈ D n)
    (inter : ∀ n, ∀ S ∈ D n, ∀ T ∈ D n, S ∩ T ∈ D n)
    (orb : ∀ n, ∀ a : Fin n → Z, {z | ∃ g, ∀ i, ρ g (f (a i)) = z i} ∈ D n)
    (hit : ∀ n, ∀ W : Set (Set (Fin n → X)), W.Countable → W ⊆ D n →
      (∃ z, ∀ S ∈ W, z ∈ S) → ∃ z : Fin n → Z, ∀ S ∈ W, f ∘ z ∈ S)
    (pts : ∀ a, {z : Fin 1 → X | z 0 = f a} ∈ D 1)
    (pull : ∀ n m (p : Fin n → Fin m), ∀ S ∈ D n, {z | z ∘ p ∈ S} ∈ D m)
    (proj : ∀ n m, ∀ S ∈ D (n+m), {z | ∃ b : Fin m → X, Fin.append z b ∈ S} ∈ D n)
    (hf : Function.Injective f)
    (E : ∀ n, Set (Set (Fin n → Z)))
    (e : ∀ n, E n = {A | ∃ S, (S ∈ D n ∧ IsDefinablePower J S) ∧
        A = (fun z => f ∘ z) ⁻¹' S}) :
    (∀ n, (Set.univ ∈ E n) ∧ (∀ S ∈ E n, Sᶜ ∈ E n) ∧
      (∀ S ∈ E n, ∀ T ∈ E n, S ∩ T ∈ E n) ∧
      (∀ a : Fin n → Z, {z | ∃ q : Q, ∀ i, q.val (a i) = z i} ∈ E n) ∧
      (∃ k, ¬ RankAtLeast (E n) (k+1) Set.univ) ∧
      (∀ s : ℕ → Set (Fin n → Z), (∀ i, s i ∈ E n) →
        (∀ u : Finset ℕ, ∃ z, ∀ i ∈ u, z ∈ s i) → ∃ z, ∀ i, z ∈ s i)) ∧
    (∀ x : Z, {z | z 0 = x} ∈ E 1) ∧
    (∀ n m (p : Fin n → Fin m), ∀ S ∈ E n, {z | z ∘ p ∈ S} ∈ E m) ∧
    (∀ n m, ∀ S ∈ E (n+m), {z | ∃ b : Fin m → Z, Fin.append z b ∈ S} ∈ E n) ∧
    (∀ n k S, S ∈ D n → IsDefinablePower J S →
      RankAtLeast (E n) k ((fun z => f ∘ z) ⁻¹' S) → RankAtLeast (IsDefinablePower J) k S) := by
  have lift (n k : ℕ) (S) (h : S ∈ D n) (hS : IsDefinablePower J S)
      (hr : RankAtLeast (E n) k ((fun z => f ∘ z) ⁻¹' S)) :
      RankAtLeast (IsDefinablePower J) k S := by
    rw [e] at hr
    exact liftTrace (B := fun U => U ∈ D n ∧ IsDefinablePower J U)
      (fun z => f ∘ z) (fun _ hu => hu.2)
      (fun _ _ hu hv => traceReflect hit neg _ _ _ hu.1 hv.1)
      (fun _ hu => ⟨neg n _ hu.1,complDef hu.2⟩) S ⟨h,hS⟩ hr
  refine ⟨fun n => ?_,?_,?_,?_,lift⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [e]
      exact ⟨_,⟨top n,allDef J n⟩,rfl⟩
    · rw [e]
      rintro _ ⟨S,⟨hs,hS⟩,rfl⟩
      exact ⟨_,⟨neg _ _ hs,complDef hS⟩,rfl⟩
    · rw [e]
      rintro _ ⟨S,⟨hs,hS⟩,rfl⟩ _ ⟨T,⟨ht,hT⟩,rfl⟩
      exact ⟨_,⟨inter _ _ hs _ ht,interDef hS hT⟩,rfl⟩
    · rw [e]
      intro a
      exact ⟨_,⟨orb n a,orbitDef act (f ∘ a)⟩,Set.ext fun z => (orbits n a z).symm⟩
    · obtain ⟨k,hk⟩ := powerFinite J finite n
      exact ⟨k,fun hh => hk (lift _ _ _ (top n) (allDef J n) hh)⟩
    · intro s hs h
      rw [e] at hs
      choose S hS he using hs
      obtain ⟨z,hz⟩ := compactPower J sat S (fun i => (hS i).2) (by
        intro u
        obtain ⟨x,hx⟩ := h u
        exact ⟨f ∘ x, fun i hi => by have hh := hx i hi; rw [he] at hh; exact hh⟩)
      obtain ⟨w,hw⟩ := hit n _ (Set.countable_range S)
        (Set.range_subset_iff.mpr fun i => (hS i).1) ⟨z,by rintro _ ⟨i,rfl⟩; exact hz i⟩
      exact ⟨w,fun i => by rw [he]; exact hw _ (Set.mem_range_self i)⟩
  · intro x
    rw [e]
    exact ⟨_,⟨pts x,pointDef J (f x)⟩,Set.ext fun z => (hf.eq_iff).symm⟩
  · intro n m p
    rw [e,e]
    rintro _ ⟨S,⟨hs,hS⟩,rfl⟩
    exact ⟨_,⟨pull _ _ p _ hs,pullDef p hS⟩,rfl⟩
  · intro n m
    rw [e,e]
    rintro _ ⟨S,⟨hs,hS⟩,rfl⟩
    exact ⟨_,⟨proj n m _ hs,projectDef hS⟩,Set.ext (traceProjection hit
      (fun k i x => pull 1 k (fun _ => i) _ (pts x)) _ _ _ hs)⟩
end RankDescent

-- Close small sets of points, transformations and predicates under witnesses
-- for countable systems. Keep witnesses for the required lower rank bounds.
-- Upper bounds follow by reflecting disjointness of the traces.
section Closure
lemma smallHull {U : Type w} {ι : Type*} [Small.{0} ι]
    (A : Set U) [Small.{0} A]
    (op : ι → (ℕ → U) → U) :
    ∃ S : Set U, Small.{0} S ∧ A ⊆ S ∧ ∀ i (x : ℕ → U), (∀ n, x n ∈ S) → op i x ∈ S := by
  classical
  let code (x : ℕ → U) :=
    ((fun (n : ℕ) (a : A) => x n = a.val), fun (n : ℕ) (i : ι) (f : ℕ → ℕ) => x n = op i (x ∘ f))
  let S := {u : U | ∃ x : ℕ → U, x 0 = u ∧ ∀ y, code x = code y → y 0 = u}
  have hsmall : Small.{0} S := by
    choose p hp hu using fun u : S => u.property
    apply small_of_injective (f := fun u : S => code (p u))
    intro a b e
    exact Subtype.ext ((hu a (p b) e).symm.trans (hp b))
  refine ⟨S,hsmall,?_,?_⟩
  · intro a ha
    refine ⟨fun _ => a,rfl,fun y h => ?_⟩
    exact Eq.mp (congrFun (congrFun (congrArg Prod.fst h) 0) ⟨a,ha⟩) rfl
  · intro i x hx
    choose p hp hu using hx
    let q : ℕ → U := fun k => Nat.casesOn k (op i x) (fun n => p n.unpair.1 n.unpair.2)
    let f (n k : ℕ) := (Nat.pair n k).succ
    have he (n) : q ∘ f n = p n := by
      funext k
      change p (Nat.pair n k).unpair.1 (Nat.pair n k).unpair.2 = _
      simp
    refine ⟨q,rfl,fun y h => ?_⟩
    have hy (n) : y (f n 0) = x n := by
      apply hu n (y ∘ f n)
      rw [← he]
      apply Prod.ext
      · funext k a
        exact congrFun (congrFun (congrArg Prod.fst h) (f n k)) a
      · funext k j g
        exact congrFun (congrFun (congrFun (congrArg Prod.snd h) (f n k)) j) (f n ∘ g)
    let z := fun n => f n 0
    have hxz : q ∘ z = x := funext fun n => (congrFun (he n) 0).trans (hp n)
    have hyz : y ∘ z = x := funext hy
    have eq : q 0 = op i (q ∘ z) := by rw [hxz]; rfl
    have e : y 0 = op i (y ∘ z) :=
      Eq.mp (congrFun (congrFun (congrFun (congrArg Prod.snd h) 0) i) z) eq
    rwa [hyz] at e
end Closure

lemma smallClosure {U : Type w} (A : Set U) [Small.{0} A] (hA : A.Nonempty)
    (F : Set U → Set U) (hc : ∀ T, T.Countable → (F T).Countable) :
    ∃ S : Set U, Small.{0} S ∧ A ⊆ S ∧ ∀ T, T.Countable → T ⊆ S → F T ⊆ S := by
  classical
  obtain ⟨a,ha⟩ := hA
  have hu (p : ℕ → U) (b : Bool) :
      (insert a (F (if b then Set.range p else ∅))).Countable := by
    refine (hc _ ?_).insert _
    split
    · exact Set.countable_range _
    · exact Set.countable_empty
  choose g hg using fun p b => (hu p b).exists_eq_range (Set.insert_nonempty _ _)
  obtain ⟨S,hS,hAS,hs⟩ := smallHull A (fun i : Bool × ℕ => fun p => g p i.1 i.2)
  refine ⟨S,hS,hAS,fun T hT ht => ?_⟩
  have hex : ∃ (p : ℕ → U) (b : Bool), (∀ n, p n ∈ S) ∧ T = if b then Set.range p else ∅ := by
    rcases T.eq_empty_or_nonempty with he|he
    · exact ⟨fun _ => a,false,fun _ => hAS ha,he⟩
    · obtain ⟨p,hp⟩ := hT.exists_eq_range he
      exact ⟨p,true,fun n => ht (hp.symm ▸ Set.mem_range_self n),hp⟩
  obtain ⟨p,b,hp,rfl⟩ := hex
  intro x hx
  obtain ⟨n,rfl⟩ := (hg p b).subset (Set.mem_insert_of_mem _ hx)
  exact hs (b,n) p hp

section SmallAction

set_option maxHeartbeats 1600000 in
lemma actionHull (ρ : G →* Equiv.Perm X)
    (A : Set X) (K : Set G) (B : ∀ n, Set (Set (Fin n → X)))
    [Small.{0} A] [Small.{0} K] [∀ n, Small.{0} (B n)] (hA : A.Nonempty) :
    ∃ (Y : Set X) (D : ∀ n, Set (Set (Fin n → X))) (H : Set G),
      Small.{0} Y ∧ A ⊆ Y ∧ K ⊆ H ∧
      (∀ g ∈ H, ∀ x ∈ Y, ρ g x ∈ Y ∧ (ρ g).symm x ∈ Y) ∧
      (∀ n (a b : Fin n → X), (∀ i, a i ∈ Y) → (∀ i, b i ∈ Y) →
        (∃ g, ∀ i, ρ g (a i) = b i) → ∃ g ∈ H, ∀ i, ρ g (a i) = b i) ∧
      (∀ n, B n ⊆ D n ∧ Set.univ ∈ D n ∧
        (∀ S ∈ D n, Sᶜ ∈ D n) ∧ (∀ S ∈ D n, ∀ T ∈ D n, S ∩ T ∈ D n) ∧
        (∀ a : Fin n → X, (∀ i, a i ∈ Y) → {z | ∃ g, ∀ i, ρ g (a i) = z i} ∈ D n) ∧
        (∀ W : Set (Set (Fin n → X)), W.Countable → W ⊆ D n →
          (∃ z, ∀ S ∈ W, z ∈ S) → ∃ z, (∀ i, z i ∈ Y) ∧ ∀ S ∈ W, z ∈ S)) ∧
      (∀ x ∈ Y, {b : Fin 1 → X | b 0 = x} ∈ D 1) ∧
      (∀ n m (f : Fin n → Fin m), ∀ S ∈ D n, {z | z ∘ f ∈ S} ∈ D m) ∧
      (∀ n m, ∀ S ∈ D (n+m), {b : Fin n → X | ∃ a : Fin m → X, Fin.append b a ∈ S} ∈ D n) := by
  classical
  have : Nonempty X := ⟨hA.choose⟩
  let U := X ⊕ (G ⊕ (Σ n : ℕ, Set (Fin n → X)))
  let x : X → U := Sum.inl
  let k : G → U := fun g => Sum.inr (Sum.inl g)
  let d : ∀ n, Set (Fin n → X) → U := fun n S => Sum.inr (Sum.inr ⟨n,S⟩)
  let Y (C : Set U) := x ⁻¹' C
  let H (C : Set U) := k ⁻¹' C
  let D (C : Set U) (n) := d n ⁻¹' C
  let V (C : Set U) (n) := {a : Fin n → X | ∀ i, a i ∈ Y C}
  let g (n) (a b : Fin n → X) := Classical.epsilon (fun h => ∀ i, ρ h (a i) = b i)
  let w (n) (C : Set U) := Classical.epsilon (fun z => ∀ S ∈ D C n, z ∈ S)

  let F (C : Set U) : Set U :=
    (⋃ h ∈ H C, ⋃ a ∈ Y C, {x (ρ h a), x ((ρ h).symm a)}) ∪
    (⋃ n, ⋃ a ∈ V C n, ⋃ b ∈ V C n, {k (g n a b)}) ∪
    (⋃ n, {d n Set.univ}) ∪
    (⋃ n, ⋃ S ∈ D C n, {d n Sᶜ}) ∪
    (⋃ n, ⋃ S ∈ D C n, ⋃ T ∈ D C n, {d n (S ∩ T)}) ∪
    (⋃ n, ⋃ a ∈ V C n, {d n {z | ∃ h, ∀ i, ρ h (a i) = z i}}) ∪
    (⋃ n, ⋃ i, {x (w n C i)}) ∪
    (⋃ a ∈ Y C, {d 1 {b | b 0 = a}}) ∪
    (⋃ n, ⋃ m, ⋃ f : Fin n → Fin m, ⋃ S ∈ D C n, {d m {z | z ∘ f ∈ S}}) ∪
    (⋃ n, ⋃ m, ⋃ S ∈ D C (n+m), {d n {b | ∃ a : Fin m → X, Fin.append b a ∈ S}})
  have hc : ∀ C, C.Countable → (F C).Countable := by
    intro C c
    have cy : (Y C).Countable := c.preimage (show Function.Injective x by intro a b h; exact Sum.inl.inj h)
    have ch : (H C).Countable := c.preimage (show Function.Injective k by intro a b h; exact Sum.inl.inj (Sum.inr.inj h))
    have cd (n) : (D C n).Countable :=
      c.preimage (show Function.Injective (d n) by intro a b h; exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)
    have cv (n) : (V C n).Countable := Set.countable_pi fun _ => cy
    unfold F
    refine ((((((((Set.Countable.union ?_ ?_).union ?_).union ?_).union ?_).union ?_).union ?_).union ?_).union ?_).union ?_
    · exact ch.biUnion fun _ _ => cy.biUnion fun _ _ => (Set.countable_singleton _).insert _
    · exact Set.countable_iUnion fun n => (cv n).biUnion fun _ _ =>
        (cv n).biUnion fun _ _ => Set.countable_singleton _
    · exact Set.countable_iUnion fun _ => Set.countable_singleton _
    · exact Set.countable_iUnion fun n => (cd n).biUnion fun _ _ => Set.countable_singleton _
    · exact Set.countable_iUnion fun n => (cd n).biUnion fun _ _ =>
        (cd n).biUnion fun _ _ => Set.countable_singleton _
    · exact Set.countable_iUnion fun n => (cv n).biUnion fun _ _ => Set.countable_singleton _
    · exact Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_singleton _
    · exact cy.biUnion fun _ _ => Set.countable_singleton _
    · exact Set.countable_iUnion fun n => Set.countable_iUnion fun _ =>
        Set.countable_iUnion fun _ => (cd n).biUnion fun _ _ => Set.countable_singleton _
    · exact Set.countable_iUnion fun n => Set.countable_iUnion fun m =>
        (cd (n+m)).biUnion fun _ _ => Set.countable_singleton _

  let t : A ⊕ (K ⊕ (Σ n, B n)) → U :=
    Sum.elim (fun a => x a.val) (Sum.elim (fun b => k b.val) (fun p => d p.1 p.2.val))
  let a₀ : A := ⟨hA.choose,hA.choose_spec⟩
  obtain ⟨S,hS,hstart,hclose⟩ := smallClosure (Set.range t) ⟨_,Sum.inl a₀,rfl⟩ F hc
  have smallY : Small.{0} (Y S) := by
    apply small_of_injective (f := fun a : Y S => (⟨x a.val,a.property⟩ : S))
    intro a b h
    exact Subtype.ext (Sum.inl.inj (congrArg (fun z : S => z.val) h))
  simp only [F, Set.union_subset_iff,Set.iUnion_subset_iff,Set.insert_subset_iff,
    Set.singleton_subset_iff] at hclose

  refine ⟨Y S,D S,H S,smallY,fun a ha => hstart ⟨.inl ⟨a,ha⟩,rfl⟩,
    fun u hu => hstart ⟨.inr (.inl ⟨u,hu⟩),rfl⟩,?_,?_,?_,?_,?_,?_⟩
  · intro u hu a ha
    let C : Set U := {k u,x a}
    have hC : C.Countable := (Set.countable_singleton _).insert _
    have hCS : C ⊆ S := Set.insert_subset hu (Set.singleton_subset_iff.mpr ha)
    exact (hclose C hC hCS).1.1.1.1.1.1.1.1.1 u (Set.mem_insert _ _) a (by change x a ∈ C; simp [C])
  · intro n a b ha hb hab
    let C := Set.range (x ∘ a) ∪ Set.range (x ∘ b)
    have hC : C.Countable := (Set.countable_range _).union (Set.countable_range _)
    have hCS : C ⊆ S := Set.union_subset (Set.range_subset_iff.mpr ha) (Set.range_subset_iff.mpr hb)
    exact ⟨g n a b,(hclose C hC hCS).1.1.1.1.1.1.1.1.2 n a (fun i => Or.inl ⟨i,rfl⟩)
      b (fun i => Or.inr ⟨i,rfl⟩), Classical.epsilon_spec hab⟩
  · intro n
    refine ⟨fun R hR => hstart ⟨.inr (.inr ⟨n,R,hR⟩),rfl⟩,
      (hclose ∅ Set.countable_empty (Set.empty_subset _)).1.1.1.1.1.1.1.2 n,?_,?_,?_,?_⟩
    · intro R hR
      exact (hclose {d n R} (Set.countable_singleton _) (Set.singleton_subset_iff.mpr hR)).1.1.1.1.1.1.2 n R rfl
    · intro R hR T hT
      let C : Set U := {d n R,d n T}
      have hC : C.Countable := (Set.countable_singleton _).insert _
      have hCS : C ⊆ S := Set.insert_subset hR (Set.singleton_subset_iff.mpr hT)
      exact (hclose C hC hCS).1.1.1.1.1.2 n R (Set.mem_insert _ _) T (by change d n T ∈ C; simp [C])
    · intro a ha
      exact (hclose (Set.range (x ∘ a)) (Set.countable_range _) (Set.range_subset_iff.mpr ha)).1.1.1.1.2
        n a (fun i => ⟨i,rfl⟩)
    · intro W cW hW hw
      let C := d n '' W
      have hC : C.Countable := cW.image _
      have hCS : C ⊆ S := Set.image_subset_iff.mpr hW
      have eq : D C n = W := Set.preimage_image_eq W
        (show Function.Injective (d n) by intro a b h; exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)
      refine ⟨w n C,(hclose C hC hCS).1.1.1.2 n,?_⟩
      unfold w
      rw [eq]
      exact Classical.epsilon_spec hw
  · intro a ha
    exact (hclose {x a} (Set.countable_singleton _) (Set.singleton_subset_iff.mpr ha)).1.1.2 a rfl
  · intro n m f R hR
    exact (hclose {d n R} (Set.countable_singleton _) (Set.singleton_subset_iff.mpr hR)).1.2 n m f R rfl
  · intro n m R hR
    exact (hclose {d (n+m) R} (Set.countable_singleton _) (Set.singleton_subset_iff.mpr hR)).2 n m R rfl
end SmallAction

lemma lowerWitness {X : Type w} {n k : ℕ} (D : Set (Fin n → X) → Prop)
    (h : RankAtLeast D k Set.univ) :
    ∃ B : ∀ m, Set (Set (Fin m → X)), (∀ m, Small.{0} (B m)) ∧
      ∀ (Z : Type) (f : Z → X), Nonempty Z →
      ∀ (C : Set (Set (Fin n → X))) (E : Set (Set (Fin n → Z))),
      B n ⊆ C →
      (∀ U ∈ C, D U → (fun z => f ∘ z) ⁻¹' U ∈ E) →
      (∀ U ∈ C, U.Nonempty → ((fun z => f ∘ z) ⁻¹' U).Nonempty) →
      RankAtLeast E k Set.univ := by
  obtain ⟨A,ca,sa,ha⟩ := countableRankWitness _ h
  have : Countable A := ca
  have sm : Small.{0} A := by
    obtain ⟨u,hu⟩ := Countable.exists_injective_nat A
    exact small_of_injective hu
  let B (m : ℕ) : Set (Set (Fin m → X)) := if h : n = m then h ▸ A else ∅
  have bn : B n = A := by simp [B]
  refine ⟨B,?_,?_⟩
  · intro m
    by_cases hm : n = m
    · subst m
      rw [bn]; exact sm
    · simp only [B,dif_neg hm]
      infer_instance
  · intro Z f hz C E hC he hu
    rw [bn] at hC
    exact ha _ (fun z => f ∘ z) E (fun U hU => he U (hC hU) (sa hU))
      (fun U hU => hu U (hC hU)) (fun _ => ⟨fun _ => Classical.choice hz,trivial⟩)

-- Obtain a normalized chart containing any prescribed small set. A common
-- base ensures that moving its entries within the chart determines the action
-- of the original group element throughout that chart.
section Local
variable {r m : ℕ}
set_option maxHeartbeats 2600000 in
lemma getLocal (h1 : H1) (h2 : H2) (h3 : H3)
    (sat : IsCountablySaturated L M) (finite : HasFiniteMorleyRank L M)
    (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (trans : ∀ x y, ∃ g, ρ g x = y)
    (hr : 1 ≤ r) (ht : r+2 ≤ t)
    (hrank : RankAtLeast (IsDefinableSubset J) r Set.univ ∧
        ¬ RankAtLeast (IsDefinableSubset J) (r+1) Set.univ)
    (a : Fin t → X) (d : ℕ) (hu : RankAtLeast (IsDefinablePower J) d (Set.univ : Set (Fin t → X)))
    (hc : ¬ RankAtLeast (IsDefinablePower J) d {z | ¬∃ g, ∀ i, ρ g (a i) = z i})
    (b : Fin m → X) (hb : ∀ g, (∀ i, ρ g (b i) = b i) → g = 1)
    (A : Set X) [Small.{0} A] :
    t = r+2 ∧ ∃ Y : Set X, Small.{0} Y ∧ A ⊆ Y ∧ Set.range b ⊆ Y ∧
      ∃ (F : Type) (_ : Field F), IsAlgClosed F ∧
      ∃ j : Projectivization F (Fin (r+1) → F) → X,
        Function.Injective j ∧ Set.range j = Y ∧
        (∀ (i : Fin t) (v : Fin (r+1) → F) (hv : v ≠ 0),
          (∀ k, v k = if i.val = r+1 ∨ i.val = k.val then 1 else 0) →
          j (Projectivization.mk _ v hv) = a i) ∧
        (∀ p : ProjectiveLinearGroup F r, ∃ g, ∀ x, ρ g (j x) = j (p.val x)) ∧
        (∀ g, (∀ i, ρ g (b i) ∈ Y) → ∃ p : ProjectiveLinearGroup F r,
          ∀ x, ρ g (j x) = j (p.val x)) := by
  classical
  obtain ⟨R,sR,wR⟩ := lowerWitness _ ((oneRank J r).mp hrank.1)
  obtain ⟨T,sT,wT⟩ := lowerWitness _ hu
  let U (n : ℕ) : Set (Fin (n+n) → X) := {z | ∃ g, ∀ i : Fin n,
    ρ g (z (Fin.castAdd n i)) = z (Fin.natAdd n i)}
  let B (m : ℕ) := Set.range (fun p : {n : ℕ // n+n=m} =>
    Eq.mp (congrArg (fun k => Set (Fin k → X)) p.property) (U p.val))
  let W (n) := R n ∪ (T n ∪ B n)
  have ws : ∀ n, Small.{0} (W n) := by
    intro n
    unfold W B
    infer_instance
  have : Infinite X := infiniteOfRank r hr hrank.1
  obtain ⟨move,sym⟩ := genericProperties act a d hu hc
  choose mover hmove hne using move
  let P := Set.range (fun i => ρ (mover i) (a i)) ∪ A ∪ Set.range b ∪ Set.range a
  have pn : P.Nonempty := ⟨_, Or.inr (Set.mem_range_self (⟨0,by omega⟩ : Fin t))⟩
  obtain ⟨Y,D,H,sy,py,_,closed,reflOrb,hD,dpt,pull,proj⟩ :=
    actionHull ρ P {1} W pn
  have ay : Set.range a ⊆ Y := Set.Subset.trans Set.subset_union_right py
  have by' : Set.range b ⊆ Y := fun _ h => py (Or.inl (Or.inr h))
  let Z := Shrink.{0} Y
  let f : Z → X := fun z => ((equivShrink Y).symm z).val
  have hf : Function.Injective f := Subtype.val_injective.comp (equivShrink Y).symm.injective
  have yr : Set.range f = Y := by
    ext x
    exact ⟨by rintro ⟨z,rfl⟩; exact ((equivShrink Y).symm z).property,
      fun hx => ⟨equivShrink Y ⟨x,hx⟩,by simp [f]⟩⟩
  have hy (z : Z) : f z ∈ Y := yr ▸ Set.mem_range_self z
  have htup {n} (x : Fin n → X) (hx : Set.range x ⊆ Y) : ∃ z : Fin n → Z, f ∘ z = x := by
    rw [← yr] at hx
    choose z hz using fun i => hx (Set.mem_range_self i)
    exact ⟨z,funext hz⟩
  obtain ⟨u,ea⟩ := htup a ay
  obtain ⟨v,eb⟩ := htup b by'
  have nz : Nonempty Z := ⟨u ⟨0,by omega⟩⟩
  obtain ⟨Q,hq,hqo⟩ := restrictPermutations hf ρ (by
    intro n x y h
    obtain ⟨g,hg,he⟩ := reflOrb n (f ∘ x) (f ∘ y) (fun i => hy _) (fun i => hy _) h
    exact ⟨g,he,by rw [yr]; exact closed g hg⟩)
  have hit (n) (W : Set (Set (Fin n → X))) (cw : W.Countable) (sw : W ⊆ D n)
      (hw : ∃ z, ∀ S ∈ W, z ∈ S) : ∃ z : Fin n → Z, ∀ S ∈ W, f ∘ z ∈ S := by
    obtain ⟨x,hx,hxx⟩ := (hD n).2.2.2.2.2 W cw sw hw
    obtain ⟨z,hz⟩ := htup x (Set.range_subset_iff.mpr hx)
    exact ⟨z,by rwa [hz]⟩
  let E (n) : Set (Set (Fin n → Z)) := {U | ∃ S, (S ∈ D n ∧ IsDefinablePower J S) ∧
        U = (fun z => f ∘ z) ⁻¹' S}
  obtain ⟨hd,pt,im,pr,lift⟩ := descendSets sat finite act Q hqo (fun n => (hD n).2.1)
    (fun n => (hD n).2.2.1) (fun n => (hD n).2.2.2.1)
    (fun n z => (hD n).2.2.2.2.1 (f ∘ z) (fun i => hy _)) hit
    (fun x => dpt _ (hy x)) pull proj hf E (fun _ => rfl)

  have hit' (n) (U) (h : U ∈ D n) (un : U.Nonempty) :
      ((fun z : Fin n → Z => f ∘ z) ⁻¹' U).Nonempty := by
    obtain ⟨x,hx⟩ := un
    obtain ⟨z,hz⟩ := hit n {U} (Set.countable_singleton _) (Set.singleton_subset_iff.mpr h)
      ⟨x,by simpa using hx⟩
    exact ⟨z,hz U rfl⟩
  have rl := wR Z f nz (D 1) (E 1) (fun _ h => (hD 1).1 (Or.inl h))
    (fun U h h' => ⟨U,⟨h,h'⟩,rfl⟩) (hit' 1)
  have ru : ¬ RankAtLeast (E 1) (r+1) Set.univ :=
    fun h => hrank.2 ((oneRank J _).mpr (lift _ _ _ (hD 1).2.1 (allDef J 1) h))
  have dl := wT Z f nz (D t) (E t) (fun _ h => (hD t).1 (Or.inr (Or.inl h)))
    (fun U h h' => ⟨U,⟨h,h'⟩,rfl⟩) (hit' t)
  have gen : ∃ k, RankAtLeast (E t) k Set.univ ∧
      ¬ RankAtLeast (E t) k {z | ¬∃ q : Q, ∀ i, q.val (u i) = z i} := by
    refine ⟨d,dl,fun h => hc ?_⟩
    apply lift t d _ ((hD t).2.2.1 _ ((hD t).2.2.2.2.1 a (Set.range_subset_iff.mp ay)))
      (complDef (orbitDef act a))
    convert! h using 1
    ext z
    rw [← ea]
    exact not_congr (hqo t u z)
  have tr (x y : Z) : ∃ q : Q, q.val x = y := by
    obtain ⟨g,hg⟩ := trans (f x) (f y)
    obtain ⟨q,h⟩ := (hqo 1 (fun _ => x) (fun _ => y)).mp ⟨g,fun _ => hg⟩
    exact ⟨q,h 0⟩
  have eqBase (g h : G) (he : ∀ i, ρ g (b i) = ρ h (b i)) : g = h := by
    symm
    apply inv_mul_eq_one.mp
    exact hb _ (fun i => by simp [map_mul,he])
  have uni (n : ℕ) : {z : Fin (n+n) → Z | ∃ q : Q, ∀ i : Fin n,
      q.val (z (Fin.castAdd n i)) = z (Fin.natAdd n i)} ∈ E (n+n) := by
    have uD : U n ∈ D (n+n) := (hD _).1 (Or.inr (Or.inr ⟨⟨n,rfl⟩,rfl⟩))
    exact ⟨U n,⟨uD,uniformDef act n⟩,Set.ext fun z =>
      (hqo n (fun i => z (Fin.castAdd n i)) (fun i => z (Fin.natAdd n i))).symm⟩

  have mov (i : Fin t) : ∃ q : Q, (∀ j, j ≠ i → q.val (u j) = u j) ∧ q.val (u i) ≠ u i := by
    obtain ⟨w,hw⟩ := htup (fun j => ρ (mover i) (a j)) (by
      rintro _ ⟨j,rfl⟩
      by_cases hj : j = i
      · subst j
        exact py (Or.inl (Or.inl (Or.inl ⟨i,rfl⟩)))
      · change ρ (mover i) (a j) ∈ Y
        rw [hmove i j hj]
        exact ay (Set.mem_range_self j))
    obtain ⟨q,hq'⟩ := (hqo t u w).mp ⟨mover i,fun j =>
      (congrArg (ρ (mover i)) (congrFun ea j)).trans (congrFun hw j).symm⟩
    refine ⟨q,fun j hj => ?_,fun h => hne i ?_⟩
    · rw [hq']
      exact hf (((congrFun hw j).trans (hmove i j hj)).trans (congrFun ea j).symm)
    · exact (congrFun hw i).symm.trans ((congrArg f ((hq' i).symm.trans h)).trans (congrFun ea i))
  have perm (σ : Equiv.Perm (Fin t)) : ∃ q : Q, ∀ i, q.val (u i) = u (σ i) := by
    obtain ⟨g,hg⟩ := sym σ
    exact (hqo t u (u ∘ σ)).mp ⟨g,fun i =>
      (congrArg (ρ g) (congrFun ea i)).trans ((hg i).trans (congrFun ea (σ i)).symm)⟩
  have hm (y : Fin t → Z) (hy : ∀ q : Q, (∀ i, q.val (y i) = y i) → q = 1) :
      ∃ q : Q, ∀ i, q.val (u i) = y i := by
    obtain ⟨k,hk,hc⟩ := gen
    exact abstractMaximal (D := E) Q.subtype (fun n => (hd n).2.1)
      (fun n => (hd n).2.2.1) (fun n => (hd n).2.2.2.1) im pr u k hk hc y
      (fun q h i => by rw [hy q h]; rfl)
  obtain ⟨y,hy⟩ := h1 Z Q E hd pt im pr uni tr r t hr ht rl ru u gen mov perm hm (by
    refine ⟨m,v,fun q he => ?_⟩
    obtain ⟨g,hg⟩ := hq q
    have eg : g = 1 := hb g (fun i => by rw [← eb,Function.comp_apply,hg,he])
    exact Subtype.ext (Equiv.Perm.ext fun x => hf (by rw [← hg,eg]; simp)))
  obtain ⟨w,hw⟩ := hm y hy
  have sharp (q : Q) (he : ∀ i, q.val (u i) = u i) : q = 1 := by
    have eq : w * q * w⁻¹ = 1 := hy _ (by
      intro i
      change w.val (q.val (w.val.symm (y i))) = y i
      rw [← hw, Equiv.symm_apply_apply, he])
    exact mul_left_cancel (show w * q = w * 1 by simpa using mul_inv_eq_one.mp eq)
  have te := h2 Z Q E hd pt im pr uni tr r t hr ht rl ru u gen mov perm hm sharp
  obtain ⟨F,hF,alg,e₀,inc⟩ := h3 Z Q E hd pt im pr uni tr r t hr ht rl ru u gen mov perm hm sharp te
  obtain ⟨e,frame,full⟩ := completeChart Q u te hm e₀ inc

  let j := f ∘ e.symm
  refine ⟨te,Y,sy,(fun _ h => py (Or.inl (Or.inl (Or.inr h)))),by',F,hF,alg,j,
    hf.comp e.symm.injective,?_,?_,?_,?_⟩
  · rw [← yr,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
  · intro i v hv hh
    rw [← frame i v hv hh,← ea]
    simp [j]
  · intro p
    obtain ⟨q,hp⟩ := (full p.val).mp p.property
    obtain ⟨g,hg⟩ := hq q
    refine ⟨g,fun x => ?_⟩
    change ρ g (f (e.symm x)) = f (e.symm (p.val x))
    rw [hg]
    exact congrArg f (e.injective (by simp [hp]))
  · intro g hg
    obtain ⟨w,hw⟩ := htup (fun i => ρ g (b i)) (Set.range_subset_iff.mpr hg)
    obtain ⟨q,hqv⟩ := (hqo m v w).mp ⟨g,fun i => by
      rw [show f (v i) = _ from congrFun eb i]
      exact (congrFun hw i).symm⟩
    obtain ⟨l,hl⟩ := hq q
    have el := eqBase l g (fun i => by
      rw [← show f (v i) = b i from congrFun eb i,hl,hqv,show f (v i) = b i from congrFun eb i]
      exact congrFun hw i)
    subst l
    let p := e.permCongrHom q.val
    have hp (x) : e (q.val x) = p (e x) := by
      change _ = e (q.val (e.symm (e x)))
      simp
    refine ⟨⟨p,(full p).mpr ⟨q,hp⟩⟩,fun x => ?_⟩
    change ρ g (f (e.symm x)) = f (e.symm (p x))
    rw [hl]
    exact congrArg f (e.injective (by simp [hp]))
end Local

section GlueFields
variable {ι : Type w} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable (K : ι → Type) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
  (s : ∀ i j : ι, i ≤ j → K i →+* K j)

lemma makeField [DirectedSystem K (fun i j h => s i j h)] :
    ∃ (F : Type w) (_ : Field F), IsAlgClosed F ∧
      ∃ f : ∀ i, K i →+* F,
      (∀ i j (h : i ≤ j) x, f j (s i j h x) = f i x) ∧
      ∀ n (x : Fin n → F), ∃ i, ∃ y : Fin n → K i, f i ∘ y = x := by
  classical
  let F := Ring.DirectLimit K (fun i j h => s i j h)
  let f : ∀ i, K i →+* F := Ring.DirectLimit.of K (fun i j h => s i j h)
  have comp (i j) (h : i ≤ j) (x) : f j (s i j h x) = f i x :=
    Ring.DirectLimit.of_f h x
  have co (x : F) : ∃ i a, f i a = x := Ring.DirectLimit.exists_of x
  have hf : IsField F := by
    refine ⟨?_,mul_comm,?_⟩
    · let i : ι := Classical.ofNonempty
      exact ⟨f i 0,f i 1,fun h => zero_ne_one
        (Ring.DirectLimit.of_injective s (fun _ _ _ => RingHom.injective _) i h)⟩
    · intro x hx
      obtain ⟨i,y,rfl⟩ := co x
      have hy : y ≠ 0 := fun h => hx (by rw [h,map_zero])
      exact ⟨f i y⁻¹,by rw [← map_mul,mul_inv_cancel₀ hy,map_one]⟩
  let _ : Field F := hf.toField
  have stage {α : Type} [Finite α] (x : α → F) : ∃ i, ∀ a, x a ∈ Set.range (f i) := by
    choose j y hy using fun a => co (x a)
    obtain ⟨i,hi⟩ := Finite.exists_le j
    exact ⟨i,fun a => ⟨s _ i (hi a) (y a), (comp _ _ _ _).trans (hy a)⟩⟩
  refine ⟨F,inferInstance,?_,f,comp,?_⟩
  · apply IsAlgClosed.of_exists_root
    intro p pm pi
    obtain ⟨i,hi⟩ := stage (fun n : p.support => p.coeff n.val)
    have lift : p ∈ Polynomial.lifts (f i) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      by_cases h : n ∈ p.support
      · exact hi ⟨n,h⟩
      · exact ⟨0,by rw [map_zero]; exact (not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr h)).symm⟩
    obtain ⟨q,hq⟩ := (Polynomial.mem_lifts _).mp lift
    have hn : q.degree ≠ 0 := by
      intro hq0
      have hp : (q.map (f i)).degree ≤ q.degree := Polynomial.degree_map_le
      rw [hq,hq0] at hp
      exact (Polynomial.degree_pos_of_irreducible pi).not_ge hp
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root q hn
    exact ⟨f i a,by rw [← hq, Polynomial.eval_map_apply,ha,map_zero]⟩
  · intro n x
    obtain ⟨i,hi⟩ := stage x
    choose y hy using hi
    exact ⟨i,y,funext hy⟩
end GlueFields

section Embed
variable {K : Type} {F : Type w} [Field K] [Field F] {n : ℕ}

lemma projectiveExtension (σ : K →+* F) :
    ∃ j : Projectivization K (Fin n → K) → Projectivization F (Fin n → F),
    Function.Injective j ∧ ∀ x hx, ∃ hy : σ ∘ x ≠ 0,
      j (Projectivization.mk _ x hx) = Projectivization.mk _ (σ ∘ x) hy := by
  have hn (x : Fin n → K) (h : x ≠ 0) : σ ∘ x ≠ 0 := by
    intro e
    exact h (funext fun i => σ.injective ((congrFun e i).trans (map_zero σ).symm))
  let j (p : Projectivization K (Fin n → K)) :=
    Projectivization.mk F (σ ∘ p.rep) (hn _ p.rep_nonzero)
  have hj (x : Fin n → K) (hx : x ≠ 0) :
      j (Projectivization.mk _ x hx) = Projectivization.mk _ (σ ∘ x) (hn x hx) := by
    let p := Projectivization.mk K x hx
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff K p.rep x p.rep_nonzero hx).mp p.mk_rep
    apply (Projectivization.mk_eq_mk_iff F (σ ∘ p.rep) (σ ∘ x) _ _).mpr
    refine ⟨Units.map σ.toMonoidHom c,?_⟩
    funext i
    change σ c.val * σ (x i) = σ (p.rep i)
    exact (map_mul σ _ _).symm.trans (congrArg σ (congrFun hc i))
  refine ⟨j,?_,fun x hx => ⟨_,hj x hx⟩⟩
  intro p q
  induction p using Projectivization.ind with
  | h x hx =>
    induction q using Projectivization.ind with
    | h y hy =>
      rw [hj,hj,Projectivization.mk_eq_mk_iff,Projectivization.mk_eq_mk_iff]
      rintro ⟨c,hc⟩
      have hmul (i) : c.val * σ (y i) = σ (x i) := congrFun hc i
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
      have hs : σ (y i) ≠ 0 := fun h => hi (σ.injective (h.trans (map_zero σ).symm))
      let b := x i / y i
      have hb : σ b = c.val := by
        unfold b
        rw [map_div₀, ← hmul i,mul_div_cancel_right₀ _ hs]
      have nz : b ≠ 0 := fun h => c.ne_zero (hb.symm.trans (by rw [h,map_zero]))
      refine ⟨Units.mk0 b nz, funext fun k => ?_⟩
      change b * y k = x k
      apply σ.injective
      rw [map_mul,hb,hmul]
end Embed

section LinearTransfer
variable {K : Type} {F : Type w} [Field K] [Field F] {r n : ℕ}

lemma extendLinear (σ : K →+* F) (A : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    ∃ B : (Fin n → F) ≃ₗ[F] (Fin n → F), ∀ x, B (σ ∘ x) = σ ∘ (A x) := by
  let u (P : Module.End K (Fin n → K)) := Matrix.toLin' ((LinearMap.toMatrix' P).map σ)
  have inv (P Q : Module.End K (Fin n → K)) (h : P.comp Q = LinearMap.id) :
      (u P).comp (u Q) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [u,LinearMap.comp_apply, Matrix.toLin'_apply,Matrix.mulVec_mulVec,
      ← Matrix.map_mul, ← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id,
      Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.one_mulVec,LinearMap.id_apply]
  refine ⟨LinearEquiv.ofLinearMap _ _ (inv A.toLinearMap A.symm.toLinearMap
    (LinearMap.ext fun x => A.apply_symm_apply x)) (inv A.symm.toLinearMap A.toLinearMap
    (LinearMap.ext fun x => A.symm_apply_apply x)),fun x => ?_⟩
  change u A.toLinearMap (σ ∘ x) = σ ∘ (A.toLinearMap x)
  unfold u
  rw [Matrix.toLin'_apply]
  funext i
  rw [← RingHom.map_mulVec,← Matrix.toLin'_apply]
  simp

lemma extendProjectivity (σ : K →+* F)
    (u : Projectivization K (Fin (r+1) → K) → Projectivization F (Fin (r+1) → F))
    (hu : ∀ x hx, ∃ hy : σ ∘ x ≠ 0,
      u (Projectivization.mk _ x hx) = Projectivization.mk _ (σ ∘ x) hy)
    (p : ProjectiveLinearGroup K r) :
    ∃ q : ProjectiveLinearGroup F r, ∀ x, u (p.val x) = q.val (u x) := by
  obtain ⟨p,A,rfl⟩ := p
  obtain ⟨B,hB⟩ := extendLinear σ A
  refine ⟨⟨_,B,rfl⟩,fun x => ?_⟩
  change u (A • x) = B • u x
  induction x using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.smul_mk]
    obtain ⟨_,h1⟩ := hu v hv
    obtain ⟨_,h2⟩ := hu (A • v) (by
      intro h
      exact hv (A.injective (h.trans (map_zero A).symm)))
    rw [h2,h1,Projectivization.smul_mk]
    congr 1
    exact (hB v).symm
end LinearTransfer

section Pasting
variable {ι : Type w} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

omit [Nonempty ι] in
lemma pasteMaps {P : ι → Type} {V : Type w} (j : ∀ i, P i → X) (u : ∀ i, P i → V)
    (hj : ∀ i, Function.Injective (j i)) (hu : ∀ i, Function.Injective (u i))
    (cj : ∀ x, ∃ i y, j i y = x) (cu : ∀ x, ∃ i y, u i y = x)
    (inc : ∀ i k, i ≤ k → ∀ x, ∃ y, j k y = j i x ∧ u k y = u i x) :
    ∃ e : X ≃ V, ∀ i x, e (j i x) = u i x := by
  classical
  have eq (i k) (x : P i) (y : P k) : j i x = j k y ↔ u i x = u k y := by
    obtain ⟨l,h1,h2⟩ := exists_ge_ge i k
    obtain ⟨a,ha,ha'⟩ := inc i l h1 x
    obtain ⟨b,hb,hb'⟩ := inc k l h2 y
    rw [← ha,← hb,← ha',← hb',(hj l).eq_iff,(hu l).eq_iff]
  choose f p hp using cj
  let e := fun x => u (f x) (p x)
  have he (i) (x : P i) : e (j i x) = u i x := (eq _ _ _ _).mp (hp _)
  have bi : Function.Bijective e := by
    constructor
    · intro x y h
      exact (hp x).symm.trans (((eq _ _ _ _).mpr h).trans (hp y))
    · intro x
      obtain ⟨i,y,rfl⟩ := cu x
      exact ⟨_,he i y⟩
  exact ⟨Equiv.ofBijective e bi,he⟩

set_option maxHeartbeats 1200000 in
lemma combine (r : ℕ) (K : ι → Type) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
    (j : ∀ i, Projectivization (K i) (Fin (r+1) → K i) → X)
    (hj : ∀ i, Function.Injective (j i))
    (cj : ∀ x, ∃ i y, j i y = x)
    (tr : ∀ i k, i ≤ k →
      ∃! σ : K i →+* K k, ∀ (x : Fin (r+1) → K i) (hx : x ≠ 0),
        ∃ hy : σ ∘ x ≠ 0, j k (Projectivization.mk _ (σ ∘ x) hy) = j i (Projectivization.mk _ x hx)) :
    ∃ (F : Type w) (_ : Field F), IsAlgClosed F ∧
      ∃ e : X ≃ Projectivization F (Fin (r+1) → F),
        ∀ i (p : ProjectiveLinearGroup (K i) r), ∃ q : ProjectiveLinearGroup F r,
          ∀ x, e (j i (p.val x)) = q.val (e (j i x)) := by
  classical
  choose s hs huniq using tr
  have ds : DirectedSystem K (fun i k h => s i k h) := by
    constructor
    · intro i x
      have e := huniq i i le_rfl (RingHom.id (K i)) (by
        intro v hv
        exact ⟨hv,rfl⟩)
      exact DFunLike.congr_fun e.symm x
    · intro k l i hil hlk x
      have e := huniq i k (hil.trans hlk) ((s l k hlk).comp (s i l hil)) (by
        intro v hv
        obtain ⟨h1,e1⟩ := hs i l hil v hv
        obtain ⟨h2,e2⟩ := hs l k hlk _ h1
        exact ⟨h2,e2.trans e1⟩)
      exact DFunLike.congr_fun e x
  obtain ⟨F,hF,alg,f,hf,stage⟩ := makeField K s
  choose u hu udef using fun i => projectiveExtension (n := r+1) (f i)
  have cu : ∀ x, ∃ i y, u i y = x := by
    intro x
    induction x using Projectivization.ind with
    | h v hv =>
      obtain ⟨i,y,rfl⟩ := stage (r+1) v
      have hy : y ≠ 0 := by
        intro h
        exact hv (funext fun l => by simp [h])
      obtain ⟨_,e⟩ := udef i y hy
      exact ⟨i,_,e⟩
  have inc : ∀ i k, i ≤ k → ∀ x, ∃ y, j k y = j i x ∧ u k y = u i x := by
    intro i k h x
    induction x using Projectivization.ind with
    | h v hv =>
      obtain ⟨hw,ew⟩ := hs i k h v hv
      obtain ⟨_,e1⟩ := udef i v hv
      obtain ⟨_,e2⟩ := udef k _ hw
      refine ⟨_,ew,?_⟩
      rw [e1,e2]
      congr 1
      exact funext fun l => hf i k h (v l)
  obtain ⟨e,he⟩ := pasteMaps j u hj hu cj cu inc
  refine ⟨F,hF,alg,e,fun i p => ?_⟩
  obtain ⟨q,hq⟩ := extendProjectivity (f i) (u i) (udef i) p
  exact ⟨q,fun x => by rw [he,he,hq]⟩
end Pasting

-- Normalized inclusions of charts are induced by unique field embeddings.
-- Shears detect support. On each coordinate pair, dilations and
-- shears recover multiplication and addition on ratios, including in rank one.
section Affine
variable {K E : Type} [Field K] [Field E] {n : ℕ}
variable {i j : Fin n}

lemma column (j : Fin n) (w : Fin n → K) (hw : 1 + w j ≠ 0) :
    ∃ A : (Fin n → K) ≃ₗ[K] (Fin n → K),
      (∀ x, A x = x + x j • w) ∧
      (∀ k, k ≠ j → A (Pi.single k 1) = Pi.single k 1) := by
  classical
  let f : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x => x + x j • w
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add,mul_smul] }
  have hin : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    change x + x j • w = 0 at hx
    have h : x j * (1 + w j) = 0 := by simpa [mul_add] using congrFun hx j
    rw [(mul_eq_zero.mp h).resolve_right hw,zero_smul,add_zero] at hx
    exact hx
  let A := LinearEquiv.ofInjectiveEndo f hin
  refine ⟨A,fun _ => rfl,fun k h => ?_⟩
  change Pi.single k (1:K) + ((Pi.single k (1:K) : Fin n → K) j) • w = _
  simp [h.symm]

lemma axisLaw (B : (Fin n → E) ≃ₗ[E] (Fin n → E))
    (axis : ∀ k, k ≠ j → ∃ a : E, a ≠ 0 ∧ B (Pi.single k 1) = a • Pi.single k 1)
    (hij : i ≠ j) :
    ∃ c d : E, c ≠ 0 ∧ d ≠ 0 ∧
      (∀ y, B y j = c * y j) ∧ ∀ y, B y i = d * y i + B (Pi.single j 1) i * y j := by
  classical
  obtain ⟨d,hd,he⟩ := axis i hij
  have sum (y : Fin n → E) (k) : B y k = ∑ l, y l * B (Pi.single l 1) k := by
    have e : y = ∑ l, y l • (Pi.single l (1:E)) := by
      ext p
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [e,map_sum,Finset.sum_apply]
    simp
  have hj (y : Fin n → E) : B y j = B (Pi.single j 1) j * y j := by
    rw [sum,Finset.sum_eq_single j]
    · exact mul_comm _ _
    · intro k _ hk
      obtain ⟨a,_,h⟩ := axis k hk
      simp [h,hk.symm]
    · simp
  refine ⟨_,d,?_,hd,hj,?_⟩
  · intro hz
    have e := hj (B.symm (Pi.single j 1))
    simp [hz] at e
  · intro y
    rw [sum,← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_eq_single_of_mem i
      (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩)]
    · rw [he]
      simp [mul_comm, add_comm]
    · intro k hk hki
      obtain ⟨a,_,h⟩ := axis k (Finset.mem_erase.mp hk).1
      simp [h,hki.symm]

lemma columnRatio
    (T : (Fin n → K) → Fin n → E)
    (axis : ∀ k, ∃ a : E, a ≠ 0 ∧ T (Pi.single k 1) = a • Pi.single k 1)
    (lin : ∀ A : (Fin n → K) ≃ₗ[K] (Fin n → K),
      ∃ B : (Fin n → E) ≃ₗ[E] (Fin n → E), ∀ x, ∃ c : E, c ≠ 0 ∧ B (T x) = c • T (A x))
    (hij : i ≠ j) (w : Fin n → K) (hw : 1 + w j ≠ 0) :
    ∃ d : E, d ≠ 0 ∧
      (∀ x, T (x + x j • w) j ≠ 0 ↔ T x j ≠ 0) ∧
      ∀ x, T x j ≠ 0 → T (x + x j • w) i / T (x + x j • w) j =
        d * (T x i / T x j) + T (Pi.single j 1 + w) i / T (Pi.single j 1 + w) j := by
  obtain ⟨A,ha,ha'⟩ := column j w hw
  obtain ⟨B,hb⟩ := lin A
  have haxis (k) (hk : k ≠ j) :
      ∃ a : E, a ≠ 0 ∧ B (Pi.single k 1) = a • Pi.single k 1 := by
    obtain ⟨u,hu,he⟩ := axis k
    obtain ⟨v,hv,h⟩ := hb (Pi.single k 1)
    rw [ha' k hk,he,map_smul,smul_comm v] at h
    exact ⟨v,hv,smul_right_injective _ hu h⟩
  obtain ⟨c,d,hc,hd,hj,hi⟩ := axisLaw B haxis hij
  have hn (x) : T (A x) j ≠ 0 ↔ T x j ≠ 0 := by
    obtain ⟨u,hu,h⟩ := hb x
    have he : c * T x j = u * T (A x) j := (hj (T x)).symm.trans (congrFun h j)
    simpa [hu,hc] using (show u * T (A x) j ≠ 0 ↔ c * T x j ≠ 0 by rw [he])
  have hr (x) (hx : T x j ≠ 0) :
      T (A x) i / T (A x) j =
      d / c * (T x i / T x j) + B (Pi.single j 1) i / c := by
    obtain ⟨u,hu,h⟩ := hb x
    have he : c * T x j = u * T (A x) j := (hj (T x)).symm.trans (congrFun h j)
    have he' : d * T x i + B (Pi.single j 1) i * T x j = u * T (A x) i :=
      (hi (T x)).symm.trans (congrFun h i)
    rw [← mul_div_mul_left _ _ hu, ← he',← he]
    field_simp
  obtain ⟨u,hu,he⟩ := axis j
  have h0 := hr (Pi.single j 1) (by simp [he,hu])
  simp only [ha,Pi.single_eq_same,one_smul,he,Pi.smul_apply,Pi.single_eq_of_ne hij,
    smul_zero,zero_div,mul_zero,zero_add] at h0
  refine ⟨d/c,div_ne_zero hd hc,fun x => by rw [← ha]; exact hn _,fun x hx => ?_⟩
  rw [← ha,hr x hx,h0]

variable (T : (Fin n → K) → Fin n → E)
variable (axis : ∀ k, ∃ a : E, a ≠ 0 ∧ T (Pi.single k 1) = a • Pi.single k 1)
variable (one : ∃ a : E, a ≠ 0 ∧ T 1 = a • (1 : Fin n → E))
variable (lin : ∀ A : (Fin n → K) ≃ₗ[K] (Fin n → K),
      ∃ B : (Fin n → E) ≃ₗ[E] (Fin n → E), ∀ x, ∃ c : E, c ≠ 0 ∧ B (T x) = c • T (A x))
variable (scale : ∀ (x : Fin n → K) (t : K), t ≠ 0 → ∃ a : E, T (t • x) = a • T x)
include axis lin scale

lemma ratioScale (hij : i ≠ j) (t : K) (ht : t ≠ 0) :
    ∃ d : E, d ≠ 0 ∧ ∀ x, T x j ≠ 0 →
      let y := x + x j • ((t-1) • (Pi.single j 1 : Fin n → K))
      T y j ≠ 0 ∧ T y i / T y j = d * (T x i / T x j) := by
  let e : Fin n → K := Pi.single j 1
  obtain ⟨d,hd,hn,h⟩ := columnRatio T axis lin hij ((t-1) • e) (by simpa [e] using ht)
  obtain ⟨a,ha⟩ := scale e t ht
  obtain ⟨u,_,hu⟩ := axis j
  have h0 : T (e + (t-1) • e) i = 0 := by
    rw [sub_smul,one_smul,add_sub_cancel,ha]
    simp [e,hu,hij]
  change T (Pi.single j 1 + (t-1) • e) i = 0 at h0
  exact ⟨d,hd,fun x hx => ⟨(hn _).mpr hx,by simpa only [h0,zero_div,add_zero] using h x hx⟩⟩

lemma ratioShift [Infinite K] (hij : i ≠ j) (w : Fin n → K) (hw : w j = 0) :
    ∃ b : E, ∀ x, T x j ≠ 0 →
      let y := x + x j • w
      T y j ≠ 0 ∧ T y i / T y j = T x i / T x j + b := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp at ht
  let v := (t-1)⁻¹ • w
  have hv : v j = 0 := by simp [v,hw]
  let r := fun x => T x i / T x j
  let A := fun x : Fin n → K => x + x j • v
  let D := fun x : Fin n → K => x + x j • ((t-1) • (Pi.single j 1 : Fin n → K))
  have ht' : t-1 ≠ 0 := sub_ne_zero.mpr ht.2
  have hrel : t • v = w + v := by
    have h : (t-1) • v = w := smul_inv_smul₀ ht' _
    rw [sub_smul,one_smul] at h
    exact sub_eq_iff_eq_add.mp h
  obtain ⟨d,hd,hD⟩ := ratioScale T axis lin scale hij t ht.1
  obtain ⟨c,_,hn,hA⟩ := columnRatio T axis lin hij v (by simp [hv])
  let b := r (Pi.single j 1 + v)
  refine ⟨(b-d*b)/d,fun x hx => ?_⟩
  let y := x - x j • v
  have hy : y j = x j := by simp [y,hv]
  have e1 : A y = x := by unfold A; rw [hy]; exact sub_add_cancel x _
  have e2 : A (D y) = D (x + x j • w) := by
    have hj : D y j = x j * t := by simp [D,hy]; ring
    change D y + D y j • v = _
    rw [hj,mul_smul,hrel,smul_add]
    unfold D
    rw [hy,Pi.add_apply,Pi.smul_apply,hw,smul_zero,add_zero]
    unfold y
    abel
  change T (x + x j • w) j ≠ 0 ∧ r (x + x j • w) = r x + _
  obtain ⟨_,_,hnw,_⟩ := columnRatio T axis lin hij w (by simp [hw])
  have hn' := (hnw x).mpr hx
  refine ⟨hn',?_⟩
  have ny : T y j ≠ 0 := (hn y).mp (by change T (A y) j ≠ 0; rwa [e1])
  have h1 : r (A y) = c*r y+b := hA _ ny
  have h2 : r (A (D y)) = c*r (D y)+b := hA _ (hD _ ny).1
  have h3 : r (D y) = d*r y := (hD _ ny).2
  have h4 : r (D (x + x j • w)) = d*r (x + x j • w) := (hD _ hn').2
  rw [e1] at h1
  rw [e2,h4,h3] at h2
  rw [h1]
  apply mul_left_cancel₀ hd
  rw [h2,mul_add d _ (_ / d),mul_div_cancel₀ _ hd]
  ring

include one
variable [Infinite K]
lemma sameSupport (hij : i ≠ j) (x : Fin n → K) :
    T x j ≠ 0 ↔ x j ≠ 0 := by
  let e : Fin n → K := Pi.single j 1
  have ej : e j = 1 := Pi.single_eq_same _ _
  obtain ⟨c,hc,he⟩ := axis j
  have hn : T e j ≠ 0 := by simp [e,he,hc]
  constructor
  · intro ht h
    obtain ⟨b,hb⟩ := ratioShift T axis lin scale hij (1-e) (by simp [ej])
    have hx := (hb x ht).2
    rw [h,zero_smul,add_zero] at hx
    have hz : b = 0 := by linear_combination -hx
    have h' := (hb e hn).2
    obtain ⟨a,ha,ho⟩ := one
    rw [ej,one_smul,add_sub_cancel,ho,hz] at h'
    simp [e,he,hij,div_self ha] at h'
  · intro h
    obtain ⟨_,_,ha,_⟩ := columnRatio T axis lin hij (x-e) (by simpa [ej] using h)
    simpa [ej] using (ha e).mpr hn

lemma sameRatio (hij : i ≠ j) (x y : Fin n → K)
    (hx : x j ≠ 0) (hy : y j ≠ 0) (h : x i / x j = y i / y j) :
    T x i / T x j = T y i / T y j := by
  let w : Fin n → K := (-(x i / x j)) • Pi.single i 1
  obtain ⟨b,hb⟩ := ratioShift T axis lin scale hij w (by simp [w,hij.symm])
  have aux (z : Fin n → K) (hz : z j ≠ 0) (he : x i / x j = z i / z j) :
      0 = T z i / T z j + b := by
    have hm : (z + z j • w) i = 0 := by
      simp [w,he,mul_div_cancel₀ _ hz]
    have h0 := not_not.mp (mt (sameSupport T axis one lin scale hij.symm (z + z j • w)).mp
      (not_not.mpr hm))
    simpa only [h0,zero_div] using (hb z ((sameSupport T axis one lin scale hij z).mpr hz)).2
  exact add_right_cancel ((aux x hx rfl).symm.trans (aux y hy h))

lemma fieldOnPair (hij : i ≠ j) :
    ∃ σ : K →+* E, ∀ x, x j ≠ 0 → T x i / T x j = σ (x i / x j) := by
  let e : Fin n → K := Pi.single i 1
  let x (a : K) : Fin n → K := Pi.single j 1 + a • e
  let r (z) := T z i / T z j
  let σ (a) := r (x a)
  have xi (a) : x a i = a := by simp [x,e,hij]
  have xj (a) : x a j = 1 := by simp [x,e,hij.symm]
  have nx (a) : x a j ≠ 0 := by rw [xj]; exact one_ne_zero
  have equiv (y) (hy : y j ≠ 0) : r y = σ (y i / y j) :=
    sameRatio T axis one lin scale hij y _ hy (nx _) (by rw [xi,xj,div_one])
  have hz : σ 0 = 0 := by
    obtain ⟨c,_,hc⟩ := axis j
    simp [σ,r,x,hc,hij]
  have ho : σ 1 = 1 := by
    obtain ⟨c,hc,he⟩ := one
    have h := equiv 1 (by simp)
    simpa [r,he,div_self hc] using h.symm
  have add (a b : K) : σ (a+b) = σ a + σ b := by
    obtain ⟨c,hc⟩ := ratioShift T axis lin scale hij (b • e) (by simp [e,hij.symm])
    have h (v) : σ (v+b) = σ v + c := by
      have eq : x v + x v j • b • e = x (v+b) := by
        rw [xj,one_smul]; simp [x,add_smul,add_assoc]
      simpa only [eq] using (hc _ ((sameSupport T axis one lin scale hij _).mpr (nx v))).2
    have he : σ b = c := by simpa [hz] using h 0
    exact (h a).trans (by rw [he])
  have mul (a b : K) : σ (a*b) = σ a * σ b := by
    by_cases ha : a = 0
    · simp [ha,hz]
    obtain ⟨d,hd,hD⟩ := ratioScale T axis lin scale hij a ha
    have h (u) : σ u = d * σ (a*u) := by
      let y : Fin n → K := x (a*u) + x (a*u) j • ((a-1) • Pi.single j 1)
      have yi : y i = a*u := by simp [y,xi,hij]
      have yj : y j = a := by simp [y,xj]
      have hr : r y = d * σ (a*u) :=
        (hD _ ((sameSupport T axis one lin scale hij _).mpr (nx (a*u)))).2
      rwa [equiv y (by rwa [yj]),yi,yj,mul_div_cancel_left₀ _ ha] at hr
    have hm : d * σ a = 1 := by simpa [ho] using (h 1).symm
    apply mul_left_cancel₀ hd
    rw [← h,← mul_assoc,hm,one_mul]
  exact ⟨{ toFun := σ, map_zero' := hz, map_one' := ho, map_add' := add, map_mul' := mul },equiv⟩

lemma oneField (hij : i ≠ j) :
    ∃ σ : K →+* E, ∀ k l : Fin n, k ≠ l → ∀ x, x l ≠ 0 →
        T x k / T x l = σ (x k / x l) := by
  choose σ hs using fun k l (h : k ≠ l) => fieldOnPair T axis one lin scale h
  let v (k : Fin n) (a : K) := Function.update (1 : Fin n → K) k a
  have vk (k a) : v k a k = a := by simp [v]
  have vl (k l) (h : k ≠ l) (a) : v k a l = 1 := by simp [v,h.symm]
  have hσ (k l) (h : k ≠ l) (a) :
      T (v k a) k / T (v k a) l = σ k l h a := by
    rw [hs k l h _ (by rw [vl _ _ h]; exact one_ne_zero),vk,vl k l h,div_one]
  have row (k l m) (h : k ≠ l) (g : k ≠ m) : σ k l h = σ k m g := by
    by_cases hl : l = m
    · subst m
      rfl
    ext a
    have hx : v k a m ≠ 0 := by rw [vl _ _ g]; exact one_ne_zero
    have eq := hs l m hl _ hx
    rw [vl k l h,vl k m g,div_one,map_one] at eq
    rw [← hσ,← hσ, (div_eq_one_iff_eq ((sameSupport T axis one lin scale hl _).mpr hx)).mp eq]
  have rev (k l) (h : k ≠ l) : σ k l h = σ l k h.symm := by
    ext a
    by_cases ha : a = 0
    · simp [ha]
    have eq := hs l k h.symm (v k a) (by rwa [vk])
    rw [vl k l h,vk,one_div,map_inv₀] at eq
    exact inv_injective (by rw [← hσ,inv_div,eq])
  refine ⟨σ i j hij,fun k l h x hx => ?_⟩
  rw [hs k l h x hx]
  by_cases hk : k = i
  · subst k
    rw [row i l j h hij]
  · rw [row k l i h hk,rev k i hk,row i k j (Ne.symm hk) hij]

lemma vectorField (hij : i ≠ j) :
    ∃ σ : K →+* E, ∀ x : Fin n → K, x ≠ 0 → ∃ c : Eˣ, c • (σ ∘ x) = T x := by
  obtain ⟨σ,hσ⟩ := oneField T axis one lin scale hij
  refine ⟨σ,fun x hx => ?_⟩
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  change x l ≠ 0 at hl
  have hn : σ (x l) ≠ 0 := fun h => hl (σ.injective (h.trans (map_zero σ).symm))
  have hm : T x l ≠ 0 := by
    by_cases he : i = l
    · subst l
      exact (sameSupport T axis one lin scale hij.symm x).mpr hl
    · exact (sameSupport T axis one lin scale he x).mpr hl
  refine ⟨Units.mk0 _ (div_ne_zero hm hn),funext fun k => ?_⟩
  change T x l / σ (x l) * σ (x k) = T x k
  by_cases he : k = l
  · subst k
    exact div_mul_cancel₀ _ hn
  · have h := hσ k l he x hl
    rw [map_div₀] at h
    rw [div_mul_eq_mul_div,div_eq_iff hn,mul_comm]
    exact ((div_eq_div_iff hm hn).mp h).symm
end Affine

set_option maxHeartbeats 1600000 in
lemma normalizedEmbedding :
∀ (r : ℕ), 1 ≤ r →
  ∀ (K K' : Type) [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K']
  (f : Projectivization K (Fin (r+1) → K) → Projectivization K' (Fin (r+1) → K')),
  Function.Injective f →
  (∀ g : ProjectiveLinearGroup K r, ∃ h : ProjectiveLinearGroup K' r,
    ∀ x, f (g.val x) = h.val (f x)) →
  (∀ (i : Fin (r+2)) (x : Fin (r+1) → K) (y : Fin (r+1) → K')
    (hx : x ≠ 0) (hy : y ≠ 0),
    (∀ j, x j = if i.val = r+1 ∨ i.val = j.val then 1 else 0) →
    (∀ j, y j = if i.val = r+1 ∨ i.val = j.val then 1 else 0) →
    f (Projectivization.mk _ x hx) = Projectivization.mk _ y hy) →
  ∃! σ : K →+* K', ∀ (x : Fin (r+1) → K) (hx : x ≠ 0),
    ∃ hy : σ ∘ x ≠ 0, f (Projectivization.mk _ x hx) = Projectivization.mk _ (σ ∘ x) hy := by
  classical
  intro r hr K E _ _ _ _ f _ equiv norm
  let i : Fin (r+1) := ⟨0,by omega⟩
  let j : Fin (r+1) := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let T (x : Fin (r+1) → K) :=
    if h : x = 0 then (0 : Fin (r+1) → E) else (f (Projectivization.mk _ x h)).rep
  have data (x) (hx : x ≠ 0) : ∃ h : T x ≠ 0,
      Projectivization.mk _ (T x) h = f (Projectivization.mk K x hx) := by
    simp only [T,dif_neg hx]
    exact ⟨Projectivization.rep_nonzero _,Projectivization.mk_rep _⟩
  have axis (k) : ∃ a : E, a ≠ 0 ∧ T (Pi.single k 1) = a • Pi.single k 1 := by
    have hx : (Pi.single k 1 : Fin (r+1) → K) ≠ 0 := by
      intro h
      simpa using congrFun h k
    have hy : (Pi.single k 1 : Fin (r+1) → E) ≠ 0 := by
      intro h
      simpa using congrFun h k
    have h := norm (Fin.castSucc k) _ _ hx hy (by
      intro l
      simp [Pi.single_apply,ne_of_lt k.isLt, Fin.ext_iff,eq_comm]) (by
      intro l
      simp [Pi.single_apply,ne_of_lt k.isLt, Fin.ext_iff,eq_comm])
    obtain ⟨ht,e⟩ := data _ hx
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff E _ _ ht hy).mp (e.trans h)
    exact ⟨a.val,a.ne_zero,ha.symm⟩
  have one : ∃ a : E, a ≠ 0 ∧ T 1 = a • (1 : Fin (r+1) → E) := by
    have hx : (1 : Fin (r+1) → K) ≠ 0 := one_ne_zero
    have hy : (1 : Fin (r+1) → E) ≠ 0 := one_ne_zero
    have h := norm (Fin.last (r+1)) _ _ hx hy (by simp) (by simp)
    obtain ⟨ht,e⟩ := data _ hx
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff E _ _ ht hy).mp (e.trans h)
    exact ⟨a.val,a.ne_zero,ha.symm⟩
  have scale (x) (t : K) (ht : t ≠ 0) : ∃ a : E, T (t • x) = a • T x := by
    by_cases hx : x = 0
    · exact ⟨1,by simp [hx]⟩
    have hy := smul_ne_zero ht hx
    obtain ⟨htx,ex⟩ := data x hx
    obtain ⟨hty,ey⟩ := data _ hy
    have eq := (Projectivization.mk_eq_mk_iff K _ _ hy hx).mpr ⟨Units.mk0 t ht,rfl⟩
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff E _ _ hty htx).mp
      (ey.trans ((congrArg f eq).trans ex.symm))
    exact ⟨a.val,ha.symm⟩
  have lin (A : (Fin (r+1) → K) ≃ₗ[K] (Fin (r+1) → K)) :
      ∃ B : (Fin (r+1) → E) ≃ₗ[E] (Fin (r+1) → E), ∀ x, ∃ c : E, c ≠ 0 ∧ B (T x) = c • T (A x) := by
    obtain ⟨⟨p,B,he⟩,hp⟩ := equiv ⟨_,A,rfl⟩
    subst p
    refine ⟨B,fun x => ?_⟩
    by_cases hx : x = 0
    · exact ⟨1,one_ne_zero,by simp [hx,T]⟩
    have hy : A x ≠ 0 := fun h => hx (A.injective (h.trans (map_zero A).symm))
    obtain ⟨htx,ex⟩ := data x hx
    obtain ⟨hty,ey⟩ := data _ hy
    have eh : f (A • Projectivization.mk K x hx) = B • f (Projectivization.mk K x hx) := hp (Projectivization.mk K x hx)
    rw [← ex,Projectivization.smul_mk,Projectivization.smul_mk] at eh
    have hn : B (T x) ≠ 0 := fun h => htx (B.injective (h.trans (map_zero B).symm))
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff E _ _ hn hty).mp (eh.symm.trans ey.symm)
    exact ⟨c.val,c.ne_zero,hc.symm⟩
  obtain ⟨σ,hσ⟩ := vectorField T axis one lin scale hij
  have rep (x : Fin (r+1) → K) (hx : x ≠ 0) :
      ∃ hy : σ ∘ x ≠ 0, f (Projectivization.mk _ x hx) = Projectivization.mk _ (σ ∘ x) hy := by
    obtain ⟨htx,ex⟩ := data x hx
    obtain ⟨c,hc⟩ := hσ x hx
    have hy : σ ∘ x ≠ 0 := fun h => htx (by rw [← hc,h,smul_zero])
    exact ⟨hy,ex.symm.trans ((Projectivization.mk_eq_mk_iff E _ _ htx hy).mpr ⟨c,hc⟩)⟩
  refine ⟨σ,rep,fun τ hτ => ?_⟩
  ext a
  let x : Fin (r+1) → K := Function.update 1 i a
  have hi : x i = a := by simp [x]
  have hj : x j = 1 := by simp [x,hij.symm]
  have hx : x ≠ 0 := fun h => one_ne_zero (hj.symm.trans (congrFun h j))
  obtain ⟨h1,e1⟩ := rep x hx
  obtain ⟨h2,e2⟩ := hτ x hx
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff E _ _ h1 h2).mp (e1.symm.trans e2)
  have h (k) : c.val * τ (x k) = σ (x k) := congrFun hc k
  have he : c.val = 1 := by simpa [hj] using h j
  simpa [hi,he] using h i

section Transition
variable {r m : ℕ}
set_option maxHeartbeats 800000 in
lemma transition (hr : 1 ≤ r)
    (a : Fin (r+2) → X) (b : Fin m → X)
    {K K' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K']
    (j : Projectivization K (Fin (r+1) → K) → X)
    (j' : Projectivization K' (Fin (r+1) → K') → X)
    (hi : Function.Injective j) (hi' : Function.Injective j')
    (inc : Set.range j ⊆ Set.range j') (sub : Set.range b ⊆ Set.range j)
    (norm : ∀ (i : Fin (r+2)) (v : Fin (r+1) → K) (hv : v ≠ 0),
          (∀ k, v k = if i.val = r+1 ∨ i.val = k.val then 1 else 0) →
          j (Projectivization.mk _ v hv) = a i)
    (norm' : ∀ (i : Fin (r+2)) (v : Fin (r+1) → K') (hv : v ≠ 0),
          (∀ k, v k = if i.val = r+1 ∨ i.val = k.val then 1 else 0) →
          j' (Projectivization.mk _ v hv) = a i)
    (onto : ∀ p : ProjectiveLinearGroup K r, ∃ g, ∀ x, ρ g (j x) = j (p.val x))
    (lin : ∀ g, (∀ i, ρ g (b i) ∈ Set.range j') → ∃ p : ProjectiveLinearGroup K' r,
          ∀ x, ρ g (j' x) = j' (p.val x)) :
    ∃! σ : K →+* K', ∀ (x : Fin (r+1) → K) (hx : x ≠ 0),
      ∃ hy : σ ∘ x ≠ 0, j' (Projectivization.mk _ (σ ∘ x) hy) = j (Projectivization.mk _ x hx) := by
  choose f hf using fun x => inc (Set.mem_range_self x)
  have inj : Function.Injective f := fun x y h =>
    hi ((hf x).symm.trans ((congrArg j' h).trans (hf y)))
  have hfg (p : ProjectiveLinearGroup K r) :
      ∃ q : ProjectiveLinearGroup K' r, ∀ x, f (p.val x) = q.val (f x) := by
    obtain ⟨g,hg⟩ := onto p
    obtain ⟨q,hq⟩ := lin g (by
      intro i
      obtain ⟨x,hx⟩ := sub (Set.mem_range_self i)
      rw [← hx,hg]
      exact inc (Set.mem_range_self _))
    exact ⟨q,fun x => hi' (by rw [hf,← hq,hf,hg])⟩
  have hp := normalizedEmbedding r hr K K' f inj hfg (fun i x y hx hy h1 h2 =>
    hi' (by rw [hf, norm i _ _ h1,norm' i _ _ h2]))
  convert! hp using 1
  funext σ
  apply propext
  refine forall_congr' fun x => forall_congr' fun hx => exists_congr fun hy => ?_
  rw [← hf (Projectivization.mk _ x hx),hi'.eq_iff,eq_comm]
end Transition

-- Form the directed limit of the local fields and paste their projective
-- spaces. For each group element, agreement on the frame makes its local
-- projectivities agree at every additional point.
set_option maxHeartbeats 2400000 in
lemma globalChart [Nontrivial X] {r m : ℕ} (hr : 1 ≤ r)
    (act : IsDefinableRelation I J J (fun g a b => ρ g a = b))
    (a : Fin (r+2) → X) (d : ℕ)
    (hu : RankAtLeast (IsDefinablePower J) d (Set.univ : Set (Fin (r+2) → X)))
    (hc : ¬ RankAtLeast (IsDefinablePower J) d {z | ¬∃ g, ∀ i, ρ g (a i) = z i})
    (b : Fin m → X)
    (loc : ∀ (A : Set X), Small.{0} A → ∃ Y : Set X, Small.{0} Y ∧ A ⊆ Y ∧ Set.range b ⊆ Y ∧
      ∃ (F : Type) (_ : Field F), IsAlgClosed F ∧
      ∃ j : Projectivization F (Fin (r+1) → F) → X,
        Function.Injective j ∧ Set.range j = Y ∧
        (∀ (i : Fin (r+2)) (v : Fin (r+1) → F) (hv : v ≠ 0),
          (∀ k, v k = if i.val = r+1 ∨ i.val = k.val then 1 else 0) →
          j (Projectivization.mk _ v hv) = a i) ∧
        (∀ p : ProjectiveLinearGroup F r, ∃ g, ∀ x, ρ g (j x) = j (p.val x)) ∧
        (∀ g, (∀ i, ρ g (b i) ∈ Y) → ∃ p : ProjectiveLinearGroup F r,
          ∀ x, ρ g (j x) = j (p.val x))) :
    ∃ (F : Type w) (_ : Field F), IsAlgClosed F ∧
    ∃ e : X ≃ Projectivization F (Fin (r+1) → F),
      ∀ g, e.permCongrHom (ρ g) ∈ ProjectiveLinearGroup F r := by
  classical
  let good (Y : Set X) := Small.{0} Y ∧ Set.range b ⊆ Y ∧
      ∃ (F : Type) (_ : Field F), IsAlgClosed F ∧
      ∃ j : Projectivization F (Fin (r+1) → F) → X,
        Function.Injective j ∧ Set.range j = Y ∧
        (∀ (i : Fin (r+2)) (v : Fin (r+1) → F) (hv : v ≠ 0),
          (∀ k, v k = if i.val = r+1 ∨ i.val = k.val then 1 else 0) →
          j (Projectivization.mk _ v hv) = a i) ∧
        (∀ p : ProjectiveLinearGroup F r, ∃ g, ∀ x, ρ g (j x) = j (p.val x)) ∧
        (∀ g, (∀ i, ρ g (b i) ∈ Y) → ∃ p : ProjectiveLinearGroup F r,
          ∀ x, ρ g (j x) = j (p.val x))
  let C := {Y : Set X // good Y}
  have up (A : Set X) (sm : Small.{0} A) : ∃ i : C, A ⊆ i.val := by
    obtain ⟨Y,hm,hy,hb,h⟩ := loc A sm
    exact ⟨⟨Y,hm,hb,h⟩,hy⟩
  have : Nonempty C := ⟨(up ∅ (by infer_instance)).choose⟩
  have : IsDirectedOrder C := by
    constructor
    intro i l
    have : Small.{0} i.val := i.property.1
    have : Small.{0} l.val := l.property.1
    obtain ⟨s,hs⟩ := up (i.val ∪ l.val) (small_union _ _)
    exact ⟨s,Set.subset_union_left.trans hs,Set.subset_union_right.trans hs⟩
  choose K inst alg j hj er hn ho hl using fun i : C => i.property.2.2
  have cj (x : X) : ∃ i y, j i y = x := by
    obtain ⟨i,hi⟩ := up {x} (by infer_instance)
    exact ⟨i,by rw [← er i] at hi; exact hi rfl⟩
  have tr (i l : C) (h : i ≤ l) := transition (ρ := ρ) hr a b (j i) (j l)
    (hj i) (hj l) (by rw [er,er]; exact h)
    (by rw [er]; exact i.property.2.1) (hn i) (hn l) (ho i)
    (by rw [er]; exact hl l)
  obtain ⟨F,hF,ha,e,he⟩ := combine r K j hj cj tr

  have localAct (g : G) (x : X) : ∃ p : ProjectiveLinearGroup F r,
      (∀ i, p.val (e (a i)) = e (ρ g (a i))) ∧ p.val (e x) = e (ρ g x) := by
    let A := Set.range a ∪ Set.range (ρ g ∘ b) ∪ {x}
    obtain ⟨i,hi⟩ := up A (by unfold A; infer_instance)
    obtain ⟨p,hp⟩ := hl i g (fun k => hi (Or.inl (Or.inr ⟨k,rfl⟩)))
    obtain ⟨q,hq⟩ := he i p
    have aux (z) (hz : z ∈ A) : q.val (e z) = e (ρ g z) := by
      have hz' : z ∈ Set.range (j i) := by rw [er]; exact hi hz
      obtain ⟨y,rfl⟩ := hz'
      rw [hp,hq]
    exact ⟨q,fun k => aux _ (Or.inl (Or.inl ⟨k,rfl⟩)),aux x (Or.inr rfl)⟩
  have pm (g : G) : ∃ p : ProjectiveLinearGroup F r,
      ∀ i, p.val (e (a i)) = e (ρ g (a i)) := by
    obtain ⟨p,hp,_⟩ := localAct g (a ⟨0,by omega⟩)
    exact ⟨p,hp⟩
  have rigid := (genericFrame act le_rfl a d hu hc e pm).2
  refine ⟨F,hF,ha,e,fun g => ?_⟩
  obtain ⟨p,hp⟩ := pm g
  have eq : e.permCongrHom (ρ g) = p.val := by
    apply Equiv.Perm.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨q,hq,hx⟩ := localAct g x
    have hqp : q = p := by
      apply inv_mul_eq_one.mp
      apply rigid
      intro i
      change q.val.symm (p.val (e (a i))) = _
      rw [hp,← hq,Equiv.symm_apply_apply]
    subst q
    change e (ρ g (e.symm (e x))) = p.val (e x)
    rw [Equiv.symm_apply_apply,hx]
  rw [eq]
  exact p.property

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2407_09636.main := by
  intro h1 h2 h3 L M inst sat finite G X group I J ρ _ act faithful trans r t hr hrank ht gen
  classical
  have : Infinite X := infiniteOfRank r hr hrank.1
  obtain ⟨s,hs⟩ := finiteBase act faithful finite
  let b : Fin (Fintype.card s) → X := fun i => ((Fintype.equivFin s).symm i).val
  have hb (g : G) (h : ∀ i, ρ g (b i) = b i) : g = 1 := by
    apply hs
    intro x hx
    simpa [b] using h (Fintype.equivFin s ⟨x,hx⟩)
  obtain ⟨a,d,hu,hc⟩ := gen
  have loc := getLocal h1 h2 h3 sat finite act trans hr ht hrank a d hu hc b hb
  have te := (loc ∅).1
  subst t
  obtain ⟨F,hF,alg,e,hg⟩ := globalChart hr act a d hu hc b (fun A sm => (loc A).2)
  obtain ⟨_,φ,hφ⟩ := identificationFromContainment act faithful ht ⟨a,d,hu,hc⟩ e hg
  exact ⟨rfl,F,hF,alg,φ,e,hφ⟩

end OMA.R_arxiv_2407_09636_R1
