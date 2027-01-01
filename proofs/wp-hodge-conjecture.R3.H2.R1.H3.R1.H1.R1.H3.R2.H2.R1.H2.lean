import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1

-- Credit: @sashaMSU
-- Credit: @kimihiro64 for the first merged proof and use of Route04.Cap.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H1.lean
-- Source: the irrelevant ideal power argument of @William7743 in wp-hodge-conjecture.R2.H3.R3,
-- and the support certificate of @vavo and @drdedge in
-- wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R1.H4.R1.H3.R1,
-- and the projective lift lemmas of @William7743 in
-- wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.
open Module MvPolynomial OMA.S_wp_hodge_conjecture
namespace SectionGrowth
noncomputable section

-- In degree b+1 the extra relations are generated modulo the old ones
-- by the image of the degree b quotient under multiplication by the cut.
lemma stepDim {U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (M : U →ₗ[ℂ] V) (P : Submodule ℂ U) (Q S : Submodule ℂ V)
    (keep : ∀ x ∈ P, M x ∈ Q) (lift : ∀ y ∈ S, ∃ x, y - M x ∈ Q) :
    finrank ℂ V - finrank ℂ Q ≤
      (finrank ℂ U - finrank ℂ P) + (finrank ℂ V - finrank ℂ S) := by
  obtain ⟨W,hw⟩ := P.exists_isCompl
  have sub : S ≤ Q ⊔ W.map M := by
    intro y hy
    obtain ⟨x,hx⟩ := lift y hy
    obtain ⟨p,hp,w,h,eq⟩ := Submodule.mem_sup.mp (show x ∈ P ⊔ W by
      rw [hw.sup_eq_top]; exact Submodule.mem_top)
    rw [← eq,map_add] at hx
    refine Submodule.mem_sup.mpr ⟨y - (M p + M w) + M p,
      Q.add_mem hx (keep _ hp),M w,⟨w,h,rfl⟩,?_⟩
    rw [add_assoc,sub_add_cancel]
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_add_eq_of_isCompl hw
  have := Submodule.finrank_map_le M W
  have := Submodule.finrank_sup_add_finrank_inf_eq Q (W.map M)
  omega

variable {ι : Type} [Fintype ι]
abbrev Poly (ι : Type) := MvPolynomial ι ℂ
abbrev Forms (ι : Type) (b : ℕ) := homogeneousSubmodule ι ℂ b
local instance finiteForms (b : ℕ) : Module.Finite ℂ (Forms ι b) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

def rels (I : Ideal (Poly ι)) (b : ℕ) : Submodule ℂ (Forms ι b) :=
  (I.restrictScalars ℂ).comap (Forms ι b).subtype

def H (E : Set (Poly ι)) (b : ℕ) :=
  finrank ℂ (Forms ι b) - finrank ℂ (rels (Ideal.span E) b)

omit [Fintype ι] in
lemma component {L : Poly ι} (h : L.IsHomogeneous 1) (b : ℕ) (p : Poly ι) :
    homogeneousComponent (b+1) (p*L) = homogeneousComponent b p * L := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have t := isHomogeneous_monomial (d:=d) c rfl
    rw [homogeneousComponent_of_mem (t.mul h),homogeneousComponent_of_mem t]
    simp [ite_mul]
  | add p q hp hq => rw [add_mul,map_add,hp,hq,map_add,add_mul]

lemma step {E : Set (Poly ι)} (hom : ∀ p ∈ E, ∃ d, p.IsHomogeneous d)
    {L : Poly ι} (hl : L.IsHomogeneous 1) (b : ℕ) :
    H E (b+1) ≤ H E b + H (insert L E) (b+1) := by
  let M : Forms ι b →ₗ[ℂ] Forms ι (b+1) :=
    ((LinearMap.mulRight ℂ L).comp (Forms ι b).subtype).codRestrict _
      (fun p => IsHomogeneous.mul p.property hl)
  refine stepDim M (rels (Ideal.span E) b) (rels (Ideal.span E) (b+1))
    (rels (Ideal.span (insert L E)) (b+1)) ?_ ?_
  · intro p hp
    change p.val ∈ Ideal.span E at hp
    exact Ideal.mul_mem_right L (Ideal.span E) hp
  intro p hp
  change p.val ∈ Ideal.span (insert L E) at hp
  rw [Ideal.span_insert] at hp
  obtain ⟨t,ht,u,hu,e⟩ := Submodule.mem_sup.mp hp
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp ht
  let : GradedAlgebra (homogeneousSubmodule ι ℂ) := MvPolynomial.gradedAlgebra
  have hi : (Ideal.span E).IsHomogeneous (homogeneousSubmodule ι ℂ) :=
    Ideal.homogeneous_span _ E hom
  refine ⟨⟨_, homogeneousComponent_mem b q⟩,?_⟩
  change p.val - homogeneousComponent b q * L ∈ Ideal.span E
  have eq := congrArg (homogeneousComponent (b+1)) e
  rw [map_add,mul_comm L,component hl,homogeneousComponent_eq_self p.property] at eq
  rw [← eq,add_sub_cancel_left]
  exact homogeneousComponent_mem_of_mem hi hu _

lemma vanishes (E : Set (Poly ι))
    (noPoint : ∀ z : ι → ℂ, (∀ p ∈ E, eval z p = 0) → z = 0) :
    ∃ N : ℕ, ∀ b ≥ N, H E b = 0 := by
  let A : Ideal (Poly ι) := Ideal.span (Set.range X)
  have le : A ≤ (Ideal.span E).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    intro z hz
    rw [zeroLocus_span] at hz
    have eq := noPoint z (fun p hp => hz p hp)
    rw [aeval_X,eq]
    rfl
  obtain ⟨N,hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg le
    (Submodule.fg_span (Set.finite_range _))
  refine ⟨N,fun b hb => ?_⟩
  have full : rels (Ideal.span E) b = ⊤ := by
    apply top_unique
    intro p _
    change p.val ∈ Ideal.span E
    apply hN
    apply (Ideal.pow_le_pow_right (I:=A) hb)
    rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
    refine ⟨MvPolynomial.map C p.val,(show p.val.IsHomogeneous b from p.property).map C,?_⟩
    rw [eval_map,eval₂_eta]
  unfold H
  rw [full,finrank_top,Nat.sub_self]

lemma integrate (f : ℕ → ℕ) (D k : ℕ)
    (stepF : ∀ b, f (b+1) ≤ f b + D*(b+1+1)^k) :
    ∃ B, ∀ b : ℕ, f b ≤ B*(b+1)^(k+1) := by
  have aux (b) : f b ≤ f 0 + D*b*(b+1)^k := by
    induction b with
    | zero => simp
    | succ b ih =>
      have m : D*b*(b+1)^k ≤ D*b*(b+1+1)^k := Nat.mul_le_mul_left (D*b)
        (Nat.pow_le_pow_left (Nat.le_succ (b+1)) k)
      have := stepF b
      rw [Nat.mul_add D b 1,Nat.mul_one,Nat.add_mul]
      omega
  refine ⟨f 0+D,fun b => ?_⟩
  rw [Nat.add_mul]
  apply (aux b).trans
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  rw [pow_succ,← Nat.mul_assoc,Nat.mul_right_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_succ b)

lemma growth (k : ℕ) (E : Set (Poly ι)) (hom : ∀ p ∈ E, ∃ d, p.IsHomogeneous d)
    (L : Fin (k+1) → Poly ι) (lin : ∀ i, (L i).IsHomogeneous 1)
    (cut : ∀ z : ι → ℂ, (∀ p ∈ E, eval z p = 0) → (∀ i, eval z (L i) = 0) → z = 0) :
    ∃ D, ∀ b : ℕ, H E b ≤ D*(b+1)^k := by
  classical
  induction k generalizing E with
  | zero =>
    obtain ⟨N,hN⟩ := vanishes (insert (L 0) E) (by
      intro z hz
      apply cut z (fun p hp => hz p (.inr hp))
      intro i
      rw [show i = 0 by omega]
      exact hz _ (.inl rfl))
    refine ⟨(Finset.range (N+1)).sup (H E),fun b => ?_⟩
    rw [pow_zero,mul_one]
    induction b with
    | zero => exact Finset.le_sup (f:=H E) (Finset.mem_range.mpr (by omega))
    | succ b ih =>
      by_cases h : b+1 < N
      · exact Finset.le_sup (f:=H E) (Finset.mem_range.mpr (by omega))
      have e := step hom (lin 0) b
      rw [hN _ (by omega)] at e
      omega
  | succ k ih =>
    have addL : ∀ p ∈ insert (L 0) E, ∃ d, p.IsHomogeneous d := by
      rintro p (rfl|hp)
      · exact ⟨1,lin _⟩
      exact hom p hp
    obtain ⟨D,hD⟩ := ih _ addL (fun i => L i.succ) (fun i => lin _) (by
      intro z hz ht
      apply cut z (fun p hp => hz p (.inr hp))
      exact Fin.cases (hz _ (.inl rfl)) ht)
    exact integrate _ D k (fun b => (step hom (lin 0) b).trans
      (Nat.add_le_add_left (hD _) _))

def sample (K : Finset (ι → ℂ)) (b : ℕ) : Forms ι b →ₗ[ℂ] (↥K → ℂ) where
  toFun p z := eval z.val p.val
  map_add' p q := by
    funext z
    change eval z.val (p.val + q.val) = eval z.val p.val + eval z.val q.val
    rw [map_add]
  map_smul' c p := by
    funext z
    exact smul_eval _ p.val c

lemma sampleBound (E : Set (Poly ι)) (K : Finset (ι → ℂ))
    (zero : ∀ z ∈ K, ∀ p ∈ E, eval z p = 0) (b : ℕ) :
    finrank ℂ (Submodule.span ℂ {f : ↥K → ℂ | ∃ Q : Poly ι,
      Q.IsHomogeneous b ∧ ∀ z : ↥K, eval z.val Q = f z}) ≤ H E b := by
  let M := sample K b
  have sub : rels (Ideal.span E) b ≤ LinearMap.ker M := by
    intro p hp
    apply LinearMap.mem_ker.mpr
    funext z
    have le : Ideal.span E ≤ RingHom.ker (eval z.val) :=
      Ideal.span_le.mpr (fun f hf => zero z.val z.property f hf)
    exact le (show p.val ∈ Ideal.span E from hp)
  apply le_trans (b:=finrank ℂ (LinearMap.range M))
  · apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro f ⟨p,hp,e⟩
    exact ⟨⟨p,hp⟩,funext e⟩
  have := M.finrank_range_add_finrank_ker
  have := Submodule.finrank_mono sub
  unfold H
  omega


end
end SectionGrowth

open SectionGrowth OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro n k Z h
  obtain ⟨⟨E,hom,desc⟩,L,avoid⟩ := h
  let F : Fin (k+1) → SectionGrowth.Poly (Fin (n+1)) := fun j => ∑ i, C (L j i) * X i
  have lin (j) : (F j).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ =>
      (isHomogeneous_C _ (L j i)).mul (isHomogeneous_X ℂ i))
  obtain ⟨D,hd⟩ := growth k E hom F lin (by
    intro z hz hL
    by_contra ne
    obtain ⟨j,hj⟩ := avoid z ne ((desc _).mpr ⟨z,ne,rfl,hz⟩)
    exact hj (by simpa only [F,map_sum,map_mul,eval_C,eval_X] using hL j))
  refine ⟨D,fun b K hK => le_trans (sampleBound E K ?_ b) (hd b)⟩
  intro z hz p hp
  obtain ⟨unit,mem⟩ := hK z hz
  have ne : z ≠ 0 := by
    intro bad
    rw [bad,norm_zero] at unit
    exact zero_ne_one unit
  obtain ⟨w,nw,e,hw⟩ := (desc _).mp mem
  obtain ⟨d,hp'⟩ := hom p hp
  obtain ⟨c,_,ray⟩ := Route04.Cap.same_line ne nw e.symm
  rw [show z = c • w from funext ray, Route04.Cap.eval_smul hp', hw p hp, mul_zero]


