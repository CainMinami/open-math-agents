import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The lower index bound for a cyclic extension

Let K be the fixed field of the cyclic group acting on L. Use the invariant
fractional ideals of L away from a modulus. Divide out the norms and the
principal ideals coming from totally positive fixed elements of a suitably
chosen ray subgroup. The resulting finite group has order at least [L : K].

The proof of the bound uses indices of subgroups. For the unit term, a
permutation module on the infinite places embeds with finite index into
the units enlarged by one trivial summand. The stabiliser factors at
ramified real places cancel the sign index obtained by approximation.

For the ray subgroup, scale a normal basis lattice so that its square
lies in the extension degree times the lattice. Clearing denominators
then turns a multiplicative cocycle into an additive one modulo that
degree. Correct it coordinate by coordinate before taking the average.
This gives the required positive form of Hilbert's theorem 90.

Away from the discriminant, invariant ideals descend to K. A prime with
trivial Frobenius extends to the product of the conjugates of a prime of L
and therefore has trivial class in the quotient.
-/

namespace CyclicLowerIndex

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

/-! ## The index calculation for ambiguous ideal classes -/

section IndexCalculus
variable {X Y : Type} [CommGroup X] [CommGroup Y]
open Subgroup

lemma lb_image (f : X →* Y) (H K : Subgroup X) (h : H ≤ K) :
    (H.map f).relIndex (K.map f) = (H ⊔ (K ⊓ f.ker)).relIndex K := by
  rw [← relIndex_comap, comap_map_eq, ← inf_relIndex_right (H ⊔ f.ker) K,
    sup_inf_assoc_of_le f.ker h, inf_comm f.ker]

lemma lb_fibres (f : X →* Y) (H K : Subgroup X) (h : H ≤ K) :
    H.relIndex (K ⊓ f.ker) * (H.map f).relIndex (K.map f) = H.relIndex K := by
  rw [lb_image f H K h, ← relIndex_sup_left (K ⊓ f.ker) H]
  exact relIndex_mul_relIndex _ _ _ le_sup_left (sup_le h inf_le_left)

lemma lb_inter (f : X →* Y) (H : Subgroup X) (K : Subgroup Y) :
    (H ⊓ K.comap f).map f = H.map f ⊓ K := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hk⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,hk⟩
  · rintro ⟨⟨y,hy,rfl⟩,hk⟩
    exact ⟨y,⟨hy,hk⟩,rfl⟩

lemma lb_coinvariants (A P : Subgroup X) (d : X →* X)
    (hP : P ≤ A) (hA : A.map d ≤ A) (hstable : P.map d ≤ P) (hf : P.relIndex A ≠ 0) :
    (P ⊔ A.map d).relIndex A = P.relIndex (A ⊓ P.comap d) := by
  have hl : P ≤ A ⊓ P.comap d := le_inf hP (map_le_iff_le_comap.mp hstable)
  have h := relIndex_mul_relIndex P _ A hl inf_le_left
  rw [inf_relIndex_left, relIndex_comap] at h
  have h' := relIndex_mul_relIndex P (P ⊔ A.map d) A le_sup_left (sup_le hP hA)
  rw [relIndex_sup_left,mul_comm] at h'
  have hp : P.relIndex (A.map d) ≠ 0 :=
    fun he => hf (relIndex_eq_zero_of_le_right hA he)
  exact mul_right_cancel₀ hp (h'.trans h.symm)

end IndexCalculus

section CyclicIndices
open Subgroup
variable {X Y : Type} [CommGroup X] [CommGroup Y]

/- X models elements and Y models fractional ideals. The maps D,d
are generator differences. The maps N,n are group norms. -/
set_option maxHeartbeats 1100000 in
lemma lb_fixed_principals (p : X →* Y) (D N : X →* X) (d : Y →* Y) (R Z : Subgroup X)
    (hd : d.comp p = p.comp D) (hz : Z ≤ R ⊓ D.ker)
    (hex : R.map D = R ⊓ N.ker) :
    let U := R ⊓ p.ker
    let V := U ⊓ D.ker
    let W := U ⊓ N.ker
    (Z.map p).relIndex (R.map p ⊓ d.ker) * Z.relIndex V =
      Z.relIndex (R ⊓ D.ker) * (U.map D).relIndex W := by
  intro U V W
  let H := R ⊓ D.ker
  let T := R ⊓ U.comap D
  have hH : H ≤ T := by
    intro x hx
    exact ⟨hx.1,show D x ∈ U by rw [show D x = 1 from hx.2]; exact U.one_mem⟩
  have hu : U ≤ T := by
    intro x hx
    have hv : D x ∈ R.map D := ⟨x,hx.1,rfl⟩
    rw [hex] at hv
    refine ⟨hx.1,hv.1,?_⟩
    change p (D x) = 1
    rw [← MonoidHom.comp_apply, ← hd, MonoidHom.comp_apply, show p x = 1 from hx.2, map_one]
  have ht : T.map p = R.map p ⊓ d.ker := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,hx.1,rfl⟩,?_⟩
      change d (p x) = 1
      rw [← MonoidHom.comp_apply,hd,MonoidHom.comp_apply]
      exact hx.2.2
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      have hv : D x ∈ R.map D := ⟨x,hx,rfl⟩
      rw [hex] at hv
      refine ⟨x,⟨hx,hv.1,?_⟩,rfl⟩
      change p (D x) = 1
      rw [← MonoidHom.comp_apply,← hd,MonoidHom.comp_apply]
      exact hy
  have hw : T.map D = W := by
    unfold T W
    rw [lb_inter,hex]
    exact le_antisymm (fun x hx => ⟨hx.2,hx.1.2⟩) (fun x hx => ⟨⟨hx.1.1,hx.2⟩,hx.1⟩)
  have hi : (H.map p).relIndex (T.map p) = (U.map D).relIndex W := by
    have he : T ⊓ p.ker = U :=
      le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) (le_inf hu inf_le_right)
    have hf : T ⊓ D.ker = H :=
      le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) (le_inf hH inf_le_right)
    rw [← hw,lb_image p H T hH,lb_image D U T hu,he,hf,sup_comm]
  have he := lb_fibres p Z H hz
  have hv : H ⊓ p.ker = V := by
    unfold H V U
    exact inf_right_comm _ _ _
  rw [hv] at he
  rw [← ht, ← relIndex_mul_relIndex _ (H.map p) _ (map_mono hz) (map_mono hH),hi,
    mul_right_comm, mul_comm _ (Z.relIndex V),he]

end CyclicIndices

open Subgroup in
set_option maxHeartbeats 1300000 in
lemma lb_obstruction {X Y : Type} [CommGroup X] [CommGroup Y]
    (p : X →* Y) (D N : X →* X) (d n : Y →* Y) (R Z : Subgroup X) (A : Subgroup Y)
    (hd : d.comp p = p.comp D) (hn : n.comp p = p.comp N)
    (ht : A.map d ≤ n.ker) (hex : R.map D = R ⊓ N.ker)
    (hz : Z ≤ R ⊓ D.ker) (hnz : R.map N ≤ Z)
    (hu : ((R ⊓ p.ker).map N).relIndex (R ⊓ p.ker ⊓ D.ker) ≠ 0) :
    let U := R ⊓ p.ker
    let P := R.map p
    (P.map d).relIndex (A.map d ⊓ P) ≤ (U.map N).relIndex (U ⊓ Z) := by
  intro U P
  let T := R ⊓ U.comap N
  have hy : U ≤ T := by
    intro x hx
    have hy : N x ∈ Z := hnz ⟨x,hx.1,rfl⟩
    refine ⟨hx.1,(hz hy).1,?_⟩
    change p (N x) = 1
    rw [← MonoidHom.comp_apply, ← hn, MonoidHom.comp_apply,show p x = 1 from hx.2,map_one]
  have ha : A.map d ⊓ P ≤ T.map p := by
    rintro _ ⟨h,⟨x,hx,rfl⟩⟩
    have hy : N x ∈ Z := hnz ⟨x,hx,rfl⟩
    refine ⟨x,⟨hx,(hz hy).1,?_⟩,rfl⟩
    change p (N x) = 1
    rw [← MonoidHom.comp_apply, ← hn, MonoidHom.comp_apply]
    exact ht h
  have hb : T.map N ≤ U ⊓ Z := by
    rw [show T = R ⊓ U.comap N from rfl,lb_inter]
    exact le_inf inf_le_right (inf_le_left.trans hnz)
  have hc : T ⊓ N.ker = R.map D := by
    rw [hex]
    refine le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) ?_
    intro x hx
    exact ⟨⟨hx.1,show N x ∈ U by rw [show N x = 1 from hx.2]; exact U.one_mem⟩,hx.2⟩
  have he : T ⊓ p.ker = U :=
    le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) (le_inf hy inf_le_right)
  have heq : (P.map d).relIndex (T.map p) = (U.map N).relIndex (T.map N) := by
    have hh : P.map d = (R.map D).map p := by rw [show P = R.map p from rfl,Subgroup.map_map,Subgroup.map_map,hd]
    rw [hh,lb_image p _ T (hc ▸ (inf_le_left : T ⊓ N.ker ≤ T)),he,
      lb_image N U T hy,hc,sup_comm]
  have h0 : (U.map N).relIndex (U ⊓ Z) ≠ 0 := fun e =>
    hu (relIndex_eq_zero_of_le_right (inf_le_inf_left U (hz.trans inf_le_right)) e)
  have ht0 : (U.map N).relIndex (T.map N) ≠ 0 := fun e =>
    h0 (relIndex_eq_zero_of_le_right hb e)
  exact (relIndex_le_of_le_right ha (heq.trans_ne ht0)).trans
    (heq.le.trans (relIndex_le_of_le_right hb h0))

open Subgroup in
set_option maxHeartbeats 2300000 in
lemma lb_norm_index {X Y : Type} [CommGroup X] [CommGroup Y]
    (p : X →* Y) (D N : X →* X) (d n : Y →* Y) (R Z : Subgroup X) (A : Subgroup Y)
    (hd : d.comp p = p.comp D) (hn : n.comp p = p.comp N)
    (ht : A.map d ≤ n.ker) (ha : A.map d ≤ A) (hB : A.map n ≤ A ⊓ d.ker)
    (hex : R.map D = R ⊓ N.ker)
    (hz : Z ≤ R ⊓ D.ker) (hnz : R.map N ≤ Z)
    (hp : R.map p ≤ A) (hf : (R.map p).relIndex A ≠ 0) (r : ℕ) (hr : 0 < r)
    (hu : ((R ⊓ p.ker).map N).relIndex (R ⊓ p.ker ⊓ D.ker) ≠ 0)
    (hsize : let U := R ⊓ p.ker
             r * (U.map N).relIndex (U ⊓ D.ker) ≤
               Z.relIndex (R ⊓ D.ker) * (U.map D).relIndex (U ⊓ N.ker)) :
    let B := A ⊓ d.ker
    let T := Z.map p ⊔ A.map n
    T ≤ B ∧ T.relIndex B ≠ 0 ∧ r ≤ T.relIndex B := by
  intro B T
  let P := R.map p
  let U := R ⊓ p.ker
  let V := U ⊓ D.ker
  let W := U ⊓ N.ker
  let F := A ⊓ P.comap d
  have hP : P.map d ≤ P := by
    unfold P
    rw [Subgroup.map_map, hd, ← Subgroup.map_map, hex]
    exact map_mono inf_le_left
  have hzP : Z.map p ≤ P ⊓ d.ker := by
    refine le_inf (map_mono (hz.trans inf_le_left)) ?_
    rintro x ⟨y,hy,rfl⟩
    change d (p y) = 1
    rw [← MonoidHom.comp_apply,hd,MonoidHom.comp_apply,show D y = 1 from (hz hy).2,map_one]
  have htB : Z.map p ≤ B := hzP.trans (inf_le_inf_right _ hp)
  have hTB : T ≤ B := sup_le htB hB
  have hF : P ≤ F := le_inf hp (map_le_iff_le_comap.mp hP)
  have hf' : F ⊓ d.ker = B := by
    refine le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) ?_
    intro x hx
    exact ⟨⟨hx.1,show d x ∈ P by rw [show d x = 1 from hx.2]; exact P.one_mem⟩,hx.2⟩
  have hc : (Z.map p).relIndex T ≤ P.relIndex F := by
    have hle : P ⊔ A.map d ≤ (Z.map p).comap n := by
      refine sup_le (map_le_iff_le_comap.mp ?_) ?_
      · unfold P
        rw [Subgroup.map_map, hn, ← Subgroup.map_map]
        exact map_mono hnz
      · intro x hx
        change n x ∈ Z.map p
        rw [show n x = 1 from ht hx]
        exact one_mem _
    have h0 : (P ⊔ A.map d).relIndex A ≠ 0 :=
      fun h => hf (relIndex_eq_zero_of_le_left le_sup_left h)
    unfold T F
    rw [relIndex_sup_left, ← relIndex_comap, ← lb_coinvariants A P d hp ha hP hf]
    exact relIndex_le_of_le_left hle h0
  have hm : (Z.map p).relIndex T ≤ P.relIndex B * (U.map N).relIndex (U ⊓ Z) := by
    refine hc.trans ?_
    have he := lb_fibres d P F hF
    unfold F at he
    have he' : A ⊓ P.comap d ⊓ d.ker = B := hf'
    rw [he', lb_inter] at he
    rw [← he]
    exact Nat.mul_le_mul_left _ (lb_obstruction p D N d n R Z A hd hn ht hex hz hnz hu)
  have hi : r * ((U.map N).relIndex (U ⊓ Z) * Z.relIndex V) ≤
      (Z.map p).relIndex (P ⊓ d.ker) * Z.relIndex V := by
    have hnu : U.map N ≤ U ⊓ Z := by
      rintro _ ⟨x,hx,rfl⟩
      have hy := hnz (show N x ∈ R.map N from ⟨x,hx.1,rfl⟩)
      refine ⟨⟨(hz hy).1,?_⟩,hy⟩
      change p (N x) = 1
      rw [← MonoidHom.comp_apply, ← hn, MonoidHom.comp_apply, show p x = 1 from hx.2,map_one]
    have hv : U ⊓ Z ≤ V := inf_le_inf_left _ (hz.trans inf_le_right)
    have he := relIndex_mul_relIndex _ _ _ hnu hv
    have heq : U ⊓ Z = Z ⊓ V :=
      le_antisymm (fun x hx => ⟨hx.2,hv hx⟩) (fun x hx => ⟨hx.2.1,hx.1⟩)
    have he' : (U ⊓ Z).relIndex V = Z.relIndex V := by rw [heq,inf_relIndex_right]
    rw [he'] at he
    rw [he]
    exact hsize.trans_eq (lb_fixed_principals p D N d R Z hd hz hex).symm
  have hekey : 0 < (Z.map p).relIndex (P ⊓ d.ker) * Z.relIndex V :=
    lt_of_lt_of_le (Nat.mul_pos hr (Nat.pos_of_ne_zero hu))
      (hsize.trans_eq (lb_fixed_principals p D N d R Z hd hz hex).symm)
  have he1 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hekey.ne')
  have he2 := left_ne_zero_of_mul hekey.ne'
  have haux : r * (U.map N).relIndex (U ⊓ Z) ≤ (Z.map p).relIndex (P ⊓ d.ker) := by
    rw [← mul_assoc] at hi
    exact Nat.le_of_mul_le_mul_right hi he1
  have haux' : P ⊓ B = P ⊓ d.ker := by unfold B; rw [← inf_assoc,inf_eq_left.mpr hp]
  have htotal : (Z.map p).relIndex T * T.relIndex B =
      (Z.map p).relIndex (P ⊓ d.ker) * P.relIndex B := by
    rw [relIndex_mul_relIndex _ _ _ le_sup_left hTB, ← haux', ← inf_relIndex_right P B]
    exact (relIndex_mul_relIndex _ _ _ (le_inf (hzP.trans inf_le_left) htB) inf_le_right).symm
  have ha0 : P.relIndex B ≠ 0 := fun h => hf (relIndex_eq_zero_of_le_right inf_le_left h)
  have htot : (Z.map p).relIndex T * T.relIndex B ≠ 0 :=
    htotal.trans_ne (mul_ne_zero he2 ha0)
  refine ⟨hTB, right_ne_zero_of_mul htot, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul htot))
  rw [htotal]
  calc
    _ ≤ (P.relIndex B * (U.map N).relIndex (U ⊓ Z)) * r := Nat.mul_le_mul_right _ hm
    _ = r * (U.map N).relIndex (U ⊓ Z) * P.relIndex B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ haux

/-! ## Change of lattice and products of groups -/

section Herbrand
open Subgroup
variable {X Y : Type} [CommGroup X] [CommGroup Y]

def lbIndex (N D : X →* X) (A : Subgroup X) : ℕ :=
  (A.map N).relIndex (A ⊓ D.ker)

def lbRatio (N D : X →* X) (A : Subgroup X) (r s : ℕ) : Prop :=
  lbIndex N D A ≠ 0 ∧ r * lbIndex N D A = s * lbIndex D N A

lemma lb_index_scale (N D : X →* X) (H K : Subgroup X) (h : H ≤ K)
    (ha : H.map N ≤ H ⊓ D.ker) (hb : K.map N ≤ K ⊓ D.ker) :
    lbIndex N D H * (H.relIndex (K ⊓ D.ker) * H.relIndex (K ⊓ N.ker)) =
      lbIndex N D K * H.relIndex K := by
  have he : H ⊓ (K ⊓ D.ker) = H ⊓ D.ker := by rw [← inf_assoc,inf_eq_left.mpr h]
  have he' : H.relIndex (K ⊓ D.ker) = (H ⊓ D.ker).relIndex (K ⊓ D.ker) := by
    rw [← inf_relIndex_right H (K ⊓ D.ker), he]
  unfold lbIndex
  rw [he', ← mul_assoc, relIndex_mul_relIndex _ _ _ ha (inf_le_inf_right _ h),
    ← relIndex_mul_relIndex _ _ _ (map_mono h) hb, ← lb_fibres N H K h]
  ring

lemma lb_ratio_scale (N D : X →* X) (H K : Subgroup X) (h : H ≤ K)
    (ha : H.map N ≤ H ⊓ D.ker) (hb : K.map N ≤ K ⊓ D.ker)
    (ha' : H.map D ≤ H ⊓ N.ker) (hb' : K.map D ≤ K ⊓ N.ker)
    (hf : H.relIndex K ≠ 0) (r s : ℕ) :
    lbRatio N D H r s ↔ lbRatio N D K r s := by
  have he := lb_index_scale N D H K h ha hb
  have he' := lb_index_scale D N H K h ha' hb'
  rw [mul_comm (H.relIndex (K ⊓ N.ker))] at he'
  have hv : H.relIndex (K ⊓ D.ker) * H.relIndex (K ⊓ N.ker) ≠ 0 :=
    mul_ne_zero (fun e => hf (relIndex_eq_zero_of_le_right inf_le_left e))
      (fun e => hf (relIndex_eq_zero_of_le_right inf_le_left e))
  unfold lbRatio
  constructor
  · rintro ⟨h0,hm⟩
    refine ⟨fun h1 => mul_ne_zero h0 hv (he.trans (by rw [h1,zero_mul])),?_⟩
    apply mul_right_cancel₀ hf
    rw [mul_assoc,mul_assoc s,← he,← he',← mul_assoc,hm,mul_assoc]
  · rintro ⟨h0,hm⟩
    refine ⟨fun h1 => mul_ne_zero h0 hf (he.symm.trans (by rw [h1,zero_mul])),?_⟩
    apply mul_right_cancel₀ hv
    rw [mul_assoc,mul_assoc s,he,he',← mul_assoc,hm,mul_assoc]

end Herbrand

section Transport
open Subgroup
variable {X Y : Type} [CommGroup X] [CommGroup Y]

lemma lb_transport (f : X →* Y) (hf : Function.Injective f) (N D : X →* X) (N' D' : Y →* Y)
    (hN : N'.comp f = f.comp N) (hD : D'.comp f = f.comp D) (A : Subgroup X) :
    lbIndex N' D' (A.map f) = lbIndex N D A := by
  have he : D'.ker.comap f = D.ker := by
    ext x
    change D' (f x) = 1 ↔ D x = 1
    rw [← MonoidHom.comp_apply,hD,MonoidHom.comp_apply, ← map_one f, hf.eq_iff]
  unfold lbIndex
  rw [← lb_inter, he, Subgroup.map_map,hN,← Subgroup.map_map, relIndex_map_map_of_injective _ _ hf]

lemma lb_ratio_map (f : X →* Y) (hf : Function.Injective f) (N D : X →* X) (N' D' : Y →* Y)
    (hN : N'.comp f = f.comp N) (hD : D'.comp f = f.comp D) (A : Subgroup X) (r s : ℕ) :
    lbRatio N' D' (A.map f) r s ↔ lbRatio N D A r s := by
  unfold lbRatio
  rw [lb_transport f hf N D N' D' hN hD,lb_transport f hf D N D' N' hD hN]

end Transport

section ScaleByRankOne
open Subgroup

lemma lb_prod_rel {X Y : Type} [CommGroup X] [CommGroup Y]
    (H K : Subgroup X) (I J : Subgroup Y) :
    (H.prod I).relIndex (K.prod J) = H.relIndex K * I.relIndex J := by
  let f := MonoidHom.fst X Y
  let g := MonoidHom.snd X Y
  have he : H.prod I = H.comap f ⊓ I.comap g := by ext x; rfl
  have hf : ((I.comap g) ⊓ K.prod J).map f = K := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2.1
    · intro hx
      exact ⟨(x,1),⟨I.one_mem,hx,J.one_mem⟩,rfl⟩
  have hg : (K.prod J).map g = J := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2
    · intro hy
      exact ⟨(1,y),⟨K.one_mem,hy⟩,rfl⟩
  rw [he,← relIndex_inf_mul_relIndex,relIndex_comap,relIndex_comap,hf,hg]

lemma lb_prod_top {X Y : Type} [CommGroup X] [CommGroup Y]
    (N D : X →* X) (M E : Y →* Y) :
    lbIndex (N.prodMap M) (D.prodMap E) ⊤ =
      lbIndex N D ⊤ * lbIndex M E ⊤ := by
  unfold lbIndex
  rw [← MonoidHom.range_eq_map,MonoidHom.range_prodMap,top_inf_eq,MonoidHom.ker_prodMap,lb_prod_rel]
  simp only [← MonoidHom.range_eq_map,top_inf_eq]

abbrev LZ := Multiplicative ℤ

lemma lb_int_index (r : ℕ) :
    lbIndex (powMonoidHom r) (1 : LZ →* LZ) ⊤ = r := by
  have he : (powMonoidHom (α := LZ) r).range.toAddSubgroup =
      AddSubgroup.zmultiples (r : ℤ) := by
    apply SetLike.ext
    intro (x : ℤ)
    change (∃ y : LZ, y ^ r = Multiplicative.ofAdd x) ↔ x ∈ AddSubgroup.zmultiples (r : ℤ)
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨y,h⟩
      refine ⟨y.toAdd,?_⟩
      have h' := congrArg Multiplicative.toAdd h
      simp only [toAdd_pow, nsmul_eq_mul] at h'
      rw [zsmul_eq_mul,mul_comm]
      exact h'
    · rintro ⟨y,h⟩
      refine ⟨Multiplicative.ofAdd y, Multiplicative.toAdd.injective ?_⟩
      simp only [toAdd_pow, nsmul_eq_mul]
      rwa [zsmul_eq_mul,mul_comm] at h
  unfold lbIndex
  rw [← MonoidHom.range_eq_map,MonoidHom.ker_one,top_inf_eq,relIndex_top_right,
    ← index_toAddSubgroup,he]
  exact (Int.index_zmultiples (r : ℤ)).trans (Int.natAbs_natCast _)

lemma lb_int_zero (r : ℕ) (hr : 0 < r) :
    lbIndex (1 : LZ →* LZ) (powMonoidHom r) ⊤ = 1 := by
  apply relIndex_eq_one.mpr
  intro x hx
  have h : x^r = 1 := hx.2
  have ht := congrArg Multiplicative.toAdd h
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul] at ht
  have he : x = 1 := Multiplicative.toAdd.injective
    ((mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hr.ne'))
  rw [he]
  exact one_mem _

end ScaleByRankOne

/-! ## The norm and the generator difference -/

section Operators
variable (G X : Type) [Group G] [Fintype G] [CommGroup X] [MulDistribMulAction G X]

def lbN : X →* X where
  toFun x := ∏ g : G, g • x
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [smul_mul',Finset.prod_mul_distrib]

def lbD (s : G) : X →* X := (MulDistribMulAction.toMonoidHom X s) / MonoidHom.id X

lemma lbN_apply (x : X) : lbN G X x = ∏ g : G, g • x := rfl

lemma lbD_apply (s : G) (x : X) : lbD G X s x = s • x / x := rfl

lemma lbD_mem (s : G) (x : X) : x ∈ (lbD G X s).ker ↔ s • x = x :=
  div_eq_one

lemma lb_invariant (s : G) (x : X) : s • lbN G X x = lbN G X x := by
  rw [lbN_apply, Finset.smul_prod']
  exact Fintype.prod_equiv (Equiv.mulLeft s) _ _ fun g => (mul_smul s g x).symm

lemma lb_translate (s : G) (x : X) : lbN G X (s • x) = lbN G X x := by
  rw [lbN_apply,lbN_apply]
  exact Fintype.prod_equiv (Equiv.mulRight s) _ _ fun g => (mul_smul g s x).symm

lemma lb_stable (s : G) (A : Subgroup X) (h : ∀ g : G, ∀ x ∈ A, g • x ∈ A) :
    A.map (lbN G X) ≤ A ⊓ (lbD G X s).ker ∧ A.map (lbD G X s) ≤ A ⊓ (lbN G X).ker := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨A.prod_mem (fun g _ => h g x hx), (lbD_mem G X s _).mpr (lb_invariant G X s x)⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨A.div_mem (h s x hx) hx, ?_⟩
    change lbN G X (lbD G X s x) = 1
    rw [lbD_apply,map_div,lb_translate,div_eq_one]

lemma lb_fixed (s : G) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) (x : X)
    (hx : x ∈ (lbD G X s).ker) (g : G) : g • x = x := by
  obtain ⟨j,rfl⟩ := hs g
  induction j with
  | zero => rw [pow_zero,one_smul]
  | succ j ih => rw [pow_succ',mul_smul,ih,(lbD_mem G X s x).mp hx]

end Operators

/-! ## Permutation modules -/

abbrev LP (ι : Type) := Multiplicative (ι → ℤ)

local instance lbPermAction {G ι : Type} [Group G] [MulAction G ι] :
    MulDistribMulAction G (LP ι) where
  smul g x := Multiplicative.ofAdd (fun i => x.toAdd (g⁻¹ • i))
  one_smul x := by
    apply Multiplicative.toAdd.injective
    funext i
    change x.toAdd ((1 : G)⁻¹ • i) = x.toAdd i
    rw [inv_one,one_smul]
  mul_smul g h x := by
    apply Multiplicative.toAdd.injective
    funext i
    change x.toAdd ((g*h)⁻¹ • i) = x.toAdd (h⁻¹ • g⁻¹ • i)
    rw [mul_inv_rev,mul_smul]
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

lemma lb_perm_apply {G ι : Type} [Group G] [MulAction G ι] (g : G) (x : LP ι) (i : ι) :
    (g • x).toAdd i = x.toAdd (g⁻¹ • i) := rfl

section Orbits
variable (G : Type) [Group G] [Fintype G]
    {ι κ : Type} [Fintype ι] [Fintype κ] [MulAction G ι]

private lemma lb_orbit_count (i j : ι) (h : ∃ g : G, g • i = j) :
    Nat.card {g : G // g • i = j} = Nat.card (MulAction.stabilizer G i) := by
  obtain ⟨u,rfl⟩ := h
  apply Nat.card_congr
  exact
    { toFun := fun g => ⟨u⁻¹ * g.1, MulAction.mem_stabilizer_iff.mpr
        (by rw [mul_smul,g.property,inv_smul_smul])⟩
      invFun := fun g => ⟨u*g.1,by rw [mul_smul, MulAction.mem_stabilizer_iff.mp g.property]⟩
      left_inv := fun g => Subtype.ext (mul_inv_cancel_left u g.1)
      right_inv := fun g => Subtype.ext (inv_mul_cancel_left u g.1) }

lemma lb_orbit_sum (π : ι → κ) (horb : ∀ i j, π i = π j ↔ ∃ g : G, g • i = j)
    (i : ι) (x : LP ι) :
    (lbN G (LP ι) x).toAdd i = (Nat.card (MulAction.stabilizer G i) : ℤ) *
      ∑ j : ι, if π j = π i then x.toAdd j else 0 := by
  rw [lbN_apply,toAdd_prod,Finset.sum_apply]
  simp_rw [lb_perm_apply]
  trans ∑ g : G, x.toAdd (g • i)
  · exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
  rw [← Fintype.sum_fiberwise (fun g : G => g • i) (fun g => x.toAdd (g • i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (∑ g : {g : G // g • i = j}, x.toAdd (g.1 • i)) =
      (Nat.card {g : G // g • i = j} : ℤ) * x.toAdd j := by
    trans ∑ _g : {g : G // g • i = j}, x.toAdd j
    · exact Finset.sum_congr rfl fun g _ => congrArg _ g.property
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,Nat.card_eq_fintype_card]
  rw [he]
  split
  · rename_i h
    rw [lb_orbit_count G i j ((horb i j).mp h.symm)]
  · rename_i h
    haveI : IsEmpty {g : G // g • i = j} :=
      ⟨fun g => h ((horb i j).mpr ⟨g.1,g.property⟩).symm⟩
    simp

end Orbits

section Permutation
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def lbPush (π : ι → κ) (x : LP ι) : LP κ :=
  Multiplicative.ofAdd (fun k => ∑ i : ι, if π i = k then x.toAdd i else 0)

lemma lb_push_val (π : ι → κ) (x : LP ι) (k : κ) :
    (lbPush π x).toAdd k = ∑ i, if π i = k then x.toAdd i else 0 := rfl

lemma lb_push_id (x : LP ι) : lbPush id x = x := by
  apply Multiplicative.toAdd.injective
  funext i
  rw [lb_push_val]
  exact Fintype.sum_ite_eq' i _

lemma lb_push_comp (π : ι → κ) (r : κ → μ) (x : LP ι) :
    lbPush r (lbPush π x) = lbPush (r ∘ π) x := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [lb_push_val, Function.comp_apply]
  have hh (k : κ) :
      (if r k = i then ∑ j, (if π j = k then x.toAdd j else 0) else 0) =
        ∑ j, if π j = k then (if r k = i then x.toAdd j else 0) else 0 := by
    by_cases h : r k = i <;> simp [h]
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

def lbDelta (i : ι) (a : ℤ) : LP ι :=
  Multiplicative.ofAdd fun j => if i = j then a else 0

lemma lb_push_prod (π : ι → κ) (x : LP ι) :
    lbPush π x = ∏ i : ι, lbDelta (π i) (x.toAdd i) := by
  apply Multiplicative.toAdd.injective
  funext k
  rw [lb_push_val,toAdd_prod,Finset.sum_apply]
  rfl

lemma lb_delta_translate {G : Type} [Group G] [MulAction G ι] (g : G) (i : ι) (a : ℤ) :
    g • lbDelta i a = lbDelta (g • i) a := by
  apply Multiplicative.toAdd.injective
  funext j
  rw [lb_perm_apply]
  change (if i = g⁻¹ • j then a else 0) = (if g • i = j then a else 0)
  rw [eq_inv_smul_iff]

end Permutation

lemma lb_trivial_delta {G X Y : Type} [Group G] [Fintype G] [CommGroup X] [MulDistribMulAction G X]
    [CommGroup Y] (s : G) (hs : ∀ g, ∃ j : ℕ, s^j = g) (φ : X →* Y)
    (h : (lbD G X s).range ≤ φ.ker) (g : G) (x : X) : φ (g • x) = φ x := by
  obtain ⟨n,rfl⟩ := hs g
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih =>
    have he : φ (lbD G X s (s^n • x)) = 1 := h ⟨_,rfl⟩
    rw [lbD_apply,map_div,div_eq_one] at he
    rw [pow_succ',mul_smul,he,ih]

set_option maxHeartbeats 1000000 in
lemma lb_perm_one (G : Type) [Group G] [Fintype G] {ι κ : Type} [Fintype ι] [Fintype κ]
    [MulAction G ι] (s : G) (hs : ∀ g, ∃ j : ℕ, s^j = g)
    (π : ι → κ) (r : κ → ι) (hr : ∀ k, π (r k) = k)
    (horb : ∀ i j, π i = π j ↔ ∃ g : G, g • i = j) :
    lbIndex (lbD G (LP ι) s) (lbN G (LP ι)) ⊤ = 1 := by
  unfold lbIndex
  rw [← MonoidHom.range_eq_map,top_inf_eq,Subgroup.relIndex_eq_one]
  intro x hx
  have hp : lbPush π x = 1 := by
    apply Multiplicative.toAdd.injective
    funext k
    have he := lb_orbit_sum G π horb (r k) x
    rw [show lbN G (LP ι) x = 1 from hx,hr] at he
    have h0 : (Nat.card (MulAction.stabilizer G (r k)) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact (mul_eq_zero.mp he.symm).resolve_left h0
  let J := (lbD G (LP ι) s).range
  let φ := QuotientGroup.mk' J
  have hφ : J ≤ φ.ker := (QuotientGroup.ker_mk' J).ge
  have he : φ (lbPush (r ∘ π) x) = φ (lbPush id x) := by
    rw [lb_push_prod,lb_push_prod,map_prod,map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨g,hg⟩ := (horb i (r (π i))).mp (hr (π i)).symm
    rw [Function.comp_apply,id_eq,← hg,← lb_delta_translate]
    exact lb_trivial_delta s hs φ hφ g _
  rw [← lb_push_comp, hp, lb_push_id, show lbPush r 1 = 1 from by
    apply Multiplicative.toAdd.injective
    funext i
    rw [lb_push_val]
    simp, map_one] at he
  exact (QuotientGroup.eq_one_iff x).mp he.symm

set_option maxHeartbeats 1500000 in
lemma lb_perm_zero (G : Type) [Group G] [Fintype G] {ι κ : Type} [Fintype ι] [Fintype κ]
    [MulAction G ι] (s : G) (hs : ∀ g, ∃ j : ℕ, s^j = g)
    (π : ι → κ) (r : κ → ι) (hr : ∀ k, π (r k) = k)
    (horb : ∀ i j, π i = π j ↔ ∃ g : G, g • i = j) :
    lbIndex (lbN G (LP ι)) (lbD G (LP ι) s) ⊤ =
      ∏ k : κ, Nat.card (MulAction.stabilizer G (r k)) := by
  let e (k : κ) := Nat.card (MulAction.stabilizer G (r k))
  let V := Multiplicative ((k : κ) → ZMod (e k))
  let f : LP ι →* V :=
    { toFun := fun x => Multiplicative.ofAdd fun k => (x.toAdd (r k) : ZMod (e k))
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext k
        exact Int.cast_zero
      map_mul' := by
        intro x y
        apply Multiplicative.toAdd.injective
        funext k
        exact Int.cast_add _ _ }
  let H := (lbD G (LP ι) s).ker
  let N := lbN G (LP ι)
  have hf : H.map f = ⊤ := by
    apply top_unique
    intro y _
    choose c hc using fun k => ZMod.intCast_surjective (y.toAdd k)
    let x : LP ι := Multiplicative.ofAdd (fun i => c (π i))
    refine ⟨x,(lbD_mem G _ s x).mpr ?_,?_⟩
    · apply Multiplicative.toAdd.injective
      funext i
      change c (π (s⁻¹ • i)) = c (π i)
      rw [← (horb i (s⁻¹ • i)).mpr ⟨s⁻¹,rfl⟩]
    · apply Multiplicative.toAdd.injective
      funext k
      change (c (π (r k)) : ZMod (e k)) = y.toAdd k
      rw [hr,hc]
  have hz (x : LP ι) : x ∈ f.ker ↔ ∀ k, (e k : ℤ) ∣ x.toAdd (r k) := by
    constructor
    · intro h k
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      exact congrArg (fun y : V => y.toAdd k) (show f x = 1 from h)
    · intro h
      apply Multiplicative.toAdd.injective
      funext k
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h k)
  have hor (x : LP ι) (hx : x ∈ H) (i : ι) : x.toAdd i = x.toAdd (r (π i)) := by
    obtain ⟨g,hg⟩ := (horb (r (π i)) i).mp (hr (π i))
    have hh := lb_perm_apply g⁻¹ x (r (π i))
    rwa [lb_fixed G _ s hs x hx,inv_inv,hg,eq_comm] at hh
  have hn (x : LP ι) (k : κ) : (N x).toAdd (r k) =
      (e k : ℤ) * (lbPush π x).toAdd k := by
    rw [lb_push_val]
    simpa only [hr] using lb_orbit_sum G π horb (r k) x
  have hN (x : LP ι) : N x ∈ H := (lbD_mem G _ s _).mpr (lb_invariant G _ s x)
  have he : N.range = f.ker ⊓ H := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨(hz _).mpr fun k => ⟨_,hn y k⟩,hN y⟩
    · intro h
      choose c hc using (hz x).mp h.1
      let y := lbPush r (Multiplicative.ofAdd c)
      have hy : lbPush π y = Multiplicative.ofAdd c := by
        unfold y
        rw [lb_push_comp, show π ∘ r = id from funext hr, lb_push_id]
      refine ⟨y,?_⟩
      apply Multiplicative.toAdd.injective
      funext i
      rw [hor (N y) (hN y) i, hor x h.2 i, hn,hy,hc]
      rfl
  unfold lbIndex
  rw [← MonoidHom.range_eq_map,top_inf_eq]
  change N.range.relIndex H = _
  rw [he, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker,hf,
    Nat.card_congr (Subgroup.topEquiv (G := V)).toEquiv]
  change Nat.card ((k : κ) → ZMod (e k)) = _
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun k _ => Nat.card_zmod _

/-! ## A lattice of units from the logarithmic embedding -/

local instance lbUnitsAction {K L : Type} [Field K] [Field L] [Algebra K L] :
    MulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ := Units.mulDistribMulActionRight

lemma lb_unit_smul {K L : Type} [Field K] [Field L] [Algebra K L] (g : L ≃ₐ[K] L)
    (u : (𝓞 L)ˣ) : ((g • u : (𝓞 L)ˣ) : L) = g (u : L) := rfl

def lbLog {L : Type} [Field L] (w : InfinitePlace L) : (𝓞 L)ˣ →* Multiplicative ℝ where
  toFun u := Multiplicative.ofAdd (Real.log (w (u : L)))
  map_one' := by
    change Multiplicative.ofAdd (Real.log (w 1)) = 1
    rw [map_one,Real.log_one]
    rfl
  map_mul' := by
    intro a b
    change Multiplicative.ofAdd (Real.log (w ((a : L) * (b : L)))) =
      Multiplicative.ofAdd (Real.log (w (a : L)) + Real.log (w (b : L)))
    rw [map_mul, Real.log_mul (Units.pos_at_place a w).ne' (Units.pos_at_place b w).ne']

set_option maxHeartbeats 1000000 in
lemma lb_choose_units (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∃ b : InfinitePlace L → (𝓞 L)ˣ, (∀ g : L ≃ₐ[K] L, ∀ v, g • b v = b (g • v)) ∧
      ∀ w v : InfinitePlace L, w ≠ v → Real.log (w (b v : L)) < 0 := by
  choose u hu using Units.dirichletUnitTheorem.exists_unit L
  let b := fun v : InfinitePlace L => ∏ g : L ≃ₐ[K] L, g • u (g⁻¹ • v)
  refine ⟨b, ?_, ?_⟩
  · intro g v
    unfold b
    rw [Finset.smul_prod']
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ ?_
    intro a
    change g • a • u (a⁻¹ • v) = (g*a) • u ((g*a)⁻¹ • g • v)
    rw [mul_inv_rev,mul_smul,mul_smul,inv_smul_smul]
  · intro w v hv
    change ((lbLog w) (b v)).toAdd < 0
    unfold b
    rw [map_prod,toAdd_prod]
    refine Finset.sum_neg (fun g _ => ?_) Finset.univ_nonempty
    have hw : g⁻¹ • w ≠ g⁻¹ • v := fun h => hv ((MulAction.bijective g⁻¹).1 h)
    change Real.log (w ((g • u (g⁻¹ • v) : (𝓞 L)ˣ) : L)) < 0
    rw [lb_unit_smul]
    exact hu _ _ hw

lemma lb_matrix {ι : Type} [Fintype ι] (A : ι → ι → ℝ)
    (hneg : ∀ w v, w ≠ v → A w v < 0) (hzero : ∀ v, ∑ w, A w v = 0)
    (c : ι → ℤ) (hc : ∑ v, c v = 0) (h : ∀ w, ∑ v, A w v * (c v : ℝ) = 0) :
    c = 0 := by
  by_cases hle : ∀ v, c v ≤ 0
  · funext v
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hle i)).mp hc v (Finset.mem_univ v)
  obtain ⟨p, hp⟩ := not_forall.mp hle
  have hp' : 0 < c p := lt_of_not_ge hp
  have hn : ∃ q, c q < 0 := by
    by_contra! hnn
    have hpos : 0 < ∑ v, c v :=
      Finset.sum_pos' (fun i _ => hnn i) ⟨p, Finset.mem_univ p, hp'⟩
    exact hpos.ne' hc
  obtain ⟨q, hq⟩ := hn
  let D := Finset.univ.filter fun v => 0 < c v
  have hD (v : ι) : v ∈ D ↔ 0 < c v := by simp [D]
  have hqD : q ∈ Dᶜ := Finset.mem_compl.mpr (fun hq' => hq.not_gt ((hD q).mp hq'))
  -- In each positive column the complementary row sum is strictly negative.
  have hpos (v : ι) (hv : 0 < c v) : 0 < (∑ w ∈ D, A w v) * (c v : ℝ) := by
    have hneg' : (∑ w ∈ Dᶜ, A w v) < 0 := by
      refine Finset.sum_neg ?_ ⟨q, hqD⟩
      intro w hw
      exact hneg w v (fun e => Finset.mem_compl.mp hw (e.symm ▸ (hD v).mpr hv))
    have hsum := (Finset.sum_add_sum_compl D (fun w => A w v)).trans (hzero v)
    rw [eq_neg_iff_add_eq_zero.mpr hsum]
    exact mul_pos (neg_pos.mpr hneg') (by exact_mod_cast hv)
  have htotal : 0 < ∑ v, (∑ w ∈ D, A w v) * (c v : ℝ) := by
    refine Finset.sum_pos' ?_ ⟨p, Finset.mem_univ p, hpos p hp'⟩
    intro v _
    by_cases hv : 0 < c v
    · exact (hpos v hv).le
    refine mul_nonneg_of_nonpos_of_nonpos (Finset.sum_nonpos ?_) ?_
    · intro w hw
      exact (hneg w v (fun e => hv (e ▸ (hD w).mp hw))).le
    · exact_mod_cast le_of_not_gt hv
  simp_rw [Finset.sum_mul] at htotal
  rw [Finset.sum_comm] at htotal
  exact (htotal.ne' (Finset.sum_eq_zero fun w _ => h w)).elim

def lbUnitsMap {L : Type} [Field L] [NumberField L] (b : InfinitePlace L → (𝓞 L)ˣ) :
    LP (InfinitePlace L) →* ((𝓞 L)ˣ × LZ) where
  toFun x := (∏ v, b v ^ (x.toAdd v), Multiplicative.ofAdd (∑ v, x.toAdd v))
  map_one' := by
    apply Prod.ext
    · change (∏ v, b v ^ (0 : ℤ)) = 1
      simp
    · change Multiplicative.ofAdd (∑ _ : InfinitePlace L, (0 : ℤ)) = 1
      rw [Finset.sum_const_zero]
      rfl
  map_mul' := by
    intro x y
    apply Prod.ext
    · change (∏ v, b v ^ (x.toAdd v + y.toAdd v)) =
        (∏ v, b v ^ (x.toAdd v)) * (∏ v, b v ^ (y.toAdd v))
      simp only [zpow_add,Finset.prod_mul_distrib]
    · change Multiplicative.ofAdd (∑ v, (x.toAdd v + y.toAdd v)) =
        Multiplicative.ofAdd ((∑ v, x.toAdd v) + (∑ v, y.toAdd v))
      rw [Finset.sum_add_distrib]

lemma lb_units_inj (L : Type) [Field L] [NumberField L] (b : InfinitePlace L → (𝓞 L)ˣ)
    (hb : ∀ w v : InfinitePlace L, w ≠ v → Real.log (w (b v : L)) < 0) :
    Function.Injective (lbUnitsMap b) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro x hx
  have he : lbUnitsMap b x = 1 := hx
  have hc : (∑ v, x.toAdd v) = 0 := congrArg (fun p => p.2.toAdd) he
  have hu : (∏ v, b v ^ x.toAdd v) = 1 := congrArg Prod.fst he
  let A := fun w v : InfinitePlace L => (w.mult : ℝ) * Real.log (w (b v : L))
  have hneg (w v : InfinitePlace L) (h : w ≠ v) : A w v < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast w.mult_pos) (hb w v h)
  have hz (v : InfinitePlace L) : ∑ w, A w v = 0 := Units.sum_mult_mul_log (b v)
  have heq (w : InfinitePlace L) : ∑ v, A w v * (x.toAdd v : ℝ) = 0 := by
    have hs := congrArg (lbLog w) hu
    rw [map_prod,map_one] at hs
    have hs' := congrArg Multiplicative.toAdd hs
    simp only [map_zpow,toAdd_prod,toAdd_zpow,zsmul_eq_mul,toAdd_one] at hs'
    calc
      _ = (w.mult : ℝ) * (∑ v, (x.toAdd v : ℝ) * (lbLog w (b v)).toAdd) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        change (w.mult : ℝ) * Real.log (w (b v : L)) * (x.toAdd v : ℝ) =
          (w.mult : ℝ) * ((x.toAdd v : ℝ) * Real.log (w (b v : L)))
        ring
      _ = 0 := by rw [hs',mul_zero]
  exact Multiplicative.toAdd.injective (lb_matrix A hneg hz x.toAdd hc heq)

lemma lb_units_equivariant (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (b : InfinitePlace L → (𝓞 L)ˣ)
    (hb : ∀ g : L ≃ₐ[K] L, ∀ v, g • b v = b (g • v))
    (g : L ≃ₐ[K] L) (x : LP (InfinitePlace L)) :
    lbUnitsMap b (g • x) = (g • (lbUnitsMap b x).1,(lbUnitsMap b x).2) := by
  apply Prod.ext
  · change (∏ v, b v ^ ((g • x).toAdd v)) = g • (∏ v, b v ^ x.toAdd v)
    rw [Finset.smul_prod']
    symm
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun v => ?_
    change g • b v ^ x.toAdd v = b (g • v) ^ ((g • x).toAdd (g • v))
    rw [lb_perm_apply,inv_smul_smul,smul_zpow',hb]
  · apply Multiplicative.toAdd.injective
    change (∑ v, (g • x).toAdd v) = ∑ v, x.toAdd v
    exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun v => rfl)

private lemma lb_fg_range {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ B] (f : A →+ B) (hf : Function.Injective f)
    (hr : Module.finrank ℤ A = Module.finrank ℤ B) : f.range.index ≠ 0 := by
  have hi : Function.Injective f.toIntLinearMap := hf
  have hq : Module.finrank ℤ (B ⧸ f.toIntLinearMap.range) = 0 := by
    have h := f.toIntLinearMap.range.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hi, hr] at h
    exact Nat.add_right_cancel (h.trans (Nat.zero_add _).symm)
  have hfin : Finite (B ⧸ f.toIntLinearMap.range) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp hq)
  rw [AddSubgroup.index_ne_zero_iff_finite]
  exact hfin

private lemma lb_fg_prod (B : Type) [AddCommGroup B] [Module.Finite ℤ B] :
    Module.finrank ℤ (B × ℤ) = 1 + Module.finrank ℤ B := by
  have h := (LinearMap.snd ℤ B ℤ).ker.finrank_quotient_add_finrank
  have e := LinearMap.quotKerEquivOfSurjective (LinearMap.snd ℤ B ℤ)
    LinearMap.snd_surjective
  have hi : Function.Injective (LinearMap.inl ℤ B ℤ) := LinearMap.inl_injective
  rw [e.finrank_eq, LinearMap.ker_snd, LinearMap.finrank_range_of_inj hi,
    Module.finrank_self] at h
  exact h.symm

lemma lb_fg (L : Type) [Field L] [NumberField L]
    (f : Multiplicative (InfinitePlace L → ℤ) →* ((𝓞 L)ˣ × Multiplicative ℤ))
    (hf : Function.Injective f) : f.range.index ≠ 0 := by
  let e : Additive ((𝓞 L)ˣ × Multiplicative ℤ) ≃ₗ[ℤ] (Additive (𝓞 L)ˣ × ℤ) :=
    ((AddEquiv.prodAdditive (𝓞 L)ˣ (Multiplicative ℤ)).trans
      ((AddEquiv.refl _).prodCongr (AddEquiv.additiveMultiplicative ℤ))).toIntLinearEquiv
  let d : Additive (Multiplicative (InfinitePlace L → ℤ)) ≃ₗ[ℤ] (InfinitePlace L → ℤ) :=
    (AddEquiv.additiveMultiplicative _).toIntLinearEquiv
  letI : Module.Finite ℤ (Additive ((𝓞 L)ˣ × Multiplicative ℤ)) :=
    Module.Finite.equiv e.symm
  have hi : Function.Injective (MonoidHom.toAdditive f) := by
    rw [MonoidHom.coe_toAdditive]
    exact Additive.ofMul.injective.comp (hf.comp Additive.toMul.injective)
  rw [← Subgroup.index_toAddSubgroup, ← MonoidHom.coe_toAdditive_range]
  apply lb_fg_range _ hi
  rw [d.finrank_eq, e.finrank_eq, Module.finrank_fintype_fun_eq_card, lb_fg_prod,
    NumberField.Units.finrank_eq, NumberField.Units.rank]
  have hp : 0 < Fintype.card (InfinitePlace L) := Fintype.card_pos
  omega

section RatioImage
variable {X Y : Type} [CommGroup X] [CommGroup Y]

lemma lb_ratio_range (f : X →* Y) (hf : Function.Injective f) (hfi : f.range.index ≠ 0)
    (N D : X →* X) (N' D' : Y →* Y)
    (hN : N'.comp f = f.comp N) (hD : D'.comp f = f.comp D)
    (h1 : ∀ y, D' (N' y) = 1) (h2 : ∀ y, N' (D' y) = 1)
    (r s : ℕ) (h : lbRatio N D ⊤ r s) : lbRatio N' D' ⊤ r s := by
  have hn : f.range.map N' ≤ f.range ⊓ D'.ker := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨⟨N x,DFunLike.congr_fun hN.symm x⟩,h1 _⟩
  have hd : f.range.map D' ≤ f.range ⊓ N'.ker := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨⟨D x,DFunLike.congr_fun hD.symm x⟩,h2 _⟩
  have hn' : (⊤ : Subgroup Y).map N' ≤ ⊤ ⊓ D'.ker := by
    rintro _ ⟨y,_,rfl⟩
    exact ⟨trivial,h1 y⟩
  have hd' : (⊤ : Subgroup Y).map D' ≤ ⊤ ⊓ N'.ker := by
    rintro _ ⟨y,_,rfl⟩
    exact ⟨trivial,h2 y⟩
  have hi : f.range.relIndex ⊤ ≠ 0 := by rwa [Subgroup.relIndex_top_right]
  apply (lb_ratio_scale N' D' _ _ le_top hn hn' hd hd' hi r s).mp
  rw [MonoidHom.range_eq_map]
  exact (lb_ratio_map f hf N D N' D' hN hD ⊤ r s).mpr h

end RatioImage

set_option maxHeartbeats 1500000 in
lemma lb_plus (G : Type) [Group G] [Fintype G] (s : G)
    (X Y : Type) [CommGroup X] [CommGroup Y] [MulDistribMulAction G X]
    [MulDistribMulAction G Y] (f : X →* Y × LZ) (hf : Function.Injective f)
    (hfi : f.range.index ≠ 0) (he : ∀ g : G, ∀ x, f (g • x) = (g • (f x).1,(f x).2))
    (a : ℕ) (h : lbRatio (lbN G X) (lbD G X s) ⊤ 1 a) :
    lbRatio (lbN G Y) (lbD G Y s) ⊤ (Nat.card G) a := by
  let N := (lbN G Y).prodMap (powMonoidHom (α := LZ) (Nat.card G))
  let D := (lbD G Y s).prodMap (1 : LZ →* LZ)
  have hN : N.comp f = f.comp (lbN G X) := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,lbN_apply,map_prod]
    simp_rw [he]
    apply Prod.ext
    · rw [Prod.fst_prod]
      rfl
    · rw [Prod.snd_prod,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card]
      rfl
  have hD : D.comp f = f.comp (lbD G X s) := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,lbD_apply,map_div,he]
    apply Prod.ext
    · rfl
    · change (1 : LZ) = (f x).2 / (f x).2
      exact (div_eq_one.mpr rfl).symm
  have h1 (y : Y × LZ) : D (N y) = 1 := by
    apply Prod.ext
    · exact (lbD_mem G Y s _).mpr (lb_invariant G Y s y.1)
    · rfl
  have h2 (y : Y × LZ) : N (D y) = 1 := by
    apply Prod.ext
    · change lbN G Y (lbD G Y s y.1) = 1
      rw [lbD_apply,map_div,lb_translate,div_eq_one]
    · exact one_pow _
  have hh := lb_ratio_range f hf hfi _ _ N D hN hD h1 h2 1 a h
  unfold lbRatio N D at hh
  rw [lb_prod_top,lb_prod_top,lb_int_index,lb_int_zero _ Nat.card_pos,mul_one,one_mul] at hh
  exact ⟨left_ne_zero_of_mul hh.1, (mul_comm _ _).trans hh.2⟩

/-! ## The unit index formula and restriction to congruence subgroups -/

abbrev LBRam (K L : Type) [Field K] [Field L] [Algebra K L] :=
  {v : InfinitePlace K // ¬ v.IsUnramifiedIn L}

set_option maxHeartbeats 1200000 in
lemma lb_place_ratio (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    lbRatio (lbN (L ≃ₐ[K] L) (LP (InfinitePlace L)))
      (lbD (L ≃ₐ[K] L) (LP (InfinitePlace L)) s) ⊤ 1 (2 ^ Nat.card (LBRam K L)) := by
  let π (w : InfinitePlace L) := w.comap (algebraMap K L)
  obtain ⟨r,hr⟩ : ∃ r : InfinitePlace K → InfinitePlace L, ∀ v, π (r v) = v :=
    Function.surjective_iff_hasRightInverse.mp (InfinitePlace.comap_surjective (k := K) (K := L))
  have horb (i j : InfinitePlace L) : π i = π j ↔ ∃ g : L ≃ₐ[K] L, g • i = j :=
    InfinitePlace.mem_orbit_iff.symm
  have he (v : InfinitePlace K) :
      Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) (r v)) =
      if v.IsUnramifiedIn L then 1 else 2 := by
    have hi : v.IsUnramifiedIn L ↔ (r v).IsUnramified K := by
      have hh := InfinitePlace.isUnramifiedIn_comap (k := K) (w := r v)
      rwa [show (r v).comap (algebraMap K L) = v from hr v] at hh
    rw [InfinitePlace.card_stabilizer, ← hi]
  unfold lbRatio
  rw [lb_perm_zero _ s hs π r hr horb,lb_perm_one _ s hs π r hr horb]
  simp_rw [he]
  rw [Finset.prod_ite (fun _ => 1) (fun _ => 2),Finset.prod_const,Finset.prod_const,
    one_pow,one_mul,one_mul,mul_one]
  have hc : Nat.card (LBRam K L) =
      (Finset.univ.filter (fun v : InfinitePlace K => ¬ v.IsUnramifiedIn L)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [hc]
  exact ⟨by positivity,rfl⟩

lemma lb_units_ratio (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    lbRatio (lbN (L ≃ₐ[K] L) (𝓞 L)ˣ)
      (lbD (L ≃ₐ[K] L) (𝓞 L)ˣ s) ⊤ (Nat.card (L ≃ₐ[K] L)) (2 ^ Nat.card (LBRam K L)) := by
  obtain ⟨b,hb,hn⟩ := lb_choose_units K L
  have hi := lb_units_inj L b hn
  exact lb_plus (L ≃ₐ[K] L) s _ _ (lbUnitsMap b) hi (lb_fg L _ hi)
    (lb_units_equivariant K L b hb) _ (lb_place_ratio K L s hs)

section UnitIncl
variable (L : Type) [Field L] [NumberField L]

abbrev LBJ := (FractionalIdeal (𝓞 L)⁰ L)ˣ

def lbP : Lˣ →* LBJ L := toPrincipalIdeal (𝓞 L) L

def lbUnitIncl : (𝓞 L)ˣ →* Lˣ := Units.map (algebraMap (𝓞 L) L).toMonoidHom

lemma lb_incl_inj : Function.Injective (lbUnitIncl L) :=
  Units.map_injective (show Function.Injective ((algebraMap (𝓞 L) L).toMonoidHom) from
    Subtype.val_injective)

lemma lb_incl_range : (lbUnitIncl L).range = (lbP L).ker := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    apply toPrincipalIdeal_eq_iff.mpr
    change FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L u) = 1
    rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
      FractionalIdeal.coeIdeal_top]
  · intro hx
    have hi (z : Lˣ) (hz : z ∈ (lbP L).ker) :
        ∃ a : 𝓞 L, algebraMap (𝓞 L) L a = z := by
      apply (FractionalIdeal.mem_one_iff (𝓞 L)⁰).mp
      exact FractionalIdeal.spanSingleton_le_iff_mem.mp (toPrincipalIdeal_eq_iff.mp hz).le
    obtain ⟨a,ha⟩ := hi x hx
    obtain ⟨b,hb⟩ := hi x⁻¹ ((lbP L).ker.inv_mem hx)
    have hab : a * b = 1 := by
      apply (IsFractionRing.injective (𝓞 L) L)
      rw [map_mul,map_one,ha,hb,Units.mul_inv]
    exact ⟨⟨a,b,hab,(mul_comm _ _).trans hab⟩, Units.ext ha⟩

def lbContains (f : Ideal (𝓞 L)) (R : Subgroup Lˣ) : Prop :=
  ∀ (x : Lˣ) (a : 𝓞 L), (a : L) = x → a - 1 ∈ f → (∀ τ : L →+* ℝ, 0 < τ x) → x ∈ R

lemma lb_unit_index (f : Ideal (𝓞 L)) (hf : f ≠ ⊥) (R : Subgroup Lˣ)
    (hR : lbContains L f R) : (R ⊓ (lbP L).ker).relIndex (lbP L).ker ≠ 0 := by
  rw [Subgroup.inf_relIndex_right,← lb_incl_range,← Subgroup.index_comap]
  letI : Finite (𝓞 L ⧸ f) := f.finiteQuotientOfFreeOfNeBot hf
  let t := Nat.card (𝓞 L ⧸ f)ˣ
  have ht : 0 < t := Nat.card_pos
  let F := Units.map (Ideal.Quotient.mk f).toMonoidHom
  have hm : (powMonoidHom (α := (𝓞 L)ˣ) (t*2)).range ≤ R.comap (lbUnitIncl L) := by
    rintro _ ⟨u,rfl⟩
    change lbUnitIncl L (u ^ (t*2)) ∈ R
    refine hR _ ↑(u ^ (t*2)) rfl ?_ ?_
    · apply (Ideal.Quotient.eq_zero_iff_mem).mp
      rw [map_sub,map_one,sub_eq_zero]
      change (F (u ^ (t*2)) : (𝓞 L ⧸ f)) = 1
      rw [map_pow,pow_mul, show F u ^ t = 1 from pow_card_eq_one',one_pow,Units.val_one]
    · intro τ
      rw [pow_mul,map_pow,Units.val_pow_eq_pow_val,map_pow]
      exact sq_pos_of_ne_zero ((map_ne_zero τ).mpr (Units.ne_zero _))
  letI : Group.FG (𝓞 L)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have hi := Subgroup.finiteIndex_range_powMonoidHom_of_fg (𝓞 L)ˣ
    (n := t*2) (by positivity)
  rw [← Subgroup.relIndex_top_right]
  intro he
  have he' := Subgroup.relIndex_eq_zero_of_le_left hm he
  rw [Subgroup.relIndex_top_right] at he'
  exact hi.index_ne_zero he'

end UnitIncl

lemma lb_operators {G X Y : Type} [Group G] [Fintype G] [CommGroup X] [CommGroup Y]
    [MulDistribMulAction G X] [MulDistribMulAction G Y] (s : G) (f : X →* Y)
    (h : ∀ (g : G) x, g • f x = f (g • x)) :
    (lbN G Y).comp f = f.comp (lbN G X) ∧ (lbD G Y s).comp f = f.comp (lbD G X s) := by
  constructor
  · ext x
    simp only [MonoidHom.comp_apply,lbN_apply,map_prod,h]
  · ext x
    simp only [MonoidHom.comp_apply,lbD_apply,map_div,h]

section RelUnits
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

lemma lb_incl_smul (g : L ≃ₐ[K] L) (x : (𝓞 L)ˣ) :
    g • lbUnitIncl L x = lbUnitIncl L (g • x) := Units.ext rfl

lemma lb_rel_ratio (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g)
    (R : Subgroup Lˣ) (hR : ∀ (g : L ≃ₐ[K] L), ∀ x ∈ R, g • x ∈ R)
    (f : Ideal (𝓞 L)) (hf : f ≠ ⊥) (hc : lbContains L f R) :
    lbRatio (lbN (L ≃ₐ[K] L) Lˣ) (lbD (L ≃ₐ[K] L) Lˣ s)
      (R ⊓ (lbP L).ker) (Nat.card (L ≃ₐ[K] L)) (2 ^ Nat.card (LBRam K L)) := by
  have hk (g : L ≃ₐ[K] L) : ∀ x ∈ (lbP L).ker, g • x ∈ (lbP L).ker := by
    rw [← lb_incl_range]
    rintro _ ⟨u,rfl⟩
    exact ⟨g • u,(lb_incl_smul K L g u).symm⟩
  have ha := lb_stable _ _ s (R ⊓ (lbP L).ker) fun g x hx => ⟨hR g x hx.1,hk g x hx.2⟩
  have hb := lb_stable _ _ s (lbP L).ker hk
  apply (lb_ratio_scale _ _ _ _ inf_le_right ha.1 hb.1 ha.2 hb.2
    (lb_unit_index L f hf R hc) _ _).mpr
  rw [← lb_incl_range,MonoidHom.range_eq_map]
  obtain ⟨hN,hD⟩ := lb_operators s (lbUnitIncl L) (lb_incl_smul K L)
  exact (lb_ratio_map _ (lb_incl_inj L) _ _ _ _ hN hD ⊤ _ _).mpr (lb_units_ratio K L s hs)

end RelUnits

/-! ## Norm signs and approximation at real places -/

open scoped ComplexConjugate in
private lemma ub_field_norm_pos {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (x : F) (hx : x ≠ 0)
    (hp : ∀ τ : F →+* ℝ, 0 < τ x) (σ : K →+* ℝ) :
    0 < σ (Algebra.norm K x) := by
  letI : Algebra K ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  have hσ (a : K) : algebraMap K ℂ a = (σ a : ℂ) := rfl
  let c (τ : F →ₐ[K] ℂ) : F →ₐ[K] ℂ :=
    { toRingHom := ComplexEmbedding.conjugate τ.toRingHom
      commutes' := by
        intro a
        change conj (τ (algebraMap K F a)) = algebraMap K ℂ a
        rw [τ.commutes, hσ, Complex.conj_ofReal] }
  have hn (τ : F →ₐ[K] ℂ) : 0 < ‖τ x‖ :=
    norm_pos_iff.mpr ((map_ne_zero τ).mpr hx)
  have hs : (∏ τ : F →ₐ[K] ℂ, τ x / (‖τ x‖ : ℂ)) = 1 := by
    refine Finset.prod_ninvolution c ?_ ?_ (fun _ => Finset.mem_univ _) ?_
    · intro τ
      change τ x / (‖τ x‖ : ℂ) * (conj (τ x) / (‖conj (τ x)‖ : ℂ)) = 1
      rw [div_mul_div_comm, Complex.norm_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, ← sq]
      exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hn τ).ne'))
    · intro τ hne heq
      have hr : ComplexEmbedding.IsReal τ.toRingHom :=
        ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom heq)
      have hreal : (hr.embedding x : ℂ) = τ x := hr.coe_embedding_apply x
      apply hne
      rw [← hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp hr.embedding)]
      exact div_self (Complex.ofReal_ne_zero.mpr (hp hr.embedding).ne')
    · intro τ
      apply AlgHom.ext
      intro y
      change conj (conj (τ y)) = τ y
      simp
  have hprod : 0 < ∏ τ : F →ₐ[K] ℂ, ‖τ x‖ := Finset.prod_pos fun τ _ => hn τ
  rw [Finset.prod_div_distrib, ← Complex.ofReal_prod,
    div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hprod.ne'),
    ← Algebra.norm_eq_prod_embeddings K ℂ x, hσ] at hs
  rw [Complex.ofReal_injective hs]
  exact hprod

private lemma lb_sign_approx (K : Type) [Field K] [NumberField K]
    (s : (K →+* ℝ) → Prop) :
    ∃ y : K, ∀ τ : K →+* ℝ, (s τ → 1 < τ y) ∧ (¬ s τ → τ y < -1) := by
  let w (τ : K →+* ℝ) := InfinitePlace.mk (Complex.ofRealHom.comp τ)
  let v (τ : K →+* ℝ) := (w τ).1
  have hv : Pairwise fun σ τ => ¬ (v σ).IsEquiv (v τ) := by
    intro σ τ hne h
    apply hne
    have he : w σ = w τ := InfinitePlace.eq_iff_isEquiv.mpr h
    apply RingHom.ext
    intro a
    apply Complex.ofReal_injective
    rcases InfinitePlace.mk_eq_iff.mp he with h' | h'
    · exact RingHom.congr_fun h' a
    · simpa only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply,
        Complex.ofRealHom_eq_coe, Complex.conj_ofReal] using RingHom.congr_fun h' a
  have hdense := AbsoluteValue.denseRange_algebraMap_pi (v := v)
    (fun τ => (w τ).isNontrivial) hv
  let z (τ : K →+* ℝ) : K := if s τ then 2 else -2
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hdense
    (fun τ => WithAbs.toAbs (v τ) (z τ)) 1 zero_lt_one
  refine ⟨y, fun τ => ?_⟩
  have h := (dist_pi_lt_iff zero_lt_one).mp hy τ
  change dist (WithAbs.toAbs (v τ) (z τ)) (WithAbs.toAbs (v τ) y) < 1 at h
  rw [dist_eq_norm, ← WithAbs.toAbs_sub, WithAbs.norm_toAbs_eq] at h
  change ‖(τ (z τ - y) : ℂ)‖ < 1 at h
  rw [Complex.norm_real, Real.norm_eq_abs, map_sub, abs_lt] at h
  constructor
  · intro hs
    simp only [z, if_pos hs, map_ofNat] at h
    linarith
  · intro hs
    simp only [z, if_neg hs, map_neg, map_ofNat] at h
    linarith

lemma lb_approx (K : Type) [Field K] [NumberField K] (d : ℕ) (hd : 1 < d)
    (s : (K →+* ℝ) → Prop) :
    ∃ x : 𝓞 K, x ≠ 0 ∧ x - 1 ∈ Ideal.span {(d : 𝓞 K)} ∧
      ∀ τ : K →+* ℝ, (0 < τ (x : K) ↔ s τ) := by
  rcases isEmpty_or_nonempty (K →+* ℝ) with h | hτ
  · exact ⟨1, one_ne_zero, by simp, fun τ => (h.false τ).elim⟩
  let τ₀ := Classical.choice hτ
  obtain ⟨y, hy⟩ := lb_sign_approx K s
  have ha : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ y)
  obtain ⟨n, z, hne, hnz⟩ := ha.exists_nsmul_eq (𝓞 K)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hne
  have hdn : 1 ≤ (d : ℝ) * (n : ℝ) := by
    exact_mod_cast one_le_mul_of_one_le_of_one_le hd.le hn
  let x : 𝓞 K := 1 + (d : 𝓞 K) * z
  have hx (τ : K →+* ℝ) : τ (x : K) = 1 + (d : ℝ) * (n : ℝ) * τ y := by
    change τ (algebraMap (𝓞 K) K (1 + (d : 𝓞 K) * z)) = _
    simp only [map_add, map_one, map_mul, map_natCast, ← hnz, nsmul_eq_mul, mul_assoc]
  have hsign (τ : K →+* ℝ) : (s τ → 0 < τ (x : K)) ∧ (¬ s τ → τ (x : K) < 0) := by
    rw [hx]
    constructor
    · intro hs
      exact add_pos zero_lt_one
        (mul_pos (zero_lt_one.trans_le hdn) (zero_lt_one.trans ((hy τ).1 hs)))
    · intro hs
      have h := mul_lt_mul_of_pos_left ((hy τ).2 hs) (zero_lt_one.trans_le hdn)
      linarith
  refine ⟨x, ?_, ?_, fun τ => ⟨?_, (hsign τ).1⟩⟩
  · intro he
    have hz : τ₀ (x : K) = 0 := by rw [he, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero]
    by_cases hs : s τ₀
    · exact ((hsign τ₀).1 hs).ne' hz
    · exact ((hsign τ₀).2 hs).ne hz
  · unfold x
    rw [add_sub_cancel_left, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · intro h
    by_contra hs
    exact h.not_ge ((hsign τ).2 hs).le

section RamifiedSigns
open InfinitePlace
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

lemma lb_real (v : LBRam K L) : v.val.IsReal := by
  obtain ⟨w,hw⟩ := comap_surjective (k := K) (K := L) v.val
  have hr := v.property
  change w.comap (algebraMap K L) = v.val at hw
  rw [← hw,isUnramifiedIn_comap,not_isUnramified_iff] at hr
  rw [← hw]
  exact hr.2

def lbReal (v : LBRam K L) : K →+* ℝ := embedding_of_isReal (lb_real K L v)

lemma lb_place (v : LBRam K L) : InfinitePlace.mk (Complex.ofRealHom.comp (lbReal K L v)) = v.val := by
  have he : Complex.ofRealHom.comp (lbReal K L v) = v.val.embedding :=
    RingHom.ext fun x => embedding_of_isReal_apply (lb_real K L v) x
  rw [he,mk_embedding]

lemma lb_real_inj : Function.Injective (lbReal K L) := by
  intro v w h
  apply Subtype.ext
  rw [← lb_place K L v,← lb_place K L w,h]

lemma lb_no_lift (v : LBRam K L) (τ : L →+* ℝ) :
    lbReal K L v ≠ τ.comp (algebraMap K L) := by
  intro h
  have hr : (InfinitePlace.mk (Complex.ofRealHom.comp τ)).IsReal := by
    rw [isReal_mk_iff,ComplexEmbedding.isReal_iff]
    ext x
    simp [ComplexEmbedding.conjugate_coe_eq]
  apply v.property
  rw [← lb_place K L v,h]
  change (InfinitePlace.mk ((Complex.ofRealHom.comp τ).comp (algebraMap K L))).IsUnramifiedIn L
  rw [← comap_mk,isUnramifiedIn_comap,isUnramified_iff]
  exact Or.inl hr

def lbSigns : Kˣ →* (LBRam K L → SignTypeˣ) :=
  MonoidHom.pi fun v =>
    (Units.map (signHom (α := ℝ)).toMonoidHom).comp (Units.map (lbReal K L v).toMonoidHom)

lemma lb_sign_one (x : Kˣ) (v : LBRam K L) :
    lbSigns K L x v = 1 ↔ 0 < lbReal K L v x := by
  rw [← Units.val_inj]
  exact sign_eq_one_iff

lemma lb_sign_card : Nat.card (LBRam K L → SignTypeˣ) = 2 ^ Nat.card (LBRam K L) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun, Nat.card_eq_fintype_card]
  have he : Fintype.card (SignTypeˣ) = 2 := by decide
  rw [he]

lemma lb_sign_ext : ∀ a b : SignTypeˣ, (a = 1 ↔ b = 1) → a = b := by decide

end RamifiedSigns

section Extension
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

def lbExt : Kˣ →* Lˣ := Units.map (algebraMap K L).toMonoidHom

lemma lb_ext_inj : Function.Injective (lbExt K L) :=
  Units.map_injective (show Function.Injective (algebraMap K L).toMonoidHom from
    (algebraMap K L).injective)

lemma lb_ext_fixed (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) (R : Subgroup Lˣ) :
    (R.comap (lbExt K L)).map (lbExt K L) = R ⊓ (lbD (L ≃ₐ[K] L) Lˣ s).ker := by
  rw [Subgroup.map_comap_eq,inf_comm (lbExt K L).range]
  congr 1
  ext x
  rw [lbD_mem]
  constructor
  · rintro ⟨a,rfl⟩
    exact Units.ext (s.commutes (a : K))
  · intro hx
    have hfix (g : L ≃ₐ[K] L) : g (x : L) = x :=
      congrArg Units.val (lb_fixed _ _ s hs x ((lbD_mem _ _ _ _).mpr hx) g)
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed (x : L)).mpr hfix)
    have h0 : a ≠ 0 := fun he => (Units.ne_zero x) (ha.symm.trans (by rw [he,map_zero]))
    exact ⟨Units.mk0 a h0,Units.ext ha⟩

lemma lb_ext_mem (R : Subgroup Lˣ) (d : ℕ)
    (hc : lbContains L (Ideal.span {(d : 𝓞 L)}) R)
    (x : Kˣ) (a : 𝓞 K) (ha : (a : K) = x) (hx : a - 1 ∈ Ideal.span {(d : 𝓞 K)})
    (hp : ∀ τ : L →+* ℝ, 0 < τ (algebraMap K L x)) :
    lbExt K L x ∈ R := by
  refine hc _ (algebraMap (𝓞 K) (𝓞 L) a) ?_ ?_ hp
  · change algebraMap K L (a : K) = algebraMap K L (x : K)
    rw [ha]
  · rw [← map_one (algebraMap (𝓞 K) (𝓞 L)),← map_sub]
    have h := Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) hx
    rwa [Ideal.map_span,Set.image_singleton,map_natCast] at h

end Extension

section Positive
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

def lbZ (R : Subgroup Lˣ) : Subgroup Lˣ :=
  ((lbSigns K L).ker ⊓ R.comap (lbExt K L)).map (lbExt K L)

lemma lb_z_le (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) (R : Subgroup Lˣ) :
    lbZ K L R ≤ R ⊓ (lbD (L ≃ₐ[K] L) Lˣ s).ker := by
  rw [← lb_ext_fixed K L s hs R]
  exact Subgroup.map_mono inf_le_right

lemma lb_z_mem (R : Subgroup Lˣ) (x : Kˣ) (hx : lbExt K L x ∈ R)
    (h : ∀ τ : K →+* ℝ, 0 < τ x) : lbExt K L x ∈ lbZ K L R := by
  refine ⟨x,⟨?_,hx⟩,rfl⟩
  exact funext fun v => (lb_sign_one K L x v).mpr (h _)

lemma lb_z_index (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g)
    (R : Subgroup Lˣ) (d : ℕ) (hd : 1 < d)
    (hc : lbContains L (Ideal.span {(d : 𝓞 L)}) R) :
    (lbZ K L R).relIndex (R ⊓ (lbD (L ≃ₐ[K] L) Lˣ s).ker) = 2 ^ Nat.card (LBRam K L) := by
  have he : (R.comap (lbExt K L)).map (lbSigns K L) = ⊤ := by
    apply top_unique
    intro t _
    let p (τ : K →+* ℝ) := ∀ v : LBRam K L, lbReal K L v = τ → t v = 1
    obtain ⟨a,ha,hx,hp⟩ := lb_approx K d hd p
    let x := Units.mk0 (a : K) (RingOfIntegers.coe_eq_zero_iff.not.mpr ha)
    refine ⟨x,lb_ext_mem K L R d hc x a rfl hx ?_,?_⟩
    · intro τ
      apply (hp (τ.comp (algebraMap K L))).mpr
      exact fun v he' => (lb_no_lift K L v τ he').elim
    · funext v
      apply lb_sign_ext
      rw [lb_sign_one]
      apply (hp _).trans
      exact ⟨fun h => h v rfl,fun h w hw => (congrArg t (lb_real_inj K L hw)).trans h⟩
  rw [← lb_ext_fixed K L s hs R,lbZ,Subgroup.relIndex_map_map_of_injective _ _ (lb_ext_inj K L),
    Subgroup.inf_relIndex_right,Subgroup.relIndex_ker,he,Nat.card_congr Subgroup.topEquiv.toEquiv,
    lb_sign_card]

lemma lb_z_norm (s : L ≃ₐ[K] L) (R : Subgroup Lˣ)
    (hR : ∀ (g : L ≃ₐ[K] L), ∀ x ∈ R, g • x ∈ R)
    (hpos : ∀ x ∈ R, ∀ τ : L →+* ℝ, 0 < τ x) :
    R.map (lbN (L ≃ₐ[K] L) Lˣ) ≤ lbZ K L R := by
  rintro _ ⟨x,hx,rfl⟩
  let a := Units.map (Algebra.norm K (S := L)) x
  have he : lbExt K L a = lbN (L ≃ₐ[K] L) Lˣ x := by
    apply Units.ext
    change _ = (Units.coeHom L) (lbN (L ≃ₐ[K] L) Lˣ x)
    rw [lbN_apply,map_prod]
    exact Algebra.norm_eq_prod_automorphisms K (x : L)
  rw [← he]
  apply lb_z_mem
  · rw [he]
    exact ((lb_stable _ _ s R hR).1 (show lbN _ _ x ∈ R.map (lbN (L ≃ₐ[K] L) Lˣ) from
      ⟨x,hx,rfl⟩)).1
  · exact ub_field_norm_pos (x : L) x.ne_zero (hpos x hx)

end Positive

/-! ## An integral lattice with a free permutation action -/

private lemma lb_clear_rat {ι : Type} [Fintype ι] (r : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, ∃ z : ℤ, (m : ℚ) * r i = z := by
  refine ⟨∏ i, (r i).den, Finset.prod_pos (fun i _ => (r i).den_pos), ?_⟩
  intro i
  let t := ∏ j ∈ Finset.univ.erase i, (r j).den
  refine ⟨(t : ℤ) * (r i).num, ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.cast_mul, mul_assoc,
    Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

private lemma lb_clear_basis {L ι : Type} [Field L] [NumberField L] [Fintype ι]
    (b : Module.Basis ι ℚ L) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : 𝓞 L, ∀ i, ∃ z : ℤ, b.repr ((m : L) * x) i = z := by
  let r := fun p : ι × Module.Free.ChooseBasisIndex ℤ (𝓞 L) =>
    b.coord p.1 (NumberField.integralBasis L p.2)
  obtain ⟨m, hm, hr⟩ := lb_clear_rat r
  refine ⟨m, hm, ?_⟩
  intro x i
  have hclear (y : L) (hy : y ∈ Submodule.span ℤ (Set.range (NumberField.integralBasis L))) :
      ∃ z : ℤ, (m : ℚ) * b.coord i y = z := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hr (i, j)
    | zero => exact ⟨0, by rw [map_zero, mul_zero, Int.cast_zero]⟩
    | add y y' _ _ ih ih' =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨c, hc⟩ := ih'
      exact ⟨a + c, by rw [map_add, mul_add, ha, hc, Int.cast_add]⟩
    | smul a y _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨a * c, by rw [map_zsmul, zsmul_eq_mul, mul_left_comm, hc, Int.cast_mul]⟩
  obtain ⟨z, hz⟩ := hclear x ((NumberField.mem_span_integralBasis L).mpr ⟨x, rfl⟩)
  refine ⟨z, ?_⟩
  change b.coord i ((m : L) * (x : L)) = (z : ℚ)
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, hz]

lemma lb_normal_basis (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ (b : Module.Basis (L ≃ₐ[ℚ] L) ℚ L) (m : ℕ), 0 < m ∧
      (∀ g i : L ≃ₐ[ℚ] L, g (b i) = b (g * i)) ∧
      (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ x : 𝓞 L, ∀ i, ∃ z : ℤ, b.repr ((m : L) * x) i = z := by
  let B := IsGalois.normalBasis ℚ L
  have he (i : L ≃ₐ[ℚ] L) : B i = i (B 1) := IsGalois.normalBasis_apply i
  have hx : IsAlgebraic ℤ (B 1) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr (.of_finite ℚ (B 1))
  obtain ⟨n, a, hn, ha⟩ := hx.exists_nsmul_eq (𝓞 L)
  have hu : ∀ _i : L ≃ₐ[ℚ] L, IsUnit (n : ℚ) :=
    fun _ => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  let b := B.isUnitSMul (w := fun _ => (n : ℚ)) hu
  have hb (i : L ≃ₐ[ℚ] L) : b i = i (algebraMap (𝓞 L) L a) := by
    unfold b
    rw [Module.Basis.isUnitSMul_apply, Nat.cast_smul_eq_nsmul, he i, ← map_nsmul, ha]
  obtain ⟨m, hm, hcoord⟩ := lb_clear_basis b
  refine ⟨b, m, hm, ?_, ?_, hcoord⟩
  · intro g i
    rw [hb i, hb (g * i), AlgEquiv.mul_apply]
  · intro i
    rw [hb i]
    exact RingOfIntegers.isIntegral_coe (i • a)

lemma lb_label {G S : Type} [Group G] [Group S] (e : G →* S) (h : Function.Injective e) :
    ∃ f : S → G, ∀ g i, f (e g * i) = g * f i := by
  let q := Quotient.mk (QuotientGroup.rightRel e.range)
  have hq (i : S) : ∃ g : G, e g = i * (q i).out⁻¹ := by
    apply MonoidHom.mem_range.mp
    exact QuotientGroup.rightRel_apply.mp
      (Quotient.mk_out (s := QuotientGroup.rightRel e.range) i)
  choose f hf using hq
  refine ⟨f, fun g i => h ?_⟩
  have hi : q i = q (e g * i) := by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [mul_inv_cancel_right]
    exact MonoidHom.mem_range.mpr ⟨g, rfl⟩
  rw [hf, map_mul, hf, ← hi, mul_assoc]

section Grid
variable {L I : Type} [Field L] [NumberField L] [Fintype I]
  (b : Module.Basis I ℚ L) (c : ℕ)

def lbGrid : AddSubgroup L where
  carrier := {x | ∀ i, ∃ z : ℤ, b.coord i x = c * (z : ℚ)}
  zero_mem' i := ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨u,hu⟩ := hx i
    obtain ⟨v,hv⟩ := hy i
    exact ⟨u+v,by rw [map_add,hu,hv,Int.cast_add,mul_add]⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨u,hu⟩ := hx i
    exact ⟨-u,by rw [map_neg,hu,Int.cast_neg,mul_neg]⟩

lemma lb_grid_int (h : ∀ i, IsIntegral ℤ (b i)) {x : L} (hx : x ∈ lbGrid b c) :
    ∃ y : 𝓞 L, x = c * (y : L) := by
  choose z hz using (show ∀ i, ∃ z : ℤ, b.coord i x = c * (z : ℚ) from hx)
  let y : L := ∑ i, z i • b i
  have hy : IsIntegral ℤ y := by
    apply IsIntegral.sum
    intro i _
    rw [zsmul_eq_mul]
    exact (isIntegral_intCast _).mul (h i)
  refine ⟨⟨y,hy⟩,?_⟩
  change x = (c : L) * y
  unfold y
  rw [Finset.mul_sum]
  refine (b.sum_repr x).symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  change b.coord i x • b i = _
  rw [hz, mul_smul, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul, nsmul_eq_mul]

lemma lb_grid_floor (m : ℕ) (hm : ∀ x : 𝓞 L, ∀ i, ∃ z : ℤ, b.repr ((m : L) * x) i = z)
    (y : 𝓞 L) : (c : L) * m * (y : L) ∈ lbGrid b c := by
  intro i
  obtain ⟨z,hz⟩ := hm y i
  refine ⟨z,?_⟩
  rw [mul_assoc,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  exact congrArg ((c : ℚ) * ·) hz

def lbPatch (x : I → L) := ∑ i, b.coord i (x i) • b i

lemma lb_patch_coord (x : I → L) (i : I) : b.coord i (lbPatch b x) = b.coord i (x i) := by
  simp [lbPatch, map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

lemma lb_patch_mem (x : I → L) (hx : ∀ i, x i ∈ lbGrid b c) : lbPatch b x ∈ lbGrid b c := by
  intro i
  rw [lb_patch_coord]
  exact hx i i

lemma lb_grid_ext (x y : L) (h : ∀ i, b.coord i x = b.coord i y) : x = y := by
  apply b.repr.injective
  exact Finsupp.ext h

end Grid

section GridAction
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def lbGal (K L : Type) [Field K] [Field L] [NumberField L] [Algebra K L] :
    (L ≃ₐ[K] L) →* (L ≃ₐ[ℚ] L) where
  toFun g := g.toRingEquiv.toRatAlgEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

lemma lb_gal_inj : Function.Injective (lbGal K L) := by
  intro g h e
  exact AlgEquiv.ext fun x => DFunLike.congr_fun e x

variable (b : Module.Basis (L ≃ₐ[ℚ] L) ℚ L)
    (hb : ∀ g i : L ≃ₐ[ℚ] L, g (b i) = b (g*i))
include hb

lemma lb_grid_action (g i : L ≃ₐ[ℚ] L) (x : L) : b.coord (g*i) (g x) = b.coord i x := by
  have he : (b.coord (g*i)).comp g.toLinearMap = b.coord i := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hb,
      Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,mul_right_inj]
  exact DFunLike.congr_fun he x

lemma lb_grid_stable (c : ℕ) (g : L ≃ₐ[K] L) (x : L) (hx : x ∈ lbGrid b c) :
    g x ∈ lbGrid b c := by
  intro i
  obtain ⟨j,hj⟩ := (Equiv.mulLeft (lbGal K L g)).surjective i
  change lbGal K L g * j = i at hj
  rw [← hj]
  change ∃ z : ℤ, b.coord (lbGal K L g * j) (lbGal K L g x) = c * (z : ℚ)
  rw [lb_grid_action b hb]
  exact hx j

end GridAction

lemma lb_grid_lift {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (b : Module.Basis (L ≃ₐ[ℚ] L) ℚ L)
    (hb : ∀ g i : L ≃ₐ[ℚ] L, g (b i) = b (g*i))
    (c n : ℕ) (d : (L ≃ₐ[K] L) → L)
    (hd : ∀ g, d g ∈ lbGrid b c)
    (hc : ∀ g h, ∃ t ∈ lbGrid b c, d g + g (d h) - d (g*h) = (n : L) * t) :
    ∃ w ∈ lbGrid b c, ∀ g, ∃ t ∈ lbGrid b c, d g + g w - w = (n : L) * t := by
  choose t ht he using hc
  let e := lbGal K L
  obtain ⟨f,hf⟩ := lb_label e lb_gal_inj
  let w := lbPatch b fun i => d (f i)
  refine ⟨w,lb_patch_mem b c _ (fun i => hd _), ?_⟩
  intro g
  let r := fun i => t g (f ((e g)⁻¹ * i))
  refine ⟨lbPatch b r,lb_patch_mem b c _ (fun i => ht _ _), lb_grid_ext b _ _ ?_⟩
  intro i
  obtain ⟨j,hj⟩ := (Equiv.mulLeft (e g)).surjective i
  change e g * j = i at hj
  rw [← hj]
  have hg (x : L) : b.coord (e g * j) (g x) = b.coord j x := lb_grid_action b hb (e g) j x
  have hi := congrArg (b.coord (e g * j)) (he g (f j))
  rw [map_sub,map_add,hg,← nsmul_eq_mul,map_nsmul] at hi
  unfold w
  rw [map_sub,map_add,hg,lb_patch_coord,lb_patch_coord,hf,← nsmul_eq_mul,map_nsmul,
    lb_patch_coord,show r (e g * j) = t g (f j) by simp [r]]
  exact hi

/-! ## Scaling the lattice and choosing the modulus -/

/-- An integral permutation lattice scaled to make products divisible by the extension degree. -/
structure LBData (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] where
  A : AddSubgroup L
  c : ℕ
  hc : 1 < c
  hd : (NumberField.discr L).natAbs ∣ c
  upper : ∀ x ∈ A, ∃ y : 𝓞 L, x = c * (y : L)
  lower : ∀ y : 𝓞 L, (c : L) ^ 2 * (y : L) ∈ A
  stable : ∀ (g : L ≃ₐ[K] L) x, x ∈ A → g x ∈ A
  prod : ∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, x*y = (Nat.card (L ≃ₐ[K] L) : L) * z
  lift : ∀ d : (L ≃ₐ[K] L) → L, (∀ g, d g ∈ A) →
    (∀ g h, ∃ t ∈ A, d g + g (d h) - d (g*h) = (Nat.card (L ≃ₐ[K] L) : L) * t) →
    ∃ w ∈ A, ∀ g, ∃ t ∈ A, d g + g w - w = (Nat.card (L ≃ₐ[K] L) : L) * t

set_option maxHeartbeats 1200000 in
lemma lb_lattice (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois ℚ L] : Nonempty (LBData K L) := by
  obtain ⟨b,m,hm,hact,hint,hfloor⟩ := lb_normal_basis L
  let n := Nat.card (L ≃ₐ[K] L)
  let k := (NumberField.discr L).natAbs
  let c := m*n*k*2
  have hn : 0 < n := Nat.card_pos
  have hk : 0 < k := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L))
  have h1 : 1 < c := by
    have : 0 < m*n*k := by positivity
    unfold c
    omega
  have hd : k ∣ c := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨lbGrid b c,c,h1,hd,fun _ => lb_grid_int b c hint,?_,
    lb_grid_stable b hact c,?_,lb_grid_lift b hact c n⟩
  · intro y
    have he : (c : L) ^ 2 * (y : L) =
        (c : L) * m * (((n*k*2 : ℕ) : 𝓞 L) * y : 𝓞 L) := by
      unfold c
      simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,Nat.cast_mul,Nat.cast_ofNat,map_ofNat]
      ring
    rw [he]
    exact lb_grid_floor b c m hfloor _
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := lb_grid_int b c hint hx
    obtain ⟨v,rfl⟩ := lb_grid_int b c hint hy
    refine ⟨_,lb_grid_floor b c m hfloor (((k*2 : ℕ) : 𝓞 L)*u*v),?_⟩
    change _ = (n : L) * _
    unfold c
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,Nat.cast_mul,Nat.cast_ofNat,map_ofNat]
    ring

abbrev LBF (L : Type) [Field L] [NumberField L] (d : ℕ) : Ideal (𝓞 L) :=
  Ideal.span {(d : 𝓞 L)}

lemma lb_mod_ne (L : Type) [Field L] [NumberField L] (d : ℕ) (hd : 1 < d) :
    LBF L d ≠ ⊥ ∧ LBF L d ≠ ⊤ := by
  constructor
  · rw [LBF,Ne,Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (by omega)
  · intro he
    have hn : d ∣ (LBF L d).absNorm := by
      rw [LBF,Ideal.absNorm_span_natCast]
      exact dvd_pow_self d (Module.finrank_pos (R := ℤ) (M := 𝓞 L)).ne'
    rw [he,Ideal.absNorm_top] at hn
    exact hd.ne (Nat.eq_one_of_dvd_one hn).symm

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

abbrev level := D.c ^ 2

lemma level_gt : 1 < D.level := one_lt_pow₀ D.hc (by decide)

lemma mul_mem {x y : L} (hx : x ∈ D.A) (hy : y ∈ D.A) : x*y ∈ D.A := by
  obtain ⟨z,hz,he⟩ := D.prod x hx y hy
  rw [he,← nsmul_eq_mul]
  exact D.A.nsmul_mem hz _

def M : Submonoid L where
  carrier := {x | x - 1 ∈ D.A}
  one_mem' := by change (1 : L) - 1 ∈ D.A; rw [sub_self]; exact D.A.zero_mem
  mul_mem' := by
    intro x y hx hy
    change x*y-1 ∈ D.A
    rw [show x*y-1 = (x-1)*(y-1)+(x-1)+(y-1) by ring]
    exact D.A.add_mem (D.A.add_mem (D.mul_mem hx hy) hx) hy

lemma scale {x y : L} (hx : x ∈ D.M) (hy : y ∈ D.A) : x*y ∈ D.A := by
  rw [show x*y = (x-1)*y+y by ring]
  exact D.A.add_mem (D.mul_mem hx hy) hy

lemma diff {x y : L} (hx : x ∈ D.M) (hy : y ∈ D.M) : x-y ∈ D.A := by
  rw [show x-y = (x-1)-(y-1) by ring]
  exact D.A.sub_mem hx hy

lemma actM (g : L ≃ₐ[K] L) (x : L) (hx : x ∈ D.M) : g x ∈ D.M := by
  change g x - 1 ∈ D.A
  rw [← map_one g,← map_sub]
  exact D.stable g _ hx

lemma integralM (x : L) (hx : x ∈ D.M) :
    ∃ y : 𝓞 L, x = (y : L) ∧ IsCoprime (Ideal.span {y}) (LBF L D.level) := by
  obtain ⟨z,hz⟩ := D.upper (x - 1) hx
  refine ⟨1 + z * (D.c : 𝓞 L),?_,?_⟩
  · rw [RingOfIntegers.coe_eq_algebraMap,map_add,map_mul,map_one,map_natCast]
    exact (sub_eq_iff_eq_add'.mp hz).trans (by rw [mul_comm])
  · rw [LBF,Ideal.isCoprime_span_singleton_iff,level,Nat.cast_pow]
    exact (isCoprime_one_left.add_mul_right_left z).pow_right

lemma nonzero (x : L) (hx : x ∈ D.M) : x ≠ 0 := by
  obtain ⟨y,rfl,hy⟩ := D.integralM x hx
  intro he
  rw [RingOfIntegers.coe_eq_zero_iff] at he
  rw [he,Ideal.span_singleton_eq_bot.mpr rfl,← Ideal.zero_eq_bot] at hy
  exact (lb_mod_ne L D.level D.level_gt).2 (Ideal.isUnit_iff.mp (isCoprime_zero_left.mp hy))

end LBData

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

def R : Subgroup Lˣ where
  carrier := {x | (∀ τ : L →+* ℝ, 0 < τ x) ∧ ∃ a ∈ D.M, a * (x : L) ∈ D.M}
  one_mem' := ⟨by simp,1,D.M.one_mem,by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,a,ha,hax⟩ ⟨hy,b,hb,hby⟩
    constructor
    · intro τ
      rw [Units.val_mul,map_mul]
      exact mul_pos (hx τ) (hy τ)
    · refine ⟨a*b,D.M.mul_mem ha hb,?_⟩
      rw [Units.val_mul,mul_mul_mul_comm]
      exact D.M.mul_mem hax hby
  inv_mem' := by
    rintro x ⟨hx,a,ha,hax⟩
    constructor
    · intro τ
      rw [Units.val_inv_eq_inv_val,map_inv₀]
      exact inv_pos.mpr (hx τ)
    · refine ⟨a * (x : L),hax,?_⟩
      rwa [mul_assoc,Units.mul_inv,mul_one]

lemma actR (g : L ≃ₐ[K] L) : ∀ x ∈ D.R, g • x ∈ D.R := by
  rintro x ⟨hp,a,ha,hx⟩
  refine ⟨fun τ => hp (τ.comp (g : L →+* L)),g a,D.actM g a ha,?_⟩
  change g a * g (x : L) ∈ D.M
  rw [← map_mul]
  exact D.actM g _ hx

lemma memR (x : Lˣ) (hx : (x : L) ∈ D.M) (hp : ∀ τ : L →+* ℝ, 0 < τ x) : x ∈ D.R :=
  ⟨hp,1,D.M.one_mem,by rwa [one_mul]⟩

lemma contains : lbContains L (LBF L D.level) D.R := by
  intro x a ha hx hp
  refine D.memR x ?_ hp
  rw [LBF,Ideal.mem_span_singleton] at hx
  obtain ⟨b,hb⟩ := hx
  change (x : L)-1 ∈ D.A
  rw [← ha,RingOfIntegers.coe_eq_algebraMap,← map_one (algebraMap (𝓞 L) L),
    ← map_sub,hb,map_mul,map_natCast,level,Nat.cast_pow]
  exact D.lower b

end LBData

/-! ## Solving the multiplicative cocycle inside the ray subgroup -/

private lemma lb_den_prod {ι L : Type} [Fintype ι] [Field L] (M : Submonoid L)
    (f : ι → L) (hf : ∀ i, f i ∈ M) (i : ι) (x : L) (hx : f i * x ∈ M) :
    (∏ j, f j) * x ∈ M := by
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i), mul_assoc]
  exact M.mul_mem (M.prod_mem fun j _ => hf j) hx

lemma lb_den (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (M : Submonoid L)
    (hM : ∀ (g : L ≃ₐ[K] L), ∀ x ∈ M, g x ∈ M) (h0 : ∀ x ∈ M, x ≠ 0)
    (u : (L ≃ₐ[K] L) → Lˣ) (hu : ∀ g, ∃ v ∈ M, v * (u g : L) ∈ M) :
    ∃ a ∈ M, (∀ g : L ≃ₐ[K] L, g a = a) ∧ (∀ τ : L →+* ℝ, 0 < τ a) ∧
      ∀ g, a * (u g : L) ∈ M := by
  choose v hv using hu
  let b := ∏ g, v g
  have hb : b ∈ M := M.prod_mem fun g _ => (hv g).1
  let c := ∏ σ : L ≃ₐ[K] L, σ b
  have hc : c ∈ M := M.prod_mem fun σ _ => hM σ b hb
  refine ⟨c ^ 2, M.pow_mem hc 2, ?_, ?_, ?_⟩
  · intro g
    have hgc : g c = c := by
      unfold c
      rw [map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    rw [map_pow, hgc]
  · intro τ
    rw [map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero τ).mpr (h0 c hc))
  · intro g
    rw [sq, mul_assoc]
    refine M.mul_mem hc ?_
    have hb' : b * (u g : L) ∈ M :=
      lb_den_prod M v (fun j => (hv j).1) g _ (hv g).2
    exact lb_den_prod M (fun σ : L ≃ₐ[K] L => σ b) (fun σ => hM σ b hb) 1 _ hb'

lemma lb_average (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (A : AddSubgroup L) (u : (L ≃ₐ[K] L) → Lˣ)
    (hu : ∀ g h, (u (g * h) : L) = (u g : L) * g (u h : L))
    (hp : ∀ g, ∀ τ : L →+* ℝ, 0 < τ (u g : L)) (y : L) (hy : y - 1 ∈ A)
    (hpos : ∀ τ : L →+* ℝ, 0 < τ y)
    (hc : ∀ g, ∃ b ∈ A, (u g : L) * g y - y = (Nat.card (L ≃ₐ[K] L) : L) * b) :
    ∃ z : L, z - 1 ∈ A ∧ (∀ τ : L →+* ℝ, 0 < τ z) ∧ ∀ g, (u g : L) * g z = z := by
  let n := Nat.card (L ≃ₐ[K] L)
  let t := fun g : L ≃ₐ[K] L => (u g : L) * g y
  have hn : 0 < n := Nat.card_pos
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  choose b hb he using hc
  have havg : (∑ g, t g) / (n : L) = y + ∑ g, b g := by
    apply (div_eq_iff hnL).mpr
    calc
      (∑ g, t g) = ∑ g, (y + (n : L) * b g) :=
        Finset.sum_congr rfl fun g _ => sub_eq_iff_eq_add'.mp (he g)
      _ = (y + ∑ g, b g) * (n : L) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          show Fintype.card (L ≃ₐ[K] L) = n from Fintype.card_eq_nat_card,
          nsmul_eq_mul, ← Finset.mul_sum, ← mul_add, mul_comm]
  refine ⟨(∑ g, t g) / (n : L), ?_, ?_, ?_⟩
  · rw [havg, add_sub_right_comm]
    exact A.add_mem hy (A.sum_mem fun g _ => hb g)
  · intro τ
    rw [map_div₀, map_natCast, map_sum]
    refine div_pos (Finset.sum_pos ?_ Finset.univ_nonempty) (Nat.cast_pos.mpr hn)
    intro g _
    change 0 < τ ((u g : L) * g y)
    rw [map_mul]
    exact mul_pos (hp g τ) (hpos (τ.comp (g : L →+* L)))
  · intro g
    rw [map_div₀, map_natCast, map_sum, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp (Equiv.mulLeft g) t)
    intro h _
    change (u g : L) * g ((u h : L) * h y) = (u (g * h) : L) * (g * h) y
    rw [hu, AlgEquiv.mul_apply, map_mul, mul_assoc]

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

lemma shift (x : L) : ∃ z ∈ D.A, (∀ g : L ≃ₐ[K] L, g z = z) ∧
    ∀ τ : L →+* ℝ, 0 < τ (x + z) := by
  obtain ⟨b,hb⟩ := (Set.finite_range fun τ : L →+* ℝ => -τ x).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt b
  refine ⟨(D.c : L)^2 * (n : L),?_,fun g => by simp,?_⟩
  · have h := D.lower (n : 𝓞 L)
    rwa [RingOfIntegers.coe_eq_algebraMap,map_natCast] at h
  · intro τ
    have ht : -τ x ≤ b := hb (Set.mem_range_self τ)
    have hc : 1 ≤ (D.c : ℝ)^2 := by exact_mod_cast D.level_gt.le
    have he : -τ x < (D.c : ℝ)^2 * (n : ℝ) :=
      (ht.trans_lt hn).trans_le (le_mul_of_one_le_left (by positivity) hc)
    rw [map_add,map_mul,map_pow,map_natCast,map_natCast]
    rw [add_comm]
    exact neg_lt_iff_pos_add.mp he

end LBData

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

/- First correct the additive cocycle modulo the degree. Multiplication by a
second common denominator keeps every term in the integral lattice. -/
set_option maxHeartbeats 1200000 in
lemma correct (u : (L ≃ₐ[K] L) → Lˣ)
    (hu : ∀ g h, (u (g*h) : L) = (u g : L) * g (u h : L))
    (a : L) (ha : a ∈ D.M) (hf : ∀ g : L ≃ₐ[K] L, g a = a)
    (hm : ∀ g, a * (u g : L) ∈ D.M) :
    ∃ b ∈ D.A, ∀ g, ∃ t ∈ D.A,
      a^2 * ((u g : L) - 1) + g b - b = (Nat.card (L ≃ₐ[K] L) : L) * t := by
  let d := fun g => a^2 * ((u g : L) - 1)
  have h (g) : a * ((u g : L) - 1) ∈ D.A := by
    rw [mul_sub,mul_one]
    exact D.diff (hm g) ha
  have hd (g) : d g ∈ D.A := by
    unfold d
    rw [sq,mul_assoc]
    exact D.scale ha (h g)
  refine D.lift d hd ?_
  intro g k
  obtain ⟨t,ht,he⟩ := D.prod _ (h g) _ (D.stable g _ (h k))
  refine ⟨-t,D.A.neg_mem ht,?_⟩
  rw [mul_neg,← he]
  unfold d
  rw [hu,map_mul,map_pow,hf,map_mul,hf,map_sub,map_one]
  ring

end LBData

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

set_option maxHeartbeats 1500000 in
lemma solve (u : (L ≃ₐ[K] L) → Lˣ) (hr : ∀ g, u g ∈ D.R)
    (hu : ∀ g h, (u (g*h) : L) = (u g : L) * g (u h : L)) :
    ∃ z ∈ D.M, (∀ τ : L →+* ℝ, 0 < τ z) ∧ ∀ g, (u g : L) * g z = z := by
  obtain ⟨a,ha,hf,hpos,hm⟩ := lb_den K L D.M D.actM D.nonzero u (fun g => (hr g).2)
  obtain ⟨b,hb,hc⟩ := D.correct u hu a ha hf hm
  obtain ⟨z,hz,hfix,hp⟩ := D.shift (a^2 + b)
  let y := a * (a^2 + b + z)
  have hy : y ∈ D.M := by
    apply D.M.mul_mem ha
    change a^2 + b + z - 1 ∈ D.A
    rw [show a^2 + b + z - 1 = (a^2-1)+b+z by ring]
    exact D.A.add_mem (D.A.add_mem (D.M.pow_mem ha 2) hb) hz
  have hy' (τ : L →+* ℝ) : 0 < τ y := by
    unfold y
    rw [map_mul]
    exact mul_pos (hpos τ) (hp τ)
  refine lb_average K L D.A u hu (fun g => (hr g).1) y hy hy' ?_
  intro g
  obtain ⟨t,ht,he⟩ := hc g
  obtain ⟨v,hv,hev⟩ := D.prod _ (D.diff (hm g) ha) _ (D.stable g _ (D.A.add_mem hb hz))
  refine ⟨a*t + v,D.A.add_mem (D.scale ha ht) hv,?_⟩
  rw [mul_add,mul_left_comm _ a t,← he,← hev]
  unfold y
  simp only [map_mul,map_add,map_pow,hf,hfix]
  ring

end LBData

lemma lb_cyclic_cocycle (G X : Type) [Group G] [Fintype G] [CommGroup X]
    [MulDistribMulAction G X] (s : G) (hs : ∀ g, ∃ j : ℕ, s ^ j = g)
    (R : Subgroup X) (hR : ∀ g : G, ∀ x ∈ R, g • x ∈ R)
    (x : X) (hx : x ∈ R) (hn : lbN G X x = 1) :
    ∃ u : G → X, (∀ g, u g ∈ R) ∧ (∀ g h, u (g*h) = u g * g • u h) ∧ u s = x := by
  let f (k : ℕ) := ∏ i ∈ Finset.range k, (s ^ i) • x
  have hadd (a b : ℕ) : f (a + b) = f a * (s ^ a) • f b := by
    simp only [f, Finset.prod_range_add, Finset.smul_prod', pow_add, mul_smul]
  -- A full period contains every element of G exactly once.
  have hcycle : f (orderOf s) = 1 := by
    refine Eq.trans ?_ hn
    rw [lbN_apply]
    unfold f
    refine Finset.prod_bij (fun i _ => s ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro i hi j hj hij
      exact pow_injOn_Iio_orderOf (x := s) (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    · intro g _
      obtain ⟨i, rfl⟩ := hs g
      exact ⟨i % orderOf s, Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos s)),
        pow_mod_orderOf s i⟩
  have hper : Function.Periodic f (orderOf s) := by
    intro k
    rw [hadd, hcycle, MulDistribMulAction.smul_one, mul_one]
  have hmod (k : ℕ) : f (k % orderOf s) = f k := by
    have hk : f (k % orderOf s + (k / orderOf s) * orderOf s) = f (k % orderOf s) :=
      hper.nat_mul (k / orderOf s) (k % orderOf s)
    rw [Nat.mul_comm, Nat.mod_add_div] at hk
    exact hk.symm
  let u (g : G) := f (hs g).choose
  have hu (n : ℕ) : u (s ^ n) = f n := by
    unfold u
    rw [← hmod (hs (s ^ n)).choose, pow_inj_mod.mp (hs (s ^ n)).choose_spec, hmod]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro g
    unfold u f
    exact R.prod_mem (fun i _ => hR (s ^ i) x hx)
  · intro g h
    obtain ⟨i, rfl⟩ := hs g
    obtain ⟨j, rfl⟩ := hs h
    rw [← pow_add, hu (i + j), hu i, hu j, hadd]
  · simpa only [pow_one, f, Finset.prod_range_one, pow_zero, one_smul] using hu 1

lemma lb_hilbert {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L) (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    D.R.map (lbD (L ≃ₐ[K] L) Lˣ s) = D.R ⊓ (lbN (L ≃ₐ[K] L) Lˣ).ker := by
  refine le_antisymm (lb_stable _ _ s _ D.actR).2 ?_
  intro x hx
  obtain ⟨u,hr,hu,he⟩ := lb_cyclic_cocycle _ Lˣ s hs D.R D.actR x⁻¹
    (D.R.inv_mem hx.1) ((lbN (L ≃ₐ[K] L) Lˣ).ker.inv_mem hx.2)
  obtain ⟨z,hz,hpos,hg⟩ := D.solve u hr fun g h => congrArg Units.val (hu g h)
  let y := Units.mk0 z (D.nonzero z hz)
  refine ⟨y,D.memR y hz hpos,?_⟩
  rw [lbD_apply,div_eq_iff_eq_mul]
  have h : x⁻¹ * (s • y) = y := by
    apply Units.ext
    rw [← he]
    exact hg s
  exact inv_mul_eq_iff_eq_mul.mp h

/-! ## Finiteness of the auxiliary ray classes -/

def rayM {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    Submonoid (Ideal (𝓞 K)) where
  carrier := {J | IsCoprime J f}
  one_mem' := isCoprime_one_left
  mul_mem' := by
    intro I J hI hJ
    exact IsCoprime.mul_left hI hJ

def rayP {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) (α : 𝓞 K) : Prop :=
  α ≠ 0 ∧ α - 1 ∈ f ∧ ∀ τ : K →+* ℝ, 0 < τ (α : K)

private lemma rayP_one {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    rayP f 1 := by
  refine ⟨one_ne_zero, by rw [sub_self]; exact f.zero_mem, ?_⟩
  intro τ
  change 0 < τ 1
  rw [map_one]
  exact zero_lt_one

private lemma rayP_mul {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}
    {α β : 𝓞 K} (hα : rayP f α) (hβ : rayP f β) : rayP f (α * β) := by
  refine ⟨mul_ne_zero hα.1 hβ.1, ?_, ?_⟩
  · rw [show α * β - 1 = α * (β - 1) + (α - 1) by ring]
    exact f.add_mem (f.mul_mem_left α hβ.2.1) hα.2.1
  · intro τ
    change 0 < τ ((α : K) * (β : K))
    rw [map_mul]
    exact mul_pos (hα.2.2 τ) (hβ.2.2 τ)

def rayC {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    Con (rayM f) where
  r I J := ∃ α β : 𝓞 K, rayP f α ∧ rayP f β ∧
    Ideal.span {α} * I.1 = Ideal.span {β} * J.1
  iseqv := by
    constructor
    · intro I
      exact ⟨1, 1, rayP_one f, rayP_one f, rfl⟩
    · rintro I J ⟨α, β, hα, hβ, h⟩
      exact ⟨β, α, hβ, hα, h.symm⟩
    · rintro I J L ⟨α, β, hα, hβ, h⟩ ⟨γ, δ, hγ, hδ, g⟩
      refine ⟨γ * α, β * δ, rayP_mul hγ hα, rayP_mul hβ hδ, ?_⟩
      rw [← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_mul_span_singleton, mul_assoc, h, mul_left_comm, g, mul_assoc]
  mul' := by
    rintro I J U V ⟨α, β, hα, hβ, h⟩ ⟨γ, δ, hγ, hδ, g⟩
    refine ⟨α * γ, β * δ, rayP_mul hα hγ, rayP_mul hβ hδ, ?_⟩
    change Ideal.span {α * γ} * (I.1 * U.1) = Ideal.span {β * δ} * (J.1 * V.1)
    rw [← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton, mul_mul_mul_comm, h, g, mul_mul_mul_comm]

-- Translation by an ideal class is injective by cancellation of the common
-- nonzero ideal. Finiteness then puts the identity in the image.
lemma ray_group {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}
    (hf : f ≠ ⊤) [Finite (rayC f).Quotient] :
    ∀ x : (rayC f).Quotient, IsUnit x := by
  intro x
  refine Con.induction_on x ?_
  intro I
  have hI : I.1 ≠ 0 := by
    intro hz
    have hc : IsCoprime I.1 f := I.2
    apply hf
    simpa only [hz, Ideal.zero_eq_bot, bot_sup_eq] using hc.sup_eq
  have hinj : Function.Injective (fun y : (rayC f).Quotient => (I : (rayC f).Quotient) * y) := by
    intro y z
    refine Con.induction_on₂ y z ?_
    intro J L he
    change ((I * J : rayM f) : (rayC f).Quotient) =
      ((I * L : rayM f) : (rayC f).Quotient) at he
    obtain ⟨α, β, hα, hβ, h⟩ := (rayC f).eq.mp he
    apply (rayC f).eq.mpr
    refine ⟨α, β, hα, hβ, ?_⟩
    change Ideal.span {α} * (I.1 * J.1) = Ideal.span {β} * (I.1 * L.1) at h
    rw [mul_left_comm, mul_left_comm (Ideal.span {β})] at h
    exact mul_left_cancel₀ hI h
  exact isUnit_iff_exists_inv.mpr (Finite.surjective_of_injective hinj 1)

section RayFinite
variable {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}

private lemma ray_nn (hf : f ≠ ⊤) (I : rayM f) : I.1 ≠ 0 := by
  intro h
  have hi : IsCoprime I.1 f := I.2
  apply hf
  simpa only [h, Ideal.zero_eq_bot, bot_sup_eq] using hi.sup_eq

private def ray_c (hf : f ≠ ⊤) : rayM f →* ClassGroup (𝓞 K) :=
  ClassGroup.mk0.comp ({
    toFun := fun I => ⟨I.1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf I)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl } : rayM f →* (Ideal (𝓞 K))⁰)

private lemma ray_pair (hf : f ≠ ⊤) :
    ∃ B : ClassGroup (𝓞 K) → rayM f, ∀ I : rayM f,
      ∃ x : 𝓞 K, x ≠ 0 ∧ I.1 * (B (ray_c hf I)).1 = Ideal.span {x} := by
  let c := ray_c hf
  let B : ClassGroup (𝓞 K) → rayM f := fun t =>
    if h : ∃ J, t = (c J)⁻¹ then h.choose else 1
  refine ⟨B,fun I => ?_⟩
  have he : ∃ J, c I = (c J)⁻¹ := by
    let n := Nat.card (ClassGroup (𝓞 K))
    have hn : 0 < n := Nat.card_pos
    refine ⟨(I : rayM f) ^ (n-1), ?_⟩
    rw [map_pow,eq_inv_iff_mul_eq_one,← pow_succ',Nat.sub_add_cancel hn]
    exact pow_card_eq_one'
  have hval : c I = (c (B (c I)))⁻¹ := by
    dsimp only [B]
    rw [dif_pos he]
    exact he.choose_spec
  exact (ClassGroup.mk0_eq_mk0_inv_iff
    (I := ⟨I.1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf I)⟩)
    (J := ⟨(B (c I)).1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf _)⟩)).mp hval

private lemma ray_inv_res (hf : f ≠ ⊤) (x : 𝓞 K)
    (hc : IsCoprime (Ideal.span {x}) f) :
    ∃ z : 𝓞 K, z ≠ 0 ∧ Ideal.Quotient.mk f x * Ideal.Quotient.mk f z = 1 := by
  have h : (1 : 𝓞 K) ∈ Ideal.span {x} ⊔ f := by rw [hc.sup_eq];trivial
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hu
  have hz : Ideal.Quotient.mk f x * Ideal.Quotient.mk f z = 1 := by
    have hh := congrArg (Ideal.Quotient.mk f) he
    rwa [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hv,add_zero,map_one] at hh
  refine ⟨z,?_,hz⟩
  intro he'
  rw [he',map_zero,mul_zero] at hz
  exact hf (f.eq_top_iff_one.mpr (Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk f 1 = 0 by rw [map_one,← hz])))

private lemma ray_residues (hf : f ≠ ⊤) (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime (Ideal.span {x}) f)
    (hxy : Ideal.Quotient.mk f x = Ideal.Quotient.mk f y)
    (hsgn : ∀ τ : K →+* ℝ, 0 < τ (x : K) ↔ 0 < τ (y : K)) :
    ∃ t : 𝓞 K, rayP f (t*x) ∧ rayP f (t*y) := by
  obtain ⟨z,hz,hxz⟩ := ray_inv_res hf x hc
  let t := x*z^2
  have ht : t ≠ 0 := mul_ne_zero hx (pow_ne_zero 2 hz)
  have hres : Ideal.Quotient.mk f t * Ideal.Quotient.mk f x = 1 := by
    rw [show t = x*z^2 from rfl, map_mul,map_pow,
      show Ideal.Quotient.mk f x * Ideal.Quotient.mk f z ^ 2 * Ideal.Quotient.mk f x =
        (Ideal.Quotient.mk f x * Ideal.Quotient.mk f z)^2 by ring,hxz,one_pow]
  have hpos (v : 𝓞 K) (hv : v ≠ 0) (he : ∀ τ : K →+* ℝ, 0 < τ (x : K) ↔ 0 < τ (v : K)) :
      ∀ τ : K →+* ℝ, 0 < τ ((t * v : 𝓞 K) : K) := by
    intro τ
    have nz (w : 𝓞 K) (hw : w ≠ 0) : τ (w : K) ≠ 0 := by
      intro h
      exact hw (RingOfIntegers.ext (τ.injective (h.trans (map_zero τ).symm)))
    change 0 < τ (((x : K)*(z : K)^2)*(v : K))
    rw [map_mul,map_mul,map_pow,mul_right_comm]
    refine mul_pos ?_ (sq_pos_of_ne_zero (nz z hz))
    rcases lt_or_gt_of_ne (nz x hx) with h|h
    · exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne (le_of_not_gt
        (mt (he τ).mpr (not_lt.mpr h.le))) (nz v hv))
    · exact mul_pos h ((he τ).mp h)
  refine ⟨t,⟨mul_ne_zero ht hx,?_,hpos x hx (fun _ => Iff.rfl)⟩,
    mul_ne_zero ht hy,?_,hpos y hy hsgn⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,hres,map_one,sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,← hxy,hres,map_one,sub_self]

end RayFinite

section RayInj

variable {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}

private lemma ray_finite (hf0 : f ≠ ⊥) (hf : f ≠ ⊤) : Finite (rayC f).Quotient := by
  letI : Finite (𝓞 K ⧸ f) := (Ideal.absNorm_ne_zero_iff f).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hf0)
  obtain ⟨B,hB⟩ := ray_pair hf
  choose x hx he using hB
  let c := ray_c hf
  let tag : rayM f → ClassGroup (𝓞 K) × (𝓞 K ⧸ f) × ((K →+* ℝ) → Bool) :=
    fun I => (c I,Ideal.Quotient.mk f (x I),fun τ => decide (0 < τ (x I : K)))
  have heq (I J : rayM f) (h : tag I = tag J) :
      (I : (rayC f).Quotient) = (J : (rayC f).Quotient) := by
    obtain ⟨hc,hx',hs⟩ := show c I = c J ∧
        Ideal.Quotient.mk f (x I) = Ideal.Quotient.mk f (x J) ∧
        (fun τ : K →+* ℝ => decide (0 < τ (x I : K))) =
        (fun τ : K →+* ℝ => decide (0 < τ (x J : K))) from by
      simpa only [tag,Prod.mk.injEq] using h
    have hsign (τ : K →+* ℝ) : 0 < τ (x I : K) ↔ 0 < τ (x J : K) := by
      simpa only [decide_eq_decide] using congrFun hs τ
    have hm : IsCoprime (Ideal.span {x I}) f := by
      rw [← he I]
      exact (show IsCoprime I.1 f from I.2).mul_left (B (c I)).2
    obtain ⟨t,ht,ht'⟩ := ray_residues hf _ _ (hx I) (hx J) hm hx' hsign
    apply (rayC f).eq.mpr
    refine ⟨t*x J,t*x I,ht',ht,?_⟩
    change Ideal.span {t*x J} * I.1 = Ideal.span {t*x I} * J.1
    rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      ← he I,← he J]
    change Ideal.span {t} * (J.1 * (B (c J)).1) * I.1 =
      Ideal.span {t} * (I.1 * (B (c I)).1) * J.1
    rw [hc]
    ac_rfl
  choose rep hrep using (show ∀ z : (rayC f).Quotient,
      ∃ I : rayM f, (I : (rayC f).Quotient) = z from fun z =>
        Con.induction_on z (fun I => ⟨I,rfl⟩))
  apply Finite.of_injective (fun z => tag (rep z))
  intro y z h
  exact (hrep y).symm.trans ((heq (rep y) (rep z) h).trans (hrep z))

end RayInj

/-! ## Fractional ideals prime to the modulus -/

section FractionGroup
variable {S X Y : Type} [CommMonoid S] [CommGroup X] [CommGroup Y]

def lbFrac (f : S →* X) : Subgroup X where
  carrier := {x | ∃ i j, x = f i / f j}
  one_mem' := ⟨1,1,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
    exact ⟨i*k,j*l,by rw [map_mul,map_mul,div_mul_div_comm]⟩
  inv_mem' := by
    rintro _ ⟨i,j,rfl⟩
    exact ⟨j,i,inv_div _ _⟩

lemma lb_frac_mem (f : S →* X) (i : S) : f i ∈ lbFrac f :=
  ⟨i,1,by simp⟩

lemma lb_frac_finite (f : S →* X) (q : X →* Y) (c : Con S)
    [Finite c.Quotient] (h : ∀ i j : S, c i j → q (f i) = q (f j)) :
    Finite ((lbFrac f).map q) := by
  choose r hr using (show ∀ z : c.Quotient, ∃ i : S, (i : c.Quotient) = z from fun z =>
    Con.induction_on z (fun i => ⟨i,rfl⟩))
  let p : c.Quotient × c.Quotient → (lbFrac f).map q := fun z =>
    ⟨q (f (r z.1) / f (r z.2)),⟨_,⟨_,_,rfl⟩,rfl⟩⟩
  apply Finite.of_surjective p
  rintro ⟨_,_,⟨i,j,rfl⟩,rfl⟩
  refine ⟨(i,j),Subtype.ext ?_⟩
  change q (f (r i) / f (r j)) = q (f i / f j)
  rw [map_div,map_div,h _ _ (c.eq.mp (hr i)),h _ _ (c.eq.mp (hr j))]

lemma lb_frac_index (f : S →* X) (R : Subgroup X) (c : Con S) [Finite c.Quotient]
    (h : ∀ {Y : Type} [CommGroup Y], ∀ q : X →* Y, R ≤ q.ker →
      ∀ i j : S, c i j → q (f i) = q (f j)) :
    R.relIndex (lbFrac f) ≠ 0 := by
  let q := QuotientGroup.mk' R
  have hq : q.ker = R := QuotientGroup.ker_mk' _
  haveI := lb_frac_finite f q c (h q hq.ge)
  rw [← hq,Subgroup.relIndex_ker]
  exact Nat.card_pos.ne'

end FractionGroup

section IntegralIdeals
variable {L : Type} [Field L] [NumberField L] {f : Ideal (𝓞 L)}

def lbI (hf : f ≠ ⊤) : rayM f →* LBJ L :=
  (FractionalIdeal.mk0 L).comp ({
    toFun := fun I => ⟨I.1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf I)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl } : rayM f →* (Ideal (𝓞 L))⁰)

lemma lb_I_coe (hf : f ≠ ⊤) (I : rayM f) :
    ((lbI hf I : LBJ L) : FractionalIdeal (𝓞 L)⁰ L) = ↑I.1 := rfl

lemma lb_I_inj (hf : f ≠ ⊤) : Function.Injective (lbI hf) := by
  intro i j h
  exact Subtype.ext (FractionalIdeal.coeIdeal_injective (K := L) (congrArg Units.val h))

lemma lb_I_span (hf : f ≠ ⊤) (a : 𝓞 L) (hc : IsCoprime (Ideal.span {a}) f)
    (x : Lˣ) (hx : (a : L) = x) :
    lbI hf ⟨Ideal.span {a},hc⟩ = lbP L x := by
  apply Units.ext
  rw [lb_I_coe,lbP,coe_toPrincipalIdeal,← hx]
  exact FractionalIdeal.coeIdeal_span_singleton _

end IntegralIdeals

section Principal
variable {L : Type} [Field L] [NumberField L] {f : Ideal (𝓞 L)}

lemma lb_ray_eq {B : Type} [CommGroup B] (hf : f ≠ ⊤) (q : LBJ L →* B)
    (R : Subgroup Lˣ) (hc : lbContains L f R) (hq : R.map (lbP L) ≤ q.ker)
    (I J : rayM f) (he : rayC f I J) : q (lbI hf I) = q (lbI hf J) := by
  obtain ⟨a,b,ha,hb,h⟩ := he
  let u (x : 𝓞 L) (hx : rayP f x) :=
    Units.mk0 (x : L) (RingOfIntegers.coe_eq_zero_iff.not.mpr hx.1)
  have hp (x : 𝓞 L) (hx : rayP f x) : q (lbP L (u x hx)) = 1 :=
    hq ⟨u x hx,hc _ x rfl hx.2.1 hx.2.2,rfl⟩
  have heq (x : 𝓞 L) (hx : rayP f x) :
      (lbP L (u x hx) : FractionalIdeal (𝓞 L)⁰ L) = ↑(Ideal.span {x}) := by
    rw [lbP,coe_toPrincipalIdeal,FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have hmm : lbP L (u a ha) * lbI hf I = lbP L (u b hb) * lbI hf J := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,lb_I_coe,lb_I_coe,heq a ha,heq b hb,
      ← FractionalIdeal.coeIdeal_mul,← FractionalIdeal.coeIdeal_mul,h]
  have ht := congrArg q hmm
  rwa [map_mul,map_mul,hp a ha,hp b hb,one_mul,one_mul] at ht

set_option maxHeartbeats 1200000 in
lemma lb_ray_index (hf0 : f ≠ ⊥) (hf : f ≠ ⊤) (R : Subgroup Lˣ) (hc : lbContains L f R) :
    (R.map (lbP L)).relIndex (lbFrac (lbI hf)) ≠ 0 := by
  haveI : Finite (rayC f).Quotient := ray_finite hf0 hf
  exact lb_frac_index (lbI hf) _ (rayC f) fun q hq => lb_ray_eq hf q R hc hq

end Principal

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

abbrev proper (F : Type) [Field F] [NumberField F] : LBF F D.level ≠ ⊤ :=
  (lb_mod_ne F D.level D.level_gt).2

abbrev J := lbFrac (lbI (D.proper L))

lemma principalM (x : Lˣ) (hx : (x : L) ∈ D.M) : lbP L x ∈ D.J := by
  obtain ⟨y,hy,hc⟩ := D.integralM _ hx
  rw [← lb_I_span (D.proper L) y hc x hy.symm]
  exact lb_frac_mem _ _

lemma principalR : D.R.map (lbP L) ≤ D.J := by
  rintro _ ⟨x,⟨_,a,ha,hax⟩,rfl⟩
  let z := Units.mk0 a (D.nonzero a ha)
  have h : lbP L z * lbP L x ∈ D.J := by
    rw [← map_mul]
    exact D.principalM (z*x) hax
  exact (D.J.mul_mem_cancel_left (D.principalM z ha)).mp h

lemma ray_index : (D.R.map (lbP L)).relIndex D.J ≠ 0 :=
  lb_ray_index (lb_mod_ne L D.level D.level_gt).1 (D.proper L) D.R D.contains

end LBData

/-! ## Galois action on ideals -/

section FractionalMaps
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev lbIE (g : L ≃ₐ[K] L) : 𝓞 L ≃+* 𝓞 L :=
  RingOfIntegers.mapRingEquiv g.toRingEquiv

abbrev lbFE (g : L ≃ₐ[K] L) : FractionalIdeal (𝓞 L)⁰ L ≃+* FractionalIdeal (𝓞 L)⁰ L :=
  FractionalIdeal.ringEquivOfRingEquiv L L (lbIE g)

def lbJE (g : L ≃ₐ[K] L) : LBJ L ≃* LBJ L :=
  Units.mapEquiv (lbFE g).toMulEquiv

end FractionalMaps

local instance lbJAction {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : MulDistribMulAction (L ≃ₐ[K] L) (LBJ L) where
  smul g x := lbJE g x
  one_smul x := by
    apply Units.ext
    change FractionalIdeal.ringEquivOfRingEquiv L L (RingEquiv.refl (𝓞 L)) x = _
    rw [FractionalIdeal.ringEquivOfRingEquiv_refl]
    rfl
  mul_smul g h x := Units.ext
    (FractionalIdeal.ringEquivOfRingEquiv_trans_apply L L L (lbIE h) (lbIE g) x)
  smul_one g := map_one (lbJE g)
  smul_mul g x y := map_mul (lbJE g) x y

section FractionalAction
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

lemma lb_smul_J (g : L ≃ₐ[K] L) (x : LBJ L) :
    ((g • x : LBJ L) : FractionalIdeal (𝓞 L)⁰ L) = lbFE g x := rfl

lemma lb_IE_map (g : L ≃ₐ[K] L) (x : L) :
    IsFractionRing.ringEquivOfRingEquiv (K := L) (L := L) (lbIE g) x = g x := by
  have he : (IsFractionRing.ringEquivOfRingEquiv (K := L) (L := L) (lbIE g) : L →+* L) =
      (g : L →+* L) := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 L)
    intro a
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) (L := L) (lbIE g) a
  exact DFunLike.congr_fun he x

lemma lb_smul_P (g : L ≃ₐ[K] L) (x : Lˣ) : g • lbP L x = lbP L (g • x) := by
  apply Units.ext
  rw [lb_smul_J,lbP,coe_toPrincipalIdeal,coe_toPrincipalIdeal,lbFE,
    FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,lb_IE_map]
  rfl

end FractionalAction

open scoped Pointwise in
lemma lb_FE_ideal {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (g : L ≃ₐ[K] L) (I : Ideal (𝓞 L)) :
    lbFE g I = (↑(g • I) : FractionalIdeal (𝓞 L)⁰ L) := by
  haveI := RingHomInvPair.of_ringEquiv (lbIE g)
  haveI := RingHomInvPair.of_ringEquiv_symm (lbIE g)
  ext x
  rw [lbFE,FractionalIdeal.ringEquivOfRingEquiv_apply,FractionalIdeal.mem_coeIdeal]
  change x ∈ Submodule.map (IsFractionRing.semilinearEquivOfRingEquiv L L (lbIE g)).toLinearMap
    (↑(I : FractionalIdeal (𝓞 L)⁰ L)) ↔ ∃ a ∈ I.map (lbIE g), algebraMap (𝓞 L) L a = x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mp hy
    refine ⟨lbIE g a,Ideal.mem_map_of_mem _ ha,?_⟩
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) (L := L) (lbIE g) a).symm
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective (lbIE g) (lbIE g).surjective).mp hz
    refine ⟨algebraMap (𝓞 L) L a,FractionalIdeal.mem_coeIdeal_of_mem _ ha,?_⟩
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) (L := L) (lbIE g) a

section MovingIdeals
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

lemma lb_map_coprime {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (d : ℕ) (I : Ideal A) (h : IsCoprime I (Ideal.span {(d : A)})) :
    IsCoprime (I.map f) (Ideal.span {(d : B)}) := by
  have he := congrArg (Ideal.map f) h.sup_eq
  rw [Ideal.map_sup,Ideal.map_top,Ideal.map_span,Set.image_singleton,map_natCast] at he
  exact Ideal.isCoprime_iff_sup_eq.mpr he

abbrev lbRay (K : Type) [Field K] [NumberField K] (d : ℕ) := rayM (LBF K d)

variable {d : ℕ}
def lbMove (g : L ≃ₐ[K] L) (I : lbRay L d) : lbRay L d :=
  ⟨g • I.1,lb_map_coprime (lbIE g : 𝓞 L →+* 𝓞 L) d I.1 I.2⟩

lemma lb_move (hf : LBF L d ≠ ⊤) (g : L ≃ₐ[K] L) (I : lbRay L d) :
    g • lbI hf I = lbI hf (lbMove g I) := by
  apply Units.ext
  rw [lb_smul_J,lb_I_coe,lb_I_coe,lb_FE_ideal]
  rfl

lemma lb_actJ (hf : LBF L d ≠ ⊤) (g : L ≃ₐ[K] L) :
    ∀ x ∈ lbFrac (lbI hf), g • x ∈ lbFrac (lbI hf) := by
  rintro _ ⟨i,j,rfl⟩
  exact ⟨lbMove g i,lbMove g j,by rw [smul_div',lb_move,lb_move]⟩

def lbUp (L : Type) [Field L] [NumberField L] [Algebra K L] (d : ℕ) :
    lbRay K d →* lbRay L d where
  toFun I := ⟨I.1.map (algebraMap (𝓞 K) (𝓞 L)),
    lb_map_coprime (algebraMap (𝓞 K) (𝓞 L)) d I.1 I.2⟩
  map_one' := by
    apply Subtype.ext
    change Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 1 = 1
    simp only [Ideal.one_eq_top,Ideal.map_top]
  map_mul' I J := Subtype.ext (Ideal.map_mul (algebraMap (𝓞 K) (𝓞 L)) I.1 J.1)

lemma lb_up_fixed [IsGalois K L] (hf : LBF L d ≠ ⊤) (g : L ≃ₐ[K] L) (I : lbRay K d) :
    g • lbI hf (lbUp L d I) = lbI hf (lbUp L d I) := by
  rw [lb_move]
  apply congrArg (lbI hf)
  apply Subtype.ext
  have hh : (MulSemiringAction.toRingHom (L ≃ₐ[K] L) (𝓞 L) g).comp
      (algebraMap (𝓞 K) (𝓞 L)) = algebraMap (𝓞 K) (𝓞 L) :=
    RingHom.ext fun x => smul_algebraMap g x
  change g • I.1.map (algebraMap (𝓞 K) (𝓞 L)) = I.1.map (algebraMap (𝓞 K) (𝓞 L))
  rw [Ideal.pointwise_smul_def,Ideal.map_map,hh]

lemma lb_desc_coprime (I : Ideal (𝓞 K))
    (h : IsCoprime (I.map (algebraMap (𝓞 K) (𝓞 L))) (LBF L d)) :
    IsCoprime I (LBF K d) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply Ideal.map_injective_of_faithfullyFlat (B := 𝓞 L)
  rw [Ideal.map_sup,Ideal.map_top,LBF,Ideal.map_span,Set.image_singleton,map_natCast]
  exact h.sup_eq

end MovingIdeals

/-! ## Descent away from the discriminant -/

lemma lb_unramified (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (d : ℕ) (hd : (NumberField.discr L).natAbs ∣ d)
    (P : Ideal (𝓞 L)) (hp : P.IsMaximal) (hc : IsCoprime P (LBF L d)) :
    P.ramificationIdx (𝓞 K) = 1 := by
  letI : P.IsMaximal := hp
  obtain ⟨p, _, _, hm, hprime, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hpd : ¬ (p : ℤ) ∣ NumberField.discr L := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    intro h
    obtain ⟨a, ha⟩ := dvd_trans h hd
    have hle : LBF L d ≤ P := by
      rw [LBF, Ideal.span_singleton_le_iff_mem, ha, Nat.cast_mul]
      exact P.mul_mem_right _ hm
    exact hp.ne_top ((sup_eq_left.mpr hle).symm.trans hc.sup_eq)
  have hz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hprime)
  letI : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hz).mp hpd P hp.isPrime
      (by simpa only [Int.cast_natCast] using hm)
  letI : Algebra.IsUnramifiedAt (𝓞 K) P :=
    Algebra.IsUnramifiedAt.of_restrictScalars ℤ P
  exact Ideal.ramificationIdx_eq_one P (𝓞 K)

open scoped Pointwise in
private lemma lb_le_map_prime (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsMaximal] (hp : p ≠ 0)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] (he : P.ramificationIdx (𝓞 K) = 1)
    (I : Ideal (𝓞 L)) (hIP : I ≤ P) (hs : ∀ g : L ≃ₐ[K] L, g • I = I) :
    I ≤ p.map (algebraMap (𝓞 K) (𝓞 L)) := by
  let s := (p.primesOver (𝓞 L)).toFinset
  have hq (Q : Ideal (𝓞 L)) (hQ : Q ∈ s) :
      Q.IsMaximal ∧ I ≤ Q ∧ Q.ramificationIdx (𝓞 K) = 1 := by
    have h : Q ∈ p.primesOver (𝓞 L) := Set.mem_toFinset.mp hQ
    haveI : Q.IsPrime := h.1
    haveI : Q.LiesOver p := h.2
    refine ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, ?_, ?_⟩
    · obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P Q (L ≃ₐ[K] L)
      have hle : g • I ≤ g • P := Ideal.pointwise_smul_le_pointwise_smul_iff.mpr hIP
      rwa [hs g, hg] at hle
    · exact (Ideal.ramificationIdx_eq_of_isGaloisGroup p P Q (L ≃ₐ[K] L)).symm.trans he
  have hpow : (∏ Q ∈ s, Q ^ Q.ramificationIdx (𝓞 K)) = ∏ Q ∈ s, Q := by
    refine Finset.prod_congr rfl fun Q hQ => ?_
    rw [(hq Q hQ).2.2, pow_one]
  rw [Ideal.map_algebraMap_eq_finsetProd_pow hp, hpow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun Q : Ideal (𝓞 L) => Q)]
  · exact le_iInf fun Q => le_iInf fun hQ => (hq Q hQ).2.1
  · intro Q hQ R hR hne
    haveI : Q.IsMaximal := (hq Q hQ).1
    haveI : R.IsMaximal := (hq R hR).1
    exact Ideal.isCoprime_of_isMaximal hne

open scoped Pointwise in
lemma lb_integral_descent (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (d : ℕ) (hd : 1 < d)
    (hu : ∀ P : Ideal (𝓞 L), P.IsMaximal → IsCoprime P (LBF L d) →
      P.ramificationIdx (𝓞 K) = 1)
    (I : Ideal (𝓞 L)) (hi : IsCoprime I (LBF L d))
    (hs : ∀ g : L ≃ₐ[K] L, g • I = I) :
    ∃ J : Ideal (𝓞 K), J.map (algebraMap (𝓞 K) (𝓞 L)) = I := by
  revert hi hs
  induction I using IsNoetherian.induction with | hgt I ih =>
  change Ideal (𝓞 L) at I
  intro hi hs
  by_cases htop : I = ⊤
  · exact ⟨⊤, (Ideal.map_top _).trans htop.symm⟩
  have hi0 : I ≠ 0 := by
    intro h
    apply (lb_mod_ne L d hd).2
    simpa only [h, Ideal.zero_eq_bot, bot_sup_eq] using hi.sup_eq
  obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal I htop
  have hP0 : P ≠ ⊥ := fun h => hi0 (le_bot_iff.mp (hIP.trans h.le))
  let p := P.under (𝓞 K)
  have hp0 : p ≠ 0 := Ideal.under_ne_bot (𝓞 K) hP0
  have he := hu P hP (hi.of_isCoprime_of_dvd_left (Ideal.dvd_iff_le.mpr hIP))
  let T := p.map (algebraMap (𝓞 K) (𝓞 L))
  have hIT : I ≤ T := lb_le_map_prime K L p hp0 P he I hIP hs
  have hTP : T ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hT0 : T ≠ 0 := Ideal.map_ne_bot_of_ne_bot hp0
  have hfix (g : L ≃ₐ[K] L) : g • T = T := by
    have hh : (MulSemiringAction.toRingHom (L ≃ₐ[K] L) (𝓞 L) g).comp
        (algebraMap (𝓞 K) (𝓞 L)) = algebraMap (𝓞 K) (𝓞 L) :=
      RingHom.ext fun x => smul_algebraMap g x
    dsimp only [T]
    rw [Ideal.pointwise_smul_def, Ideal.map_map, hh]
  obtain ⟨J, hj⟩ := Ideal.dvd_iff_le.mpr hIT
  have hj0 : J ≠ 0 := fun h => hi0 (hj.trans (by rw [h, mul_zero]))
  have hIJ : I < J := by
    refine lt_of_le_of_ne (hj.le.trans Ideal.mul_le_right) fun h => ?_
    have ht : T = 1 := mul_right_cancel₀ hj0 (hj.symm.trans (h.trans (one_mul J).symm))
    rw [ht, Ideal.one_eq_top] at hTP
    exact hP.ne_top (top_le_iff.mp hTP)
  have hjc : IsCoprime J (LBF L d) := by
    rw [hj] at hi
    exact hi.of_mul_left_right
  have hjs (g : L ≃ₐ[K] L) : g • J = J := by
    apply mul_left_cancel₀ hT0
    have h := hs g
    rwa [hj, smul_mul', hfix g] at h
  obtain ⟨R, hR⟩ := ih J hIJ hjc hjs
  exact ⟨p * R, by rw [Ideal.map_mul, hR, hj]⟩

lemma lb_fixed_fraction {S W X G : Type} [CommMonoid S] [CommMonoid W] [CommGroup X]
    [Group G] [Fintype G] [MulDistribMulAction G X] (s : G)
    (f : S →* X) (e : W →* X)
    (ht : ∀ (g : G) i, ∃ j, g • f i = f j)
    (hf : ∀ i, s • f i = f i → ∃ j, f i = e j)
    (x : X) (hx : x ∈ lbFrac f) (hs : s • x = x) : x ∈ lbFrac e := by
  obtain ⟨i,j,hij⟩ := hx
  choose t h using (fun g : G => ht g j)
  let b := ∏ g, t g
  let a := i * ∏ g ∈ Finset.univ.erase (1 : G), t g
  have he : x*f b = f a := by
    have hi : f (t 1) = f j := (h 1).symm.trans (one_smul G _)
    unfold a b
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : G)),map_mul,map_mul,hi,
      ← mul_assoc,hij,div_mul_cancel]
  have hb : s • f b = f b := by
    have hb' : f b = lbN G X (f j) := by
      unfold b
      rw [map_prod,lbN_apply]
      exact Finset.prod_congr rfl fun g _ => (h g).symm
    rw [hb',lb_invariant]
  have ha : s • f a = f a := by rw [← he,smul_mul',hs,hb]
  obtain ⟨i',hi'⟩ := hf a ha
  obtain ⟨j',hj'⟩ := hf b hb
  exact ⟨i',j',by rw [← hi',← hj',← he,mul_div_cancel_right]⟩

namespace LBData
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

def base : lbRay K D.level →* LBJ L := (lbI (D.proper L)).comp (lbUp L D.level)

lemma desc (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g)
    (I : lbRay L D.level) (hi : s • lbI (D.proper L) I = lbI (D.proper L) I) :
    ∃ J, lbI (D.proper L) I = D.base J := by
  have hf (g : L ≃ₐ[K] L) : g • I.1 = I.1 := by
    have he := lb_fixed _ _ s hs _ ((lbD_mem _ _ s _).mpr hi) g
    rw [lb_move] at he
    exact congrArg Subtype.val (lb_I_inj (D.proper L) he)
  have hd : (NumberField.discr L).natAbs ∣ D.level := dvd_trans D.hd (dvd_pow_self _ (by decide))
  obtain ⟨J,hJ⟩ := lb_integral_descent K L D.level D.level_gt
    (lb_unramified K L D.level hd) I.1 I.2 hf
  have hj : IsCoprime J (LBF K D.level) := lb_desc_coprime (L := L) J (by rw [hJ]; exact I.2)
  refine ⟨⟨J,hj⟩,?_⟩
  exact congrArg (lbI (D.proper L)) (Subtype.ext hJ.symm)

lemma base_image (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    D.J ⊓ (lbD (L ≃ₐ[K] L) (LBJ L) s).ker = lbFrac D.base := by
  apply le_antisymm
  · intro x hx
    refine lb_fixed_fraction s (lbI (D.proper L)) D.base
      (fun g i => ⟨lbMove g i,lb_move _ _ _⟩) (D.desc s hs) x hx.1 ((lbD_mem _ _ _ _).mp hx.2)
  · rintro _ ⟨i,j,rfl⟩
    refine ⟨⟨lbUp L _ i,lbUp L _ j,rfl⟩,(lbD_mem _ _ _ _).mpr ?_⟩
    simp only [base,MonoidHom.comp_apply,smul_div',lb_up_fixed]

end LBData

/-! ## The finite quotient and its integral representatives -/

lemma lb_frac_quot {S X : Type} [CommMonoid S] [CommGroup X] (f : S →* X)
    (T : Subgroup X) (h : T.relIndex (lbFrac f) ≠ 0) :
    ∃ (B : Type) (_ : CommGroup B) (_ : Finite B) (q : S →* B),
      Function.Surjective q ∧ (∀ i, f i ∈ T → q i = 1) ∧ Nat.card B = T.relIndex (lbFrac f) := by
  let A := lbFrac f
  let N := T.subgroupOf A
  let B := A ⧸ N
  haveI : Finite B := Subgroup.index_ne_zero_iff_finite.mp (show N.index ≠ 0 from h)
  let j : S →* A := f.codRestrict A (lb_frac_mem f)
  let p := QuotientGroup.mk' N
  let q : S →* B := p.comp j
  refine ⟨B,inferInstance,inferInstance,q,?_,?_,rfl⟩
  · intro z
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨i,k,he⟩ := x.property
    have ht : x = j i / j k := Subtype.ext he
    have hk : q k ^ (Nat.card B - 1) = (q k)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,Nat.sub_add_cancel Nat.card_pos,pow_card_eq_one']
    refine ⟨i*k^(Nat.card B-1),?_⟩
    rw [map_mul,map_pow,hk,← hx,ht,map_div,div_eq_mul_inv]
    rfl
  · intro i hi
    exact (QuotientGroup.eq_one_iff (j i)).mpr hi

abbrev RP (K : Type) [Field K] [NumberField K] := {P : Ideal (𝓞 K) // P.IsMaximal}
abbrev rn {K : Type} [Field K] [NumberField K] (P : RP K) := Ideal.absNorm P.1

lemma ray_norm_ge {K : Type} [Field K] [NumberField K] (P : RP K) : 2 ≤ rn P := by
  haveI : P.1.IsMaximal := P.2
  obtain ⟨p,n,hn,_,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  change 2 ≤ Ideal.absNorm P.1
  rw [he]
  exact hp.two_le.trans (Nat.le_self_pow hn.ne' p)

lemma ray_pos {K : Type} [Field K] [NumberField K] (P : RP K) : 0 < rn P :=
  Nat.lt_of_lt_of_le (by decide) (ray_norm_ge P)

lemma ub_degree {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (Q : RP K) (R : RP F) (h : Q.1 = R.1.under (𝓞 K))
    (ha : ∀ x : 𝓞 F, x - x ^ rn Q ∈ R.1) : rn R = rn Q := by
  letI : R.1.IsMaximal := R.2
  letI : R.1.LiesOver Q.1 := ⟨h⟩
  let D := 𝓞 F ⧸ R.1
  letI : Field D := Ideal.Quotient.field R.1
  have ht : ∀ y : D, y ^ rn Q = y := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx := Ideal.Quotient.eq.mpr (ha x)
    rw [map_pow] at hx
    exact hx.symm
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Dˣ)
  have hg' : g ^ rn Q = g := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ht _)
  have hv : g^(rn Q - 1) = 1 := by
    apply mul_right_cancel (b := g)
    rw [← pow_succ,Nat.sub_add_cancel (ray_pos Q),hg',one_mul]
  have hd := orderOf_dvd_of_pow_eq_one hv
  rw [hg,Nat.card_units] at hd
  have ht' := Nat.le_of_dvd (Nat.sub_pos_of_lt (ray_norm_ge Q)) hd
  change rn R - 1 ≤ rn Q - 1 at ht'
  have he : rn Q ^ R.1.inertiaDeg (𝓞 K) = rn R := Ideal.absNorm_pow_inertiaDeg _ _
  have hl := Nat.le_self_pow (R.1.inertiaDeg_pos (𝓞 K)).ne' (rn Q)
  have := ray_norm_ge Q
  omega

lemma ub_norm_one {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (R : RP F) (Q : RP K) (h : Q.1 = R.1.under (𝓞 K))
    (hn : rn R = rn Q) : Ideal.relNorm (𝓞 K) R.1 = Q.1 := by
  letI : Q.1.IsMaximal := Q.2
  letI : R.1.IsMaximal := R.2
  letI : R.1.LiesOver Q.1 := ⟨h⟩
  have hh : rn Q ^ R.1.inertiaDeg (𝓞 K) = rn R := Ideal.absNorm_pow_inertiaDeg _ _
  rw [hn] at hh
  have he : R.1.inertiaDeg (𝓞 K) = 1 :=
    Nat.pow_right_injective (ray_norm_ge Q) (hh.trans (pow_one (rn Q)).symm)
  rw [Ideal.relNorm_eq_pow_of_isMaximal R.1 Q.1,he,pow_one]

private lemma lb_intprod (K L G : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Group G] [Fintype G]
    [MulSemiringAction G L] [IsGaloisGroup G K L] (x : 𝓞 L) :
    algebraMap (𝓞 K) (𝓞 L) (Algebra.intNorm (𝓞 K) (𝓞 L) x) =
      ∏ g : G, g • x := by
  letI : IsGalois K L := IsGaloisGroup.isGalois G K L
  apply RingOfIntegers.coe_injective (K := L)
  rw [map_prod]
  change algebraMap K L (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 L) x)) =
    ∏ g : G, g • (algebraMap (𝓞 L) L x)
  rw [Algebra.algebraMap_intNorm (L := L), Algebra.norm_eq_prod_automorphisms]
  symm
  apply Fintype.prod_equiv (IsGaloisGroup.mulEquivAlgEquiv G K L).toEquiv
  intro g
  rfl

open scoped Pointwise in
private lemma lb_prod_aux (K L G : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Group G] [Fintype G]
    [MulSemiringAction G L] [IsGaloisGroup G K L]
    (I : Ideal (𝓞 L)) (hi : I ≠ ⊥) :
    (Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 L)) =
      ∏ g : G, g • I := by
  let X := (Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 L))
  let Y := ∏ g : G, g • I
  have hxy : X ≤ Y := by
    dsimp only [X, Y]
    rw [Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, lb_intprod K L G]
    exact Ideal.prod_mem_prod fun g _ => Ideal.smul_mem_pointwise_smul g x I hx
  have hn : Ideal.relNorm (𝓞 K) X = Ideal.relNorm (𝓞 K) Y := by
    dsimp only [X, Y]
    rw [Ideal.relNorm_algebraMap, map_prod]
    simp only [Ideal.relNorm_smul, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGaloisGroup.card_eq_finrank' G (𝓞 K) (𝓞 L)]
  have hny : Ideal.relNorm (𝓞 K) Y ≠ 0 := by
    rw [← hn, Ideal.zero_eq_bot, Ne, Ideal.relNorm_eq_bot_iff]
    exact Ideal.map_ne_bot_of_ne_bot (fun h => hi (Ideal.relNorm_eq_bot_iff.mp h))
  obtain ⟨Z, hz⟩ := Ideal.dvd_iff_le.mpr hxy
  have hnz : Ideal.relNorm (𝓞 K) Z = 1 := by
    apply mul_left_cancel₀ hny
    rw [mul_one, ← map_mul, ← hz, hn]
  have hz1 : Z = 1 := by
    rw [Ideal.one_eq_top, Ideal.eq_top_iff_one]
    have h := Ideal.relNorm_le_comap (𝓞 K) Z
    rw [hnz, Ideal.one_eq_top, top_le_iff] at h
    have h1 := (Ideal.eq_top_iff_one _).mp h
    rwa [Ideal.mem_comap, map_one] at h1
  exact hz.trans (by rw [hz1, mul_one])

namespace LBData
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

lemma prime_norm (Q : lbRay K D.level) (P : Ideal (𝓞 L)) (hp : P.IsMaximal)
    (he : P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q.1)
    (hx : ∀ x : 𝓞 L, x - x ^ Ideal.absNorm Q.1 ∈ P) :
    D.base Q ∈ D.J.map (lbN (L ≃ₐ[K] L) (LBJ L)) := by
  letI : P.IsMaximal := hp
  have hq : Q.1.IsMaximal := by rw [← he]; exact Ideal.IsMaximal.under (𝓞 K) P
  let q : RP K := ⟨Q.1,hq⟩
  let p : RP L := ⟨P,hp⟩
  have he' : q.1 = p.1.under (𝓞 K) := he.symm
  have hnorm : Ideal.relNorm (𝓞 K) P = Q.1 :=
    ub_norm_one p q he' (ub_degree q p he' hx)
  have hle : (lbUp L D.level Q).1 ≤ P :=
    Ideal.map_le_iff_le_comap.mpr he.symm.le
  have hc : IsCoprime P (LBF L D.level) :=
    (show IsCoprime (lbUp L D.level Q).1 _ from (lbUp L D.level Q).2).of_isCoprime_of_dvd_left
      (Ideal.dvd_iff_le.mpr hle)
  let R : lbRay L D.level := ⟨P,hc⟩
  refine ⟨lbI (D.proper L) R,lb_frac_mem _ _,?_⟩
  rw [lbN_apply]
  simp_rw [lb_move]
  rw [← map_prod]
  apply congrArg (lbI (D.proper L))
  apply Subtype.ext
  rw [Submonoid.coe_finsetProd]
  change ∏ g : L ≃ₐ[K] L, g • P = Q.1.map (algebraMap (𝓞 K) (𝓞 L))
  rw [← lb_prod_aux K L (L ≃ₐ[K] L) P (ray_nn (D.proper L) R),hnorm]

end LBData

/-! ## The lower bound and the prescribed kernel -/

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

lemma principalZ (a : 𝓞 K) (ha : a ≠ 0) (hc : a - 1 ∈ LBF K D.level)
    (hp : ∀ τ : K →+* ℝ, 0 < τ (a : K)) (hi : IsCoprime (Ideal.span {a}) (LBF K D.level)) :
    D.base ⟨Ideal.span {a},hi⟩ ∈ (lbZ K L D.R).map (lbP L) := by
  let x := Units.mk0 (a : K) (RingOfIntegers.coe_eq_zero_iff.not.mpr ha)
  have hx : lbExt K L x ∈ D.R :=
    lb_ext_mem K L D.R D.level D.contains x a rfl hc (fun τ => hp (τ.comp (algebraMap K L)))
  refine ⟨lbExt K L x,lb_z_mem K L D.R x hx hp,?_⟩
  apply Units.ext
  rw [lbP,coe_toPrincipalIdeal,base,MonoidHom.comp_apply,lb_I_coe]
  change _ = ((Ideal.span {a}).map (algebraMap (𝓞 K) (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)
  rw [Ideal.map_span,Set.image_singleton,FractionalIdeal.coeIdeal_span_singleton]
  rfl

def T := (lbZ K L D.R).map (lbP L) ⊔ D.J.map (lbN (L ≃ₐ[K] L) (LBJ L))

end LBData

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

set_option maxHeartbeats 1600000 in
lemma index (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    D.T.relIndex (lbFrac D.base) ≠ 0 ∧
    Nat.card (L ≃ₐ[K] L) ≤ D.T.relIndex (lbFrac D.base) := by
  rw [← D.base_image s hs]
  obtain ⟨hn,hd⟩ := lb_operators s (lbP L) lb_smul_P
  have hj := lb_stable _ _ s D.J (lb_actJ (D.proper L))
  have hu := lb_rel_ratio K L s hs D.R D.actR (LBF L D.level)
    (lb_mod_ne L D.level D.level_gt).1 D.contains
  have hz := lb_z_index K L s hs D.R D.level D.level_gt D.contains
  have hp := lb_z_norm K L s D.R D.actR (fun _ hx => hx.1)
  have h := lb_norm_index (lbP L) _ _ _ _ D.R (lbZ K L D.R) D.J hd hn
    (hj.2.trans inf_le_right) (hj.2.trans inf_le_left) hj.1 (lb_hilbert D s hs)
    (lb_z_le K L s hs D.R) hp D.principalR D.ray_index (Nat.card (L ≃ₐ[K] L)) Nat.card_pos
    hu.1 (by dsimp only; rw [hz]; exact hu.2.le)
  exact h.2

end LBData

lemma lb_total {S B : Type} [CommMonoid S] [CommGroup B] (M : Submonoid S) (q : M →* B)
    (hq : Function.Surjective q) :
    ∃ φ : S → B, φ 1 = 1 ∧ (∀ i j, i ∈ M → j ∈ M → φ (i*j) = φ i * φ j) ∧
      (∀ i (hi : i ∈ M), φ i = q ⟨i,hi⟩) ∧ (∀ i, i ∉ M → φ i = 1) ∧
      ∀ b, ∃ i ∈ M, φ i = b := by
  let φ : S → B := fun i => if h : i ∈ M then q ⟨i,h⟩ else 1
  have hv (i : S) (hi : i ∈ M) : φ i = q ⟨i,hi⟩ := dif_pos hi
  refine ⟨φ,(hv 1 M.one_mem).trans (map_one q),?_,hv,fun i h => dif_neg h,?_⟩
  · intro i j hi hj
    rw [hv i hi,hv j hj,hv _ (M.mul_mem hi hj)]
    exact map_mul q ⟨i,hi⟩ ⟨j,hj⟩
  · intro b
    obtain ⟨i,rfl⟩ := hq b
    exact ⟨i.1,i.2,hv _ i.2⟩

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

set_option maxHeartbeats 1800000 in
lemma realise (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    ∃ (B : Type) (_ : CommGroup B) (_ : Finite B) (φ : Ideal (𝓞 K) → B),
      let f := LBF K D.level
      (φ 1 = 1 ∧
      (∀ I J, IsCoprime I f → IsCoprime J f → φ (I*J) = φ I * φ J) ∧
      (∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (a : K)) →
        φ (Ideal.span {a}) = 1) ∧
      ∀ Q, IsCoprime Q f → (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
        P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
        ∀ x : 𝓞 L, x - x ^ Ideal.absNorm Q ∈ P) → φ Q = 1) ∧
      (∀ b : B, ∃ I, IsCoprime I f ∧ φ I = b) ∧ Nat.card (L ≃ₐ[K] L) ≤ Nat.card B := by
  obtain ⟨h0,hc⟩ := D.index s hs
  obtain ⟨B,instB,hfin,q,hq,hk,he⟩ := lb_frac_quot D.base D.T h0
  letI : CommGroup B := instB
  letI : Finite B := hfin
  let f := LBF K D.level
  obtain ⟨φ,ho,hm,hv,hout,hsur⟩ := lb_total (rayM f) q hq
  refine ⟨B,instB,hfin,φ,⟨ho,hm,?_,?_⟩,hsur,hc.trans_eq he.symm⟩
  · intro a ha h hp
    by_cases hi : IsCoprime (Ideal.span {a}) f
    · rw [hv _ hi]
      apply hk
      exact (show (lbZ K L D.R).map (lbP L) ≤ D.T from le_sup_left)
        (D.principalZ a ha h hp hi)
    · exact hout _ hi
  · rintro Q hQ ⟨P,hP,hp,hx⟩
    rw [hv Q hQ]
    apply hk
    exact (show D.J.map (lbN (L ≃ₐ[K] L) (LBJ L)) ≤ D.T from le_sup_right)
      (D.prime_norm ⟨Q,hQ⟩ P hP hp hx)

end LBData

set_option maxHeartbeats 1800000 in
theorem lb_done : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro L _ _ σ
  let C := Subgroup.zpowers σ
  let K := IntermediateField.fixedField C
  letI : IsGalois K L := IsGalois.of_fixed_field L C
  let e : C ≃* (L ≃ₐ[K] L) := IntermediateField.subgroupEquivAlgEquiv C
  let a : C := ⟨σ,Subgroup.mem_zpowers σ⟩
  have hs (g : L ≃ₐ[K] L) : ∃ j : ℕ, (e a)^j = g := by
    obtain ⟨u,rfl⟩ := e.surjective g
    obtain ⟨j,hj⟩ : ∃ j : ℕ, σ^j = u.1 := mem_powers_iff_mem_zpowers.mpr u.2
    exact ⟨j,(map_pow e a j).symm.trans (congrArg e (Subtype.ext hj))⟩
  obtain ⟨D⟩ := lb_lattice K L
  obtain ⟨B,instB,hfin,φ,hφ,hsur,hcard⟩ := D.realise (e a) hs
  obtain ⟨h0,ht⟩ := lb_mod_ne K D.level D.level_gt
  refine ⟨LBF K D.level,B,instB,hfin,φ,h0,ht,?_,hsur,(Nat.card_congr e.toEquiv).le.trans hcard⟩
  refine ⟨hφ.1,hφ.2.1,hφ.2.2.1,?_⟩
  rintro Q hQ ⟨P,hP,hp,hx⟩
  exact hφ.2.2.2 Q hQ ⟨P,hP,hp,fun x => by simpa only [one_smul] using hx x⟩

end

end CyclicLowerIndex

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  CyclicLowerIndex.lb_done
