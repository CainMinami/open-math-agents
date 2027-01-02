import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3
import Mathlib

-- Credit @eetswa7 (AI-assisted); extracted verified project helpers.

-- Extracted module Green68MaximalBandLevelCore; original source SHA256 07db108a293d6c020c4a877a95958ed5eb19b266c5754198021642cb6c8187a8
section
/-! Credit @eetswa7 (AI-assisted). A forced exact bottom-level family
from maximality of the actual good band. No cap geometry or extra
decomposition assumed. This does not prove covariance estimates on
that family; it supplies genuinely equal-size zero sections. -/
open scoped Classical
open Finset
namespace Green68MaximalBandLevel
variable {γ:Type*} [Fintype γ]

private noncomputable def band (D:γ→ℤ) (t:ℤ):Finset γ :=
  univ.filter fun h=>t ≤ D h∧D h < 2*t

private noncomputable def level (D:γ→ℤ) (t:ℤ):Finset γ :=
  univ.filter fun h=>D h=t

private noncomputable def good (D:γ→ℤ) (p n t:ℤ):Prop :=
  1 ≤ t∧t ≤ n∧p^3*n^2 ≤ 64*((band D t).card:ℤ)*t^2

theorem level_subset_band (D:γ→ℤ) (t:ℤ) (ht:0 < t):
    level D t⊆band D t:=by
  classical
  intro x hx
  have h: D x=t:=(mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

/-- Maximality forces many exact-level forms whenever there are no
attainable deficits strictly between t and t+e. -/
theorem maximal_bottom_count (D:γ→ℤ) (p n t e:ℤ)
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t)
    (he:0 < e) (htn:t+e ≤ n)
    (hgap:∀ x:γ,t ≤ D x→D x < t+e→D x=t):
    ((band D t).card:ℤ)*(2*e*t+e^2)<
       ((level D t).card:ℤ)*(t+e)^2:=by
  classical
  have ht0:0 < t:=by have :=ht.1; omega
  have hnot: ¬ good D p n (t+e):=by
    intro h
    have hh:=hmax _ h
    omega
  have hfail:64*((band D (t+e)).card:ℤ)*(t+e)^2 < p^3*n^2:=by
    by_contra! h
    exact hnot ⟨by omega,htn,h⟩
  have hsub:band D t\level D t⊆band D (t+e):=by
    intro x hx
    obtain ⟨hxB,hxE⟩:=mem_sdiff.mp hx
    have hB:(t ≤ D x∧D x < 2*t):=(mem_filter.mp hxB).2
    have hl:t+e ≤ D x:=by
      by_contra! h
      exact hxE (mem_filter.mpr ⟨mem_univ _,hgap x hB.1 h⟩)
    exact mem_filter.mpr ⟨mem_univ _,hl,by omega⟩
  have hncard:=card_le_card hsub
  rw [card_sdiff_of_subset (level_subset_band D t ht0)] at hncard
  have hEcard:=card_le_card (level_subset_band D t ht0)
  have hcard:((band D t).card:ℤ)-((level D t).card:ℤ) ≤ ((band D (t+e)).card:ℤ):=by
    have hc:(((band D t).card-(level D t).card:ℕ):ℤ) ≤ ((band D (t+e)).card:ℤ):=by exact_mod_cast hncard
    rwa [Nat.cast_sub hEcard] at hc
  have hm:=mul_le_mul_of_nonneg_right hcard (sq_nonneg (t+e))
  have hg:=ht.2.2
  nlinarith only [hm,hg,hfail]

/-- A maximal band contains its actual lower endpoint as an attained
deficit provided all deficits are bounded above by n. -/
theorem maximal_attainment (D:γ→ℤ) (p n t:ℤ) (hp:0 < p) (hn:0 < n)
    (hupper:∀x,D x ≤ n) (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t):
    ∃ x:γ,D x=t:=by
  classical
  by_cases htn:t=n
  · have hM:0 < (band D t).card:=by
      by_contra! h
      have he:(band D t).card=0:=by omega
      have hpos:0 < p^3*n^2:=by positivity
      have hg:=ht.2.2
      rw [he] at hg
      simp at hg
      omega
    obtain ⟨x,hx⟩:=card_pos.mp hM
    exact ⟨x,by have hb: t ≤ D x∧D x < 2*t:=(mem_filter.mp hx).2; have hu:=hupper x; omega⟩
  · have hstep:t+1 ≤ n:=by have :=ht.2.1; omega
    have hcount:=maximal_bottom_count D p n t 1 ht hmax (by norm_num) hstep
      (fun x h1 h2=>by omega)
    have hE:0 < (level D t).card:=by
      by_contra! h
      have he:(level D t).card=0:=by omega
      rw [he] at hcount
      push_cast at hcount
      have ht0:0 < t:=by have :=ht.1; omega
      have hh:0 ≤ ((band D t).card:ℤ)*(2*1*t+1^2):=by positivity
      nlinarith only [hcount,hh]
    obtain ⟨x,hx⟩:=card_pos.mp hE
    exact ⟨x,(mem_filter.mp hx).2⟩

/-- For an integer discrepancy in one residue class, the maximal
endpoint is in that residue class and the next admissible scale
either lies beyond n or has a precise gap of length p. -/
theorem maximal_residue_level (D:γ→ℤ) (m:γ→ℕ) (p n t:ℤ)
    (hp:0 < p) (hn:0 < n) (hD:∀ x,D x=n-p*(m x:ℤ))
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t):
    ∃ k:ℕ,t=n-p*(k:ℤ) ∧
      ((t=n ∧ level D t=band D t) ∨
       (t < n ∧ t+p ≤ n ∧
          ((band D t).card:ℤ)*(2*p*t+p^2)<
          ((level D t).card:ℤ)*(t+p)^2)):=by
  classical
  have hupper(x:γ):D x ≤ n:=by
    rw [hD]
    exact sub_le_self _ (mul_nonneg hp.le (by positivity))
  obtain ⟨x,hx⟩:=maximal_attainment D p n t hp hn hupper ht hmax
  have hk:t=n-p*(m x:ℤ):=hx.symm.trans (hD x)
  refine ⟨m x,hk,?_⟩
  by_cases htn:t=n
  · refine Or.inl ⟨htn,?_⟩
    apply le_antisymm (level_subset_band D t (by have :=ht.1; omega))
    intro y hy
    have hb:t ≤ D y∧D y < 2*t:=(mem_filter.mp hy).2
    have hu:=hupper y
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  · have htlt:t < n:=by have :=ht.2.1; omega
    have hm:0 < (m x:ℤ):=by
      by_contra! h
      have hh:(m x:ℤ)=0:=le_antisymm h (by positivity)
      simp [hh] at hk
      omega
    have hpstep:t+p ≤ n:=by
      have hm1:1 ≤ (m x:ℤ):=by omega
      have hprod:=mul_le_mul_of_nonneg_left hm1 hp.le
      nlinarith only [hk,hprod]
    have hgap (y:γ)(hy1:t ≤ D y)(hy2:D y < t+p):D y=t:=by
      have hy:=hD y
      by_contra hne
      have hmle:(m y:ℤ) ≤ (m x:ℤ):=by
        by_contra! h
        have hh:=mul_lt_mul_of_pos_left h hp
        nlinarith only [hk,hy,hy1,hh]
      have hmne:(m y:ℤ)≠(m x:ℤ):=by
        intro he
        apply hne
        rw [hy,he,←hk]
      have hm1:(m y:ℤ)+1 ≤ (m x:ℤ):=by omega
      have hh:=mul_le_mul_of_nonneg_left hm1 hp.le
      nlinarith only [hk,hy,hy2,hh]
    exact Or.inr ⟨htlt,hpstep,maximal_bottom_count D p n t p ht hmax hp hpstep hgap⟩

/-- For p ≥ 256 and t ≤ p²/256, the exact bottom level is automatically
large enough to supply the covariance-subfamily mass after dividing
out the p−1 scalar copies. -/
theorem maximal_bottom_share (D:γ→ℤ) (m:γ→ℕ) (p n t:ℤ)
    (hp:256 ≤ p) (hn:0 < n) (hD:∀ x,D x=n-p*(m x:ℤ))
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t)
    (htsmall:256*t ≤ p^2):
    128*((band D t).card:ℤ) ≤ p*((level D t).card:ℤ):=by
  classical
  let M:ℤ:=(band D t).card
  let E:ℤ:=(level D t).card
  have hM:0 ≤ M:=by dsimp [M]; positivity
  have hE:0 ≤ E:=by dsimp [E]; positivity
  have hp0:0 < p:=by omega
  have ht0:0 < t:=by have :=ht.1; omega
  obtain ⟨k,hk,hcases⟩:=maximal_residue_level D m p n t hp0 hn hD ht hmax
  rcases hcases with ⟨_,he⟩|⟨_,_,hcount⟩
  · change 128*M ≤ p*E
    have he':E=M:=by simp [E,M,he]
    rw [he']
    exact mul_le_mul_of_nonneg_right (by omega) hM
  · have hc:M*(2*p*t+p^2) < E*(t+p)^2:=hcount
    have hh:M*p*(t+p) ≤ M*(2*p*t+p^2):=by
      have hpM:0 ≤ M*p*t:=by positivity
      nlinarith only [hpM]
    have hfactor:0 < t+p:=by omega
    have h1:M*p ≤ E*(t+p):=by
      apply le_of_mul_le_mul_left _ hfactor
      have hw:=hh.trans hc.le
      nlinarith only [hw]
    have hpt:128*(t+p) ≤ p^2:=by
      have hp2:=mul_le_mul_of_nonneg_right hp hp0.le
      nlinarith only [hp2,htsmall]
    have h2:128*(M*p) ≤ 128*(E*(t+p)):=mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3:E*(128*(t+p)) ≤ E*p^2:=mul_le_mul_of_nonneg_left hpt hE
    have h4:p*(128*M) ≤ p*(p*E):=by nlinarith only [h2,h3]
    exact le_of_mul_le_mul_left h4 hp0

end Green68MaximalBandLevel
end

-- Extracted module Green68MaximalThinBand; original source SHA256 f57f5d5affd9816a6d2bee676b3f7706fe355fa8a4857507b5b3a609f1beb719
section
/-! Credit @eetswa7 (AI-assisted). A universally forced thin
near-bottom part of the maximal band, not a hypothetical
decomposition. It supplies the required projective mass for the
aggregate covariance bridge in every scale, rather than just t ≤ p²/256. -/
open scoped Classical
open Finset
namespace Green68MaximalThinBand
open Green68MaximalBandLevel
variable {γ:Type*} [Fintype γ]

private noncomputable def thin (D:γ→ℤ) (t e:ℤ):Finset γ :=
  (band D t).filter fun x=>D x < t+e

theorem thin_subset_band (D:γ→ℤ) (t e:ℤ):thin D t e⊆band D t:=
  filter_subset _ _

theorem maximal_thin_count (D:γ→ℤ) (p n t e:ℤ)
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t)
    (he:0 < e) (htn:t+e ≤ n):
    ((band D t).card:ℤ)*(2*e*t+e^2)<
       ((thin D t e).card:ℤ)*(t+e)^2:=by
  classical
  have ht0:0 < t:=by have :=ht.1; omega
  have hnot: ¬ good D p n (t+e):=by
    intro h
    have hh:=hmax _ h
    omega
  have hfail:64*((band D (t+e)).card:ℤ)*(t+e)^2 < p^3*n^2:=by
    by_contra! h
    exact hnot ⟨by omega,htn,h⟩
  have hsub:band D t\thin D t e⊆band D (t+e):=by
    intro x hx
    obtain ⟨hxB,hxE⟩:=mem_sdiff.mp hx
    have hB:(t ≤ D x∧D x < 2*t):=(mem_filter.mp hxB).2
    have hl:t+e ≤ D x:=by
      by_contra! h
      exact hxE (mem_filter.mpr ⟨hxB,h⟩)
    exact mem_filter.mpr ⟨mem_univ _,hl,by omega⟩
  have hncard:=card_le_card hsub
  rw [card_sdiff_of_subset (thin_subset_band D t e)] at hncard
  have hEcard:=card_le_card (thin_subset_band D t e)
  have hcard:((band D t).card:ℤ)-((thin D t e).card:ℤ) ≤ ((band D (t+e)).card:ℤ):=by
    have hc:(((band D t).card-(thin D t e).card:ℕ):ℤ) ≤ ((band D (t+e)).card:ℤ):=by
      exact_mod_cast hncard
    rwa [Nat.cast_sub hEcard] at hc
  have hm:=mul_le_mul_of_nonneg_right hcard (sq_nonneg (t+e))
  have hg:=ht.2.2
  nlinarith only [hm,hg,hfail]

/-- Width chosen of size ceil(256*t/p), between 1 and t. -/
theorem thin_width (p t:ℤ) (hp:256 ≤ p) (ht:0 < t):
    ∃ e:ℤ,0 < e∧e ≤ t∧256*t ≤ p*e∧p*e < 256*t+p:=by
  let q:ℤ:=(256*t-1)/p
  let e:ℤ:=q+1
  have hp0:0 < p:=by omega
  have hq:0 ≤ q:=Int.ediv_nonneg (by omega) hp0.le
  have hrem0:=Int.emod_nonneg (256*t-1) (show p≠0 by omega)
  have hrem1:=Int.emod_lt_of_pos (256*t-1) hp0
  have hdiv:=Int.ediv_mul_add_emod (256*t-1) p
  change q*p+(256*t-1)%p=256*t-1 at hdiv
  have hlow:q*p < 256*t:=by omega
  have hhigh:256*t ≤ p*e:=by
    dsimp [e]
    nlinarith only [hdiv,hrem1]
  have hup:p*e < 256*t+p:=by
    dsimp [e]
    nlinarith only [hlow]
  have het:e ≤ t:=by
    by_contra! h
    have hq1:t ≤ q:=by dsimp [e] at h; omega
    have hprod:=mul_le_mul_of_nonneg_right hq1 hp0.le
    have hprod2:=mul_le_mul_of_nonneg_right hp ht.le
    nlinarith only [hlow,hprod,hprod2]
  exact ⟨e,by dsimp [e]; omega,het,hhigh,hup⟩

/-- The thin lower band contains enough actual forms in all regimes:
p|thin| ≥ 128|R|. No cap assumption or extra geometric decomposition. -/
theorem maximal_thin_share (D:γ→ℤ) (p n t e:ℤ)
    (hp:256 ≤ p) (he:0 < e) (hwidth:256*t ≤ p*e)
    (hupper:∀ x,D x ≤ n) (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t):
    128*((band D t).card:ℤ) ≤ p*((thin D t e).card:ℤ):=by
  classical
  let M:ℤ:=(band D t).card
  let E:ℤ:=(thin D t e).card
  have hM:0 ≤ M:=by dsimp [M]; positivity
  have hE:0 ≤ E:=by dsimp [E]; positivity
  have hp0:0 < p:=by omega
  have ht0:0 < t:=by have :=ht.1; omega
  by_cases htn:t+e ≤ n
  · have hc:M*(2*e*t+e^2) < E*(t+e)^2:=maximal_thin_count D p n t e ht hmax he htn
    have hh:M*e*(t+e) ≤ M*(2*e*t+e^2):=by
      have hh0:0 ≤ M*e*t:=by positivity
      nlinarith only [hh0]
    have hfactor:0 < t+e:=by omega
    have h1:M*e ≤ E*(t+e):=by
      apply le_of_mul_le_mul_left _ hfactor
      have hw:=hh.trans hc.le
      nlinarith only [hw]
    have h2:128*(t+e) ≤ p*e:=by
      have hh0:=mul_le_mul_of_nonneg_right hp he.le
      nlinarith only [hh0,hwidth]
    have h3:p*(M*e) ≤ p*(E*(t+e)):=mul_le_mul_of_nonneg_left h1 hp0.le
    have h4:M*(128*(t+e)) ≤ M*(p*e):=mul_le_mul_of_nonneg_left h2 hM
    have hf:(t+e)*(128*M) ≤ (t+e)*(p*E):=by nlinarith only [h3,h4]
    exact le_of_mul_le_mul_left hf hfactor
  · have heq:thin D t e=band D t:=by
      ext x
      constructor
      · intro hx; exact thin_subset_band D t e hx
      · intro hx
        have hu:=hupper x
        exact mem_filter.mpr ⟨hx,by omega⟩
    change 128*M ≤ p*E
    have hh:E=M:=by simp [E,M,heq]
    rw [hh]
    exact mul_le_mul_of_nonneg_right (by omega) hM

/-- Canonical width choice and forced family mass, without any
small-scale restriction on t. -/
theorem exists_thin_maximal (D:γ→ℤ) (p n t:ℤ)
    (hp:256 ≤ p) (hupper:∀ x,D x ≤ n)
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t):
    ∃ e:ℤ,0 < e∧e ≤ t∧256*t ≤ p*e∧p*e < 256*t+p∧
       128*((band D t).card:ℤ) ≤ p*((thin D t e).card:ℤ):=by
  obtain ⟨e,he,het,hew,heu⟩:=thin_width p t hp (by have :=ht.1; omega)
  exact ⟨e,he,het,hew,heu,maximal_thin_share D p n t e hp he hew hupper ht hmax⟩

end Green68MaximalThinBand
end

-- Extracted module Green68ProjectiveRayFractionalSelection; original source SHA256 8507824aa929de4100df2c746e71f10d95408e9f9498da4cbd6e7bb80bc1ae7b
section

/-! Credit @eetswa7 (AI-assisted). Exact projection of a scalar-invariant
nonzero form family onto its normalized projective representatives, and
mass-preserving equivalence of fractional selections. This is structural
bookkeeping for the Green68 positive band; it is not a cap bound. -/
namespace Green68ProjectiveRayFractionalSelection
open Finset
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K] {d:ℕ}

private def nzSupport (x:Fin d→K) : Finset (Fin d) := univ.filter fun i=>x i≠0

theorem nzSupport_nonempty (x:Fin d→K) (hx:x≠0) : (nzSupport x).Nonempty := by
  by_contra! hh
  apply hx
  funext i
  by_contra! hi
  have hm : i∈nzSupport x := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [hh] at hm
  simpa using hm

private noncomputable def pivot (x:Fin d→K) (hx:x≠0):Fin d :=
  (nzSupport x).min' (nzSupport_nonempty x hx)

theorem pivot_ne (x:Fin d→K) (hx:x≠0):x (pivot x hx)≠0 := by
  exact (mem_filter.mp (min'_mem (nzSupport x) (nzSupport_nonempty x hx))).2

theorem nonzero_smul (x:Fin d→K) (hx:x≠0) (a:K) (ha:a≠0):a•x≠0 := by
  intro h
  apply hx
  funext i
  have h0 := congrFun h i
  simp [Pi.smul_apply,smul_eq_mul,ha] at h0
  exact h0

theorem pivot_smul (x:Fin d→K) (hx:x≠0) (a:K) (ha:a≠0):
    pivot (a•x) (nonzero_smul x hx a ha)=pivot x hx := by
  have hs:nzSupport (a•x)=nzSupport x := by
    ext i
    simp [nzSupport,Pi.smul_apply,smul_eq_mul,ha]
  unfold pivot
  congr 1

private noncomputable def repr (x:Fin d→K):Fin d→K :=
  if hx:x=0 then 0 else (x (pivot x hx))⁻¹ • x

theorem repr_nonzero (x:Fin d→K) (hx:x≠0):repr x≠0 := by
  unfold repr
  rw [dif_neg hx]
  exact nonzero_smul x hx _ (inv_ne_zero (pivot_ne x hx))

theorem repr_smul (x:Fin d→K) (hx:x≠0) (a:K) (ha:a≠0):
    repr (a•x)=repr x := by
  classical
  unfold repr
  rw [dif_neg (nonzero_smul x hx a ha),dif_neg hx]
  rw [pivot_smul x hx a ha]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [ha,pivot_ne x hx]

theorem scalar_repr (x:Fin d→K) (hx:x≠0):
    (x (pivot x hx))•repr x=x := by
  unfold repr
  rw [dif_neg hx,smul_smul,mul_inv_cancel₀ (pivot_ne x hx),one_smul]

theorem repr_eq_of_ne (x:Fin d→K) (hx:x≠0) : repr x=(x (pivot x hx))⁻¹•x := by
  simp [repr,hx]

theorem repr_idem (x:Fin d→K) (hx:x≠0):repr (repr x)=repr x := by
  have he:=repr_eq_of_ne x hx
  have hq:=repr_nonzero x hx
  have hp : pivot (repr x) hq=pivot x hx := by
    have hh := pivot_smul x hx ((x (pivot x hx))⁻¹) (inv_ne_zero (pivot_ne x hx))
    simpa only [repr,dif_neg hx] using hh
  have hv : repr x (pivot (repr x) hq)=1 := by
    rw [hp,he]
    simp [Pi.smul_apply,smul_eq_mul,pivot_ne x hx]
  rw [repr_eq_of_ne (repr x) hq,hv,inv_one,one_smul]

theorem ray_fiber (R:Finset (Fin d→K)) (h0:∀ x∈R,x≠0)
    (hscale:∀ x∈R,∀ a:K,a≠0→a•x∈R)
    (q:Fin d→K) (hq:q∈R.image repr) :
    (R.filter fun x=>repr x=q)=((univ:Finset K).erase 0).image (fun a=>a•q) := by
  classical
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hq
  have hy0:=h0 y hy
  have hqR:repr y∈R := by
    have he:repr y=(y (pivot y hy0))⁻¹•y := by simp [repr,hy0]
    rw [he]
    exact hscale y hy _ (inv_ne_zero (pivot_ne y hy0))
  ext x
  constructor
  · intro hx
    obtain ⟨hxR,hxq⟩:=mem_filter.mp hx
    have hx0:=h0 x hxR
    refine mem_image.mpr ⟨x (pivot x hx0),?_,?_⟩
    · exact mem_erase.mpr ⟨pivot_ne x hx0,mem_univ _⟩
    · rw [←hxq,scalar_repr x hx0]
  · intro hx
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    have ha0: a≠0 := (mem_erase.mp ha).1
    exact mem_filter.mpr ⟨hscale _ hqR a ha0,by rw [repr_smul _ (repr_nonzero y hy0) _ ha0,repr_idem y hy0]⟩

theorem ray_fiber_card (R:Finset (Fin d→K)) (h0:∀ x∈R,x≠0)
    (hscale:∀ x∈R,∀ a:K,a≠0→a•x∈R)
    (q:Fin d→K) (hq:q∈R.image repr) :
    (R.filter fun x=>repr x=q).card=Fintype.card K-1 := by
  classical
  rw [ray_fiber R h0 hscale q hq,card_image_of_injective]
  · simp
  · obtain ⟨y,hy,rfl⟩:=mem_image.mp hq
    let j:=pivot (repr y) (repr_nonzero y (h0 y hy))
    intro a b hab
    have he := congrFun hab j
    change a*(repr y j)=b*(repr y j) at he
    exact (mul_right_cancel₀ (pivot_ne _ _)) he

/-- General mass and score preservation by averaging each equal-size ray. -/
theorem average_fibres {α β:Type*} [DecidableEq α] [DecidableEq β]
    (S:Finset α) (T:Finset β) (f:α→β) (m:ℕ) (v:α→ℝ)
    (hm:0 < m) (hmap:∀ x∈S,f x∈T)
    (hcard:∀ q∈T,(S.filter fun x=>f x=q).card=m)
    (hv:∀ x∈S,0 ≤ v x∧v x ≤ 1) :
    ∃ w:β→ℝ,(∀ q∈T,0 ≤ w q∧w q ≤ 1) ∧
      (∑ x∈S,v x)=(m:ℝ)*(∑ q∈T,w q) ∧
      ∀ a:β→ℝ,(∑ x∈S,v x*a (f x))=(m:ℝ)*(∑ q∈T,w q*a q) := by
  classical
  let w q:ℝ:=(∑ x∈S.filter (fun x=>f x=q),v x)/m
  have hmR:0 < (m:ℝ):=by exact_mod_cast hm
  have hw:∀ q∈T,0 ≤ w q∧w q ≤ 1:=by
    intro q hq
    constructor
    · apply div_nonneg _ hmR.le
      exact sum_nonneg (fun x hx=>(hv x (mem_filter.mp hx).1).1)
    · apply (div_le_one hmR).mpr
      calc
        _ ≤ ∑ x∈S.filter (fun x=>f x=q),(1:ℝ):=
          sum_le_sum (fun x hx=>(hv x (mem_filter.mp hx).1).2)
        _=m:=by simp [hcard q hq]
  have hwscore : ∀ a:β→ℝ,(∑ x∈S,v x*a (f x))=(m:ℝ)*(∑ q∈T,w q*a q) := by
    intro a
    rw [←sum_fiberwise_of_maps_to (s:=S) (t:=T) (g:=f) hmap (fun x=>v x*a (f x)),mul_sum]
    apply sum_congr rfl
    intro q hq
    have he : (∑ x∈S.filter (fun x=>f x=q),v x*a (f x))=
        (∑ x∈S.filter (fun x=>f x=q),v x)*a q := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    rw [he]
    dsimp [w]
    field_simp
  exact ⟨w,hw,by simpa using hwscore (fun _=>(1:ℝ)),hwscore⟩

end Green68ProjectiveRayFractionalSelection
end

-- Extracted module Green68AffineProjectiveRepresentatives; original source SHA256 0bb568460dc9f4294272e68c53f0f4a238ed39dee7b84025fd2b6d0148f81cf0
section
/-! Credit @eetswa7 (AI-assisted). Canonical projective representatives
for the exact affine-form type, reusing the verified scalar-ray
fiber theorem. No geometry or existence premise beyond scalar
invariance of the actual family. -/
open Finset
open scoped Classical
namespace Green68AffineProjectiveRepresentatives
open Green68ProjectiveRayFractionalSelection
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

private abbrev Form (F:Type*):=(Fin 4→F)×F
private def encode (h:Form F):Fin 5→F:=Fin.cases h.2 h.1
private def decode (w:Fin 5→F):Form F:=(fun i=>w i.succ,w 0)

theorem decode_encode (h:Form F):decode (encode h)=h:=by
  apply Prod.ext
  · funext i
    simp [decode,encode]
  · simp [decode,encode]

theorem encode_decode (w:Fin 5→F):encode (decode w)=w:=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [decode,encode]

theorem encode_injective : Function.Injective (encode (F:=F)):=by
  intro x y he
  simpa only [decode_encode] using congrArg decode he

theorem decode_injective : Function.Injective (decode (F:=F)):=by
  intro x y he
  simpa only [encode_decode] using congrArg encode he

theorem encode_smul (h:Form F) (a:F):encode (a•h)=a•encode h:=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [encode,Pi.smul_apply]

theorem encode_zero : encode (0:Form F)=0:=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [encode]

private noncomputable def rayVectors (S:Finset (Form F)):Finset (Fin 5→F):=
  (S.image encode).image Green68ProjectiveRayFractionalSelection.repr

private noncomputable def rayForms (S:Finset (Form F)):Finset (Form F):=
  (rayVectors S).image decode

theorem vector_nonzero (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (v:Fin 5→F) (hv:v∈S.image encode):v≠0:=by
  classical
  obtain ⟨h,hh,rfl⟩:=mem_image.mp hv
  intro he
  apply h0 h hh
  rw [←encode_zero] at he
  exact encode_injective he

theorem vector_scale (S:Finset (Form F))
    (hscale:∀ h∈S,∀ a:F,a≠0→a•h∈S)
    (v:Fin 5→F) (hv:v∈S.image encode) (a:F) (ha:a≠0):
    a•v∈S.image encode:=by
  classical
  obtain ⟨h,hh,rfl⟩:=mem_image.mp hv
  exact mem_image.mpr ⟨a•h,hscale h hh a ha,encode_smul h a⟩

theorem ray_cardinality (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (hscale:∀ h∈S,∀ a:F,a≠0→a•h∈S):
    S.card=(Fintype.card F-1)*(rayForms S).card:=by
  classical
  let B:=S.image encode
  let U:=B.image Green68ProjectiveRayFractionalSelection.repr
  have hB:B.card=S.card:=card_image_of_injective _ encode_injective
  have hU:(rayForms S).card=U.card:=by
    change (U.image decode).card=U.card
    exact card_image_of_injective _ decode_injective
  have hf (u:Fin 5→F) (hu:u∈U):
      (B.filter fun v=>Green68ProjectiveRayFractionalSelection.repr v=u).card=Fintype.card F-1:=
    ray_fiber_card B (vector_nonzero S h0) (vector_scale S hscale) u hu
  have hh:=card_eq_sum_card_fiberwise (f:=Green68ProjectiveRayFractionalSelection.repr) (s:=B) (t:=U)
    (fun v hv=>mem_image_of_mem Green68ProjectiveRayFractionalSelection.repr hv)
  calc
    _=B.card:=hB.symm
    _=∑ u∈U,(B.filter fun v=>Green68ProjectiveRayFractionalSelection.repr v=u).card:=hh
    _=∑ _u∈U,(Fintype.card F-1):=sum_congr rfl hf
    _=(Fintype.card F-1)*(rayForms S).card:=by simp [hU,Nat.mul_comm]

theorem ray_subset (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (hscale:∀ h∈S,∀ a:F,a≠0→a•h∈S):
    rayForms S⊆S:=by
  classical
  intro h hh
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hh
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
  have hv0:=vector_nonzero S h0 v hv
  have hrepr:Green68ProjectiveRayFractionalSelection.repr v∈S.image encode:=by
    rw [repr_eq_of_ne v hv0]
    exact vector_scale S hscale v hv _ (inv_ne_zero (pivot_ne v hv0))
  obtain ⟨h',hh',he⟩:=mem_image.mp hrepr
  have heq:decode (Green68ProjectiveRayFractionalSelection.repr v)=h':=by rw [←he,decode_encode]
  rw [heq]
  exact hh'

theorem ray_normalized (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (h:Form F) (hh:h∈rayForms S):Green68ProjectiveRayFractionalSelection.repr (encode h)=encode h:=by
  classical
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hh
  rw [encode_decode]
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
  exact repr_idem v (vector_nonzero S h0 v hv)

theorem ray_distinct (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (hscale:∀ h∈S,∀ a:F,a≠0→a•h∈S)
    (h k:Form F) (hh:h∈rayForms S) (hk:k∈rayForms S)
    (a:F) (ha:a≠0) (he:k=a•h):k=h:=by
  classical
  have hv0:encode h≠0:=vector_nonzero S h0 _
    (mem_image_of_mem encode (ray_subset S h0 hscale hh))
  apply encode_injective
  calc
    encode k=Green68ProjectiveRayFractionalSelection.repr (encode k):=(ray_normalized S h0 k hk).symm
    _=Green68ProjectiveRayFractionalSelection.repr (a•encode h):=by rw [he,encode_smul]
    _=Green68ProjectiveRayFractionalSelection.repr (encode h):=repr_smul _ hv0 _ ha
    _=encode h:=ray_normalized S h0 h hh

end Green68AffineProjectiveRepresentatives
end

-- Extracted module Green68MaximalActualThinBand; original source SHA256 458567e74adb434624be5c651e4925ba24d7e3748e5b657d9c9b36553cab22ac
section
/-! Credit @eetswa7 (AI-assisted). Exact R3.H2/H4 positive band with the
same score, good mass, and maximality conditions; written independently
of the large prior parent mirror to keep the Lean dependency narrow.
All scales yield sufficiently many distinct projective rays from a
forced near-bottom interval of width ceil(256t/p). -/
open scoped Classical
open Finset
namespace Green68MaximalActualThinBand
open Green68MaximalBandLevel Green68MaximalThinBand
open Green68AffineProjectiveRepresentatives

private abbrev FormP (p:ℕ):=(Fin 4→ZMod p)×ZMod p
private abbrev Point (p:ℕ):=Fin 4→ZMod p

private noncomputable def I (p:ℕ) [Fact p.Prime] (h:FormP p) (x:Point p):ℤ :=
  1-if (∑ i:Fin 4,h.1 i*x i)+h.2=0 then (p:ℤ) else 0
private noncomputable def D (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p):ℤ :=
  ∑ x∈A,I p h x
private noncomputable def hits (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p):ℕ :=
  (A.filter fun x=>(∑ i:Fin 4,h.1 i*x i)+h.2=0).card
private noncomputable def R (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t:ℤ):Finset (FormP p):=
  band (D p A) t
private noncomputable def S (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ):Finset (FormP p):=
  thin (D p A) t e
private noncomputable def T (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ):Finset (FormP p):=
  rayForms (S p A t e)

theorem D_hit (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p):
    D p A h=(A.card:ℤ)-(p:ℤ)*(hits p A h:ℤ):=by
  classical
  unfold D I hits
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem D_upper (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p):
    D p A h ≤ (A.card:ℤ):=by
  rw [D_hit]
  exact sub_le_self _ (mul_nonneg (by positivity) (by positivity))

theorem D_smul (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p)
    (a:ZMod p) (ha:a≠0):D p A (a•h)=D p A h:=by
  classical
  have he (x:Point p):
      (∑ i:Fin 4,(a•h).1 i*x i)+(a•h).2=
        a*((∑ i:Fin 4,h.1 i*x i)+h.2):=by
    change (∑ i:Fin 4,(a*h.1 i)*x i)+a*h.2=_
    simp_rw [mul_assoc,←mul_sum]
    ring
  unfold D
  apply sum_congr rfl
  intro x hx
  unfold I
  rw [he]
  simp [mul_eq_zero,ha]

theorem D_zero_nonpos (p:ℕ) [Fact p.Prime] (A:Finset (Point p)):
    D p A (0:FormP p) ≤ 0:=by
  classical
  have hp:1 ≤ (p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  rw [D_hit]
  have hh:hits p A (0:FormP p)=A.card:=by simp [hits]
  rw [hh]
  have hm:=mul_le_mul_of_nonneg_right hp (show 0 ≤ (A.card:ℤ) by positivity)
  nlinarith only [hm]

theorem thin_nonzero (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (ht:0 < t) (h:FormP p) (hh:h∈S p A t e):h≠0:=by
  classical
  have hB:h∈band (D p A) t:=(mem_filter.mp hh).1
  have hd:t ≤ D p A h:=(mem_filter.mp hB).2.1
  intro he
  rw [he] at hd
  have hz:=D_zero_nonpos p A
  omega

theorem thin_scale (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (h:FormP p) (hh:h∈S p A t e) (a:ZMod p) (ha:a≠0):
    a•h∈S p A t e:=by
  classical
  have hb:h∈band (D p A) t:=(mem_filter.mp hh).1
  have ht:(t ≤ D p A h∧D p A h < 2*t):=(mem_filter.mp hb).2
  have he:D p A h < t+e:=(mem_filter.mp hh).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa [D_smul p A h a ha] using ht⟩,
    by rwa [D_smul p A h a ha]⟩

theorem thin_ray_card (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (ht:0 < t):(S p A t e).card=(p-1)*(T p A t e).card:=by
  classical
  simpa [T,ZMod.card] using ray_cardinality (S p A t e) (thin_nonzero p A t e ht) (thin_scale p A t e)

theorem thin_ray_mem (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (ht:0 < t) (h:FormP p) (hh:h∈T p A t e):t ≤ D p A h∧D p A h < t+e:=by
  classical
  have hm:h∈S p A t e:=ray_subset (S p A t e) (thin_nonzero p A t e ht) (thin_scale p A t e) hh
  have hb:h∈band (D p A) t:=(mem_filter.mp hm).1
  exact ⟨(mem_filter.mp hb).2.1,(mem_filter.mp hm).2⟩

theorem thin_ray_distinct (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (ht:0 < t) (h k:FormP p) (hh:h∈T p A t e) (hk:k∈T p A t e)
    (a:ZMod p) (ha:a≠0) (he:k=a•h):k=h:=by
  classical
  exact ray_distinct (S p A t e) (thin_nonzero p A t e ht) (thin_scale p A t e) h k hh hk a ha he

/-- Structurally forced actual family, valid in every scale.
The last condition is the precise mass threshold of the verified
aggregate covariance direct cap bound. -/
theorem actual_thin_rays (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (t:ℤ) (hp:256 ≤ p)
    (ht:1 ≤ t∧t ≤ A.card∧(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2)
    (hmax:∀ u:ℤ,(1 ≤ u∧u ≤ A.card∧(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A u).card:ℤ)*u^2)→u ≤ t):
    ∃ e:ℤ,0 < e∧e ≤ t∧256*t ≤ (p:ℤ)*e∧(p:ℤ)*e < 256*t+p∧
      128*((R p A t).card:ℤ) ≤ (p:ℤ)^2*((T p A t e).card:ℤ) ∧
      (∀ h∈T p A t e,t ≤ D p A h∧D p A h < t+e):=by
  have ht0:0 < t:=by have :=ht.1; omega
  obtain ⟨e,he,het,hew,heu,hShare⟩:=exists_thin_maximal (D p A) p A.card t
    (by exact_mod_cast hp) (D_upper p A) ht hmax
  have hc:=thin_ray_card p A t e ht0
  change 128*((R p A t).card:ℤ) ≤ (p:ℤ)*((S p A t e).card:ℤ) at hShare
  rw [hc,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at hShare
  have hh:0 ≤ (p:ℤ)*((T p A t e).card:ℤ):=by positivity
  have hm:128*((R p A t).card:ℤ) ≤ (p:ℤ)^2*((T p A t e).card:ℤ):=by
    nlinarith only [hShare,hh]
  exact ⟨e,he,het,hew,heu,hm,thin_ray_mem p A t e ht0⟩

theorem actual_maximal_endpoint (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (t:ℤ) (hn:0 < A.card)
    (ht:1 ≤ t∧t ≤ A.card∧(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2)
    (hmax:∀ u:ℤ,(1 ≤ u∧u ≤ A.card∧(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A u).card:ℤ)*u^2)→u ≤ t):
    ∃ k:ℕ,t=(A.card:ℤ)-(p:ℤ)*(k:ℤ) ∧
      ((t=(A.card:ℤ) ∧ level (D p A) t=R p A t) ∨
       (t < (A.card:ℤ) ∧ t+(p:ℤ) ≤ A.card ∧
          ((R p A t).card:ℤ)*(2*(p:ℤ)*t+(p:ℤ)^2)<
          ((level (D p A) t).card:ℤ)*(t+(p:ℤ))^2)):=by
  exact maximal_residue_level (D p A) (hits p A) p A.card t
    (by exact_mod_cast (Fact.out:p.Prime).pos) (by exact_mod_cast hn) (D_hit p A) ht hmax

end Green68MaximalActualThinBand
end

-- Extracted module Green68DualSecantGeometryCore; original source SHA256 7878a8075561ed7be60b6cfe0515499bda459129af0b1de807e2503524ad897c
section
/-! Credit @eetswa7 (AI-assisted). Rank-two secant interior
intersection geometry, excluding both endpoint rays. Exact
individual bounds used for the actual dual scalar-secant energy. -/
open Finset Submodule
open scoped Classical
namespace Green68DualSecantGeometryCore
variable {K V:Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]

/- Reuse exact prior Green68ProjectiveSecantMoment proof with narrow imports. -/
private noncomputable def spanNZ (S : Submodule K V) : Finset V :=
  univ.filter fun z => z ≠ 0 ∧ z ∈ S

theorem spanNZ_card (S : Submodule K V) : (spanNZ S).card = Fintype.card K ^ Module.finrank K S - 1 := by
  classical
  let e : {x : V // x ≠ 0 ∧ x ∈ S} ≃ {x : S // x ≠ 0} :=
    { toFun := fun x => ⟨⟨x.1,x.2.2⟩, by intro h; exact x.2.1 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.1.1,fun h => x.2 (Subtype.ext h),x.1.2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl }
  rw [spanNZ, ← Fintype.card_subtype, Fintype.card_congr e]
  have hzero : Fintype.card {x : S // x = 0} = 1 := by
    have he : (univ.filter fun x : S => x = 0) = {0} := by
      ext x; simp
    rw [Fintype.card_subtype,he,card_singleton]
  rw [Fintype.card_subtype_compl (fun x : S => x = 0), hzero,
    Module.card_eq_pow_finrank (K := K) (V := S)]

theorem span_line_pair_count (L M : Submodule K V)
    (hL : Module.finrank K L = 2) (hM : Module.finrank K M = 2)
    (hne : L ≠ M) :
    (spanNZ (L ⊓ M)).card =
      if Module.finrank K (L ⊔ M : Submodule K V) = 3 then Fintype.card K - 1 else 0 := by
  classical
  have hd := Submodule.finrank_sup_add_finrank_inf_eq L M
  rw [hL,hM] at hd
  have hsup : 2 ≤ Module.finrank K (L ⊔ M : Submodule K V) := by
    rw [← hL]; exact Submodule.finrank_mono le_sup_left
  have hn : Module.finrank K (L ⊔ M : Submodule K V) ≠ 2 := by
    intro hs
    have heL : L = L ⊔ M := Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hL,hs])
    have heM : M = L ⊔ M := Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [hM,hs])
    exact hne (heL.trans heM.symm)
  rw [spanNZ_card]
  split_ifs with h
  · have hi : Module.finrank K (L ⊓ M : Submodule K V) = 1 := by omega
    simp [hi]
  · have hi : Module.finrank K (L ⊓ M : Submodule K V) = 0 := by omega
    simp [hi]

private noncomputable def nzCoeff (K:Type*) [Field K] [Fintype K]:Finset K:=univ.erase 0

private def secantSpan (u v:V):Submodule K V:=span K ({u,v}:Set V)

private noncomputable def interior (u v:V):Finset V:=
  ((nzCoeff K).product (nzCoeff K)).image (fun ab=>ab.1•u+ab.2•v)

theorem range_pair (u v:V):Set.range (![u,v]:Fin 2→V)={u,v}:=by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem secant_rank (u v:V) (hli:LinearIndependent K ![u,v]):
    Module.finrank K (secantSpan (K:=K) u v)=2:=by
  rw [secantSpan,←range_pair u v,finrank_span_eq_card hli,Fintype.card_fin]

theorem endpoint_left_mem (u v:V):u∈secantSpan (K:=K) u v:=subset_span (by simp)
theorem endpoint_right_mem (u v:V):v∈secantSpan (K:=K) u v:=subset_span (by simp)

theorem interior_card (u v:V) (hli:LinearIndependent K ![u,v]):
    (interior (K:=K) u v).card=(Fintype.card K-1)^2:=by
  classical
  have hmap:Function.Injective (fun ab:K×K=>ab.1•u+ab.2•v):=by
    intro a b h
    exact Prod.ext (hli.eq_of_pair h).1 (hli.eq_of_pair h).2
  unfold interior
  rw [card_image_of_injective _ hmap]
  calc
    _=(nzCoeff K).card*(nzCoeff K).card:=Finset.card_product _ _
    _=_:=by simp [nzCoeff,pow_two]

theorem interior_memSpan (u v z:V) (hz:z∈interior (K:=K) u v):
    z∈secantSpan (K:=K) u v:=by
  classical
  obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
  exact mem_span_pair.mpr ⟨ab.1,ab.2,rfl⟩

theorem interior_nonzero (u v z:V) (hli:LinearIndependent K ![u,v])
    (hz:z∈interior (K:=K) u v):z≠0:=by
  classical
  obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
  have ha:ab.1≠0:=by simpa only [nzCoeff,mem_erase,mem_univ,and_true] using (mem_product.mp hab).1
  intro he
  exact ha (hli.eq_zero_of_pair he).1

theorem interior_not_leftRay (u v z:V) (hli:LinearIndependent K ![u,v])
    (hz:z∈interior (K:=K) u v):z∉span K ({u}:Set V):=by
  classical
  obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
  have hb:ab.2≠0:=by simpa only [nzCoeff,mem_erase,mem_univ,and_true] using (mem_product.mp hab).2
  intro hm
  obtain ⟨c,hc⟩:=mem_span_singleton.mp hm
  have he:ab.1•u+ab.2•v=c•u+(0:K)•v:=by simpa using hc.symm
  exact hb (hli.eq_of_pair he).2

theorem interior_not_rightRay (u v z:V) (hli:LinearIndependent K ![u,v])
    (hz:z∈interior (K:=K) u v):z∉span K ({v}:Set V):=by
  classical
  obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
  have ha:ab.1≠0:=by simpa only [nzCoeff,mem_erase,mem_univ,and_true] using (mem_product.mp hab).1
  intro hm
  obtain ⟨c,hc⟩:=mem_span_singleton.mp hm
  have he:ab.1•u+ab.2•v=(0:K)•u+c•v:=by simpa using hc.symm
  exact ha (hli.eq_of_pair he).1

/-- Distinct rank-two spans sharing a nonzero vector meet precisely
in the common projective ray. -/
theorem inf_eq_ray (L M:Submodule K V) (w:V)
    (hL:Module.finrank K L=2) (hM:Module.finrank K M=2)
    (hne:L≠M) (hw:w≠0) (hwL:w∈L) (hwM:w∈M):
    L⊓M=span K ({w}:Set V):=by
  have hle:span K ({w}:Set V) ≤ L⊓M:=span_le.mpr (by simpa using (show w∈L⊓M from ⟨hwL,hwM⟩))
  have hr:Module.finrank K (span K ({w}:Set V))=1:=finrank_span_singleton hw
  have hlo:=Submodule.finrank_mono hle
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq L M
  rw [hL,hM] at hdim
  have hsup2:2 ≤ Module.finrank K (L⊔M:Submodule K V):=by
    rw [←hL]
    exact Submodule.finrank_mono le_sup_left
  have hsupne:Module.finrank K (L⊔M:Submodule K V)≠2:=by
    intro hs
    have heL:L=L⊔M:=Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hL,hs])
    have heM:M=L⊔M:=Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [hM,hs])
    exact hne (heL.trans heM.symm)
  have hi:Module.finrank K (L⊓M:Submodule K V)=1:=by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hr,hi])).symm

private def sharesEndpoint (u v w z:V):Prop:=u=w∨u=z∨v=w∨v=z

/-- Distinct secants through a shared endpoint have disjoint interiors. -/
theorem shared_interiors_disjoint (u v w z:V)
    (hli:LinearIndependent K ![u,v]) (hlj:LinearIndependent K ![w,z])
    (hne:secantSpan (K:=K) u v≠secantSpan (K:=K) w z)
    (hsh:sharesEndpoint u v w z):
    Disjoint (interior (K:=K) u v) (interior (K:=K) w z):=by
  classical
  let L:=secantSpan (K:=K) u v
  let M:=secantSpan (K:=K) w z
  have hL:=secant_rank u v hli
  have hM:=secant_rank w z hlj
  have hu:u≠0:=hli.ne_zero 0
  have hv:v≠0:=hli.ne_zero 1
  rw [Finset.disjoint_left]
  intro x hx hy
  have hxL:x∈L:=interior_memSpan u v x hx
  have hxM:x∈M:=interior_memSpan w z x hy
  have hxm:x∈L⊓M:=⟨hxL,hxM⟩
  rcases hsh with huw|huz|hvw|hvz
  · have huM:u∈M:=by rw [huw]; exact endpoint_left_mem w z
    have he:=inf_eq_ray L M u hL hM hne hu (endpoint_left_mem u v) huM
    exact interior_not_leftRay u v x hli hx (he ▸ hxm)
  · have huM:u∈M:=by rw [huz]; exact endpoint_right_mem w z
    have he:=inf_eq_ray L M u hL hM hne hu (endpoint_left_mem u v) huM
    exact interior_not_leftRay u v x hli hx (he ▸ hxm)
  · have hvM:v∈M:=by rw [hvw]; exact endpoint_left_mem w z
    have he:=inf_eq_ray L M v hL hM hne hv (endpoint_right_mem u v) hvM
    exact interior_not_rightRay u v x hli hx (he ▸ hxm)
  · have hvM:v∈M:=by rw [hvz]; exact endpoint_right_mem w z
    have he:=inf_eq_ray L M v hL hM hne hv (endpoint_right_mem u v) hvM
    exact interior_not_rightRay u v x hli hx (he ▸ hxm)

/-- Quantitative interior intersection bound in terms only of
collinear pair spans, endpoint overlap, and coplanarity. -/
theorem interior_intersection_bound (u v w z:V)
    (hli:LinearIndependent K ![u,v]) (hlj:LinearIndependent K ![w,z]):
    ((interior (K:=K) u v)∩(interior (K:=K) w z)).card ≤ if secantSpan (K:=K) u v=secantSpan (K:=K) w z then (Fintype.card K-1)^2
      else if sharesEndpoint u v w z then 0
      else if Module.finrank K (secantSpan (K:=K) u v⊔secantSpan (K:=K) w z:Submodule K V)=3
        then Fintype.card K-1 else 0:=by
  classical
  by_cases hsame:secantSpan (K:=K) u v=secantSpan (K:=K) w z
  · rw [if_pos hsame]
    exact (card_le_card inter_subset_left).trans (interior_card u v hli).le
  · rw [if_neg hsame]
    by_cases hs:sharesEndpoint u v w z
    · rw [if_pos hs,Finset.disjoint_iff_inter_eq_empty.mp (shared_interiors_disjoint u v w z hli hlj hsame hs)]
      simp
    · rw [if_neg hs]
      have hsub:interior (K:=K) u v∩interior (K:=K) w z⊆
          spanNZ (secantSpan (K:=K) u v⊓secantSpan (K:=K) w z):=by
        intro x hx
        obtain ⟨hx1,hx2⟩:=mem_inter.mp hx
        exact mem_filter.mpr ⟨mem_univ _,interior_nonzero u v x hli hx1,
          ⟨interior_memSpan u v x hx1,interior_memSpan w z x hx2⟩⟩
      exact (card_le_card hsub).trans
        (span_line_pair_count _ _ (secant_rank u v hli)
          (secant_rank w z hlj) hsame).le

end Green68DualSecantGeometryCore
end

-- Extracted module Green68AnchoredDirectionCapCore; original source SHA256 1aa7f050fa034f3e2721d5d31b8cfcbb9e9ad1ac14e47b90b85dfd78ae79f0b2
section
/-! Credit @eetswa7 (AI-assisted). Sharp anchored projective
direction packing for a cap contained in an affine slice of a
finite-dimensional subspace. Directly applicable to actual common
kernels of two empty-band pencil forms. -/
open Finset Submodule
open scoped Classical
namespace Green68AnchoredDirectionCapCore
open Green68DualSecantGeometryCore
variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] [FiniteDimensional K V]

private def IsCap (A:Finset V):Prop:=
  ∀ a∈A,∀ b∈A,a≠b→∀ t:K,t≠0→t≠1→(1-t)•a+t•b∉A

theorem cap_proportional_directions (A:Finset V) (cap:IsCap (K:=K) A)
    (a b c:V) (ha:a∈A) (hb:b∈A) (hc:c∈A) (hba:b≠a) (hca:c≠a)
    (t:K) (ht:t≠0) (he:b-a=t•(c-a)):b=c:=by
  have heq:b=(1-t)•a+t•c:=by
    calc
      b = a + (b-a) := by module
      _ = a + t•(c-a) := by rw [he]
      _ = _ := by module
  by_cases h:t=1
  · simpa [h] using heq
  · exact False.elim (cap a ha c hc hca.symm t ht h (heq ▸ hb))

/-- Exact projective-direction bound in an affine chart of a
subspace. The affine normal is nonzero on the subspace, so the
available directions have one less linear dimension. -/
theorem affine_slice_direction_pack (A:Finset V) (cap:IsCap (K:=K) A)
    (S:Submodule K V) (ell:V→ₗ[K] K)
    (hS:∀ x∈A,x∈S) (hell:∀ x∈A,ell x=1)
    (d:ℕ) (hd:Module.finrank K S ≤ d+1):
    (A.card-1)*(Fintype.card K-1) ≤ Fintype.card K^d-1:=by
  classical
  by_cases hz:A.card=0
  · simp [hz]
  obtain ⟨a,ha⟩:=card_pos.mp (Nat.pos_of_ne_zero hz)
  let aS:S:=⟨a,hS a ha⟩
  let ellS : S→ₗ[K] K := ell.comp S.subtype
  have haS:ellS aS=1:=hell a ha
  have hne:ellS≠0:=by
    intro he
    rw [he,LinearMap.zero_apply] at haS
    exact zero_ne_one haS
  letI : Fintype S := Fintype.ofFinite S
  let W:=LinearMap.ker ellS
  have hdim:=Module.Dual.finrank_ker_add_one_of_ne_zero hne
  have hW:Module.finrank K W ≤ d:=by
    change Module.finrank K W+1=Module.finrank K S at hdim
    omega
  let T:=A.erase a
  let J:=T.product (nzCoeff K)
  let dir (xt:V×K):V:=xt.2•(xt.1-a)
  have hdmem (xt:V×K) (hxt:xt∈J):dir xt∈S:=by
    exact S.smul_mem _ (S.sub_mem (hS xt.1 (mem_erase.mp (mem_product.mp hxt).1).2) (hS a ha))
  let dirS (xt:J):S:=⟨dir xt.1,hdmem xt.1 xt.2⟩
  have hinj:Function.Injective dirS:=by
    intro xt yt hxy
    apply Subtype.ext
    have hx:xt.1.1∈T:=(mem_product.mp xt.2).1
    have hy:yt.1.1∈T:=(mem_product.mp yt.2).1
    have ht:xt.1.2≠0:=(mem_erase.mp (mem_product.mp xt.2).2).1
    have hu:yt.1.2≠0:=(mem_erase.mp (mem_product.mp yt.2).2).1
    have hdir:xt.1.2•(xt.1.1-a)=yt.1.2•(yt.1.1-a):=congrArg Subtype.val hxy
    have he:=congrArg (fun v:V=>xt.1.2⁻¹•v) hdir
    simp only [smul_smul,inv_mul_cancel₀ ht,one_smul] at he
    have hpoint:=cap_proportional_directions A cap a xt.1.1 yt.1.1 ha
      (mem_erase.mp hx).2 (mem_erase.mp hy).2 (mem_erase.mp hx).1
      (mem_erase.mp hy).1 _ (mul_ne_zero (inv_ne_zero ht) hu) he
    rw [hpoint] at hdir
    have hzero:(xt.1.2-yt.1.2)•(yt.1.1-a)=0:=by rw [sub_smul,hdir,sub_self]
    have hscalar:xt.1.2=yt.1.2:=sub_eq_zero.mp
      ((smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr (mem_erase.mp hy).1))
    exact Prod.ext hpoint hscalar
  have hdirW (xt:J):dirS xt∈spanNZ W:=by
    letI : DecidableEq S := Classical.decEq _
    have hx:xt.1.1∈T:=(mem_product.mp xt.2).1
    have ht:xt.1.2≠0:=(mem_erase.mp (mem_product.mp xt.2).2).1
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro he
      have hz:dir xt.1=0:=congrArg Subtype.val he
      exact (smul_ne_zero ht (sub_ne_zero.mpr (mem_erase.mp hx).1)) hz
    · apply LinearMap.mem_ker.mpr
      change ell (xt.1.2•(xt.1.1-a))=0
      rw [map_smul,map_sub,hell xt.1.1 (mem_erase.mp hx).2,hell a ha,sub_self,smul_zero]
  let f : J→(spanNZ W) := fun xt=>⟨dirS xt,hdirW xt⟩
  have hf:Function.Injective f:=fun x y h=>hinj (congrArg Subtype.val h)
  have hc:=Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  have hJ:J.card=(A.card-1)*(Fintype.card K-1):=by
    dsimp [J,T]
    rw [Finset.card_product,card_erase_of_mem ha,nzCoeff,card_erase_of_mem (mem_univ (0:K)),card_univ]
  rw [hJ,spanNZ_card] at hc
  exact hc.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by
    have hp:Fintype.card K ≥ 2:=Fintype.one_lt_card
    omega) hW) 1)

/-- Planar affine cap bound using exact anchored directions. -/
theorem rank_three_affine_cap (A:Finset V) (cap:IsCap (K:=K) A)
    (S:Submodule K V) (ell:V→ₗ[K] K)
    (hS:∀ x∈A,x∈S) (hell:∀ x∈A,ell x=1)
    (hd:Module.finrank K S ≤ 3):A.card ≤ Fintype.card K+2:=by
  let q:=Fintype.card K
  have hq:2 ≤ q:=Fintype.one_lt_card
  have h:=affine_slice_direction_pack A cap S ell hS hell 2 hd
  change (A.card-1)*(q-1) ≤ q^2-1 at h
  have he:q^2-1=(q+1)*(q-1):=by
    rw [Nat.mul_sub_left_distrib]
    have hh : (q+1)*q=q^2+q := by ring
    rw [hh]
    omega
  rw [he] at h
  have hb:A.card-1 ≤ q+1:=Nat.le_of_mul_le_mul_right h (by omega)
  omega

/-- Rank-four lifted slice, i.e. affine 3-space. -/
theorem rank_four_affine_cap (A:Finset V) (cap:IsCap (K:=K) A)
    (S:Submodule K V) (ell:V→ₗ[K] K)
    (hS:∀ x∈A,x∈S) (hell:∀ x∈A,ell x=1)
    (hd:Module.finrank K S ≤ 4):A.card ≤ Fintype.card K^2+Fintype.card K+2:=by
  let q:=Fintype.card K
  have hq:2 ≤ q:=Fintype.one_lt_card
  have h:=affine_slice_direction_pack A cap S ell hS hell 3 hd
  change (A.card-1)*(q-1) ≤ q^3-1 at h
  have he:q^3-1=(q^2+q+1)*(q-1):=by
    rw [Nat.mul_sub_left_distrib]
    have hh : (q^2+q+1)*q=q^3+q^2+q := by ring
    rw [hh]
    omega
  rw [he] at h
  have hb:A.card-1 ≤ q^2+q+1:=Nat.le_of_mul_le_mul_right h (by omega)
  change A.card ≤ q^2+q+2
  omega

/-- Rank-two lifted slice is an affine line, capacity at most two. -/
theorem rank_two_affine_cap (A:Finset V) (cap:IsCap (K:=K) A)
    (S:Submodule K V) (ell:V→ₗ[K] K)
    (hS:∀ x∈A,x∈S) (hell:∀ x∈A,ell x=1)
    (hd:Module.finrank K S ≤ 2):A.card ≤ 2:=by
  let q:=Fintype.card K
  have hq:2 ≤ q:=Fintype.one_lt_card
  have h:=affine_slice_direction_pack A cap S ell hS hell 1 hd
  change (A.card-1)*(q-1) ≤ q^1-1 at h
  rw [pow_one] at h
  have h' : (A.card-1)*(q-1) ≤ 1*(q-1):=by simpa only [one_mul] using h
  have hb:A.card-1 ≤ 1:=Nat.le_of_mul_le_mul_right h' (by omega)
  omega

end Green68AnchoredDirectionCapCore
end

-- Extracted module Green68ActualAffineSliceNarrow; original source SHA256 774908775f4e6cae1078c72701da3b28a111fb5c096dc4f8e8a2c731e7116a44
section
/-! Credit @eetswa7 (AI-assisted). Narrow actual affine-form
kernel slice cap bounds. Exact score coordinates match the
canonical maximal-band definitions; no large previous FC import. -/
open Finset Submodule
open scoped Classical
namespace Green68ActualAffineSliceNarrow
open Green68AnchoredDirectionCapCore
open Green68DualSecantGeometryCore

private abbrev PointP (p:ℕ):=Fin 4→ZMod p
private abbrev FormP0 (p:ℕ):=PointP p×ZMod p

private noncomputable def hitCount (p:ℕ) [Fact p.Prime] (A:Finset (PointP p)) (h:FormP0 p):ℕ:=
  (A.filter fun x=>(∑ i:Fin 4,h.1 i*x i)+h.2=0).card

private abbrev Lift (p:ℕ):=ZMod p × PointP p
private def lift (p:ℕ) [Fact p.Prime] (x:PointP p):Lift p:=(1,x)
private def chart (p:ℕ) [Fact p.Prime]:Lift p→ₗ[ZMod p] ZMod p:=LinearMap.fst _ _ _

private def evalForm (p:ℕ) [Fact p.Prime] (h:FormP0 p):Lift p→ₗ[ZMod p] ZMod p where
  toFun z:=(∑ i:Fin 4,h.1 i*z.2 i)+h.2*z.1
  map_add' x y:=by
    change (∑ i:Fin 4,h.1 i*(x.2 i+y.2 i))+h.2*(x.1+y.1)=_
    simp_rw [mul_add,sum_add_distrib]
    ring
  map_smul' a x:=by
    change (∑ i:Fin 4,h.1 i*(a*x.2 i))+h.2*(a*x.1)=
      a*((∑ i:Fin 4,h.1 i*x.2 i)+h.2*x.1)
    calc
      _=(∑ i:Fin 4,a*(h.1 i*x.2 i))+a*(h.2*x.1):=by
        congr 1
        · apply sum_congr rfl
          intro i hi
          ring
        · ring
      _=_:=by rw [←mul_sum]; ring

theorem eval_lift (p:ℕ) [Fact p.Prime] (h:FormP0 p) (x:PointP p):
    evalForm p h (lift p x)=(∑ i:Fin 4,h.1 i*x i)+h.2:=by
  simp [evalForm,lift]

theorem eval_add (p:ℕ) [Fact p.Prime] (f g:FormP0 p):
    evalForm p (f+g)=evalForm p f+evalForm p g:=by
  apply LinearMap.ext
  intro z
  change (∑ i:Fin 4,(f.1 i+g.1 i)*z.2 i)+(f.2+g.2)*z.1=
    ((∑ i:Fin 4,f.1 i*z.2 i)+f.2*z.1)+((∑ i:Fin 4,g.1 i*z.2 i)+g.2*z.1)
  simp_rw [add_mul,sum_add_distrib]
  ring

theorem eval_smul (p:ℕ) [Fact p.Prime] (a:ZMod p) (f:FormP0 p):
    evalForm p (a•f)=a•evalForm p f:=by
  apply LinearMap.ext
  intro z
  change (∑ i:Fin 4,(a*f.1 i)*z.2 i)+(a*f.2)*z.1=
    a*((∑ i:Fin 4,f.1 i*z.2 i)+f.2*z.1)
  simp_rw [mul_assoc,←mul_sum]
  ring

theorem eval_zero (p:ℕ) [Fact p.Prime]:evalForm p 0=0:=by
  apply LinearMap.ext
  intro z
  simp [evalForm]

theorem eval_injective (p:ℕ) [Fact p.Prime]:Function.Injective (evalForm p):=by
  classical
  intro f g he
  apply Prod.ext
  · funext i
    let e : PointP p := Pi.single i 1
    have hh:=congrArg (fun l:Lift p→ₗ[ZMod p] ZMod p=>l (0,e)) he
    have hs (h:FormP0 p):evalForm p h (0,e)=h.1 i:=by
      change (∑ j:Fin 4,h.1 j*e j)+h.2*0=h.1 i
      rw [mul_zero,add_zero,Finset.sum_eq_single i]
      · simp [e]
      · intro j hj hne
        simp [e,Pi.single_eq_of_ne hne]
      · simp
    rw [hs,hs] at hh
    exact hh
  · have hh:=congrArg (fun l:Lift p→ₗ[ZMod p] ZMod p=>l (1,0)) he
    simpa [evalForm] using hh

theorem eval_independent (p:ℕ) [Fact p.Prime] (f g:FormP0 p)
    (hli:LinearIndependent (ZMod p) ![f,g]):
    LinearIndependent (ZMod p) ![evalForm p f,evalForm p g]:=by
  have hf:f≠0:=hli.ne_zero 0
  have hfL:evalForm p f≠0:=fun h=>hf (eval_injective p (h.trans (eval_zero p).symm))
  have hsep:∀ a:ZMod p,a•f≠g:=(LinearIndependent.pair_iff' (K:=ZMod p) hf).mp hli
  apply (LinearIndependent.pair_iff' (K:=ZMod p) hfL).mpr
  intro a he
  apply hsep a
  apply eval_injective p
  rwa [eval_smul]

theorem lift_injective (p:ℕ) [Fact p.Prime]:Function.Injective (lift p):=
  fun _ _ he=>congrArg Prod.snd he

theorem lift_cap (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A):IsCap (K:=ZMod p) (A.image (lift p)):=by
  classical
  intro u hu v hv huv t ht0 ht1 h
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
  have hxy:x≠y:=fun he=>huv (congrArg (lift p) he)
  obtain ⟨z,hz,he⟩:=mem_image.mp h
  have he' := congrArg Prod.snd he
  change z=(1-t)•x+t•y at he'
  exact cap x hx y hy hxy t ht0 ht1 (he' ▸ hz)

theorem cap_subset (p:ℕ) [Fact p.Prime] (A B:Finset (PointP p))
    (hB:B⊆A) (cap:IsCap (K:=ZMod p) A):IsCap (K:=ZMod p) B:=by
  intro x hx y hy hxy t ht0 ht1 he
  exact cap x (hB hx) y (hB hy) hxy t ht0 ht1 (hB he)

theorem lift_rank (p:ℕ) [Fact p.Prime]:Module.finrank (ZMod p) (Lift p)=5:=by
  simp [Lift,PointP,Module.finrank_prod,Module.finrank_pi_fintype]

theorem one_kernel_rank (p:ℕ) [Fact p.Prime] (f:FormP0 p) (hf:f≠0):
    Module.finrank (ZMod p) (LinearMap.ker (evalForm p f))=4:=by
  have hne:evalForm p f≠0:=fun h=>hf (eval_injective p (h.trans (eval_zero p).symm))
  have h:=Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [lift_rank p] at h
  omega

theorem two_kernel_rank (p:ℕ) [Fact p.Prime] (f g:FormP0 p)
    (hli:LinearIndependent (ZMod p) ![f,g]):
    Module.finrank (ZMod p)
      (LinearMap.ker (evalForm p f)⊓LinearMap.ker (evalForm p g):Submodule (ZMod p) (Lift p))=3:=by
  letI : Finite (Lift p→ₗ[ZMod p] ZMod p) := Finite.of_injective
    (fun l : Lift p→ₗ[ZMod p] ZMod p => (l : Lift p→ZMod p))
    (fun _ _ he => LinearMap.ext fun x=>congrFun he x)
  letI : Fintype (Lift p→ₗ[ZMod p] ZMod p) := Fintype.ofFinite _
  let W:=secantSpan (K:=ZMod p) (evalForm p f) (evalForm p g)
  have hli':=eval_independent p f g hli
  have hW:Module.finrank (ZMod p) W=2:=by
    unfold W secantSpan
    rw [←range_pair (evalForm p f) (evalForm p g),finrank_span_eq_card hli',Fintype.card_fin]
  have he:W.dualCoannihilator=LinearMap.ker (evalForm p f)⊓LinearMap.ker (evalForm p g):=by
    ext z
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · intro h
      exact ⟨LinearMap.mem_ker.mpr (h _ (endpoint_left_mem (evalForm p f) (evalForm p g))),
        LinearMap.mem_ker.mpr (h _ (endpoint_right_mem (evalForm p f) (evalForm p g)))⟩
    · intro h
      have hle:W ≤ LinearMap.ker (Module.Dual.eval (ZMod p) (Lift p) z):=by
        apply span_le.mpr
        intro k hk
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
        rcases hk with rfl|rfl
        · exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp h.1)
        · exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp h.2)
      intro k hk
      exact LinearMap.mem_ker.mp (hle hk)
  have hdim:=Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hW,lift_rank p,he] at hdim
  omega

/-- Exact actual single hyperplane cap bound. -/
theorem actual_one_slice_cap (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A) (f:FormP0 p) (hf:f≠0):
    hitCount p A f ≤ p^2+p+2:=by
  classical
  let B:=A.filter fun x=>evalForm p f (lift p x)=0
  have hB:B.card=hitCount p A f:=by
    unfold B hitCount
    congr 1
    ext x
    simp [eval_lift]
  let C:=B.image (lift p)
  have hc:C.card=B.card:=Finset.card_image_of_injective _ (lift_injective p)
  have hcap:=lift_cap p B (cap_subset p A B (filter_subset _ _) cap)
  have hS:∀ x∈C,x∈(LinearMap.ker (evalForm p f)):=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact LinearMap.mem_ker.mpr (mem_filter.mp hy).2
  have hchart:∀ x∈C,chart p x=1:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    rfl
  have h:=rank_four_affine_cap (K:=ZMod p) C hcap (LinearMap.ker (evalForm p f)) (chart p) hS hchart (by rw [one_kernel_rank p f hf])
  rw [hc,hB,ZMod.card] at h
  exact h

/-- Exact actual independent two-form kernel cap bound. -/
theorem actual_two_slice_cap (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A) (f g:FormP0 p)
    (hli:LinearIndependent (ZMod p) ![f,g]):
    (A.filter fun x=>evalForm p f (lift p x)=0∧evalForm p g (lift p x)=0).card ≤ p+2:=by
  classical
  let B:=A.filter fun x=>evalForm p f (lift p x)=0∧evalForm p g (lift p x)=0
  let C:=B.image (lift p)
  have hc:C.card=B.card:=Finset.card_image_of_injective _ (lift_injective p)
  have hcap:=lift_cap p B (cap_subset p A B (filter_subset _ _) cap)
  let S:=LinearMap.ker (evalForm p f)⊓LinearMap.ker (evalForm p g)
  have hS:∀ x∈C,x∈S:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact ⟨LinearMap.mem_ker.mpr (mem_filter.mp hy).2.1,
      LinearMap.mem_ker.mpr (mem_filter.mp hy).2.2⟩
  have hchart:∀ x∈C,chart p x=1:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    rfl
  have h:=rank_three_affine_cap (K:=ZMod p) C hcap S (chart p) hS hchart (by
    unfold S; rw [two_kernel_rank p f g hli])
  rw [hc,ZMod.card] at h
  exact h

end Green68ActualAffineSliceNarrow
end

-- Extracted module Green68ActualProductParabolaLightAudit; original source SHA256 5f6217bef3305141ad512ec95b7dac9410becc0f7dee78d86c8f7d46041b79e7
section
open Finset
open scoped Classical
namespace Green68ProductParabolaLightNorm
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def N (d : K) (u : Fin 2→K) : K := u 0^2-d*u 1^2

lemma square_image_large :
    Fintype.card K < 2*((univ : Finset K).image (fun x=>x^2)).card := by
  classical
  let S := (univ : Finset K).image (fun x=>x^2)
  have hzero : (0:K)∈S := by
    exact mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have hsum : Fintype.card K = ∑ y∈S,((univ : Finset K).filter fun x=>x^2=y).card := by
    have h := card_eq_sum_card_fiberwise (f:=fun x : K=>x^2)
      (s:=(univ : Finset K)) (t:=S) (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩)
    simpa using h
  have hf (y : K) (hy : y∈S) : ((univ : Finset K).filter fun x=>x^2=y).card ≤ 2 := by
    obtain ⟨z,hz,h⟩ := mem_image.mp hy
    have hsub : ((univ : Finset K).filter fun x=>x^2=y) ⊆ {z,-z} := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have he : (w-z)*(w+z)=0 := by linear_combination hw'-h
      rcases mul_eq_zero.mp he with e|e
      · simp [sub_eq_zero.mp e]
      · have e' : w= -z := by linear_combination e
        simp [e']
    exact (card_le_card hsub).trans Finset.card_le_two
  have hf0 : ((univ : Finset K).filter fun x=>x^2=(0:K)).card = 1 := by
    have he : ((univ : Finset K).filter fun x=>x^2=(0:K)) = {0} := by
      ext x; simp
    rw [he]; simp
  have hsum' : ∑ y∈S,((univ : Finset K).filter fun x=>x^2=y).card ≤ 2*(S.card-1)+1 := by
    rw [← sum_erase_add _ _ hzero,hf0]
    have h' : ∑ y∈S.erase 0,((univ : Finset K).filter fun x=>x^2=y).card ≤ ∑ _y∈S.erase 0,2 :=
      sum_le_sum (fun y hy=>hf y (mem_erase.mp hy).2)
    simp [card_erase_of_mem hzero] at h'
    omega
  rw [hsum]
  change (∑ y∈S,((univ : Finset K).filter fun x=>x^2=y).card) < 2*S.card
  have hpos : 0 < S.card := card_pos.mpr ⟨0,hzero⟩
  omega

lemma norm_exists (d r : K) (hd : d≠0) : ∃ a : Fin 2→K, N d a=r := by
  classical
  let S := (univ : Finset K).image (fun x=>x^2)
  let T := S.image (fun y=>r+d*y)
  have hT : T.card=S.card := card_image_of_injective _ (fun x y h=>mul_left_cancel₀ hd (add_left_cancel h))
  have hI : (S∩T).Nonempty := by
    by_contra! h
    have he : (S∩T).card=0 := by rw [h]; simp
    have hU : (S∪T).card ≤ Fintype.card K := card_le_univ _
    have hc := card_union_add_card_inter S T
    have hlarge := square_image_large (K:=K)
    change Fintype.card K < 2*S.card at hlarge
    omega
  obtain ⟨w,hw⟩ := hI
  obtain ⟨x,hx,hxw⟩ := mem_image.mp (mem_inter.mp hw).1
  obtain ⟨v,hv,hvw⟩ := mem_image.mp (mem_inter.mp hw).2
  obtain ⟨y,hy,hyv⟩ := mem_image.mp hv
  refine ⟨![x,y],?_⟩
  simp [N]
  rw [hxw,hyv,←hvw]
  ring


end Green68ProductParabolaLightNorm

namespace Green68ActualProductParabolaConic
open Finset Green68ProductParabolaLightNorm
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Split and nonsplit norm circles have at least q−1 points for nonzero radius.
The rational parametrization excludes at most two poles also in the split case. -/
theorem circle_lower_all_compact (e R : K) (he : e≠0) (hR : R≠0) (h2 : (2:K)≠0) :
    Fintype.card K-1 ≤ ((univ : Finset (Fin 2→K)).filter fun u=>N e u=R).card := by
  classical
  obtain ⟨a,ha⟩:=norm_exists e R he
  have ha0 : N e a≠0 := ha ▸ hR
  let T := (univ : Finset K).filter fun t=>1-e*t^2≠0
  let bad := (univ : Finset K).filter fun t=>1-e*t^2=0
  have hbad : bad.card ≤ 2 := by
    by_cases hs:bad.Nonempty
    · obtain ⟨r,hr⟩:=hs
      have hr' : 1-e*r^2=0 := (mem_filter.mp hr).2
      have hsub : bad⊆{r,-r} := by
        intro t ht
        have ht' : 1-e*t^2=0 := (mem_filter.mp ht).2
        have h : e*((t-r)*(t+r))=0 := by linear_combination hr'-ht'
        rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left he) with h|h
        · simp [sub_eq_zero.mp h]
        · have h' : t=-r := by linear_combination h
          simp [h']
      exact (card_le_card hsub).trans card_le_two
    · simp [not_nonempty_iff_eq_empty.mp hs]
  have hsum := card_filter_add_card_filter_not (s:=(univ:Finset K)) (fun t=>1-e*t^2=0)
  have hcard : Fintype.card K ≤ T.card+2 := by
    change bad.card+T.card=(univ:Finset K).card at hsum
    rw [card_univ] at hsum
    omega
  let u (t : K) : Fin 2→K := ![(1+e*t^2)/(1-e*t^2),(2*t)/(1-e*t^2)]
  let mul (v : Fin 2→K) : Fin 2→K := ![a 0*v 0+e*a 1*v 1,a 0*v 1+a 1*v 0]
  have hmul (v : Fin 2→K) : N e (mul v)=N e a*N e v := by
    simp [N,mul]
    ring
  have hmi : Function.Injective mul := by
    intro v w h
    have h0 : a 0*(v 0-w 0)+e*a 1*(v 1-w 1)=0 := by
      have hh := congrFun h 0
      simp [mul] at hh
      linear_combination hh
    have h1 : a 0*(v 1-w 1)+a 1*(v 0-w 0)=0 := by
      have hh := congrFun h 1
      simp [mul] at hh
      linear_combination hh
    have h0' : N e a*(v 0-w 0)=0 := by unfold N; linear_combination a 0*h0-e*a 1*h1
    have h1' : N e a*(v 1-w 1)=0 := by unfold N; linear_combination a 0*h1-a 1*h0
    ext i
    fin_cases i
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left ha0)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left ha0)
  have hu (t : K) (ht:t∈T) : N e (u t)=1 := by
    have ht' : 1-e*t^2≠0 := (mem_filter.mp ht).2
    simp [N,u]
    field_simp [ht']
    ring
  have hu1 (t : K) (ht:t∈T) : u t 0+1=2/(1-e*t^2) := by
    have ht' : 1-e*t^2≠0 := (mem_filter.mp ht).2
    simp [u]
    field_simp [ht']
    ring
  have hratio (t : K) (ht:t∈T) : u t 1/(u t 0+1)=t := by
    have ht' : 1-e*t^2≠0 := (mem_filter.mp ht).2
    rw [hu1 t ht]
    simp [u]
    have hn : 1-t^2*e≠0 := by simpa [mul_comm] using ht'
    field_simp [ht',hn,h2]
  let f := fun t : K=>mul (u t)
  have hinj : Set.InjOn f (T : Set K) := by
    intro t ht s hs h
    have hh := hmi h
    rw [←hratio t ht,←hratio s hs,hh]
  let Special := mul ![-1,0]
  have hspec : Special∉T.image f := by
    intro h
    obtain ⟨t,ht,he'⟩ := mem_image.mp h
    have hv : u t= ![-1,0] := hmi he'
    have hz:=congrFun hv 0
    have hh:=hu1 t ht
    simp [hz] at hh
    exact (div_ne_zero h2 (mem_filter.mp ht).2) hh.symm
  have hsub : insert Special (T.image f)⊆(univ : Finset (Fin 2→K)).filter (fun v=>N e v=R) := by
    intro v hv
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hv with rfl|h
    · rw [show Special=mul ![-1,0] from rfl,hmul,ha]
      simp [N]
    · obtain ⟨t,ht,rfl⟩:=mem_image.mp h
      exact (hmul (u t)).trans (by rw [ha,hu t ht,mul_one])
  have hc:=card_le_card hsub
  rw [card_insert_of_notMem hspec,card_image_of_injOn hinj] at hc
  omega

end Green68ActualProductParabolaConic
namespace Green68ProductParabolaLightModel
open Green68MaximalActualThinBand
private def modelPoint (p:ℕ) [Fact p.Prime] (xy:ZMod p×ZMod p):FormP p:=(![xy.1,xy.1^2,xy.2,xy.2^2],1)
end Green68ProductParabolaLightModel

/-! Credit @eetswa7 (AI-assisted). Actual primal incidence with the
full product-parabola normal graph, not just abstract dual geometry. -/
open Finset
open scoped Classical
namespace Green68ActualProductParabolaRoots
open Green68MaximalActualThinBand Green68ProductParabolaLightModel
open Green68ProductParabolaLightNorm Green68ActualProductParabolaConic

private noncomputable def modelEval (p:ℕ) [Fact p.Prime]
    (x:Point p) (a:ZMod p×ZMod p):ZMod p:=
  a.1*x 0+a.1^2*x 1+a.2*x 2+a.2^2*x 3+1

theorem eval_model (p:ℕ) [Fact p.Prime] (x:Point p) (a:ZMod p×ZMod p):
    (∑ i:Fin 4,(modelPoint p a).1 i*x i)+(modelPoint p a).2=modelEval p x a:=by
  simp [modelEval,modelPoint,Fin.sum_univ_four]

private noncomputable def roots (p:ℕ) [Fact p.Prime] (x:Point p):Finset (ZMod p×ZMod p):=
  univ.filter (fun a=>modelEval p x a=0)

private def badPlane (p:ℕ) [Fact p.Prime] (x:Point p):Prop:=
  (x 0=0∧x 1=0)∨(x 2=0∧x 3=0)

private def exceptional (p:ℕ) [Fact p.Prime] (x:Point p):Prop:=
  x 1≠0 ∧ x 3≠0 ∧ 4*x 1*x 3=(x 0)^2*x 3+(x 2)^2*x 1

private noncomputable def cx (p:ℕ) [Fact p.Prime] (x:Point p):ZMod p:=x 0/(2*x 1)
private noncomputable def cy (p:ℕ) [Fact p.Prime] (x:Point p):ZMod p:=x 2/(2*x 3)
private noncomputable def paramR (p:ℕ) [Fact p.Prime] (x:Point p):ZMod p:=
  cx p x^2+(x 3/x 1)*cy p x^2-1/x 1
private noncomputable def paramD (p:ℕ) [Fact p.Prime] (x:Point p):ZMod p:= -(x 3/x 1)

private noncomputable def shift (p:ℕ) [Fact p.Prime] (x:Point p) (y:Fin 2→ZMod p):ZMod p×ZMod p:=
  (y 0-cx p x,y 1-cy p x)

theorem shift_inj (p:ℕ) [Fact p.Prime] (x:Point p):Function.Injective (shift p x):=by
  intro a b h
  funext i
  fin_cases i
  · have he:=congrArg Prod.fst h
    change a 0-cx p x=b 0-cx p x at he
    change a 0=b 0
    linear_combination he
  · have he:=congrArg Prod.snd h
    change a 1-cy p x=b 1-cy p x at he
    change a 1=b 1
    linear_combination he

theorem modelEval_shift (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (x:Point p) (hv:x 1≠0) (hz:x 3≠0) (y:Fin 2→ZMod p):
    modelEval p x (shift p x y)=x 1*(N (paramD p x) y-paramR p x):=by
  unfold modelEval shift N paramD paramR cx cy
  dsimp
  field_simp [h2,hv,hz]
  <;> ring

theorem radius_nonzero (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (x:Point p) (hv:x 1≠0) (hz:x 3≠0) (hn:¬exceptional p x):paramR p x≠0:=by
  intro he
  apply hn
  refine ⟨hv,hz,?_⟩
  unfold paramR cx cy at he
  field_simp [h2,hv,hz] at he
  -- normalized quadratic center condition
  linear_combination -he

theorem linear_left_many (p:ℕ) [Fact p.Prime]
    (x:Point p) (hv:x 1=0) (hu:x 0≠0):p ≤ (roots p x).card:=by
  classical
  let f (b:ZMod p):ZMod p×ZMod p:=(-(b*x 2+b^2*x 3+1)/x 0,b)
  have hinj:Function.Injective f:=fun a b h=>congrArg Prod.snd h
  have hs:(univ:Finset (ZMod p)).image f⊆roots p x:=by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold modelEval f
    rw [hv,mul_zero]
    field_simp [hu]
    <;> ring
  have h:=card_le_card hs
  rwa [card_image_of_injective _ hinj,card_univ,ZMod.card] at h

theorem linear_right_many (p:ℕ) [Fact p.Prime]
    (x:Point p) (hz:x 3=0) (hw:x 2≠0):p ≤ (roots p x).card:=by
  classical
  let f (a:ZMod p):ZMod p×ZMod p:=(a,-(a*x 0+a^2*x 1+1)/x 2)
  have hinj:Function.Injective f:=fun a b h=>congrArg Prod.fst h
  have hs:(univ:Finset (ZMod p)).image f⊆roots p x:=by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold modelEval f
    rw [hz,mul_zero]
    field_simp [hw]
    <;> ring
  have h:=card_le_card hs
  rwa [card_image_of_injective _ hinj,card_univ,ZMod.card] at h

theorem roots_many (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (x:Point p) (hb:¬badPlane p x) (he:¬exceptional p x):p-1 ≤ (roots p x).card:=by
  classical
  by_cases hv:x 1=0
  · have hu:x 0≠0:=fun h=>hb (Or.inl ⟨h,hv⟩)
    exact (Nat.sub_le _ _).trans (linear_left_many p x hv hu)
  by_cases hz:x 3=0
  · have hw:x 2≠0:=fun h=>hb (Or.inr ⟨h,hz⟩)
    exact (Nat.sub_le _ _).trans (linear_right_many p x hz hw)
  have hd:paramD p x≠0:=neg_ne_zero.mpr (div_ne_zero hz hv)
  have hr:=radius_nonzero p h2 x hv hz he
  let C:=(univ:Finset (Fin 2→ZMod p)).filter fun y=>N (paramD p x) y=paramR p x
  have hC:p-1 ≤ C.card:=by
    simpa [C,ZMod.card] using circle_lower_all_compact (paramD p x) (paramR p x) hd hr h2
  have hs:C.image (shift p x)⊆roots p x:=by
    intro a ha
    obtain ⟨y,hy,rfl⟩:=mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [modelEval_shift p h2 x hv hz,(mem_filter.mp hy).2,sub_self,mul_zero]
  exact hC.trans (by simpa [card_image_of_injective _ (shift_inj p x)] using card_le_card hs)

theorem roots_nonempty (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (x:Point p) (hb:¬badPlane p x):(roots p x).Nonempty:=by
  classical
  have hp:0 < p:=(Fact.out:p.Prime).pos
  by_cases hv:x 1=0
  · have hu:x 0≠0:=fun h=>hb (Or.inl ⟨h,hv⟩)
    exact card_pos.mp (hp.trans_le (linear_left_many p x hv hu))
  by_cases hz:x 3=0
  · have hw:x 2≠0:=fun h=>hb (Or.inr ⟨h,hz⟩)
    exact card_pos.mp (hp.trans_le (linear_right_many p x hz hw))
  have hd:paramD p x≠0:=neg_ne_zero.mpr (div_ne_zero hz hv)
  obtain ⟨y,hy⟩:=norm_exists (paramD p x) (paramR p x) hd
  refine ⟨shift p x y,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [modelEval_shift p h2 x hv hz,hy,sub_self,mul_zero]

end Green68ActualProductParabolaRoots


/-! Credit @eetswa7 (AI-assisted). The actual exceptional primal set
for a full quadratic dual product graph is covered by p² affine lines.
The two low-rank boundary planes are also controlled by cap geometry. -/
open Finset
open scoped Classical
namespace Green68ActualProductParabolaCap
open Green68ActualProductParabolaRoots Green68ProductParabolaLightModel
open Green68MaximalActualThinBand Green68AnchoredDirectionCapCore Green68ActualAffineSliceNarrow

/-- A subset of an affine line in an actual cap has at most two points. -/
theorem line_fiber_cap (p:ℕ) [Fact p.Prime] (A B:Finset (Point p))
    (cap:IsCap (K:=ZMod p) A) (hB:B⊆A) (a d:Point p)
    (hline:∀ x∈B,∃ r:ZMod p,x=a+r•d):B.card ≤ 2:=by
  classical
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩:=two_lt_card.mp h
  obtain ⟨r,hr⟩:=hline x hx
  obtain ⟨s,hs⟩:=hline y hy
  obtain ⟨u,hu⟩:=hline z hz
  have hrs:r≠s:=fun he=>hxy (by rw [hr,hs,he])
  have hru:r≠u:=fun he=>hxz (by rw [hr,hu,he])
  have hsu:s≠u:=fun he=>hyz (by rw [hs,hu,he])
  let t:ZMod p:=(u-r)/(s-r)
  have hsr:s-r≠0:=sub_ne_zero.mpr hrs.symm
  have ht0:t≠0:=div_ne_zero (sub_ne_zero.mpr hru.symm) hsr
  have ht1:t≠1:=by
    intro he
    have he':u-r=1*(s-r):=(div_eq_iff hsr).mp he
    apply hsu
    linear_combination -he'
  have hscalar:(1-t)*r+t*s=u:=by
    have he:t*(s-r)=u-r:=div_mul_cancel₀ _ hsr
    linear_combination he
  have he:(1-t)•x+t•y=z:=by
    rw [hr,hs,hu]
    calc
      _=a+((1-t)*r+t*s)•d:=by module
      _=_:=by rw [hscalar]
  exact cap x (hB hx) y (hB hy) hxy t ht0 ht1 (he.symm ▸ hB hz)

theorem boundary_left (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (cap:IsCap (K:=ZMod p) A):
    (A.filter fun x=>x 0=0∧x 1=0).card ≤ 2*p:=by
  classical
  let B:=A.filter fun x=>x 0=0∧x 1=0
  have hf (k:ZMod p):((B.filter fun x=>x 2=k).card) ≤ 2:=by
    apply line_fiber_cap p A _ cap ((filter_subset _ _).trans (filter_subset _ _))
      (![0,0,k,0]) (![0,0,0,1])
    intro x hx
    have h:=mem_filter.mp hx
    have hh:= (mem_filter.mp h.1).2
    refine ⟨x 3,?_⟩
    funext i; fin_cases i <;> simp [hh.1,hh.2,h.2,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _=∑ k:ZMod p,(B.filter fun x=>x 2=k).card:=
      card_eq_sum_card_fiberwise (s:=B) (f:=fun x=>x 2) (t:=univ) (fun x hx=>mem_univ _)
    _ ≤ ∑ _k:ZMod p,2:=sum_le_sum (fun k _=>hf k)
    _=_:=by simp [ZMod.card,mul_comm]

theorem boundary_right (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (cap:IsCap (K:=ZMod p) A):
    (A.filter fun x=>x 2=0∧x 3=0).card ≤ 2*p:=by
  classical
  let B:=A.filter fun x=>x 2=0∧x 3=0
  have hf (k:ZMod p):((B.filter fun x=>x 0=k).card) ≤ 2:=by
    apply line_fiber_cap p A _ cap ((filter_subset _ _).trans (filter_subset _ _))
      (![k,0,0,0]) (![0,1,0,0])
    intro x hx
    have h:=mem_filter.mp hx
    have hh:= (mem_filter.mp h.1).2
    refine ⟨x 1,?_⟩
    funext i; fin_cases i <;> simp [hh.1,hh.2,h.2,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _=∑ k:ZMod p,(B.filter fun x=>x 0=k).card:=
      card_eq_sum_card_fiberwise (s:=B) (f:=fun x=>x 0) (t:=univ) (fun x hx=>mem_univ _)
    _ ≤ ∑ _k:ZMod p,2:=sum_le_sum (fun k _=>hf k)
    _=_:=by simp [ZMod.card,mul_comm]

theorem badPlane_cap (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (cap:IsCap (K:=ZMod p) A):(A.filter (badPlane p)).card ≤ 4*p:=by
  classical
  have hsub:(A.filter (badPlane p))⊆(A.filter fun x=>x 0=0∧x 1=0)∪(A.filter fun x=>x 2=0∧x 3=0):=by
    intro x hx
    obtain ⟨ha,hb⟩:=mem_filter.mp hx
    rcases hb with hl|hr
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,hr⟩)
  calc
    _ ≤ _:=card_le_card hsub
    _ ≤ _:=card_union_le _ _
    _ ≤ _:=by have h1:=boundary_left p A cap; have h2:=boundary_right p A cap; omega

private noncomputable def key (p:ℕ) [Fact p.Prime] (x:Point p):ZMod p×ZMod p:=
  (x 0/x 1,x 2/x 3)

theorem exceptional_fiber_line (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A) (k:ZMod p×ZMod p):
    ((A.filter (exceptional p)).filter fun x=>key p x=k).card ≤ 2:=by
  classical
  let B:=(A.filter (exceptional p)).filter fun x=>key p x=k
  have hb (x:Point p) (hx:x∈B):
      x 0=k.1*x 1∧x 2=k.2*x 3∧k.1^2*x 1+k.2^2*x 3=4:=by
    obtain ⟨ha,hkey⟩:=mem_filter.mp hx
    obtain ⟨_,hv,hz,he⟩:=mem_filter.mp ha
    have h1:x 0=k.1*x 1:=(div_eq_iff hv).mp (congrArg Prod.fst hkey)
    have h2':x 2=k.2*x 3:=(div_eq_iff hz).mp (congrArg Prod.snd hkey)
    refine ⟨h1,h2',?_⟩
    apply mul_left_cancel₀ (mul_ne_zero hv hz)
    rw [h1,h2'] at he
    linear_combination -he
  by_cases hc:k.1=0
  · by_cases hd:k.2=0
    · have hE:B=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h:= (hb x hx).2.2
        rw [hc,hd] at h
        simp at h
        exact (mul_ne_zero h2 h2) (by linear_combination -h)
      simp [B,hE]
    · apply line_fiber_cap p A B cap ((filter_subset _ _).trans (filter_subset _ _))
        (![0,0,k.2*(4/k.2^2),4/k.2^2]) (![0,1,0,0])
      intro x hx
      obtain ⟨hu,hw,he⟩:=hb x hx
      have hz:x 3=4/k.2^2:=(eq_div_iff (pow_ne_zero 2 hd)).mpr (by rw [hc] at he; linear_combination he)
      refine ⟨x 1,?_⟩
      funext i; fin_cases i <;> simp [hu,hw,hz,hc,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · let c:=k.1
    let d:=k.2
    apply line_fiber_cap p A B cap ((filter_subset _ _).trans (filter_subset _ _))
      (![c*(4/c^2),4/c^2,0,0]) (![c*(-d^2/c^2),-d^2/c^2,d,1])
    intro x hx
    obtain ⟨hu,hw,he⟩:=hb x hx
    have hx1:x 1=4/c^2+x 3*(-d^2/c^2):=by
      dsimp [c,d]
      field_simp [hc]
      linear_combination he
    refine ⟨x 3,?_⟩
    funext i; fin_cases i <;> simp [hu,hw,hx1,c,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem exceptional_cap (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A):
    (A.filter (exceptional p)).card ≤ 2*p^2:=by
  classical
  let B:=A.filter (exceptional p)
  calc
    _=∑ k:ZMod p×ZMod p,(B.filter fun x=>key p x=k).card:=
      card_eq_sum_card_fiberwise (s:=B) (f:=key p) (t:=univ) (fun x hx=>mem_univ _)
    _ ≤ ∑ _k:ZMod p×ZMod p,2:=sum_le_sum (fun k _=>exceptional_fiber_line p h2 A cap k)
    _=_:=by simp [ZMod.card,pow_two,mul_comm]

end Green68ActualProductParabolaCap

/-! Credit @eetswa7 (AI-assisted). Exact actual thin top-band
obstruction for a near-full product-parabola family of empty normal
rays. The abstract product model has many nonsquare-defect secant
weights zero but it cannot itself be a large-cap top band. -/
open Finset
open scoped Classical
namespace Green68ActualProductParabolaBand
open Green68MaximalActualThinBand Green68ProductParabolaLightModel
open Green68ActualProductParabolaRoots Green68ActualProductParabolaCap
open Green68AnchoredDirectionCapCore Green68ActualAffineSliceNarrow

theorem root_no_empty (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (U:Finset (ZMod p×ZMod p)) (hU:∀ a∈U,hits p A (modelPoint p a)=0)
    (x:Point p) (hx:x∈A) (a:ZMod p×ZMod p) (ha:a∈roots p x):a∉U:=by
  intro hau
  have hh:x∈A.filter (fun x=>(∑ i:Fin 4,(modelPoint p a).1 i*x i)+(modelPoint p a).2=0):=
    mem_filter.mpr ⟨hx,by rw [eval_model]; exact (mem_filter.mp ha).2⟩
  have hh':0 < hits p A (modelPoint p a):=card_pos.mpr ⟨x,hh⟩
  rw [hU a hau] at hh'
  omega

/-- The full product-parabola normal graph empty implies a linear bound. -/
theorem actual_full_product_empty_bound (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (hU:∀ a:ZMod p×ZMod p,hits p A (modelPoint p a)=0):A.card ≤ 4*p:=by
  classical
  have hsub:A⊆A.filter (badPlane p):=by
    intro x hx
    refine mem_filter.mpr ⟨hx,?_⟩
    by_contra! hn
    obtain ⟨a,ha⟩:=roots_nonempty p h2 x hn
    exact root_no_empty p A univ (fun a _=>hU a) x hx a ha (mem_univ _)
  exact (card_le_card hsub).trans (badPlane_cap p A cap)

private noncomputable def good (p:ℕ) [Fact p.Prime] (A:Finset (Point p)):Finset (Point p):=
  A.filter (fun x=>¬badPlane p x∧¬exceptional p x)

theorem good_mass (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A):
    A.card ≤ (good p A).card+2*p^2+4*p:=by
  classical
  have hsub:A⊆((good p A)∪(A.filter (exceptional p)))∪(A.filter (badPlane p)):=by
    intro x hx
    by_cases hb:badPlane p x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hb⟩)
    by_cases he:exceptional p x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,he⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hb,he⟩))
  have hc:=card_le_card hsub
  have h1:=card_union_le ((good p A)∪A.filter (exceptional p)) (A.filter (badPlane p))
  have h2':=card_union_le (good p A) (A.filter (exceptional p))
  have he:=exceptional_cap p h2 A cap
  have hb:=badPlane_cap p A cap
  omega

/-- Every good primal point has at least p−1 roots among the omitted
normal parameters. Double counting and the actual hyperplane cap bound
force n=O(p²) when the family omits O(p) parameters. -/
theorem actual_near_product_empty_budget (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p)) (hU:∀ a∈U,hits p A (modelPoint p a)=0):
    (p-1)*(A.card-(2*p^2+4*p)) ≤ (p^2-U.card)*(p^2+p+2):=by
  classical
  let B:=good p A
  let M:=(univ:Finset (ZMod p×ZMod p))\U
  have hM:M.card=p^2-U.card:=by
    rw [show M=univ\U from rfl,card_sdiff,inter_univ,card_univ,Fintype.card_prod,ZMod.card,pow_two]
  have heq (x:Point p) (hx:x∈B):roots p x = M.filter (fun a=>modelEval p x a=0):=by
    ext a
    constructor
    · intro ha
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,root_no_empty p A U hU x (mem_filter.mp hx).1 a ha⟩,(mem_filter.mp ha).2⟩
    · intro ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  have hlo:(p-1)*B.card ≤ ∑ x∈B,(roots p x).card:=by
    calc
      _=∑ _x∈B,(p-1):=by simp [mul_comm]
      _ ≤ _:=sum_le_sum (fun x hx=>by
        have hx':x∈A.filter (fun x=>¬badPlane p x∧¬exceptional p x):=hx
        exact roots_many p h2 x (mem_filter.mp hx').2.1 (mem_filter.mp hx').2.2)
  have hdbl:(∑ x∈B,(roots p x).card)=∑ a∈M,(B.filter fun x=>modelEval p x a=0).card:=by
    calc
      _=∑ x∈B,(M.filter fun a=>modelEval p x a=0).card:=sum_congr rfl (fun x hx=>congrArg Finset.card (heq x hx))
      _=_:=by simp_rw [card_filter]; exact sum_comm
  have hhi:∑ a∈M,(B.filter fun x=>modelEval p x a=0).card ≤ M.card*(p^2+p+2):=by
    calc
      _ ≤ ∑ _a∈M,(p^2+p+2):=by
        apply sum_le_sum
        intro a ha
        have hsub:(B.filter fun x=>modelEval p x a=0)⊆A.filter fun x=>(∑ i:Fin 4,(modelPoint p a).1 i*x i)+(modelPoint p a).2=0:=by
          intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,by rw [eval_model]; exact (mem_filter.mp hx).2⟩
        have hne:modelPoint p a≠0:=by
          intro h
          have h1:=congrArg Prod.snd h
          simp [modelPoint] at h1
        exact (card_le_card hsub).trans (actual_one_slice_cap p A cap (modelPoint p a) hne)
      _=_:=by simp
  have hm:=good_mass p h2 A cap
  have hmass:A.card-(2*p^2+4*p) ≤ B.card:=by dsimp [B]; omega
  rw [←hM]
  exact (Nat.mul_le_mul_left _ hmass).trans (hlo.trans (hdbl.le.trans hhi))

/-- Exact top band condition D=n amounts to emptiness. This adapter
uses actual score (not a hypothetical dual set) and needs no unproved
selection of a quadratic graph within the top band. -/
theorem actual_top_product_empty_budget (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p)) (hU:∀ a∈U,(A.card:ℤ) ≤ D p A (modelPoint p a)):
    (p-1)*(A.card-(2*p^2+4*p)) ≤ (p^2-U.card)*(p^2+p+2):=by
  apply actual_near_product_empty_budget p h2 A cap U
  intro a ha
  have h:=hU a ha
  rw [D_hit] at h
  have hp:0 < (p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).pos
  have hn:0 ≤ (hits p A (modelPoint p a):ℤ):=by positivity
  have h0:(hits p A (modelPoint p a):ℤ)=0:=by
    by_contra! hne
    have hpos:0 < (hits p A (modelPoint p a):ℤ):=lt_of_le_of_ne hn hne.symm
    have hh:=mul_pos hp hpos
    linarith only [h,hh]
  exact_mod_cast h0

/-- Projectively invariant matching of normal parameters with actual
canonical thin representatives is enough for the exact top budget. -/
theorem actual_thin_product_empty_budget (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A) (hn:0 < A.card)
    (e:ℤ) (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,∃ h∈T p A A.card e,∃ s:ZMod p,s≠0∧modelPoint p a=s•h):
    (p-1)*(A.card-(2*p^2+4*p)) ≤ (p^2-U.card)*(p^2+p+2):=by
  apply actual_top_product_empty_budget p h2 A cap U
  intro a ha
  obtain ⟨h,hh,s,hs,he⟩:=hU a ha
  rw [he,D_smul p A h s hs]
  exact (thin_ray_mem p A A.card e (by exact_mod_cast hn) h hh).1

/-- A linear hole budget gives a genuine O(p²) actual cap estimate. -/
theorem actual_thin_product_linear_holes (p:ℕ) [Fact p.Prime] (h2:(2:ZMod p)≠0)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A) (hn:0 < A.card)
    (e:ℤ) (U:Finset (ZMod p×ZMod p)) (K:ℕ)
    (hU:∀ a∈U,∃ h∈T p A A.card e,∃ s:ZMod p,s≠0∧modelPoint p a=s•h)
    (hholes:p^2-U.card ≤ K*p):A.card ≤ (2+4*K)*p^2+4*p:=by
  have hp:2 ≤ p:=(Fact.out:p.Prime).two_le
  have h:=actual_thin_product_empty_budget p h2 A cap hn e U hU
  have h1:p^2+p+2 ≤ 2*p^2:=by nlinarith only [hp,Nat.mul_le_mul_left p hp]
  have h2':p ≤ 2*(p-1):=by omega
  have hB:(p-1)*(A.card-(2*p^2+4*p)) ≤ (p-1)*(4*K*p^2):=by
    calc
      _ ≤ _:=h
      _ ≤ (K*p)*(2*p^2):=Nat.mul_le_mul hholes h1
      _=p*(2*K*p^2):=by ring
      _ ≤ (2*(p-1))*(2*K*p^2):=Nat.mul_le_mul_right _ h2'
      _=_:=by ring
  have hC:=Nat.le_of_mul_le_mul_left hB (by omega : 0 < p-1)
  nlinarith only [show A.card ≤ (2*p^2+4*p)+(A.card-(2*p^2+4*p)) by omega,hC]

end Green68ActualProductParabolaBand
end

-- Extracted module HolePacking; original source SHA256 fb675796862b9a12f5b32c10e45aafc6cf4324da1830ce41ac84436b9eeb32ec
section

/-! Sparse holes in a complete normal family: integer packing bounds for
large zero loci with small intersections. Credit @eetswa7 (AI assisted). -/
open Finset BigOperators
namespace Green68HolePacking
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

private def inc (S : ι → Finset α) (i : ι) (x : α) : ℤ := if x∈S i then 1 else 0

theorem sum_inc (H : Finset α) (S : ι→Finset α) (i : ι)
    (sub : S i⊆H) : (∑ x∈H, inc S i x) = (S i).card := by
  classical
  have hf : H.filter (fun x=>x∈S i) = S i := by ext x; simp; exact fun h => sub h
  unfold inc
  rw [← sum_filter,hf]
  simp

theorem sum_inc_pair (H : Finset α) (S : ι→Finset α) (i j : ι)
    (subi : S i⊆H) (subj : S j⊆H) :
    (∑ x∈H, inc S i x * inc S j x) = ((S i)∩(S j)).card := by
  classical
  have hf : H.filter (fun x=>x∈S i ∧ x∈S j) = S i ∩ S j := by
    ext x
    simp only [mem_filter,mem_inter]
    exact ⟨fun h=>h.2, fun h=>⟨subi h.1,h⟩⟩
  calc
    _ = ∑ x∈H, if x∈S i ∧ x∈S j then (1:ℤ) else 0 := by
      apply sum_congr rfl
      intro x hx
      unfold inc
      by_cases hi : x∈S i <;> by_cases hj : x∈S j <;> simp [hi,hj]
    _ = _ := by rw [← sum_filter,hf]; simp

/-- If every member of a family of subsets of H contains ≥ r and ≤ M points
and distinct members meet in ≤ L points, the family size obeys
N*(r²−L|H|) ≤ |H|*M. This conservative bound includes empty families. -/
theorem packing (H : Finset α) (F : Finset ι) (S : ι→Finset α)
    (r M L : ℤ) (hr : 0 ≤ r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsub : ∀ i∈F, S i⊆H)
    (hcard : ∀ i∈F, r ≤ ((S i).card:ℤ) ∧ ((S i).card:ℤ) ≤ M)
    (hinter : ∀ i∈F,∀ j∈F,i≠j→ ((S i∩S j).card:ℤ) ≤ L) :
    (F.card:ℤ)*(r^2-L*(H.card:ℤ)) ≤ (H.card:ℤ)*M := by
  classical
  let N := (F.card:ℤ)
  let m := (H.card:ℤ)
  let d := fun x => ∑ i∈F,inc S i x
  have n0 : 0 ≤ N := by positivity
  have m0 : 0 ≤ m := by positivity
  have h1 : N*r ≤ ∑ x∈H,d x := by
    unfold d
    rw [sum_comm]
    calc
      _ = ∑ i∈F,r := by simp [N]
      _ ≤ ∑ i∈F,∑ x∈H,inc S i x := by
        apply sum_le_sum
        intro i hi
        rw [sum_inc H S i (hsub i hi)]
        exact (hcard i hi).1
  have h2 : ∑ x∈H, d x^2 ≤ N*(M+L*N) := by
    have he : (∑ x∈H, d x^2) =
        ∑ i∈F,∑ j∈F,∑ x∈H,inc S i x*inc S j x := by
      calc
        _ = ∑ x∈H,∑ i∈F,∑ j∈F,inc S i x*inc S j x := by
          apply sum_congr rfl
          intro x hx
          unfold d
          rw [pow_two,sum_mul]
          apply sum_congr rfl
          intro i hi
          rw [mul_sum]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro i hi
          rw [sum_comm]
    rw [he]
    calc
      _ ≤ ∑ i∈F,∑ j∈F,((if i=j then M else 0)+L) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        rw [sum_inc_pair H S i j (hsub i hi) (hsub j hj)]
        by_cases e : i=j
        · subst j
          simp only [inter_self,if_true]
          linarith [(hcard i hi).2]
        · rw [if_neg e,zero_add]
          exact hinter i hi j hj e
      _ = _ := by
        simp [sum_add_distrib,N,add_comm,add_left_comm,mul_comm] <;> ring
  have cs := sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℤ)) d
  have hc : (∑ x∈H, d x)^2 ≤ m*(∑ x∈H,d x^2) := by
    simpa [m] using cs
  have hn : (N*r)^2 ≤ (∑ x∈H,d x)^2 := by
    nlinarith [mul_nonneg n0 hr, mul_nonneg
      (show 0 ≤ (∑ x∈H,d x)-N*r by linarith)
      (show 0 ≤ (∑ x∈H,d x)+N*r by nlinarith [mul_nonneg n0 hr])]
  have hu := hn.trans (hc.trans (mul_le_mul_of_nonneg_left h2 m0))
  by_cases hN : N=0
  · change N*(r^2-L*m) ≤ m*M
    rw [hN,zero_mul]
    positivity
  have hNpos : 0 < N := lt_of_le_of_ne n0 (Ne.symm hN)
  have hm : N*(N*(r^2-L*m)) ≤ N*(m*M) := by nlinarith
  exact le_of_mul_le_mul_left hm hNpos

/-- Conic-sized sets of ≥ p−1 points with pair intersection ≤ 4
pack into at most 8m/p sets when m ≤ p²/16. -/
theorem conic_packing (H : Finset α) (F : Finset ι) (S : ι→Finset α)
    (p : ℤ) (hp : 5 ≤ p) (holes : 16*(H.card:ℤ) ≤ p^2)
    (hsub : ∀ i∈F, S i⊆H)
    (hs : ∀ i∈F, p-1 ≤ ((S i).card:ℤ) ∧ ((S i).card:ℤ) ≤ 2*p)
    (hi : ∀ i∈F,∀ j∈F,i≠j→((S i∩S j).card:ℤ) ≤ 4) :
    (F.card:ℤ)*p ≤ 8*(H.card:ℤ) := by
  have h := packing H F S (p-1) (2*p) 4 (by omega) (by omega) (by decide) hsub hs hi
  let n := (F.card:ℤ)
  let m := (H.card:ℤ)
  have hden : p^2 ≤ 4*((p-1)^2-4*m) := by
    have hz := mul_nonneg (show 0 ≤ p-5 by omega) (show 0 ≤ p+1 by omega)
    change 16*m ≤ p^2 at holes
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hden (show 0 ≤ n by positivity)
  change n*((p-1)^2-4*m) ≤ m*(2*p) at h
  have h2 : p*(n*p) ≤ p*(8*m) := by nlinarith
  exact le_of_mul_le_mul_left h2 (by omega)

/-- Full distinct lines of size p in m holes; if m ≤ p²/2,
there are at most 2m/p such lines. -/
theorem line_packing (H : Finset α) (F : Finset ι) (S : ι→Finset α)
    (p : ℤ) (hp : 0 < p) (holes : 2*(H.card:ℤ) ≤ p^2)
    (hsub : ∀ i∈F, S i⊆H)
    (hs : ∀ i∈F, (S i).card=p)
    (hi : ∀ i∈F,∀ j∈F,i≠j→((S i∩S j).card:ℤ) ≤ 1) :
    (F.card:ℤ)*p ≤ 2*(H.card:ℤ) := by
  have h := packing H F S p p 1 hp.le hp.le (by decide) hsub
    (fun i hi=>⟨(hs i hi).ge,(hs i hi).le⟩) hi
  let n := (F.card:ℤ)
  let m := (H.card:ℤ)
  have hden : p^2 ≤ 2*(p^2-m) := by change 2*m ≤ p^2 at holes; linarith
  have hh := mul_le_mul_of_nonneg_left hden (show 0 ≤ n by positivity)
  change n*(p^2-1*m) ≤ m*p at h
  have h2 : p*(n*p) ≤ p*(2*m) := by nlinarith
  exact le_of_mul_le_mul_left h2 hp

end Green68HolePacking
end

-- Extracted module ConicLines; original source SHA256 34b82b83561c7afc00b2107d30cd7e1590e4d537f0d9c423709ac6339ec19ac4
section

/-! A nonzero-radius conic for a nondegenerate binary quadratic form
has at most two points on any affine line. Two different translated
nonzero-radius conics of one form therefore intersect in at most two points.
Credit @eetswa7. -/
namespace Green68HoleConicLines
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def quad (a b c x y : K) : K := a*x^2+2*b*x*y+c*y^2

lemma quadratic_three_roots_zero (A B C x y z : K) (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (hx:A*x^2+B*x+C=0) (hy:A*y^2+B*y+C=0) (hz:A*z^2+B*z+C=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have e1 : (x-y)*(A*(x+y)+B)=0 := by linear_combination hx-hy
  have e2 : (x-z)*(A*(x+z)+B)=0 := by linear_combination hx-hz
  have e1' := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hxy)
  have e2' := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hxz)
  have e3 : A*(y-z)=0 := by linear_combination e1'-e2'
  have ha := (mul_eq_zero.mp e3).resolve_right (sub_ne_zero.mpr hyz)
  have hb : B=0 := by simpa [ha] using e1'
  exact ⟨ha,hb,by simpa [ha,hb] using hx⟩

private def circle (a b c u v r : K) : Finset (K×K) :=
    univ.filter fun w=>quad a b c (w.1-u) (w.2-v)=r

lemma circle_line_card_left (a b c u v r l m k : K)
    (h2:(2:K)≠0) (hd:a*c-b^2≠0) (hr:r≠0) (hl:l≠0) :
    ((circle a b c u v r).filter fun w=>l*w.1+m*w.2=k).card ≤ 2 := by
  classical
  let T:=(circle a b c u v r).filter (fun w=>l*w.1+m*w.2=k)
  by_contra! hc
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hc
  let s:= -m/l
  let d:=(k-l*u-m*v)/l
  have h_s : l*s=-m := by dsimp [s]; rw [mul_comm,div_mul_cancel₀ _ hl]
  have h_d : l*d=k-l*u-m*v := by dsimp [d]; rw [mul_comm,div_mul_cancel₀ _ hl]
  have hform (w : K×K) (hw : w∈T) : w.1-u=d+s*(w.2-v) := by
    have hwline := (mem_filter.mp hw).2
    apply mul_left_cancel₀ hl
    linear_combination hwline-h_d-(w.2-v)*h_s
  have hproj (w w' : K×K) (hw:w∈T) (hw':w'∈T) (hh:w.2-v=w'.2-v) : w=w' := by
    have h2 : w.2=w'.2 := sub_left_inj.mp hh
    apply Prod.ext _ h2
    have he := hform w hw
    have he' := hform w' hw'
    rw [hh] at he
    exact sub_left_inj.mp (he.trans he'.symm)
  let qA:=a*s^2+2*b*s+c
  let qB:=2*d*(a*s+b)
  let qC:=a*d^2-r
  have hroot (w : K×K) (hw:w∈T) : qA*(w.2-v)^2+qB*(w.2-v)+qC=0 := by
    have hq := (mem_filter.mp (mem_filter.mp hw).1).2
    rw [hform w hw] at hq
    dsimp [qA,qB,qC]
    unfold quad at hq
    linear_combination hq
  obtain ⟨hA,hB,hC⟩ := quadratic_three_roots_zero qA qB qC (x.2-v) (y.2-v) (z.2-v)
    (fun h=>hxy (hproj x y hx hy h)) (fun h=>hxz (hproj x z hx hz h))
    (fun h=>hyz (hproj y z hy hz h)) (hroot x hx) (hroot y hy) (hroot z hz)
  have hd0 : d≠0 := by
    intro he
    dsimp [qC] at hC
    simp [he] at hC
    exact hr hC
  have hb : a*s+b=0 := by
    dsimp [qB] at hB
    exact (mul_eq_zero.mp hB).resolve_left (mul_ne_zero h2 hd0)
  apply hd
  dsimp [qA] at hA
  linear_combination a*hA-(a*s+b)*hb

theorem circle_line_card (a b c u v r l m k : K)
    (h2:(2:K)≠0) (hd:a*c-b^2≠0) (hr:r≠0) (hlm:l≠0 ∨ m≠0) :
    ((circle a b c u v r).filter fun w=>l*w.1+m*w.2=k).card ≤ 2 := by
  classical
  rcases hlm with hl|hm
  · exact circle_line_card_left a b c u v r l m k h2 hd hr hl
  · have hd' : c*a-b^2≠0 := by simpa [mul_comm] using hd
    have h := circle_line_card_left c b a v u r m l k h2 hd' hr hm
    refine (card_le_card_of_injOn Prod.swap ?_ ?_).trans h
    · intro w hw
      have hwc := (mem_filter.mp (mem_filter.mp hw).1).2
      have hwl := (mem_filter.mp hw).2
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change quad c b a (w.2-v) (w.1-u)=r
        unfold quad at hwc ⊢
        linear_combination hwc
      · change m*w.2+l*w.1=k
        linear_combination hwl
    · intro x hx y hy he
      exact Prod.swap_injective he


end Green68HoleConicLines
end

-- Extracted module ActualProductHolePacking; original source SHA256 b2349ced78e0e61a0f20ceb6bf61713bb6b4ae20f1ec2c2b92a2ec7d84f01c15
section

open Finset
open scoped Classical
namespace Green68ActualProductHolePacking
open Green68MaximalActualThinBand Green68ActualProductParabolaRoots
open Green68ActualProductParabolaCap Green68ProductParabolaLightModel
open Green68ActualProductParabolaBand Green68AnchoredDirectionCapCore
open Green68HoleConicLines

variable (p:ℕ) [Fact p.Prime]

private noncomputable def ratio (x:Point p):ZMod p:=x 3/x 1
private noncomputable def linA (x:Point p):ZMod p:=x 0/x 1
private noncomputable def linB (x:Point p):ZMod p:=x 2/x 1
private noncomputable def const (x:Point p):ZMod p:=1/x 1

theorem normed_root (x:Point p) (hv:x 1≠0) (a:ZMod p×ZMod p)
    (ha:a∈roots p x):
    a.1^2+ratio p x*a.2^2+linA p x*a.1+linB p x*a.2+const p x=0:=by
  obtain ⟨_,h⟩:=mem_filter.mp ha
  unfold modelEval at h
  unfold ratio linA linB const
  field_simp [hv]
  linear_combination h

theorem roots_card_upper (x:Point p) (hz:x 3≠0):(roots p x).card ≤ 2*p:=by
  classical
  let S:=roots p x
  have hf (a:ZMod p):((S.filter fun u=>u.1=a).card) ≤ 2:=by
    by_contra! h
    obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩:=two_lt_card.mp h
    have h1 := (mem_filter.mp (mem_filter.mp hu).1).2
    have h2 := (mem_filter.mp (mem_filter.mp hv).1).2
    have h3 := (mem_filter.mp (mem_filter.mp hw).1).2
    unfold modelEval at h1 h2 h3
    rw [(mem_filter.mp hu).2] at h1
    rw [(mem_filter.mp hv).2] at h2
    rw [(mem_filter.mp hw).2] at h3
    have hn (r s:ZMod p×ZMod p) (hr:r.1=a) (hs:s.1=a) (hne:r≠s):r.2≠s.2:=by
      intro he; exact hne (Prod.ext (hr.trans hs.symm) he)
    have hq := quadratic_three_roots_zero (x 3) (x 2) (a*x 0+a^2*x 1+1) u.2 v.2 w.2
      (hn u v (mem_filter.mp hu).2 (mem_filter.mp hv).2 huv)
      (hn u w (mem_filter.mp hu).2 (mem_filter.mp hw).2 huw)
      (hn v w (mem_filter.mp hv).2 (mem_filter.mp hw).2 hvw)
      (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
    exact hz hq.1
  calc
    _=∑ a:ZMod p,(S.filter fun u=>u.1=a).card:=card_eq_sum_card_fiberwise
      (s:=S) (f:=Prod.fst) (t:=univ) (fun x hx=>mem_univ _)
    _ ≤ ∑ _a:ZMod p,2:=sum_le_sum fun a _=>hf a
    _=_:=by simp [ZMod.card,mul_comm]

theorem roots_card_upper_left (x:Point p) (hv:x 1≠0):(roots p x).card ≤ 2*p:=by
  classical
  let S:=roots p x
  have hf (a:ZMod p):((S.filter fun u=>u.2=a).card) ≤ 2:=by
    by_contra! h
    obtain ⟨u,hu,v,hv',w,hw,huv,huw,hvw⟩:=two_lt_card.mp h
    have h1 := (mem_filter.mp (mem_filter.mp hu).1).2
    have h2 := (mem_filter.mp (mem_filter.mp hv').1).2
    have h3 := (mem_filter.mp (mem_filter.mp hw).1).2
    unfold modelEval at h1 h2 h3
    rw [(mem_filter.mp hu).2] at h1
    rw [(mem_filter.mp hv').2] at h2
    rw [(mem_filter.mp hw).2] at h3
    have hn (r s:ZMod p×ZMod p) (hr:r.2=a) (hs:s.2=a) (hne:r≠s):r.1≠s.1:=by
      intro he; exact hne (Prod.ext he (hr.trans hs.symm))
    have hq := quadratic_three_roots_zero (x 1) (x 0) (a*x 2+a^2*x 3+1) u.1 v.1 w.1
      (hn u v (mem_filter.mp hu).2 (mem_filter.mp hv').2 huv)
      (hn u w (mem_filter.mp hu).2 (mem_filter.mp hw).2 huw)
      (hn v w (mem_filter.mp hv').2 (mem_filter.mp hw).2 hvw)
      (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
    exact hv hq.1
  calc
    _=∑ a:ZMod p,(S.filter fun u=>u.2=a).card:=card_eq_sum_card_fiberwise
      (s:=S) (f:=Prod.snd) (t:=univ) (fun x hx=>mem_univ _)
    _ ≤ ∑ _a:ZMod p,2:=sum_le_sum fun a _=>hf a
    _=_:=by simp [ZMod.card,mul_comm]

theorem normed_inj (x y:Point p) (hx:x 1≠0) (hy:y 1≠0)
    (hr:ratio p x=ratio p y) (ha:linA p x=linA p y)
    (hb:linB p x=linB p y) (hk:const p x=const p y):x=y:=by
  unfold const at hk
  have hxy:x 1=y 1:=by field_simp [hx,hy] at hk; linear_combination -hk
  unfold ratio at hr; unfold linA at ha; unfold linB at hb
  rw [←hxy] at hr ha hb
  have h0:=div_left_inj' hx |>.mp ha
  have h2:=div_left_inj' hx |>.mp hb
  have h3:=div_left_inj' hx |>.mp hr
  ext i; fin_cases i <;> assumption

theorem root_circle (h2:(2:ZMod p)≠0) (x:Point p) (hx:x 1≠0) (hz:x 3≠0)
    (a:ZMod p×ZMod p) (ha:a∈roots p x):
    a∈circle 1 0 (ratio p x) (-cx p x) (-cy p x) (paramR p x):=by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hh:=normed_root p x hx a ha
  simp only [quad,ratio,paramR,cx,cy,linA,linB,const] at hh ⊢
  field_simp [hx,hz,h2] at hh ⊢
  linear_combination (4*x 1*x 3)*hh

theorem same_ratio_overlap (h2:(2:ZMod p)≠0) (x y:Point p)
    (hx:x 1≠0) (hxz:x 3≠0) (hy:y 1≠0)
    (hex:¬exceptional p x) (hr:ratio p x=ratio p y) (hne:x≠y):
    (roots p x ∩ roots p y).card ≤ 2:=by
  classical
  let l:=linA p x-linA p y
  let m:=linB p x-linB p y
  let k:=const p y-const p x
  have hl (a:ZMod p×ZMod p) (ha:a∈roots p x ∩ roots p y) :
      l*a.1+m*a.2=k:=by
    have h1:=normed_root p x hx a (mem_inter.mp ha).1
    have h2':=normed_root p y hy a (mem_inter.mp ha).2
    rw [←hr] at h2'
    dsimp [l,m,k]
    linear_combination h1-h2'
  by_cases h : l≠0∨m≠0
  · have hd: (1:ZMod p)*ratio p x-0^2≠0:=by simpa [ratio] using div_ne_zero hxz hx
    have hC:=circle_line_card 1 0 (ratio p x) (-cx p x) (-cy p x) (paramR p x) l m k
      h2 hd (radius_nonzero p h2 x hx hxz hex) h
    refine (card_le_card ?_).trans hC
    intro a ha
    exact mem_filter.mpr ⟨root_circle p h2 x hx hxz a (mem_inter.mp ha).1,hl a ha⟩
  · push_neg at h
    have hkl:k≠0:=by
      intro hk
      apply hne
      exact normed_inj p x y hx hy hr (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)
        (sub_eq_zero.mp hk).symm
    have he:roots p x ∩ roots p y=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have e:=hl a ha
      rw [h.1,h.2] at e
      simp at e
      exact hkl e.symm
    simp [he]

/-- All nondegenerate-radius root curves in the same projective
quadratic direction have at most two common roots. Grouping directions
rather than proving full Bezout suffices for a quadratic-hole budget. -/
theorem nondegenerate_good_mass (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (A:Finset (Point p)) (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,hits p A (modelPoint p a)=0)
    (hholes:16*(p^2-U.card) ≤ p^2):
    (A.filter (fun x=>x 1≠0∧x 3≠0∧¬exceptional p x)).card ≤ 8*(p^2-U.card):=by
  classical
  let B:=A.filter fun x=>x 1≠0∧x 3≠0∧¬exceptional p x
  let M:=(univ:Finset (ZMod p×ZMod p))\U
  have hM:M.card=p^2-U.card:=by
    rw [show M=univ\U from rfl,card_sdiff,inter_univ,card_univ,Fintype.card_prod,ZMod.card,pow_two]
  have hbound (r:ZMod p):((B.filter fun x=>ratio p x=r).card)*p ≤ 8*M.card:=by
    let F:=B.filter fun x=>ratio p x=r
    have hf (x:Point p) (hx:x∈F):x∈A ∧ x 1≠0∧x 3≠0∧¬exceptional p x∧ratio p x=r:=by
      simpa [F,B,and_assoc] using hx
    have hsub (x:Point p) (hx:x∈F):roots p x⊆M:=by
      intro a ha
      exact mem_sdiff.mpr ⟨mem_univ _,root_no_empty p A U hU x (hf x hx).1 a ha⟩
    have hcard (x:Point p) (hx:x∈F):(p:ℤ)-1 ≤ ((roots p x).card:ℤ)∧
        ((roots p x).card:ℤ) ≤ 2*(p:ℤ):=by
      obtain ⟨ha,hx,hz,he,hr⟩:=hf x hx
      have hb:¬badPlane p x:=fun h=>h.elim (fun h=>hx h.2) (fun h=>hz h.2)
      have h1:=roots_many p h2 x hb he
      have h2':=roots_card_upper p x hz
      exact ⟨by omega,by exact_mod_cast h2'⟩
    have hi (x:Point p) (hx:x∈F) (y:Point p) (hy:y∈F) (hne:x≠y):
        ((roots p x ∩ roots p y).card:ℤ) ≤ 4:=by
      obtain ⟨_,hx1,hx3,hxe,hxr⟩:=hf x hx
      obtain ⟨_,hy1,_,_,hyr⟩:=hf y hy
      have h:=same_ratio_overlap p h2 x y hx1 hx3 hy1 hxe (hxr.trans hyr.symm) hne
      omega
    have hhole:16*(M.card:ℤ) ≤ (p:ℤ)^2:=by rw [hM]; exact_mod_cast hholes
    have hh:=Green68HolePacking.conic_packing M F (roots p) (p:ℤ) (by omega) hhole hsub hcard hi
    exact_mod_cast hh
  have hfib:B.card=∑ r:ZMod p,(B.filter fun x=>ratio p x=r).card:=
    card_eq_sum_card_fiberwise (s:=B) (f:=ratio p) (t:=univ) (fun x hx=>mem_univ _)
  have hB:B.card*p ≤ 8*M.card*p:=by
    rw [hfib,sum_mul]
    calc
      _ ≤ ∑ _r:ZMod p,8*M.card:=sum_le_sum fun r _=>hbound r
      _=_:=by simp [ZMod.card,mul_comm]
  rw [hM] at hB
  exact Nat.le_of_mul_le_mul_right hB (by omega)

private noncomputable def centre (x:Point p):ZMod p×ZMod p:=(-cx p x,-cy p x)

theorem exceptional_centre_root (h2:(2:ZMod p)≠0) (x:Point p)
    (hex:exceptional p x):centre p x∈roots p x:=by
  obtain ⟨hv,hz,he⟩:=hex
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [modelEval,centre,cx,cy]
  field_simp [h2,hv,hz]
  linear_combination he

theorem exceptional_hole_mass (h2:(2:ZMod p)≠0)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p)) (hU:∀ a∈U,hits p A (modelPoint p a)=0):
    (A.filter (exceptional p)).card ≤ 2*(p^2-U.card):=by
  classical
  let B:=A.filter (exceptional p)
  let M:=(univ:Finset (ZMod p×ZMod p))\U
  have hM:M.card=p^2-U.card:=by
    rw [show M=univ\U from rfl,card_sdiff,inter_univ,card_univ,Fintype.card_prod,ZMod.card,pow_two]
  have hmap (x:Point p) (hx:x∈B):centre p x∈M:=by
    obtain ⟨ha,he⟩:=mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,root_no_empty p A U hU x ha _ (exceptional_centre_root p h2 x he)⟩
  have hf (r:ZMod p×ZMod p):((B.filter fun x=>centre p x=r).card) ≤ 2:=by
    let k:ZMod p×ZMod p:=(-2*r.1,-2*r.2)
    refine (card_le_card (show B.filter (fun x=>centre p x=r)⊆B.filter (fun x=>key p x=k) from ?_)).trans
      (exceptional_fiber_line p h2 A cap k)
    intro x hx
    obtain ⟨ha,he⟩:=mem_filter.mp hx
    have hv: x 1≠0:=(mem_filter.mp ha).2.1
    have hz: x 3≠0:=(mem_filter.mp ha).2.2.1
    refine mem_filter.mpr ⟨ha,?_⟩
    apply Prod.ext
    · have hh:=congrArg Prod.fst he
      change -(x 0/(2*x 1))=r.1 at hh
      change x 0/x 1= -2*r.1
      field_simp [h2,hv] at hh ⊢
      linear_combination -hh
    · have hh:=congrArg Prod.snd he
      change -(x 2/(2*x 3))=r.2 at hh
      change x 2/x 3= -2*r.2
      field_simp [h2,hz] at hh ⊢
      linear_combination -hh
  calc
    _=∑ r∈M,(B.filter fun x=>centre p x=r).card:=
      card_eq_sum_card_fiberwise (s:=B) (f:=centre p) (t:=M) hmap
    _ ≤ ∑ _r∈M,2:=sum_le_sum fun r _=>hf r
    _=_:=by simp [hM,mul_comm]

/-- A density of 15/16 suffices, rather than requiring all but O(p)
of the product-normal parameters. -/
theorem actual_dense_product_empty (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p)) (hU:∀ a∈U,hits p A (modelPoint p a)=0)
    (hholes:16*(p^2-U.card) ≤ p^2):
    A.card ≤ 10*(p^2-U.card)+2*(p^2+p+2):=by
  classical
  let B:=A.filter fun x=>x 1≠0∧x 3≠0∧¬exceptional p x
  let E:=A.filter (exceptional p)
  let L:=A.filter fun x=>x 1=0
  let R:=A.filter fun x=>x 3=0
  have hB:B.card ≤ 8*(p^2-U.card):=nondegenerate_good_mass p h2 hp A U hU hholes
  have hE:E.card ≤ 2*(p^2-U.card):=exceptional_hole_mass p h2 A cap U hU
  have hL:L.card ≤ p^2+p+2:=by
    let f:FormP p:=(![0,1,0,0],0)
    have hne:f≠0:=by
      intro h
      have hh:=congrArg (fun a:FormP p=>a.1 1) h
      simp [f] at hh
    have he:L=A.filter fun x=>(∑ i:Fin 4,f.1 i*x i)+f.2=0:=by
      ext x
      simp [L,f,Fin.sum_univ_four]
    rw [he]
    exact Green68ActualAffineSliceNarrow.actual_one_slice_cap p A cap f hne
  have hR:R.card ≤ p^2+p+2:=by
    let f:FormP p:=(![0,0,0,1],0)
    have hne:f≠0:=by
      intro h
      have hh:=congrArg (fun a:FormP p=>a.1 3) h
      simp [f] at hh
    have he:R=A.filter fun x=>(∑ i:Fin 4,f.1 i*x i)+f.2=0:=by
      ext x
      simp [R,f,Fin.sum_univ_four]
    rw [he]
    exact Green68ActualAffineSliceNarrow.actual_one_slice_cap p A cap f hne
  have hsub:A⊆((B∪E)∪L)∪R:=by
    intro x hx
    by_cases hl:x 1=0
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hl⟩))
    by_cases hr:x 3=0
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hr⟩)
    by_cases he:exceptional p x
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hl,hr,he⟩)))
  have hc:=card_le_card hsub
  have hu:=card_union_le ((B∪E)∪L) R
  have hv:=card_union_le (B∪E) L
  have hw:=card_union_le B E
  omega

theorem actual_dense_product_top (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,(A.card:ℤ) ≤ D p A (modelPoint p a))
    (hholes:16*(p^2-U.card) ≤ p^2):
    A.card ≤ 10*(p^2-U.card)+2*(p^2+p+2):=by
  apply actual_dense_product_empty p h2 hp A cap U _ hholes
  intro a ha
  have h:=hU a ha
  rw [D_hit] at h
  have hp':0 < (p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).pos
  have hn:0 ≤ (hits p A (modelPoint p a):ℤ):=by positivity
  have h0:(hits p A (modelPoint p a):ℤ)=0:=by
    by_contra! hne
    have hpos:0 < (hits p A (modelPoint p a):ℤ):=lt_of_le_of_ne hn hne.symm
    have hh:=mul_pos hp' hpos
    linarith only [h,hh]
  exact_mod_cast h0

theorem actual_dense_product_thin (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A) (hn:0 < A.card)
    (e:ℤ) (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,∃ h∈T p A A.card e,∃ s:ZMod p,s≠0∧modelPoint p a=s•h)
    (hholes:16*(p^2-U.card) ≤ p^2):
    A.card ≤ 10*(p^2-U.card)+2*(p^2+p+2):=by
  apply actual_dense_product_top p h2 hp A cap U _ hholes
  intro a ha
  obtain ⟨h,hh,s,hs,he⟩:=hU a ha
  rw [he,D_smul p A h s hs]
  exact (thin_ray_mem p A A.card e (by exact_mod_cast hn) h hh).1

end Green68ActualProductHolePacking
end

-- Extracted module IndependentQuadraticNormal; original source SHA256 82183227f5107ac4c2a46c149fbfbc286fc219d554b752697318b3daebaa7f8d
section

open Finset
open scoped Classical
namespace Green68IndependentQuadraticNormal
open Green68MaximalActualThinBand Green68AnchoredDirectionCapCore
open Green68ActualProductParabolaCap Green68HoleConicLines

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def q (C:Fin 3→K) (v:K×K):K := quad (C 0) (C 1) (C 2) v.1 v.2
private def det (C:Fin 3→K):K := C 0*C 2-(C 1)^2
private def independent (P Q:Fin 3→K):Prop :=
  ∀ a b:K, a•P+b•Q=0→a=0∧b=0

theorem det_pencil_nonzero (P Q:Fin 3→K) (h2:(2:K)≠0) (hind:independent P Q):
    ∃ t:K,det (P+t•Q)≠0:=by
  classical
  by_contra! h
  have hP:det P=0:=by simpa using h 0
  have hPlus:=h 1
  have hMinus:=h (-1)
  simp only [det,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,neg_one_mul] at hPlus hMinus hP
  have hQ:Q 0*Q 2-(Q 1)^2=0:=by
    apply mul_left_cancel₀ h2
    linear_combination hPlus+hMinus-2*hP
  have hm:P 0*Q 2+P 2*Q 0-2*P 1*Q 1=0:=by
    apply mul_left_cancel₀ h2
    linear_combination hPlus-hMinus
  by_cases ha:P 0=0
  · have hb:P 1=0:=by
      rw [ha] at hP
      simpa using hP
    have hc:P 2≠0:=by
      intro hh
      have hz:P=0:=by ext i; fin_cases i <;> simp [ha,hb,hh]
      have hbad:=hind 1 0 (by simp [hz])
      exact one_ne_zero hbad.1
    have hQ0:Q 0=0:=by
      apply mul_left_cancel₀ hc
      simpa [ha,hb] using hm
    have hQ1:Q 1=0:=by
      rw [hQ0] at hQ
      simpa using hQ
    have e:(-(Q 2/P 2))•P+(1:K)•Q=0:=by
      ext i; fin_cases i <;> simp [ha,hb,hQ0,hQ1,Pi.smul_apply,smul_eq_mul]
      field_simp [hc]
      ring
    exact one_ne_zero (hind _ _ e).2
  · have hsq:(P 0*Q 1-P 1*Q 0)^2=0:=by
      linear_combination -(P 0)^2*hQ + (P 0*Q 0)*hm - (Q 0)^2*hP
    have hQ1:P 0*Q 1=P 1*Q 0:=sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
    have hQ2:P 0*Q 2=P 2*Q 0:=by
      apply mul_left_cancel₀ ha
      linear_combination P 0*hm+2*P 1*hQ1-2*Q 0*hP
    have e:(-(Q 0/P 0))•P+(1:K)•Q=0:=by
      ext i
      fin_cases i
      · simp [Pi.smul_apply,smul_eq_mul]
        field_simp [ha]
        ring
      · simp [Pi.smul_apply,smul_eq_mul]
        field_simp [ha]
        linear_combination hQ1
      · simp [Pi.smul_apply,smul_eq_mul]
        field_simp [ha]
        linear_combination hQ2
    exact one_ne_zero (hind _ _ e).2

private noncomputable def detPoly (P Q:Fin 3→K):Polynomial K :=
  (Polynomial.C (P 0)+Polynomial.C (Q 0)*Polynomial.X)*
  (Polynomial.C (P 2)+Polynomial.C (Q 2)*Polynomial.X)-
  (Polynomial.C (P 1)+Polynomial.C (Q 1)*Polynomial.X)^2

theorem detPoly_eval (P Q:Fin 3→K) (t:K):(detPoly P Q).eval t=det (P+t•Q):=by
  simp only [detPoly,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,det,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem detPoly_degree (P Q:Fin 3→K):(detPoly P Q).natDegree ≤ 2:=by
  unfold detPoly
  compute_degree

theorem singular_slopes_card (P Q:Fin 3→K) (h2:(2:K)≠0) (hind:independent P Q):
    ((univ:Finset K).filter fun t=>det (P+t•Q)=0).card ≤ 2:=by
  classical
  obtain ⟨t,ht⟩:=det_pencil_nonzero P Q h2 hind
  have hn:detPoly P Q≠0:=by intro he; rw [←detPoly_eval,he] at ht; simp at ht
  apply le_trans _ (detPoly_degree P Q)
  apply Polynomial.card_le_degree_of_subset_roots
  intro t ht
  have hmem:t∈((univ:Finset K).filter fun t=>det (P+t•Q)=0):=ht
  exact (Polynomial.mem_roots hn).2 (by change (detPoly P Q).eval t=0; rw [detPoly_eval]; exact (mem_filter.mp hmem).2)

private noncomputable def shiftCentre (C:Fin 3→K) (l m:K):K×K :=
  ((C 1*m-C 2*l)/(2*det C),(C 1*l-C 0*m)/(2*det C))

theorem centre_gradient (C:Fin 3→K) (l m:K) (h2:(2:K)≠0) (hd:det C≠0):
    2*(C 0*(shiftCentre C l m).1+C 1*(shiftCentre C l m).2) = -l ∧
    2*(C 1*(shiftCentre C l m).1+C 2*(shiftCentre C l m).2) = -m:=by
  simp [shiftCentre]
  constructor <;> field_simp [h2,hd] <;> unfold det <;> ring

theorem shifted_eval (C:Fin 3→K) (l m k:K) (h2:(2:K)≠0) (hd:det C≠0)
    (v:K×K):
    q C v+l*v.1+m*v.2+k =
      q C (v.1-(shiftCentre C l m).1,v.2-(shiftCentre C l m).2)+
      (k-q C (shiftCentre C l m)):=by
  obtain ⟨h1,h2'⟩:=centre_gradient C l m h2 hd
  unfold q quad
  linear_combination v.1*h1+v.2*h2'

open Green68ProductParabolaLightNorm Green68ActualProductParabolaConic

theorem circle_lower_left (C:Fin 3→K) (u v r:K) (h2:(2:K)≠0)
    (hd:det C≠0) (hr:r≠0) (ha:C 0≠0):
    Fintype.card K-1 ≤ (circle (C 0) (C 1) (C 2) u v r).card:=by
  classical
  let d:K:=-(det C)/(C 0)^2
  let S:=(univ:Finset (Fin 2→K)).filter fun y=>N d y=r/(C 0)
  have hd':d≠0:=div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ ha)
  have hr':r/(C 0)≠0:=div_ne_zero hr ha
  have hS:Fintype.card K-1 ≤ S.card:=circle_lower_all_compact d (r/(C 0)) hd' hr' h2
  let f (y:Fin 2→K):K×K:=(y 0-C 1/(C 0)*y 1+u,y 1+v)
  have hfi:Function.Injective f:=by
    intro x y h
    have e1:=congrArg Prod.fst h
    have e2:=congrArg Prod.snd h
    change x 1+v=y 1+v at e2
    have he1:x 1=y 1:=add_right_cancel e2
    change x 0-C 1/(C 0)*x 1+u=y 0-C 1/(C 0)*y 1+u at e1
    rw [he1] at e1
    have he0:x 0=y 0:=by linear_combination e1
    ext i; fin_cases i <;> assumption
  have hs:S.image f⊆circle (C 0) (C 1) (C 2) u v r:=by
    intro w hw
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h: N d y=r/(C 0):=(mem_filter.mp hy).2
    simp only [f,quad]
    unfold N d det at h
    field_simp [ha] at h ⊢
    linear_combination h
  exact hS.trans (by simpa [card_image_of_injective _ hfi] using card_le_card hs)

theorem circle_lower (C:Fin 3→K) (u v r:K) (h2:(2:K)≠0)
    (hd:det C≠0) (hr:r≠0):
    Fintype.card K-1 ≤ (circle (C 0) (C 1) (C 2) u v r).card:=by
  classical
  by_cases ha:C 0≠0
  · exact circle_lower_left C u v r h2 hd hr ha
  by_cases hc:C 2≠0
  · let D:Fin 3→K:=![C 2,C 1,C 0]
    have hD:det D≠0:=by simpa [D,det,mul_comm] using hd
    have hD0:D 0≠0:=by simpa [D] using hc
    have h:=circle_lower_left D v u r h2 hD hr hD0
    have hsub:(circle (D 0) (D 1) (D 2) v u r).image Prod.swap⊆
        circle (C 0) (C 1) (C 2) u v r:=by
      intro x hx
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
      have he:quad (D 0) (D 1) (D 2) (y.1-v) (y.2-u)=r:=(mem_filter.mp hy).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp [D,quad] at he ⊢
      linear_combination he
    exact h.trans (by simpa [card_image_of_injective _ Prod.swap_injective] using card_le_card hsub)
  · have hb:C 1≠0:=by
      intro he
      apply hd
      simp [det,not_ne_iff.mp ha,not_ne_iff.mp hc,he]
    let S:=(univ:Finset K).erase 0
    let f (t:K):K×K:=(t+u,r/(2*C 1*t)+v)
    have hi:Function.Injective f:=fun x y h=>add_right_cancel (congrArg Prod.fst h)
    have hs:S.image f⊆circle (C 0) (C 1) (C 2) u v r:=by
      intro w hw
      obtain ⟨t,ht,rfl⟩:=mem_image.mp hw
      have ht':t≠0:=(mem_erase.mp ht).1
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp [f,quad,not_ne_iff.mp ha,not_ne_iff.mp hc]
      field_simp [h2,hb,ht']
    have hcard:=card_le_card hs
    rw [card_image_of_injective _ hi,show S.card=Fintype.card K-1 by simp [S]] at hcard
    exact hcard

theorem circle_upper (C:Fin 3→K) (u v r:K) (h2:(2:K)≠0)
    (hd:det C≠0) (hr:r≠0):
    (circle (C 0) (C 1) (C 2) u v r).card ≤ 2*Fintype.card K:=by
  classical
  let S:=circle (C 0) (C 1) (C 2) u v r
  have hf (t:K):((S.filter fun w=>w.1=t).card) ≤ 2:=by
    have h:=circle_line_card (C 0) (C 1) (C 2) u v r 1 0 t h2 hd hr (Or.inl one_ne_zero)
    simpa [S] using h
  calc
    _=∑ t:K,(S.filter fun w=>w.1=t).card:=
      card_eq_sum_card_fiberwise (s:=S) (f:=Prod.fst) (t:=univ) (by simp)
    _ ≤ ∑ _t:K,2:=sum_le_sum fun t _=>hf t
    _=_:=by simp [mul_comm]

end Green68IndependentQuadraticNormal
end

-- Extracted module QuadraticNormalPencilDiscriminant; original source SHA256 07556b00328688fee89e4091acc9d2893b596a08be661b55b8d67cd2db39e4e9
section

open scoped Classical
namespace Green68QuadraticNormalPencilDiscriminant
open Green68IndependentQuadraticNormal Green68HoleConicLines

variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def mixed (P Q:Fin 3→K):K:=P 0*Q 2+P 2*Q 0-2*P 1*Q 1
private def disc (P Q:Fin 3→K):K:=(mixed P Q)^2-4*det P*det Q

theorem det_add_smul (P Q:Fin 3→K) (r:K):
    det (P+r•Q)=det P+r*mixed P Q+r^2*det Q:=by
  simp [det,mixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem mixed_add_smul (P Q:Fin 3→K) (r:K):
    mixed (P+r•Q) Q=mixed P Q+2*r*det Q:=by
  simp [det,mixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem q_add_smul (P Q:Fin 3→K) (r:K) (w:K×K):
    q (P+r•Q) w=q P w+r*q Q w:=by
  simp [q,quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- A tangent pencil direction to the binary discriminant conic gives
a common isotropic direction for the pair. -/
theorem singular_tangent_common (P Q:Fin 3→K) (hp:P≠0) (hd:det P=0) (hm:mixed P Q=0):
    ∃ w:K×K,w≠0∧q P w=0∧q Q w=0:=by
  by_cases h0:P 0=0
  · have h1:P 1=0:=by
      unfold det at hd
      rw [h0,zero_mul,zero_sub,neg_eq_zero] at hd
      exact eq_zero_of_pow_eq_zero hd
    have h2:P 2≠0:=by
      intro hz
      apply hp
      funext i
      fin_cases i <;> simp [h0,h1,hz]
    have hq0:Q 0=0:=by
      unfold mixed at hm
      simp [h0,h1] at hm
      exact hm.resolve_left h2
    refine ⟨(1,0),by simp,by simp [q,quad,h0],by simp [q,quad,hq0]⟩
  · let w:K×K:=(-P 1,P 0)
    have hw:w≠0:=by intro hz; exact h0 (congrArg Prod.snd hz)
    refine ⟨w,hw,?_,?_⟩
    · simp only [w,q,quad,det] at hd ⊢
      linear_combination P 0*hd
    · simp only [w,q,quad,mixed,det] at hd hm ⊢
      linear_combination P 0*hm-Q 0*hd

/-- Independence and absence of common isotropic directions rule out
a repeated projective singular member of the binary pencil. -/
theorem regular_discriminant_ne (P Q:Fin 3→K) (h2:(2:K)≠0)
    (hind:independent P Q)
    (hreg:∀ w:K×K,w≠0→¬(q P w=0∧q Q w=0)):disc P Q≠0:=by
  intro hdisc
  by_cases hd:det Q=0
  · have hm:mixed P Q=0:=by
      unfold disc at hdisc
      rw [hd,mul_zero,sub_zero] at hdisc
      exact eq_zero_of_pow_eq_zero hdisc
    have hQ:Q≠0:=by
      intro h
      exact one_ne_zero (hind 0 1 (by simp [h])).2
    have hM:mixed Q P=0:=by
      unfold mixed at hm ⊢
      linear_combination hm
    obtain ⟨w,hw,hQw,hPw⟩:=singular_tangent_common Q P hQ hd hM
    exact hreg w hw ⟨hPw,hQw⟩
  · let r:K:=-(mixed P Q)/(2*det Q)
    have hr:r*(2*det Q)=-(mixed P Q):=by unfold r; exact div_mul_cancel₀ _ (mul_ne_zero h2 hd)
    have hr2:2*r*det Q=-(mixed P Q):=by linear_combination hr
    have hM:mixed (P+r•Q) Q=0:=by rw [mixed_add_smul,hr2,add_neg_cancel]
    have hD:det (P+r•Q)=0:=by
      rw [det_add_smul]
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h2) hd)
      unfold disc at hdisc
      have hs:=congrArg (fun x:K=>r*x) hr
      linear_combination -hdisc+(mixed P Q)*hr+2*(det Q)*hs
    have hR:P+r•Q≠0:=by
      intro h
      exact one_ne_zero (hind 1 r (by simpa using h)).1
    obtain ⟨w,hw,hRw,hQw⟩:=singular_tangent_common (P+r•Q) Q hR hD hM
    have hPw:q P w=0:=by rw [q_add_smul,hQw,mul_zero,add_zero] at hRw; exact hRw
    exact hreg w hw ⟨hPw,hQw⟩

/-- In the nonsingular endpoint chart, if the determinant discriminant
is square, the two distinct singular directions are explicit; if not,
no rational singular member occurs. -/
theorem singular_pencil_split (P Q:Fin 3→K) (h2:(2:K)≠0) (hd:det Q≠0)
    (hdisc:disc P Q≠0) (hs:IsSquare (disc P Q)):
    ∃ r s:K,r≠s∧det (P+r•Q)=0∧det (P+s•Q)=0:=by
  obtain ⟨d,hh⟩:=hs
  have hd0:d≠0:=by intro h; apply hdisc; simpa [h] using hh
  let r:=(-mixed P Q+d)/(2*det Q)
  let s:=(-mixed P Q-d)/(2*det Q)
  have hr:r*(2*det Q)=(-mixed P Q+d):=by unfold r; exact div_mul_cancel₀ _ (mul_ne_zero h2 hd)
  have hs:s*(2*det Q)=(-mixed P Q-d):=by unfold s; exact div_mul_cancel₀ _ (mul_ne_zero h2 hd)
  have hrs:r≠s:=by
    intro he
    rw [he] at hr
    have h:2*d=0:=by linear_combination hs-hr
    exact (mul_ne_zero h2 hd0) h
  have hr0:det (P+r•Q)=0:=by
    rw [det_add_smul]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h2) hd)
    unfold disc at hh
    have hsq:=congrArg (fun x:K=>x^2) hr
    linear_combination hsq-hh+2*(mixed P Q)*hr
  have hs0:det (P+s•Q)=0:=by
    rw [det_add_smul]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h2) hd)
    unfold disc at hh
    have hsq:=congrArg (fun x:K=>x^2) hs
    linear_combination hsq-hh+2*(mixed P Q)*hs
  exact ⟨r,s,hrs,hr0,hs0⟩

theorem singular_pencil_nonsplit (P Q:Fin 3→K) (hdisc:¬IsSquare (disc P Q)):
    ∀ r:K,det (P+r•Q)≠0:=by
  intro r h
  apply hdisc
  refine ⟨2*det Q*r+mixed P Q,?_⟩
  rw [det_add_smul] at h
  unfold disc
  linear_combination -4*det Q*h

end Green68QuadraticNormalPencilDiscriminant
end

-- Extracted module QuadraticPencilTwoNormalForms; original source SHA256 a37b1057ddc46a89e8d2427e9abb629cee2f06a80c3d57d01e1f0b749ec8289e
section

open scoped Classical
namespace Green68QuadraticPencilTwoNormalForms
open Green68IndependentQuadraticNormal Green68HoleConicLines Green68QuadraticNormalPencilDiscriminant

variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def mat2 (a b c d:K) (hd:a*d-b*c≠0):(K×K)≃ₗ[K] (K×K) where
  toFun v:=(a*v.1+b*v.2,c*v.1+d*v.2)
  invFun w:=((d*w.1-b*w.2)/(a*d-b*c),(-c*w.1+a*w.2)/(a*d-b*c))
  left_inv v:=by
    apply Prod.ext
    · change (d*(a*v.1+b*v.2)-b*(c*v.1+d*v.2))/(a*d-b*c)=v.1
      exact (div_eq_iff hd).2 (by ring)
    · change (-c*(a*v.1+b*v.2)+a*(c*v.1+d*v.2))/(a*d-b*c)=v.2
      exact (div_eq_iff hd).2 (by ring)
  right_inv w:=by
    apply Prod.ext
    · change a*((d*w.1-b*w.2)/(a*d-b*c))+b*((-c*w.1+a*w.2)/(a*d-b*c))=w.1
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      exact (div_eq_iff hd).2 (by ring)
    · change c*((d*w.1-b*w.2)/(a*d-b*c))+d*((-c*w.1+a*w.2)/(a*d-b*c))=w.2
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      exact (div_eq_iff hd).2 (by ring)
  map_add' v w:=by
    apply Prod.ext <;> simp <;> ring
  map_smul' s v:=by
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring

private def splitModel (v:K×K):K×K:=(v.1^2,v.2^2)
private def normModel (d:K) (v:K×K):K×K:=(v.1^2+d*v.2^2,2*v.1*v.2)

theorem q_zero_coeff (C:Fin 3→K) (h2:(2:K)≠0) (hq:∀ v:K×K,q C v=0):C=0:=by
  have h0:C 0=0:=by simpa [q,quad] using hq (1,0)
  have h2':C 2=0:=by simpa [q,quad] using hq (0,1)
  have h1:2*C 1=0:=by simpa [q,quad,h0,h2'] using hq (1,1)
  have h1':C 1=0:=(mul_eq_zero.mp h1).resolve_left h2
  funext i
  fin_cases i <;> simp [h0,h1',h2']

theorem q_lin (P Q:Fin 3→K) (a b:K) (v:K×K):
    q (a•P+b•Q) v=a*q P v+b*q Q v:=by
  simp [q,quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Linear combinations preserving two independent leading forms have
an invertible coefficient matrix. -/
theorem output_det_ne (P Q:Fin 3→K) (hind:independent P Q) (h2:(2:K)≠0)
    (B:(K×K)≃ₗ[K] (K×K)) (F G:K×K→K) (a b c d:K)
    (hP:∀ v,q P (B v)=a*F v+b*G v)
    (hQ:∀ v,q Q (B v)=c*F v+d*G v):a*d-b*c≠0:=by
  intro hdet
  have hz (x y:K) (h1:x*a+y*c=0) (h2':x*b+y*d=0):x•P+y•Q=0:=by
    apply q_zero_coeff _ h2
    intro w
    obtain ⟨v,rfl⟩:=B.surjective w
    rw [q_lin,hP,hQ]
    linear_combination F v*h1+G v*h2'
  have ha:=hind (-c) a (hz (-c) a (by ring) (by linear_combination hdet))
  have hb:=hind d (-b) (hz d (-b) (by linear_combination hdet) (by ring))
  have hP0:P=0:=by
    apply q_zero_coeff _ h2
    intro w
    obtain ⟨v,rfl⟩:=B.surjective w
    have h:=hP v
    have ha0:a=0:=ha.2
    have hb0:b=0:=neg_eq_zero.mp hb.2
    simpa [ha0,hb0] using h
  exact one_ne_zero (hind 1 0 (by simp [hP0])).1

private def r0 (P Q:Fin 3→K):K:=P 1*Q 2-P 2*Q 1
private def r1 (P Q:Fin 3→K):K:=P 2*Q 0-P 0*Q 2
private def r2 (P Q:Fin 3→K):K:=P 0*Q 1-P 1*Q 0

theorem annihP (P Q:Fin 3→K):r0 P Q*P 0+r1 P Q*P 1+r2 P Q*P 2=0:=by
  simp [r0,r1,r2]; ring
theorem annihQ (P Q:Fin 3→K):r0 P Q*Q 0+r1 P Q*Q 1+r2 P Q*Q 2=0:=by
  simp [r0,r1,r2]; ring

theorem annih_disc (P Q:Fin 3→K):disc P Q=(r1 P Q)^2-4*r0 P Q*r2 P Q:=by
  simp [disc,mixed,det,r0,r1,r2]; ring

private def shear2 (h:K):(K×K)≃ₗ[K] (K×K):=mat2 1 0 h 1 (by simp)
private def swap2 :(K×K)≃ₗ[K] (K×K):=mat2 0 1 1 0 (by simp)

private def shiftCoeff (C:Fin 3→K) (h:K):K:=C 0+2*h*C 1+h^2*C 2
private def shiftMixed (C:Fin 3→K) (h:K):K:=C 1+h*C 2

theorem shift_coeff_eval (C:Fin 3→K) (h v₀ v₁:K):
    q C (shear2 h (v₀,v₁))=
      shiftCoeff C h*v₀^2+2*shiftMixed C h*v₀*v₁+C 2*v₁^2:=by
  simp [q,quad,shear2,mat2,shiftCoeff,shiftMixed]
  ring

/-- An annihilating coefficient functional with nonzero first entry
can be diagonalized by the same base shear for the entire pencil. -/
theorem annih_shear (h2:(2:K)≠0) (A B C:K) (hA:A≠0) (hdisc:B^2-4*A*C≠0):
    ∃ h d:K,d≠0∧∀ V:Fin 3→K,A*V 0+B*V 1+C*V 2=0→
      ∀ v:K×K,q V (shear2 h v)=shiftCoeff V h*(normModel d v).1+
        shiftMixed V h*(normModel d v).2:=by
  let h:=B/(2*A)
  let k:=C-B*h+A*h^2
  have hh:h*(2*A)=B:=by unfold h; exact div_mul_cancel₀ _ (mul_ne_zero h2 hA)
  have hk:4*A*k=-(B^2-4*A*C):=by
    have hs:=congrArg (fun x:K=>h*x) hh
    unfold k
    linear_combination -B*hh+2*A*hs
  have hk0:k≠0:=by
    intro hz
    rw [hz,mul_zero] at hk
    exact hdisc (neg_eq_zero.mp hk.symm)
  let d:= -A/k
  have hd:d≠0:=div_ne_zero (neg_ne_zero.mpr hA) hk0
  refine ⟨h,d,hd,?_⟩
  intro V hv v
  have hRel:A*shiftCoeff V h+k*V 2=0:=by
    unfold shiftCoeff k
    linear_combination hv+V 1*hh+h*V 2*hh
  have hC:V 2=d*shiftCoeff V h:=by
    unfold d
    apply mul_left_cancel₀ hk0
    field_simp [hk0]
    linear_combination hRel
  obtain ⟨x,y⟩:=v
  rw [shift_coeff_eval,hC]
  simp [normModel]
  ring

private def swapCoeff (C:Fin 3→K):Fin 3→K:=![C 2,C 1,C 0]
theorem q_swap (C:Fin 3→K) (v:K×K):q (swapCoeff C) v=q C (swap2 v):=by
  simp [swapCoeff,q,quad,swap2,mat2]
  ring

/-- First normalization: use only parameter and height GL2 maps.
The resulting graph is either the split product parabola or a
quadratic norm-model graph with a nonzero coefficient d. -/
theorem regular_initial_normal_form (P Q:Fin 3→K) (hind:independent P Q)
    (h2:(2:K)≠0) (hreg:∀ w:K×K,w≠0→¬(q P w=0∧q Q w=0)):
    (∃ (B O:(K×K)≃ₗ[K] (K×K)),∀ v,(q P (B v),q Q (B v))=O (splitModel v)) ∨
    (∃ (d:K) (B O:(K×K)≃ₗ[K] (K×K)),d≠0∧∀ v,(q P (B v),q Q (B v))=O (normModel d v)):=by
  have hd:=regular_discriminant_ne P Q h2 hind hreg
  rw [annih_disc] at hd
  by_cases h0:r0 P Q≠0
  · right
    obtain ⟨h,d,hd0,hv⟩:=annih_shear h2 (r0 P Q) (r1 P Q) (r2 P Q) h0 hd
    let B:=shear2 h
    let a:=shiftCoeff P h
    let b:=shiftMixed P h
    let c:=shiftCoeff Q h
    let e:=shiftMixed Q h
    have hP:∀ v,q P (B v)=a*(normModel d v).1+b*(normModel d v).2:=hv P (annihP P Q)
    have hQ:∀ v,q Q (B v)=c*(normModel d v).1+e*(normModel d v).2:=hv Q (annihQ P Q)
    have hdet:=output_det_ne P Q hind h2 B (fun v=>(normModel d v).1) (fun v=>(normModel d v).2) a b c e hP hQ
    refine ⟨d,B,mat2 a b c e hdet,hd0,?_⟩
    intro v
    exact Prod.ext (hP v) (hQ v)
  · by_cases h2':r2 P Q≠0
    · right
      have hd':(r1 P Q)^2-4*r2 P Q*r0 P Q≠0:=by
        intro h; apply hd; linear_combination h
      obtain ⟨h,d,hd0,hv⟩:=annih_shear h2 (r2 P Q) (r1 P Q) (r0 P Q) h2' hd'
      let B:=(shear2 h).trans (swap2 : (K×K)≃ₗ[K] (K×K))
      let a:=shiftCoeff (swapCoeff P) h
      let b:=shiftMixed (swapCoeff P) h
      let c:=shiftCoeff (swapCoeff Q) h
      let e:=shiftMixed (swapCoeff Q) h
      have hP:∀ v,q P (B v)=a*(normModel d v).1+b*(normModel d v).2:=by
        intro v
        change q P (swap2 (shear2 h v))=_
        rw [←q_swap]
        apply hv
        simp [swapCoeff]; linear_combination annihP P Q
      have hQ:∀ v,q Q (B v)=c*(normModel d v).1+e*(normModel d v).2:=by
        intro v
        change q Q (swap2 (shear2 h v))=_
        rw [←q_swap]
        apply hv
        simp [swapCoeff]; linear_combination annihQ P Q
      have hdet:=output_det_ne P Q hind h2 B (fun v=>(normModel d v).1) (fun v=>(normModel d v).2) a b c e hP hQ
      refine ⟨d,B,mat2 a b c e hdet,hd0,?_⟩
      intro v
      exact Prod.ext (hP v) (hQ v)
    · left
      push_neg at h0 h2'
      have hr1:r1 P Q≠0:=by intro h; exact hd (by simp [h0,h2',h])
      have hp0:r1 P Q*P 1=0:=by simpa [h0,h2'] using annihP P Q
      have hq0:r1 P Q*Q 1=0:=by simpa [h0,h2'] using annihQ P Q
      have hp1:P 1=0:=(mul_eq_zero.mp hp0).resolve_left hr1
      have hq1:Q 1=0:=(mul_eq_zero.mp hq0).resolve_left hr1
      let B:(K×K)≃ₗ[K] (K×K):=LinearEquiv.refl K _
      have hP:∀ v,q P (B v)=P 0*(splitModel v).1+P 2*(splitModel v).2:=by
        intro v; simp [B,q,quad,splitModel,hp1]
      have hQ:∀ v,q Q (B v)=Q 0*(splitModel v).1+Q 2*(splitModel v).2:=by
        intro v; simp [B,q,quad,splitModel,hq1]
      have hdet:=output_det_ne P Q hind h2 B (fun v=>(splitModel v).1) (fun v=>(splitModel v).2) (P 0) (P 2) (Q 0) (Q 2) hP hQ
      exact ⟨B,mat2 (P 0) (P 2) (Q 0) (Q 2) hdet,fun v=>Prod.ext (hP v) (hQ v)⟩

/-- A square coefficient norm-model is exactly the split product
parabola, after a further invertible base/height transformation. -/
theorem norm_square_split (d:K) (hd:d≠0) (h2:(2:K)≠0) (hs:IsSquare d):
    ∃ (B O:(K×K)≃ₗ[K] (K×K)),∀ v,normModel d (B v)=O (splitModel v):=by
  obtain ⟨s,hds⟩:=hs
  have hs0:s≠0:=by intro h; apply hd; simpa [h] using hds
  have hdet1:(1:K)*(-1/s)-1*(1/s)≠0:=by
    intro h
    have hh:2/s=0:=by linear_combination -h
    exact div_ne_zero h2 hs0 hh
  have hdet2:(2:K)*(-2/s)-2*(2/s)≠0:=by
    intro h
    have hh:2*(2*(2/s))=0:=by linear_combination -h
    exact mul_ne_zero h2 (mul_ne_zero h2 (div_ne_zero h2 hs0)) hh
  refine ⟨mat2 1 1 (1/s) (-1/s) hdet1,mat2 2 2 (2/s) (-2/s) hdet2,?_⟩
  intro v
  apply Prod.ext
  · simp [mat2,normModel,splitModel,hds]
    field_simp [hs0]
    ring
  · simp [mat2,normModel,splitModel]
    field_simp [hs0]
    ring

/-- Complete two-model normalization of an independent regular pair.
The nonsplit model uses a nonsquare d; output and base maps are both
linear equivalences and no points are removed. -/
theorem regular_two_normal_forms (P Q:Fin 3→K) (hind:independent P Q)
    (h2:(2:K)≠0) (hreg:∀ w:K×K,w≠0→¬(q P w=0∧q Q w=0)):
    (∃ (B O:(K×K)≃ₗ[K] (K×K)),∀ v,(q P (B v),q Q (B v))=O (splitModel v)) ∨
    (∃ (d:K) (B O:(K×K)≃ₗ[K] (K×K)),¬IsSquare d∧∀ v,(q P (B v),q Q (B v))=O (normModel d v)):=by
  obtain h|h:=regular_initial_normal_form P Q hind h2 hreg
  · exact Or.inl h
  · obtain ⟨d,B,O,hd,h⟩:=h
    by_cases hs:IsSquare d
    · obtain ⟨S,R,hr⟩:=norm_square_split d hd h2 hs
      refine Or.inl ⟨S.trans B,R.trans O,?_⟩
      intro v
      change (q P (B (S v)),q Q (B (S v)))=O (R (splitModel v))
      rw [h,hr]
    · exact Or.inr ⟨d,B,O,hs,h⟩

end Green68QuadraticPencilTwoNormalForms
end

-- Extracted module ProjectiveRegularCanonicalTransport; original source SHA256 136fb8b0e915f314d4dc9ae089f7c05e31f3d1131713d84eb5efedd3ae2baed3
section

namespace Green68ProjectiveRegularCanonicalTransport
private abbrev Plane (p:ℕ):=ZMod p×ZMod p
end Green68ProjectiveRegularCanonicalTransport
end

-- Extracted module CanonicalTwoQuadraticIntersections; original source SHA256 8116d49e18e5da3728668d50784d885c7e94c4a20cf52985bc729199d96dddd1
section

open Finset Polynomial
open scoped Classical
namespace Green68CanonicalTwoQuadraticIntersections
open Green68IndependentQuadraticNormal Green68QuadraticPencilTwoNormalForms
open Green68ProjectiveRegularCanonicalTransport Green68HoleConicLines

variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem poly_bound (T:Finset K) (F:Polynomial K) (hF:F≠0)
    (hT:∀ x∈T,F.eval x=0):T.card ≤ F.natDegree:=by
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  exact (Polynomial.mem_roots hF).2 (hT x hx)

theorem quadratic_roots_le_two (T:Finset K) (a b c:K) (ha:a≠0)
    (hT:∀ x∈T,a*x^2+b*x+c=0):T.card ≤ 2:=by
  let F:Polynomial K:=C a*X^2+C b*X+C c
  have hd:F.natDegree ≤ 2:=by unfold F; compute_degree
  have hcoeff:F.coeff 2=a:=by
    simp [F,coeff_add,coeff_mul_X_pow,coeff_mul_X]
  have hF:F≠0:=by
    intro hh
    rw [hh,coeff_zero] at hcoeff
    exact ha hcoeff.symm
  exact (poly_bound T F hF (fun x hx=>by simpa [F] using hT x hx)).trans hd

/-- Two affine output constraints on the split product parabola
have at most four simultaneous parameter solutions, with no
genericity assumption on the affine terms. -/
theorem split_two_affine_card (T:Finset (K×K)) (a b c d e f:K)
    (hT:∀ v∈T,v.1^2=a*v.1+b*v.2+c∧v.2^2=d*v.1+e*v.2+f):T.card ≤ 4:=by
  classical
  by_cases hb:b=0
  · let Xs:=T.image Prod.fst
    have hx:Xs.card ≤ 2:=by
      apply quadratic_roots_le_two Xs 1 (-a) (-c) one_ne_zero
      intro x hx
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hx
      have h: v.1^2=a*v.1+c:=by simpa [hb] using (hT v hv).1
      linear_combination h
    have hfib (x:K):(T.filter fun v=>v.1=x).card ≤ 2:=by
      let S:=T.filter fun v=>v.1=x
      let Y:=S.image Prod.snd
      have hcard:Y.card=S.card:=card_image_of_injOn (by
        intro v hv w hw he
        exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) he)
      rw [←hcard]
      apply quadratic_roots_le_two Y 1 (-e) (-(d*x+f)) one_ne_zero
      intro y hy
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
      have h: v.2^2=d*x+e*v.2+f:=by
        simpa [(mem_filter.mp hv).2] using (hT v (mem_filter.mp hv).1).2
      linear_combination h
    calc
      T.card=∑ x∈Xs,(T.filter fun v=>v.1=x).card:=
        card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=T) (t:=Xs) (fun v hv=>mem_image_of_mem _ hv)
      _ ≤ ∑ _x∈Xs,2:=sum_le_sum fun x _=>hfib x
      _=2*Xs.card:=by simp [mul_comm]
      _ ≤ 4:=by omega
  · let F:Polynomial K:=X^2-C a*X-C c
    let G:Polynomial K:=C (b*e)*F+C (b^2*d)*X+C (b^2*f)
    let R:=F^2-G
    have hFn:F.natDegree=2:=by unfold F; compute_degree!
    have hFd:F≠0:=by intro h; rw [h] at hFn; simp at hFn
    have hG:G.natDegree ≤ 2:=by dsimp [G,F]; compute_degree
    have hpow:(F^2).natDegree=4:=by rw [natDegree_pow,hFn]
    have hR:R≠0:=by
      intro h
      have hh:F^2=G:=sub_eq_zero.mp h
      rw [hh] at hpow
      omega
    have hRd:R.natDegree ≤ 4:=by dsimp [R,G,F]; compute_degree
    let S:=T.image Prod.fst
    have hcard:S.card=T.card:=card_image_of_injOn (by
      intro v hv w hw he
      have hv1: b*v.2=v.1^2-a*v.1-c:=by linear_combination -(hT v hv).1
      have hw1: b*w.2=w.1^2-a*w.1-c:=by linear_combination -(hT w hw).1
      rw [he] at hv1
      exact Prod.ext he (mul_left_cancel₀ hb (hv1.trans hw1.symm)))
    rw [←hcard]
    apply (poly_bound S R hR ?_).trans hRd
    intro x hx
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hx
    have hF:F.eval v.1=b*v.2:=by
      dsimp [F]
      simp only [eval_sub,eval_mul,eval_pow,eval_C,eval_X]
      linear_combination (hT v hv).1
    dsimp [R,G]
    simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    rw [hF]
    linear_combination b^2*(hT v hv).2

/-- The nonsplit square-map graph has the same four-point transversal
bound. The second affine equation is a translated product; its
zero-constant case is handled as the union of two lines. -/
theorem nonsplit_two_affine_card (T:Finset (K×K)) (D a b c d e f:K)
    (h2:(2:K)≠0) (hD:D≠0)
    (hT:∀ v∈T,v.1^2+D*v.2^2=a*v.1+b*v.2+c∧2*v.1*v.2=d*v.1+e*v.2+f):
    T.card ≤ 4:=by
  classical
  by_cases hprod:2*f+d*e=0
  · let x₀:=e/2
    let y₀:=d/2
    let S:=T.filter fun v=>v.1=x₀
    let W:=T.filter fun v=>v.2=y₀
    have hcover:T⊆S∪W:=by
      intro v hv
      have hp:(2*v.1-e)*(2*v.2-d)=0:=by
        linear_combination 2*(hT v hv).2+hprod
      rcases mul_eq_zero.mp hp with hh|hh
      · have hx:v.1=x₀:=by
          unfold x₀
          exact (eq_div_iff h2).2 (by linear_combination hh)
        exact mem_union_left _ (mem_filter.mpr ⟨hv,hx⟩)
      · have hy:v.2=y₀:=by
          unfold y₀
          exact (eq_div_iff h2).2 (by linear_combination hh)
        exact mem_union_right _ (mem_filter.mpr ⟨hv,hy⟩)
    have hS:S.card ≤ 2:=by
      let Y:=S.image Prod.snd
      have hcard:Y.card=S.card:=card_image_of_injOn (by
        intro v hv w hw he
        exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) he)
      rw [←hcard]
      apply quadratic_roots_le_two Y D (-b) (x₀^2-a*x₀-c) hD
      intro y hy
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
      have h:x₀^2+D*v.2^2=a*x₀+b*v.2+c:=by
        simpa [(mem_filter.mp hv).2] using (hT v (mem_filter.mp hv).1).1
      linear_combination h
    have hW:W.card ≤ 2:=by
      let Xs:=W.image Prod.fst
      have hcard:Xs.card=W.card:=card_image_of_injOn (by
        intro v hv w hw he
        exact Prod.ext he ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm))
      rw [←hcard]
      apply quadratic_roots_le_two Xs 1 (-a) (D*y₀^2-b*y₀-c) one_ne_zero
      intro x hx
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hx
      have h:v.1^2+D*y₀^2=a*v.1+b*y₀+c:=by
        simpa [(mem_filter.mp hv).2] using (hT v (mem_filter.mp hv).1).1
      linear_combination h
    exact (card_le_card hcover).trans ((card_union_le S W).trans (by omega))
  · have hden (v:K×K) (hv:v∈T):2*v.1-e≠0:=by
      intro h
      have hh:d*v.1+f=0:=by linear_combination -(hT v hv).2+v.2*h
      apply hprod
      linear_combination 2*hh-d*h
    let F:Polynomial K:=X^2-C a*X-C c
    let G:Polynomial K:=C 2*X-C e
    let N:Polynomial K:=C d*X+C f
    let H:=C D*N^2-C b*N*G
    let R:=F*G^2+H
    have hFd:F.natDegree=2:=by unfold F; compute_degree!
    have hGd:G.natDegree=1:=by unfold G; compute_degree!
    have hF:F≠0:=by intro h; rw [h] at hFd; simp at hFd
    have hG:G≠0:=by intro h; rw [h] at hGd; simp at hGd
    have hH:H.natDegree ≤ 2:=by dsimp [H,N,G]; compute_degree
    have hFG:(F*G^2).natDegree=4:=by rw [natDegree_mul hF (pow_ne_zero _ hG),natDegree_pow,hFd,hGd]
    have hR:R≠0:=by
      intro h
      have hh:F*G^2=-H:=eq_neg_of_add_eq_zero_left h
      rw [hh,natDegree_neg] at hFG
      omega
    have hRd:R.natDegree ≤ 4:=by dsimp [R,F,G,H,N]; compute_degree
    let S:=T.image Prod.fst
    have hcard:S.card=T.card:=card_image_of_injOn (by
      intro v hv w hw he
      have hv1:(2*v.1-e)*v.2=d*v.1+f:=by linear_combination (hT v hv).2
      have hw1:(2*w.1-e)*w.2=d*w.1+f:=by linear_combination (hT w hw).2
      rw [←he] at hw1
      exact Prod.ext he (mul_left_cancel₀ (hden v hv) (hv1.trans hw1.symm)))
    rw [←hcard]
    apply (poly_bound S R hR ?_).trans hRd
    intro x hx
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hx
    have hN:N.eval v.1=(G.eval v.1)*v.2:=by
      simp [N,G]
      linear_combination -(hT v hv).2
    have hFv:F.eval v.1=v.1^2-a*v.1-c:=by simp [F]
    dsimp [R,H]
    simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_C]
    rw [hN,hFv]
    linear_combination ((G.eval v.1)^2)*(hT v hv).1

end Green68CanonicalTwoQuadraticIntersections
end

-- Extracted module RegularQuadraticPlaneIntersections; original source SHA256 d18c7d3e7cfaaba82e8fcbae4c30aecf1693a59ebde73d3d5e482e5219752675
section

open Finset Submodule
open scoped Classical
namespace Green68RegularQuadraticPlaneIntersections
open Green68IndependentQuadraticNormal Green68QuadraticPencilTwoNormalForms
open Green68CanonicalTwoQuadraticIntersections Green68ProjectiveRegularCanonicalTransport
open Green68MaximalActualThinBand
open Green68ActualAffineSliceNarrow

section Generic
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def heightLin (a b d e:K):(K×K)→ₗ[K] (K×K) where
  toFun v:=(a*v.1+b*v.2,d*v.1+e*v.2)
  map_add' u v:=by apply Prod.ext <;> simp <;> ring
  map_smul' s v:=by apply Prod.ext <;> simp [smul_eq_mul] <;> ring

theorem linear_form_coords (J:(K×K)→ₗ[K] (K×K)) (v:K×K):
    J v=v.1•J (1,0)+v.2•J (0,1):=by
  have h:v=v.1•(1,0)+v.2•(0,1):=by apply Prod.ext <;> simp [smul_eq_mul]
  rw [←map_smul,←map_smul,←map_add,←h]

/-- Reparametrization of the two affine output constraints, preserving
the finite solution-set cardinality exactly. -/
theorem affine_constraints_transport (P Q:Fin 3→K) (T:Finset (K×K))
    (a b c d e f:K)
    (hT:∀ v∈T,q P v=a*v.1+b*v.2+c∧q Q v=d*v.1+e*v.2+f)
    (B O:(K×K)≃ₗ[K] (K×K)) (F:K×K→K×K)
    (hmodel:∀ v,(q P (B v),q Q (B v))=O (F v)):
    ∃ (W:Finset (K×K)) (a' b' c' d' e' f':K),W.card=T.card ∧
      ∀ v∈W,(F v).1=a'*v.1+b'*v.2+c' ∧ (F v).2=d'*v.1+e'*v.2+f':=by
  classical
  let J:=O.symm.toLinearMap.comp ((heightLin a b d e).comp B.toLinearMap)
  let W:=T.map B.symm.toEmbedding
  let cst:=O.symm (c,f)
  refine ⟨W,(J (1,0)).1,(J (0,1)).1,cst.1,(J (1,0)).2,(J (0,1)).2,cst.2,by simp [W],?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩:=mem_map.mp hv
  have hh:=hmodel (B.symm w)
  rw [LinearEquiv.apply_symm_apply] at hh
  have hpair:(q P w,q Q w)=heightLin a b d e w+(c,f):=Prod.ext (hT w hw).1 (hT w hw).2
  rw [hpair] at hh
  have hpre:=congrArg O.symm hh
  rw [map_add,LinearEquiv.symm_apply_apply] at hpre
  have he:F (B.symm w)=J (B.symm w)+cst:=by
    have hJ:J (B.symm w)=O.symm (heightLin a b d e w):=by
      simp [J,LinearMap.comp_apply]
    rw [hJ]
    exact hpre.symm
  change (F (B.symm w)).1=(J (1,0)).1*(B.symm w).1+(J (0,1)).1*(B.symm w).2+cst.1 ∧
    (F (B.symm w)).2=(J (1,0)).2*(B.symm w).1+(J (0,1)).2*(B.symm w).2+cst.2
  rw [he,linear_form_coords J (B.symm w)]
  constructor <;> simp [smul_eq_mul] <;> ring

/-- General regular binary pair: a graph plane transverse to the
parameter plane contains at most four graph points. This includes
both split and nonsplit leading pencils and arbitrary affine
coefficients on the two constraints. -/
theorem regular_two_affine_card (P Q:Fin 3→K) (hind:independent P Q)
    (h2:(2:K)≠0) (hreg:∀ w:K×K,w≠0→¬(q P w=0∧q Q w=0))
    (T:Finset (K×K)) (a b c d e f:K)
    (hT:∀ v∈T,q P v=a*v.1+b*v.2+c∧q Q v=d*v.1+e*v.2+f):
    T.card ≤ 4:=by
  obtain h|h:=regular_two_normal_forms P Q hind h2 hreg
  · obtain ⟨B,O,hmodel⟩:=h
    obtain ⟨W,a',b',c',d',e',f',hW,hf⟩:=
      affine_constraints_transport P Q T a b c d e f hT B O splitModel hmodel
    rw [←hW]
    exact split_two_affine_card W a' b' c' d' e' f' hf
  · obtain ⟨D,B,O,hD,hmodel⟩:=h
    obtain ⟨W,a',b',c',d',e',f',hW,hf⟩:=
      affine_constraints_transport P Q T a b c d e f hT B O (normModel D) hmodel
    rw [←hW]
    have hD0:D≠0:=by intro h; exact hD ⟨0,by simp [h]⟩
    exact nonsplit_two_affine_card W D a' b' c' d' e' f' h2 hD0 hf

end Generic
end Green68RegularQuadraticPlaneIntersections
end

-- Extracted module AveragePacking; original source SHA256 604416e64c8496322c0257d4a813528afa351eb98c48beff3f0c9618d07f057e
section

open Finset BigOperators
namespace Green68HolePacking
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- The same packing bound when only the *average* cardinality
of the root sets is known; individual sets may be much smaller. -/
theorem packing_average (H : Finset α) (F : Finset ι) (S : ι→Finset α)
    (r M L : ℤ) (hr : 0 ≤ r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsub : ∀ i∈F, S i⊆H)
    (hcard : ∀ i∈F, ((S i).card:ℤ) ≤ M)
    (hlo : (F.card:ℤ)*r ≤ ∑ i∈F,((S i).card:ℤ))
    (hinter : ∀ i∈F,∀ j∈F,i≠j→ ((S i∩S j).card:ℤ) ≤ L) :
    (F.card:ℤ)*(r^2-L*(H.card:ℤ)) ≤ (H.card:ℤ)*M := by
  classical
  let N := (F.card:ℤ)
  let m := (H.card:ℤ)
  let d := fun x => ∑ i∈F,inc S i x
  have n0 : 0 ≤ N := by positivity
  have m0 : 0 ≤ m := by positivity
  have h1 : N*r ≤ ∑ x∈H,d x := by
    unfold d
    rw [sum_comm]
    have he : (∑ i∈F,∑ x∈H,inc S i x) = ∑ i∈F,((S i).card:ℤ) := by
      apply sum_congr rfl
      intro i hi
      exact sum_inc H S i (hsub i hi)
    rw [he]
    exact hlo
  have h2 : ∑ x∈H, d x^2 ≤ N*(M+L*N) := by
    have he : (∑ x∈H, d x^2) =
        ∑ i∈F,∑ j∈F,∑ x∈H,inc S i x*inc S j x := by
      calc
        _ = ∑ x∈H,∑ i∈F,∑ j∈F,inc S i x*inc S j x := by
          apply sum_congr rfl
          intro x hx
          unfold d
          rw [pow_two,sum_mul]
          apply sum_congr rfl
          intro i hi
          rw [mul_sum]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro i hi
          rw [sum_comm]
    rw [he]
    calc
      _ ≤ ∑ i∈F,∑ j∈F,((if i=j then M else 0)+L) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        rw [sum_inc_pair H S i j (hsub i hi) (hsub j hj)]
        by_cases e : i=j
        · subst j
          simp only [inter_self,if_true]
          linarith [hcard i hi]
        · rw [if_neg e,zero_add]
          exact hinter i hi j hj e
      _ = _ := by
        simp [sum_add_distrib,N,add_comm,add_left_comm,mul_comm] <;> ring
  have cs := sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℤ)) d
  have hc : (∑ x∈H, d x)^2 ≤ m*(∑ x∈H,d x^2) := by
    simpa [m] using cs
  have hn : (N*r)^2 ≤ (∑ x∈H,d x)^2 := by
    nlinarith [mul_nonneg n0 hr, mul_nonneg
      (show 0 ≤ (∑ x∈H,d x)-N*r by linarith)
      (show 0 ≤ (∑ x∈H,d x)+N*r by nlinarith [mul_nonneg n0 hr])]
  have hu := hn.trans (hc.trans (mul_le_mul_of_nonneg_left h2 m0))
  by_cases hN : N=0
  · change N*(r^2-L*m) ≤ m*M
    rw [hN,zero_mul]
    positivity
  have hNpos : 0 < N := lt_of_le_of_ne n0 (Ne.symm hN)
  have hm : N*(N*(r^2-L*m)) ≤ N*(m*M) := by nlinarith
  exact le_of_mul_le_mul_left hm hNpos


end Green68HolePacking
end

-- Extracted module ActualIndependentQuadraticHolePacking; original source SHA256 c97fe085cba7d70eebbe5f2a97ae9e74dbef2b808bed5a76f7bbb16c064e57e8
section

open Finset
open scoped Classical
namespace Green68ActualIndependentQuadraticHolePacking
open Green68MaximalActualThinBand Green68AnchoredDirectionCapCore
open Green68ActualProductHolePacking Green68IndependentQuadraticNormal
open Green68HoleConicLines Green68ActualProductParabolaCap

variable (p:ℕ) [Fact p.Prime]

private def normal (P Q:Fin 3→ZMod p) (v:ZMod p×ZMod p):FormP p :=
  (![v.1,q P v,v.2,q Q v],1)
private noncomputable def C (P Q:Fin 3→ZMod p) (x:Point p):Fin 3→ZMod p:=P+ratio p x • Q
private noncomputable def normCentre (P Q:Fin 3→ZMod p) (x:Point p):ZMod p×ZMod p:=
  shiftCentre (C p P Q x) (linA p x) (linB p x)
private noncomputable def radius (P Q:Fin 3→ZMod p) (x:Point p):ZMod p:=
  q (C p P Q x) (normCentre p P Q x)-const p x

private noncomputable def roots (P Q:Fin 3→ZMod p) (x:Point p):Finset (ZMod p×ZMod p):=
  univ.filter fun v=>(∑ i:Fin 4,(normal p P Q v).1 i*x i)+(normal p P Q v).2=0

theorem root_subset_holes (P Q:Fin 3→ZMod p) (A:Finset (Point p))
    (U:Finset (ZMod p×ZMod p)) (hU:∀ a∈U,hits p A (normal p P Q a)=0)
    (x:Point p) (hx:x∈A):roots p P Q x⊆univ\U:=by
  intro v hv
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hu
  have hh:x∈A.filter (fun x=>(∑ i:Fin 4,(normal p P Q v).1 i*x i)+(normal p P Q v).2=0):=
    mem_filter.mpr ⟨hx,(mem_filter.mp hv).2⟩
  have hpos:0 < hits p A (normal p P Q v):=card_pos.mpr ⟨x,hh⟩
  rw [hU v hu] at hpos
  omega

theorem normalized_eval (P Q:Fin 3→ZMod p) (x:Point p) (hx:x 1≠0)
    (v:ZMod p×ZMod p):
    (v∈roots p P Q x) ↔
      q (C p P Q x) v+linA p x*v.1+linB p x*v.2+const p x=0:=by
  classical
  simp only [roots,mem_filter,mem_univ,true_and]
  have he:(∑ i:Fin 4,(normal p P Q v).1 i*x i)+(normal p P Q v).2=
      x 1*(q (C p P Q x) v+linA p x*v.1+linB p x*v.2+const p x):=by
    simp [normal,C,q,quad,ratio,linA,linB,const,Fin.sum_univ_four,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [hx]
    ring
  rw [he,mul_eq_zero]
  simp [hx]

theorem roots_circle (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p) (x:Point p)
    (hx:x 1≠0) (hd:det (C p P Q x)≠0):
    roots p P Q x=circle (C p P Q x 0) (C p P Q x 1) (C p P Q x 2)
      (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x):=by
  ext v
  rw [normalized_eval p P Q x hx]
  have he:=shifted_eval (C p P Q x) (linA p x) (linB p x) (const p x) h2 hd v
  rw [he]
  constructor
  · intro h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change q (C p P Q x) (v.1-(normCentre p P Q x).1,v.2-(normCentre p P Q x).2)=radius p P Q x
    unfold radius normCentre
    linear_combination h
  · intro h
    have hh:=(mem_filter.mp h).2
    change q (C p P Q x) (v.1-(normCentre p P Q x).1,v.2-(normCentre p P Q x).2)=radius p P Q x at hh
    unfold radius normCentre at hh
    linear_combination hh

theorem same_ratio_overlap_general (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p)
    (x y:Point p) (hx:x 1≠0) (hy:y 1≠0) (hd:det (C p P Q x)≠0)
    (hR:radius p P Q x≠0) (hr:ratio p x=ratio p y) (hne:x≠y):
    (roots p P Q x∩roots p P Q y).card ≤ 2:=by
  classical
  let l:=linA p x-linA p y
  let m:=linB p x-linB p y
  let k:=const p y-const p x
  have hc:C p P Q x=C p P Q y:=by unfold C; rw [hr]
  have hl (a:ZMod p×ZMod p) (ha:a∈roots p P Q x∩roots p P Q y):l*a.1+m*a.2=k:=by
    have h1:=(normalized_eval p P Q x hx a).mp (mem_inter.mp ha).1
    have h2':=(normalized_eval p P Q y hy a).mp (mem_inter.mp ha).2
    rw [←hc] at h2'
    dsimp [l,m,k]
    linear_combination h1-h2'
  by_cases h:l≠0∨m≠0
  · have hC:=circle_line_card (C p P Q x 0) (C p P Q x 1) (C p P Q x 2)
      (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x) l m k h2 hd hR h
    refine (card_le_card ?_).trans hC
    intro a ha
    exact mem_filter.mpr ⟨(roots_circle p h2 P Q x hx hd) ▸ (mem_inter.mp ha).1,hl a ha⟩
  · push Not at h
    have hk:k≠0:=by
      intro he
      exact hne (normed_inj p x y hx hy hr (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2) (sub_eq_zero.mp he).symm)
    have he:roots p P Q x∩roots p P Q y=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have e:=hl a ha
      rw [h.1,h.2] at e
      simp at e
      exact hk e.symm
    simp [he]

private noncomputable def generalGood (P Q:Fin 3→ZMod p) (A:Finset (Point p)) :=
  A.filter fun x=>x 1≠0 ∧ det (C p P Q x)≠0 ∧ radius p P Q x≠0

theorem good_mass (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (P Q:Fin 3→ZMod p) (A:Finset (Point p)) (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,hits p A (normal p P Q a)=0) (hholes:16*(p^2-U.card) ≤ p^2):
    (generalGood p P Q A).card ≤ 8*(p^2-U.card):=by
  classical
  let B:=generalGood p P Q A
  let M:=(univ:Finset (ZMod p×ZMod p))\U
  have hM:M.card=p^2-U.card:=by
    rw [show M=univ\U from rfl,card_sdiff,inter_univ,card_univ,Fintype.card_prod,ZMod.card,pow_two]
  have hbound (r:ZMod p):((B.filter fun x=>ratio p x=r).card)*p ≤ 8*M.card:=by
    let F:=B.filter fun x=>ratio p x=r
    have hf (x:Point p) (hx:x∈F):x∈A∧x 1≠0∧det (C p P Q x)≠0∧radius p P Q x≠0∧ratio p x=r:=by
      simpa [F,B,generalGood,and_assoc] using hx
    have hsub (x:Point p) (hx:x∈F):roots p P Q x⊆M:=
      root_subset_holes p P Q A U hU x (hf x hx).1
    have hcard (x:Point p) (hx:x∈F):(p:ℤ)-1 ≤ ((roots p P Q x).card:ℤ)∧
        ((roots p P Q x).card:ℤ) ≤ 2*(p:ℤ):=by
      obtain ⟨ha,hx,hd,hr,_⟩:=hf x hx
      rw [roots_circle p h2 P Q x hx hd]
      have hL:=circle_lower (C p P Q x) (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x) h2 hd hr
      have hU:=circle_upper (C p P Q x) (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x) h2 hd hr
      rw [ZMod.card] at hL hU
      exact ⟨by omega,by exact_mod_cast hU⟩
    have hi (x:Point p) (hx:x∈F) (y:Point p) (hy:y∈F) (hne:x≠y):
        ((roots p P Q x∩roots p P Q y).card:ℤ) ≤ 4:=by
      obtain ⟨_,hx1,hxd,hxr,hxs⟩:=hf x hx
      obtain ⟨_,hy1,_,_,hys⟩:=hf y hy
      have h:=same_ratio_overlap_general p h2 P Q x y hx1 hy1 hxd hxr (hxs.trans hys.symm) hne
      omega
    have hh:16*(M.card:ℤ) ≤ (p:ℤ)^2:=by rw [hM]; exact_mod_cast hholes
    have h:=Green68HolePacking.conic_packing M F (roots p P Q) (p:ℤ) (by omega) hh hsub hcard hi
    exact_mod_cast h
  have hfib:B.card=∑ r:ZMod p,(B.filter fun x=>ratio p x=r).card:=
    card_eq_sum_card_fiberwise (s:=B) (f:=ratio p) (t:=univ) (fun x _=>mem_univ _)
  have hB:B.card*p ≤ 8*M.card*p:=by
    rw [hfib,sum_mul]
    calc
      _ ≤ ∑ _r:ZMod p,8*M.card:=sum_le_sum fun r _=>hbound r
      _=_:=by simp [ZMod.card,mul_comm]
  rw [hM] at hB
  exact Nat.le_of_mul_le_mul_right hB (by omega)

private noncomputable def generalExceptional (P Q:Fin 3→ZMod p) (A:Finset (Point p)) :=
  A.filter fun x=>x 1≠0 ∧ det (C p P Q x)≠0 ∧ radius p P Q x=0

private def Vp (P:Fin 3→ZMod p) (r:ZMod p×ZMod p):Point p :=
  ![-2*(P 0*r.1+P 1*r.2),1,-2*(P 1*r.1+P 2*r.2),0]
private def Vq (Q:Fin 3→ZMod p) (r:ZMod p×ZMod p):Point p :=
  ![-2*(Q 0*r.1+Q 1*r.2),0,-2*(Q 1*r.1+Q 2*r.2),1]

theorem exceptional_coords (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p)
    (x:Point p) (hx:x 1≠0) (hd:det (C p P Q x)≠0) (hr:radius p P Q x=0)
    (r:ZMod p×ZMod p) (hc:normCentre p P Q x=r):
    x=x 1•Vp p P r+x 3•Vq p Q r ∧ x 1*q P r+x 3*q Q r=1:=by
  obtain ⟨ha,hb⟩:=centre_gradient (C p P Q x) (linA p x) (linB p x) h2 hd
  change 2*(C p P Q x 0*(normCentre p P Q x).1+C p P Q x 1*(normCentre p P Q x).2)= -linA p x at ha
  change 2*(C p P Q x 1*(normCentre p P Q x).1+C p P Q x 2*(normCentre p P Q x).2)= -linB p x at hb
  rw [hc] at ha hb
  simp only [C,ratio,linA,linB,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ha hb
  field_simp [hx] at ha hb
  have hq:=sub_eq_zero.mp hr
  rw [hc] at hq
  simp only [C,q,quad,ratio,const,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hq
  field_simp [hx] at hq
  constructor
  · ext i; fin_cases i
    · simp [Vp,Vq,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      linear_combination ha
    · simp [Vp,Vq,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    · simp [Vp,Vq,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      linear_combination hb
    · simp [Vp,Vq,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  · unfold q quad
    linear_combination hq

theorem exceptional_fiber (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A) (r:ZMod p×ZMod p):
    ((generalExceptional p P Q A).filter fun x=>normCentre p P Q x=r).card ≤ 2:=by
  classical
  let B:=(generalExceptional p P Q A).filter fun x=>normCentre p P Q x=r
  have hh (x:Point p) (hx:x∈B): x=x 1•Vp p P r+x 3•Vq p Q r ∧
      x 1*q P r+x 3*q Q r=1:=by
    obtain ⟨h,hr⟩:=mem_filter.mp hx
    obtain ⟨_,hx,hd,he⟩:=mem_filter.mp h
    exact exceptional_coords p h2 P Q x hx hd he r hr
  by_cases hP:q P r≠0
  · apply line_fiber_cap p A B cap ((filter_subset _ _).trans (filter_subset _ _))
      ((1/q P r)•Vp p P r) ((-q Q r/q P r)•Vp p P r+Vq p Q r)
    intro x hx
    obtain ⟨hx',he⟩:=hh x hx
    have hs:x 1=1/q P r+x 3*(-q Q r/q P r):=by
      field_simp [hP]
      linear_combination he
    refine ⟨x 3,?_⟩
    calc
      x=x 1•Vp p P r+x 3•Vq p Q r:=hx'
      _=_:=by rw [hs]; module
  · push Not at hP
    by_cases hQ:q Q r≠0
    · apply line_fiber_cap p A B cap ((filter_subset _ _).trans (filter_subset _ _))
        ((1/q Q r)•Vq p Q r) (Vp p P r)
      intro x hx
      obtain ⟨hx',he⟩:=hh x hx
      rw [hP,mul_zero,zero_add] at he
      have ht:x 3=1/q Q r:=(eq_div_iff hQ).mpr he
      refine ⟨x 1,?_⟩
      calc
        x=x 1•Vp p P r+x 3•Vq p Q r:=hx'
        _=_:=by rw [ht,add_comm]
    · push Not at hQ
      have hempty:B=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have he:=(hh x hx).2
        rw [hP,hQ] at he
        simp at he
      simp [B,hempty]

theorem exceptional_mass (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p)) (hU:∀ a∈U,hits p A (normal p P Q a)=0):
    (generalExceptional p P Q A).card ≤ 2*(p^2-U.card):=by
  classical
  let B:=generalExceptional p P Q A
  let M:=(univ:Finset (ZMod p×ZMod p))\U
  have hM:M.card=p^2-U.card:=by
    rw [show M=univ\U from rfl,card_sdiff,inter_univ,card_univ,Fintype.card_prod,ZMod.card,pow_two]
  have hmap (x:Point p) (hx:x∈B):normCentre p P Q x∈M:=by
    obtain ⟨ha,hx,hd,hr⟩:=mem_filter.mp hx
    apply root_subset_holes p P Q A U hU x ha
    rw [roots_circle p h2 P Q x hx hd]
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [hr]
    simp [quad]
  calc
    _=∑ r∈M,(B.filter fun x=>normCentre p P Q x=r).card:=
      card_eq_sum_card_fiberwise (s:=B) (f:=normCentre p P Q) (t:=M) hmap
    _ ≤ ∑ _r∈M,2:=sum_le_sum fun r _=>exceptional_fiber p h2 P Q A cap r
    _=_:=by simp [hM,mul_comm]

theorem pivot_zero_cap (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A):
    (A.filter fun x=>x 1=0).card ≤ p^2+p+2:=by
  let f:FormP p:=(![0,1,0,0],0)
  have hne:f≠0:=by
    intro h
    have hh:=congrArg (fun a:FormP p=>a.1 1) h
    simp [f] at hh
  have he:(A.filter fun x=>x 1=0)=A.filter fun x=>(∑ i:Fin 4,f.1 i*x i)+f.2=0:=by
    ext x; simp [f,Fin.sum_univ_four]
  rw [he]
  exact Green68ActualAffineSliceNarrow.actual_one_slice_cap p A cap f hne

theorem slope_cap (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A) (r:ZMod p):
    (A.filter fun x=>x 1≠0 ∧ ratio p x=r).card ≤ p^2+p+2:=by
  classical
  let f:FormP p:=(![0,-r,0,1],0)
  have hne:f≠0:=by
    intro h
    have hh:=congrArg (fun a:FormP p=>a.1 3) h
    simp [f] at hh
  have hsub:(A.filter fun x=>x 1≠0∧ratio p x=r)⊆
      A.filter fun x=>(∑ i:Fin 4,f.1 i*x i)+f.2=0:=by
    intro x hx
    obtain ⟨ha,hx,hr⟩:=mem_filter.mp hx
    refine mem_filter.mpr ⟨ha,?_⟩
    have he: x 3=r*x 1:=(div_eq_iff hx).mp hr
    simp [f,Fin.sum_univ_four]
    linear_combination he
  exact (card_le_card hsub).trans (Green68ActualAffineSliceNarrow.actual_one_slice_cap p A cap f hne)

theorem singular_mass (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A):
    (A.filter fun x=>x 1≠0 ∧ det (C p P Q x)=0).card ≤ 2*(p^2+p+2):=by
  classical
  let B:=A.filter fun x=>x 1≠0∧det (C p P Q x)=0
  let S:=(univ:Finset (ZMod p)).filter fun r=>det (P+r•Q)=0
  have hS:S.card ≤ 2:=singular_slopes_card P Q h2 hind
  have hf (x:Point p) (hx:x∈B):ratio p x∈S:=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩
  calc
    _=∑ r∈S,(B.filter fun x=>ratio p x=r).card:=
      card_eq_sum_card_fiberwise (s:=B) (f:=ratio p) (t:=S) hf
    _ ≤ ∑ _r∈S,(p^2+p+2):=by
      apply sum_le_sum
      intro r hr
      refine (card_le_card (show B.filter (fun x=>ratio p x=r)⊆
        A.filter (fun x=>x 1≠0∧ratio p x=r) from ?_)).trans (slope_cap p A cap r)
      intro x hx
      obtain ⟨hb,he⟩:=mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.1,he⟩
    _=S.card*(p^2+p+2):=by simp
    _ ≤ _:=Nat.mul_le_mul_right _ hS

theorem actual_dense_independent_empty (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,hits p A (normal p P Q a)=0) (hholes:16*(p^2-U.card) ≤ p^2):
    A.card ≤ 10*(p^2-U.card)+3*(p^2+p+2):=by
  classical
  let B:=generalGood p P Q A
  let E:=generalExceptional p P Q A
  let S:=A.filter fun x=>x 1≠0∧det (C p P Q x)=0
  let Z:=A.filter fun x=>x 1=0
  have hB:B.card ≤ 8*(p^2-U.card):=good_mass p h2 hp P Q A U hU hholes
  have hE:E.card ≤ 2*(p^2-U.card):=exceptional_mass p h2 P Q A cap U hU
  have hS:S.card ≤ 2*(p^2+p+2):=singular_mass p h2 P Q hind A cap
  have hZ:Z.card ≤ p^2+p+2:=pivot_zero_cap p A cap
  have hsub:A⊆((B∪E)∪S)∪Z:=by
    intro x hx
    by_cases hz:x 1=0
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hz⟩)
    by_cases hs:det (C p P Q x)=0
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hz,hs⟩))
    by_cases he:radius p P Q x=0
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hz,hs,he⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hz,hs,he⟩)))
  have hc:=card_le_card hsub
  have hu:=card_union_le ((B∪E)∪S) Z
  have hv:=card_union_le (B∪E) S
  have hw:=card_union_le B E
  omega

theorem actual_dense_independent_top (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,(A.card:ℤ) ≤ D p A (normal p P Q a))
    (hholes:16*(p^2-U.card) ≤ p^2):
    A.card ≤ 10*(p^2-U.card)+3*(p^2+p+2):=by
  apply actual_dense_independent_empty p h2 hp P Q hind A cap U _ hholes
  intro a ha
  have h:=hU a ha
  rw [D_hit] at h
  have hp':0 < (p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).pos
  have hn:0 ≤ (hits p A (normal p P Q a):ℤ):=by positivity
  have h0:(hits p A (normal p P Q a):ℤ)=0:=by
    by_contra! hne
    have hpos:0 < (hits p A (normal p P Q a):ℤ):=lt_of_le_of_ne hn hne.symm
    have hh:=mul_pos hp' hpos
    linarith only [h,hh]
  exact_mod_cast h0

theorem actual_dense_independent_thin (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A) (hn:0 < A.card)
    (e:ℤ) (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,∃ h∈T p A A.card e,∃ s:ZMod p,s≠0∧normal p P Q a=s•h)
    (hholes:16*(p^2-U.card) ≤ p^2):
    A.card ≤ 10*(p^2-U.card)+3*(p^2+p+2):=by
  apply actual_dense_independent_top p h2 hp P Q hind A cap U _ hholes
  intro a ha
  obtain ⟨h,hh,s,hs,he⟩:=hU a ha
  rw [he,D_smul p A h s hs]
  exact (thin_ray_mem p A A.card e (by exact_mod_cast hn) h hh).1

end Green68ActualIndependentQuadraticHolePacking
end

-- Extracted module ActualSignedDensityBudget; original source SHA256 1f1ff34c93e67cf6bf2e46e9daa9f7bd11ed55b960f15143406b4cdfad61b18f
section

open Finset BigOperators
open scoped Classical
namespace Green68ActualSignedDensityBudget
open Green68MaximalActualThinBand Green68AnchoredDirectionCapCore
open Green68ActualIndependentQuadraticHolePacking Green68IndependentQuadraticNormal
open Green68ActualProductHolePacking Green68HolePacking

variable (p:ℕ) [Fact p.Prime]

private def holes (U:Finset (ZMod p×ZMod p)):ℕ:=p^2-U.card
private noncomputable def hitMass (P Q:Fin 3→ZMod p) (A:Finset (Point p))
    (U:Finset (ZMod p×ZMod p)):ℕ:=
    ∑ a∈U,hits p A (normal p P Q a)
private noncomputable def inside (P Q:Fin 3→ZMod p) (U:Finset (ZMod p×ZMod p)) (x:Point p):ℕ:=
    (roots p P Q x∩U).card
private noncomputable def outside (P Q:Fin 3→ZMod p) (U:Finset (ZMod p×ZMod p)) (x:Point p):Finset (ZMod p×ZMod p):=
    roots p P Q x\U

theorem card_parts (P Q:Fin 3→ZMod p) (U:Finset (ZMod p×ZMod p)) (x:Point p):
    (outside p P Q U x).card+inside p P Q U x=(roots p P Q x).card:=by
  exact card_sdiff_add_card_inter _ _

theorem hitMass_double (P Q:Fin 3→ZMod p) (A:Finset (Point p))
    (U:Finset (ZMod p×ZMod p)):
    ∑ x∈A,inside p P Q U x=hitMass p P Q A U:=by
  classical
  have he (x:Point p):roots p P Q x∩U=U.filter fun v=>(∑ i:Fin 4,(normal p P Q v).1 i*x i)+(normal p P Q v).2=0:=by
    ext a; simp [roots,and_comm]
  unfold inside hitMass hits
  simp_rw [he,card_filter]
  exact sum_comm

theorem scoreSum (P Q:Fin 3→ZMod p) (A:Finset (Point p))
    (U:Finset (ZMod p×ZMod p)):
    ∑ a∈U,D p A (normal p P Q a)=
      (U.card:ℤ)*(A.card:ℤ)-(p:ℤ)*(hitMass p P Q A U:ℤ):=by
  classical
  simp_rw [D_hit,hitMass]
  rw [sum_sub_distrib,←mul_sum]
  simp

/-- Robust nondegenerate mass bound, with no pointwise emptiness or
density condition on U. If r is the retained average root threshold,
s = p−1−r and g = r²−2m, then
g*s*|good| ≤ 2*s*p²*m + g*J. -/
theorem good_mass_robust (h2:(2:ZMod p)≠0)
    (P Q:Fin 3→ZMod p) (A:Finset (Point p))
    (U:Finset (ZMod p×ZMod p)) (r:ℤ) (hr:0 ≤ r)
    (hs:0 ≤ (p:ℤ)-1-r) (hg:0 ≤ r^2-2*(holes p U:ℤ)):
    (r^2-2*(holes p U:ℤ))*((p:ℤ)-1-r)*(generalGood p P Q A).card ≤ 2*((p:ℤ)-1-r)*(p:ℤ)^2*(holes p U:ℤ)+
      (r^2-2*(holes p U:ℤ))*(hitMass p P Q A U:ℤ):=by
  classical
  let B:=generalGood p P Q A
  let M:=(univ:Finset (ZMod p×ZMod p))\U
  let m:ℤ:=holes p U
  let s:ℤ:=(p:ℤ)-1-r
  let g:ℤ:=r^2-2*m
  let J (F:Finset (Point p)):ℤ:=∑ x∈F,(inside p P Q U x:ℤ)
  have hM:M.card=holes p U:=by
    rw [show M=univ\U from rfl,card_sdiff,inter_univ,card_univ,Fintype.card_prod,ZMod.card]
    simp [holes,pow_two]
  have hp:0 ≤ (p:ℤ):=by positivity
  have hm:0 ≤ m:=by unfold m; positivity
  have hJ (F:Finset (Point p)):0 ≤ J F:=sum_nonneg fun x _=>by positivity
  have hbound (t:ZMod p):
      g*s*((B.filter fun x=>ratio p x=t).card:ℤ) ≤ 2*s*(p:ℤ)*m+g*J (B.filter fun x=>ratio p x=t):=by
    let F:=B.filter fun x=>ratio p x=t
    let N:ℤ:=F.card
    let O:ℤ:=∑ x∈F,((outside p P Q U x).card:ℤ)
    have hf (x:Point p) (hx:x∈F):
        x∈A∧x 1≠0∧det (C p P Q x)≠0∧radius p P Q x≠0∧ratio p x=t:=by
      simpa [F,B,generalGood,and_assoc] using hx
    have hsub (x:Point p) (hx:x∈F):outside p P Q U x⊆M:=by
      intro a ha
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp ha).2⟩
    have hcard (x:Point p) (hx:x∈F):
        (p:ℤ)-1 ≤ (roots p P Q x).card ∧
        ((roots p P Q x).card:ℤ) ≤ 2*(p:ℤ):=by
      obtain ⟨ha,hx,hd,hR,_⟩:=hf x hx
      rw [roots_circle p h2 P Q x hx hd]
      have hL:=circle_lower (C p P Q x) (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x) h2 hd hR
      have hU:=circle_upper (C p P Q x) (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x) h2 hd hR
      rw [ZMod.card] at hL hU
      exact ⟨by omega,by exact_mod_cast hU⟩
    have hupper (x:Point p) (hx:x∈F):((outside p P Q U x).card:ℤ) ≤ 2*(p:ℤ):=by
      have h:=card_le_card (sdiff_subset (s:=roots p P Q x) (t:=U))
      exact (by exact_mod_cast h : ((outside p P Q U x).card:ℤ) ≤ (roots p P Q x).card).trans (hcard x hx).2
    have hi (x:Point p) (hx:x∈F) (y:Point p) (hy:y∈F) (hne:x≠y):
        ((outside p P Q U x∩outside p P Q U y).card:ℤ) ≤ 2:=by
      obtain ⟨_,hx1,hxd,hxr,hxs⟩:=hf x hx
      obtain ⟨_,hy1,_,_,hys⟩:=hf y hy
      have h:=same_ratio_overlap_general p h2 P Q x y hx1 hy1 hxd hxr (hxs.trans hys.symm) hne
      have hsub':outside p P Q U x∩outside p P Q U y⊆roots p P Q x∩roots p P Q y:=by
        intro a ha
        exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp ha).1).1,(mem_sdiff.mp (mem_inter.mp ha).2).1⟩
      exact_mod_cast (card_le_card hsub').trans h
    have hsum:N*((p:ℤ)-1) ≤ O+J F:=by
      have hlow:∑ _x∈F,((p:ℤ)-1) ≤ ∑ x∈F,(((outside p P Q U x).card:ℤ)+(inside p P Q U x:ℤ)):=by
        apply sum_le_sum
        intro x hx
        have he:(outside p P Q U x).card+inside p P Q U x=(roots p P Q x).card:=card_parts p P Q U x
        have hh:= (hcard x hx).1
        omega
      rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hlow
      exact hlow
    change g*s*N ≤ 2*s*(p:ℤ)*m+g*J F
    by_cases hlo:N*r ≤ O
    · have hpack:=packing_average M F (outside p P Q U) r (2*(p:ℤ)) 2 hr
        (by positivity) (by decide) hsub hupper hlo hi
      rw [hM] at hpack
      change N*g ≤ m*(2*(p:ℤ)) at hpack
      have he:=mul_le_mul_of_nonneg_left hpack hs
      have hj:=mul_nonneg hg (hJ F)
      nlinarith
    · have hJlower:N*s ≤ J F:=by unfold s; nlinarith
      have he:=mul_le_mul_of_nonneg_left hJlower hg
      have hpos:0 ≤ 2*s*(p:ℤ)*m:=by positivity
      nlinarith
  have hBfib:(B.card:ℤ)=∑ t:ZMod p,((B.filter fun x=>ratio p x=t).card:ℤ):=by
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=B) (f:=ratio p) (t:=univ) (fun x _=>mem_univ _))
  have hJfib:(∑ t:ZMod p,J (B.filter fun x=>ratio p x=t))=J B:=by
    simp only [J]
    simpa using sum_fiberwise_eq_sum_filter B univ (ratio p) (fun x=>(inside p P Q U x:ℤ))
  have hmass:g*s*(B.card:ℤ) ≤ 2*s*(p:ℤ)^2*m+g*J B:=by
    calc
      _=∑ t:ZMod p,g*s*((B.filter fun x=>ratio p x=t).card:ℤ):=by rw [←mul_sum,←hBfib]
      _ ≤ ∑ t:ZMod p,(2*s*(p:ℤ)*m+g*J (B.filter fun x=>ratio p x=t)):=sum_le_sum fun t _=>hbound t
      _=_:=by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card,←mul_sum,hJfib]
        ring
  have hJle:J B ≤ (hitMass p P Q A U:ℤ):=by
    rw [←hitMass_double, Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _=>by positivity
  change g*s*(B.card:ℤ) ≤ 2*s*(p:ℤ)^2*m+g*(hitMass p P Q A U:ℤ)
  exact hmass.trans (add_le_add_right (mul_le_mul_of_nonneg_left hJle hg) _)

theorem exception_count_full (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A):
    (generalExceptional p P Q A).card ≤ 2*p^2:=by
  classical
  let B:=generalExceptional p P Q A
  calc
    _=∑ t:ZMod p×ZMod p,(B.filter fun x=>normCentre p P Q x=t).card:=
      card_eq_sum_card_fiberwise (s:=B) (f:=normCentre p P Q) (t:=univ) (fun _ _=>mem_univ _)
    _ ≤ ∑ _t:ZMod p×ZMod p,2:=sum_le_sum fun t _=>exceptional_fiber p h2 P Q A cap t
    _=_:=by simp [ZMod.card,pow_two,mul_comm]

theorem mass_partition (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p)
    (hind:independent P Q) (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A):
    A.card ≤ (generalGood p P Q A).card+2*p^2+3*(p^2+p+2):=by
  classical
  let B:=generalGood p P Q A
  let E:=generalExceptional p P Q A
  let S:=A.filter fun x=>x 1≠0∧det (C p P Q x)=0
  let Z:=A.filter fun x=>x 1=0
  have hE:E.card ≤ 2*p^2:=exception_count_full p h2 P Q A cap
  have hS:S.card ≤ 2*(p^2+p+2):=singular_mass p h2 P Q hind A cap
  have hZ:Z.card ≤ p^2+p+2:=pivot_zero_cap p A cap
  have hsub:A⊆((B∪E)∪S)∪Z:=by
    intro x hx
    by_cases hz:x 1=0
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hz⟩)
    by_cases hs:det (C p P Q x)=0
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hz,hs⟩))
    by_cases he:radius p P Q x=0
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hz,hs,he⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hz,hs,he⟩)))
  have hc:=card_le_card hsub
  have hu:=card_union_le ((B∪E)∪S) Z
  have hv:=card_union_le (B∪E) S
  have hw:=card_union_le B E
  change A.card ≤ B.card+2*p^2+3*(p^2+p+2)
  omega

/-- Arbitrary-density/deficit tradeoff, with raw hit mass J. Apart from
the explicit retained normal hypothesis, this applies to every actual cap.
No normal need be empty. -/
theorem actual_robust_budget (h2:(2:ZMod p)≠0)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p)) (r:ℤ) (hr:0 ≤ r)
    (hs:0 ≤ (p:ℤ)-1-r) (hg:0 ≤ r^2-2*(holes p U:ℤ)):
    (r^2-2*(holes p U:ℤ))*((p:ℤ)-1-r)*(A.card:ℤ) ≤ (r^2-2*(holes p U:ℤ))*((p:ℤ)-1-r)*(2*(p:ℤ)^2+3*((p:ℤ)^2+p+2))+
      2*((p:ℤ)-1-r)*(p:ℤ)^2*(holes p U:ℤ)+
      (r^2-2*(holes p U:ℤ))*(hitMass p P Q A U:ℤ):=by
  let g:ℤ:=r^2-2*(holes p U:ℤ)
  let s:ℤ:=(p:ℤ)-1-r
  have hb:=good_mass_robust p h2 P Q A U r hr hs hg
  have hm:=mass_partition p h2 P Q hind A cap
  have hm':(A.card:ℤ) ≤ (generalGood p P Q A).card+2*(p:ℤ)^2+3*((p:ℤ)^2+p+2):=by exact_mod_cast hm
  have he:=mul_le_mul_of_nonneg_left hm' (show 0 ≤ g*s by positivity)
  change g*s*(generalGood p P Q A).card ≤ 2*s*(p:ℤ)^2*(holes p U:ℤ)+g*(hitMass p P Q A U:ℤ) at hb
  change g*s*(A.card:ℤ) ≤ g*s*(2*(p:ℤ)^2+3*((p:ℤ)^2+p+2))+2*s*(p:ℤ)^2*(holes p U:ℤ)+g*(hitMass p P Q A U:ℤ)
  nlinarith

end Green68ActualSignedDensityBudget
end

-- Extracted module ActualRegularGlobalConicPacking; original source SHA256 402e03f6a5d0152d6bdfd5a465b3e3ca784d5b720747f409ce01ad3303d2840d
section

open Finset BigOperators
open scoped Classical
namespace Green68ActualRegularGlobalConicPacking
open Green68MaximalActualThinBand Green68AnchoredDirectionCapCore
open Green68ActualIndependentQuadraticHolePacking Green68IndependentQuadraticNormal
open Green68ActualProductHolePacking Green68HolePacking Green68ActualSignedDensityBudget
open Green68RegularQuadraticPlaneIntersections Green68QuadraticNormalPencilDiscriminant

variable (p:ℕ) [Fact p.Prime]

theorem distinct_slope_independent (P Q:Fin 3→ZMod p)(hind:independent P Q)
    (r s:ZMod p)(hne:r≠s):independent (P+r•Q) (P+s•Q):=by
  intro x y h
  have he:(x+y)•P+(x*r+y*s)•Q=x•(P+r•Q)+y•(P+s•Q):=by
    funext i
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hh:=hind (x+y) (x*r+y*s) (he.trans h)
  have h0:y*(s-r)=0:=by linear_combination hh.2-r*hh.1
  have hy:y=0:=(mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne.symm)
  exact ⟨by simpa [hy] using hh.1,hy⟩

theorem distinct_slope_regular (P Q:Fin 3→ZMod p)
    (hreg:∀ w:ZMod p×ZMod p,w≠0→¬(q P w=0∧q Q w=0))
    (r s:ZMod p)(hne:r≠s):
    ∀ w:ZMod p×ZMod p,w≠0→¬(q (P+r•Q) w=0∧q (P+s•Q) w=0):=by
  intro w hw h
  have h1:=h.1
  have h2:=h.2
  rw [q_add_smul] at h1 h2
  have hh:(r-s)*q Q w=0:=by linear_combination h1-h2
  have hQ:q Q w=0:=(mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)
  have hP:q P w=0:=by simpa [hQ] using h1
  exact hreg w hw ⟨hP,hQ⟩

/-- Distinct normalized slope labels give two independent regular
leading quadratics. Their actual root sets intersect in at most four,
even if the individual conics are singular. -/
theorem distinct_ratio_overlap (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p)
    (hind:independent P Q)
    (hreg:∀ w:ZMod p×ZMod p,w≠0→¬(q P w=0∧q Q w=0))
    (x y:Point p) (hx:x 1≠0) (hy:y 1≠0)
    (hne:ratio p x≠ratio p y):(roots p P Q x∩roots p P Q y).card ≤ 4:=by
  have hi:independent (C p P Q x) (C p P Q y):=distinct_slope_independent p P Q hind _ _ hne
  have hr:∀ w:ZMod p×ZMod p,w≠0→¬(q (C p P Q x) w=0∧q (C p P Q y) w=0):=
    distinct_slope_regular p P Q hreg _ _ hne
  apply regular_two_affine_card (C p P Q x) (C p P Q y) hi h2 hr (roots p P Q x∩roots p P Q y)
    (-linA p x) (-linB p x) (-const p x) (-linA p y) (-linB p y) (-const p y)
  intro v hv
  have h1:=(normalized_eval p P Q x hx v).mp (mem_inter.mp hv).1
  have h2':=(normalized_eval p P Q y hy v).mp (mem_inter.mp hv).2
  exact ⟨by linear_combination h1,by linear_combination h2'⟩

theorem good_global_overlap (h2:(2:ZMod p)≠0) (P Q:Fin 3→ZMod p)
    (hind:independent P Q)
    (hreg:∀ w:ZMod p×ZMod p,w≠0→¬(q P w=0∧q Q w=0))
    (A:Finset (Point p)) (x y:Point p)
    (hx:x∈generalGood p P Q A) (hy:y∈generalGood p P Q A) (hne:x≠y):
    (roots p P Q x∩roots p P Q y).card ≤ 4:=by
  obtain ⟨_,hx1,hxd,hxr⟩:=mem_filter.mp hx
  obtain ⟨_,hy1,hyd,hyr⟩:=mem_filter.mp hy
  by_cases h:ratio p x=ratio p y
  · exact (same_ratio_overlap_general p h2 P Q x y hx1 hy1 hxd hxr h hne).trans (by decide)
  · exact distinct_ratio_overlap p h2 P Q hind hreg x y hx1 hy1 h

/-- Global packing, no sum over the p slope classes. For sparse holes
m ≤ p²/16 the whole good set has at most 8m/p points. -/
theorem good_mass_global (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (hreg:∀ w:ZMod p×ZMod p,w≠0→¬(q P w=0∧q Q w=0))
    (A:Finset (Point p)) (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,hits p A (normal p P Q a)=0) (hholes:16*(p^2-U.card) ≤ p^2):
    (generalGood p P Q A).card*p ≤ 8*(p^2-U.card):=by
  classical
  let B:=generalGood p P Q A
  let M:=(univ:Finset (ZMod p×ZMod p))\U
  have hM:M.card=p^2-U.card:=by
    rw [show M=univ\U from rfl,card_sdiff,inter_univ,card_univ,Fintype.card_prod,ZMod.card,pow_two]
  have hsub (x:Point p) (hx:x∈B):roots p P Q x⊆M:=
    root_subset_holes p P Q A U hU x (mem_filter.mp hx).1
  have hcard (x:Point p) (hx:x∈B):(p:ℤ)-1 ≤ ((roots p P Q x).card:ℤ)∧
      ((roots p P Q x).card:ℤ) ≤ 2*(p:ℤ):=by
    obtain ⟨_,hx,hd,hr⟩:=mem_filter.mp hx
    rw [roots_circle p h2 P Q x hx hd]
    have hL:=circle_lower (C p P Q x) (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x) h2 hd hr
    have hU:=circle_upper (C p P Q x) (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x) h2 hd hr
    rw [ZMod.card] at hL hU
    exact ⟨by omega,by exact_mod_cast hU⟩
  have hi (x:Point p) (hx:x∈B) (y:Point p) (hy:y∈B) (hne:x≠y):
      ((roots p P Q x∩roots p P Q y).card:ℤ) ≤ 4:=by
    exact_mod_cast good_global_overlap p h2 P Q hind hreg A x y hx hy hne
  have hh:16*(M.card:ℤ) ≤ (p:ℤ)^2:=by rw [hM]; exact_mod_cast hholes
  have h:=Green68HolePacking.conic_packing M B (roots p P Q) (p:ℤ) (by omega) hh hsub hcard hi
  rw [hM] at h
  exact_mod_cast h

/-- The previous empty-graph bound pays 8m good points. In the regular
case the contribution is divided by p, even for arbitrary sparse hole
locations. -/
theorem actual_dense_regular_empty (h2:(2:ZMod p)≠0) (hp:5 ≤ p)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (hreg:∀ w:ZMod p×ZMod p,w≠0→¬(q P w=0∧q Q w=0))
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p))
    (hU:∀ a∈U,hits p A (normal p P Q a)=0) (hholes:16*(p^2-U.card) ≤ p^2):
    A.card ≤ 8*(p^2-U.card)/p+2*(p^2-U.card)+3*(p^2+p+2):=by
  classical
  let B:=generalGood p P Q A
  let E:=generalExceptional p P Q A
  let S:=A.filter fun x=>x 1≠0∧det (C p P Q x)=0
  let Z:=A.filter fun x=>x 1=0
  have hp':0 < p:=by omega
  have hB:B.card ≤ 8*(p^2-U.card)/p:=(Nat.le_div_iff_mul_le hp').2
    (good_mass_global p h2 hp P Q hind hreg A U hU hholes)
  have hE:E.card ≤ 2*(p^2-U.card):=exceptional_mass p h2 P Q A cap U hU
  have hS:S.card ≤ 2*(p^2+p+2):=singular_mass p h2 P Q hind A cap
  have hZ:Z.card ≤ p^2+p+2:=pivot_zero_cap p A cap
  have hsub:A⊆((B∪E)∪S)∪Z:=by
    intro x hx
    by_cases hz:x 1=0
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hz⟩)
    by_cases hs:det (C p P Q x)=0
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hz,hs⟩))
    by_cases he:radius p P Q x=0
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hz,hs,he⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hz,hs,he⟩)))
  have hc:=card_le_card hsub
  have hu:=card_union_le ((B∪E)∪S) Z
  have hv:=card_union_le (B∪E) S
  have hw:=card_union_le B E
  omega

/-- Global robust signed budget for regular pencils. Compared with
the previous same-slope bound, g=r²−4m replaces r²−2m but the hole
cost drops by a full factor p. No emptiness of the normals is required. -/
theorem good_mass_robust_global (h2:(2:ZMod p)≠0)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (hreg:∀ w:ZMod p×ZMod p,w≠0→¬(q P w=0∧q Q w=0))
    (A:Finset (Point p)) (U:Finset (ZMod p×ZMod p)) (r:ℤ) (hr:0 ≤ r)
    (hs:0 ≤ (p:ℤ)-1-r) (hg:0 ≤ r^2-4*(holes p U:ℤ)):
    (r^2-4*(holes p U:ℤ))*((p:ℤ)-1-r)*(generalGood p P Q A).card ≤ 2*((p:ℤ)-1-r)*(p:ℤ)*(holes p U:ℤ)+
      (r^2-4*(holes p U:ℤ))*(hitMass p P Q A U:ℤ):=by
  classical
  let B:=generalGood p P Q A
  let M:=(univ:Finset (ZMod p×ZMod p))\U
  let m:ℤ:=holes p U
  let s:ℤ:=(p:ℤ)-1-r
  let g:ℤ:=r^2-4*m
  let J:ℤ:=∑ x∈B,(inside p P Q U x:ℤ)
  let N:ℤ:=B.card
  let O:ℤ:=∑ x∈B,((outside p P Q U x).card:ℤ)
  have hM:M.card=holes p U:=by
    rw [show M=univ\U from rfl,card_sdiff,inter_univ,card_univ,Fintype.card_prod,ZMod.card]
    simp [holes,pow_two]
  have hJ:0 ≤ J:=sum_nonneg fun x _=>by positivity
  have hsub (x:Point p) (hx:x∈B):outside p P Q U x⊆M:=by
    intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp ha).2⟩
  have hcard (x:Point p) (hx:x∈B):
      (p:ℤ)-1 ≤ (roots p P Q x).card ∧
      ((roots p P Q x).card:ℤ) ≤ 2*(p:ℤ):=by
    obtain ⟨_,hx,hd,hR⟩:=mem_filter.mp hx
    rw [roots_circle p h2 P Q x hx hd]
    have hL:=circle_lower (C p P Q x) (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x) h2 hd hR
    have hU:=circle_upper (C p P Q x) (normCentre p P Q x).1 (normCentre p P Q x).2 (radius p P Q x) h2 hd hR
    rw [ZMod.card] at hL hU
    exact ⟨by omega,by exact_mod_cast hU⟩
  have hupper (x:Point p) (hx:x∈B):((outside p P Q U x).card:ℤ) ≤ 2*(p:ℤ):=by
    have h:=card_le_card (sdiff_subset (s:=roots p P Q x) (t:=U))
    exact (by exact_mod_cast h : ((outside p P Q U x).card:ℤ) ≤ (roots p P Q x).card).trans (hcard x hx).2
  have hi (x:Point p) (hx:x∈B) (y:Point p) (hy:y∈B) (hne:x≠y):
      ((outside p P Q U x∩outside p P Q U y).card:ℤ) ≤ 4:=by
    have h:=good_global_overlap p h2 P Q hind hreg A x y hx hy hne
    have hsub':outside p P Q U x∩outside p P Q U y⊆roots p P Q x∩roots p P Q y:=by
      intro a ha
      exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp ha).1).1,(mem_sdiff.mp (mem_inter.mp ha).2).1⟩
    exact_mod_cast (card_le_card hsub').trans h
  have hsum:N*((p:ℤ)-1) ≤ O+J:=by
    have hlow:∑ _x∈B,((p:ℤ)-1) ≤ ∑ x∈B,(((outside p P Q U x).card:ℤ)+(inside p P Q U x:ℤ)):=by
      apply sum_le_sum
      intro x hx
      have he:=card_parts p P Q U x
      have hh:=(hcard x hx).1
      omega
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hlow
    exact hlow
  have hmass:g*s*N ≤ 2*s*(p:ℤ)*m+g*J:=by
    by_cases hlo:N*r ≤ O
    · have hpack:=packing_average M B (outside p P Q U) r (2*(p:ℤ)) 4 hr
        (by positivity) (by decide) hsub hupper hlo hi
      rw [hM] at hpack
      change N*g ≤ m*(2*(p:ℤ)) at hpack
      have he:=mul_le_mul_of_nonneg_left hpack hs
      have hj:=mul_nonneg hg hJ
      nlinarith
    · have hJlower:N*s ≤ J:=by unfold s; nlinarith
      have he:=mul_le_mul_of_nonneg_left hJlower hg
      have hpos:0 ≤ 2*s*(p:ℤ)*m:=by positivity
      nlinarith
  have hJle:J ≤ (hitMass p P Q A U:ℤ):=by
    rw [←hitMass_double,Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _=>by positivity
  exact hmass.trans (add_le_add_right (mul_le_mul_of_nonneg_left hJle hg) _)

/-- Actual primal cap budget with cross-slope packing. -/
theorem actual_regular_robust_budget (h2:(2:ZMod p)≠0)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (hreg:∀ w:ZMod p×ZMod p,w≠0→¬(q P w=0∧q Q w=0))
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (U:Finset (ZMod p×ZMod p)) (r:ℤ) (hr:0 ≤ r)
    (hs:0 ≤ (p:ℤ)-1-r) (hg:0 ≤ r^2-4*(holes p U:ℤ)):
    (r^2-4*(holes p U:ℤ))*((p:ℤ)-1-r)*(A.card:ℤ) ≤ (r^2-4*(holes p U:ℤ))*((p:ℤ)-1-r)*(2*(p:ℤ)^2+3*((p:ℤ)^2+p+2))+
      2*((p:ℤ)-1-r)*(p:ℤ)*(holes p U:ℤ)+
      (r^2-4*(holes p U:ℤ))*(hitMass p P Q A U:ℤ):=by
  have hp:=mass_partition p h2 P Q hind A cap
  have hp':(A.card:ℤ) ≤ (generalGood p P Q A).card+2*(p:ℤ)^2+3*((p:ℤ)^2+p+2):=by exact_mod_cast hp
  have hm:=mul_le_mul_of_nonneg_left hp' (mul_nonneg hg hs)
  have h:=good_mass_robust_global p h2 P Q hind hreg A U r hr hs hg
  nlinarith only [hm,h]

end Green68ActualRegularGlobalConicPacking
end

-- Extracted module ActualProjectiveChartTransport; original source SHA256 3fab2d0ab2f259fbad8a982110b8d1e9e081b8ab3794314f80c1be77a0f8c2e9
section

open Finset Submodule
open scoped Classical
namespace Green68ActualProjectiveChartTransport
open Green68AnchoredDirectionCapCore Green68ActualAffineSliceNarrow

variable (p:ℕ) [Fact p.Prime]

private def den (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p):ZMod p:=(E (lift p x)).1
private noncomputable def coord (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p):PointP p:=
  (den p E x)⁻¹ • (E (lift p x)).2

theorem lift_coord (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p) (hx:den p E x≠0):
    lift p (coord p E x)=(den p E x)⁻¹ • E (lift p x):=by
  apply Prod.ext
  · change 1=(den p E x)⁻¹*den p E x
    exact (inv_mul_cancel₀ hx).symm
  · rfl

theorem inverse_den (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p) (hx:den p E x≠0):
    den p E.symm (coord p E x)=(den p E x)⁻¹:=by
  unfold den
  rw [lift_coord p E x hx,map_smul,LinearEquiv.symm_apply_apply]
  simp [lift,den]

theorem inverse_coord (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p) (hx:den p E x≠0):
    coord p E.symm (coord p E x)=x:=by
  change (den p E.symm (coord p E x))⁻¹ • (E.symm (lift p (coord p E x))).2=x
  rw [inverse_den p E x hx,inv_inv]
  -- unfold coord only for the inner chart
  change den p E x • (E.symm (lift p (coord p E x))).2=x
  rw [lift_coord p E x hx,map_smul,LinearEquiv.symm_apply_apply]
  change den p E x • ((den p E x)⁻¹ • x)=x
  rw [smul_smul,mul_inv_cancel₀ hx,one_smul]

theorem coord_inj (E:Lift p≃ₗ[ZMod p] Lift p) (x y:PointP p)
    (hx:den p E x≠0) (hy:den p E y≠0) (he:coord p E x=coord p E y):x=y:=by
  rw [←inverse_coord p E x hx,←inverse_coord p E y hy,he]

/-- Projective recharting preserves the actual affine cap predicate
on the nonzero chart locus. -/
theorem coord_cap (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A) (hA:∀ x∈A,den p E x≠0):
    IsCap (K:=ZMod p) (A.image (coord p E)):=by
  classical
  intro x hx y hy hxy t ht0 ht1 H
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hy
  obtain ⟨c,hc,he⟩:=mem_image.mp H
  have hab:a≠b:=fun h=>hxy (congrArg (coord p E) h)
  have hL:lift p (coord p E c)=(1-t)•lift p (coord p E a)+t•lift p (coord p E b):=by
    apply Prod.ext
    · change 1=(1-t)*1+t*1
      ring
    · exact he
  rw [lift_coord p E c (hA c hc),lift_coord p E a (hA a ha),lift_coord p E b (hA b hb)] at hL
  have hpre:=congrArg E.symm hL
  simp only [map_add,map_smul,LinearEquiv.symm_apply_apply] at hpre
  let α:ZMod p:=den p E c*(1-t)*(den p E a)⁻¹
  let β:ZMod p:=den p E c*t*(den p E b)⁻¹
  have hlinear:lift p c=α•lift p a+β•lift p b:=by
    have hh:=congrArg (fun z:Lift p=>den p E c•z) hpre
    rw [smul_smul,mul_inv_cancel₀ (hA c hc),one_smul,smul_add] at hh
    rw [smul_smul,smul_smul,smul_smul,smul_smul] at hh
    exact hh
  have hsum:=congrArg Prod.fst hlinear
  change (1:ZMod p)=α*1+β*1 at hsum
  have hα:α=1-β:=eq_sub_iff_add_eq.mpr (by simpa using hsum.symm)
  have hβ0:β≠0:=mul_ne_zero (mul_ne_zero (hA c hc) ht0) (inv_ne_zero (hA b hb))
  have hα0:α≠0:=mul_ne_zero (mul_ne_zero (hA c hc) (sub_ne_zero.mpr ht1.symm)) (inv_ne_zero (hA a ha))
  have hβ1:β≠1:=by
    intro hh
    exact hα0 (by simpa [hh] using hα)
  have hsnd:=congrArg Prod.snd hlinear
  change c=α•a+β•b at hsnd
  rw [hα] at hsnd
  exact cap a ha b hb hab β hβ0 hβ1 (hsnd ▸ hc)

private noncomputable def retained (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p)):Finset (PointP p):=
  A.filter fun x=>den p E x≠0
private noncomputable def rechart (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p)):Finset (PointP p):=
  (retained p E A).image (coord p E)

theorem rechart_card (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p)):
    (rechart p E A).card=(retained p E A).card:=by
  apply card_image_of_injOn
  intro x hx y hy he
  exact coord_inj p E x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 he

theorem rechart_cap (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A):IsCap (K:=ZMod p) (rechart p E A):=by
  exact coord_cap p E _ (cap_subset p A _ (filter_subset _ _) cap) (fun x hx=>(mem_filter.mp hx).2)

/-- The chart loss is at most one actual affine hyperplane cap;
rank-four lifted intersection, not a generic ambient bound. -/
theorem rechart_loss (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A):
    A.card ≤ (rechart p E A).card+(p^2+p+2):=by
  classical
  let F:Lift p→ₗ[ZMod p] ZMod p:=(chart p).comp E.toLinearMap
  have hF:F≠0:=by
    intro h
    have hz:=congrArg (fun f:Lift p→ₗ[ZMod p] ZMod p=>f (E.symm (1,0))) h
    simp [F,chart] at hz
  have hf:=Module.Dual.finrank_ker_add_one_of_ne_zero hF
  rw [lift_rank p] at hf
  let B:=A.filter fun x=>den p E x=0
  let C:=B.image (lift p)
  have hc:C.card=B.card:=card_image_of_injective _ (lift_injective p)
  have hcap:=lift_cap p B (cap_subset p A B (filter_subset _ _) cap)
  have hB:∀ x∈C,x∈LinearMap.ker F:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact LinearMap.mem_ker.mpr (mem_filter.mp hy).2
  have hchart:∀ x∈C,chart p x=1:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    rfl
  have h:=rank_four_affine_cap (K:=ZMod p) C hcap (LinearMap.ker F) (chart p) hB hchart (by omega)
  rw [hc] at h
  have hb:B.card ≤ p^2+p+2:=by simpa [ZMod.card] using h
  have hs:=card_filter_add_card_filter_not (s:=A) (fun x=>den p E x=0)
  change B.card+(retained p E A).card=A.card at hs
  rw [rechart_card]
  omega

/-- Under an arbitrary projective coordinate change, hits on the
retained cap are no more numerous than hits on the original cap. -/
theorem rechart_hits_le (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p))
    (f h:FormP0 p) (s:ZMod p) (hs:s≠0)
    (he:evalForm p h=s•((evalForm p f).comp E.toLinearMap)):
    hitCount p (rechart p E A) f ≤ hitCount p A h:=by
  classical
  let B:=A.filter fun x=>evalForm p h (lift p x)=0
  have hsub:((rechart p E A).filter fun y=>evalForm p f (lift p y)=0)⊆
      B.image (coord p E):=by
    intro y hy
    obtain ⟨hY,hf⟩:=mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hY
    have ha:x∈A:=(mem_filter.mp hx).1
    have hd:den p E x≠0:=(mem_filter.mp hx).2
    rw [lift_coord p E x hd,map_smul] at hf
    have hz:evalForm p f (E (lift p x))=0:=by
      exact (mul_eq_zero.mp hf).resolve_left (inv_ne_zero hd)
    have hh:evalForm p h (lift p x)=0:=by
      rw [he,LinearMap.smul_apply,LinearMap.comp_apply]
      change s*evalForm p f (E (lift p x))=0
      simp [hz]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨ha,hh⟩,rfl⟩
  have hc:= (card_le_card hsub).trans (card_image_le (s:=B) (f:=coord p E))
  unfold hitCount
  simpa [eval_lift,B] using hc

end Green68ActualProjectiveChartTransport
end

-- Extracted module ProjectiveAffineQuadraticNormal; original source SHA256 868db8f99736b626d7b2075d0979c00b18c56b4c382e17a5c41d6a4a2c36983f
section

open Finset
open scoped Classical
namespace Green68ProjectiveAffineQuadraticNormal
open Green68MaximalActualThinBand Green68AnchoredDirectionCapCore
open Green68ActualAffineSliceNarrow Green68ActualIndependentQuadraticHolePacking
open Green68IndependentQuadraticNormal Green68ActualSignedDensityBudget

variable (p:ℕ) [Fact p.Prime]

private def affineNormal (P Q:Fin 3→ZMod p) (L M:Fin 2→ZMod p) (c d:ZMod p)
    (v:ZMod p×ZMod p):FormP p:=
  (![v.1,q P v+L 0*v.1+L 1*v.2+c,v.2,q Q v+M 0*v.1+M 1*v.2+d],1)

private def shearFun (L M:Fin 2→ZMod p) (c d:ZMod p) (z:Lift p):Lift p:=
  (z.1+c*z.2 1+d*z.2 3,![z.2 0+L 0*z.2 1+M 0*z.2 3,z.2 1,
    z.2 2+L 1*z.2 1+M 1*z.2 3,z.2 3])

theorem shear_inv (L M:Fin 2→ZMod p) (c d:ZMod p) (z:Lift p):
    shearFun p (-L) (-M) (-c) (-d) (shearFun p L M c d z)=z:=by
  apply Prod.ext
  · simp [shearFun]; ring
  · funext i
    fin_cases i <;> simp [shearFun,Pi.neg_apply] <;> ring

private def shear (L M:Fin 2→ZMod p) (c d:ZMod p):Lift p≃ₗ[ZMod p] Lift p where
  toFun:=shearFun p L M c d
  invFun:=shearFun p (-L) (-M) (-c) (-d)
  left_inv:=shear_inv p L M c d
  right_inv:=by
    intro z
    simpa only [neg_neg] using shear_inv p (-L) (-M) (-c) (-d) z
  map_add' x y:=by
    apply Prod.ext
    · simp [shearFun]; ring
    · funext i
      fin_cases i <;> simp [shearFun,Pi.add_apply] <;> ring
  map_smul' a z:=by
    apply Prod.ext
    · simp [shearFun,smul_eq_mul]; ring
    · funext i
      fin_cases i <;> simp [shearFun,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Arbitrary affine height terms are absorbed exactly by a homogeneous
linear shear, which is an invertible change of primal projective chart. -/
theorem affine_eval (P Q:Fin 3→ZMod p) (L M:Fin 2→ZMod p) (c d:ZMod p)
    (v:ZMod p×ZMod p):
    evalForm p (affineNormal p P Q L M c d v)=
      (evalForm p (normal p P Q v)).comp (shear p L M c d).toLinearMap:=by
  apply LinearMap.ext
  intro z
  change evalForm p (affineNormal p P Q L M c d v) z=
    evalForm p (normal p P Q v) (shearFun p L M c d z)
  simp [evalForm,affineNormal,normal,shearFun,Fin.sum_univ_four]
  ring

theorem match_shear (h:FormP p) (P Q:Fin 3→ZMod p) (L M:Fin 2→ZMod p)
    (c d:ZMod p) (v:ZMod p×ZMod p) (E:Lift p≃ₗ[ZMod p] Lift p) (s:ZMod p)
    (he:evalForm p h=s•((evalForm p (affineNormal p P Q L M c d v)).comp E.toLinearMap)):
    evalForm p h=s•((evalForm p (normal p P Q v)).comp (E.trans (shear p L M c d)).toLinearMap):=by
  rw [he,affine_eval]
  apply LinearMap.ext
  intro z
  rfl


end Green68ProjectiveAffineQuadraticNormal
end

-- Extracted module ProjectiveRegularMidTopBudget; original source SHA256 21c099388d1ad30ccb74d8ed5bc534f14766721d3d2c95b33685eb0eeacc4e78
section

open Finset
open scoped Classical
namespace Green68ProjectiveRegularMidTopBudget
open Green68MaximalActualThinBand Green68AnchoredDirectionCapCore
open Green68ActualAffineSliceNarrow Green68ActualProjectiveChartTransport
open Green68ActualIndependentQuadraticHolePacking Green68ProjectiveRegularCanonicalTransport
open Green68IndependentQuadraticNormal Green68ProjectiveAffineQuadraticNormal
open Green68ActualRegularGlobalConicPacking Green68ActualSignedDensityBudget

variable (p:ℕ) [Fact p.Prime]
/-- Robust quantitative score extraction. With a regular graph
covering ≥ 15/16 of the parameter plane, the full cap is bounded by
26 p² even at a threshold of three quarters of its cardinality.
This is a strictly weaker score threshold than the earlier 31/32
arbitrary pair theorem; regularity is a genuine extra hypothesis. -/
theorem regular_mid_top_budget (h2:(2:ZMod p)≠0) (hp:24 ≤ p)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (hreg:∀ w:Plane p,w≠0→¬(q P w=0∧q Q w=0))
    (L M:Fin 2→ZMod p) (c d:ZMod p)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (E:Lift p≃ₗ[ZMod p] Lift p) (U:Finset (Plane p))
    (hU:∀ a∈U,∃ h:FormP p,∃ k:ZMod p,k≠0 ∧
       evalForm p h=k•((evalForm p (affineNormal p P Q L M c d a)).comp E.toLinearMap) ∧
       3*(A.card:ℤ) ≤ 4*Green68MaximalActualThinBand.D p A h)
    (hholes:16*holes p U ≤ p^2):
    A.card ≤ 26*p^2:=by
  classical
  let F:=E.trans (shear p L M c d)
  let B:=rechart p F A
  let n:ℤ:=A.card
  let b:ℤ:=B.card
  let m:ℤ:=holes p U
  let q':ℤ:=p
  let r:ℤ:=5*q'/8
  let s:ℤ:=q'-1-r
  let g:ℤ:=r^2-4*m
  let J:ℤ:=hitMass p P Q B U
  have hp' : 24 ≤ q':=by unfold q'; exact_mod_cast hp
  have hn:0 ≤ n:=by positivity
  have hm:0 ≤ m:=by positivity
  have hJ:0 ≤ J:=by positivity
  have hmc:16*m ≤ q'^2:=by unfold m q'; exact_mod_cast hholes
  have hr:0 ≤ r:=by unfold r; omega
  have hrlo:8*r ≥ 5*q'-7:=by
    unfold r
    omega
  have hrhi:8*r ≤ 5*q':=by unfold r; omega
  have hs:0 ≤ s:=by unfold s; omega
  have hs3:q' ≤ 3*s:=by unfold s; omega
  have hspos:0 < s:=by omega
  have hr12:7*q' ≤ 12*r:=by omega
  have hqpos:0 < q':=by omega
  have hsq:(7*q')^2 ≤ (12*r)^2:=by
    exact pow_le_pow_left₀ (by positivity) hr12 2
  have hg: q'^2 ≤ 16*g:=by
    unfold g
    nlinarith only [hsq,hmc]
  have hgpos:0 < g:=by nlinarith [sq_nonneg (q'-24)]
  have hBBcap:IsCap (K:=ZMod p) B:=rechart_cap p F A cap
  have hBB:=rechart_loss p F A cap
  have hB:n ≤ b+(q'^2+q'+2):=by unfold n b B q'; exact_mod_cast hBB
  have hucard:U.card ≤ p^2:=by simpa [Fintype.card_prod,ZMod.card,pow_two] using card_le_univ U
  have hucard':(U.card:ℤ) ≤ q'^2:=by unfold q'; exact_mod_cast hucard
  have hpoint (a:Plane p) (ha:a∈U):
      4*q'*(hits p B (normal p P Q a):ℤ) ≤ n:=by
    obtain ⟨h,k,hk,he,hh⟩:=hU a ha
    have hle:=rechart_hits_le p F A (normal p P Q a) h k hk (match_shear p h P Q L M c d a E k he)
    change hits p B (normal p P Q a) ≤ hits p A h at hle
    have hle':(hits p B (normal p P Q a):ℤ) ≤ hits p A h:=by exact_mod_cast hle
    rw [D_hit] at hh
    have hmul:=mul_le_mul_of_nonneg_left hle' (show 0 ≤ 4*q' by positivity)
    change 3*n ≤ 4*(n-q'*(hits p A h:ℤ)) at hh
    linarith
  have hsum:4*q'*J ≤ (U.card:ℤ)*n:=by
    unfold J hitMass
    rw [Nat.cast_sum,mul_sum]
    have h:=sum_le_sum (fun a ha=>hpoint a ha)
    rw [sum_const,nsmul_eq_mul] at h
    exact h
  have hsum':4*q'*J ≤ q'^2*n:=hsum.trans (mul_le_mul_of_nonneg_right hucard' hn)
  have hJ':4*J ≤ q'*n:=by
    apply le_of_mul_le_mul_left _ hqpos
    nlinarith only [hsum']
  have hJ3:4*J ≤ 3*s*n:=hJ'.trans (mul_le_mul_of_nonneg_right hs3 hn)
  have hbudget:=actual_regular_robust_budget p h2 P Q hind hreg B hBBcap U r hr hs hgpos.le
  change g*s*b ≤ g*s*(2*q'^2+3*(q'^2+q'+2))+2*s*q'*m+g*J at hbudget
  have hm2:m ≤ g:=by omega
  have hprod1:2*s*q'*m ≤ g*s*(2*q'):=by
    nlinarith only [mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 2*s*q' by positivity)]
  have hprod2:4*g*J ≤ g*s*(3*n):=by
    nlinarith only [mul_le_mul_of_nonneg_left hJ3 hgpos.le]
  have hcombine: g*s*(4*b) ≤ g*s*(4*(5*q'^2+5*q'+6)+3*n):=by
    nlinarith only [hbudget,hprod1,hprod2]
  have hgs:0 < g*s:=mul_pos hgpos hspos
  have hb':4*b ≤ 4*(5*q'^2+5*q'+6)+3*n:=le_of_mul_le_mul_left hcombine hgs
  have hn':n ≤ 24*q'^2+24*q'+32:=by linarith
  have hsmall:24*q'+32 ≤ 2*q'^2:=by
    nlinarith [sq_nonneg (q'-24)]
  have hfinal:n ≤ 26*q'^2:=by linarith
  unfold n q' at hfinal
  exact_mod_cast hfinal

theorem actual_regular_mid_thin (h2:(2:ZMod p)≠0) (hp:24 ≤ p)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (hreg:∀ w:Plane p,w≠0→¬(q P w=0∧q Q w=0))
    (L M:Fin 2→ZMod p) (c d:ZMod p)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (t e:ℤ) (ht:0 < t) (htn:3*(A.card:ℤ) ≤ 4*t)
    (E:Lift p≃ₗ[ZMod p] Lift p) (U:Finset (Plane p))
    (hU:∀ a∈U,∃ h∈T p A t e,∃ k:ZMod p,k≠0 ∧
       evalForm p h=k•((evalForm p (affineNormal p P Q L M c d a)).comp E.toLinearMap))
    (hholes:16*holes p U ≤ p^2):
    A.card ≤ 26*p^2:=by
  apply regular_mid_top_budget p h2 hp P Q hind hreg L M c d A cap E U _ hholes
  intro a ha
  obtain ⟨h,hh,k,hk,he⟩:=hU a ha
  have hscore: t ≤ Green68MaximalActualThinBand.D p A h:=(thin_ray_mem p A t e ht h hh).1
  exact ⟨h,k,hk,he,by omega⟩

end Green68ProjectiveRegularMidTopBudget
end

-- Extracted module ProjectiveRegularRichPlaneLine; original source SHA256 42af823d4208877ac91a131cbaa859154e6186f71f524b7951d81fda612ba47a
section

open Finset Submodule
open scoped Classical
namespace Green68ProjectiveRegularRichPlaneLine
open Green68IndependentQuadraticNormal Green68ActualIndependentQuadraticHolePacking
open Green68ProjectiveRegularCanonicalTransport Green68RegularQuadraticPlaneIntersections
open Green68MaximalActualThinBand Green68ActualAffineSliceNarrow
open Green68ProjectiveAffineQuadraticNormal

variable (p:ℕ) [Fact p.Prime]

/-- Reconstruct a normal form from its homogeneous linear functional. -/
private def formOf (f:Lift p→ₗ[ZMod p] ZMod p):FormP p:=
  (fun i=>f (0,Pi.single i 1),f (1,0))

theorem eval_formOf (f:Lift p→ₗ[ZMod p] ZMod p):evalForm p (formOf p f)=f:=by
  classical
  apply LinearMap.ext
  intro z
  have hexp:z=(∑ i:Fin 4,z.2 i•((0:ZMod p),Pi.single i (1:ZMod p)))+
    z.1•((1:ZMod p),(0:PointP p)):=by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,Pi.add_apply,Pi.smul_apply,
        Pi.zero_apply,smul_eq_mul,mul_zero,add_zero]
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp
      · intro i hi hij; simp [Pi.single_eq_of_ne hij.symm]
      · simp
  have hh:=congrArg f hexp
  rw [map_add,map_sum,map_smul] at hh
  simp_rw [map_smul] at hh
  simp only [smul_eq_mul] at hh
  change (∑ i:Fin 4,f (0,Pi.single i 1)*z.2 i)+f (1,0)*z.1=f z
  rw [hh]
  simp_rw [mul_comm]

private def evalEquiv:FormP p≃ₗ[ZMod p] (Lift p→ₗ[ZMod p] ZMod p) where
  toFun:=evalForm p
  invFun:=formOf p
  left_inv h:=eval_injective p (eval_formOf p (evalForm p h))
  right_inv:=eval_formOf p
  map_add':=eval_add p
  map_smul':=eval_smul p

private def compPull (E:Lift p≃ₗ[ZMod p] Lift p):
    (Lift p→ₗ[ZMod p] ZMod p)≃ₗ[ZMod p] (Lift p→ₗ[ZMod p] ZMod p) where
  toFun f:=f.comp E.symm.toLinearMap
  invFun f:=f.comp E.toLinearMap
  left_inv f:=by
    apply LinearMap.ext
    intro z
    change f (E.symm (E z))=f z
    rw [LinearEquiv.symm_apply_apply]
  right_inv f:=by
    apply LinearMap.ext
    intro z
    change f (E (E.symm z))=f z
    rw [LinearEquiv.apply_symm_apply]
  map_add' f g:=by apply LinearMap.ext; intro z; rfl
  map_smul' a f:=by apply LinearMap.ext; intro z; rfl

private def normalPull (E:Lift p≃ₗ[ZMod p] Lift p):FormP p≃ₗ[ZMod p] FormP p:=
  (evalEquiv p).trans ((compPull p E).trans (evalEquiv p).symm)

theorem normalPull_eval (E:Lift p≃ₗ[ZMod p] Lift p) (h:FormP p):
    evalForm p (normalPull p E h)=(evalForm p h).comp E.symm.toLinearMap:=by
  change evalEquiv p ((evalEquiv p).symm ((compPull p E) (evalEquiv p h)))=_
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem normalPull_match (E:Lift p≃ₗ[ZMod p] Lift p) (h k:FormP p) (s:ZMod p)
    (he:evalForm p h=s•((evalForm p k).comp E.toLinearMap)):
    normalPull p E h=s•k:=by
  apply eval_injective p
  rw [normalPull_eval,eval_smul,he]
  apply LinearMap.ext
  intro z
  change s•evalForm p k (E (E.symm z))=s•evalForm p k z
  rw [LinearEquiv.apply_symm_apply]


end Green68ProjectiveRegularRichPlaneLine
end

-- Extracted module ProjectiveRegularGraphTailBudget; original source SHA256 edcc3edb48be694bc70870f7887f332d1de34efaaf771df11f327fcaadfb473c
section

open Finset
open scoped Classical
namespace Green68ProjectiveRegularGraphTailBudget
open Green68MaximalActualThinBand Green68AnchoredDirectionCapCore
open Green68ActualAffineSliceNarrow Green68ActualProjectiveChartTransport
open Green68ActualIndependentQuadraticHolePacking Green68ProjectiveRegularCanonicalTransport
open Green68IndependentQuadraticNormal Green68ProjectiveAffineQuadraticNormal
open Green68ActualRegularGlobalConicPacking Green68ActualSignedDensityBudget
open Green68ProjectiveRegularMidTopBudget Green68ProjectiveRegularRichPlaneLine

variable (p:ℕ) [Fact p.Prime]

private noncomputable def matchedBand (P Q:Fin 3→ZMod p) (L M:Fin 2→ZMod p) (c d:ZMod p)
    (E:Lift p≃ₗ[ZMod p] Lift p) (U:Finset (Plane p)):Finset (FormP p):=
  (U ×ˢ ((univ:Finset (ZMod p)).erase 0)).image
    (fun z=>(normalPull p E).symm (z.2•affineNormal p P Q L M c d z.1))

/-- Every parameter has exactly p-1 raw nonzero forms, with no
overlap between distinct graph parameters under arbitrary GL5. -/
theorem matchedBand_card (P Q:Fin 3→ZMod p) (L M:Fin 2→ZMod p) (c d:ZMod p)
    (E:Lift p≃ₗ[ZMod p] Lift p) (U:Finset (Plane p)):
    (matchedBand p P Q L M c d E U).card=U.card*(p-1):=by
  classical
  unfold matchedBand
  rw [card_image_of_injOn,card_product,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  intro z hz w hw h
  have hz' := (mem_erase.mp (mem_product.mp hz).2).1
  have hh: z.2•affineNormal p P Q L M c d z.1 =
      w.2•affineNormal p P Q L M c d w.1:=(normalPull p E).symm.injective h
  have hk:z.2=w.2:=by
    have hk:=congrArg Prod.snd hh
    simpa [affineNormal,smul_eq_mul] using hk
  have h1:=congrArg (fun v:FormP p=>v.1 0) hh
  have h2:=congrArg (fun v:FormP p=>v.1 2) hh
  have h1':z.2*z.1.1=w.2*w.1.1:=by simpa [affineNormal,Pi.smul_apply,smul_eq_mul] using h1
  have h2':z.2*z.1.2=w.2*w.1.2:=by simpa [affineNormal,Pi.smul_apply,smul_eq_mul] using h2
  rw [←hk] at h1' h2'
  exact Prod.ext (Prod.ext (mul_left_cancel₀ hz' h1') (mul_left_cancel₀ hz' h2')) hk

theorem matchedBand_subset (P Q:Fin 3→ZMod p) (L M:Fin 2→ZMod p) (c d:ZMod p)
    (A:Finset (Point p)) (t e:ℤ) (ht:0 < t) (htn:3*(A.card:ℤ) ≤ 4*t)
    (E:Lift p≃ₗ[ZMod p] Lift p) (U:Finset (Plane p))
    (hU:∀ a∈U,∃ h∈T p A t e,∃ k:ZMod p,k≠0 ∧
       evalForm p h=k•((evalForm p (affineNormal p P Q L M c d a)).comp E.toLinearMap)):
    matchedBand p P Q L M c d E U⊆R p A t:=by
  classical
  intro h hh
  obtain ⟨⟨a,k⟩,hz,rfl⟩:=mem_image.mp hh
  obtain ⟨ha,hk⟩:=mem_product.mp hz
  have hk':k≠0:=(mem_erase.mp hk).1
  obtain ⟨f,hf,j,hj,he⟩:=hU a ha
  have hpull:=normalPull_match p E f (affineNormal p P Q L M c d a) j he
  have hbase:f=j•(normalPull p E).symm (affineNormal p P Q L M c d a):=by
    have h:=congrArg (normalPull p E).symm hpull
    rwa [LinearEquiv.symm_apply_apply,map_smul] at h
  have hd:=D_smul p A ((normalPull p E).symm (affineNormal p P Q L M c d a)) j hj
  rw [←hbase] at hd
  have hd':D p A ((normalPull p E).symm (k•affineNormal p P Q L M c d a))=D p A f:=by
    rw [map_smul,D_smul p A _ k hk',←hd]
  have hscore: t ≤ D p A f:=(thin_ray_mem p A t e ht f hf).1
  have hupper:=D_upper p A f
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [hd']
  exact ⟨hscore,by omega⟩

/-- This is the exact diffuse leaf's tail inequality on the genuine
regular-model branch: matched dense graph of sufficiently high
score. No claim that an arbitrary diffuse band contains such a graph. -/
theorem regular_graph_diffuse_tail (h2:(2:ZMod p)≠0) (hp:24 ≤ p)
    (P Q:Fin 3→ZMod p) (hind:independent P Q)
    (hreg:∀ w:Plane p,w≠0→¬(q P w=0∧q Q w=0))
    (L M:Fin 2→ZMod p) (c d:ZMod p)
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (t e:ℤ) (ht:0 < t) (htn:3*(A.card:ℤ) ≤ 4*t)
    (E:Lift p≃ₗ[ZMod p] Lift p) (U:Finset (Plane p))
    (hU:∀ a∈U,∃ h∈T p A t e,∃ k:ZMod p,k≠0 ∧
       evalForm p h=k•((evalForm p (affineNormal p P Q L M c d a)).comp E.toLinearMap))
    (hholes:16*holes p U ≤ p^2):
    ∃ B⊆R p A t, (p:ℤ)^3*(A.card:ℤ)^2 ≤ 96*(B.card:ℤ)*t^2 ∧
      ∀ (j:ℕ), 0 < j → ∀ s:ℤ,0 < s →
        let X:=A.filter fun x=>s ≤ ∑ h∈B,I p h x
        ((X.card:ℤ)*s^4)^j ≤ ((26:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  classical
  let B:=matchedBand p P Q L M c d E U
  have hBcard:=matchedBand_card p P Q L M c d E U
  change B.card=U.card*(p-1) at hBcard
  have hucard:U.card ≤ p^2:=by simpa [Fintype.card_prod,ZMod.card,pow_two] using card_le_univ U
  have hm:16*(p^2-U.card) ≤ p^2:=hholes
  let q':ℤ:=p
  let n:ℤ:=A.card
  let b:ℤ:=B.card
  let u:ℤ:=U.card
  have hp':24 ≤ q':=by unfold q'; exact_mod_cast hp
  have hp0:0 < q':=by omega
  have hn:0 ≤ n:=by positivity
  have hb:0 ≤ b:=by positivity
  have hu:0 ≤ u:=by positivity
  have hu':u ≤ q'^2:=by unfold u q'; exact_mod_cast hucard
  have hm':16*(q'^2-u) ≤ q'^2:=by
    have hh:(16:ℤ)*((p^2-U.card:ℕ):ℤ) ≤ (p^2:ℕ):=by exact_mod_cast hm
    rw [Nat.cast_sub hucard,Nat.cast_pow] at hh
    exact hh
  have hb':b=u*(q'-1):=by
    unfold b u q'
    rw [hBcard,Nat.cast_mul,Nat.cast_sub (by omega:1 ≤ p),Nat.cast_one]
  have hbu:b ≤ q'^3:=by
    have h:=mul_le_mul_of_nonneg_right hu' (show 0 ≤ q'-1 by omega)
    rw [hb'] 
    nlinarith only [h,sq_nonneg q']
  have hbl:q'^3 ≤ 2*b:=by
    -- avoid division in the lower bound: 15p² ≤ 16u.
    have hUlow:15*q'^2 ≤ 16*u:=by linarith
    have hUlow':15*q'^2*(q'-1) ≤ 16*u*(q'-1):=by
      exact mul_le_mul_of_nonneg_right hUlow (by omega)
    have hqmul:12*q'^2 ≤ q'^3:=by
      have h:=mul_nonneg (sq_nonneg q') (show 0 ≤ q'-12 by omega)
      nlinarith only [h]
    nlinarith only [hUlow',hb',hqmul]
  have htn':3*n ≤ 4*t:=htn
  have hsq:(3*n)^2 ≤ (4*t)^2:=pow_le_pow_left₀ (by positivity) htn' 2
  have hbt:0 ≤ b*t^2:=by positivity
  have hpMass:q'^3*n^2 ≤ 96*b*t^2:=by
    have h1:=mul_le_mul_of_nonneg_right hbl (sq_nonneg n)
    have h2:=mul_le_mul_of_nonneg_left hsq hb
    nlinarith only [h1,h2,hbt]
  have hnmax:n ≤ 26*q'^2:=by
    unfold n q'
    exact_mod_cast (actual_regular_mid_thin p h2 hp P Q hind hreg L M c d A cap t e ht htn E U hU hholes)
  refine ⟨B,matchedBand_subset p P Q L M c d A t e ht htn E U hU, hpMass,?_⟩
  intro j hj s hs X
  have hX:A.filter (fun x=>s ≤ ∑ h∈B,I p h x)=X:=rfl
  have hXcard:X.card ≤ A.card:=card_le_card (filter_subset _ _)
  have hXn:(X.card:ℤ) ≤ 26*q'^2:=(by unfold n; exact_mod_cast hXcard : (X.card:ℤ) ≤ n).trans hnmax
  have hX0:0 ≤ (X.card:ℤ):=by positivity
  have hpow:((X.card:ℤ)*s^4) ≤ 26*q'^8*b^2:=by
    by_cases he:X.Nonempty
    · obtain ⟨x,hx⟩:=he
      have hscore:s ≤ ∑ h∈B,I p h x:=(mem_filter.mp hx).2
      have hscore' : (∑ h∈B,I p h x) ≤ b:=by
        calc
          _ ≤ ∑ _h∈B,(1:ℤ) := sum_le_sum fun h _=>by unfold I; split <;> omega
          _=b:=by simp [b]
      have hsB:=hscore.trans hscore'
      have h4:s^4 ≤ b^4:=pow_le_pow_left₀ hs.le hsB 4
      have hb2:b^2 ≤ q'^6:=by
        have h:=pow_le_pow_left₀ hb hbu 2
        rwa [←pow_mul] at h
      have h1:=mul_le_mul_of_nonneg_right hXn (show 0 ≤ s^4 by positivity)
      have h2:=mul_le_mul_of_nonneg_left h4 (show 0 ≤ 26*q'^2 by positivity)
      have h3:=mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 26*q'^2*b^2 by positivity)
      nlinarith only [h1,h2,h3]
    · have hz:X.card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
      rw [hz,Nat.cast_zero,zero_mul]
      positivity
  have hpowj:=pow_le_pow_left₀ (show 0 ≤ (X.card:ℤ)*s^4 by positivity) hpow j
  have hmul:=mul_le_mul_of_nonneg_left (show 1 ≤ q' by omega)
    (show 0 ≤ (26*q'^8*b^2)^j by positivity)
  exact hpowj.trans (by simpa only [mul_one] using hmul)

end Green68ProjectiveRegularGraphTailBudget
end

/-! Credit @eetswa7 (AI-assisted). Exact diffuse leaf reduction;
low-score branch versus high-score branch devoid of dense regular
quadratic normal graphs. The high-score regular graph case has
a constructive verified tail budget. This is a modular verification
against the actual canonical parent, not a submission receipt. -/
open Finset
open scoped Classical
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1
open Green68MaximalActualThinBand Green68AnchoredDirectionCapCore
open Green68ActualAffineSliceNarrow Green68ProjectiveRegularCanonicalTransport
open Green68IndependentQuadraticNormal Green68ProjectiveAffineQuadraticNormal
open Green68ActualSignedDensityBudget Green68ProjectiveRegularGraphTailBudget

/-- The exact positive geometric case already handled by the
constructive regular-graph tail theorem. -/
private def HasDenseRegularGraph (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)) (t:ℤ) : Prop :=
  ∃ (P Q:Fin 3→ZMod p) (L M:Fin 2→ZMod p) (c d:ZMod p)
    (E:Lift p≃ₗ[ZMod p] Lift p) (U:Finset (Plane p)) (e:ℤ),
    independent P Q ∧
    (∀ w:Plane p,w≠0→¬(q P w=0∧q Q w=0)) ∧
    16*holes p U ≤ p^2 ∧
    ∀ a∈U,∃ h∈T p A t e,∃ k:ZMod p,k≠0 ∧
       evalForm p h=k•((evalForm p (affineNormal p P Q L M c d a)).comp E.toLinearMap)

def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → 2 * (p : ℤ)^2 ≤ (A.card : ℤ) →
    24 ≤ p →
    let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
    let D := fun h => ∑ x ∈ A, I h x
    let P := (p : ℤ)^3 * (A.card : ℤ)^2
    let R := fun t : ℤ => univ.filter fun h => t ≤ D h ∧ D h < 2*t
    let good := fun t : ℤ => 1 ≤ t ∧ t ≤ (A.card : ℤ) ∧ P ≤ 64 * ((R t).card : ℤ) * t^2
    ∀ t : ℤ, good t → (∀ u : ℤ, good u → u ≤ t) →
      (A.card : ℤ)^2 ≤ 384 * (p : ℤ)^3 * t →
      (p : ℤ) * (A.card : ℤ) ≤ 73728 * t^2 →
      (∀ z : (ZMod p × (Fin 4 → ZMod p)), z≠0 →
        (p:ℤ) * (((R t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card:ℤ)^j <
          ((R t).card:ℤ)^j) →
      4*t < 3*(A.card:ℤ) →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)


def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → 2 * (p : ℤ)^2 ≤ (A.card : ℤ) →
    24 ≤ p →
    let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
    let D := fun h => ∑ x ∈ A, I h x
    let P := (p : ℤ)^3 * (A.card : ℤ)^2
    let R := fun t : ℤ => univ.filter fun h => t ≤ D h ∧ D h < 2*t
    let good := fun t : ℤ => 1 ≤ t ∧ t ≤ (A.card : ℤ) ∧ P ≤ 64 * ((R t).card : ℤ) * t^2
    ∀ t : ℤ, good t → (∀ u : ℤ, good u → u ≤ t) →
      (A.card : ℤ)^2 ≤ 384 * (p : ℤ)^3 * t →
      (p : ℤ) * (A.card : ℤ) ≤ 73728 * t^2 →
      (∀ z : (ZMod p × (Fin 4 → ZMod p)), z≠0 →
        (p:ℤ) * (((R t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card:ℤ)^j <
          ((R t).card:ℤ)^j) →
      3*(A.card:ℤ) ≤ 4*t → ¬HasDenseRegularGraph p A t →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)


theorem canonical_isCap (p:ℕ) [Fact p.Prime] (S:Finset (Fin 4→ZMod p))
    (hc : Green68.MeetsLinesInAtMost 2 S) : IsCap (K:=ZMod p) S := by
  classical
  intro x hx y hy hxy t h0 h1 hz
  let z := (1-t) • x+t • y
  have hzx : z≠x := by
    intro he
    have h : z-x=t • (y-x) := by dsimp [z]; module
    rw [he,sub_self] at h
    exact (smul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm hxy))) h.symm
  have hzy : z≠y := by
    intro he
    have h : z-y=(1-t) • (x-y) := by dsimp [z]; module
    rw [he,sub_self] at h
    exact (smul_ne_zero (sub_ne_zero.mpr h1.symm) (sub_ne_zero.mpr hxy)) h.symm
  let T : Finset (Fin 4→ZMod p) := {x,y,z}
  have hT : T⊆S := by
    intro a ha
    simp only [T,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hz
  apply hc T hT (by simp [T,hxy,Ne.symm hzx,Ne.symm hzy])
  refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨x,y-x,?_⟩
  intro a ha
  change a ∈ T at ha
  simp only [T,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · exact ⟨t,by dsimp [z]; module⟩

/-- Abstract bounded-cardinality tail, valid for arbitrary form sets. -/
theorem bounded_tail (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (B:Finset (FormP p))
    (C:ℕ) (hC:(A.card:ℤ)*(B.card:ℤ)^2 ≤ (C:ℤ)*(p:ℤ)^8)
    (j:ℕ) (s:ℤ) (hs:0 < s):
    let X:=A.filter fun x=>s ≤ ∑ h∈B,I p h x
    ((X.card:ℤ)*s^4)^j ≤ ((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  classical
  intro X
  have hXcard:X.card ≤ A.card:=card_le_card (filter_subset _ _)
  have hXcard':(X.card:ℤ) ≤ A.card:=by exact_mod_cast hXcard
  have hp0:1 ≤ (p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have hpow:((X.card:ℤ)*s^4) ≤ (C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2:=by
    by_cases he:X.Nonempty
    · obtain ⟨x,hx⟩:=he
      have hscore:s ≤ ∑ h∈B,I p h x:=(mem_filter.mp hx).2
      have hscore' : (∑ h∈B,I p h x) ≤ (B.card:ℤ):=by
        calc
          _ ≤ ∑ _h∈B,(1:ℤ) := sum_le_sum fun h _=>by unfold I; split <;> omega
          _=_:=by simp
      have h4:s^4 ≤ (B.card:ℤ)^4:=pow_le_pow_left₀ hs.le (hscore.trans hscore') 4
      have h1:=mul_le_mul_of_nonneg_right hXcard' (show 0 ≤ s^4 by positivity)
      have h2:=mul_le_mul_of_nonneg_left h4 (show 0 ≤ (A.card:ℤ) by positivity)
      have h3:=mul_le_mul_of_nonneg_right hC (show 0 ≤ (B.card:ℤ)^2 by positivity)
      nlinarith only [h1,h2,h3]
    · have hz:X.card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
      rw [hz,Nat.cast_zero,zero_mul]
      positivity
  have hpowj:=pow_le_pow_left₀ (show 0 ≤ (X.card:ℤ)*s^4 by positivity) hpow j
  have hmul:=mul_le_mul_of_nonneg_left hp0
    (show 0 ≤ ((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j by positivity)
  exact hpowj.trans (by simpa only [mul_one] using hmul)

theorem small_field_budget (p:ℕ) [Fact p.Prime] (hp:p < 24)
    (A:Finset (Point p)) (B:Finset (FormP p)):
    (A.card:ℤ)*(B.card:ℤ)^2 ≤ ((24^6:ℕ):ℤ)*(p:ℤ)^8:=by
  have hA:A.card ≤ p^4:=by simpa [Point,ZMod.card] using card_le_univ A
  have hB:B.card ≤ p^5:=by
    simpa [FormP,Fintype.card_prod,ZMod.card,pow_succ] using card_le_univ B
  have h1:(A.card:ℤ) ≤ (p:ℤ)^4:=by exact_mod_cast hA
  have h2:(B.card:ℤ) ≤ (p:ℤ)^5:=by exact_mod_cast hB
  have h3:((B.card:ℤ)^2) ≤ (p:ℤ)^10:=by
    simpa only [←pow_mul] using pow_le_pow_left₀ (show 0 ≤ (B.card:ℤ) by positivity) h2 2
  have h4:=mul_le_mul h1 h3 (show 0 ≤ (B.card:ℤ)^2 by positivity)
    (show 0 ≤ (p:ℤ)^4 by positivity)
  have hp':(p:ℤ) ≤ 24:=by exact_mod_cast hp.le
  have h5:((p:ℤ)^6) ≤ 24^6:=pow_le_pow_left₀ (by positivity) hp' 6
  have h6:=mul_le_mul_of_nonneg_right h5 (show 0 ≤ (p:ℤ)^8 by positivity)
  calc
    _ ≤ (p:ℤ)^4*(p:ℤ)^10 := h4
    _ = (p:ℤ)^6*(p:ℤ)^8 := by rw [←pow_add,←pow_add]
    _ ≤ 24^6*(p:ℤ)^8 := h6
    _ = ((24^6:ℕ):ℤ)*(p:ℤ)^8 := by norm_num

theorem enlarge_tail_constant (p C L:ℕ) [Fact p.Prime] (hCL:C ≤ L)
    (B:Finset (FormP p)) (j:ℕ):
    ((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ) ≤ ((L:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  have h:(C:ℤ) ≤ L:=by exact_mod_cast hCL
  have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (show 0 ≤ (p:ℤ)^8 by positivity))
    (show 0 ≤ (B.card:ℤ)^2 by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 j) (by positivity)

/-- Both remaining branches retain every original diffuse hypothesis.
The geometric branch is solved, and p < 24 is dealt with directly. -/
theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3.H2 := by
  classical
  intro h1 h2
  unfold OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3.H2
  intro j hj
  obtain ⟨L1,hL1,f1⟩:=h1 j hj
  obtain ⟨L2,hL2,f2⟩:=h2 j hj
  let L:=24^6+26+L1+L2
  refine ⟨L,by unfold L; omega,?_⟩
  intro p inst A hcap hlarge I D P R good t ht hm hs hvar hnc
  have hmass:P ≤ 64*(R t).card*t^2:=ht.2.2
  have htt:0 < t:=by have :=ht.1; omega
  by_cases hp:24 ≤ p
  · by_cases hlo:4*t < 3*(A.card:ℤ)
    · obtain ⟨B,hB,hBP,hBT⟩:=f1 p A hcap hlarge hp t ht hm hs hvar hnc hlo
      refine ⟨B,hB,hBP,?_⟩
      intro s hs hhigh X
      have hh:=hBT s hs hhigh
      exact hh.trans (enlarge_tail_constant p L1 L (by unfold L; omega) B j)
    · have hhi:3*(A.card:ℤ) ≤ 4*t:=by omega
      by_cases hg:HasDenseRegularGraph p A t
      · obtain ⟨P',Q',L',M',c,d,E,U,e,hind,hreg,hholes,hU⟩:=hg
        have htwo:(2:ZMod p)≠0:=by
          intro h
          have hd:p∣2 :=(ZMod.natCast_eq_zero_iff 2 p).mp (by exact h)
          have hle:=Nat.le_of_dvd (by decide : 0 < 2) hd
          omega
        obtain ⟨B,hB,hBP,hBT⟩:=regular_graph_diffuse_tail p htwo hp P' Q' hind hreg L' M' c d A
          (canonical_isCap p A hcap) t e htt hhi E U hU hholes
        refine ⟨B,hB,hBP,?_⟩
        intro s hs hhigh X
        have hh:=hBT j hj s hs
        exact hh.trans (enlarge_tail_constant p 26 L (by unfold L; omega) B j)
      · obtain ⟨B,hB,hBP,hBT⟩:=f2 p A hcap hlarge hp t ht hm hs hvar hnc hhi hg
        refine ⟨B,hB,hBP,?_⟩
        intro s hs hhigh X
        have hh:=hBT s hs hhigh
        exact hh.trans (enlarge_tail_constant p L2 L (by unfold L; omega) B j)
  · have hp':p < 24:=by omega
    have h96: P ≤ 96*((R t).card:ℤ)*t^2:=by nlinarith only [hmass,show 0 ≤ ((R t).card:ℤ)*t^2 by positivity]
    refine ⟨R t,Subset.rfl,h96,?_⟩
    intro s hs hhigh X
    exact (bounded_tail p A (R t) (24^6) (small_field_budget p hp' A (R t)) j s hs).trans
      (enlarge_tail_constant p (24^6) L (by unfold L; omega) (R t) j)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1
