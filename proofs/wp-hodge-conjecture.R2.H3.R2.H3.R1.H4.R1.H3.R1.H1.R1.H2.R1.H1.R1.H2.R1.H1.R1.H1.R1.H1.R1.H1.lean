import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1. Credit: @drdedge.
/-!
# Regularity along a moving projective incidence fibre

In the reduced total ring the moving coordinate minus its marked value
is a non-zero-divisor. A chain of prime ideals in the fibre therefore
gives the lower bound for local dimension.

For the upper bound it is essential to lift equations of the reduced
fibre, not merely to differentiate the input system. In every prime
below the evaluation ideal, the two parameter coordinates satisfy the
same relations over the coefficient ring as at the marked point.
The first coordinate is transcendental and the second algebraic over it.
Descend fibre equations to this coefficient ring, transfer radical
membership at each such prime and clear denominators locally. On a
vertical line these equations recover the whole fibre tangent test.
A simple root removes the second parameter direction.

Projective charts follow Xavier Butler, OMA #412842.
https://github.com/lefttosolve2/open-math-agents/pull/412842
-/
section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2. Credit: @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1532
-- Compactness and scaling proof from @chrisneeley.
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GraphAtlas

variable {m n a d : ℕ}
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring


noncomputable def coord (k : Fin (n+1)) (x : HSpace n) (i : Fin (n+1)) : ℂ :=
  x (i,k) / x (k,k)

lemma diagonal {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt z (k,k) ≠ 0 := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  exact div_ne_zero (mul_ne_zero hk (star_ne_zero.mpr hk)) (normSum_ne_zero' nz)

lemma normalize {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    coord k (projPt z) = (z k)⁻¹ • z := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  have nd := normSum_ne_zero' nz
  have ns := star_ne_zero.mpr hk
  funext i
  change (z i * star (z k) / _) / (z k * star (z k) / _) = (z k)⁻¹ * z i
  field_simp

lemma nonzero_at {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (h : projPt z (k,k) ≠ 0) :
    z k ≠ 0 := by
  intro e
  apply h
  simp [projPt,e]

/-- All nonzero representatives in the same projector fibre are proportional. -/
lemma proportional {z w : Fin (n+1) → ℂ} (_hz : z ≠ 0) (hw : w ≠ 0)
    (eq : projPt z = projPt w) : ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have nk : z k ≠ 0 := nonzero_at (eq.symm ▸ diagonal hk)
  have e := congrArg (coord k) eq
  rw [normalize nk,normalize hk] at e
  exact ⟨z k * (w k)⁻¹,mul_ne_zero nk (inv_ne_zero hk),by
    rw [mul_smul,← e,smul_inv_smul₀ nk]⟩

end GraphAtlas
end
section
open Set Filter Topology OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace SegreGraph
variable {m n N d : ℕ} (e : Fin (N+1) ≃ Fin (m+1) × Fin (n+1))
abbrev V (k : ℕ) := Fin (k+1) → ℂ
noncomputable section

def enc (x : HSpace m) (y : HSpace n) : HSpace N :=
  fun a => x ((e a.1).1,(e a.2).1) * y ((e a.1).2,(e a.2).2)
def first (z : HSpace N) : HSpace m :=
  fun a => ∑ j, z (e.symm (a.1,j),e.symm (a.2,j))
def last (z : HSpace N) : HSpace n :=
  fun a => ∑ j, z (e.symm (j,a.1),e.symm (j,a.2))
def tens (v : V m) (w : V n) : V N :=
  fun i => v (e i).1 * w (e i).2
def row (i : Fin (m+1)) : Fin (n+1) → Fin (N+1) := fun j => e.symm (i,j)

lemma first_diff : ContDiff ℝ ω (first e) := by unfold first; fun_prop
lemma last_diff : ContDiff ℝ ω (last e) := by unfold last; fun_prop
lemma enc_diff : ContDiff ℝ ω (fun p : HSpace m × HSpace n => enc e p.1 p.2) := by
  unfold enc
  fun_prop

lemma row_tens (v : V m) (w : V n) (i) :
    tens e v w ∘ row e i = v i • w := by
  funext j
  simp [tens,row]

lemma ne_tens {v : V m} {w : V n} (nv : v ≠ 0) (nw : w ≠ 0) : tens e v w ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact nv (funext h)
  intro he
  exact smul_ne_zero hi nw ((row_tens e v w i).symm.trans (congrArg (· ∘ row e i) he))

lemma proj_tens (v : V m) (w : V n) :
    projPt (tens e v w) = enc e (projPt v) (projPt w) := by
  have eq : ∑ i, tens e v w i * star (tens e v w i) =
      (∑ i, v i * star (v i)) * ∑ j, w j * star (w j) := by
    unfold tens
    rw [e.sum_comp (fun p => v p.1 * w p.2 * star (v p.1 * w p.2)),
      Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul]
    ring
  funext a
  simp only [projPt,enc,eq,div_mul_div_comm]
  congr 1
  simp only [tens,star_mul]
  ring

lemma trace {k : ℕ} {v : V k} (nv : v ≠ 0) : ∑ j, projPt v (j,j) = 1 := by
  simp only [projPt,← Finset.sum_div]
  exact div_self (GraphAtlas.normSum_ne_zero' nv)

lemma first_enc (x : HSpace m) {w : V n} (nw : w ≠ 0) :
    first e (enc e x (projPt w)) = x := by
  funext i
  simp [first,enc,← Finset.mul_sum,trace nw]

lemma last_enc {v : V m} (nv : v ≠ 0) (y : HSpace n) :
    last e (enc e (projPt v) y) = y := by
  funext i
  simp [last,enc,← Finset.sum_mul,trace nv]

lemma row_proj {v : V m} {w : V n} (nv : v ≠ 0) (nw : w ≠ 0)
    {z : V N} (nz : z ≠ 0) (eq : projPt z = enc e (projPt v) (projPt w)) (i)
    (nr : z ∘ row e i ≠ 0) : projPt (z ∘ row e i) = projPt w := by
  obtain ⟨c,nc,rfl⟩ := GraphAtlas.proportional nz (ne_tens e nv nw) (eq.trans (proj_tens e v w).symm)
  have e' : (c • tens e v w) ∘ row e i = (c * v i) • w := by
    rw [mul_smul,← row_tens e]
    rfl
  rw [e'] at nr ⊢
  exact GraphAtlas.projPt_smul _ (fun h => nr (by rw [h,zero_smul]))
end
end SegreGraph
open Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace Resolve
variable {n : ℕ}
lemma projector_analytic {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    ContDiffAt ℝ ω projPt z := by
  apply contDiffAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).contDiff.contDiffAt
  have h (j k : Fin (n+1)) :
      ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (e k))
  have d : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    ContDiffAt.sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (GraphAtlas.normSum_ne_zero' nz))

lemma ratio_analytic {m : ℕ} (a b : HSpace m → ℂ) {x : HSpace m}
    (da : ContDiffAt ℝ ω a x) (db : ContDiffAt ℝ ω b x) (ne : b x ≠ 0) :
    ContDiffAt ℝ ω (fun y => a y / b y) x := by
  simp only [div_eq_mul_inv]
  exact da.mul (db.inv ne)

lemma coord_analytic {x : HSpace n} {i : Fin (n+1)} (hx : x (i,i) ≠ 0) :
    ContDiffAt ℝ ω (fun y : HSpace n => fun j => y (j,i) / y (i,i)) x := by
  have c (j : Fin (n+1) × Fin (n+1)) :
      ContDiffAt ℝ ω (fun y : HSpace n => y j) x :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) j).contDiff.contDiffAt
  exact contDiffAt_pi.mpr fun j => ratio_analytic _ _ (c (j,i)) (c (i,i)) hx
end Resolve
end
section
noncomputable section
namespace SegreGraph
open Set Filter Topology OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {s n k a m : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  (e : Fin (a+1) ≃ Fin 3 × Fin (k+1))
abbrev Triple (s n : ℕ) := ℂ × ℂ × HSpace s × HSpace n
def base (u b : ℂ) : V 2 := ![1,u,b]
lemma base0 (u b : ℂ) : base u b 0 ≠ 0 := one_ne_zero
lemma basene (u b : ℂ) : base u b ≠ 0 := fun h => base0 u b (congrFun h 0)

def triple (y : Triple s n) : HSpace a :=
  enc e (projPt (base y.1 y.2.1)) (enc d y.2.2.1 y.2.2.2)

lemma triple_diff : ContDiff ℝ ω (triple d e) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have db : ContDiffAt ℝ ω (fun y : Triple s n => base y.1 y.2.1) x := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact contDiffAt_fst
    · exact contDiffAt_fst.comp _ contDiffAt_snd
  have h : ContDiffAt ℝ ω (fun y : Triple s n => y.2.2) x := by fun_prop
  have p := (Resolve.projector_analytic (basene x.1 x.2.1)).comp
    (f := fun y : Triple s n => base y.1 y.2.1) x db
  have q := (enc_diff d).contDiffAt.comp (f := fun y : Triple s n => y.2.2) x h
  exact (enc_diff e).contDiffAt.comp x (p.prodMk q)
end SegreGraph
end
end
section
noncomputable section
namespace SegreGraph
open Set Filter Topology OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {s n k a m : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  (e : Fin (a+1) ≃ Fin 3 × Fin (k+1))

abbrev D (s n : ℕ) := Fin 3 × Fin (s+1) × Fin (n+1)
def raw (r : V 2) (v : V s) (w : V n) (i : D s n) : ℂ :=
  r i.1 * v i.2.1 * w i.2.2

def flatten := e.trans (Equiv.prodCongr (Equiv.refl _) d)

lemma raw_eq (r : V 2) (v : V s) (w : V n) :
    raw r v w ∘ flatten d e = tens e r (tens d v w) := by
  funext i
  simp [raw,flatten,tens,mul_assoc]

def family (T : Set (D s n → ℂ)) (u b : ℂ) :=
  {x : HSpace s × HSpace n | ∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ (projPt v,projPt w) = x ∧
      raw (base u b) v w ∈ T}

open MvPolynomial
variable {L : Type} [CommRing L] [Algebra L ℂ]
def zeros (T : Set (MvPolynomial (D s n) L)) :=
  {z : D s n → ℂ | ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) z P = 0}
end SegreGraph
end
end
noncomputable section
namespace SegreGraph
open OMA.S_wp_hodge_conjecture Set MvPolynomial
variable {s n k N : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
  (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  (e : Fin (N+1) ≃ Fin 3 × Fin (k+1))
  (T : Set (MvPolynomial (D s n) L)) (q : ℂ → ℂ → ℂ)
  (hom : ∀ P ∈ T, ∃ r, P.IsHomogeneous r)
  (pure : ∀ x ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), x = raw r v w)

include hom in
lemma scale_zero {x : D s n → ℂ} (hx : x ∈ zeros T) (c : ℂ) : c • x ∈ zeros T := by
  intro p hp
  obtain ⟨r,hr⟩ := hom p hp
  let P := MvPolynomial.map (algebraMap L ℂ) p
  have eq (z : D s n → ℂ) : eval₂Hom (algebraMap L ℂ) z p = eval z P := by
    unfold P
    rw [eval_map]
    rfl
  rw [eq,GraphAtlas.eval_smul (hr.map (algebraMap L ℂ)),← eq,hx p hp,mul_zero]
end SegreGraph
end
section
open Set MvPolynomial
namespace Orbit
variable {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}
noncomputable def pt (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ) :
    MvPolynomial Bool L →+* ℂ := eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then t else a)

end Orbit

end

section
open Set MvPolynomial
namespace Orbit
variable {ι L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

def pair (t a : ℂ) := fun i : Bool => if i then t else a
def joint (t a : ℂ) (x : ι → ℂ) := Sum.elim x (pair t a)

end Orbit

end

section
open Set MvPolynomial
namespace Orbit
variable {ι R : Type} [CommRing R]

/-- Lift a polynomial over a field of fractions to one with coefficients in the ring.
The common denominator remains nonzero at the original specialization. -/
lemma clear_scale (φ : R →+* ℂ) (p : MvPolynomial ι ℂ)
    (mem : ∀ i ∈ p.support, coeff i p ∈ Subfield.closure (φ.range : Set ℂ)) :
    ∃ (q : MvPolynomial ι R) (d : R), φ d ≠ 0 ∧ MvPolynomial.map φ q = φ d • p := by
  classical
  have lift : ∀ s : Finset (ι →₀ ℕ), s ⊆ p.support →
      ∃ (q : MvPolynomial ι R) (d : R), φ d ≠ 0 ∧
      MvPolynomial.map φ q = C (φ d) * ∑ i ∈ s, monomial i (coeff i p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0,1,by simp,by simp⟩
    | @insert i s ni ih =>
      intro sub
      have h := mem i (sub (Finset.mem_insert_self _ _))
      rw [Subfield.mem_closure_iff, Subring.closure_eq] at h
      obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := h
      have nb : φ b ≠ 0 := by
        intro e
        have hn := mem_support_iff.mp (sub (Finset.mem_insert_self i s))
        exact hn (he.symm.trans (by rw [e,div_zero]))
      obtain ⟨q,d,nd,eq⟩ := ih (fun j hj => sub (Finset.mem_insert_of_mem hj))
      refine ⟨C d * monomial i a + C b * q,b*d,by rw [map_mul]; exact mul_ne_zero nb nd,?_⟩
      rw [map_add,map_mul,map_mul,map_C,map_C,map_monomial,eq,map_mul,
        Finset.sum_insert ni,monomial_eq,monomial_eq,(div_eq_iff nb).mp he,map_mul,map_mul]
      ring
  obtain ⟨q,d,nd,eq⟩ := lift p.support (by rfl)
  rw [← p.as_sum] at eq
  exact ⟨q,d,nd,eq.trans C_mul'⟩
end Orbit

end

section
open Set MvPolynomial
namespace Orbit
variable {ι : Type}
theorem descend (K : Subfield ℂ) [IsGalois K ℂ] (W V : Submodule ℂ (MvPolynomial ι ℂ))
    (stable : ∀ p ∈ W, ∀ τ : ℂ ≃ₐ[K] ℂ, MvPolynomial.map τ.toRingEquiv.toRingHom p ∈ W)
    (known : ∀ p ∈ W, (∀ i ∈ p.support, coeff i p ∈ K) → p ∈ V) :
    W ≤ V := by
  classical
  intro p hp
  by_contra bad
  have h : ∃ n, ∃ p ∈ W, p ∉ V ∧ p.support.card = n := ⟨_,p,hp,bad,rfl⟩
  obtain ⟨q,hq,nq,d⟩ := Nat.find_spec h
  have mini (r : MvPolynomial ι ℂ) (hr : r ∈ W) (small : r.support ⊂ q.support) : r ∈ V := by
    by_contra n
    exact Nat.find_min h (Finset.card_lt_card small |>.trans_eq d) ⟨r,hr,n,rfl⟩
  have qn : q ≠ 0 := fun e => nq (e.symm ▸ V.zero_mem)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp qn)
  let a := coeff i q
  have na : a ≠ 0 := mem_support_iff.mp hi
  have sub (x : ℂ) : (x • q).support ⊆ q.support := by
    intro k hk
    rw [mem_support_iff,coeff_smul,smul_eq_mul] at hk
    exact mem_support_iff.mpr (right_ne_zero_of_mul hk)
  have rat (j : ι →₀ ℕ) (hj : j ∈ (a⁻¹ • q).support) : coeff j (a⁻¹ • q) ∈ K := by
    have fix : ∀ τ : ℂ ≃ₐ[K] ℂ, τ (coeff j (a⁻¹ • q)) = coeff j (a⁻¹ • q) := by
      intro τ
      let r := MvPolynomial.map τ.toRingEquiv.toRingHom q
      have red (k : ι →₀ ℕ) (hk : k ∈ q.support) :
          τ (coeff k q) • q - coeff k q • r ∈ V := by
        refine mini _ (W.sub_mem (W.smul_mem _ hq) (W.smul_mem _ (stable q hq τ))) ?_
        have eq (l : ι →₀ ℕ) : coeff l (τ (coeff k q) • q - coeff k q • r) =
            τ (coeff k q) * coeff l q - coeff k q * τ (coeff l q) := by
          rw [coeff_sub,coeff_smul,coeff_smul,smul_eq_mul,smul_eq_mul, coeff_map]
          rfl
        have le : (τ (coeff k q) • q - coeff k q • r).support ⊆ q.support := by
          intro l hl
          rw [mem_support_iff,eq] at hl
          exact mem_support_iff.mpr (fun n => hl (by simp [n]))
        exact (Finset.ssubset_iff_of_subset le).mpr ⟨k,hk,by
          rw [mem_support_iff,eq]; simp [mul_comm]⟩
      let b := coeff j q
      have mem := V.sub_mem (V.smul_mem a (red j (sub _ hj))) (V.smul_mem b (red i hi))
      have lin : (a * τ b - b * τ a) • q ∈ V := by
        convert mem using 1
        change _ = a • (τ b • q - b • r) - b • (τ a • q - a • r)
        module
      have e : a * τ b - b * τ a = 0 := by
        by_contra ne
        exact nq (by simpa only [inv_smul_smul₀ ne] using V.smul_mem (a * τ b - b * τ a)⁻¹ (show
          (a * τ b - b * τ a) • q ∈ V from lin))
      rw [coeff_smul,smul_eq_mul,map_mul,map_inv₀]
      change (τ a)⁻¹ * τ b = a⁻¹ * b
      rw [inv_mul_eq_div,inv_mul_eq_div,div_eq_div_iff ((map_ne_zero_iff _ τ.injective).mpr na) na]
      exact (mul_comm _ _).trans (sub_eq_zero.mp e)
    obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).mpr fix
    exact hu ▸ u.property
  exact nq (by simpa only [smul_inv_smul₀ na] using V.smul_mem a (known _ (W.smul_mem _ hq) rat))
end Orbit

end

section
open Set MvPolynomial
namespace Orbit
variable {ι R L : Type} [CommRing R] [CommRing L] [Algebra L ℂ] {t a : ℂ}

theorem finite_point (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ) (a : ℂ) :
    Algebra.IsAlgebraic (Subfield.closure ((pt L t a).range : Set ℂ)) ℂ := by
  let A := Algebra.adjoin L ({t} : Set ℂ)
  let K := Subfield.closure ((pt L t a).range : Set ℂ)
  have hle : A.toSubring ≤ K.toSubring := by
    intro x hx
    apply Subfield.subset_closure
    change x ∈ Algebra.adjoin L ({t} : Set ℂ) at hx
    change x ∈ (pt L t a).range
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = t := hx
      exact ⟨X true,by simp [pt]⟩
    | algebraMap x => exact ⟨C x,by simp [pt]⟩
    | add x y _ _ h k => exact (pt L t a).range.add_mem h k
    | mul x y _ _ h k => exact (pt L t a).range.mul_mem h k
  let i : A →+* K := Subring.inclusion hle
  let : Algebra A K := i.toAlgebra
  let : IsScalarTower A K ℂ := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsAlgebraic A ℂ := ha
  have inj : Function.Injective i := fun x y e => Subtype.ext (congrArg (fun z : K => z.val) e)
  exact Algebra.IsAlgebraic.extendScalars inj

def central (φ : R →+* ℂ) (S : Set (ι → ℂ)) : Set (MvPolynomial ι ℂ) :=
  {p | ∃ q : MvPolynomial ι R, MvPolynomial.map φ q = p ∧ ∀ x ∈ S, eval x p = 0}

theorem span_specializations (φ : R →+* ℂ)
    [Algebra.IsAlgebraic (Subfield.closure (φ.range : Set ℂ)) ℂ]
    (S : Set (ι → ℂ)) (stable : ∀ τ : ℂ ≃+* ℂ, (∀ c, τ (φ c) = φ c) →
      ∀ x ∈ S, τ ∘ x ∈ S) (p : MvPolynomial ι ℂ) (hp : ∀ x ∈ S, eval x p = 0) :
    p ∈ Submodule.span ℂ (central φ S) := by
  let K := Subfield.closure (φ.range : Set ℂ)
  let : IsAlgClosure K ℂ := ⟨inferInstance,inferInstance⟩
  let : IsGalois K ℂ := IsGalois.mk
  let W : Submodule ℂ (MvPolynomial ι ℂ) :=
    { carrier := {q | ∀ x ∈ S, eval x q = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun {x y} h k z hz => by rw [map_add, h z hz, k z hz,add_zero]
      smul_mem' := fun c {p} h x hx => by rw [← C_mul',map_mul,h x hx,mul_zero] }
  refine descend K W _ ?_ ?_ (show p ∈ W from hp)
  · intro q hq τ x hx
    have inv : τ.symm ∘ x ∈ S := stable τ.symm.toRingEquiv (fun c =>
      τ.symm.commutes (⟨φ c,Subfield.subset_closure (show φ c ∈ φ.range from ⟨_,rfl⟩)⟩ : K)) x hx
    have e := map_eval τ.toRingEquiv.toRingHom (τ.symm ∘ x) q
    rw [hq _ inv,map_zero] at e
    have h : τ.toRingEquiv.toRingHom ∘ (τ.symm ∘ x) = x := funext fun i =>
      τ.apply_symm_apply _
    rw [h] at e
    exact e.symm
  · intro q hq mem
    obtain ⟨r,d,nd,e⟩ := clear_scale φ q mem
    have h : φ d • q ∈ Submodule.span ℂ (central φ S) :=
      Submodule.subset_span ⟨r,e,W.smul_mem (φ d) hq⟩
    simpa only [inv_smul_smul₀ nd] using
      (Submodule.span ℂ (central φ S)).smul_mem (φ d)⁻¹ h
end Orbit

end
section
-- Adapted from @drdedge's freezing argument, generalized to integral domains.
-- Source: https://github.com/drdedge/open-math-agents/blob/2eea21bb0a7de00af343fead67a60ac43301018c/proofs/wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.lean
noncomputable section
open Filter Topology Set Algebra
namespace PencilArc
variable {K : Type} [CommRing K] [IsDomain K] [Algebra K ℂ] {t : ℂ}

theorem frozen (ht : Transcendental K t) :
    ∃ L : Subalgebra K ℂ, Transcendental L t ∧
      Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ := by
  have ht' : AlgebraicIndepOn K id {t} :=
    (algebraicIndependent_singleton_iff (⟨t,rfl⟩ : ({t} : Set ℂ))).mpr ht
  obtain ⟨S,sub,b⟩ := exists_isTranscendenceBasis_superset ht'
  let i : S := ⟨t,sub rfl⟩
  let W : Set ℂ := ((↑) : S → ℂ) '' {i}ᶜ
  have e : Set.range ((↑) : S → ℂ) = W ∪ {t} := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      by_cases h : j = i
      · exact Or.inr (congrArg Subtype.val h)
      · exact Or.inl ⟨j,h,rfl⟩
    · rintro (⟨j,_,rfl⟩ | h)
      · exact ⟨j,rfl⟩
      · exact ⟨i,Eq.symm h⟩
  refine ⟨Algebra.adjoin K W,b.1.transcendental_adjoin (s := {i}ᶜ) (i := i) (by simp),?_⟩
  have ha := b.isAlgebraic
  rw [e,Algebra.adjoin_union_eq_adjoin_adjoin] at ha
  exact ha
end PencilArc
end

end
noncomputable section
open Filter Polynomial Topology
namespace PencilArc
abbrev G (t : ℂ) := Germ (𝓝 t) ℂ
variable {t : ℂ}
abbrev valAt (t : ℂ) : G t →+* ℂ := Germ.valueRingHom
abbrev germ (t : ℂ) : (ℂ → ℂ) →+* G t := Germ.coeRingHom _
def Reg (u : G t) : Prop := ∃ f : ℂ → ℂ, germ t f = u ∧ ContDiffAt ℂ 1 f t

lemma reg_const (c : ℂ) : Reg (germ t (fun _ => c)) :=
  ⟨_,rfl,contDiffAt_const⟩

lemma reg_unit {u : G t} (h : Reg u) (ne : valAt t u ≠ 0) : IsUnit u := by
  obtain ⟨f,rfl,hf⟩ := h
  change f t ≠ 0 at ne
  refine .of_mul_eq_one (germ t (fun x => (f x)⁻¹)) ?_
  rw [← map_mul, ← map_one (germ t)]
  apply Germ.coe_eq.mpr
  filter_upwards [hf.continuousAt.eventually_ne ne] with x hx
  exact mul_inv_cancel₀ hx

variable {R : Type} [CommRing R] (a : R →+* G t)
def atPt : R →+* ℂ := (valAt t).comp a

lemma implicit_root (h : ∀ r, Reg (a r)) (p : R[X]) (c : ℂ)
    (hc : (p.map (atPt a)).eval c = 0)
    (hd : ((p.map (atPt a)).derivative).eval c ≠ 0) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧ p.eval₂ a u = 0 := by
  choose f hf df using h
  let F := fun z : ℂ × ℂ =>
    ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z.1 * z.2 ^ i
  have ft (r : R) : f r t = atPt a r := congrArg (valAt t) (hf r)
  have eq (y : ℂ) : F (t,y) = (p.map (atPt a)).eval y := by
    rw [← eval₂_eq_eval_map, eval₂_eq_sum_range]
    simp only [F,ft]
  have dc : ContDiffAt ℂ 1 F (t,c) := by
    apply ContDiffAt.sum
    intro i _
    exact ((df _).comp (t,c) contDiffAt_fst).mul (contDiffAt_snd.pow _)
  let u := ((p.map (atPt a)).derivative).eval c
  have ds : fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ u := by
    have e : HasFDerivAt (fun w => F (t,w))
        (ContinuousLinearMap.toSpanSingleton ℂ u) c := by
      simp_rw [eq]
      exact ((p.map (atPt a)).hasDerivAt c).hasFDerivAt
    exact (((dc.differentiableAt one_ne_zero).hasFDerivAt).comp c
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) t c)).unique e
  have inv : (fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [ds]
    refine ⟨ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.toSpanSingleton ℂ u) (LinearMap.ker_eq_bot.mpr ?_)
      (LinearMap.range_eq_top.mpr ?_), rfl⟩
    · exact fun x y hxy => mul_right_cancel₀ hd hxy
    · exact fun y => ⟨y / u, div_mul_cancel₀ y hd⟩
  let g := dc.implicitFunction one_ne_zero inv
  refine ⟨germ t g, ⟨g,rfl,dc.contDiffAt_implicitFunction one_ne_zero inv⟩,
    dc.implicitFunction_apply_self one_ne_zero inv, ?_⟩
  have vanish : germ t (fun x => F (x,g x)) = 0 := by
    rw [← map_zero (germ t)]
    apply Germ.coe_eq.mpr
    filter_upwards [dc.eventually_apply_implicitFunction one_ne_zero inv] with x hx
    exact hx.trans ((eq c).trans hc)
  rw [eval₂_eq_sum_range]
  have aux : (fun x => F (x,g x)) = ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g ^ i := by
    funext x
    simp only [F,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  rw [aux] at vanish
  simpa only [map_sum,map_mul,map_pow,hf] using vanish
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {R : Type} [CommRing R] [IsDomain R]
lemma pseudo_step {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) (le : p.natDegree ≤ q.natDegree) :
    (C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)).degree <
      q.degree := by
  have pc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have qc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have f : (C p.leadingCoeff * q).degree = q.degree := by
    rw [degree_mul,degree_C pc,zero_add]
  conv_rhs => rw [← f]
  refine degree_sub_lt_left ?_ (mul_ne_zero (C_ne_zero.mpr pc) hq) ?_
  · rw [f,degree_mul_X_pow,degree_mul,degree_C qc,zero_add,
      degree_eq_natDegree hq,degree_eq_natDegree hp,← Nat.cast_add,Nat.add_sub_of_le le]
  · rw [leadingCoeff_mul_X_pow,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,mul_comm]

variable {t : ℂ} (a : R →+* G t)

lemma lift_all (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x))
    (c : ℂ) (p : R[X]) (hp : p ≠ 0) (root : p.eval₂ (atPt a) c = 0)
    (low : ∀ q : R[X], q ≠ 0 → q.eval₂ (atPt a) c = 0 → p.natDegree ≤ q.natDegree)
    (u : G t) (hu : p.eval₂ a u = 0) (q : R[X]) (hq : q.eval₂ (atPt a) c = 0) :
    q.eval₂ a u = 0 := by
  by_cases z : q = 0
  · simp [z]
  let r := C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)
  have small : r.degree < q.degree := pseudo_step hp z (low q z hq)
  have hr : r.eval₂ (atPt a) c = 0 := by simp [r,eval₂_mul,root,hq]
  have van : r.eval₂ a u = 0 := by
    by_cases hz : r = 0
    · simp [hz]
    have size : r.natDegree < q.natDegree := (natDegree_lt_natDegree_iff hz).mpr small
    exact lift_all ha reg c p hp root low u hu r hr
  have unit : IsUnit (a p.leadingCoeff) :=
    reg_unit (reg _) (fun h => leadingCoeff_ne_zero.mpr hp (ha (h.trans (map_zero (atPt a)).symm)))
  apply unit.mul_right_inj.mp
  simpa [r,eval₂_mul,hu] using van
termination_by q.natDegree

omit [IsDomain R] in
lemma extension (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x)) (c : ℂ) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧
      ∀ p : R[X], p.eval₂ (atPt a) c = 0 → p.eval₂ a u = 0 := by
  classical
  let := ha.isDomain (atPt a)
  let P := fun n : ℕ => ∃ p : R[X], p ≠ 0 ∧ p.eval₂ (atPt a) c = 0 ∧ p.natDegree = n
  by_cases h : ∃ n, P n
  · obtain ⟨p,hp,hc,deg⟩ := Nat.find_spec h
    have low (q : R[X]) (hq : q ≠ 0) (qz : q.eval₂ (atPt a) c = 0) : p.natDegree ≤ q.natDegree :=
      deg.trans_le (Nat.find_min' h ⟨q,hq,qz,rfl⟩)
    have pos : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq,eval₂_C] at hc
      exact hp (eq.trans (by rw [ha (hc.trans (map_zero (atPt a)).symm),map_zero]))
    have hd : ((p.map (atPt a)).derivative).eval c ≠ 0 := by
      have nz : p.derivative ≠ 0 := by
        intro bad
        have ne : (p.map (atPt a)).derivative ≠ 0 :=
          derivative_ne_zero.mpr (by rwa [natDegree_map_eq_of_injective ha])
        exact ne (by rw [derivative_map,bad,Polynomial.map_zero])
      rw [derivative_map,← eval₂_eq_eval_map]
      exact fun hz => (natDegree_derivative_lt pos).not_ge (low _ nz hz)
    obtain ⟨u,hu,uc,up⟩ := implicit_root a reg p c (by rwa [← eval₂_eq_eval_map]) hd
    exact ⟨u,hu,uc,lift_all a ha reg c p hp hc low u up⟩
  · refine ⟨_,reg_const c,rfl,?_⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact h ⟨_,p,hn,hp,rfl⟩
    simp [z]
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {t : ℂ}

def Good (S : Subring (G t)) : Prop := ∀ u ∈ S, Reg u ∧ (valAt t u = 0 → u = 0)

lemma good_extend {R : Type} [CommRing R] (a : R →+* G t) (reg : ∀ r, Reg (a r))
    (u : G t) (hu : Reg u)
    (all : ∀ p : R[X], p.eval₂ (atPt a) (valAt t u) = 0 → p.eval₂ a u = 0) :
    Good (eval₂RingHom a u).range := by
  rintro _ ⟨p,rfl⟩
  change Reg (p.eval₂ a u) ∧ (valAt t (p.eval₂ a u) = 0 → p.eval₂ a u = 0)
  rw [hom_eval₂]
  refine ⟨?_,all p⟩
  obtain ⟨g,rfl,dg⟩ := hu
  choose f hf df using reg
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i, ?_, ?_⟩
  · simp only [map_sum,map_mul,map_pow,hf,eval₂_eq_sum_range]
  · simp only [show (∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i) =
        fun z => ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z * g z ^ i from by
          funext z; simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]]
    exact ContDiffAt.sum (fun i _ => (df _).mul (dg.pow i))

lemma good_inj {S : Subring (G t)} (h : Good S) : Function.Injective (atPt S.subtype) := by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact (h _ (S.sub_mem x.2 y.2)).2 (by rw [map_sub]; exact sub_eq_zero.mpr he)

lemma good_max (S : Subring (G t)) (h : Good S) :
    ∃ T : Subring (G t), S ≤ T ∧ Maximal Good T := by
  refine zorn_le_nonempty₀ {A : Subring (G t) | Good A} ?_ S h
  intro c hc ch y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  refine ⟨⨆ i : c, i.val,?_,fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed
    (directedOn_iff_directed.mp ch.directedOn)).mp hx
  exact (show Good i.val from hc i.property) x hi

lemma good_surj {S : Subring (G t)} (maxi : Maximal Good S) :
    Function.Surjective (atPt S.subtype) := by
  intro c
  have reg : ∀ r : S, Reg (S.subtype r) := fun r => (maxi.1 _ r.property).1
  obtain ⟨u,hu,uc,up⟩ := extension S.subtype (good_inj maxi.1) reg c
  rw [← uc] at up
  have inc : S ≤ (eval₂RingHom S.subtype u).range := by
    intro r hr
    exact ⟨C (⟨r,hr⟩ : S), eval₂_C _ _⟩
  have back := maxi.2 (good_extend S.subtype reg u hu up) inc
  exact ⟨⟨u,back ⟨X,eval₂_X _ _⟩⟩, uc⟩

abbrev kConst (t : ℂ) : ℂ →+* G t := (germ t).comp (Pi.constRingHom ℂ ℂ)

theorem section_at {K : Type} [CommRing K] [Algebra K ℂ] (ht : Transcendental K t) :
    ∃ σ : ℂ →+* G t, σ t = germ t id ∧
      (∀ x : K, σ (algebraMap K ℂ x) = kConst t (algebraMap K ℂ x)) ∧
      ∀ c : ℂ, Reg (σ c) ∧ valAt t (σ c) = c := by
  let a := (kConst t).comp (algebraMap K ℂ)
  let u := germ t id
  let S := (eval₂RingHom a u).range
  have hs : Good S := by
    apply good_extend a (fun r => reg_const _) u ⟨id,rfl,contDiffAt_id⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact ht ⟨p,hn,hp⟩
    simp [z]
  obtain ⟨T,le,mx⟩ := good_max S hs
  let e := RingEquiv.ofBijective (atPt T.subtype) ⟨good_inj mx.1,good_surj mx⟩
  let σ := T.subtype.comp e.symm.toRingHom
  have keep (x : G t) (hx : x ∈ S) : σ (valAt t x) = x :=
    congrArg T.subtype (e.symm_apply_apply ⟨x,le hx⟩)
  refine ⟨σ,keep u ⟨X,eval₂_X _ _⟩,fun x => keep (a x) ⟨C x,eval₂_C _ _⟩,?_⟩
  intro c
  exact ⟨(mx.1 _ (e.symm c).property).1,e.apply_symm_apply c⟩
end PencilArc
end

noncomputable section
open Filter Topology Set MvPolynomial
namespace PencilArc
variable {R ι : Type} [CommRing R] {t : ℂ}
lemma uniform_zero [Finite ι] (P : Set (MvPolynomial ι ℂ)) (v : ℂ → ι → ℂ)
    (ev : ∀ p ∈ P, ∀ᶠ u in 𝓝 t, eval (v u) p = 0) :
    ∀ᶠ u in 𝓝 t, ∀ p ∈ P, eval (v u) p = 0 := by
  obtain ⟨s,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial ι ℂ) P).mp (Ideal.fg_of_isNoetherianRing (Ideal.span P))
  have ev' : ∀ᶠ u in 𝓝 t, ∀ p ∈ s, eval (v u) p = 0 :=
    (eventually_all_finset s).mpr fun p hp => ev p (sub hp)
  filter_upwards [ev'] with u hu
  have le : Ideal.span P ≤ RingHom.ker (eval (v u)) := by
    change Ideal.span P = Ideal.span (s : Set (MvPolynomial ι ℂ)) at eq
    rw [eq,Ideal.span_le]
    exact fun p hp => hu p hp
  exact fun p hp => le (Ideal.subset_span hp)

lemma uniform_relations [Finite ι] (a : R →+* ℂ) (σ : ℂ →+* G t)
    (fix : ∀ r : R, σ (a r) = kConst t (a r))
    (x : ι → ℂ) (v : ℂ → ι → ℂ)
    (eq : ∀ i, germ t (fun u => v u i) = σ (x i)) :
    ∀ᶠ u in 𝓝 t, ∀ p : MvPolynomial ι R, eval₂ a x p = 0 → eval₂ a (v u) p = 0 := by
  let P := MvPolynomial.map a '' {p : MvPolynomial ι R | eval₂ a x p = 0}
  have ev (p : MvPolynomial ι ℂ) (hp : p ∈ P) : ∀ᶠ u in 𝓝 t, eval (v u) p = 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    change eval₂ a x q = 0 at hq
    let b : R →+* (ℂ → ℂ) := (Pi.constRingHom ℂ ℂ).comp a
    let y := fun i u => v u i
    have val (u : ℂ) : eval₂ b y q u = eval (v u) (MvPolynomial.map a q) := by
      rw [eval_map]
      exact hom_eval₂ q b (Pi.evalRingHom _ u) y
    have gz : germ t (eval₂ b y q) = germ t 0 := by
      have coef : (germ t).comp b = σ.comp a := RingHom.ext fun r => (fix r).symm
      rw [hom_eval₂,coef,show (fun i => germ t (y i)) = (fun i => σ (x i)) from funext eq,
        ← hom_eval₂,hq,map_zero,map_zero]
    filter_upwards [Germ.coe_eq.mp gz] with u hu
    exact (val u).symm.trans hu
  filter_upwards [uniform_zero P v ev] with u hu p hp
  rw [← eval_map]
  exact hu _ ⟨p,hp,rfl⟩
end PencilArc
end
section
open Set MvPolynomial
namespace Orbit
variable {ι L : Type} [CommRing L] [Algebra L ℂ] {t a : ℂ}

lemma stable_polynomial (E : Set (MvPolynomial ι (MvPolynomial Bool L)))
    (τ : ℂ ≃+* ℂ) (fix : ∀ c : L, τ (algebraMap L ℂ c) = algebraMap L ℂ c)
    (et : τ t = t) (ea : τ a = a) (x : ι → ℂ)
    (hx : ∀ P ∈ E, eval₂Hom (pt L t a) x P = 0) :
    ∀ P ∈ E, eval₂Hom (pt L t a) (τ ∘ x) P = 0 := by
  intro P hP
  have h : τ.toRingHom.comp (pt L t a) = pt L t a := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,pt,eval₂Hom_C]
      exact fix c
    · intro i
      cases i <;> simp [pt,et,ea]
  have e := map_eval₂Hom (pt L t a) x τ.toRingHom P
  rw [h,hx P hP,map_zero] at e
  exact e.symm

end Orbit
end
section
noncomputable section
open Set Filter Topology Metric
namespace Ground
variable {d : ℕ} {A : Type} [CommRing A]
abbrev B (d : ℕ) := Fin d → ℂ

def cut (k : ℕ) : B d →L[ℂ] B d :=
  ContinuousLinearMap.pi fun i =>
    if i.val < k then 0 else ContinuousLinearMap.proj i

lemma val_cut (k : ℕ) (x : B d) (i : Fin d) :
    cut k x i = if i.val < k then 0 else x i := by
  simp only [cut,ContinuousLinearMap.pi_apply]
  split <;> rfl

lemma near (k : ℕ) : Tendsto (cut k : B d → B d) (𝓝 0) (𝓝 0) := by
  simpa only [map_zero] using (cut k : B d →L[ℂ] B d).continuous.tendsto 0

def vanish (φ : B d → A →+* ℂ) (k : ℕ) : Ideal A where
  carrier := {a | ∀ᶠ z in 𝓝 0, φ (cut k z) a = 0}
  zero_mem' := Eventually.of_forall fun _ => map_zero _
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha,hb] with z h e using (map_add _ _ _).trans (by rw [h,e,add_zero])
  smul_mem' := by
    intro a b hb
    filter_upwards [hb] with z h
    rw [smul_eq_mul,map_mul,h,mul_zero]

lemma germ_domain {f g : B d → ℂ}
    (ag : AnalyticAt ℂ g 0)
    (af : AnalyticAt ℂ f 0)
    (h : ∀ᶠ z in 𝓝 0, f z * g z = 0) :
    (∀ᶠ z in 𝓝 0, f z = 0) ∨ ∀ᶠ z in 𝓝 0, g z = 0 := by
  
  by_cases hf : ∀ᶠ z in 𝓝 0, f z = 0
  · exact Or.inl hf
  right
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ((h.and ag.eventually_analyticAt).and af.eventually_analyticAt)
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ ball (0 : B d) r, f x ≠ 0 := by
    by_contra! e
    exact hf ((eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono e)
  have a : AnalyticOnNhd ℂ g (ball 0 r) := fun _ hy => (sub hy).1.2
  have eq : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx, (sub hx).2.continuousAt.eventually_ne nx] with z hz nz
    exact (mul_eq_zero.mp (sub hz).1.1).resolve_left nz
  exact (eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono
    (fun z hz => a.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hx eq hz)

variable (φ : B d → A →+* ℂ)
lemma prime (an : ∀ a, AnalyticAt ℂ (fun z => φ z a) 0) (k : ℕ) :
    (vanish φ k).IsPrime := by
  refine ⟨fun he => ?_, ?_⟩
  · have h : ∀ᶠ z in 𝓝 (0 : B d), φ (cut k z) 1 = 0 :=
      show (1:A) ∈ vanish φ k from by rw [he]; trivial
    exact one_ne_zero ((map_one _).symm.trans h.self_of_nhds)
  intro a b h
  have ac (v) : AnalyticAt ℂ (fun z => φ (cut k z) v) (0 : B d) :=
    AnalyticAt.comp (g := fun z => φ z v) (f := (cut k : B d →L[ℂ] B d))
      (by rw [map_zero]; exact an v) ((cut k).analyticAt _)
  exact germ_domain (ac b) (ac a) (h.mono fun z hz => (map_mul _ _ _).symm.trans hz)

lemma step (coord : ∀ i : Fin d, ∃ a : A, ∀ᶠ z in 𝓝 0, φ z a = z i)
    (k : ℕ) (hk : k < d) : vanish φ k < vanish φ (k+1) := by
  have eq (x : B d) : cut k (cut (k+1) x) = cut (k+1) x := by
    ext i
    simp only [val_cut]
    split_ifs <;> first | rfl | omega
  refine lt_of_le_not_ge ?_ ?_
  · intro a ha
    filter_upwards [(near (k+1)).eventually ha] with x hx
    rwa [eq] at hx
  intro rev
  let i : Fin d := ⟨k,hk⟩
  obtain ⟨a,ha⟩ := coord i
  have h : a ∈ vanish φ (k+1) := by
    filter_upwards [(near (k+1)).eventually ha] with x hx
    rw [hx,val_cut]; split <;> first | rfl | simp_all [i]
  have zero : ∀ᶠ x : B d in 𝓝 0, x i = 0 := by
    filter_upwards [rev h,(near k).eventually ha] with z hz e
    simpa [e,val_cut,i] using hz
  have ct : Continuous (fun z : ℂ => z • (Pi.single i 1 : B d)) := continuous_id.smul continuous_const
  have cont : Tendsto (fun z : ℂ => z • (Pi.single i 1 : B d)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (ct.continuousWithinAt (s := {0}ᶜ) (x:=0)).tendsto
  obtain ⟨z,hz,ne⟩ := ((cont.eventually zero).and self_mem_nhdsWithin).exists
  exact ne (show z = 0 by simpa using hz)

theorem lower (an : ∀ a, AnalyticAt ℂ (fun z => φ z a) 0)
    (coord : ∀ i : Fin d, ∃ a : A, ∀ᶠ z in 𝓝 0, φ z a = z i) :
    d ≤ (RingHom.ker (φ 0)).height := by
  have claim (k) (h : k ≤ d) : k ≤ (vanish φ k).height := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := prime φ an k
      have := prime φ an (k+1)
      rw [Nat.cast_succ]
      exact le_trans (add_le_add_left (ih (by omega)) 1)
        (Ideal.height_add_one_le_of_lt_of_isPrime (step φ coord k h))
  refine (claim d le_rfl).trans (Ideal.height_mono ?_)
  intro a ha
  change ∀ᶠ z in 𝓝 0, φ (cut d z) a = 0 at ha
  exact show φ 0 a = 0 by simpa using ha.self_of_nhds
end Ground
end
end

section
noncomputable section
open Set Filter Topology MvPolynomial
namespace Ground
variable {ι A : Type} [CommRing A] [Algebra ℂ A]
variable (e : A →ₐ[ℂ] ℂ) (ℓ : Module.Dual ℂ A)

def tang : A →ₗ[ℂ] ℂ :=
  ℓ.comp (LinearMap.id - (Algebra.linearMap ℂ A).comp e.toLinearMap)

lemma tang_mul (h : ∀ a ∈ (RingHom.ker e)^2, ℓ a = 0) (a b : A) :
    tang e ℓ (a*b) = e a * tang e ℓ b + e b * tang e ℓ a := by
  have hc (x : A) : x - algebraMap ℂ A (e x) ∈ RingHom.ker e := by
    rw [RingHom.mem_ker,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have z := h _ (show (a - algebraMap ℂ A (e a)) * (b - algebraMap ℂ A (e b)) ∈
      (RingHom.ker e)^2 by rw [sq]; exact Ideal.mul_mem_mul (hc a) (hc b))
  have eq : a*b - algebraMap ℂ A (e (a*b)) =
      (a - algebraMap ℂ A (e a)) * (b - algebraMap ℂ A (e b)) +
      e a • (b - algebraMap ℂ A (e b)) + e b • (a - algebraMap ℂ A (e a)) := by
    rw [map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]; ring
  change ℓ (a*b - algebraMap ℂ A (e (a*b))) = _
  rw [eq,map_add,map_add,z,zero_add,map_smul,map_smul]
  rfl

lemma tang_C (c : ℂ) : tang e ℓ (algebraMap ℂ A c) = 0 := by
  change ℓ (algebraMap ℂ A c - algebraMap ℂ A (e _)) = 0
  rw [AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self,map_zero]

variable [Fintype ι]
lemma diff (p : MvPolynomial ι ℂ) (x : ι → ℂ) : DifferentiableAt ℂ (fun z => eval z p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q h g => simp only [map_add]; exact h.add g
  | mul_X p i h => simp only [map_mul,eval_X]; exact h.mul (differentiableAt_apply _ _)

lemma taylor (h : ∀ a ∈ (RingHom.ker e)^2, ℓ a = 0)
    (x : ι → A) (p : MvPolynomial ι ℂ) :
    fderiv ℂ (fun z => eval z p) (e ∘ x) (tang e ℓ ∘ x) = tang e ℓ (aeval x p) := by
  have eva (q : MvPolynomial ι ℂ) : eval (e ∘ x) q = e (aeval x q) := by
    rw [← aeval_eq_eval]
    have E : aeval (R := ℂ) (e ∘ x) = e.comp (aeval x) := by ext; simp
    exact DFunLike.congr_fun E q
  induction p using MvPolynomial.induction_on with
  | C c => simp [tang_C]
  | add p q hp hq =>
    simp only [map_add]
    rw [fderiv_fun_add (diff p _) (diff q _),add_apply,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,eval_X,aeval_X]
    rw [fderiv_fun_mul (diff p _) (differentiableAt_apply _ _), tang_mul e ℓ h]
    simp [eva,hp]
    left
    let g : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact congrArg (fun f : (ι → ℂ) →L[ℂ] ℂ => f (tang e ℓ ∘ x)) (g.hasFDerivAt (x := e ∘ x)).fderiv

lemma generated {d : ℕ} (x : ι → A) (full : Function.Surjective (aeval (R:=ℂ) x))
    (f : Fin d → MvPolynomial ι ℂ)
    (center : ∀ i, e (aeval x (f i)) = 0)
    (inj : ∀ v, (∀ p : MvPolynomial ι ℂ, aeval x p = 0 →
      fderiv ℂ (fun z => eval z p) (e ∘ x) v = 0) →
      (∀ i, fderiv ℂ (fun z => eval z (f i)) (e ∘ x) v = 0) → v = 0) :
    RingHom.ker e ≤ Ideal.span (range (fun i => aeval x (f i))) ⊔ (RingHom.ker e)^2 := by
  let S := (Ideal.span (range (fun i => aeval x (f i))) ⊔ (RingHom.ker e)^2 : Ideal A)
  intro a ha
  by_contra bad
  obtain ⟨L,hL,z⟩ := (S.restrictScalars ℂ).exists_dual_map_eq_bot_of_notMem
    (x:=a) bad inferInstance
  have van (u) (hu : u ∈ S) : L u = 0 := by
    exact show L u ∈ (⊥ : Submodule ℂ ℂ) by
      rw [← z]; exact ⟨u,hu,rfl⟩
  have hs : ∀ a ∈ (RingHom.ker e)^2, L a = 0 := fun _ h => van _ ((show (RingHom.ker e)^2 ≤ S from le_sup_right) h)
  have h (q : A) (hq : e q = 0) : tang e L q = L q := by
    change L (q - algebraMap ℂ A (e q)) = _
    rw [hq,map_zero,sub_zero]
  have zero : tang e L ∘ x = 0 := by
    apply inj
    · intro p hp
      rw [taylor e L hs,hp,map_zero]
    · intro i
      rw [taylor e L hs,h _ (center i)]
      exact van _ ((show Ideal.span (range (fun i => aeval x (f i))) ≤ S from le_sup_left) (Ideal.subset_span (mem_range_self i)))
  apply hL
  rw [← h a ha]
  obtain ⟨p,rfl⟩ := full a
  rw [← taylor e L hs,zero,map_zero]
end Ground
end
end

section
noncomputable section
open Set Filter Topology Metric
namespace Ground
variable {d : ℕ} {A : Type} [CommRing A]
open scoped nonZeroDivisors
variable (φ : B d → A →+* ℂ)
theorem transverse (an : ∀ a, AnalyticAt ℂ (fun z => φ z a) 0)
    (coord : ∀ i : Fin d, ∃ a : A, ∀ᶠ z in 𝓝 0, φ z a = z i)
    (t : A) (ht : t ∈ nonZeroDivisors A) (hf : ∀ᶠ z in 𝓝 0, φ z t = 0) :
    (d:ℕ∞) + 1 ≤ (RingHom.ker (φ 0)).height := by
  have claim (k) (h : k ≤ d) : (k:ℕ∞) + 1 ≤ (vanish φ k).height := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_add]
      refine (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors ht).trans
        (Ideal.height_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
      exact (near 0).eventually hf
    | succ k ih =>
      have := prime φ an k
      have := prime φ an (k+1)
      rw [Nat.cast_succ]
      exact le_trans (add_le_add_left (ih (by omega)) 1)
        (Ideal.height_add_one_le_of_lt_of_isPrime (step φ coord k h))
  refine (claim d le_rfl).trans (Ideal.height_mono ?_)
  intro a ha
  change ∀ᶠ z in 𝓝 0, φ (cut d z) a = 0 at ha
  exact show φ 0 a = 0 by simpa using ha.self_of_nhds
end Ground
namespace Ground
open IsLocalRing
variable {d : ℕ} {A : Type} [CommRing A] [IsNoetherianRing A]
local instance (ψ : A →+* ℂ) : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ

theorem regular_rank (φ : A →+* ℂ) (lower : d ≤ (RingHom.ker φ).height)
    (u : Fin d → A) (hu : ∀ i, u i ∈ RingHom.ker φ)
    (gen : RingHom.ker φ ≤ Ideal.span (range u) ⊔ (RingHom.ker φ)^2) :
    IsRegularLocalRing (Localization.AtPrime (RingHom.ker φ)) ∧
    ringKrullDim (Localization.AtPrime (RingHom.ker φ)) = d := by
  let m := RingHom.ker φ
  let R := Localization.AtPrime m
  let ι := algebraMap A R
  have hi := Ideal.map_mono (f := ι) gen
  have he : Ideal.map ι m = maximalIdeal R := IsLocalization.AtPrime.map_eq_maximalIdeal m R
  change Ideal.map ι m ≤ Ideal.map ι (Ideal.span (range u) ⊔ m^2) at hi
  rw [Ideal.map_sup,Ideal.map_pow,Ideal.map_span,he,sq] at hi
  have eq : maximalIdeal R = Ideal.span (ι '' range u) := by
    apply le_antisymm
    · exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hi
    rw [← he,← Ideal.map_span]
    exact Ideal.map_mono (Ideal.span_le.mpr (range_subset_iff.mpr hu))
  have ub : (maximalIdeal R).spanFinrank ≤ d := by
    rw [eq]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite ((finite_range u).image ι)).trans ?_
    refine (ncard_image_le (finite_range u)).trans ?_
    rw [← image_univ]
    simpa using ncard_image_le (f:=u) (finite_univ (α:=Fin d))
  have low : (d : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m R]
    exact_mod_cast lower
  have upper : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ d := by exact_mod_cast ub
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R (upper.trans low),
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal R).trans upper) low⟩
end Ground
end
end

section
noncomputable section
namespace Ground
open MvPolynomial Set
variable {ι : Type} [Fintype ι]

def dirs (Y : Set (ι → ℂ)) (x v : ι → ℂ) : Prop :=
  ∀ p ∈ vanishingIdeal ℂ Y, fderiv ℂ (fun z => eval z p) x v = 0

theorem line_der (p : MvPolynomial ι ℂ) (x v : ι → ℂ) :
    HasDerivAt (fun t : ℂ => eval (x + t • v) p)
      (fderiv ℂ (fun z => eval z p) x v) 0 := by
  have line : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (𝕜:=ℂ) 0).smul_const v).const_add x)
  have h := (diff p (x + (0:ℂ) • v)).hasFDerivAt.comp_hasDerivAt (0:ℂ) line
  simpa only [zero_smul,add_zero,Function.comp_def] using h

theorem cleared {Y : Set (ι → ℂ)} {x v : ι → ℂ}
    (t : dirs Y x v) {p P s : MvPolynomial ι ℂ} (hp : eval x p = 0)
    (hP : P ∈ vanishingIdeal ℂ Y) (hs : eval x s ≠ 0)
    (eq : ∀ z : ℂ, eval (x + z • v) P = eval (x + z • v) s * eval (x + z • v) p) :
    fderiv ℂ (fun z => eval z p) x v = 0 := by
  have h := line_der P x v
  rw [funext eq] at h
  have e := h.unique ((line_der s x v).mul (line_der p x v))
  rw [t P hP,zero_smul,add_zero,hp,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hs
end Ground
end
end

section
open scoped nonZeroDivisors
noncomputable section
open Set Filter Topology MvPolynomial
namespace Ground
variable {ι : Type} {d : ℕ} [Fintype ι]
theorem raised_chart (Y : Set (ι → ℂ)) (u : MvPolynomial ι ℂ)
    (nt : Ideal.Quotient.mk (vanishingIdeal ℂ Y) u ∈ nonZeroDivisors _) (ψ : B d → ι → ℂ)
    (an : ∀ i, AnalyticAt ℂ (fun z => ψ z i) 0)
    (lies : ∀ᶠ z in 𝓝 0, ψ z ∈ Y)
    (fixed : ∀ᶠ z in 𝓝 0, eval (ψ z) u = 0)
    (f : Fin d → MvPolynomial ι ℂ)
    (param : ∀ i, ∀ᶠ z in 𝓝 0, eval (ψ z) (f i) = z i)
    (inj : ∀ v, dirs Y (ψ 0) v →
      fderiv ℂ (fun z => eval z u) (ψ 0) v = 0 →
      (∀ i, fderiv ℂ (fun z => eval z (f i)) (ψ 0) v = 0) → v = 0) :
    let I := vanishingIdeal ℂ Y
    let m := (RingHom.ker (eval (ψ 0))).map (Ideal.Quotient.mk I)
    ∃ _ : m.IsPrime, IsRegularLocalRing (Localization.AtPrime m) ∧
      ringKrullDim (Localization.AtPrime m) = d+1 := by
  classical
  intro I m
  have lives : ∀ᶠ z in 𝓝 0, ∀ p ∈ I, eval (ψ z) p = 0 :=
    lies.mono fun _ hz p hp => mem_vanishingIdeal_iff.mp hp _ hz
  let S (z : B d) := ∀ p ∈ I, eval (ψ z) p = 0
  let g (z : B d) := if S z then ψ z else ψ 0
  have good (z) (p) (hp : p ∈ I) : aeval (g z) p = 0 := by
    rw [aeval_eq_eval]
    unfold g
    split
    · exact ‹S z› p hp
    · exact lives.self_of_nhds p hp
  let φ z := Ideal.Quotient.liftₐ I (aeval (g z)) (good z)
  let x (i : ι) := Ideal.Quotient.mkₐ ℂ I (X i)
  have eq : aeval (R:=ℂ) x = Ideal.Quotient.mkₐ ℂ I :=
    MvPolynomial.algHom_ext fun i => aeval_X x i
  have val (z) (h : S z) (p) : φ z (Ideal.Quotient.mk I p) = eval (ψ z) p := by
    change aeval (g z) p = _
    rw [aeval_eq_eval, show g z = ψ z from by simp [g,h]]
  have coord (z) (h : S z) (i) : φ z (x i) = ψ z i := (val z h (X i)).trans (eval_X _)
  have full : Function.Surjective (aeval (R:=ℂ) x) := by
    rw [eq]
    exact Ideal.Quotient.mkₐ_surjective ℂ I
  have an' (a : MvPolynomial ι ℂ ⧸ I) : AnalyticAt ℂ (fun z => φ z a) 0 := by
    obtain ⟨p,rfl⟩ := full a
    induction p using MvPolynomial.induction_on with
    | C c => simp only [aeval_C,AlgHom.commutes]; exact analyticAt_const
    | add p q h g => simp only [map_add]; exact h.add g
    | mul_X p i h =>
      simp only [map_mul,aeval_X]
      exact h.mul ((an i).congr (lives.mono fun z hz => (coord z hz i).symm))
  let w := Fin.cons (α:=fun _ => MvPolynomial ι ℂ) u f
  have ev (p) : φ 0 (aeval x p) = eval (ψ 0) p := by
    rw [eq]
    exact val 0 lives.self_of_nhds p
  have center (i) : φ 0 (aeval x (w i)) = 0 := by
    rw [ev]
    cases i using Fin.cases with
    | zero => exact fixed.self_of_nhds
    | succ i => exact (param i).self_of_nhds
  have k : m = RingHom.ker (φ 0).toRingHom := by
    ext a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk I p ∈ m ↔ φ 0 _ = 0
    rw [val 0 lives.self_of_nhds]
    constructor
    · intro h
      obtain ⟨q,hq,e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
      rw [← val 0 lives.self_of_nhds,← e,val 0 lives.self_of_nhds]
      exact hq
    · exact fun h => Ideal.mem_map_of_mem _ (show p ∈ RingHom.ker (eval (ψ 0)) from h)
  rw [k]
  have lower := transverse (fun z => (φ z).toRingHom) an'
    (fun i => ⟨Ideal.Quotient.mk I (f i),
      (lives.and (param i)).mono fun z hz => (val z hz.1 (f i)).trans hz.2⟩)
    _ nt ((lives.and fixed).mono fun z hz => (val z hz.1 u).trans hz.2)
  rw [← Nat.cast_succ] at lower
  rw [← Nat.cast_succ]
  refine ⟨RingHom.ker_isPrime _,regular_rank (φ 0).toRingHom lower
    (fun i => aeval x (w i)) center (generated (φ 0) x full w center ?_)⟩
  rw [show φ 0 ∘ x = ψ 0 from funext (coord 0 lives.self_of_nhds),eq]
  intro v hv h
  apply inj v (fun p hp => hv p (Ideal.Quotient.eq_zero_iff_mem.mpr hp)) (h 0)
  intro i
  simpa only [w,Fin.cons_succ] using h (Fin.succ i)
end Ground
end
end

section
open MvPolynomial PencilArc Filter Topology
open scoped nonZeroDivisors
namespace Ground
variable {L ι : Type} [CommRing L] [Algebra L ℂ] [Fintype ι] {t : ℂ}

theorem move (ht : Transcendental L t) (x : ι → ℂ) (i : ι) (hi : x i = t) :
    ∃ v : ℂ → ι → ℂ, Tendsto v (𝓝 t) (𝓝 x) ∧
    ∀ᶠ u in 𝓝 t, v u i = u ∧
      ∀ p : MvPolynomial ι L, eval₂ (algebraMap L ℂ) x p = 0 →
        eval₂ (algebraMap L ℂ) (v u) p = 0 := by
  obtain ⟨σ,et,fix,hσ⟩ := section_at ht
  have ex (j : ι) : ∃ f : ℂ → ℂ, germ t f = σ (x j) ∧ ContDiffAt ℂ 1 f t :=
    (hσ (x j)).1
  choose f hf cf using ex
  refine ⟨fun u j => f j u,tendsto_pi_nhds.mpr ?_,?_⟩
  · intro j
    have e : f j t = x j := (congrArg (valAt t) (hf j)).trans (hσ (x j)).2
    exact e ▸ (cf j).continuousAt.tendsto
  · have e : f i =ᶠ[𝓝 t] id := Germ.coe_eq.mp ((hf i).trans (hi.symm ▸ et))
    exact e.and (uniform_relations (algebraMap L ℂ) σ fix x (fun u j => f j u) hf)

theorem transverse_parameter (ht : Transcendental L t) (Y : Set (ι → ℂ)) (i : ι)
    (stable : ∀ x ∈ Y, ∀ y, (∀ p : MvPolynomial ι L, eval₂ (algebraMap L ℂ) x p = 0 →
        eval₂ (algebraMap L ℂ) y p = 0) → y ∈ Y) :
    Ideal.Quotient.mk (vanishingIdeal ℂ Y) (X i - C t) ∈ nonZeroDivisors _ := by
  let I := vanishingIdeal ℂ Y
  suffices h : ∀ z, Ideal.Quotient.mk I (X i - C t) * z = 0 → z = 0 from
    mem_nonZeroDivisors_iff.mpr ⟨h, fun z hz => h z ((mul_comm _ _).trans hz)⟩
  intro z hz
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,mem_vanishingIdeal_iff] at hz
  have h (x) (hx : x ∈ Y) (ne : x i ≠ t) : eval x p = 0 := by
    have e := hz x hx
    rw [map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,aeval_eq_eval] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  rw [Ideal.Quotient.eq_zero_iff_mem,mem_vanishingIdeal_iff]
  intro x hx
  rw [aeval_eq_eval]
  by_cases hi : x i = t
  · obtain ⟨v,hv,good⟩ := move ht x i hi
    by_contra ne
    obtain ⟨u,⟨⟨e,rel⟩,nz⟩,nu⟩ := (((good.and (hv.eventually
      ((MvPolynomial.continuous_eval p).continuousAt.eventually_ne ne))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s:={t}ᶜ))).exists
    exact nz (h _ (stable x hx _ rel) (e.symm ▸ show u ≠ t from nu))
  · exact h x hx hi
end Ground
end

section
noncomputable section
namespace Ground
open Polynomial
variable {L D : Type} [CommRing L] [IsDomain L] [CommRing D] [IsDomain D]
  [Algebra L ℂ] [Algebra L D]

def plane (u b : D) : MvPolynomial Bool L →+* D :=
  MvPolynomial.eval₂Hom (algebraMap L D) (fun j => if j then u else b)
def tower (Q : MvPolynomial Bool L) : Polynomial (Polynomial L) :=
  MvPolynomial.eval₂Hom (C.comp C) (fun j => if j then C X else X) Q

omit [IsDomain L] [IsDomain D] [Algebra L ℂ] in
lemma tower_eval (u b : D) (Q : MvPolynomial Bool L) :
    eval₂ (aeval (R:=L) u).toRingHom b (tower Q) = plane u b Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [tower,plane]
  | add p q h g =>
    unfold tower plane at *
    rw [map_add,eval₂_add,h,g,map_add]
  | mul_X p i h =>
    unfold tower plane at *
    rw [map_mul,eval₂_mul,h,map_mul]
    cases i <;> simp

lemma dominate (u b : D) (h : D →ₐ[L] ℂ) (ht : Transcendental L (h u))
    (Q : MvPolynomial Bool L) (hq : plane u b Q = 0) (hn : tower Q ≠ 0)
    (P : MvPolynomial Bool L) (hp : h (plane u b P) = 0) : plane u b P = 0 := by
  let : Algebra (Polynomial L) D := (aeval (R:=L) u).toRingHom.toAlgebra
  have ab : IsAlgebraic (Polynomial L) b := ⟨tower Q,hn,(tower_eval u b Q).trans hq⟩
  have alg (p : MvPolynomial Bool L) : IsAlgebraic (Polynomial L) (plane u b p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have e : plane u b (MvPolynomial.C c) = algebraMap (Polynomial L) D (C c) := by
        change _ = aeval u (C c)
        simp [plane]
      rw [e]
      exact isAlgebraic_algebraMap _
    | add p q a g => rw [map_add]; exact a.add g
    | mul_X p i a =>
      rw [map_mul]
      apply a.mul
      cases i
      · simpa [plane] using ab
      · have e : u = algebraMap (Polynomial L) D X := (aeval_X u).symm
        simpa [plane,← e] using (isAlgebraic_algebraMap (A:=D) (X : Polynomial L))
  by_contra ne
  obtain ⟨r,nr,z,hz⟩ := (alg P).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
  apply nr
  apply (transcendental_iff_injective.mp ht)
  rw [map_zero,aeval_algHom_apply]
  change h (algebraMap (Polynomial L) D r) = 0
  rw [hz,map_mul,hp,zero_mul]
end Ground
end
end

section
noncomputable section
namespace Ground
open MvPolynomial
variable {R D M : Type} [CommRing R] [CommRing D] [Field M] [IsAlgClosed M]

theorem extend (e : R →+* ℂ) (v : R →+* D)
    (eq : RingHom.ker e = RingHom.ker v)
    (i : D →+* M) (inj : Function.Injective i)
    (ha : Algebra.IsAlgebraic e.range ℂ) :
    ∃ σ : ℂ →+* M, ∀ r, σ (e r) = i (v r) := by
  let f := e.rangeRestrict
  have sf : Function.Surjective f := e.rangeRestrict_surjective
  have h : RingHom.ker f ≤ RingHom.ker (i.comp v) := by
    intro x hx
    have h' : x ∈ RingHom.ker e := RingHom.mem_ker.mpr (congrArg Subtype.val (RingHom.mem_ker.mp hx))
    rw [eq] at h'
    exact RingHom.mem_ker.mpr (by rw [RingHom.comp_apply,RingHom.mem_ker.mp h',map_zero])
  let w := f.liftOfSurjective sf ⟨i.comp v,h⟩
  have ew (x) : w (f x) = i (v x) := by
    exact RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have iw : Function.Injective w := by
    apply (injective_iff_map_eq_zero w).mpr
    intro x hx
    obtain ⟨r,rfl⟩ := sf x
    rw [ew] at hx
    have k : r ∈ RingHom.ker v := RingHom.mem_ker.mpr (inj (hx.trans (map_zero i).symm))
    rw [← eq] at k
    exact Subtype.ext (RingHom.mem_ker.mp k)
  let : Algebra e.range M := w.toAlgebra
  let : Module.IsTorsionFree e.range M := Module.isTorsionFree_iff_algebraMap_injective.mpr iw
  let σ : ℂ →ₐ[e.range] M := IsAlgClosed.lift
  exact ⟨σ.toRingHom,fun r => (σ.commutes (f r)).trans (ew r)⟩
end Ground
end
end

section
noncomputable section
namespace Ground
open MvPolynomial
variable {L D M : Type} [CommRing L] [IsDomain L] [Algebra L ℂ]
  [CommRing D] [IsDomain D] [Algebra L D] [Field M] [IsAlgClosed M]
theorem lift_pair (u b : D) (h : D →ₐ[L] ℂ) (ht : Transcendental L (h u))
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {h u}) ℂ)
    (Q : MvPolynomial Bool L) (hq : plane u b Q = 0) (hn : tower Q ≠ 0)
    (i : D →+* M) (inj : Function.Injective i) :
    ∃ σ : ℂ →+* M, ∀ p : MvPolynomial Bool L, σ (plane (h u) (h b) p) = i (plane u b p) := by
  let e := plane (L:=L) (h u) (h b)
  have eq (p : MvPolynomial Bool L) : e p = h (plane u b p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [e,plane]
    | add p q a b => rw [map_add,map_add,map_add,a,b]
    | mul_X p j a =>
      rw [map_mul,map_mul,map_mul,a]
      cases j <;> simp [e,plane]
  have ker : RingHom.ker e = RingHom.ker (plane (L:=L) u b) := by
    ext p
    rw [RingHom.mem_ker,RingHom.mem_ker,eq]
    exact ⟨dominate u b h ht Q hq hn p,fun hp => by rw [hp,map_zero]⟩
  refine extend e (plane u b) ker i inj ?_
  let A := Algebra.adjoin L {h u}
  have le : A.toSubring ≤ e.range := by
    intro x hx
    change x ∈ Algebra.adjoin L {h u} at hx
    change x ∈ e.range
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = h u := hx
      exact ⟨X true, by simp [e,plane]⟩
    | algebraMap r => exact ⟨C r, by simp [e,plane]⟩
    | add x y _ _ a b => exact e.range.add_mem a b
    | mul x y _ _ a b => exact e.range.mul_mem a b
  let j : A →+* e.range := Subring.inclusion le
  let : Algebra A e.range := j.toAlgebra
  let : IsScalarTower A e.range ℂ := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsAlgebraic A ℂ := ha
  have ij : Function.Injective j := fun x y xy => Subtype.ext (congrArg (fun z : e.range => z.val) xy)
  exact Algebra.IsAlgebraic.extendScalars ij
end Ground
end
end

section
noncomputable section
open MvPolynomial Set
namespace Ground
variable {ι R D M : Type} [Fintype ι] [CommRing R] [CommRing D] [Field M]
theorem transfer (e : R →+* ℂ) (v : R →+* D)
    (i : D →+* M) (inj : Function.Injective i)
    (σ : ℂ →+* M) (eq : ∀ r, σ (e r) = i (v r))
    (E : Set (MvPolynomial ι R)) (p : MvPolynomial ι R)
    (hp : ∀ x : ι → ℂ, (∀ r ∈ E, eval₂ e x r = 0) → eval₂ e x p = 0)
    (y : ι → D) (hy : ∀ r ∈ E, eval₂ v y r = 0) :
    eval₂ v y p = 0 := by
  let F := MvPolynomial.map e '' E
  have hrad : MvPolynomial.map e p ∈ (Ideal.span F).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff,zeroLocus_span]
    intro x hx
    change eval x (MvPolynomial.map e p) = 0
    rw [eval_map]
    apply hp
    intro r hr
    rw [← eval_map]
    exact hx _ ⟨r,hr,rfl⟩
  let φ := eval₂Hom σ (i ∘ y)
  have comm (r : MvPolynomial ι R) : φ (MvPolynomial.map e r) = i (eval₂ v y r) := by
    change eval₂ σ (i ∘ y) _ = _
    rw [eval₂_map,hom_eval₂,show σ.comp e = i.comp v from RingHom.ext eq]
    rfl
  have le : Ideal.span F ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,comm,hy r hr,map_zero]
  have zero := Ideal.radical_mono le hrad
  rw [Ideal.IsPrime.radical (RingHom.ker_isPrime φ),RingHom.mem_ker,comm] at zero
  exact inj (zero.trans (map_zero i).symm)
end Ground
end
end

section
noncomputable section
namespace Ground
open MvPolynomial Set
variable {ι L D : Type} [CommRing L] [Algebra L ℂ] [CommRing D] [Algebra L D]

def expandAt (i j : ι) : MvPolynomial ι (MvPolynomial Bool L) →+* MvPolynomial ι ℂ :=
  eval₂Hom (eval₂Hom ((C (σ:=ι)).comp (algebraMap L ℂ)) (fun k => if k then X i else X j)) X

theorem expand_eval (i j : ι) (y : ι → D) (a : ℂ →+* D)
    (ha : ∀ c : L, a (algebraMap L ℂ c) = algebraMap L D c) (p : MvPolynomial ι (MvPolynomial Bool L)) :
    eval₂ a y (expandAt i j p) = eval₂ (plane (y i) (y j)) y p := by
  have comm (c : MvPolynomial Bool L) :
      eval₂Hom a y ((eval₂Hom ((C (σ:=ι)).comp (algebraMap L ℂ))
        (fun k : Bool => if k then X i else X j)) c) = plane (y i) (y j) c := by
    induction c using MvPolynomial.induction_on with
    | C r => simp [plane,ha]
    | add p q h g => rw [map_add,map_add,map_add,h,g]
    | mul_X p k h =>
      rw [map_mul,map_mul,map_mul,h]
      cases k <;> simp [plane]
  change eval₂Hom a y _ = eval₂Hom _ _ _
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [expandAt,eval₂Hom_C,eval₂Hom_C]
    exact comm c
  | add p q h g => rw [map_add,map_add,map_add,h,g]
  | mul_X p k h =>
    rw [map_mul,map_mul,map_mul,h]
    simp [expandAt]
end Ground
end
end

section
noncomputable section
open MvPolynomial Set
namespace Ground
variable {ι : Type}

lemma saturate (Y : Set (ι → ℂ)) (x : ι → ℂ) (p : MvPolynomial ι ℂ)
    (h : ∀ P : Ideal (MvPolynomial ι ℂ), P.IsPrime → vanishingIdeal ℂ Y ≤ P →
      P ≤ RingHom.ker (eval x) → p ∈ P) :
    ∃ s : MvPolynomial ι ℂ, eval x s ≠ 0 ∧ s * p ∈ vanishingIdeal ℂ Y := by
  classical
  let S : Submonoid (MvPolynomial ι ℂ) :=
    { carrier := {r | ∃ (n : ℕ) (s : MvPolynomial ι ℂ), eval x s ≠ 0 ∧ r = s * p ^ n}
      one_mem' := ⟨0,1,by simp,by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n,s,ns,rfl⟩ ⟨m,t,nt,rfl⟩
        exact ⟨n+m,s*t,by rw [map_mul]; exact mul_ne_zero ns nt,
          by rw [pow_add]; ac_rfl⟩ }
  by_contra bad
  have disj : Disjoint (vanishingIdeal ℂ Y : Set (MvPolynomial ι ℂ)) S := by
    rw [disjoint_left]
    rintro _ hy ⟨n,s,ns,rfl⟩
    apply bad
    refine ⟨s,ns,mem_vanishingIdeal_iff.mpr ?_⟩
    intro y hY
    have e := mem_vanishingIdeal_iff.mp hy y hY
    rw [map_mul,map_pow] at e
    rw [map_mul]
    exact mul_eq_zero.mpr ((mul_eq_zero.mp e).imp_right (fun hp => by by_contra hn; exact pow_ne_zero _ hn hp))
  obtain ⟨P,pr,le,d⟩ := Ideal.exists_le_prime_disjoint _ _ disj
  have sub : P ≤ RingHom.ker (eval x) := by
    intro r hr
    apply RingHom.mem_ker.mpr
    by_contra rn
    exact disjoint_left.mp d hr ⟨0,r,rn,by simp⟩
  exact disjoint_left.mp d (h P pr le sub) ⟨1,1,by simp,by simp⟩
end Ground
end
end

section
noncomputable section
namespace Ground
open MvPolynomial Set
variable {ι L : Type} [Fintype ι] [CommRing L] [IsDomain L] [Algebra L ℂ]
def samples (E : Set (MvPolynomial ι (MvPolynomial Bool L))) (t a : ℂ) :=
  {z : ι → ℂ | ∀ r ∈ E, eval₂ (plane t a) z r = 0}

theorem vertical (Y : Set (ι → ℂ)) (x : ι → ℂ) (i j : ι)
    (ht : Transcendental L (x i))
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {x i}) ℂ)
    (Q : MvPolynomial Bool L) (hn : tower Q ≠ 0)
    (hq : ∀ z ∈ Y, plane (z i) (z j) Q = 0)
    (E : Set (MvPolynomial ι (MvPolynomial Bool L)))
    (he : ∀ z ∈ Y, z ∈ samples E (z i) (z j))
    (p : MvPolynomial ι (MvPolynomial Bool L))
    (hp : ∀ z ∈ samples E (x i) (x j), eval₂ (plane (x i) (x j)) z p = 0) :
    ∃ s : MvPolynomial ι ℂ, eval x s ≠ 0 ∧ s * expandAt i j p ∈ vanishingIdeal ℂ Y := by
  apply saturate
  intro P pr le sub
  let D := MvPolynomial ι ℂ ⧸ P
  let k := Ideal.Quotient.mkₐ ℂ P
  let y (l : ι) := k (X l)
  let h₀ := Ideal.Quotient.liftₐ P (aeval (R:=ℂ) x)
    (fun r hr => by rw [aeval_eq_eval]; exact RingHom.mem_ker.mp (sub hr))
  let : Algebra L D := ((algebraMap ℂ D).comp (algebraMap L ℂ)).toAlgebra
  let h : D →ₐ[L] ℂ := { h₀.toRingHom with commutes' := fun c => h₀.commutes (algebraMap L ℂ c) }
  have point (l) : h (y l) = x l := aeval_X x l
  have eq (p : MvPolynomial ι ℂ) : eval₂ (algebraMap ℂ D) y p = k p := by
    have a : aeval (R:=ℂ) y = k := MvPolynomial.algHom_ext fun l => aeval_X y l
    exact DFunLike.congr_fun a p
  have van (r : MvPolynomial ι (MvPolynomial Bool L))
      (hv : ∀ z ∈ Y, eval₂ (plane (z i) (z j)) z r = 0) : eval₂ (plane (y i) (y j)) y r = 0 := by
    rw [← expand_eval (L:=L) i j y (algebraMap ℂ D) (fun _ => rfl),eq]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply le
    rw [mem_vanishingIdeal_iff]
    intro z hz
    exact (expand_eval (L:=L) i j z (algebraMap ℂ ℂ) (fun _ => rfl) r).trans (hv z hz)
  have vq : plane (y i) (y j) Q = 0 := by
    simpa only [eval₂_C] using van (C Q) (fun z hz => by rw [eval₂_C]; exact hq z hz)
  let M := AlgebraicClosure (FractionRing D)
  let w := (algebraMap (FractionRing D) M).comp (algebraMap D (FractionRing D))
  have iw : Function.Injective w :=
    (algebraMap (FractionRing D) M).injective.comp (IsFractionRing.injective D (FractionRing D))
  obtain ⟨σ,hσ⟩ := lift_pair (y i) (y j) h (by rw [point]; exact ht)
    (by rw [point]; exact ha) Q vq hn w iw
  rw [point,point] at hσ
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change k _ = 0
  rw [← eq,expand_eval (L:=L) i j y (algebraMap ℂ D) (fun _ => rfl)]
  exact transfer _ _ w iw σ hσ E p hp y (fun r hr => van r fun z hz => he z hz r hr)
end Ground
end
end

section
noncomputable section
open MvPolynomial Set
namespace Ground
variable {ι L : Type} [Fintype ι] [CommRing L] [IsDomain L] [Algebra L ℂ]
theorem slice_lift (Y : Set (ι → ℂ)) (x : ι → ℂ) (i j : ι)
    (ht : Transcendental L (x i))
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {x i}) ℂ)
    (Q : MvPolynomial Bool L) (hn : tower Q ≠ 0)
    (hq : ∀ z ∈ Y, plane (z i) (z j) Q = 0)
    (E : Set (MvPolynomial ι (MvPolynomial Bool L)))
    (he : ∀ z ∈ Y, z ∈ samples E (z i) (z j))
    (p : MvPolynomial ι ℂ) (hp : p ∈ vanishingIdeal ℂ (samples E (x i) (x j))) :
    ∃ P ∈ vanishingIdeal ℂ Y, ∃ s : MvPolynomial ι ℂ, eval x s ≠ 0 ∧
      ∀ z : ι → ℂ, z i = x i → z j = x j → eval z P = eval z s * eval z p := by
  let e := Orbit.pt L (x i) (x j)
  let : Algebra.IsAlgebraic (Subfield.closure (e.range : Set ℂ)) ℂ := Orbit.finite_point ha (x j)
  have mem := Orbit.span_specializations e (samples E (x i) (x j))
    (fun τ h => Orbit.stable_polynomial E τ (fun c => by simpa [e,Orbit.pt] using h (C c)) (by simpa [e,Orbit.pt] using h (X true)) (by simpa [e,Orbit.pt] using h (X false))) p (fun z hz => mem_vanishingIdeal_iff.mp hp z hz)
  clear hp
  induction mem using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨q,rfl,h⟩ := hr
    obtain ⟨s,ns,hs⟩ := vertical Y x i j ht ha Q hn hq E he q
      (fun z hz => by rw [← eval_map]; exact h z hz)
    refine ⟨_,hs,s,ns,fun z u v => ?_⟩
    rw [map_mul,eval_map]
    congr 1
    change eval₂ (algebraMap ℂ ℂ) z (expandAt i j q) = _
    rw [expand_eval (L:=L) i j z (algebraMap ℂ ℂ) (fun _ => rfl),u,v]
    rfl
  | zero => exact ⟨0,zero_mem _,1,by simp,by simp⟩
  | add a b _ _ A B =>
    obtain ⟨r,hr,s,hs,h⟩ := A
    obtain ⟨q,hq',t,ht',g⟩ := B
    refine ⟨_,add_mem (Ideal.mul_mem_left _ t hr) (Ideal.mul_mem_left _ s hq'),s*t,
      by rw [map_mul]; exact mul_ne_zero hs ht',fun z u v => ?_⟩
    rw [map_add,map_mul,map_mul,h z u v,g z u v,map_mul,map_add]
    ring
  | smul c a _ A =>
    obtain ⟨r,hr,s,hs,h⟩ := A
    refine ⟨_,Ideal.mul_mem_left _ (C c) hr,s,hs,fun z u v => ?_⟩
    rw [← C_mul',map_mul,h z u v,map_mul]
    ring
end Ground
end
end

section
noncomputable section
open MvPolynomial Set
namespace Ground
variable {ι L : Type} [Fintype ι] [CommRing L] [Algebra L ℂ]
def specialize (i j : ι) : MvPolynomial Bool L →+* MvPolynomial ι ℂ :=
  eval₂Hom (C.comp (algebraMap L ℂ)) (fun k => if k then X i else X j)

omit [Fintype ι] in
lemma spec_eval (i j : ι) (Q : MvPolynomial Bool L) (z : ι → ℂ) :
    eval z (specialize i j Q) = plane (z i) (z j) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [specialize,plane]
  | add p q h g => rw [map_add,map_add,map_add,h,g]
  | mul_X p k h =>
    rw [map_mul,map_mul,map_mul,h]
    cases k <;> simp [plane,specialize]

lemma second {Y : Set (ι → ℂ)} {x v : ι → ℂ} (i j : ι)
    (t : dirs Y x v) (hv : v i = 0) (Q : MvPolynomial Bool L)
    (simple : deriv (fun b => plane (x i) b Q) (x j) ≠ 0)
    (hq : ∀ z ∈ Y, plane (z i) (z j) Q = 0) : v j = 0 := by
  let q := fun b => plane (x i) b Q
  have dh : DifferentiableAt ℂ q (x j) := by
    by_contra h
    exact simple (deriv_zero_of_not_differentiableAt h)
  have dv : HasDerivAt (fun c : ℂ => x j + c * v j) (v j) 0 := by
    simpa using (((hasDerivAt_id' (𝕜:=ℂ) 0).mul_const (v j)).const_add (x j))
  have dg : HasDerivAt q (deriv q (x j)) (x j + (0:ℂ)*v j) := by simpa using dh.hasDerivAt
  have line := line_der (specialize i j Q) x v
  have mem : specialize i j Q ∈ vanishingIdeal ℂ Y :=
    mem_vanishingIdeal_iff.mpr fun z hz => (spec_eval i j Q z).trans (hq z hz)
  have same : (fun c : ℂ => eval (x+c • v) (specialize i j Q)) =
      q ∘ (fun c : ℂ => x j + c * v j) := by
    funext c
    simp [spec_eval,hv,q]
  rw [same,t _ mem] at line
  exact (mul_eq_zero.mp ((dg.comp 0 dv).unique line)).resolve_left simple

lemma tower_ne (u b : ℂ) (Q : MvPolynomial Bool L)
    (simple : deriv (fun c => plane u c Q) b ≠ 0) : tower Q ≠ 0 := by
  intro e
  have hz : (fun c => plane u c Q) = (fun _ : ℂ => (0:ℂ)) := by
    funext c
    rw [← tower_eval,e,Polynomial.eval₂_zero]
  rw [hz] at simple
  exact simple (deriv_const _ _)
end Ground
end
end

section
noncomputable section
open MvPolynomial Set Filter Topology
namespace Ground
variable {ι L : Type} [Fintype ι] [CommRing L] [IsDomain L] [Algebra L ℂ]
  {d : ℕ}

def GoodPatch (S : Set (ι → ℂ)) (x : ι → ℂ) (d : ℕ) : Prop :=
  ∃ (f : Fin d → MvPolynomial ι ℂ) (ψ : B d → ι → ℂ), ψ 0 = x ∧
    (∀ i, AnalyticAt ℂ (fun z => ψ z i) 0) ∧ (∀ᶠ z in 𝓝 0, ψ z ∈ S) ∧
    (∀ i, ∀ᶠ z in 𝓝 0, eval (ψ z) (f i) = z i) ∧
    ∀ v, dirs S x v → (∀ i, fderiv ℂ (fun z => eval z (f i)) x v = 0) → v = 0

def AtMark (Y : Set (ι → ℂ)) (x : ι → ℂ) (d : ℕ) : Prop :=
  let I := vanishingIdeal ℂ Y
  let m := (RingHom.ker (eval x)).map (Ideal.Quotient.mk I)
  ∃ _ : m.IsPrime, IsRegularLocalRing (Localization.AtPrime m) ∧
    ringKrullDim (Localization.AtPrime m) = d

theorem mark (Y : Set (ι → ℂ)) (x : ι → ℂ) (i j : ι)
    (ht : Transcendental L (x i))
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {x i}) ℂ)
    (Q : MvPolynomial Bool L)
    (simple : deriv (fun c => plane (x i) c Q) (x j) ≠ 0)
    (hq : ∀ z ∈ Y, plane (z i) (z j) Q = 0)
    (stable : ∀ w ∈ Y, ∀ y, (∀ p : MvPolynomial ι L, eval₂ (algebraMap L ℂ) w p = 0 →
        eval₂ (algebraMap L ℂ) y p = 0) → y ∈ Y)
    (E : Set (MvPolynomial ι (MvPolynomial Bool L)))
    (he : ∀ z ∈ Y, z ∈ samples E (z i) (z j))
    (slice : samples E (x i) (x j) = {z ∈ Y | z i = x i ∧ z j = x j})
    (patch : GoodPatch (samples E (x i) (x j)) x d) : AtMark Y x (d+1) := by
  obtain ⟨f,ψ,center,an,mem,param,inj⟩ := patch
  have cut : ∀ᶠ z in 𝓝 0, ψ z ∈ Y ∧ ψ z i = x i ∧ ψ z j = x j := by rwa [slice] at mem
  have key := raised_chart Y (X i - C (x i)) (transverse_parameter ht Y i stable)
    ψ an (cut.mono fun _ h => h.1)
    (cut.mono fun _ h => by rw [map_sub,eval_X,eval_C,h.2.1,sub_self]) f param
  rw [center] at key
  unfold AtMark
  rw [Nat.cast_add,Nat.cast_one]
  apply key
  intro v t dv u
  have vi : v i = 0 := by
    have e := line_der (X i - C (x i)) x v
    rw [dv] at e
    simp only [map_sub,eval_X,eval_C,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left] at e
    have g : HasDerivAt (fun c : ℂ => c * v i) (v i) 0 := by
      simpa using (hasDerivAt_id' (𝕜:=ℂ) 0).mul_const (v i)
    exact g.unique e
  have vj := second i j t vi Q simple hq
  refine inj v ?_ u
  intro p hp
  obtain ⟨P,hP,s,hs,e⟩ := slice_lift Y x i j ht ha Q (tower_ne _ _ Q simple) hq E he p hp
  have hx : x ∈ samples E (x i) (x j) := center ▸ mem.self_of_nhds
  exact cleared t (mem_vanishingIdeal_iff.mp hp _ hx) hP hs
    (fun z => e _ (by simp [vi]) (by simp [vj]))
end Ground
end
end

section
noncomputable section
namespace Ground
open MvPolynomial Set
variable {ι L : Type} [CommRing L] [Algebra L ℂ] (i₀ i j : ι)
    (T : Set (MvPolynomial ι L)) (t a : ℂ)

def fib :=
  {z : ι → ℂ | z i₀ = 1 ∧ z i = t ∧ z j = a ∧ ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) z P = 0}

def overPlane (Q : MvPolynomial Bool L) :=
  {z : ι → ℂ | z i₀ = 1 ∧ plane (z i) (z j) Q = 0 ∧ ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) z P = 0}

def tests : Set (MvPolynomial ι (MvPolynomial Bool L)) :=
  MvPolynomial.map C '' T ∪ {X i₀ - 1, X i - C (X true), X j - C (X false)}

private lemma unionTests {α : Type*} {s t : Set α} {p : α → Prop} :
    (∀ x ∈ s ∪ t, p x) ↔ (∀ x ∈ s, p x) ∧ (∀ x ∈ t, p x) := by
  simp_rw [mem_union, or_imp, forall_and]

private lemma singletonTest {α : Type*} {P : α → Prop} {a : α} :
    (∀ x ∈ ({a} : Set α), P x) ↔ P a := by simp

lemma sample_set :
    samples (tests i₀ i j T) t a = fib i₀ i j T t a := by
  ext z
  have e (p : MvPolynomial ι L) : eval₂Hom (plane t a) z (MvPolynomial.map C p) =
      eval₂Hom (algebraMap L ℂ) z p := by
    change eval₂ _ _ _ = eval₂ _ _ _
    rw [eval₂_map]
    have eq : (plane (L:=L) t a).comp C = algebraMap L ℂ :=
      RingHom.ext fun c => by simp [plane]
    rw [eq]
  change (∀ p ∈ tests i₀ i j T, eval₂Hom (plane t a) z p = 0) ↔ _
  simp only [tests,unionTests,forall_mem_image,e,forall_mem_insert,singletonTest,
    map_sub,eval₂Hom_X',map_one,eval₂Hom_C,sub_eq_zero,fib,mem_ofPred_eq]
  simp only [plane,eval₂Hom_X',↓reduceIte,Bool.false_eq_true]
  tauto

def substPlane : MvPolynomial Bool L →+* MvPolynomial ι L :=
  eval₂Hom C fun b => if b then X i else X j

lemma plane_at (Q : MvPolynomial Bool L) (z : ι → ℂ) :
    eval₂Hom (algebraMap L ℂ) z (substPlane i j Q) = plane (z i) (z j) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [substPlane,plane]
  | add p q h g => rw [map_add,map_add,map_add,h,g]
  | mul_X p k h =>
    rw [map_mul,map_mul,map_mul,h]
    cases k <;> simp [plane,substPlane]

lemma stable (Q : MvPolynomial Bool L) (w : ι → ℂ) (hw : w ∈ overPlane i₀ i j T Q)
    (y : ι → ℂ) (h : ∀ p : MvPolynomial ι L, eval₂Hom (algebraMap L ℂ) w p = 0 →
        eval₂Hom (algebraMap L ℂ) y p = 0) : y ∈ overPlane i₀ i j T Q := by
  refine ⟨?_,?_,fun p hp => h p (hw.2.2 p hp)⟩
  · have e := h (X i₀ - 1) (by rw [map_sub,eval₂Hom_X',map_one,hw.1,sub_self])
    rw [map_sub,eval₂Hom_X',map_one,sub_eq_zero] at e
    exact e
  · rw [← plane_at]
    exact h _ (by rw [plane_at]; exact hw.2.1)
end Ground
end
end

section
noncomputable section
namespace Ground
open MvPolynomial Set
variable {ι L : Type} [Fintype ι] [CommRing L] [IsDomain L] [Algebra L ℂ] {d : ℕ}
    (i₀ i j : ι) (T : Set (MvPolynomial ι L)) (Q : MvPolynomial Bool L)

theorem generic_regular (x : ι → ℂ)
    (ht : Transcendental L (x i)) (ha : Algebra.IsAlgebraic (Algebra.adjoin L {x i}) ℂ)
    (hq : plane (x i) (x j) Q = 0)
    (simple : deriv (fun c => plane (x i) c Q) (x j) ≠ 0)
    (chart : GoodPatch (fib i₀ i j T (x i) (x j)) x d) :
    AtMark (overPlane i₀ i j T Q) x (d+1) := by
  refine mark _ x i j ht ha Q simple (fun _ h => h.2.1)
    (stable i₀ i j T Q) (tests i₀ i j T) ?_ ?_ ?_
  · intro z hz
    rw [sample_set]
    exact ⟨hz.1,rfl,rfl,hz.2.2⟩
  · rw [sample_set]
    ext z
    simp only [fib,overPlane,mem_ofPred_eq]
    constructor
    · rintro ⟨a,b,c,e⟩
      exact ⟨⟨a,by rw [b,c,hq],e⟩,b,c⟩
    · rintro ⟨⟨a,_,e⟩,b,c⟩
      exact ⟨a,b,c,e⟩
  · rwa [sample_set]

omit [Fintype ι] [IsDomain L] in
lemma enlarge {κ : Type} (B : Subalgebra L ℂ) (p : MvPolynomial κ L) (x : κ → ℂ) :
    eval₂Hom (algebraMap B ℂ) x (MvPolynomial.map (algebraMap L B) p) =
    eval₂Hom (algebraMap L ℂ) x p := by
  change eval₂ _ _ _ = eval₂ _ _ _
  rw [eval₂_map,← IsScalarTower.algebraMap_eq L B ℂ]

theorem plane_regular (x : ι → ℂ) (ht : Transcendental L (x i))
    (hq : plane (x i) (x j) Q = 0)
    (simple : deriv (fun c => plane (x i) c Q) (x j) ≠ 0)
    (chart : GoodPatch (fib i₀ i j T (x i) (x j)) x d) :
    AtMark (overPlane i₀ i j T Q) x (d+1) := by
  obtain ⟨B,hb,ha⟩ := PencilArc.frozen ht
  let U := MvPolynomial.map (algebraMap L B) '' T
  let R := MvPolynomial.map (algebraMap L B) Q
  have eq (u b : ℂ) : plane u b R = plane u b Q :=
    enlarge B Q (fun k => if k then u else b)
  have e (z : ι → ℂ) :
      (∀ p ∈ U, eval₂Hom (algebraMap B ℂ) z p = 0) ↔
      ∀ p ∈ T, eval₂Hom (algebraMap L ℂ) z p = 0 := by
    simp only [U,forall_mem_image,enlarge]
  have same : overPlane i₀ i j U R = overPlane i₀ i j T Q := by
    ext z
    simp only [overPlane,mem_ofPred_eq,eq,e]
  rw [← same]
  refine generic_regular i₀ i j U R x hb ha ((eq _ _).trans hq) ?_ ?_
  · simpa only [eq] using simple
  · have hf : fib i₀ i j U (x i) (x j) = fib i₀ i j T (x i) (x j) := by
      ext z
      simp only [fib,mem_ofPred_eq,e]
    rwa [hf]
end Ground
end
end

section
noncomputable section
namespace SegreGraph
open OMA.S_wp_hodge_conjecture Set MvPolynomial Filter Topology
open scoped ContDiff
variable {s n k N j : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
  (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  (e : Fin (N+1) ≃ Fin 3 × Fin (k+1))
  (T : Set (MvPolynomial (D s n) L))
  (t a : ℂ)

def pushPair (x : HSpace s × HSpace n) := triple d e (t,a,x)
def pullPair (y : HSpace N) := (first d (last e y), last d (last e y))

lemma pushDiff : ContDiff ℝ ω (pushPair d e t a) :=
  (triple_diff d e).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

lemma pullDiff : ContDiff ℝ ω (pullPair d e) :=
  ((first_diff d).comp (last_diff e)).prodMk ((last_diff d).comp (last_diff e))

lemma retractPair {x : HSpace s × HSpace n} (hx : x ∈ family (zeros T) t a) :
    pullPair d e (pushPair d e t a x) = x := by
  obtain ⟨v,w,nv,nw,rfl,_⟩ := hx
  simp only [pullPair,pushPair,triple,last_enc e (basene _ _),first_enc d _ nw,last_enc d nv]

def RealGerms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (m : ℕ) : Prop :=
  ∀ x ∈ X, ∃ (u : HChartSpace m) (g : HChartSpace m → E),
    g u = x ∧ ContDiffAt ℝ ω g u ∧ Function.Injective (fderiv ℝ g u) ∧
    (∀ᶠ v in 𝓝 u, g v ∈ X) ∧ (∀ W ∈ 𝓝 u, ∀ᶠ y in 𝓝[X] x, y ∈ g '' W)

lemma transport (germs : RealGerms (family (zeros T) t a) j) :
    RealGerms (pushPair d e t a '' family (zeros T) t a) j := by
  let A := family (zeros T) t a
  let f := pushPair d e t a
  let h := pullPair d e
  have r : ∀ x ∈ A, h (f x) = x := fun _ hx => retractPair d e T t a hx
  have df : ContDiff ℝ ω f := pushDiff d e t a
  have dh : ContDiff ℝ ω h := pullDiff d e
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,g,gu,dg,ig,near,cover⟩ := germs x hx
  refine ⟨u,f ∘ g,congrArg f gu,df.contDiffAt.comp u dg,?_,
    near.mono (fun v hv => mem_image_of_mem f hv),?_⟩
  · have comp : h ∘ (f ∘ g) =ᶠ[𝓝 u] g := near.mono fun _ hv => r _ hv
    have eq := comp.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp u (dh.differentiable (by simp) _) ((df.contDiffAt.comp u dg).differentiableAt (by simp))] at eq
    intro p q hp
    apply ig
    rw [← eq]
    exact congrArg (fderiv ℝ h ((f ∘ g) u)) hp
  · intro W hW
    have back : ∀ᶠ y in 𝓝[f '' A] (f x), h y ∈ A ∧ f (h y) = y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨z,hz,rfl⟩ := hy
      rw [r z hz]
      exact ⟨hz,rfl⟩
    have tend : Tendsto h (𝓝[f '' A] (f x)) (𝓝[A] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,back.mono fun _ hy => hy.1⟩
      simpa only [r x hx] using (dh.continuous.continuousWithinAt
        (s:=f '' A) (x:=f x)).tendsto
    filter_upwards [tend.eventually (cover W hW),back] with y hy he
    obtain ⟨v,hv,ev⟩ := hy
    exact ⟨v,hv,(congrArg f ev).trans he.2⟩
end SegreGraph
end
end

section
noncomputable section
namespace SegreGraph
open OMA.S_wp_hodge_conjecture Set MvPolynomial Filter Topology
open scoped ContDiff
variable {s n k N : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
  (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  (e : Fin (N+1) ≃ Fin 3 × Fin (k+1))
  (T : Set (MvPolynomial (D s n) L)) (t a : ℂ)
  (pure : ∀ x ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), x = raw r v w)

def proportionalSlice (z : D s n → ℂ) : Prop :=
  ∀ l, z l = base t a l.1 * z (0,l.2)

lemma raw_slice (v : V s) (w : V n) : proportionalSlice t a (raw (base t a) v w) := by
  intro l
  simp only [raw,base,Matrix.cons_val_zero,one_mul,mul_assoc]

include pure in
lemma split_slice {z : D s n → ℂ} (hz : z ∈ zeros T) (nz : z ≠ 0)
    (hz' : proportionalSlice t a z) :
    ∃ (v : V s) (w : V n), v ≠ 0 ∧ w ≠ 0 ∧ z = raw (base t a) v w := by
  obtain ⟨r,v,w,rfl⟩ := pure z hz
  have eq : raw r v w = raw (base t a) (r 0 • v) w := by
    funext l
    exact (hz' l).trans (by simp [raw,mul_assoc])
  refine ⟨_,_,?_,?_,eq⟩ <;> intro h <;> apply nz <;> rw [eq,h] <;> funext i <;> simp [raw]

include pure in
lemma sliced_image (y : HSpace N) :
    y ∈ pushPair d e t a '' family (zeros T) t a ↔
    ∃ z ∈ zeros T, z ≠ 0 ∧ proportionalSlice t a z ∧ projPt (z ∘ flatten d e) = y := by
  constructor
  · rintro ⟨_,⟨v,w,nv,nw,rfl,h⟩,rfl⟩
    refine ⟨_,h,?_,raw_slice t a v w,?_⟩
    · intro z
      have hz := ne_tens e (basene t a) (ne_tens d nv nw)
      rw [← raw_eq,z] at hz
      exact hz rfl
    · rw [raw_eq,proj_tens,proj_tens]
      rfl
  · rintro ⟨z,h,nz,sl,rfl⟩
    obtain ⟨v,w,nv,nw,rfl⟩ := split_slice T t a pure h nz sl
    refine ⟨_,⟨v,w,nv,nw,rfl,h⟩,?_⟩
    rw [raw_eq,proj_tens,proj_tens]
    rfl

include pure in
lemma sliced_alg (hom : ∀ P ∈ T, ∃ r, P.IsHomogeneous r) :
    ProjAlg N (pushPair d e t a '' family (zeros T) t a) := by
  let f := flatten d e
  let liftP := fun p : MvPolynomial (D s n) L => rename f.symm (MvPolynomial.map (algebraMap L ℂ) p)
  let lin := fun l : D s n => X (f.symm l) - C (base t a l.1) * X (f.symm (0,l.2))
  have ev (p : MvPolynomial (D s n) L) (w : V N) :
      eval w (liftP p) = eval₂Hom (algebraMap L ℂ) (w ∘ f.symm) p := by
    unfold liftP
    rw [eval_rename,eval_map]
    rfl
  refine ⟨liftP '' T ∪ range lin,?_,?_⟩
  · rintro p (⟨q,hq,rfl⟩ | ⟨l,rfl⟩)
    · obtain ⟨r,hr⟩ := hom q hq
      exact ⟨r,(hr.map (algebraMap L ℂ)).rename_isHomogeneous⟩
    · exact ⟨1,(isHomogeneous_X _ _).sub (by
        simpa using (isHomogeneous_C _ (base t a l.1)).mul (isHomogeneous_X ℂ (f.symm (0,l.2))))⟩
  intro y
  rw [sliced_image d e T t a pure]
  constructor
  · rintro ⟨z,hz,nz,c,rfl⟩
    have back : z ∘ f ∘ f.symm = z := by funext i; simp
    have non : z ∘ f ≠ 0 := fun h => nz (by rw [← back,← Function.comp_assoc,h]; rfl)
    refine ⟨z ∘ f,non,rfl,?_⟩
    rintro _ (⟨p,hp,rfl⟩ | ⟨l,rfl⟩)
    · rw [ev,Function.comp_assoc,back]
      exact hz p hp
    · simp only [lin,map_sub,map_mul,eval_X,eval_C,Function.comp_apply,Equiv.apply_symm_apply]
      exact sub_eq_zero.mpr (c l)
  · rintro ⟨w,nw,rfl,h⟩
    have back : (w ∘ f.symm) ∘ f = w := by funext l; simp
    refine ⟨w ∘ f.symm,?_,fun h => nw (by rw [← back,h]; rfl),?_,congrArg projPt back⟩
    · intro p hp
      rw [← ev]
      exact h _ (Or.inl ⟨p,hp,rfl⟩)
    · intro l
      have test := h _ (Or.inr (mem_range_self l))
      simpa only [lin,map_sub,map_mul,eval_X,eval_C,sub_eq_zero,Function.comp_apply] using test
end SegreGraph
end
end

section
noncomputable section
namespace SegreGraph
open OMA.S_wp_hodge_conjecture Set MvPolynomial Filter Topology
variable {s n k N : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
  (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  (e : Fin (N+1) ≃ Fin 3 × Fin (k+1))
  (T : Set (MvPolynomial (D s n) L)) (t a : ℂ)
  (hom : ∀ P ∈ T, ∃ r, P.IsHomogeneous r)
  (pure : ∀ x ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), x = raw r v w)

include pure hom in
lemma id_patch (i : Fin (s+1) × Fin (n+1)) :
    {z : D s n → ℂ | z (0,i) = 1 ∧ projPt (z ∘ flatten d e) ∈
      pushPair d e t a '' family (zeros T) t a} =
    {z : D s n → ℂ | z (0,i) = 1 ∧ z (1,i) = t ∧ z (2,i) = a ∧ z ∈ zeros T} := by
  let f := flatten d e
  have nz {z : D s n → ℂ} (h : z (0,i) = 1) : z ≠ 0 := fun eq =>
    one_ne_zero (h.symm.trans (congrFun eq (0,i)))
  have nz' {z : D s n → ℂ} (h : z ≠ 0) : z ∘ f ≠ 0 := by
    intro he
    apply h
    funext j
    obtain ⟨j,rfl⟩ := f.surjective j
    exact congrFun he j
  ext z
  simp only [mem_ofPred_eq,sliced_image d e T t a pure]
  constructor
  · rintro ⟨h0,u,hu,nu,cu,eq⟩
    obtain ⟨c,nc,ez⟩ := GraphAtlas.proportional (nz' (nz h0)) (nz' nu) eq.symm
    have ezu : z = c • u := by
      funext j
      obtain ⟨j,rfl⟩ := f.surjective j
      exact congrFun ez j
    have hv (j : Fin 3) : z (j,i) = base t a j := by
      rw [ezu] at h0 ⊢
      change c * u (0,i) = 1 at h0
      rw [Pi.smul_apply,smul_eq_mul,cu (j,i),mul_left_comm]
      exact (congrArg (base t a j * ·) h0).trans (mul_one _)
    exact ⟨h0,hv 1,hv 2,ezu.symm ▸ scale_zero T hom hu c⟩
  · rintro ⟨h0,h1,h2,h⟩
    refine ⟨h0,z,h,nz h0,?_,rfl⟩
    have r (j : Fin 3) : base t a j = z (j,i) := by
      fin_cases j
      · exact h0.symm
      · exact h1.symm
      · exact h2.symm
    intro l
    rw [r]
    calc
      z l = z l * z (0,i) := by rw [h0,mul_one]
      _ = z (l.1,i) * z (0,l.2) := by
        obtain ⟨u,v,w,rfl⟩ := pure z h
        simp only [raw]
        ring
end SegreGraph
end
end
section
-- Adapted from public proofs #400606 by @William7743 and #363294 by @longvvy.
-- Central patch selection and tangent tests by @drdedge.
-- Credit: @William7743 for the regular equations, analytic charts and tangent comparison.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400606
-- The following dependency slice follows the notation of the regular equations argument.

noncomputable section

namespace SupportDimension
open Set Filter
open scoped Topology
variable {𝕜 E F : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem inverse_patch {f : E → F} {x : E} {e : E ≃L[𝕜] F}
    (smooth : ContDiffAt 𝕜 1 f x) (diff : HasFDerivAt f (e : E →L[𝕜] F) x) :
    ∃ g : F → E, g (f x) = x ∧ ContDiffAt 𝕜 1 g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have st := smooth.hasStrictFDerivAt' diff one_ne_zero
  let h := st.toOpenPartialHomeomorph f
  have pt : h.symm (f x) = x := st.localInverse_apply_image
  refine ⟨h.symm,pt,?_,st.eventually_right_inverse,st.eventually_left_inverse⟩
  apply h.contDiffAt_symm (f₀' := e) st.image_mem_toOpenPartialHomeomorph_target
  · rw [pt]
    exact diff
  · rw [pt]
    exact smooth
end SupportDimension

namespace SupportDimension
open OMA.S_wp_hodge_conjecture
open scoped Topology NNReal

lemma complex_derivative_lipschitz {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall u₀ r ⊆ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ g) (Metric.closedBall u₀ r) := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let r₀ : ℝ := R / 2
  have hr₀pos : 0 < r₀ := by positivity
  have hr₀sub : Metric.closedBall u₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < R)).trans hRsub
  have hcomp : IsCompact (Metric.closedBall u₀ r₀) := isCompact_closedBall u₀ r₀
  have hcont : ContinuousOn g (Metric.closedBall u₀ r₀) :=
    (hg.continuousOn).mono hr₀sub
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hcont.norm).bddAbove
  let M : ℝ := max M₀ 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hM : ∀ w ∈ Metric.closedBall u₀ r₀, ‖g w‖ ≤ M := fun w hw =>
    le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  have hfd_bound : ∀ u ∈ Metric.closedBall u₀ (r₀ / 2), ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let γ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v₁)
      have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 2 + r₀ / 2 := by linarith
          _ = r₀ := by ring
      have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
        hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
          (fun z hz => hr₀sub (hmaps z hz))
      have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
        refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact hγ_on.continuousOn
      have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
        have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
          have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
            (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
              (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
          have h0eq : u + (0 : ℂ) • v₁ = u := by simp
          rwa [h0eq]
        have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
        exact hgu.comp_hasDerivAt 0 hline
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
        (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
      rw [hderiv_γ.deriv] at hca
      have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]
        simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
      rw [hle] at hca
      nlinarith
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  have hfd_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 4), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 4),
      ‖fderiv ℂ g u₁ - fderiv ℂ g u₂‖ ≤ (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let δ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u₁ + z • v₁) - g (u₂ + z • v₁)
      have hmaps : ∀ u ∈ Metric.closedBall u₀ (r₀ / 4), ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 4),
          u + z • v₁ ∈ Metric.closedBall u₀ (r₀ / 2) := by
        intro u hu z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 4 + r₀ / 4 := by linarith
          _ = r₀ / 2 := by ring
      have hδ_diff : DiffContOnCl ℂ δ (Metric.ball 0 (r₀ / 4)) := by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => g (u₁ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₁).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₁ hu₁ z hz)))
        have h2 : DifferentiableOn ℂ (fun z : ℂ => g (u₂ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₂).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₂ hu₂ z hz)))
        refine ⟨(h1.sub h2).mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact (h1.sub h2).continuousOn
      have hderiv_δ : HasDerivAt δ ((fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁) 0 := by
        have h1 : HasDerivAt (fun z : ℂ => g (u₁ + z • v₁)) ((fderiv ℂ g u₁) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₁) (u₁ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)))).hasFDerivAt
            have h0eq : u₁ + (0 : ℂ) • v₁ = u₁ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₁ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₁
          exact hgu.comp_hasDerivAt 0 hline
        have h2 : HasDerivAt (fun z : ℂ => g (u₂ + z • v₁)) ((fderiv ℂ g u₂) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₂) (u₂ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)))).hasFDerivAt
            have h0eq : u₂ + (0 : ℂ) • v₁ = u₂ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₂ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₂
          exact hgu.comp_hasDerivAt 0 hline
        exact h1.sub h2
      have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (r₀ / 4), ‖δ z‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
        intro z hz
        have h1 := hg_lip (u₁ + z • v₁) (hmaps u₁ hu₁ z (Metric.sphere_subset_closedBall hz))
          (u₂ + z • v₁) (hmaps u₂ hu₂ z (Metric.sphere_subset_closedBall hz))
        have hsub : (u₁ + z • v₁) - (u₂ + z • v₁) = u₁ - u₂ := by abel
        simpa [δ, hsub] using h1
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 4)
        (C := (2 * M / r₀) * ‖u₁ - u₂‖) (by positivity) hδ_diff hbd_sph
      rw [hderiv_δ.deriv] at hca
      have hscale : (fderiv ℂ g u₁ - fderiv ℂ g u₂) v = (‖v‖ : ℂ) • (fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]; simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hEq : (2 * M / r₀) * ‖u₁ - u₂‖ / (r₀ / 4) = (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by field_simp; ring
      rw [hEq] at hca
      nlinarith
  refine ⟨r₀ / 4, by positivity,
    (Metric.closedBall_subset_closedBall (by linarith : r₀ / 4 ≤ r₀)).trans hr₀sub,
    ⟨8 * M / r₀ ^ 2,by positivity⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact hfd_lip u hu v hv

theorem complex_c1 {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u : HChartSpace d} (hu : u ∈ U) : ContDiffAt ℂ 1 g u := by
  obtain ⟨r,hr,sub,K,lip⟩ := complex_derivative_lipschitz hU hg hu
  refine contDiffAt_one_iff.mpr ⟨fderiv ℂ g,_,Metric.closedBall_mem_nhds u hr,
    lip.continuousOn,?_⟩
  exact fun v hv => (hg.differentiableAt (hU.mem_nhds (sub hv))).hasFDerivAt
end SupportDimension

namespace SupportDimension
open Set Filter
open scoped Topology NNReal ENNReal

lemma pointwise_dim {E F : Type} [MetricSpace E] [MetricSpace F] [SecondCountableTopology E]
    {s : Set E} (h : E → F) (bound : ∀ x ∈ s, ∃ C : ℝ,
      ∀ᶠ y in 𝓝[s] x, dist (h y) (h x) ≤ C * dist y x) :
    dimH (h '' s) ≤ dimH s := by
  let A (i : ℕ × ℕ) := {x ∈ s | ∀ y ∈ s, dist y x < 1 / ((i.2 : ℝ)+1) →
    dist (h y) (h x) ≤ i.1 * dist y x}
  have cover : s ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨C,b⟩ := bound _ hx
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp b
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
    apply mem_iUnion.mpr
    refine ⟨(k,j),hx,fun y hy dist_lt => ?_⟩
    exact (near ⟨Metric.mem_ball.mpr (dist_lt.trans hj),hy⟩).trans
      (mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  refine (dimH_mono (image_mono cover)).trans ?_
  rw [image_iUnion,dimH_iUnion]
  refine iSup_le fun i => le_trans ?_ (dimH_mono (show A i ⊆ s from fun _ h => h.1))
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  let r := 1 / ((i.2 : ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  let V := Metric.ball x (r/2) ∩ A i
  have near : V ∈ 𝓝[A i] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))) self_mem_nhdsWithin
  refine ⟨(i.1 : ℝ≥0),V,near,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨hu,au⟩ v ⟨hv,av⟩
  have lut : dist u x < r/2 := Metric.mem_ball.mp hu
  have lvt : dist x v < r/2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv
  have lt : dist u v < r := (dist_triangle _ x _).trans_lt (by linarith)
  simpa only [NNReal.coe_natCast] using av.2 u au.1 lt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]

theorem chart_dim_le {U : Set E} {s : Set F} (f : E → F) (h : F → E)
    (image : f '' U = s) (continuous : ContinuousOn h s)
    (ret : ∀ x ∈ U, h (f x) = x)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (inj : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    dimH U ≤ dimH s := by
  have inv (z) (hz : z ∈ s) : f (h z) = z := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [ret x hx]
  have inc : U ⊆ h '' s := fun x hx => ⟨f x, by rw [← image]; exact mem_image_of_mem _ hx,ret x hx⟩
  refine (dimH_mono inc).trans (pointwise_dim h ?_)
  intro z hz
  have hu : h z ∈ U := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rwa [ret x hx]
  obtain ⟨K,_,hk⟩ :=
    (fderiv ℝ f (h z)).toLinearMap.injective_iff_antilipschitz.mp (inj _ hu)
  have ind : Topology.IsInducing (fderiv ℝ f (h z)) :=
    hk.isInducing (fderiv ℝ f (h z)).continuous
  obtain ⟨C,b⟩ := ((diff _ hu).hasFDerivAt.isTheta_sub ind).isBigO_symm.bound
  refine ⟨C,?_⟩
  filter_upwards [(continuous z hz).eventually b,self_mem_nhdsWithin] with y hy ys
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [inv _ ys,inv _ hz] using hy
end SupportDimension

namespace SupportDimension
open MvPolynomial Cardinal Set
variable {I J F K : Type} [Field F] [Field K] [Algebra F K]

lemma span_tuple (t : J → K) :
    let S := Algebra.adjoin F (range t)
    let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
    Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := by
  intro S v
  constructor
  intro x
  have mem : x ∈ Algebra.adjoin F (range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q,hq⟩ := (Algebra.adjoin_range_eq_range_aeval F t).le x.property
    refine ⟨q, Subtype.ext ?_⟩
    change S.val (aeval v q) = x.val
    rw [comp_aeval_apply]
    exact hq
  exact isAlgebraic_algebraMap (⟨x,mem⟩ : Algebra.adjoin F (range v))

lemma algebraic_tuple [Finite J] (t : J → K) (ht : ¬ AlgebraicIndependent F t)
    (y : I → K) (hy : ∀ i, IsAlgebraic (Algebra.adjoin F (range t)) (y i))
    (u : J → MvPolynomial I F) :
    ¬ AlgebraicIndependent F ((aeval y) ∘ u) := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let B := Subalgebra.algebraicClosure S K
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    (fun a b h => Subtype.ext (congrArg (Subtype.val : B → K) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := span_tuple t
  have inside (p : MvPolynomial I F) : aeval y p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact (B.restrictScalars F).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hy i)
  intro hi
  let w : J → B := fun j => ⟨aeval y (u j), inside (u j)⟩
  have hw : AlgebraicIndependent F w :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) hi
  have bound := hw.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero] at bound
  have indep := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v bound).1
  exact ht (indep.map (f := S.val) Subtype.val_injective.injOn)

lemma algebraic_from_scale (t : J → K) (p : MvPolynomial J F)
    (hp : aeval (0 : J → K) p = 1) (z : K) (h : aeval (fun i => t i / z) p = 0) :
    IsAlgebraic (Algebra.adjoin F (range t)) z := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let w : J → Polynomial S := fun j => Polynomial.C (v j) * Polynomial.X
  let r : Polynomial S := aeval w p
  have eq (u : K) : Polynomial.aeval u r = aeval (fun j => t j * u) p := by
    let φ := (Polynomial.aeval u : Polynomial S →ₐ[S] K).restrictScalars F
    change φ (aeval w p) = _
    rw [comp_aeval_apply]
    have e : (fun j => φ (w j)) = fun j => t j * u := by
      funext j
      change Polynomial.aeval u (Polynomial.C (v j) * Polynomial.X) = _
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [e]
  have hr : r ≠ 0 := by
    intro hz
    have e := eq 0
    rw [hz, map_zero, show (fun j => t j * (0 : K)) = 0 from funext fun _ => mul_zero _, hp] at e
    exact zero_ne_one e
  apply IsAlgebraic.inv_iff.mp
  exact ⟨r,hr, by rw [eq]; simpa only [div_eq_mul_inv] using h⟩

lemma countable_equations [Finite I] (P : I → MvPolynomial J K) :
    ∃ F : Subfield K, Countable F ∧
      ∃ Q : I → MvPolynomial J F, ∀ i, ∀ y : J → K, aeval y (Q i) = aeval y (P i) := by
  classical
  let S : Set K := ⋃ i, ((P i).coeffs : Set K)
  have finite : S.Finite := finite_iUnion fun i => Finset.finite_toSet _
  let F := Subfield.closure S
  have ct : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr finite.countable) le_rfl))
  have lift (i : I) : P i ∈ range (MvPolynomial.map (algebraMap F K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, Subfield.subset_closure (mem_iUnion.mpr ⟨i,hc⟩)⟩,rfl⟩
  choose Q hQ using show ∀ i, ∃ q : MvPolynomial J F,
      MvPolynomial.map (algebraMap F K) q = P i from lift
  refine ⟨F,ct,Q,?_⟩
  intro i y
  rw [← hQ i, aeval_map_algebraMap]
end SupportDimension

namespace SupportDimension
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
section Avoidance
open MvPolynomial
open scoped Pointwise
variable {σ τ : Type}

theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem row_certificate {n k : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ)
      (L : Fin (k+1) × Fin (n+1) → ℂ), eval L p = 1 ∧
      ∀ T : Fin (k+1) × Fin (n+1) → ℂ, eval T p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, T (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (k+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,L,hp,?_⟩
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩
end Avoidance
end SupportDimension

namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n k : ℕ}

lemma column_equations {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (L : Fin (k+1) × Fin (n+1) → ℂ) (P : Fin (n+1) → MvPolynomial (Fin (k+1)) ℂ),
      (∀ b, aeval (0 : Fin (k+1) → ℂ) (P b) = 1) ∧
      ∀ y, y ≠ 0 → projPt y ∈ Y →
      ∀ b, y b ≠ 0 → aeval (fun r => (∑ i, L (r,i) * y i) / y b) (P b) = 0 := by
  obtain ⟨p,L,one,good⟩ := row_certificate hY
  let V (b : Fin (n+1)) (ij : Fin (k+1) × Fin (n+1)) : MvPolynomial (Fin (k+1)) ℂ :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let T (b : Fin (n+1)) (u : Fin (k+1) → ℂ) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P (b) := aeval (V b) p
  have e (b) (u : Fin (k+1) → ℂ) : aeval u (P b) = eval (T b u) p := by
    unfold P
    rw [comp_aeval_apply, aeval_eq_eval]
    have eq : (fun ij => aeval u (V b ij)) = T b u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,T,h,aeval_eq_eval]
    rw [eq]
  refine ⟨L,P,?_,?_⟩
  · intro b
    rw [e, show T b 0 = L by funext ij; simp [T]]
    exact one
  intro y hy hmem b hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz y hy hmem
  apply hr
  simp only [T, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hb, sub_self]
end SupportDimension

namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n k : ℕ}

theorem coordinates_of_small {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ F : Subfield ℂ, Countable F ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y →
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v) := by
  obtain ⟨L,P,one,eq⟩ := column_equations hY
  obtain ⟨F,ct,Q,hQ⟩ := countable_equations P
  have unit (i) : aeval (0 : Fin (k+1) → ℂ) (Q i) = 1 := by rw [hQ,one]
  refine ⟨F,ct,?_⟩
  intro z hz hy b hb
  let y := fun i => z i / z b
  let t := fun r => ∑ i, L (r,i) * y i
  have yb : y b = 1 := div_self hb
  have ny : y ≠ 0 := by
    intro h
    rw [h,Pi.zero_apply] at yb
    exact zero_ne_one yb
  have my : projPt y ∈ Y := by
    have e : y = (z b)⁻¹ • z := by funext i; simp [y,div_eq_mul_inv,mul_comm]
    rwa [e,projPt_smul _ (inv_ne_zero hb)]
  have rel (i) (hi : y i ≠ 0) : aeval (fun j => t j / y i) (Q i) = 0 := by
    rw [hQ]
    exact eq y ny my i hi
  have dep : ¬ AlgebraicIndependent F t := by
    intro ht
    have h := rel b (yb.symm ▸ one_ne_zero)
    rw [yb, show (fun j => t j / 1) = t by funext; simp] at h
    have zero := ht.eq_zero_of_aeval_eq_zero _ h
    have impossible := unit b
    rw [zero, map_zero] at impossible
    exact zero_ne_one impossible
  have alg (i) : IsAlgebraic (Algebra.adjoin F (range t)) (y i) := by
    by_cases zero : y i = 0
    · rw [zero]; exact isAlgebraic_zero
    exact algebraic_from_scale t (Q i) (unit i) _ (rel i zero)
  exact algebraic_tuple t dep y alg
end SupportDimension

namespace SupportDimension
open MvPolynomial
variable {F : Type} [Field F] {K : Type} [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma eval_derivative (x : Fin n → K) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    ∃ L : (Fin n → K) →L[K] K,
      HasStrictFDerivAt (fun y => aeval y p) L x ∧
      L (Pi.single i 1) = aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simp only [aeval_C]
      exact hasStrictFDerivAt_const _ _
    · simp
  | add p q hp hq =>
    obtain ⟨P, dP, eP⟩ := hp
    obtain ⟨Q, dQ, eQ⟩ := hq
    refine ⟨P + Q, ?_, ?_⟩
    · simp only [map_add]
      exact dP.add dQ
    · simp only [_root_.add_apply, eP, eQ, map_add]
  | mul_X p j hp =>
    obtain ⟨P, dP, eP⟩ := hp
    let J : (Fin n → K) →L[K] K := ContinuousLinearMap.proj j
    have dJ : HasStrictFDerivAt (fun y : Fin n → K => y j) J x := J.hasStrictFDerivAt
    refine ⟨aeval x p • J + x j • P, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact dP.mul dJ
    · rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, eP, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : j = i
      · subst j
        simp [J, mul_comm, add_comm]
      · simp [J, h, Pi.single_eq_of_ne, mul_comm]
end SupportDimension

namespace SupportDimension
open MvPolynomial
variable {F K : Type} [Field F] [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma replace_bijective (i : Fin (n+1)) (x : Fin (n+1) → K)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → K) →L[K] ((Fin n → K) × K),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p)) L x ∧ Function.Bijective L := by
  obtain ⟨P, dP, eP⟩ := eval_derivative x i p
  let D : (Fin (n+1) → K) →L[K] (Fin n → K) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))
  let T := (D.prod P).toLinearMap
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro u hu
    have h₁ : D u = 0 := congrArg Prod.fst hu
    have h₂ : P u = 0 := congrArg Prod.snd hu
    have he : u = u i • (Pi.single i 1 : Fin (n+1) → K) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun h₁ a
    have hui : u i = 0 := by
      have hzero : P (u i • (Pi.single i 1 : Fin (n+1) → K)) = 0 :=
        (congrArg P he.symm).trans h₂
      rw [map_smul, eP, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hi
    exact he.trans (by rw [hui, zero_smul])
  have eqdim : Module.finrank K (Fin (n+1) → K) =
      Module.finrank K ((Fin n → K) × K) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim (f := T)).mp inj
  exact ⟨D.prod P,D.hasStrictFDerivAt.prodMk dP,inj,sur⟩
end SupportDimension

section
open MvPolynomial

namespace SupportDimension
variable {F : Type} [Field F] [CharZero F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
omit [CharZero F] in
lemma partial_lower {p : MvPolynomial (Fin n) F} {i : Fin n}
    (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _
    (MvPolynomial.support_nonempty.mpr hp) (fun u => u.sum fun _ a => a)
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have h := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  change (pderiv i p).support.sup (fun u => u.sum fun _ a => a) < _
  rw [he]
  exact h

lemma nonzero_partial (x : Fin n → K) (p : MvPolynomial (Fin n) F)
    (hp : p ≠ 0) (hz : aeval x p = 0) :
    ∃ i, pderiv i p ≠ 0 := by
  classical
  have h : ∃ m ∈ p.support, m ≠ 0 := by
    by_contra h
    have hmono : p = C (coeff 0 p) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton
        (fun m hm => Classical.byContradiction fun hn => h ⟨m, hm, hn⟩)
    rw [hmono, aeval_C] at hz
    have hz' := (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hz
    exact hp (hmono.trans (by rw [hz', map_zero]))
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let u := m - Finsupp.single i 1
  have hu : u + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi'
  have hnat : (u i : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hnz : coeff u (pderiv i p) ≠ 0 := by
    rw [coeff_pderiv, hu]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hnat
  exact ⟨i, fun he => hnz (by rw [he, coeff_zero])⟩

lemma regular_relation (x : Fin n → K) (hx : ¬ AlgebraicIndependent F x) :
    ∃ p : MvPolynomial (Fin n) F, ∃ i : Fin n,
      aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ p : MvPolynomial (Fin n) F,
      p.totalDegree = d ∧ p ≠ 0 ∧ aeval x p = 0 := by
    by_contra h
    apply hx
    rw [algebraicIndependent_iff]
    intro p hp
    exact Classical.byContradiction fun hne => h ⟨_, p, rfl, hne, hp⟩
  obtain ⟨p, hd, hp, hz⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := nonzero_partial x p hp hz
  refine ⟨p, i, hz, fun he => ?_⟩
  have lower := partial_lower hi
  rw [hd] at lower
  exact Nat.find_min hex lower ⟨_, rfl, hi, he⟩
end SupportDimension
end

section
open Set MvPolynomial Filter
open scoped Topology NNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma local_lipschitz_cover {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    ∀ x ∈ s, ∃ (K : ℝ≥0) (g : V → U) (v : Set V), v ⊆ t ∧
      LipschitzOnWith K g v ∧ g '' v ∈ 𝓝[s] x := by
  intro x hx
  obtain ⟨L, hL⟩ := regular x hx
  let g := hL.localInverse f L x
  obtain ⟨K, v, hv, hvL⟩ := hL.to_localInverse.exists_lipschitzOnWith
  have hvf : ∀ᶠ y in 𝓝 x, f y ∈ v := hL.continuousAt.preimage_mem_nhds hv
  have hm : g '' (v ∩ t) ∈ 𝓝[s] x := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{y | f y ∈ v ∧ g (f y) = y}, hvf.and hL.eventually_left_inverse, ?_⟩
    rintro y ⟨⟨hy, e⟩, hys⟩
    exact ⟨f y, ⟨hy, maps hys⟩, e⟩
  exact ⟨K,g,v ∩ t,inter_subset_right,hvL.mono inter_subset_left,hm⟩

lemma replace_regular (i : Fin (n+1)) (x : Fin (n+1) → ℂ)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p))
        (L : (Fin (n+1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) x := by
  obtain ⟨L,hL,bij⟩ := replace_bijective i x p hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquivOfContinuous L.continuous,hL⟩
end SupportDimension
end

section
open Set MvPolynomial Filter
open scoped Topology ENNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma dim_le_of_regular {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    [SecondCountableTopology U] (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    dimH s ≤ dimH t := by
  by_contra! h
  obtain ⟨x, hx, hd⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨_, _, _, sub, lip, mem⟩ := local_lipschitz_cover s t f maps regular x hx
  exact (hd _ mem).not_ge (lip.dimH_image_le.trans (dimH_mono sub))

lemma dim_regular_piece (s : Set (Fin (n+1) → ℂ)) (i : Fin (n+1))
    (p : MvPolynomial (Fin (n+1)) F) :
    dimH {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0} ≤
      dimH ((fun x : Fin (n+1) → ℂ => x ∘ i.succAbove) '' s) := by
  refine le_trans ?_ ((LipschitzWith.prodMk_right (0 : ℂ)).dimH_image_le _)
  apply dim_le_of_regular _ _ (fun y => (y ∘ i.succAbove, aeval y p))
  · rintro y ⟨hy, he, _⟩
    exact ⟨y ∘ i.succAbove, ⟨y, hy, rfl⟩, by simp [he]⟩
  · rintro y ⟨_, _, hn⟩
    exact replace_regular i y p hn

lemma affine_bound (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Countable F] (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (s : Set (Fin n → ℂ))
    (h : ∀ x ∈ s, ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (x ∘ e)) :
    dimH s ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero =>
    rw [dimH_subsingleton (show s.Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _)]
    exact bot_le
  | succ n ih =>
    by_cases hnk : n + 1 ≤ k
    · apply le_trans (dimH_mono (subset_univ s))
      rw [Real.dimH_univ_eq_finrank, finrank_real_of_complex, Module.finrank_pi,
        Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hnk)
    have hk : k + 1 ≤ n + 1 := lt_of_not_ge hnk
    let := polys (n+1)
    let U (p : MvPolynomial (Fin (n+1)) F) (i : Fin (n+1)) :=
      {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0}
    have cover : s ⊆ ⋃ p, ⋃ i, U p i := by
      intro x hx
      have dep : ¬ AlgebraicIndependent F x :=
        fun hxi => h x hx (Fin.castLE hk) (hxi.comp _ (Fin.castLE_injective hk))
      obtain ⟨p, i, hp⟩ := regular_relation x dep
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨i, hx, hp⟩⟩
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro p
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    refine (dim_regular_piece s i p).trans (ih _ ?_)
    rintro _ ⟨x, hx, rfl⟩ e
    exact h x hx (i.succAbove ∘ e)
end SupportDimension
end

section
open Set MvPolynomial
open scoped Topology ENNReal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2

namespace SupportDimension

lemma proj_smooth {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))

lemma projective_bound (F : Subfield ℂ) [Countable F]
    (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (S : Set (HSpace n))
    (h : ∀ x ∈ S, ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = x ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)) :
    dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  let s := {y : Fin (n+1) → ℂ | y ≠ 0 ∧
    ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)}
  have hsub : S ⊆ projPt '' s := by
    intro x hx
    obtain ⟨y, hy, he, hdep⟩ := h x hx
    exact ⟨y, ⟨hy, hdep⟩, he⟩
  refine (dimH_mono hsub).trans (le_trans ?_ (affine_bound F polys k (n+1)
    s (fun _ hy => hy.2)))
  apply dimH_image_le_of_locally_lipschitzOn
  intro y hy
  obtain ⟨K, V, hV, lip⟩ := (proj_smooth hy.1).exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, lip⟩

lemma normalized_lift {n k : ℕ} {F : Subfield ℂ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0)
    (h : ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)) :
    ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = projPt z ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e) := by
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  let y := fun i => z i / z b
  have hy : y = (z b)⁻¹ • z := by
    funext i
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · rw [hy, projPt_smul z (inv_ne_zero hb)]
  · intro e he
    apply h b hb (fun j => X (e j))
    simpa only [Function.comp_def, aeval_X, y] using he
end SupportDimension
end

namespace SupportDimension
open Set Filter MvPolynomial
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma line_identity {U : Set E} {f : E → ℂ} {x : E}
    (op : IsOpen U) (cv : Convex ℝ U) (hd : DifferentiableOn ℂ f U)
    (hx : x ∈ U) (hz : f =ᶠ[𝓝 x] 0) :
    EqOn f 0 U := by
  intro y hy
  let path (t : ℂ) := (1-t) • x + t • y
  have der : Differentiable ℂ path :=
    ((differentiable_const _).sub differentiable_id).smul_const x |>.add
      (differentiable_id.smul_const y)
  have op' : IsOpen (path ⁻¹' U) := op.preimage der.continuous
  have ds : DifferentiableOn ℂ (f ∘ path) (path ⁻¹' U) :=
    hd.comp der.differentiableOn (fun _ h => h)
  have sub : segment ℝ (0 : ℂ) 1 ⊆ path ⁻¹' U := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have e : (1 : ℂ) - b • (1 : ℂ) = a • (1 : ℂ) := by
      rw [sub_eq_iff_eq_add,← add_smul,hab,one_smul]
    simp only [Set.mem_preimage,path,smul_zero,zero_add,e,smul_assoc,one_smul]
    exact cv hx hy ha hb hab
  have ha := (ds.analyticOnNhd op').mono sub
  have start : Tendsto path (𝓝 0) (𝓝 x) := by
    simpa [path] using (der.continuous.tendsto (0 : ℂ))
  have hz' : (f ∘ path) =ᶠ[𝓝 (0 : ℂ)] 0 := hz.comp_tendsto start
  have eq := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_segment (0 : ℂ) 1).isPreconnected (left_mem_segment ℝ _ _) hz'
  simpa [path] using eq (right_mem_segment ℝ (0 : ℂ) 1)

lemma differentiable_eval {I : Type} [Fintype I] {U : Set E} {g : E → I → ℂ}
    (hg : DifferentiableOn ℂ g U) (p : MvPolynomial I ℂ) :
    DifferentiableOn ℂ (fun u => eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact differentiableOn_const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (differentiableOn_pi.mp hg i)
end SupportDimension

namespace SupportDimension
open Set
variable {E : Type} [TopologicalSpace E]

theorem propagate (S : Set E) (conn : IsPreconnected S) (P : E → Prop)
    (seed : ∃ U, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∀ x ∈ S ∩ U, P x)
    (step : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ U, IsOpen U → (S ∩ (V ∩ U)).Nonempty →
        (∀ z ∈ S ∩ U, P z) → ∀ z ∈ S ∩ V, P z) :
    ∀ x ∈ S, P x := by
  let A := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, P z}
  let B := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, z ∉ A}
  have oa : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have ob : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have cover : S ⊆ A ∪ B := by
    intro x hx
    by_cases a : x ∈ A
    · exact .inl a
    obtain ⟨V,ov,vx,reach⟩ := step x hx
    refine .inr ⟨V,ov,vx,?_⟩
    rintro z ⟨sz,vz⟩ ⟨U,ou,uz,p⟩
    exact a ⟨V,ov,vx,reach U ou ⟨z,sz,vz,uz⟩ p⟩
  obtain ⟨U,ou,⟨y,sy,uy⟩,hy⟩ := seed
  have sa : (S ∩ A).Nonempty := ⟨y,sy,U,ou,uy,hy⟩
  intro x hx
  rcases cover hx with ⟨V,_,vx,p⟩|b
  · exact p x ⟨hx,vx⟩
  obtain ⟨z,sz,az,V,_,vz,p⟩ := conn A B oa ob cover sa ⟨x,hx,b⟩
  exact (p z ⟨sz,vz⟩ az).elim
end SupportDimension

namespace SupportDimension
open Set
variable {E H : Type} [TopologicalSpace E] [TopologicalSpace H]

lemma relative_open_image {S V : Set H} {U B : Set E}
    {f : E → H} {h : H → E} (op : IsOpen V) (ran : f '' U = S ∩ V)
    (cont : ContinuousOn h (S ∩ V)) (ret : ∀ u ∈ U, h (f u) = u)
    (ob : IsOpen B) (sub : B ⊆ U) :
    ∃ W, IsOpen W ∧ f '' B = S ∩ W := by
  obtain ⟨T,ot,eq⟩ := continuousOn_iff'.mp cont B ob
  refine ⟨V ∩ T,op.inter ot,?_⟩
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have mem : f u ∈ S ∩ V := ran ▸ Set.mem_image_of_mem f (sub hu)
    have pre : f u ∈ h ⁻¹' B := by rw [Set.mem_preimage,ret u (sub hu)]; exact hu
    have hT : f u ∈ T ∩ (S ∩ V) := eq ▸ (show f u ∈ h ⁻¹' B ∩ (S ∩ V) from ⟨pre,mem⟩)
    exact ⟨mem.1,mem.2,hT.1⟩
  · rintro ⟨sx,vx,tx⟩
    have mem : x ∈ S ∩ V := ⟨sx,vx⟩
    have pre : x ∈ h ⁻¹' B ∩ (S ∩ V) := by rw [eq]; exact ⟨tx,mem⟩
    obtain ⟨u,hu,rfl⟩ := (show x ∈ f '' U from ran.symm ▸ mem)
    refine ⟨u,?_,rfl⟩
    rw [← ret u hu]
    exact pre.1
end SupportDimension

namespace SupportDimension
open MvPolynomial
variable {K J : Type} [Field K]

def radial : MvPolynomial J K →+* Polynomial (MvPolynomial J K) :=
  eval₂Hom (Polynomial.C.comp C) (fun j => Polynomial.C (X j) * Polynomial.X)

lemma radial_zero (p : MvPolynomial J K) :
    (radial p).coeff 0 = C (eval (0 : J → K) p) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,eval_X]
    simp [radial]

lemma radial_eval (p : MvPolynomial J K) (t : J → K) (x : K) :
    Polynomial.eval₂ (eval t) x (radial p) = eval (fun j => t j * x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    simp [radial,Polynomial.eval₂_mul]

def reciprocal (p : MvPolynomial J K) : Polynomial (MvPolynomial J K) :=
  Polynomial.X * (radial p).reverse

theorem reciprocal_monic (p : MvPolynomial J K) (h : eval (0 : J → K) p = 1) :
    (reciprocal p).Monic := by
  have hc : (radial p).coeff 0 = 1 := by rw [radial_zero,h,map_one]
  apply Polynomial.monic_X.mul
  rw [Polynomial.Monic,Polynomial.reverse_leadingCoeff,
    Polynomial.trailingCoeff_eq_coeff_zero (by rw [hc]; exact one_ne_zero),hc]

theorem reciprocal_root (p : MvPolynomial J K) (t : J → K) (y : K)
    (root : y ≠ 0 → eval (fun j => t j / y) p = 0) :
    Polynomial.eval₂ (eval t) y (reciprocal p) = 0 := by
  rw [reciprocal,Polynomial.eval₂_mul,Polynomial.eval₂_X]
  by_cases hy : y = 0
  · rw [hy,zero_mul]
  have : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have he := (Polynomial.eval₂_reverse_eq_zero_iff (eval t) y⁻¹ (radial p)).mpr
    (by rw [radial_eval]; simpa only [div_eq_mul_inv] using root hy)
  rw [invOf_eq_inv,inv_inv] at he
  rw [he,mul_zero]
end SupportDimension

namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

def rowValues (g : J → MvPolynomial I K) (x : I → K) (j : J) := eval x (g j)

end SupportDimension

namespace SupportDimension.Facts
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
variable {I J F : Type} [Field F] [Algebra F ℂ]

end SupportDimension.Facts

namespace SupportDimension
open MvPolynomial
variable {K I L M : Type} [Field K]

def RowOpens [Fintype M] (J : Type) (G : Set (M → K)) : Prop :=
  ∀ R : J × M → K, (∀ z ∈ G, ∃ j, (∑ i, R (j,i) * z i) ≠ 0) →
    ∃ p : MvPolynomial (J × M) K, eval R p = 1 ∧
      ∀ T : J × M → K, eval T p ≠ 0 → ∀ z ∈ G, ∃ j, (∑ i, T (j,i) * z i) ≠ 0

end SupportDimension

namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
variable {L : Type} {m n k : ℕ}

def coneOf (G : Set (HSpace m)) : Set (Fin (m+1) → ℂ) :=
  {z | z ≠ 0 ∧ projPt z ∈ G}

lemma cone_row_opens {G : Set (HSpace m)} (alg : ProjAlg m G) (J : Type) :
    RowOpens J (coneOf G) := by
  obtain ⟨A,hom,eq⟩ := alg
  intro R hr
  obtain ⟨p,hp,hgood⟩ := cone_certificate A hom R
    (fun z hz hs => hr z ⟨hz,(eq _).mpr ⟨z,hz,rfl,hs⟩⟩)
  refine ⟨p,hp,?_⟩
  intro T hT z hz
  obtain ⟨w,hw,hwe,hA⟩ := (eq _).mp hz.2
  obtain ⟨i,hi⟩ := hgood T hT w hw hA
  exact ⟨i,fun h => hi (dot_eq_zero_of_projPt_eq hw hwe.symm (fun j => T (i,j)) h)⟩

lemma intersection_alg {Y Z : Set (HSpace n)} (hY : ProjAlg n Y) (hZ : ProjAlg n Z) :
    ProjAlg n (Y ∩ Z) := by
  obtain ⟨A,hA,eA⟩ := hY
  obtain ⟨B,hB,eB⟩ := hZ
  refine ⟨A ∪ B,fun p h => h.elim (hA p) (hB p),?_⟩
  intro x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨z,hz,ez,hzA⟩ := (eA x).mp a
    obtain ⟨w,hw,ew,hwB⟩ := (eB x).mp b
    obtain ⟨c,_,eq⟩ := exists_smul_of_projPt_eq hz hw (ez.trans ew.symm)
    refine ⟨z,hz,ez,?_⟩
    intro p hp
    rcases hp with hp|hp
    · exact hzA p hp
    obtain ⟨d,hd⟩ := hB p hp
    rw [eq,eval_smul hd,hwB p hp,mul_zero]
  rintro ⟨z,hz,ez,van⟩
  exact ⟨(eA x).mpr ⟨z,hz,ez,fun p hp => van p (.inl hp)⟩,
    (eB x).mpr ⟨z,hz,ez,fun p hp => van p (.inr hp)⟩⟩
end SupportDimension

namespace SupportDimension
variable {K I : Type} [Field K] [Fintype I]

def rows {J : Type} (L : J → I → K) (x : I → K) (j : J) := ∑ i, L j i * x i

theorem avoid_direction {r : ℕ} (S : Set (I → K))
    (stable : ∀ x ∈ S, ∀ t : K, t ≠ 0 → t • x ∈ S)
    (L : Fin (r+1) → I → K) (avoid : ∀ x ∈ S, ∃ j, rows L x j ≠ 0)
    (a : Fin (r+1) → K) (ha : a 0 ≠ 0) (miss : ∀ x ∈ S, rows L x ≠ a) :
    ∃ M : Fin r → I → K, ∀ x ∈ S, ∃ j, rows M x j ≠ 0 := by
  let M : Fin r → I → K := fun j i => L j.succ i - (a j.succ / a 0) * L 0 i
  refine ⟨M,?_⟩
  intro x hx
  by_contra bad
  let c := rows L x 0 / a 0
  have eq (j : Fin (r+1)) : rows L x j = c * a j := by
    cases j using Fin.cases with
    | zero => exact (div_mul_cancel₀ _ ha).symm
    | succ i =>
      have h : rows M x i = 0 := not_ne_iff.mp (fun ne => bad ⟨i,ne⟩)
      have em : rows L x i.succ - (a i.succ / a 0) * rows L x 0 = 0 := by
        simpa only [rows,M,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using h
      rw [sub_eq_zero.mp em]
      unfold c
      ring
  have hc : c ≠ 0 := by
    intro zero
    obtain ⟨j,hj⟩ := avoid x hx
    exact hj (by rw [eq,zero,zero_mul])
  apply miss (c⁻¹ • x) (stable x hx _ (inv_ne_zero hc))
  funext j
  have e : rows L (c⁻¹ • x) j = c⁻¹ * rows L x j := by
    unfold rows
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [e,eq,inv_mul_cancel_left₀ hc]
end SupportDimension

namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
variable {m r : ℕ} {S D : Set (HSpace m)}

lemma direction_ne (R : MvPolynomial (Fin (r+1)) ℂ) (h : R ≠ 0) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ eval a R ≠ 0 := by
  by_contra bad
  have ne : X 0 * R ≠ 0 := mul_ne_zero (X_ne_zero _) h
  apply ne
  apply MvPolynomial.funext
  intro a
  rw [map_mul,eval_X,map_zero]
  by_cases az : a 0 = 0
  · rw [az,zero_mul]
  have v : eval a R = 0 := not_ne_iff.mp (fun hv => bad ⟨a,az,hv⟩)
  rw [v,mul_zero]

def linearRow {I : Type} [Fintype I] (r : I → ℂ) : MvPolynomial I ℂ :=
  ∑ i, C (r i) * X i

lemma eval_linearRow {I : Type} [Fintype I] (r z : I → ℂ) :
    eval z (linearRow r) = ∑ i, r i * z i := by
  simp only [linearRow,map_sum,map_mul,eval_X,eval_C]

end SupportDimension

namespace SupportDimension
open Set Filter MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
open scoped Topology
variable {m d k : ℕ} {S D : Set (HSpace m)}

def everyLift (q : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z q = 0

lemma lift_continuous {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)} (h : HolLiftInto S U g) :
    ContinuousOn (fun u => projPt (g u)) U := by
  have c := h.2.1.continuousOn
  rw [continuousOn_pi]
  intro ij
  have ci (i : Fin (m+1)) : ContinuousOn (fun u => g u i) U :=
    (continuous_apply i).comp_continuousOn c
  refine ((ci ij.1).mul (ci ij.2).star).div ?_ (fun u hu => normSum_ne_zero' (h.2.2 u hu).1)
  exact continuousOn_finsetSum _ (fun i _ => (ci i).mul (ci i).star)

lemma lift_propagate (sm : SmoothProj m d S) (q : MvPolynomial (Fin (m+1)) ℂ)
    (seed : ∃ W, IsOpen W ∧ (S ∩ W).Nonempty ∧ ∀ x ∈ S ∩ W, everyLift q x) :
    ∀ z ∈ coneOf S, eval z q = 0 := by
  have step (x) (sx : x ∈ S) :
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ W, IsOpen W → (S ∩ (V ∩ W)).Nonempty →
        (∀ z ∈ S ∩ W, everyLift q z) → ∀ z ∈ S ∩ V, everyLift q z := by
    obtain ⟨U,V,g,h,hg,ov,vx,ran,hc,ret,_⟩ := sm.2.2 x sx
    obtain ⟨u,hu,eu⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [ran]; exact ⟨sx,vx⟩)
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hg.1 u hu
    let B := Metric.ball u r
    have op : IsOpen B := Metric.isOpen_ball
    obtain ⟨V',op',img⟩ := relative_open_image ov ran hc ret op sub
    have hx : x ∈ S ∩ V' := by rw [← img]; exact ⟨u,Metric.mem_ball_self hr,eu⟩
    refine ⟨V',op',hx.2,?_⟩
    rintro W ow ⟨y,sy,vy,wy⟩ van t ht z hz ez
    obtain ⟨v,hv,ev⟩ := (show y ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ⟨sy,vy⟩)
    obtain ⟨w,hw,ew⟩ := (show t ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ht)
    obtain ⟨a,ha,rep⟩ := exists_smul_of_projPt_eq hz (hg.2.2 w (sub hw)).1 (ez.trans ew.symm)
    let f (t : HChartSpace d) := eval (a • g t) q
    have df : DifferentiableOn ℂ f B :=
      differentiable_eval ((differentiableOn_const a).smul (hg.2.1.mono sub)) q
    have nh : B ∩ (fun t => projPt (g t)) ⁻¹' W ∈ 𝓝 v :=
      ((lift_continuous hg |>.mono sub).isOpen_inter_preimage op ow).mem_nhds
        ⟨hv,(congrArg (fun t => t ∈ W) ev).mpr wy⟩
    have locally : f =ᶠ[𝓝 v] 0 := by
      filter_upwards [nh] with t ht
      obtain ⟨nt,st⟩ := hg.2.2 t (sub ht.1)
      exact van _ ⟨st,ht.2⟩ (a • g t) (smul_ne_zero ha nt) (projPt_smul _ ha)
    rw [rep]
    exact line_identity op (convex_ball _ _) df hv locally hw
  intro z hz
  exact propagate S sm.2.1.isPreconnected (everyLift q) seed step _ hz.2 z hz.1 rfl
end SupportDimension

namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {m d k : ℕ} {S D C : Set (HSpace m)}

lemma small_union (hc : SmallSupport m k C) (hd : SmallSupport m k D) :
    SmallSupport m k (C ∪ D) := by
  obtain ⟨p,L,hL,cp⟩ := row_certificate hc
  obtain ⟨q,M,hM,dq⟩ := row_certificate hd
  have hp : p ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hL; exact hL)
  have hq : q ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hM; exact hM)
  have ex : ∃ R, eval R (p*q) ≠ 0 := by
    by_contra hn
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro R
    rw [map_zero]
    exact not_ne_iff.mp (fun h => hn ⟨R,h⟩)
  obtain ⟨R,hr⟩ := ex
  rw [map_mul] at hr
  refine ⟨projAlg_union hc.1 hd.1,fun j i => R (j,i),?_⟩
  rintro z hz (c | d)
  · exact cp R (left_ne_zero_of_mul hr) z hz c
  · exact dq R (right_ne_zero_of_mul hr) z hz d
end SupportDimension

namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped ENNReal
variable {m d k : ℕ} {C : Set (HSpace m)}

lemma poly_count (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

theorem dim_of_small (small : SmallSupport m k C) : dimH C ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  obtain ⟨F,ct,dep⟩ := coordinates_of_small small
  have : Countable F := ct
  refine projective_bound F (fun r => poly_count (Fin r) F) k m C ?_
  intro x hx
  obtain ⟨_,_,test⟩ := small.1
  obtain ⟨z,hz,rfl,_⟩ := (test x).mp hx
  exact normalized_lift hz (dep z hz hx)

end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology ENNReal

lemma diff_dim_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (h : DifferentiableOn ℝ f s) :
    dimH (f '' s) ≤ dimH s := by
  apply pointwise_dim
  intro x hx
  obtain ⟨C,b⟩ := (h x hx).isBigO_sub.bound
  refine ⟨C,?_⟩
  filter_upwards [b] with y hy
  simpa only [dist_eq_norm] using hy
variable {n r k : ℕ} {Y : Set (HSpace n)}

def onColumn (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (x : HSpace n) (j : Fin (r+1)) : ℂ := rows L (fun l => x (l,i)) j

lemma column_formula (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (z : Fin (n+1) → ℂ) (j : Fin (r+1)) :
    onColumn L i (projPt z) j =
      rows L z j * (star (z i) / (∑ l, z l * star (z l))) := by
  simp only [onColumn,projPt,rows,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

lemma miss_ratio (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞))
    (L : Fin (r+1) → Fin (n+1) → ℂ) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ ∀ z ∈ coneOf Y, rows L z ≠ a := by
  let U (i : Fin (n+1)) := {x ∈ Y | onColumn L i x 0 ≠ 0}
  let f (i : Fin (n+1)) (x : HSpace n) (j : Fin r) :=
    onColumn L i x j.succ / onColumn L i x 0
  have ub (i : Fin (n+1)) : dimH (f i '' U i) ≤ dimH Y := by
    refine le_trans (diff_dim_le ?_) (dimH_mono (show U i ⊆ Y from fun _ h => h.1))
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro j
    have diff (b : Fin (r+1)) :
        DifferentiableAt ℝ (fun u => onColumn L i u b) x := by
      unfold onColumn rows
      apply DifferentiableAt.fun_sum
      intro l _
      fun_prop
    change DifferentiableAt ℝ (fun u => onColumn L i u j.succ / onColumn L i u 0) x
    simp only [div_eq_mul_inv]
    exact (diff j.succ).fun_mul ((diff 0).inv hx.2)
  obtain ⟨b,hb⟩ : ∃ b, b ∉ ⋃ i, f i '' U i := by
    by_contra! bad
    have le := dimH_mono (show (univ : Set (Fin r → ℂ)) ⊆ ⋃ i, f i '' U i from
      fun x _ => bad x)
    rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,
      Fintype.card_fin,dimH_iUnion] at le
    exact hY.not_ge (le.trans (iSup_le ub))
  refine ⟨Fin.cons 1 b,by simp,?_⟩
  intro z hz eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
  have den : onColumn L i (projPt z) 0 ≠ 0 := by
    rw [column_formula,eq,Fin.cons_zero,one_mul]
    exact div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' hz.1)
  apply hb
  refine mem_iUnion.mpr ⟨i,projPt z,⟨hz.2,den⟩,?_⟩
  funext j
  apply (div_eq_iff den).mpr
  rw [column_formula,column_formula,eq,Fin.cons_zero,Fin.cons_succ,one_mul]

theorem avoid_of_dim (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞)) :
    ∃ L : Fin r → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0 := by
  have stable (z) (hz : z ∈ coneOf Y) (a : ℂ) (ha : a ≠ 0) : a • z ∈ coneOf Y :=
    ⟨smul_ne_zero ha hz.1,by rw [projPt_smul z ha]; exact hz.2⟩
  let Good (m : ℕ) := ∃ L : Fin m → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0
  have start : Good (r+(n+1)) := by
    let A : Fin (r+(n+1)) → Fin (n+1) → ℂ := fun j i => if i.val = j.val then 1 else 0
    refine ⟨A,?_⟩
    intro z hz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz.1
    let b : Fin (r+(n+1)) := Fin.castLE (Nat.le_add_left _ _) j
    have e : rows A z b = z j := by
      unfold rows
      rw [Finset.sum_eq_single j]
      · simp [A,b]
      · intro i _ ne
        have h : i.val ≠ j.val := fun hi => ne (Fin.ext hi)
        simp [A,b,h]
      · simp
    exact ⟨b,by rw [e]; exact hj⟩
  have shrink (s : ℕ) : Good (r+s) → Good r := by
    induction s with
    | zero => exact fun h => h
    | succ s ih =>
      rintro ⟨L,avoid⟩
      have lt : dimH Y < ((2*(r+s) : ℕ) : ℝ≥0∞) :=
        hY.trans_le (Nat.cast_le.mpr (by omega))
      obtain ⟨a,ha,miss⟩ := miss_ratio lt L
      exact ih (avoid_direction _ stable L avoid a ha miss)
  exact shrink _ start

theorem small_of_dim_lt (alg : ProjAlg n Y) (hY : dimH Y < ((2*(k+1) : ℕ) : ℝ≥0∞)) :
    SmallSupport n k Y := by
  obtain ⟨L,avoid⟩ := avoid_of_dim hY
  exact ⟨alg,L,fun z hz hy => avoid z ⟨hz,hy⟩⟩

theorem small_iff_dim (alg : ProjAlg n Y) :
    SmallSupport n k Y ↔ dimH Y ≤ ((2*k : ℕ) : ℝ≥0∞) :=
  ⟨dim_of_small,fun h => small_of_dim_lt alg (h.trans_lt (Nat.cast_lt.mpr (by omega)))⟩
end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology ENNReal
variable {m n k d l : ℕ} {Y : Set (HSpace n)} {C D : Set (HSpace m)}

theorem lift_c1 {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)}
    (lift : HolLiftInto C U g) {u} (hu : u ∈ U) :
    ContDiffAt ℝ 1 (fun v => projPt (g v)) u :=
  (proj_smooth (lift.2.2 u hu).1).comp u
    ((complex_c1 lift.1 lift.2.1 hu).restrict_scalars ℝ)

variable {b : ℝ≥0∞}
end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

structure LiftChart (C : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  h : HSpace n → HChartSpace d
  lift : HolLiftInto C U g
  op : IsOpen V
  image : (fun u => projPt (g u)) '' U = C ∩ V
  cont : ContinuousOn h (C ∩ V)
  ret : ∀ u ∈ U, h (projPt (g u)) = u
  inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

def HasCharts (C : Set (HSpace n)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∃ A : LiftChart C d, x ∈ A.V

theorem smooth_charts (sm : SmoothProj n d C) : HasCharts C d := by
  intro x hx
  obtain ⟨U,V,g,h,lift,op,vx,img,cont,ret,inj⟩ := sm.2.2 x hx
  exact ⟨⟨U,V,g,h,lift,op,img,cont,ret,inj⟩,vx⟩

theorem LiftChart.coordinate (A : LiftChart C d) {x} (hx : x ∈ C ∩ A.V) :
    A.h x ∈ A.U ∧ projPt (A.g (A.h x)) = x := by
  obtain ⟨u,hu,rfl⟩ := (show x ∈ (fun u => projPt (A.g u)) '' A.U by rw [A.image]; exact hx)
  rw [A.ret _ hu]
  exact ⟨hu,rfl⟩

theorem HasCharts.dim_upper (atlas : HasCharts C d) :
    dimH C ≤ ((2*d : ℕ) : ENNReal) := by
  by_contra! lt
  obtain ⟨x,hx,large⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH lt
  obtain ⟨A,mem⟩ := atlas _ hx
  have high := large (C ∩ A.V)
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (A.op.mem_nhds mem)))
  rw [← A.image] at high
  have bound : DifferentiableOn ℝ (fun u => projPt (A.g u)) A.U :=
    fun _ hu => ((lift_c1 A.lift hu).differentiableAt one_ne_zero).differentiableWithinAt
  apply high.not_ge
  refine (diff_dim_le bound).trans ((dimH_mono (subset_univ A.U)).trans ?_)
  rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin]

theorem HasCharts.small (atlas : HasCharts C d) (alg : ProjAlg n C) :
    SmallSupport n d C :=
  (small_iff_dim alg).mpr atlas.dim_upper

theorem HasCharts.dim_lower (atlas : HasCharts C d) (ne : C.Nonempty) :
    ((2*d : ℕ) : ENNReal) ≤ dimH C := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨A,mem⟩ := atlas _ hx
  have diff (u) (hu : u ∈ A.U) := (lift_c1 A.lift hu).differentiableAt one_ne_zero
  have le := (chart_dim_le _ A.h A.image A.cont A.ret diff A.inj).trans (dimH_mono inter_subset_left)
  rw [Real.dimH_of_mem_nhds (A.lift.1.mem_nhds (A.coordinate ⟨hx,mem⟩).1),
    finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin] at le
  exact le
end SupportDimension

namespace SmallHodge
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n : ℕ}

abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ

end SmallHodge

namespace SmallNerve
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
section

private lemma sum_mul_star_eq_sum_norm_sq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

private lemma sum_norm_sq_pos_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos : 0 < ‖z j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀))

private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [sum_mul_star_eq_sum_norm_sq]
  exact_mod_cast (sum_norm_sq_pos_of_ne_zero hz).ne'

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

private lemma continuousOn_projPt (n : ℕ) :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  refine continuousOn_pi.mpr fun ij => ?_
  refine ContinuousOn.div
    (((continuous_apply ij.1).continuousOn).mul
      (continuous_star.comp (continuous_apply ij.2)).continuousOn)
    (continuousOn_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).continuousOn).mul
        (continuous_star.comp (continuous_apply j)).continuousOn)
    (fun z hz => sum_mul_star_ne_zero hz)

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := {z | ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1}
  let SX : Set (Fin (n + 1) → ℂ) := S ∩ {z | ∀ f ∈ eqs, MvPolynomial.eval z f = 0}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).norm.pow 2)) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℂ)]
    refine ⟨1, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hle : ‖z j‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have h1 : ∑ i : Fin (n + 1), ‖z i‖ ^ 2 = 1 := hz
      linarith
    nlinarith [norm_nonneg (z j)]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hSX_closed : IsClosed {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} := by
    have heq : {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} =
        ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0} := by
      ext z; simp
    rw [heq]
    refine isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have hSX_comp : IsCompact SX := hS_comp.inter_right hSX_closed
  have hSX_ne0 : SX ⊆ {z : Fin (n + 1) → ℂ | z ≠ 0} := by
    intro z hz h0
    have h1 : ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1 := hz.1
    rw [h0] at h1
    simp at h1
  have himg : projPt '' SX = X := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem _).mpr ⟨z, hSX_ne0 hz, rfl, hz.2⟩
    · intro hx
      obtain ⟨z, hz0, rfl, hzeq⟩ := (hmem x).mp hx
      have hpos : 0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hz0
      let r : ℝ := Real.sqrt (∑ j : Fin (n + 1), ‖z j‖ ^ 2)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
      let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
      have hc0 : c ≠ 0 := by dsimp only [c]; exact_mod_cast (inv_pos.mpr hrpos).ne'
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc0 z⟩
      · change ∑ j : Fin (n + 1), ‖c * z j‖ ^ 2 = 1
        have hsq : ∀ j, ‖c * z j‖ ^ 2 = r⁻¹ ^ 2 * ‖z j‖ ^ 2 := fun j => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hrpos).le]
        simp_rw [hsq, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := Real.sq_sqrt hpos.le
        rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hrpos.ne')]
      · intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        have hsc : MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdeg : ∑ i : Fin (n + 1), d i = e := by
            have := he (MvPolynomial.mem_support_iff.mp hd)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
          have hprod : ∏ i : Fin (n + 1), (c • z) i ^ d i = c ^ e * ∏ i : Fin (n + 1), z i ^ d i := by
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, hdeg]
          rw [hprod]; ring
        rw [hsc, hzeq f hf, mul_zero]
  rw [← himg]
  exact hSX_comp.image_of_continuousOn ((continuousOn_projPt n).mono hSX_ne0)
end
end SmallNerve

namespace SmallHodge
open MvPolynomial OMA.S_wp_hodge_conjecture SupportDimension
abbrev ConePoly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

namespace Padding
variable {n : ℕ} {Y : Set (HSpace n)}
lemma rep_of_mem (alg : ProjAlg n Y) {P} (h : P ∈ Y) :
    ∃ z : HomVec n, z ≠ 0 ∧ projPt z = P := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨z,hz,he,_⟩ := (eq _).mp h
  exact ⟨z,hz,he⟩
end Padding
end SmallHodge

namespace SupportDimension
variable {H F : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

def augmented (y : F) (A : H →L[ℂ] F) : ℂ × H →L[ℂ] F :=
  (ContinuousLinearMap.toSpanSingleton ℂ y).coprod A

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
theorem augmented_apply (y : F) (A : H →L[ℂ] F) (v : ℂ × H) :
    augmented y A v = v.1 • y + A v.2 := rfl

end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology
variable {d n : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {u : HChartSpace d}

theorem radial_derivative_zero {z : Fin (n+1) → ℂ} (nz : z ≠ 0) (a : ℂ) :
    fderiv ℝ projPt z (a • z) = 0 := by
  let f (t : ℝ) := z + t • (a • z)
  have der : HasDerivAt f (a • z) 0 := by
    simpa only [f,id_eq,one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const (a • z)).const_add z
  have zero : f 0 = z := by simp [f]
  have eq : (fun t => projPt (f t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => projPt z := by
    have near : ∀ᶠ t : ℝ in 𝓝 0, 1 + (t : ℂ) * a ≠ 0 :=
      (show ContinuousAt (fun t : ℝ => 1 + (t : ℂ) * a) 0 by fun_prop).eventually_ne
        (by simp)
    filter_upwards [near] with t ht
    have h : f t = (1 + (t : ℂ) * a) • z := by
      unfold f
      rw [add_smul,one_smul,mul_smul,Complex.coe_smul]
    rw [h,projPt_smul z ht]
  have d : HasFDerivAt projPt (fderiv ℝ projPt z) (f 0) := by
    rw [zero]
    exact ((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt
  have chain : HasDerivAt (fun t => projPt (f t)) (fderiv ℝ projPt z (a • z)) 0 :=
    d.comp_hasDerivAt 0 der
  exact chain.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)

theorem augmented_injective (nz : g u ≠ 0) (diff : DifferentiableAt ℂ g u)
    (inj : Function.Injective (fderiv ℝ (fun v => projPt (g v)) u)) :
    Function.Injective (augmented (g u) (fderiv ℂ g u)) := by
  let A := fderiv ℂ g u
  let B := fderiv ℝ projPt (g u)
  have chain : fderiv ℝ (fun v => projPt (g v)) u = B.comp (A.restrictScalars ℝ) :=
    (((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt.comp u
      (diff.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [chain] at inj
  apply (LinearMap.ker_eq_bot (f := (augmented (g u) A).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a,v⟩ h
  change a • g u + A v = 0 at h
  have hv : v = 0 := by
    apply inj
    rw [map_zero]
    change B (A v) = 0
    rw [eq_neg_of_add_eq_zero_right h,map_neg]
    exact neg_eq_zero.mpr (radial_derivative_zero nz a)
  rw [hv,map_zero,add_zero] at h
  exact Prod.ext ((smul_eq_zero.mp h).resolve_right nz) hv
end SupportDimension

namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}

structure Obj where
  n : ℕ
  S : Set (HSpace n)
  alg : ProjAlg n S

end SmallHodge.Descent

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SmallHodge.Descent
def ambient (n : ℕ) : Obj where
  n := n
  S := {p | ∃ z : HomVec n, z ≠ 0 ∧ projPt z = p}
  alg := by
    refine ⟨∅,fun f hf => by simp at hf,?_⟩
    intro x
    simp
end SmallHodge.Branch

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open Matrix

abbrev Frame (n d : ℕ) := Matrix (Fin (n+1)) (Fin (d+1)) ℂ
end SmallHodge.Branch

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
open Matrix

def decompose (d : ℕ) : HomVec d →ₗ[ℂ] ℂ × HChartSpace d where
  toFun v := (v 0,fun j => v j.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma decompose_injective (d : ℕ) : Function.Injective (decompose d) := by
  intro u v e
  have a := congrArg Prod.fst e
  have c := congrArg Prod.snd e
  funext i
  cases i using Fin.cases with
  | zero => exact a
  | succ j => exact congrFun c j

def frame (b : HChartSpace d → HomVec n) (x : HChartSpace d) : Frame n d :=
  LinearMap.toMatrix' ((augmented (b x) (fderiv ℂ b x)).toLinearMap.comp (decompose d))

lemma frame_mul (b : HChartSpace d → HomVec n) (x : HChartSpace d) (v : HomVec d) :
    frame b x *ᵥ v = v 0 • b x + fderiv ℂ b x (fun j => v j.succ) := by
  rw [frame,LinearMap.toMatrix'_mulVec]
  rfl

lemma frame_inj (P : LiftChart Y d) (hx : x ∈ P.U) :
    Function.Injective (frame P.g x).mulVec := by
  have inj := augmented_injective (P.lift.2.2 x hx).1
    (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)) (P.inj x hx)
  intro u v e
  apply decompose_injective d
  apply inj
  rwa [frame_mul,frame_mul] at e
end SmallHodge.Branch

namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
open MvPolynomial
variable {X Y : Set (HSpace n)}

def vanish (Y : Set (HSpace n)) : Ideal (ConePoly n) :=
  ⨅ z : coneOf Y, RingHom.ker (eval z.val)

lemma vanish_iff {P : ConePoly n} :
    P ∈ vanish Y ↔ ∀ z ∈ coneOf Y, eval z P = 0 := by
  simp only [vanish,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]

lemma vanish_sub (ax : ProjAlg n X) (ay : ProjAlg n Y)
    (inc : vanish Y ≤ vanish X) : X ⊆ Y := by
  obtain ⟨F,hom,eq⟩ := ay
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem ax hx
  refine (eq _).mpr ⟨z,hz,rfl,?_⟩
  intro p hp
  suffices p ∈ vanish Y from vanish_iff.mp (inc this) z ⟨hz,hx⟩
  apply vanish_iff.mpr
  intro w hw
  obtain ⟨v,hv,e,h⟩ := (eq _).mp hw.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 hv e.symm
  obtain ⟨d,hd⟩ := hom p hp
  rw [Facts.eval_smul hd,h p hp,mul_zero]

def Irred (Y : Set (HSpace n)) : Prop :=
  Y.Nonempty ∧ ¬ ∃ U V, ProjAlg n U ∧ ProjAlg n V ∧ U ⊂ Y ∧ V ⊂ Y ∧ U ∪ V = Y

end SmallHodge.Descent

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {z : HomVec n} {p q : ConePoly n}

def line (z : HomVec n) (p : ConePoly n) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (p.totalDegree+1),
    Polynomial.monomial i (eval z (homogeneousComponent i p))

lemma line_eval (z : HomVec n) (p : ConePoly n) (c : ℂ) :
    (line z p).eval c = eval (c • z) p := by
  rw [line,Polynomial.eval_finsetSum]
  refine Eq.trans ?_ (congrArg (eval (c • z)) (sum_homogeneousComponent p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_monomial,Facts.eval_smul (homogeneousComponent_isHomogeneous _ _),mul_comm]

lemma line_coeff (z : HomVec n) (p : ConePoly n) (i : ℕ) :
    (line z p).coeff i = eval z (homogeneousComponent i p) := by
  rw [line,Polynomial.finsetSum_coeff]
  by_cases h : i < p.totalDegree+1
  · simp [Polynomial.coeff_monomial,h]
  have lt : p.totalDegree < i := by omega
  simp [Polynomial.coeff_monomial,h,homogeneousComponent_eq_zero i p lt]

lemma punctured_eq {u v : Polynomial ℂ}
    (e : ∀ c : ℂ, c ≠ 0 → u.eval c = v.eval c) : u = v := by
  apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := ℂ))
  apply Polynomial.funext
  intro c
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X]
  by_cases ne : c = 0
  · rw [ne,mul_zero,mul_zero]
  rw [e c ne]

lemma line_zero (z : HomVec n) (p : ConePoly n) :
    line z p = 0 ↔ ∀ c : ℂ, c ≠ 0 → eval (c • z) p = 0 := by
  constructor
  · intro e c _
    rw [← line_eval,e,Polynomial.eval_zero]
  intro h
  exact punctured_eq (fun c hc => by rw [line_eval,h c hc,Polynomial.eval_zero])

lemma line_product (z : HomVec n) (p q : ConePoly n) :
    line z (p*q) = line z p * line z q := by
  apply Polynomial.funext
  intro c
  rw [Polynomial.eval_mul,line_eval,line_eval,line_eval,map_mul]

lemma line_ne {c : ℂ} (h : eval (c • z) p ≠ 0) :
    ∃ i, eval z (homogeneousComponent i p) ≠ 0 := by
  by_contra! no
  have eq : line z p = 0 := Polynomial.ext fun i => by
    rw [line_coeff,no i,Polynomial.coeff_zero]
  exact h (by rw [← line_eval,eq,Polynomial.eval_zero])

lemma zero_components (h : p ∈ vanish Y) (i : ℕ) : homogeneousComponent i p ∈ vanish Y := by
  apply vanish_iff.mpr
  intro z hz
  have eq := (line_zero z p).mpr (fun c hc => vanish_iff.mp h _ ⟨smul_ne_zero hc hz.1,
    by rw [projPt_smul _ hc]; exact hz.2⟩)
  rw [← line_coeff,eq,Polynomial.coeff_zero]
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {z : HomVec n} {p q : ConePoly n} {U V : Set (HSpace n)}

lemma irred_union (alg : ProjAlg n Y) (irr : Irred Y)
    (au : ProjAlg n U) (av : ProjAlg n V) (cover : Y ⊆ U ∪ V) :
    Y ⊆ U ∨ Y ⊆ V := by
  by_contra! no
  apply irr.2
  refine ⟨Y ∩ U,Y ∩ V,intersection_alg alg au,intersection_alg alg av,
    ⟨inter_subset_left,fun h => no.1 (fun x hx => (h hx).2)⟩,
    ⟨inter_subset_left,fun h => no.2 (fun x hx => (h hx).2)⟩,?_⟩
  rw [← inter_union_distrib_left,inter_eq_left.mpr cover]

def lineLocus (p : ConePoly n) : Set (HSpace n) :=
  {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ line z p = 0}

lemma lineLocus_alg (p : ConePoly n) : ProjAlg n (lineLocus p) := by
  refine ⟨range (fun i => homogeneousComponent i p),?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,homogeneousComponent_isHomogeneous _ _⟩
  intro x
  constructor
  · rintro ⟨z,hz,e,h⟩
    refine ⟨z,hz,e,?_⟩
    rintro _ ⟨i,rfl⟩
    rw [← line_coeff,h,Polynomial.coeff_zero]
  rintro ⟨z,hz,e,h⟩
  refine ⟨z,hz,e,Polynomial.ext ?_⟩
  intro i
  rw [line_coeff,h _ ⟨i,rfl⟩,Polynomial.coeff_zero]

lemma vanish_of_line (sub : Y ⊆ lineLocus p) : p ∈ vanish Y := by
  apply vanish_iff.mpr
  intro z hz
  obtain ⟨w,hw,e,h⟩ := sub hz.2
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq hz.1 hw e.symm
  exact (line_zero _ _).mp h c hc

lemma prime_vanish (alg : ProjAlg n Y) (irr : Irred Y) : (vanish Y).IsPrime := by
  constructor
  · obtain ⟨x,hx⟩ := irr.1
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    intro e
    have h : 1 ∈ vanish Y := e.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one (eval z)).symm.trans (vanish_iff.mp h z ⟨hz,hx⟩))
  intro p q h
  apply Or.imp vanish_of_line vanish_of_line
  apply irred_union alg irr (lineLocus_alg p) (lineLocus_alg q)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
  have e := (line_zero z (p*q)).mpr (fun c hc => vanish_iff.mp h _ ⟨smul_ne_zero hc hz,
    by rw [projPt_smul _ hc]; exact hx⟩)
  rw [line_product,mul_eq_zero] at e
  exact e.imp (fun a => ⟨z,hz,rfl,a⟩) (fun a => ⟨z,hz,rfl,a⟩)
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}

abbrev MatrixRows (n k : ℕ) := Fin (k+1) → HomVec n
variable {K : Type} [Field K] [Algebra ℂ K]

lemma coordinate_field (alg : ProjAlg n Y) (irr : Irred Y) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (φ : ConePoly n →ₐ[ℂ] E),
      ∀ p, φ p = 0 ↔ p ∈ vanish Y := by
  let _ := prime_vanish alg irr
  let Q := (ConePoly n) ⧸ vanish Y
  let E := FractionRing Q
  let φ : ConePoly n →ₐ[ℂ] E :=
    (IsScalarTower.toAlgHom ℂ Q E).comp (Ideal.Quotient.mkₐ ℂ (vanish Y))
  refine ⟨E,inferInstance,inferInstance,φ,?_⟩
  intro p
  change algebraMap Q E (Ideal.Quotient.mk (vanish Y) p) = 0 ↔ _
  rw [← map_zero (algebraMap Q E),(IsFractionRing.injective Q E).eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

def Avoids (Y : Set (HSpace n)) (T : MatrixRows n k) : Prop :=
  ∀ z ∈ coneOf Y, rows T z ≠ 0

lemma eval_rows (T : MatrixRows n k) (z : HomVec n) :
    rowValues (fun j => linearRow (T j)) z = rows T z := by
  funext j
  exact eval_linearRow _ _

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {K I : Type} [Field K] [Algebra ℂ K]

def prepend (T : MatrixRows n k) (u : HomVec n) : MatrixRows n (k+1) :=
  Fin.cons u T

lemma prepend_zero (T : MatrixRows n k) (u : HomVec n) :
    prepend T u 0 = u := by simp [prepend]

lemma prepend_succ (T : MatrixRows n k) (u : HomVec n) (j : Fin (k+1)) :
    prepend T u j.succ = T j := by simp [prepend]

lemma avoid_prepend {T : MatrixRows n k} (a : Avoids Y T) (u : HomVec n) :
    Avoids Y (prepend T u) := by
  intro z hz e
  apply a z hz
  funext j
  have h := congrFun e j.succ
  simpa only [SupportDimension.rows,prepend_succ,Pi.zero_apply] using h

def trunc (T : MatrixRows n (k+1)) : MatrixRows n k := fun j => T j.succ

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {K I : Type} [Field K] [Algebra ℂ K]

def pull (T : MatrixRows n m) : ConePoly m →ₐ[ℂ] ConePoly n :=
  bind₁ (fun j => linearRow (T j))

lemma pull_eval (T : MatrixRows n m) (z : HomVec n) (p : ConePoly m) :
    eval z (pull T p) = eval (rows T z) p := by
  rw [← eval_rows T z]
  exact eval₂Hom_bind₁ (RingHom.id ℂ) z (fun j => linearRow (T j)) p

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n}

lemma rows_smul (T : MatrixRows n m) (z : HomVec n) (c : ℂ) :
    rows T (c • z) = c • rows T z := by
  funext j
  simp only [SupportDimension.rows,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma cone_scale (h : z ∈ coneOf Y) {c : ℂ} (hc : c ≠ 0) : c • z ∈ coneOf Y :=
  ⟨smul_ne_zero hc h.1,by rw [projPt_smul _ hc]; exact h.2⟩

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
open MvPolynomial
variable {A B : Obj}

lemma diagonal {x y : HomVec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    projPt x = projPt y ↔ ∀ i j, x i * y j = x j * y i := by
  constructor
  · intro eq
    obtain ⟨a,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hx hy eq
    intro i j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  intro h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  have nj : y j ≠ 0 := hj
  have e : y j • x = x j • y := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_comm,h]
  have nx : x j ≠ 0 := fun z => smul_ne_zero nj hx (by rw [e,z,zero_smul])
  rw [← projPt_smul x nj,e,projPt_smul y nx]
end SmallHodge.Descent

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n} {w : HomVec m}

def target (Y : Set (HSpace n)) (T : MatrixRows n m) : Set (HSpace m) :=
  (fun z => projPt (rows T z)) '' coneOf Y

lemma target_rep (a : Avoids Y T) (hz : z ∈ coneOf Y) :
    rows T z ∈ coneOf (target Y T) :=
  ⟨a z hz,z,hz,rfl⟩

lemma target_cone (a : Avoids Y T) (hw : w ∈ coneOf (target Y T)) :
    ∃ z ∈ coneOf Y, rows T z = w := by
  obtain ⟨z,hz,e⟩ := hw.2
  have nw := a z hz
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 nw e.symm
  exact ⟨_,cone_scale hz hc,rows_smul _ _ _⟩

abbrev MatrixIndex (m : ℕ) := Fin (m+1) × Fin (m+1)

def minorRows (T : MatrixRows n m) (w : HomVec m)
    (a : MatrixIndex m × Fin (n+1)) : ℂ :=
  w a.1.1 * T a.1.2 a.2 - w a.1.2 * T a.1.1 a.2

def minors (T : MatrixRows n m)
    (a : MatrixIndex m × Fin (n+1)) : ConePoly m :=
  X a.1.1 * C (T a.1.2 a.2) - X a.1.2 * C (T a.1.1 a.2)

lemma minor_eq (T : MatrixRows n m) (w : HomVec m) (z : HomVec n)
    (i j : Fin (m+1)) :
    (∑ s, minorRows T w ((i,j),s) * z s) = w i * rows T z j - w j * rows T z i := by
  simp only [minorRows,SupportDimension.rows,sub_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.mul_sum]

lemma minor_eval (T : MatrixRows n m) (w : HomVec m)
    (p : MvPolynomial (MatrixIndex m × Fin (n+1)) ℂ) :
    eval w (aeval (minors T) p) = eval (minorRows T w) p := by
  rw [← aeval_eq_eval,comp_aeval_apply]
  have h : (fun i => aeval w (minors T i)) = minorRows T w := by
    funext i
    simp [minors,minorRows]
  rw [h,aeval_eq_eval]

lemma separate_target (alg : ProjAlg n Y) (a : Avoids Y T)
    (nz : w ≠ 0) (miss : projPt w ∉ target Y T) :
    ∃ p ∈ vanish (target Y T), eval w p = 1 := by
  have good : ∀ z ∈ coneOf Y, ∃ l, (∑ s, minorRows T w (l,s) * z s) ≠ 0 := by
    intro z hz
    by_contra! no
    apply miss
    refine ⟨z,hz,((diagonal nz (a z hz)).mpr ?_).symm⟩
    intro i j
    exact sub_eq_zero.mp ((minor_eq T w z i j).symm.trans (no (i,j)))
  obtain ⟨p,hp,exc⟩ := cone_row_opens alg _ (minorRows T w) good
  refine ⟨aeval (minors T) p,?_,by rw [minor_eval,hp]⟩
  apply vanish_iff.mpr
  intro v hv
  obtain ⟨z,hz,rfl⟩ := target_cone a hv
  rw [minor_eval]
  by_contra h
  obtain ⟨⟨i,j⟩,bad⟩ := exc _ h z hz
  exact bad (by rw [minor_eq,mul_comm,sub_self])

lemma target_alg (alg : ProjAlg n Y) (a : Avoids Y T) : ProjAlg m (target Y T) := by
  let P := {p : ConePoly m | (∃ j, p.IsHomogeneous j) ∧ p ∈ vanish (target Y T)}
  refine ⟨P,fun _ h => h.1,?_⟩
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,a z hz,rfl,fun _ h => vanish_iff.mp h.2 _ (target_rep a hz)⟩
  rintro ⟨w,nz,rfl,h⟩
  by_contra miss
  obtain ⟨p,hp,e⟩ := separate_target alg a nz miss
  obtain ⟨i,ne⟩ := line_ne (z := w) (p := p) (c := 1) (by rw [one_smul,e]; exact one_ne_zero)
  exact ne (h _ ⟨⟨i,homogeneousComponent_isHomogeneous _ _⟩,zero_components hp i⟩)
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {Z : Set (HSpace n)}

lemma outside_ideal (alg : ProjAlg n Y) (az : ProjAlg n Z) (miss : ¬ Y ⊆ Z) :
    ∃ p ∈ vanish Z, p ∉ vanish Y := by
  by_contra! no
  exact miss (vanish_sub alg az (fun _ h => no _ h))

lemma irred_of_prime (alg : ProjAlg n Y) (ne : Y.Nonempty) (pr : (vanish Y).IsPrime) :
    Irred Y := by
  refine ⟨ne,?_⟩
  rintro ⟨U,V,au,av,us,vs,e⟩
  obtain ⟨p,hp,np⟩ := outside_ideal alg au us.2
  obtain ⟨q,hq,nq⟩ := outside_ideal alg av vs.2
  have h : p*q ∈ vanish Y := by
    apply vanish_iff.mpr
    intro z hz
    rw [map_mul]
    rcases show projPt z ∈ U ∪ V from e.symm ▸ hz.2 with hu|hv
    · rw [vanish_iff.mp hp z ⟨hz.1,hu⟩,zero_mul]
    · rw [vanish_iff.mp hq z ⟨hz.1,hv⟩,mul_zero]
  exact (pr.mem_or_mem h).elim np nq

lemma pull_vanish (a : Avoids Y T) (p : ConePoly m) :
    pull T p ∈ vanish Y ↔ p ∈ vanish (target Y T) := by
  rw [vanish_iff,vanish_iff]
  constructor
  · intro h w hw
    obtain ⟨z,hz,rfl⟩ := target_cone a hw
    rw [← pull_eval,h _ hz]
  intro h z hz
  rw [pull_eval,h _ (target_rep a hz)]

lemma target_irred (alg : ProjAlg n Y) (irr : Irred Y) (a : Avoids Y T) :
    Irred (target Y T) := by
  apply irred_of_prime (target_alg alg a)
  · obtain ⟨x,hx⟩ := irr.1
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    exact ⟨_,(target_rep a (z := z) ⟨hz,hx⟩).2⟩
  have e : vanish (target Y T) = Ideal.comap (pull T) (vanish Y) :=
    Ideal.ext fun p => (pull_vanish a p).symm
  rw [e]
  let _ := prime_vanish alg irr
  exact Ideal.IsPrime.comap _

def composeRows (D : MatrixRows m k) (T : MatrixRows n m) : MatrixRows n k :=
  fun j i => ∑ b, D j b * T b i

lemma rows_comp (D : MatrixRows m k) (T : MatrixRows n m) (z : HomVec n) :
    rows (composeRows D T) z = rows D (rows T z) := by
  funext j
  simp only [SupportDimension.rows,composeRows,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma small_back (alg : ProjAlg n Y) (a : Avoids Y T) (sm : SmallSupport m k (target Y T)) :
    SmallSupport n k Y := by
  obtain ⟨_,D,avoids⟩ := sm
  refine ⟨alg,composeRows D T,?_⟩
  intro z nz hz
  have h := target_rep a (z := z) ⟨nz,hz⟩
  change ∃ j, rows (composeRows D T) z j ≠ 0
  rw [rows_comp]
  exact avoids _ h.1 h.2
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {Z : Set (HSpace (k+1))} {T : MatrixRows n (k+1)}

def MinimumRows (Y : Set (HSpace n)) (k : ℕ) : Prop :=
  ∀ M : Fin k → HomVec n, ∃ z ∈ coneOf Y, rows M z = 0

lemma minimum_rows (alg : ProjAlg n Y) (ne : Y.Nonempty)
    (min : ∀ j < k, ¬ SmallSupport n j Y) : MinimumRows Y k := by
  intro M
  cases k with
  | zero =>
    obtain ⟨x,hx⟩ := ne
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    exact ⟨z,⟨hz,hx⟩,funext fun i => Fin.elim0 i⟩
  | succ k =>
    by_contra! no
    refine min k (Nat.lt_succ_self _) ⟨alg,M,?_⟩
    intro z hz hy
    exact Function.ne_iff.mp (no z ⟨hz,hy⟩)

def tails (k : ℕ) : MatrixRows (k+1) k :=
  fun j i => if i = j.succ then 1 else 0

lemma rows_tails (w : HomVec (k+1)) :
    rows (tails k) w = (fun j => w j.succ) := by
  funext j
  simp [SupportDimension.rows,tails]

lemma target_tails (a : Avoids Y T) (at' : Avoids Y (trunc T)) :
    Avoids (target Y T) (tails k) := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := target_cone a hw
  rw [rows_tails]
  exact at' z hz

lemma independent {D : MatrixRows n k} (a : Avoids Y D) (min : MinimumRows Y k)
    {p : ConePoly k} (v : ∀ z ∈ coneOf Y, eval (rows D z) p = 0) : p = 0 := by
  by_contra bad
  obtain ⟨x,hx,nz⟩ := direction_ne p bad
  obtain ⟨M,hm⟩ := avoid_direction (coneOf Y) (fun _ hz _ hc => cone_scale hz hc)
    D (fun z hz => Function.ne_iff.mp (a z hz)) x hx (fun z hz e => nz (e ▸ v z hz))
  obtain ⟨z,hz,zero⟩ := min M
  obtain ⟨j,nj⟩ := hm z hz
  exact nj (by rw [zero]; rfl)

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {K : Type} [Field K]

lemma as_eval (f : Polynomial (ConePoly k) →+* K)
    (p : Polynomial (ConePoly k)) :
    f p = Polynomial.eval₂ (f.comp Polynomial.C) (f Polynomial.X) p := by
  have e : f = Polynomial.eval₂RingHom (f.comp Polynomial.C) (f Polynomial.X) := by
    ext a
    all_goals simp
  exact DFunLike.congr_fun e p

lemma principal_kernel (f : Polynomial (ConePoly k) →+* K)
    (inj : Function.Injective (f.comp Polynomial.C))
    (int : ∃ p, p.Monic ∧ f p = 0) :
    ∃ q : Polynomial (ConePoly k), q.Monic ∧ ∀ p, f p = 0 ↔ q ∣ p := by
  let _ : Algebra (ConePoly k) K := (f.comp Polynomial.C).toAlgebra
  have tf : Module.IsTorsionFree (ConePoly k) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have h : IsIntegral (ConePoly k) (f Polynomial.X) := by
    obtain ⟨p,mp,hp⟩ := int
    refine ⟨p,mp,?_⟩
    exact (as_eval f p).symm.trans hp
  refine ⟨minpoly (ConePoly k) (f Polynomial.X),minpoly.monic h,?_⟩
  intro p
  rw [as_eval f p]
  exact minpoly.isIntegrallyClosed_dvd_iff h p

def splitVar (k : ℕ) : ConePoly (k+1) ≃ₐ[ℂ] Polynomial (ConePoly k) :=
  MvPolynomial.finSuccEquiv ℂ (k+1)

lemma split_eval (z : HomVec (k+1)) (p : ConePoly (k+1)) :
    Polynomial.eval₂ (eval (fun j => z j.succ)) (z 0) (splitVar k p) = eval z p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [splitVar,MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    cases i using Fin.cases with
    | zero => rw [splitVar,MvPolynomial.finSuccEquiv_X_zero,Polynomial.eval₂_X]
    | succ i => rw [splitVar,MvPolynomial.finSuccEquiv_X_succ,Polynomial.eval₂_C,eval_X]

lemma unsplit_eval (z : HomVec (k+1)) (p : Polynomial (ConePoly k)) :
    eval z ((splitVar k).symm p) =
      Polynomial.eval₂ (eval (fun j => z j.succ)) (z 0) p := by
  rw [← split_eval,AlgEquiv.apply_symm_apply]
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {Z : Set (HSpace (k+1))} {T : MatrixRows n k}

theorem integral_given_rows (alg : ProjAlg n Y) (a : Avoids Y T) (b : Fin (n+1)) :
    ∃ q : Polynomial (ConePoly k), q.Monic ∧ ∀ z ∈ coneOf Y,
      Polynomial.eval₂ (eval (rows T z)) (z b) q = 0 := by
  let L (ij : Fin (k+1) × Fin (n+1)) := T ij.1 ij.2
  obtain ⟨p,one,good⟩ := cone_row_opens alg _ L
    (fun z hz => Function.ne_iff.mp (a z hz))
  let V (ij : Fin (k+1) × Fin (n+1)) : ConePoly k :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let D (u : HomVec k) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P := aeval V p
  have e (u : HomVec k) : eval u P = eval (D u) p := by
    unfold P
    rw [← aeval_eq_eval,comp_aeval_apply,aeval_eq_eval]
    have eq : (fun ij => aeval u (V ij)) = D u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,D,h,aeval_eq_eval]
    rw [eq]
  refine ⟨reciprocal P,reciprocal_monic _ ?_,?_⟩
  · rw [e,show D 0 = L by funext ij; simp [D]]
    exact one
  intro z hz
  apply reciprocal_root
  intro hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz z hz
  apply hr
  simp only [D,L,SupportDimension.rows,sub_mul,Finset.sum_sub_distrib,ite_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,div_mul_cancel₀ _ hb,sub_self]

lemma integral_head (alg : ProjAlg (k+1) Z) (a : Avoids Z (tails k)) :
    ∃ q : Polynomial (ConePoly k), q.Monic ∧ (splitVar k).symm q ∈ vanish Z := by
  obtain ⟨q,hq,root⟩ := integral_given_rows alg a 0
  refine ⟨q,hq,vanish_iff.mpr ?_⟩
  intro z hz
  rw [unsplit_eval,← rows_tails,root z hz]

lemma principal_cone (alg : ProjAlg (k+1) Z) (irr : Irred Z) (a : Avoids Z (tails k))
    (min : MinimumRows Z k) :
    ∃ p : ConePoly (k+1), (splitVar k p).Monic ∧ ∀ g, g ∈ vanish Z ↔ p ∣ g := by
  obtain ⟨K,_,_,φ,ker⟩ := coordinate_field alg irr
  let e := splitVar k
  let f : Polynomial (ConePoly k) →+* K := φ.toRingHom.comp e.symm.toRingEquiv.toRingHom
  have exactF (q) : f q = 0 ↔ e.symm q ∈ vanish Z := ker _
  have inj : Function.Injective (f.comp Polynomial.C) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have h := (exactF (Polynomial.C p)).mp hp
    apply independent a min
    intro z hz
    have v := vanish_iff.mp h z hz
    rw [rows_tails]
    unfold e at v
    rwa [unsplit_eval,Polynomial.eval₂_C] at v
  obtain ⟨g,monic,root⟩ := integral_head alg a
  obtain ⟨q,hq,eq⟩ := principal_kernel f inj ⟨g,monic,(exactF g).mpr root⟩
  refine ⟨e.symm q,by change (e _).Monic; rw [AlgEquiv.apply_symm_apply]; exact hq,?_⟩
  intro p
  have r := (exactF (e p)).symm.trans (eq (e p))
  rw [AlgEquiv.symm_apply_apply] at r
  rw [r]
  constructor
  · intro h
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm h
  intro h
  simpa only [AlgEquiv.apply_symm_apply] using map_dvd e h
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {p : ConePoly n}

lemma principal_homogeneous (gen : ∀ g, g ∈ vanish Y ↔ p ∣ g) :
    p.IsHomogeneous p.totalDegree := by
  have hp := (gen p).mpr dvd_rfl
  have eq : p = homogeneousComponent p.totalDegree p := by
    calc
      p = ∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p :=
        (sum_homogeneousComponent p).symm
      _ = homogeneousComponent p.totalDegree p := by
        apply Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _))
        intro i hi ne
        by_contra nz
        have le := totalDegree_le_of_dvd_of_isDomain ((gen _).mp (zero_components hp i)) nz
        have bound := (homogeneousComponent_isHomogeneous i p).totalDegree_le
        rw [Finset.mem_range] at hi
        omega
  have h := homogeneousComponent_isHomogeneous p.totalDegree p
  rwa [← eq] at h

def locus (p : ConePoly n) : Set (HSpace n) :=
  {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z p = 0}

lemma principal_locus (alg : ProjAlg n Y) (gen : ∀ g, g ∈ vanish Y ↔ p ∣ g) :
    Y = locus p := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    exact ⟨z,hz,rfl,vanish_iff.mp ((gen _).mpr dvd_rfl) z ⟨hz,hx⟩⟩
  have al : ProjAlg n (locus p) := by
    refine ⟨{p},?_,?_⟩
    · rintro g (rfl : g = p)
      exact ⟨_,principal_homogeneous gen⟩
    intro x
    simp [locus]
  apply vanish_sub al alg
  intro q hq
  obtain ⟨u,rfl⟩ := (gen q).mp hq
  apply vanish_iff.mpr
  rintro z ⟨nz,w,nw,e,h⟩
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq nz nw e.symm
  rw [map_mul,Facts.eval_smul (principal_homogeneous gen),h,mul_zero,zero_mul]

lemma principal_prime (pr : (vanish Y).IsPrime) (gen : ∀ g, g ∈ vanish Y ↔ p ∣ g)
    (ne : p ≠ 0) : Prime p := by
  refine ⟨ne,fun h => pr.ne_top ((vanish Y).eq_top_of_isUnit_mem ((gen _).mpr dvd_rfl) h),?_⟩
  intro a b h
  exact (pr.mem_or_mem ((gen _).mpr h)).imp (gen a).mp (gen b).mp

def Standard (p : ConePoly (k+1)) : Prop :=
  Prime p ∧ p.IsHomogeneous p.totalDegree ∧ (splitVar k p).Monic
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n} {w : HomVec m}

def affine (Y : Set (HSpace n)) : Set (HomVec n) :=
  ⋂ p ∈ vanish Y, {z | eval z p = 0}

lemma closed_affine (Y : Set (HSpace n)) : IsClosed (affine Y) :=
  isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

lemma affine_of_cone (hz : z ∈ coneOf Y) : z ∈ affine Y :=
  mem_iInter₂.mpr fun _ h => vanish_iff.mp h z hz

lemma cone_of_affine (alg : ProjAlg n Y) (nz : z ≠ 0) (hz : z ∈ affine Y) :
    z ∈ coneOf Y := by
  obtain ⟨F,hf,eq⟩ := alg
  refine ⟨nz,(eq _).mpr ⟨z,nz,rfl,?_⟩⟩
  intro p hp
  apply mem_iInter₂.mp hz p
  apply vanish_iff.mpr
  intro w hw
  obtain ⟨v,hv,e,zero⟩ := (eq _).mp hw.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 hv e.symm
  obtain ⟨d,hd⟩ := hf p hp
  rw [Facts.eval_smul hd,zero _ hp,mul_zero]

lemma rows_continuous (T : MatrixRows n m) :
    Continuous (fun z : HomVec n => rows T z) := by
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma projection_bound (alg : ProjAlg n Y) (a : Avoids Y T) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ coneOf Y, ‖z‖ ≤ M * ‖rows T z‖ := by
  let S := Metric.sphere (0 : HomVec n) 1 ∩ affine Y
  have cp : IsCompact S := (isCompact_sphere _ _).inter_right (closed_affine _)
  have nz (w) (hw : w ∈ S) : ‖rows T w‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply a w
    exact cone_of_affine alg (fun h => by simpa [h] using Metric.mem_sphere.mp hw.1) hw.2
  have co : ContinuousOn (fun w => ‖rows T w‖⁻¹) S :=
    (rows_continuous T).norm.continuousOn.inv₀ nz
  obtain ⟨K,hk⟩ := cp.exists_bound_of_continuousOn co
  refine ⟨max K 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro z hz
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  have cn : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz.1))
  have hc : ‖c‖ = ‖z‖⁻¹ := by simp [c]
  have h : c • z ∈ S := by
    refine ⟨Metric.mem_sphere.mpr ?_,affine_of_cone (cone_scale hz cn)⟩
    rw [dist_zero_right,norm_smul,hc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
  have le := (hk _ h).trans (le_max_left K 1)
  rw [rows_smul,norm_smul,hc,mul_inv_rev,inv_inv,Real.norm_of_nonneg
    (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),mul_comm,← div_eq_mul_inv] at le
  exact (div_le_iff₀ (norm_pos_iff.mpr (a _ hz))).mp le

end SmallHodge.Descent.Projection

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

def front (t : ℂ) (z : HomVec k) : HomVec (k+1) := Fin.cons t z

lemma front_tails (t : ℂ) (z : HomVec k) : rows (tails k) (front t z) = z := by
  rw [rows_tails]
  exact funext fun j => Fin.cons_succ _ _ j

lemma front_ne (t : ℂ) {z : HomVec k} (nz : z ≠ 0) : front t z ≠ 0 := by
  intro eq
  apply nz
  funext j
  simpa [front] using congrFun eq j.succ

lemma front_scale (t c : ℂ) (z : HomVec k) :
    front (c*t) (c • z) = c • front t z := by
  funext i
  cases i using Fin.cases <;> simp [front]

def specialized (p : ConePoly (k+1)) (z : HomVec k) :=
  (splitVar k p).map (eval z)

lemma front_eval (t : ℂ) (z : HomVec k) (p : ConePoly (k+1)) :
    eval (front t z) p = (specialized p z).eval t := by
  rw [← split_eval,specialized,Polynomial.eval_map]
  simp [front]

end SmallHodge.Branch

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
open Matrix

def action (T : MatrixRows n d) : HomVec n →L[ℂ] HomVec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin T)

lemma linear_small (F : MatrixRows d n) (inj : Function.Injective (action F)) :
    SmallSupport n d (target (Branch.ambient d).S F) := by
  have a : Avoids (Branch.ambient d).S F :=
    fun u hu eq => hu.1 (inj (eq.trans (map_zero _).symm))
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective (action F).toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨target_alg (Branch.ambient d).alg a,LinearMap.toMatrix' L,?_⟩
  intro z hz mem
  obtain ⟨u,hu,rfl⟩ := target_cone a (show z ∈ coneOf _ from ⟨hz,mem⟩)
  have eq : L (rows F u) = u := DFunLike.congr_fun hL u
  change ∃ i, (LinearMap.toMatrix' L *ᵥ rows F u) i ≠ 0
  rw [LinearMap.toMatrix'_mulVec,eq]
  exact Function.ne_iff.mp hu.1

def tangent (P : LiftChart Y d) (x : HChartSpace d) :=
  augmented (P.g x) (fderiv ℂ P.g x)

def transverseAt (T : MatrixRows n d) (P : LiftChart Y d) (x : HChartSpace d) :=
  Function.Injective ((action T).comp (tangent P x))

lemma choose_rows (sm : SmallSupport n d Y) (P : LiftChart Y d) (hx : x ∈ P.U) :
    ∃ T : MatrixRows n d, Avoids Y T ∧ transverseAt T P x := by
  let F : MatrixRows d n := frame P.g x
  have inj : Function.Injective (action F) := frame_inj P hx
  obtain ⟨_,T,hT⟩ := small_union sm (linear_small F inj)
  have a : Avoids (Y ∪ target (Branch.ambient d).S F) T :=
    fun z hz => Function.ne_iff.mpr (hT z hz.1 hz.2)
  refine ⟨T,fun _ h => a _ ⟨h.1,Or.inl h.2⟩,?_⟩
  apply (LinearMap.ker_eq_bot (f := ((action T).comp (tangent P x)).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u h
  by_contra ne
  have nt : tangent P x u ≠ 0 := by
    have it : Function.Injective (tangent P x) := augmented_injective (P.lift.2.2 _ hx).1
      (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)) (P.inj _ hx)
    exact fun e => ne (it (e.trans (map_zero _).symm))
  let y : HomVec d := Fin.cons u.1 u.2
  have ey : rows F y = tangent P x u := by
    change frame P.g x *ᵥ y = _
    rw [frame_mul]
    simp only [y,Fin.cons_zero,Fin.cons_succ,tangent,augmented_apply]
  have ny : y ≠ 0 := fun e => nt (ey.symm.trans
    ((congrArg (action F) e).trans (map_zero _)))
  exact a (tangent P x u) ⟨nt,Or.inr ⟨y,⟨ny,_,ny,rfl⟩,congrArg projPt ey⟩⟩ h

lemma transverseAt.surj {P : LiftChart Y d} (h : transverseAt T P x) :
    Function.Surjective ((action T).comp (tangent P x)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((action T).comp (tangent P x)).toLinearMap) ?_).mp h
  simp [Module.finrank_prod,HChartSpace,HomVec,add_comm]
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)

def radial (w : ℂ × HChartSpace d) : HomVec n := w.1 • P.g w.2

lemma radial_base (x : HChartSpace d) : radial P (1,x) = P.g x := one_smul _ _

lemma radial_der (hx : x ∈ P.U) : HasFDerivAt (radial P) (tangent P x) (1,x) := by
  have df := (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)).hasFDerivAt
  have a := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).hasFDerivAt (x := ((1 : ℂ),x))
  have b := (ContinuousLinearMap.snd ℂ ℂ (HChartSpace d)).hasFDerivAt (x := ((1 : ℂ),x))
  have h := a.smul (df.comp ((1 : ℂ),x) b)
  have e : tangent P x = (((1 : ℂ) • ((fderiv ℂ P.g x).comp (ContinuousLinearMap.snd ℂ ℂ _))) + (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).smulRight (P.g x)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [tangent,augmented_apply,add_comm]
  rw [e]
  exact h

lemma radial_inverse (hx : x ∈ P.U) (tr : transverseAt T P x) :
    ∃ f : HomVec d → HomVec n, ∀ᶠ w in 𝓝 ((1 : ℂ),x),
      f (rows T (radial P w)) = radial P w := by
  let L := (action T).comp (tangent P x)
  let e := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr tr) (LinearMap.range_eq_top.mpr tr.surj)
  have sm : ContDiffAt ℂ 1 (radial P) ((1 : ℂ),x) :=
    contDiffAt_fst.smul ((complex_c1 P.lift.1 P.lift.2.1 hx).comp _ contDiffAt_snd)
  obtain ⟨f,_,_,_,h⟩ := inverse_patch (e := e) ((action T).contDiff.contDiffAt.comp _ sm)
    ((action T).hasFDerivAt.comp _ (radial_der P hx))
  exact ⟨radial P ∘ f,h.mono fun _ eq => congrArg (radial P) eq⟩

def parameters (i : Fin (n+1)) (w : HomVec n) : ℂ × HChartSpace d :=
  (w i / P.g (P.h (projPt w)) i,P.h (projPt w))

lemma param_at (hx : x ∈ P.U) {i} (hi : P.g x i ≠ 0) :
    Tendsto (parameters P i) (𝓝[coneOf Y] (P.g x)) (𝓝 ((1 : ℂ),x)) ∧
    ∀ᶠ w in 𝓝[coneOf Y] (P.g x), radial P (parameters P i w) = w := by
  let F := 𝓝[coneOf Y] (P.g x)
  have mem := P.image.subset (mem_image_of_mem _ hx)
  have lim : Tendsto projPt F (𝓝 (projPt (P.g x))) :=
    (proj_smooth (P.lift.2.2 _ hx).1).continuousAt.continuousWithinAt
  have ev : ∀ᶠ w in F, projPt w ∈ Y ∩ P.V := by
    filter_upwards [self_mem_nhdsWithin,lim.eventually (P.op.eventually_mem mem.2)] with w hw hv
    exact ⟨hw.2,hv⟩
  have cu : Tendsto (P.h ∘ projPt) F (𝓝 x) := by
    have h := (P.cont _ mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,ev⟩)
    rwa [P.ret _ hx] at h
  have cg := (P.lift.2.1.continuousOn.continuousAt (P.lift.1.mem_nhds hx)).tendsto.comp cu
  have ci := ((continuous_apply i).tendsto (P.g x)).comp cg
  constructor
  · have num : Tendsto (fun w : HomVec n => w i) F (𝓝 (P.g x i)) :=
      (continuous_apply i).continuousWithinAt
    have fr := num.div ci hi
    rw [div_self hi] at fr
    exact fr.prodMk_nhds cu
  filter_upwards [ev,self_mem_nhdsWithin,ci.eventually_ne hi] with w hw hy nw
  obtain ⟨hu,eq⟩ := P.coordinate hw
  obtain ⟨c,_,e⟩ := Facts.exists_smul_of_projPt_eq hy.1 (P.lift.2.2 _ hu).1 eq.symm
  have l : w i / P.g (P.h (projPt w)) i = c :=
    (div_eq_iff nw).mpr (congrFun e i)
  rw [radial,parameters]
  exact (congrArg (· • P.g (P.h (projPt w))) l).trans e.symm

lemma local_linear (hx : x ∈ P.U) (tr : transverseAt T P x) :
    ∃ f : HomVec d → HomVec n, ∀ᶠ z in 𝓝[coneOf Y] (P.g x), f (rows T z) = z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (P.lift.2.2 _ hx).1
  obtain ⟨lim,eq⟩ := param_at P hx (i := i) hi
  obtain ⟨f,hf⟩ := radial_inverse P hx tr
  refine ⟨f,?_⟩
  filter_upwards [lim.eventually hf,eq] with w hw ew
  rwa [ew] at hw
end SmallHodge.Normal

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

def discriminant (p : ConePoly (k+1)) : ConePoly k :=
  (splitVar k p).resultant (splitVar k p).derivative

def Good (p : ConePoly (k+1)) : Prop :=
  p.IsHomogeneous p.totalDegree ∧ (splitVar k p).Monic ∧ discriminant p ≠ 0

lemma resultant_map {K : Type} [Field K] [CharZero K] (f : ConePoly k →+* K)
    (h : (splitVar k p).Monic) :
    f (discriminant p) = ((splitVar k p).map f).resultant ((splitVar k p).map f).derivative := by
  rw [discriminant,← Polynomial.resultant_map_map,
    Polynomial.natDegree_derivative,Polynomial.natDegree_derivative,h.natDegree_map,
    Polynomial.derivative_map]

lemma good (hp : Standard p) : Good p := by
  let K := FractionRing (ConePoly k)
  let f := algebraMap (ConePoly k) K
  have irr : Irreducible (splitVar k p) := hp.1.irreducible.map (splitVar k)
  have ir : Irreducible ((splitVar k p).map f) :=
    (hp.2.2.irreducible_iff_irreducible_map_fraction_map (K := K)).mp irr
  have u := (Polynomial.isUnit_resultant_iff_isCoprime (hp.2.2.map f)).mpr ir.separable
  refine ⟨hp.2.1,hp.2.2,?_⟩
  intro e
  exact u.ne_zero (by rw [← resultant_map f hp.2.2,e,map_zero])

lemma Good.separable (hp : Good p) (z : HomVec k) :
    (specialized p z).Separable ↔ eval z (discriminant p) ≠ 0 := by
  rw [resultant_map _ hp.2.1,← isUnit_iff_ne_zero,
    Polynomial.isUnit_resultant_iff_isCoprime (hp.2.1.map _)]
  rfl

lemma Good.monic (hp : Good p) (z : HomVec k) : (specialized p z).Monic := hp.2.1.map _

lemma Good.degree (hp : Good p) (z : HomVec k) :
    (specialized p z).natDegree = (splitVar k p).natDegree :=
  hp.2.1.natDegree_map _
end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

lemma same_monic {f g : Polynomial ℂ} (mf : f.Monic) (mg : g.Monic) {a b : ℂ}
    (ne : a ≠ 0) (eq : Polynomial.C a * f = Polynomial.C b * g) : a = b ∧ f = g := by
  have h : a = b := by
    have e := congrArg Polynomial.leadingCoeff eq
    simpa only [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,
      mf.leadingCoeff,mg.leadingCoeff,mul_one] using e
  exact ⟨h,mul_left_cancel₀ (Polynomial.C_ne_zero.mpr ne) (h.symm ▸ eq)⟩

lemma Good.scale (hp : Good p) (z : HomVec k) {c : ℂ} (hc : c ≠ 0) :
    c ^ (splitVar k p).natDegree = c ^ p.totalDegree ∧
    specialized p (c • z) = (specialized p z).scaleRoots c := by
  have h : ((specialized p z).scaleRoots c).Monic := by
    rw [Polynomial.Monic,Polynomial.leadingCoeff_scaleRoots,(hp.monic z).leadingCoeff]
  apply same_monic (hp.monic _) h (pow_ne_zero _ hc)
  apply Polynomial.funext
  intro u
  obtain ⟨t,rfl⟩ : ∃ t : ℂ, u = c*t := ⟨u/c,(mul_div_cancel₀ u hc).symm⟩
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,
    Polynomial.scaleRoots_eval_mul,hp.degree,← front_eval,← front_eval,front_scale,
    Facts.eval_smul hp.1]
  ring

lemma Good.degree_eq (hp : Good p) : (splitVar k p).natDegree = p.totalDegree := by
  have e : (Polynomial.X : Polynomial ℂ) ^ (splitVar k p).natDegree =
      Polynomial.X ^ p.totalDegree := by
    apply punctured_eq
    intro c nc
    rw [Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X]
    exact (hp.scale 0 nc).1
  simpa using congrArg Polynomial.natDegree e

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

lemma homogeneous_eval {q : ConePoly k} {j : ℕ}
    (h : ∀ (z : HomVec k) (c : ℂ), c ≠ 0 → eval (c • z) q = c^j * eval z q) :
    q.IsHomogeneous j := by
  have eq : homogeneousComponent j q = q := by
    apply MvPolynomial.funext
    intro z
    have line_eq : SmallHodge.Descent.Projection.line z q = Polynomial.monomial j (eval z q) := by
      apply punctured_eq
      intro c nc
      rw [line_eval,h z c nc,Polynomial.eval_monomial,mul_comm]
    rw [← line_coeff,line_eq,Polynomial.coeff_monomial]
    simp
  exact eq ▸ homogeneousComponent_isHomogeneous j q

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
open scoped NNReal

lemma Good.bound_cont (hp : Good p) :
    Continuous (fun z : HomVec k => (specialized p z).cauchyBound) := by
  simp only [Polynomial.cauchyBound,hp.degree,fun x => (hp.monic x).leadingCoeff,
    nnnorm_one,div_one]
  simp only [specialized,Polynomial.coeff_map]
  apply Continuous.add _ continuous_const
  exact Continuous.finset_sup_apply (f := fun i z => ‖eval z ((splitVar k p).coeff i)‖₊)
    (fun i _ => (MvPolynomial.continuous_eval _).nnnorm)

lemma Good.bound (hp : Good p) (cp : IsCompact K) :
    ∃ M : ℝ, ∀ z ∈ K, ∀ t, eval (front t z) p = 0 → ‖t‖ ≤ M := by
  obtain ⟨M,hM⟩ := cp.exists_bound_of_continuousOn
    (NNReal.continuous_coe.comp hp.bound_cont).continuousOn
  refine ⟨M,?_⟩
  intro z hz t ht
  rw [front_eval] at ht
  have h : ‖t‖₊ < (specialized p z).cauchyBound :=
    Polynomial.IsRoot.norm_lt_cauchyBound (hp.monic z).ne_zero ht
  exact (show ‖t‖ < ((specialized p z).cauchyBound : ℝ) from h).le.trans
    ((le_abs_self _).trans (hM z hz))

def equation (p : ConePoly (k+1)) (v : HomVec k × ℂ) : ℂ := eval (front v.2 v.1) p

lemma equation_smooth (p : ConePoly (k+1)) (v : HomVec k × ℂ) :
    ContDiffAt ℂ 1 (equation p) v := by
  unfold equation
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact contDiffAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    apply hp.mul
    cases i using Fin.cases <;> simp only [front,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma vertical (p : ConePoly (k+1)) (z : HomVec k) (t : ℂ) :
    fderiv ℂ (equation p) (z,t) (0,1) = (specialized p z).derivative.eval t := by
  have d := (equation_smooth p (z,t)).differentiableAt one_ne_zero
  have a := d.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))
  have b : HasDerivAt (equation p ∘ (fun u : ℂ => (z,u)))
      ((specialized p z).derivative.eval t) t := by
    simpa only [Function.comp_def,equation,front_eval] using (specialized p z).hasDerivAt t
  exact a.unique b

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma Good.card (hp : Good p) (ne : eval z (discriminant p) ≠ 0) :
    (specialized p z).roots.toFinset.card = p.totalDegree := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots ((hp.separable z).mpr ne)),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,hp.degree,hp.degree_eq]

lemma Good.enumerate (hp : Good p) (ne : eval z (discriminant p) ≠ 0) :
    ∃ u : Fin p.totalDegree → ℂ, Function.Injective u ∧
      ∀ i, equation p (z,u i) = 0 := by
  let e := (Finset.equivFinOfCardEq (hp.card ne)).symm
  refine ⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h),?_⟩
  intro i
  have q := (Polynomial.mem_roots (hp.monic z).ne_zero).mp
    (Multiset.mem_toFinset.mp (e i).property)
  rw [equation,front_eval]
  exact q

lemma Good.factor (hp : Good p) (ne : eval z (discriminant p) ≠ 0)
    {u : Fin p.totalDegree → ℂ} (inj : Function.Injective u)
    (roots : ∀ i, equation p (z,u i) = 0) (t : ℂ) :
    equation p (z,t) = ∏ i, (t - u i) := by
  let S := (specialized p z).roots.toFinset
  have hit (i) : u i ∈ S := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (hp.monic z).ne_zero).mpr
    simpa only [equation,front_eval,Polynomial.IsRoot] using roots i
  let e : Fin p.totalDegree ≃ ↥S := Equiv.ofBijective (fun i => ⟨u i,hit i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => inj (congrArg Subtype.val h),by rw [Fintype.card_fin,Fintype.card_coe]; exact (hp.card ne).symm⟩)
  have eq : S.val = (specialized p z).roots :=
    (Multiset.toFinset_val _).trans
      (Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots ((hp.separable z).mpr ne)))
  rw [equation,front_eval,(IsAlgClosed.splits _).eval_eq_prod_roots,
    (hp.monic z).leadingCoeff,one_mul,← eq,← Finset.prod_eq_multiset_prod,
    ← Finset.prod_attach]
  exact (Fintype.prod_equiv e _ (fun j => t - j.val) (fun i => rfl)).symm
variable {g : HChartSpace d → HomVec k}

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {g : HChartSpace d → HomVec k} {T : HChartSpace d → HChartSpace d}

lemma roots_of_product {j : ℕ} {f : ℂ → ℂ} {h : Fin j → ℂ}
    (factor : ∀ t, f t = ∏ i, (t - h i)) (t : ℂ) :
    f t = 0 ↔ ∃ i, h i = t := by
  rw [factor,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,sub_eq_zero,eq_comm]

end SmallHodge.Splitting

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Splitting SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma one_factor (f : Polynomial ℂ) {w : Fin d → ℂ}
    (fac : ∀ t, f.eval t = ∏ i, (t - w i))
    (root : f.eval t = 0) (single : ∀ i j, w i = t → w j = t → i = j) :
    f.derivative.eval t ≠ 0 := by
  obtain ⟨i,hi⟩ := (roots_of_product (f := fun t => f.eval t) fac _).mp root
  let P := fun i => Polynomial.X - Polynomial.C (w i)
  have e : f = ∏ i, P i := by
    apply Polynomial.funext
    intro u
    simp only [Polynomial.eval_prod,P,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,fac]
  rw [e,← Finset.mul_prod_erase _ P (Finset.mem_univ i),Polynomial.derivative_mul]
  simp only [P,Polynomial.derivative_X_sub_C,one_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,hi,sub_self,zero_mul,add_zero,
    Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun e =>
    (Finset.mem_erase.mp hj).1 (single j i e.symm hi)

lemma dense_regular (hp : Good p) (z : HomVec k) :
    z ∈ closure {w | eval w (discriminant p) ≠ 0} := by
  by_contra no
  have ev : (fun x => eval x (discriminant p)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds no] with x hx
    exact not_ne_iff.mp (fun ne => hx (subset_closure ne))
  have h := line_identity isOpen_univ convex_univ
    (differentiable_eval (g := id) differentiableOn_id (discriminant p)) (mem_univ z) ev
  exact hp.2.2 (MvPolynomial.funext fun w => (h (mem_univ w)).trans (map_zero _).symm)

lemma simple_limit (hp : Good p) (root : equation p (z,t) = 0)
    {W : Set ℂ} (tw : W ∈ 𝓝 t)
    (unique : ∀ᶠ y in 𝓝 z, ∀ a ∈ W, ∀ b ∈ W, equation p (y,a) = 0 →
      equation p (y,b) = 0 → a = b) :
    (specialized p z).derivative.eval t ≠ 0 := by
  obtain ⟨y,ne,lim⟩ := mem_closure_iff_seq_limit.mp (dense_regular hp z)
  choose w inj roots using fun j => hp.enumerate (ne j)
  obtain ⟨M,hM⟩ := hp.bound (isCompact_closedBall z 1)
  let B := {v : Fin p.totalDegree → ℂ | ∀ i, v i ∈ closedBall (0 : ℂ) M}
  have cp : IsCompact B := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have ev : ∀ᶠ j in atTop, w j ∈ B := by
    filter_upwards [lim.eventually (closedBall_mem_nhds z one_pos)] with j hj i
    rw [mem_closedBall,dist_zero_right]
    exact hM _ hj _ (roots j i)
  obtain ⟨l,_,φ,hφ,cv⟩ := cp.tendsto_subseq' ev.frequently
  have ly := lim.comp hφ.tendsto_atTop
  refine one_factor _ (w := l) ?_ (by simpa only [SmallHodge.Splitting.equation,front_eval] using root) ?_
  · intro u
    have hg : Tendsto (fun j => (y (φ j),u)) atTop (𝓝 (z,u)) := ly.prodMk_nhds tendsto_const_nhds
    have eq := (equation_smooth p (z,u)).continuousAt.tendsto.comp hg
    rw [← front_eval]
    apply tendsto_nhds_unique eq
    have c : Continuous (fun v : Fin p.totalDegree → ℂ => ∏ i, (u - v i)) :=
      continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply _)
    apply (c.continuousAt.tendsto.comp cv).congr'
    exact Eventually.of_forall fun j => (hp.factor (ne (φ j)) (inj _) (roots _) u).symm
  intro i j hi hj
  have mi := (tendsto_pi_nhds.mp cv i) (hi.symm ▸ tw)
  have mj := (tendsto_pi_nhds.mp cv j) (hj.symm ▸ tw)
  obtain ⟨a,ha,ai,aj⟩ := ((ly.eventually unique).and (Eventually.and mi mj)).exists
  exact inj (φ a) (ha _ ai _ aj (roots _ i) (roots _ j))
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Splitting SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}

lemma irred (sm : SmoothProj n d Y) : Irred Y := by
  refine ⟨sm.2.1.nonempty,?_⟩
  rintro ⟨E,F,ae,af,se,sf,eq⟩
  obtain ⟨p,hp,np⟩ := outside_ideal sm.1 af sf.2
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp se.2
  have op := (SmallNerve.isCompact_of_projAlg ae).isClosed.isOpen_compl
  apply np
  apply vanish_iff.mpr
  apply lift_propagate sm p
  refine ⟨Eᶜ,op,⟨y,hy,ny⟩,?_⟩
  intro w hw z hz ez
  have f := (show w ∈ E ∪ F from eq.symm ▸ hw.1).resolve_left hw.2
  exact vanish_iff.mp hp z ⟨hz,ez.symm ▸ f⟩

lemma image_prime (sm : SmoothProj n d Y) (a : Avoids Y T) (L : HomVec n) :
    ∃ p : ConePoly (d+1), Standard p ∧ target Y (prepend T L) = locus p ∧
      p ∈ vanish (target Y (prepend T L)) := by
  have at' := avoid_prepend a L
  have it := target_irred sm.1 (irred sm) at'
  have al := target_alg sm.1 at'
  have mn : MinimumRows (target Y (prepend T L)) d := by
    apply minimum_rows al it.1
    intro j hj sub
    have le : 2*d ≤ 2*j := Nat.cast_le.mp (((smooth_charts sm).dim_lower sm.2.1.nonempty).trans
      (dim_of_small (small_back sm.1 at' sub)))
    omega
  have ag : Avoids Y (trunc (prepend T L)) := by
    rw [show trunc (prepend T L) = T from funext (prepend_succ T L)]
    exact a
  obtain ⟨p,m,gen⟩ := principal_cone al it (target_tails at' ag) mn
  have np : p ≠ 0 := fun h => m.ne_zero (by rw [h,map_zero])
  exact ⟨p,⟨principal_prime (prime_vanish al it) gen np,principal_homogeneous gen,m⟩,
    principal_locus al gen,(gen p).mpr dvd_rfl⟩
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}

lemma finite_fiber (alg : ProjAlg n Y) (a : Avoids Y T) (w : HomVec d) :
    {u ∈ coneOf Y | rows T u = w}.Finite := by
  classical
  choose p mon root using integral_given_rows alg a
  let S (i) := ((p i).map (eval w)).roots.toFinset
  apply Set.Finite.subset (Set.Finite.pi (t := fun i => (S i : Set ℂ)) (fun i => (S i).finite_toSet))
  intro u h i _
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots ((mon i).map (eval w)).ne_zero).mpr
  rw [Polynomial.IsRoot,Polynomial.eval_map,← h.2]
  exact root i u h.1

def scalar (v : HomVec n) : HomVec n →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj 0).comp (action (d := 0) (fun _ => v))

lemma scalar_swap (v z : HomVec n) : scalar v z = eval v (linearRow z) := by
  rw [eval_linearRow]
  change ∑ i, v i * z i = ∑ i, z i * v i
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma scalar_separate {S : Set (HomVec n)} (fin : S.Finite) (nz : ∀ z ∈ S, z ≠ 0) :
    ∃ L : HomVec n, ∀ z ∈ S, scalar L z ≠ 0 := by
  classical
  have non (z) (hz : z ∈ S) : linearRow z ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (nz z hz)
    intro eq
    have e := congrArg (eval (Pi.single i 1)) eq
    exact hi (by simpa [eval_linearRow,Pi.single_apply] using e)
  let F : ConePoly n := ∏ z ∈ fin.toFinset, linearRow z
  have nF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => non _ (fin.mem_toFinset.mp h)
  obtain ⟨v,_,ne⟩ := direction_ne F nF
  refine ⟨v,?_⟩
  intro z hz
  rw [scalar_swap]
  unfold F at ne
  rw [map_prod] at ne
  exact Finset.prod_ne_zero_iff.mp ne _ (fin.mem_toFinset.mpr hz)

lemma extra_row (alg : ProjAlg n Y) (a : Avoids Y T) (z : HomVec n) (nv : v ≠ 0) :
    ∃ L : HomVec n, scalar L v ≠ 0 ∧
      ∀ u ∈ coneOf Y, rows T u = rows T z → scalar L u = scalar L z → u = z := by
  let S := {u ∈ coneOf Y | rows T u = rows T z} \ {z}
  have fin : S.Finite := (finite_fiber alg a _).sdiff
  obtain ⟨L,hL⟩ := scalar_separate ((fin.image (fun u => u - z)).insert v)
    (by rintro w (rfl|⟨u,h,rfl⟩); exact nv; exact sub_ne_zero.mpr h.2)
  refine ⟨L,hL _ (mem_insert _ _),?_⟩
  intro u hu eu e
  by_contra ne
  exact hL (u-z) (Or.inr ⟨u,⟨⟨hu,eu⟩,ne⟩,rfl⟩) (by rw [map_sub,e,sub_self])

lemma prepend_apply (T : MatrixRows n d) (L z : HomVec n) :
    rows (prepend T L) z = front (scalar L z) (rows T z) := by
  funext j
  cases j using Fin.cases with
  | zero => simp only [SupportDimension.rows,prepend_zero,front,Fin.cons_zero]; rfl
  | succ i => simp only [SupportDimension.rows,prepend_succ,front,Fin.cons_succ]
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)
open Metric

lemma proper_rows (alg : ProjAlg n Y) (a : Avoids Y T) (hz : z ∈ coneOf Y)
    (unique : ∀ u ∈ coneOf Y, rows T u = rows T z → u = z)
    {W : Set (HomVec n)} (hW : W ∈ 𝓝[coneOf Y] z) :
    ∀ᶠ y in 𝓝 (rows T z), ∀ u ∈ coneOf Y, rows T u = y → u ∈ W := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hW
  obtain ⟨M,hM,bd⟩ := projection_bound alg a
  let R := ‖rows T z‖ + 1
  let K := (closedBall (0 : HomVec n) (M * R) ∩ affine Y) ∩ (ball z ε)ᶜ
  have cp : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (closed_affine _)).inter_right isOpen_ball.isClosed_compl
  have miss : rows T z ∉ rows T '' K := by
    rintro ⟨u,hu,eq⟩
    have ne : u ≠ 0 := fun h => a _ hz (eq.symm.trans (by rw [h]; exact map_zero (action T)))
    have e := unique _ (cone_of_affine alg ne hu.1.2) eq
    exact hu.2 (e.symm ▸ mem_ball_self hε)
  have ev : ∀ᶠ y in 𝓝 (rows T z), ‖y‖ < R :=
    (isOpen_lt continuous_norm continuous_const).eventually_mem
      (show rows T z ∈ {y | ‖y‖ < R} from lt_add_one ‖rows T z‖)
  have nc : ∀ᶠ y in 𝓝 (rows T z), y ∉ rows T '' K :=
    (cp.image (rows_continuous T)).isClosed.isOpen_compl.eventually_mem miss
  filter_upwards [ev,nc] with y hy ny u hu eq
  apply hsub
  refine ⟨?_,hu⟩
  by_contra bad
  refine ny ⟨u,⟨⟨?_,affine_of_cone hu⟩,bad⟩,eq⟩
  rw [mem_closedBall,dist_zero_right]
  exact (bd u hu).trans (mul_le_mul_of_nonneg_left (eq.symm ▸ hy.le) hM.le)
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)
open SmallHodge.Splitting
variable {L : HomVec n} {p : ConePoly (d+1)} {y : HomVec d} {t : ℂ}

lemma front_inj {u v : ℂ} {s b : HomVec d} (e : front u s = front v b) :
    u = v ∧ s = b := by
  constructor
  · simpa [front] using congrFun e 0
  · simpa only [front_tails] using congrArg (rows (tails d)) e

lemma row_lift (a : Avoids Y T) (h : target Y (prepend T L) = locus p)
    (ne : y ≠ 0) (e : equation p (y,t) = 0) :
    ∃ u ∈ coneOf Y, rows T u = y ∧ scalar L u = t := by
  have c : front t y ∈ coneOf (target Y (prepend T L)) := by
    rw [h]
    exact ⟨front_ne _ ne,_,front_ne _ ne,rfl,e⟩
  obtain ⟨u,hu,q⟩ := target_cone (avoid_prepend a L) c
  rw [prepend_apply] at q
  exact ⟨u,hu,(front_inj q).2,(front_inj q).1⟩

lemma row_unique (sep : ∀ u ∈ coneOf Y, rows T u = rows T z →
    scalar L u = scalar L z → u = z) :
    ∀ u ∈ coneOf Y, rows (prepend T L) u = rows (prepend T L) z → u = z := by
  intro u hu eq
  rw [prepend_apply,prepend_apply] at eq
  exact sep u hu (front_inj eq).2 (front_inj eq).1

lemma front_cont : Continuous (fun u : HomVec d × ℂ => front u.2 u.1) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa [front] using (continuous_snd : Continuous (fun u : HomVec d × ℂ => u.2))
  | succ i => simpa [front,Function.comp_def] using! ((continuous_apply i).comp
      (continuous_fst : Continuous (fun u : HomVec d × ℂ => u.1)))

lemma simple_from_point (sm : SmoothProj n d Y) (a : Avoids Y T)
    (hx : x ∈ P.U) (tr : transverseAt T P x)
    (sep : ∀ u ∈ coneOf Y, rows T u = rows T (P.g x) →
      scalar L u = scalar L (P.g x) → u = P.g x)
    (hp : Standard p) (h : target Y (prepend T L) = locus p)
    (vp : p ∈ vanish (target Y (prepend T L))) :
    (specialized p (rows T (P.g x))).derivative.eval (scalar L (P.g x)) ≠ 0 := by
  have hz : P.g x ∈ coneOf Y := P.lift.2.2 _ hx
  have av := avoid_prepend a L
  have root := vanish_iff.mp vp _ (target_rep av hz)
  rw [prepend_apply] at root
  obtain ⟨f,ef⟩ := local_linear P hx tr
  let W := {u | f (rows T u) = u}
  have proper := proper_rows sm.1 av hz (row_unique sep) (W := W) ef
  rw [prepend_apply] at proper
  let B := {b : HomVec d × ℂ | ∀ u ∈ coneOf Y, rows (prepend T L) u = front b.2 b.1 → u ∈ W}
  have lim : Tendsto (fun u : HomVec d × ℂ => front u.2 u.1)
      (𝓝 (rows T (P.g x),scalar L (P.g x))) (𝓝 (front (scalar L (P.g x)) (rows T (P.g x)))) :=
    (front_cont (d := d)).continuousAt
  have nb : B ∈ 𝓝 (rows T (P.g x),scalar L (P.g x)) := lim.eventually proper
  obtain ⟨U,hu,V,hv,uv⟩ := mem_nhds_prod_iff.mp nb
  apply simple_limit (good hp) (show equation p (rows T (P.g x), scalar L (P.g x)) = 0 from root) hv
  filter_upwards [hu,eventually_ne_nhds (a _ hz)] with y hy ne
  have eq (t : ℂ) (ht : t ∈ V) (e : equation p (y,t) = 0) : scalar L (f y) = t := by
    obtain ⟨u,wu,eu,tu⟩ := row_lift a h ne e
    have k : f (rows T u) = u :=
      uv (show (y,t) ∈ U ×ˢ V from ⟨hy,ht⟩) u wu (by rw [prepend_apply,eu,tu])
    rw [eu] at k
    rw [k,tu]
  intro r hr s hs er es
  exact (eq r hr er).symm.trans (eq s hs es)
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)
open SmallHodge.Splitting
variable {L : HomVec n} {p : ConePoly (d+1)} {q : ConePoly n}

def value (p : ConePoly n) (u : HomVec n) := eval u p

lemma pull_hom (T : MatrixRows n d) {q : ConePoly d} (hom : q.IsHomogeneous k) :
    (pull T q).IsHomogeneous k := by
  apply homogeneous_eval
  intro z c _
  rw [pull_eval,pull_eval,rows_smul,Facts.eval_smul hom]

lemma pull_der (p : ConePoly (d+1)) (T : MatrixRows n d) (L z : HomVec n) :
    HasFDerivAt (value (pull (prepend T L) p))
      ((fderiv ℂ (equation p) (rows T z, scalar L z)).comp ((action T).prod (scalar L))) z := by
  let D := (action T).prod (scalar L)
  have eq : value (pull (prepend T L) p) = equation p ∘ D := by
    funext u
    rw [value,pull_eval,prepend_apply]
    rfl
  rw [eq]
  exact ((equation_smooth p (D z)).differentiableAt one_ne_zero).hasFDerivAt.comp _ D.hasFDerivAt

lemma radial_vanish (hx : x ∈ P.U) (h : q ∈ vanish Y)
    {D : HomVec n →L[ℂ] ℂ} (der : HasFDerivAt (value q) D (P.g x))
    (u : ℂ × HChartSpace d) : D (tangent P x u) = 0 := by
  have eq : (fun _ : ℂ × HChartSpace d => (0 : ℂ)) =ᶠ[𝓝 (1,x)] (value q ∘ radial P) := by
    have ev : ∀ᶠ v in 𝓝 ((1:ℂ),x), v.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually (eventually_ne_nhds one_ne_zero)
    filter_upwards [ev,continuous_snd.continuousAt.preimage_mem_nhds (P.lift.1.mem_nhds hx)] with v hv hu
    exact (vanish_iff.mp h _ (cone_scale (P.lift.2.2 _ hu) hv)).symm
  have d : HasFDerivAt (value q) D (radial P (1,x)) := by rwa [radial_base]
  have zero := ((d.comp _ (radial_der P hx)).congr_of_eventuallyEq eq).unique
    (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) ((1 : ℂ),x))
  exact DFunLike.congr_fun zero u

theorem detects (sm : SmoothProj n d Y) (sx : SmallSupport n d Y)
    (hx : x ∈ P.U) (non : ∀ u, tangent P x u ≠ v) :
    ∃ (j : ℕ) (q : ConePoly n), q.IsHomogeneous j ∧ q ∈ vanish Y ∧
      fderiv ℂ (value q) (P.g x) v ≠ 0 := by
  obtain ⟨T,a,tr⟩ := choose_rows sx P hx
  obtain ⟨u,hu⟩ := tr.surj (action T v)
  let w := v - tangent P x u
  have nw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm (non u))
  have ew : action T w = 0 := by
    change action T (tangent P x u) = action T v at hu
    rw [show w = v - tangent P x u from rfl,map_sub,hu,sub_self]
  obtain ⟨L,ne,sep⟩ := extra_row sm.1 a (P.g x) nw
  obtain ⟨p,hp,im,pv⟩ := image_prime sm a L
  have simple := simple_from_point P sm a hx tr sep hp im pv
  have mem := (pull_vanish (avoid_prepend a L) p).mpr pv
  have der := pull_der p T L (P.g x)
  refine ⟨p.totalDegree,_,pull_hom _ hp.2.1,mem,?_⟩
  let D := (fderiv ℂ (equation p) (rows T (P.g x),scalar L (P.g x))).comp
    ((action T).prod (scalar L))
  have dz : D (tangent P x u) = 0 := radial_vanish P hx mem der u
  have diff : D v = D w := by change _ = D (v - tangent P x u); rw [map_sub,dz,sub_zero]
  rw [der.fderiv]
  change D v ≠ 0
  rw [diff]
  have pair : ((action T).prod (scalar L)) w = (scalar L w) • ((0 : HomVec d),(1 : ℂ)) := by
    change (action T w,scalar L w) = _
    simp [ew]
  unfold D
  rw [ContinuousLinearMap.comp_apply,pair,map_smul,vertical]
  exact mul_ne_zero ne simple
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
open SmallHodge.Splitting
variable {n d j : ℕ} {Y : Set (HSpace n)} {z v : HomVec n} {p q : ConePoly n}

lemma diff_value (p : ConePoly n) (z : HomVec n) : DifferentiableAt ℂ (value p) z :=
  (differentiable_eval (g := id) (U := Set.univ) differentiableOn_id p).differentiableAt
    (Filter.univ_mem)

lemma der_prod (p q : ConePoly n) (z v : HomVec n) :
    fderiv ℂ (value (p*q)) z v = value p z * fderiv ℂ (value q) z v +
      value q z * fderiv ℂ (value p) z v := by
  rw [show value (p*q) = fun y => value p y * value q y from funext fun y => map_mul (eval y) p q,
    fderiv_fun_mul (diff_value p z) (diff_value q z)]
  simp

lemma der_sum (p q : ConePoly n) (z v : HomVec n) :
    fderiv ℂ (value (p+q)) z v = fderiv ℂ (value p) z v + fderiv ℂ (value q) z v := by
  rw [show value (p+q) = fun y => value p y + value q y from funext fun y => map_add (eval y) p q,
    fderiv_fun_add (diff_value p z) (diff_value q z)]
  rfl

def zeroJet (z v : HomVec n) : Ideal (ConePoly n) where
  carrier := {p | value p z = 0 ∧ fderiv ℂ (value p) z v = 0}
  zero_mem' := by
    change value (0 : ConePoly n) z = 0 ∧ fderiv ℂ (value (0 : ConePoly n)) z v = 0
    rw [show value (0 : ConePoly n) = fun _ => 0 from funext fun y => map_zero (eval y)]
    simp
  add_mem' := by
    rintro a b ⟨h,e⟩ ⟨k,w⟩
    change value (a+b) z = 0 ∧ fderiv ℂ (value (a+b)) z v = 0
    exact ⟨(map_add (eval z) a b).trans (by rw [show eval z a = 0 from h,show eval z b = 0 from k,zero_add]),
      (der_sum a b z v).trans (by rw [e,w,zero_add])⟩
  smul_mem' := by
    rintro a b ⟨h,e⟩
    change value (a*b) z = 0 ∧ fderiv ℂ (value (a*b)) z v = 0
    exact ⟨(map_mul (eval z) a b).trans (by rw [show eval z b = 0 from h,mul_zero]),
      (der_prod a b z v).trans (by rw [h,e,mul_zero,zero_mul,zero_add])⟩

def homogeneousEq (Y : Set (HSpace n)) : Set (ConePoly n) :=
  {q | q ∈ vanish Y ∧ ∃ j, q.IsHomogeneous j}

lemma cuts (al : ProjAlg n Y) (nz : z ≠ 0)
    (h : ∀ q ∈ homogeneousEq Y, value q z = 0) : projPt z ∈ Y := by
  obtain ⟨F,hom,eq⟩ := al
  refine (eq _).mpr ⟨z,nz,rfl,?_⟩
  intro q hq
  apply h q
  refine ⟨vanish_iff.mpr ?_, hom _ hq⟩
  intro u hu
  obtain ⟨a,ha,e,m⟩ := (eq _).mp hu.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hu.1 ha e.symm
  obtain ⟨j,w⟩ := hom q hq
  rw [Facts.eval_smul w,m q hq,mul_zero]

def FullEquations (Y : Set (HSpace n)) (F : Set (ConePoly n)) : Prop :=
  F ⊆ homogeneousEq Y ∧
  (∀ z : HomVec n, z ≠ 0 → (∀ q ∈ F, value q z = 0) → projPt z ∈ Y) ∧
  (∀ z ∈ coneOf Y, ∀ v, (∃ q ∈ homogeneousEq Y, fderiv ℂ (value q) z v ≠ 0) →
    ∃ q ∈ F, fderiv ℂ (value q) z v ≠ 0)

theorem finite_equations (al : ProjAlg n Y) :
    ∃ F : Finset (ConePoly n), FullEquations Y F := by
  have fg : (Ideal.span (homogeneousEq Y)).FG := IsNoetherian.noetherian _
  obtain ⟨F,sub,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (homogeneousEq Y)).mp fg
  have inc (J : Ideal (ConePoly n)) (h : (F : Set (ConePoly n)) ⊆ J) :
      homogeneousEq Y ⊆ J := by
    have le : Ideal.span (homogeneousEq Y) ≤ J := by
      rw [show Ideal.span (homogeneousEq Y) = Ideal.span (F : Set (ConePoly n)) from e]
      exact Ideal.span_le.mpr h
    exact fun _ a => le (Ideal.subset_span a)
  refine ⟨F,sub,?_,?_⟩
  · intro a na h
    have t := inc (RingHom.ker (eval a)) (fun p hp => RingHom.mem_ker.mpr (h p hp))
    exact cuts al na fun p hp => RingHom.mem_ker.mp (t hp)
  rintro a ha b ⟨p,hp,ne⟩
  by_contra! h
  have vanish_at : (F : Set (ConePoly n)) ⊆ zeroJet a b := fun q hq =>
    ⟨vanish_iff.mp (sub hq).1 a ha,h q hq⟩
  have both : value p a = 0 ∧ fderiv ℂ (value p) a b = 0 := inc _ vanish_at hp
  exact ne both.2
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
open SmallHodge.Splitting
variable {n t r M e : ℕ} {Y : Set (HSpace n)} {p q : ConePoly n} {z v : HomVec n}

def enlarge (p : ConePoly n) (i : Fin (n+1)) (r : ℕ) : ConePoly n := X i ^ r * p

lemma enlarge_eval (p : ConePoly n) (i : Fin (n+1)) (r : ℕ) (z : HomVec n) :
    value (enlarge p i r) z = z i ^ r * value p z := by
  simp only [enlarge,value,map_pow,map_mul,eval_X]

lemma enlarge_hom (h : p.IsHomogeneous t) (i : Fin (n+1)) (r : ℕ) :
    (enlarge p i r).IsHomogeneous (r+t) := by
  simpa only [enlarge,one_mul] using ((isHomogeneous_X ℂ i).pow r).mul h

lemma enlarge_detect (i : Fin (n+1)) (r : ℕ) (h : p ∈ vanish Y) (hz : z ∈ coneOf Y)
    (hi : z i ≠ 0) (ne : fderiv ℂ (value p) z v ≠ 0) :
    fderiv ℂ (value (enlarge p i r)) z v ≠ 0 := by
  rw [enlarge,der_prod,show value p z = 0 from vanish_iff.mp h z hz,zero_mul,add_zero]
  exact mul_ne_zero (by simpa only [value,map_pow,eval_X] using pow_ne_zero r hi) ne

theorem degree_equations (al : ProjAlg n Y) (he : 0 < e) :
    ∃ (m c : ℕ) (F : Fin c → ConePoly n), 0 < m ∧ (∀ i, (F i).IsHomogeneous (e*m)) ∧
      FullEquations Y (Set.range F) := by
  classical
  obtain ⟨S,hs⟩ := finite_equations al
  choose j hj using fun i : S => (hs.1 i.property).2
  let m := Finset.univ.sup j + 1
  have hm : 0 < m := Nat.succ_pos _
  have bound (i : S) : j i ≤ e*m :=
    le_trans (le_trans (Finset.le_sup (f := j) (Finset.mem_univ i)) (Nat.le_succ _))
      (Nat.le_mul_of_pos_left _ he)
  let r (i : S) := e*m - j i
  let I := (↥S) × Fin (n+1)
  let h := (Fintype.equivFin I).symm
  let f (i : I) := enlarge i.1.val i.2 (r i.1)
  have hom (i : I) : (f i).IsHomogeneous (e*m) := by
    have a := enlarge_hom (hj i.1) i.2 (r i.1)
    rwa [show r i.1 + j i.1 = e*m from Nat.sub_add_cancel (bound _)] at a
  refine ⟨m,_,f ∘ h,hm,fun i => hom (h i),?_⟩
  have present (a : S) (b : Fin (n+1)) : enlarge a.val b (r a) ∈ range (f ∘ h) :=
    ⟨h.symm (a,b),by rw [Function.comp_apply,h.apply_symm_apply]⟩
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨vanish_iff.mpr ?_,_,hom (h i)⟩
    intro u hu
    have w := vanish_iff.mp (hs.1 (h i).1.property).1 u hu
    change value (f (h i)) u = 0
    rw [show f (h i) = enlarge (h i).1.val (h i).2 (r (h i).1) from rfl,
      enlarge_eval,show value (h i).1.val u = 0 from w,mul_zero]
  · intro a na test
    obtain ⟨b,hb⟩ := Function.ne_iff.mp na
    apply hs.2.1 a na
    intro p hp
    let i : S := ⟨p,hp⟩
    have eq := test _ (present i b)
    rw [enlarge_eval] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hb)
  intro a ha w test
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ha.1
  obtain ⟨p,hp,ne⟩ := hs.2.2 a ha w test
  let i : S := ⟨p,hp⟩
  exact ⟨_,present i b,enlarge_detect b (r i) (hs.1 hp).1 ha hb ne⟩
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {n d e : ℕ} {Y : Set (HSpace n)}

theorem regular_equations (sm : SmoothProj n d Y) (he : 0 < e) :
    ∃ (m c : ℕ) (F : Fin c → ConePoly n), 0 < m ∧
      (∀ i, (F i).IsHomogeneous (e*m)) ∧
      (∀ z : HomVec n, z ≠ 0 → (projPt z ∈ Y ↔ ∀ i, value (F i) z = 0)) ∧
      (∀ (P : LiftChart Y d) (x), x ∈ P.U → ∀ v : HomVec n,
        (∀ i, fderiv ℂ (value (F i)) (P.g x) v = 0) ↔
          ∃ w : ℂ × HChartSpace d, tangent P x w = v) := by
  obtain ⟨m,c,F,pos,hom,h⟩ := degree_equations sm.1 he
  have van (i : Fin c) : F i ∈ vanish Y := (h.1 (mem_range_self i)).1
  refine ⟨m,c,F,pos,hom,?_,?_⟩
  · intro z hz
    constructor
    · intro hy i
      exact vanish_iff.mp (van i) z ⟨hz,hy⟩
    · intro test
      apply h.2.1 z hz
      rintro _ ⟨i,rfl⟩
      exact test i
  intro P x hx v
  constructor
  · intro allzero
    by_contra! non
    obtain ⟨j,q,hq,mem,ne⟩ :=
      detects P sm ((smooth_charts sm).small sm.1) hx non
    obtain ⟨_,⟨i,rfl⟩,bad⟩ := h.2.2 (P.g x) (P.lift.2.2 _ hx) v
      ⟨q,⟨mem,j,hq⟩,ne⟩
    exact bad (allzero i)
  · rintro ⟨w,rfl⟩ i
    exact radial_vanish P hx (van i) (diff_value (F i) _).hasFDerivAt w
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n d r e c : ℕ} {Y B : Set (HSpace n)} {z : HomVec n}

lemma pointed (sm : SmoothProj n d Y) (hz : z ∈ coneOf Y) :
    ∃ (Q : LiftChart Y d) (w : HChartSpace d), w ∈ Q.U ∧ Q.g w = z := by
  obtain ⟨P,m⟩ := smooth_charts sm _ hz.2
  obtain ⟨hw,eq⟩ := P.coordinate ⟨hz.2,m⟩
  obtain ⟨a,na,ea⟩ := Facts.exists_smul_of_projPt_eq hz.1 (P.lift.2.2 _ hw).1 eq.symm
  let g := fun y => a • P.g y
  have ep : (fun t => projPt (g t)) = fun t => projPt (P.g t) :=
    funext fun t => projPt_smul _ na
  have lift : HolLiftInto Y P.U g := by
    refine ⟨P.lift.1,(differentiableOn_const a).smul P.lift.2.1,?_⟩
    intro y hy
    exact ⟨smul_ne_zero na (P.lift.2.2 _ hy).1,
      (congrFun ep y).symm ▸ (P.lift.2.2 _ hy).2⟩
  let Q : LiftChart Y d :=
    ⟨P.U,P.V,g,P.h,lift,P.op,by rw [ep]; exact P.image,P.cont,
      fun y hy => (congrArg P.h (congrFun ep y)).trans (P.ret y hy),
      fun y hy => by rw [ep]; exact P.inj y hy⟩
  exact ⟨Q,_,hw,ea.symm⟩

lemma tangent_rank {P : LiftChart Y d} {x : HChartSpace d} (hx : x ∈ P.U) :
    Module.finrank ℂ (tangent P x).toLinearMap.range = d + 1 := by
  have inj : Function.Injective (tangent P x) := augmented_injective (P.lift.2.2 _ hx).1
    (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)) (P.inj _ hx)
  rw [LinearMap.finrank_range_of_inj (f := (tangent P x).toLinearMap) inj]
  simp [Module.finrank_prod,HChartSpace,add_comm]

def RegularOn (Y : Set (HSpace n)) (d : ℕ) (F : Fin c → ConePoly n) : Prop :=
  ∀ (P : LiftChart Y d) (x), x ∈ P.U → ∀ v : HomVec n,
    (∀ i, fderiv ℂ (value (F i)) (P.g x) v = 0) ↔
      ∃ w : ℂ × HChartSpace d, tangent P x w = v

end SmallHodge.Normal
end

-- Adapted from @longvvy #363294 and @William7743 via @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H3.R1.H1.lean
namespace BertiniGeometry

open OMA.S_wp_hodge_conjecture
open Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

/-- Smoothness order `C^∞` in `WithTop ℕ∞`. -/
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)
/-! ### Section 1D: Multivariable holomorphic smoothness (`DifferentiableOn ℂ → ContDiffOn ℝ CInf`) -/

lemma circleIntegral_dslope_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    deriv f 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (f (Complex.exp (θ * Complex.I)) - f 0) := by
  have hcb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR
  have h0_mem_R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [show (0 : ℝ) < R by linarith]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hc_dslope : ContinuousOn (dslope f 0) (Metric.closedBall 0 1) := by
    rw [continuousOn_dslope (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)]
    exact ⟨hf.continuousOn.mono hcb, hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem_R)⟩
  have hd_dslope : ∀ x ∈ Metric.ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ (dslope f 0) x := by
    intro x hx
    exact (differentiableAt_dslope_of_ne hx.2).mpr
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb (Metric.ball_subset_closedBall hx.1))))
  have hcif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (Set.countable_singleton (0 : ℂ)) h0_mem hc_dslope hd_dslope
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv : deriv f 0 = dslope f 0 0 := (dslope_same f 0).symm
  rw [hderiv]
  calc
    dslope f 0 0
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) • dslope f 0 0) := by
          rw [inv_smul_smul₀ hpi]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • dslope f 0 z := by
          rw [hcif]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (f (Complex.exp (θ * Complex.I)) - f 0) := by
          congr 1
          simp only [circleIntegral, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
            deriv_circleMap]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hexp : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
          rw [dslope_of_ne _ hexp, slope_def_module, sub_zero, smul_smul, smul_smul]
          congr 1
          rw [Complex.exp_neg]
          field_simp [hexp]

lemma differentiableOn_complex_fderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fderiv ℂ g) U := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  have h3r : Metric.closedBall x₀ (3 * r) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have : dist z x₀ ≤ 3 * r := hz
    linarith [show 3 * r < ρ by dsimp [r]; linarith]
  have hcomp : IsCompact (Metric.closedBall x₀ (3 * r)) := isCompact_closedBall x₀ (3 * r)
  have hg_cont : ContinuousOn g (Metric.closedBall x₀ (3 * r)) := hg.continuousOn.mono h3r
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let B : ℝ := max M 0
  have hB : ∀ z ∈ Metric.closedBall x₀ (3 * r), ‖g z‖ ≤ B := fun z hz =>
    (hM z hz).trans (le_max_left M 0)
  have hformula : ∀ y ∈ Metric.closedBall x₀ (2 * r), ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      fderiv ℂ g y v =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • v) - g y) := by
    intro y hy v hv
    let φ : ℂ → Fin d → ℂ := fun w => y + w • v
    have hφ_maps : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2), φ w ∈ U := by
      intro w hw
      apply h3r
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw' : ‖w‖ < 3 / 2 := by simpa using hw
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
      calc ‖y + w • v - x₀‖ = ‖(y - x₀) + w • v‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ 2 * r + (3 / 2) * (r / 2) := by gcongr
        _ ≤ 3 * r := by linarith
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const y).add (differentiable_id.smul_const v)
    have hcomp_diff : DifferentiableOn ℂ (g ∘ φ) (Metric.ball 0 (3 / 2)) :=
      hg.comp hφ_diff.differentiableOn hφ_maps
    have h0U : y ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hderiv_eq : deriv (g ∘ φ) 0 = fderiv ℂ g y v := by
      have hg_at : HasFDerivAt g (fderiv ℂ g y) (φ 0) := by
        simpa [φ] using (hg.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
      have hφ_at : HasDerivAt φ v 0 := by
        simpa [φ] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
      exact (hg_at.comp_hasDerivAt 0 hφ_at).deriv
    rw [← hderiv_eq]
    simpa [φ] using circleIntegral_dslope_deriv (show (1 : ℝ) < 3 / 2 by norm_num) hcomp_diff
  have hfderiv_bound : ∀ y ∈ Metric.closedBall x₀ (2 * r),
      ‖fderiv ℂ g y‖ ≤ (4 * B) / r := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    let w : Fin d → ℂ := (c : ℂ) • v
    have hwn : ‖w‖ ≤ r / 2 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, c]
      rw [div_mul_cancel₀ _ hvn.ne']
    have hfw := hformula y hy w hwn
    have hnorm_fw : ‖fderiv ℂ g y w‖ ≤ 2 * B := by
      rw [hfw, norm_smul, norm_inv]
      have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hint_le : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖ ≤
          (2 * B) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
        have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
          rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_mul]
        have hy3 : y ∈ Metric.closedBall x₀ (3 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        have hyw3 : y + Complex.exp (θ * Complex.I) • w ∈ Metric.closedBall x₀ (3 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
          have he2 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          calc ‖y + Complex.exp (θ * Complex.I) • w - x₀‖
              = ‖(y - x₀) + Complex.exp (θ * Complex.I) • w‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I) • w‖ := norm_add_le _ _
            _ = ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖w‖ := by rw [norm_smul]
            _ ≤ 2 * r + 1 * (r / 2) := by rw [he2]; gcongr
            _ ≤ 3 * r := by linarith
        calc ‖g (y + Complex.exp (θ * Complex.I) • w) - g y‖
            ≤ ‖g (y + Complex.exp (θ * Complex.I) • w)‖ + ‖g y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB _ hyw3) (hB _ hy3)
          _ = 2 * B := by ring
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [habs] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * B * (2 * Real.pi)) := by gcongr
        _ = 2 * B := by field_simp [Real.pi_ne_zero]
    have hscale : ‖fderiv ℂ g y w‖ = c * ‖fderiv ℂ g y v‖ := by
      rw [show fderiv ℂ g y w = (c : ℂ) • fderiv ℂ g y v from map_smul _ _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [hscale] at hnorm_fw
    have : ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := (le_div_iff₀' hc).mpr hnorm_fw
    calc ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := this
      _ = 4 * B / r * ‖v‖ := by dsimp [c]; field_simp [hr.ne', hvn.ne']; ring
  have hdiff_v : ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v hv
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let K : (Fin d → ℂ) → ℝ → F := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (g (x + Complex.exp (θ * Complex.I) • v) - g x)
    let K' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] F) := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x)
    have hmem_cb : ∀ x ∈ Metric.ball x₀ r, ∀ θ : ℝ,
        x + Complex.exp (θ * Complex.I) • v ∈ Metric.closedBall x₀ (2 * r) := by
      intro x hx θ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      calc ‖x + Complex.exp (θ * Complex.I) • v - x₀‖
          = ‖(x - x₀) + Complex.exp (θ * Complex.I) • v‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I) • v‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ r + 1 * (r / 2) := by rw [he]; linarith
        _ ≤ 2 * r := by linarith
    have hK_diff : ∀ θ : ℝ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (K · θ) (K' x θ) x := by
      intro θ x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      have hx_U : x ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hx_cb)
      have hxv_U : x + Complex.exp (θ * Complex.I) • v ∈ U :=
        h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      have hd1 : HasFDerivAt (fun y => g (y + Complex.exp (θ * Complex.I) • v))
          (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)) x := by
        have h1 : HasFDerivAt g (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v))
            (x + Complex.exp (θ * Complex.I) • v) :=
          (hg.differentiableAt (hU.mem_nhds hxv_U)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Fin d → ℂ => y + Complex.exp (θ * Complex.I) • v)
            (ContinuousLinearMap.id ℂ (Fin d → ℂ)) x :=
          (hasFDerivAt_id (𝕜 := ℂ) x).add_const (Complex.exp (θ * Complex.I) • v)
        simpa [Function.comp_def] using h1.comp x h2
      have hd2 : HasFDerivAt g (fderiv ℂ g x) x :=
        (hg.differentiableAt (hU.mem_nhds hx_U)).hasFDerivAt
      exact (hd1.sub hd2).const_smul (Complex.exp (-(θ * Complex.I)) * Complex.I)
    have hK_cont : ∀ x ∈ Metric.ball x₀ r, Continuous (K x) := by
      intro x hx
      have hc1 : Continuous (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) := by
        fun_prop
      have hc2 : Continuous (fun θ : ℝ => g (x + Complex.exp (θ * Complex.I) • v)) := by
        refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        exact h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      exact hc1.smul (hc2.sub continuous_const)
    have hK'_meas : AEStronglyMeasurable (K' x₀) μ := by
      have hpoint : ∀ w : Fin d → ℂ, StronglyMeasurable
          (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) := by
        intro w
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / r)
        let seq' : ℕ → ℝ → F := fun m θ =>
          (((m + N + 1 : ℕ) : ℂ)) •
            (g (x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w) -
             g (x₀ + Complex.exp (θ * Complex.I) • v))
        refine stronglyMeasurable_of_tendsto atTop (f := seq') (fun m => ?_)
          (tendsto_pi_nhds.mpr fun θ => ?_)
        · have hcont_m : Continuous (seq' m) := by
            dsimp [seq']
            refine Continuous.const_smul ?_ _
            refine Continuous.sub ?_ ?_
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              apply h3r
              rw [Metric.mem_closedBall, dist_eq_norm]
              have h1 : ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ ≤ 2 * r := by
                simpa [dist_eq_norm] using hmem_cb x₀ (Metric.mem_ball_self hr) θ
              have hstep : ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ ≤ r := by
                rw [norm_smul, norm_inv, Complex.norm_natCast]
                have hmN : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by positivity
                rw [inv_mul_le_iff₀ hmN]
                have hwr : ‖w‖ < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
                have hNle : (N : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + N + 1)
                nlinarith
              calc ‖x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w - x₀‖
                  = ‖(x₀ + Complex.exp (θ * Complex.I) • v - x₀) + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ := by
                      congr 1; abel
                _ ≤ ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ + ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ :=
                      norm_add_le _ _
                _ ≤ 2 * r + r := add_le_add h1 hstep
                _ = 3 * r := by ring
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              exact h3r (Metric.closedBall_subset_closedBall (by linarith)
                (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          exact hcont_m.stronglyMeasurable
        · have hyU : x₀ + Complex.exp (θ * Complex.I) • v ∈ U :=
            h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          have hd := (hg.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℂ => g (x₀ + Complex.exp (θ * Complex.I) • v + t • w))
              (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) 0 := by
            have h2 : HasDerivAt (fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add
                (x₀ + Complex.exp (θ * Complex.I) • v)
            have hd' : HasFDerivAt g (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v))
                ((fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) 0) := by
              simpa using hd
            exact hd'.comp_hasDerivAt 0 h2
          have ht0 : Tendsto (fun m : ℕ => ((((m + N + 1 : ℕ) : ℂ))⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            constructor
            · have hnat : Tendsto (fun m : ℕ => m + N + 1) atTop atTop := by
                simpa [add_assoc] using tendsto_add_atTop_nat (N + 1)
              have hreal : Tendsto (fun m : ℕ => (((m + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnat)
              have hcomp : Tendsto (fun m : ℕ => Complex.ofReal (((m + N + 1 : ℕ) : ℝ)⁻¹))
                  atTop (𝓝 (Complex.ofReal 0)) :=
                (Complex.continuous_ofReal.tendsto 0).comp hreal
              simpa [Complex.ofReal_inv] using hcomp
            · exact Eventually.of_forall fun m => by
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
                omega
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hline).comp ht0
          refine hlim.congr fun m => ?_
          simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv,
            zero_smul, add_zero, seq']
      have hclm_eq : (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) =
          fun θ : ℝ => ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
            (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) (Pi.single j (1 : ℂ))) := by
        ext θ w
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply]
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hsm1 : StronglyMeasurable (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) := by
        rw [hclm_eq]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        have hcont_sm : Continuous (fun y : F =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight y) :=
          (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).continuous
        exact hcont_sm.comp_stronglyMeasurable (hpoint (Pi.single j 1))
      have hsm_coeff : StronglyMeasurable (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) :=
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I).stronglyMeasurable
      exact (hsm_coeff.smul (hsm1.sub stronglyMeasurable_const)).aestronglyMeasurable
    have hK'_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball x₀ r, ‖K' x θ‖ ≤ 2 * ((4 * B) / r) := by
      refine Eventually.of_forall fun θ x hx => ?_
      dsimp [K']
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
      have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
        rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul]
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      calc ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x‖
          ≤ ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)‖ + ‖fderiv ℂ g x‖ := norm_sub_le _ _
        _ ≤ (4 * B) / r + (4 * B) / r :=
            add_le_add (hfderiv_bound _ (hmem_cb x hx θ)) (hfderiv_bound _ hx_cb)
        _ = 2 * ((4 * B) / r) := by ring
    have hIoc_fin : μ Set.univ < ⊤ := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
    have hderiv_int : HasFDerivAt (fun x => ∫ θ, K x θ ∂μ) (∫ θ, K' x₀ θ ∂μ) x₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx =>
          (hK_cont x hx).aestronglyMeasurable)
        ((hK_cont x₀ (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        hK'_meas hK'_bound (integrable_const _) (Eventually.of_forall hK_diff)
    have heq_nhds : (fun x => fderiv ℂ g x v) =ᶠ[𝓝 x₀]
        fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ, K x θ ∂μ := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      rw [hformula x hx_cb v hv, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (hderiv_int.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt.congr_of_eventuallyEq
      heq_nhds
  have hdiff_all_v : ∀ v : Fin d → ℂ, DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    have hwn : ‖(c : ℂ) • v‖ ≤ r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hvn.ne']
    have hdv := hdiff_v ((c : ℂ) • v) hwn
    have hfeq : (fun x => fderiv ℂ g x v) = fun x => ((c : ℂ)⁻¹) • fderiv ℂ g x ((c : ℂ) • v) := by
      ext x
      rw [map_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rw [hfeq]
    exact hdv.const_smul _
  have hclm_eq : fderiv ℂ g = fun x =>
      ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (fderiv ℂ g x (Pi.single j (1 : ℂ))) := by
    ext x w
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hdiff_at : DifferentiableAt ℂ (fderiv ℂ g) x₀ := by
    rw [hclm_eq]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).differentiableAt.comp x₀
      (hdiff_all_v (Pi.single j 1))
  exact hdiff_at.differentiableWithinAt

lemma differentiableOn_complex_contDiffOn_nat {d : ℕ} (r : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F},
      IsOpen U → DifferentiableOn ℂ g U → ContDiffOn ℂ r g U := by
  induction r with
  | zero =>
    intro F _ _ _ U g _ hg
    exact contDiffOn_zero.mpr hg.continuousOn
  | succ r ih =>
    intro F _ _ _ U g hU hg
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨hg, ?_, ?_⟩
    · simp
    · have hf : ContDiffOn ℂ r (fderiv ℂ g) U :=
        ih hU (differentiableOn_complex_fderiv hU hg)
      refine hf.congr fun x hx => ?_
      exact fderivWithin_of_isOpen hU hx

end BertiniGeometry

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

def holRayPath (x v : Fin d → ℂ) (z : ℂ) := x + z • v

lemma holRayPath_deriv (x v : Fin d → ℂ) (z : ℂ) :
    HasDerivAt (holRayPath x v) v z := by
  have h := HasDerivAt.const_add x ((hasDerivAt_id z).smul_const v)
  rw [one_smul] at h
  exact h

lemma hol_iterated_diff (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (hx : x ∈ U)
    (n : ℕ) : DifferentiableAt ℂ (iteratedFDeriv ℂ n f) x :=
  ((differentiableOn_complex_contDiffOn_nat (n+1) op hf).contDiffAt
    (op.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)

theorem ray_jet (op : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : ℂ} (hz : holRayPath x v z ∈ U) (n : ℕ) :
    iteratedDeriv n (f ∘ holRayPath x v) z =
      iteratedFDeriv ℂ n f (holRayPath x v z) (fun _ => v) := by
  induction n generalizing z with
  | zero => rw [iteratedDeriv_zero,iteratedFDeriv_zero_apply]; rfl
  | succ n ih =>
    have e : iteratedDeriv n (f ∘ holRayPath x v) =ᶠ[𝓝 z]
        fun w => iteratedFDeriv ℂ n f (holRayPath x v w) (fun _ => v) := by
      filter_upwards [(holRayPath_deriv x v z).continuousAt (op.mem_nhds hz)] with w hw
      exact ih hw
    rw [iteratedDeriv_succ,e.deriv_eq,iteratedFDeriv_succ_apply_left]
    let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) F (fun _ => v)
    have a := (hol_iterated_diff op hf hz n).hasFDerivAt.comp_hasDerivAt z (holRayPath_deriv x v z)
    exact (L.hasFDerivAt.comp_hasDerivAt z a).deriv

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

omit [CompleteSpace F] in
lemma hol_first (pr : 0 < r) (pm : 0 ≤ M)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bd : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ M / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
  intro v hv
  have sub : MapsTo (holRayPath x v) (closedBall 0 r) (closedBall x r) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub,holRayPath,add_sub_cancel_left,norm_smul,hv,mul_one]
    rwa [mem_closedBall,dist_zero_right] at hz
  have hd : DifferentiableOn ℂ (f ∘ holRayPath x v) (closedBall 0 r) :=
    fun z hz => ((hf _ (sub hz)).comp z (holRayPath_deriv x v z).differentiableAt).differentiableWithinAt
  have a := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr
    (hd.diffContOnCl_ball Subset.rfl) (fun z hz => bd _ (sub (sphere_subset_closedBall hz)))
  have d := ((hf _ (sub (mem_closedBall_self pr.le))).hasFDerivAt.comp_hasDerivAt 0
    (holRayPath_deriv x v 0)).deriv
  rw [d] at a
  simpa [holRayPath] using a

theorem hol_height (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (pr : 0 < r)
    (pm : 0 ≤ M) (n : ℕ) (sub : closedBall x (n*r) ⊆ U)
    (bd : ∀ y ∈ closedBall x (n*r), ‖f y‖ ≤ M) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ M / r^n := by
  induction n generalizing x with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,div_one]
    exact bd x (mem_closedBall_self (by simp))
  | succ n ih =>
    have incl (y : Fin d → ℂ) (hy : y ∈ closedBall x r) :
        closedBall y (n*r) ⊆ closedBall x ((↑(n+1:ℕ):ℝ)*r) := by
      intro z hz
      rw [mem_closedBall] at hy hz ⊢
      push_cast
      linarith [dist_triangle z y x]
    rw [← norm_fderiv_iteratedFDeriv,pow_succ,div_mul_eq_div_div]
    refine hol_first pr (by positivity) ?_ ?_
    · intro y hy
      exact hol_iterated_diff op hf (sub (incl y hy (mem_closedBall_self (by positivity)))) n
    · intro y hy
      exact ih ((incl y hy).trans sub) (fun z hz => bd z (incl y hy hz))

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

def holCoefficients (f : (Fin d → ℂ) → F) (x : Fin d → ℂ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

theorem hol_sum (op : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (sub : ball x r ⊆ U) (hv : 2 * ‖v‖ < r) :
    HasSum (fun n => holCoefficients f x n (fun _ => v)) (f (x+v)) := by
  have into : MapsTo (holRayPath x v) (closedBall 0 ((2:ℝ≥0):ℝ)) U := by
    intro z hz
    have bz : ‖z‖ ≤ 2 := by simpa [mem_closedBall] using hz
    refine sub ?_
    rw [mem_ball,dist_eq_norm_sub,holRayPath,add_sub_cancel_left,norm_smul]
    exact (mul_le_mul_of_nonneg_right bz (norm_nonneg _)).trans_lt hv
  have hd : DifferentiableOn ℂ (f ∘ holRayPath x v) (closedBall 0 ((2:ℝ≥0):ℝ)) :=
    hf.comp (fun z _ => (holRayPath_deriv x v z).differentiableAt.differentiableWithinAt) into
  have one : (1:ℂ) ∈ eball 0 ((2:ℝ≥0):ENNReal) := by
    rw [Metric.eball_coe]
    norm_num [mem_ball]
  have zero : holRayPath x v 0 ∈ U := into (mem_closedBall_self (by positivity))
  have h := (hd.hasFPowerSeriesOnBall (by norm_num)).hasSum_iteratedFDeriv one
  have eq (n : ℕ) : (iteratedFDeriv ℂ n (f ∘ holRayPath x v) 0) (fun _ => (1:ℂ)) =
      iteratedFDeriv ℂ n f x (fun _ => v) := by
    rw [← iteratedDeriv_eq_iteratedFDeriv,ray_jet op hf zero]
    simp [holRayPath]
  simp_rw [eq] at h
  simpa only [holCoefficients,smul_apply,Function.comp_apply,
    holRayPath,zero_add,one_smul] using h

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

variable {t R M : ℝ} {n : ℕ}

lemma hol_factor (n : ℕ) : (n:ℝ)^n / (n.factorial:ℝ) ≤ (Real.exp 1)^n := by
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) _

lemma hol_estimate (pm : 0 ≤ M) (pr : 0 < R) (pt : 0 ≤ t) (le : t ≤ R / Real.exp 1)
    (n : ℕ) :
    ((n.factorial:ℝ)⁻¹ * (M / (R / n)^n)) * t^n ≤ M := by
  have h : Real.exp 1 * (t / R) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ pr,one_mul,mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp le
  calc
    _ = M * ((n:ℝ)^n / (n.factorial:ℝ)) * (t / R)^n := by
      rw [div_pow,div_pow]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    _ ≤ M * (Real.exp 1)^n * (t / R)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hol_factor n) pm) (by positivity)
    _ = M * (Real.exp 1 * (t / R))^n := by rw [mul_pow,mul_assoc]
    _ ≤ M := mul_le_of_le_one_right pm (pow_le_one₀ (by positivity) h)

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

lemma hol_radius (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (pr : 0 < r)
    (sub : closedBall x r ⊆ U) (pm : 0 ≤ M)
    (bd : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    {t : ℝ≥0} (le : (t:ℝ) ≤ r / Real.exp 1) :
    (t:ENNReal) ≤ (holCoefficients f x).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ M
  intro n
  unfold holCoefficients
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  by_cases hn : n = 0
  · subst n
    simpa [norm_iteratedFDeriv_zero] using bd x (mem_closedBall_self pr.le)
  have pn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (n:ℝ) * (r / n) = r := by field_simp
  have b := hol_height (x:=x) op hf (div_pos pr pn) pm n (by rwa [e]) (by rwa [e])
  refine le_trans ?_ (hol_estimate pm pr t.2 le n)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

theorem hol_analytic (op : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro x hx
  obtain ⟨R,pR,s⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  let r := R/2
  have pr : 0 < r := by unfold r; positivity
  have sub : closedBall x r ⊆ U := (closedBall_subset_ball (by unfold r; linarith)).trans s
  obtain ⟨M,b⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hf.continuousOn.mono sub)
  have pm := (norm_nonneg _).trans (b x (mem_closedBall_self pr.le))
  let t : ℝ≥0 := ⟨min (r/2) (r / Real.exp 1),by positivity⟩
  have lo : (t:ℝ) ≤ r / Real.exp 1 := min_le_right _ _
  have pt : 0 < t := NNReal.coe_pos.mp (show 0 < min (r/2) (r / Real.exp 1) by positivity)
  refine ⟨holCoefficients f x,t,hol_radius op hf pr sub pm b lo,by exact_mod_cast pt,?_⟩
  intro v hv
  rw [Metric.eball_coe,mem_ball,dist_zero_right] at hv
  exact hol_sum op hf (ball_subset_closedBall.trans sub) (by
    linarith [show (t:ℝ) ≤ r/2 from min_le_left _ _])

end
end RouteEight.TaylorRead

noncomputable section
namespace CentralPatch
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Filter Set
open SmallHodge SmallHodge.Normal
open scoped Topology ContDiff

variable {n j : ℕ} {Y : Set (HSpace n)}
variable {P : LiftChart Y j} {w : HChartSpace j} {i : Fin (n+1)}

lemma projection (hw : w ∈ P.U) (hi : P.g w i = 1) :
    ∃ L : HomVec n →L[ℂ] HChartSpace j,
    Function.Bijective (((ContinuousLinearMap.proj i).prod L).comp (tangent P w)) := by
  have inj : Function.Injective (tangent P w) := augmented_injective (P.lift.2.2 _ hw).1
    (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hw)) (P.inj _ hw)
  obtain ⟨R,hr⟩ := (tangent P w).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  let L := (ContinuousLinearMap.snd ℂ ℂ (HChartSpace j)).comp R.toContinuousLinearMap
  let T := ((ContinuousLinearMap.proj i).prod L).comp (tangent P w)
  have ht : Function.Injective T := by
    apply (LinearMap.ker_eq_bot (f := T.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change ((tangent P w v) i, (R (tangent P w v)).2) = ((0 : ℂ), (0 : HChartSpace j)) at hv
    have he : R (tangent P w v) = v := DFunLike.congr_fun hr v
    have v2 : v.2 = 0 := (congrArg Prod.snd he).symm.trans (congrArg Prod.snd hv)
    have v1 : (tangent P w v) i = 0 := congrArg Prod.fst hv
    simp only [tangent,augmented_apply,v2,map_zero,add_zero,Pi.smul_apply,hi,smul_eq_mul,mul_one] at v1
    exact Prod.ext v1 v2
  exact ⟨L,ht,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=T.toLinearMap) rfl).mp ht⟩

lemma parameters (hw : w ∈ P.U) (hi : P.g w i = 1) :
    ∃ (L : HomVec n →L[ℂ] HChartSpace j) (g : HChartSpace j → HomVec n),
    g 0 = P.g w ∧ ContDiffAt ℂ 1 g 0 ∧
    (∀ᶠ z in 𝓝 0, g z i = 1 ∧ projPt (g z) ∈ Y ∧ L (g z) - L (P.g w) = z) ∧
    ∀ v, (∃ h, tangent P w h = v) → v i = 0 → L v = 0 → v = 0 := by
  obtain ⟨L,bij⟩ := projection hw hi
  let A := (ContinuousLinearMap.proj i).prod L
  let T := A.comp (tangent P w)
  let E := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2)
  have sm : ContDiffAt ℂ 1 (radial P) ((1 : ℂ),w) :=
    contDiffAt_fst.smul ((complex_c1 P.lift.1 P.lift.2.1 hw).comp _ contDiffAt_snd)
  obtain ⟨f,hf,sf,right,_⟩ := inverse_patch (e:=E) (A.contDiff.contDiffAt.comp _ sm)
    (A.hasFDerivAt.comp _ (radial_der P hw))
  let H : HChartSpace j → ℂ × HChartSpace j := fun z => (1, z + L (P.g w))
  have hz : H 0 = A (radial P (1,w)) := by
    rw [radial_base]
    exact Prod.ext hi.symm (zero_add _)
  have sh : ContDiffAt ℂ 1 H 0 := contDiffAt_const.prodMk (contDiffAt_id.add contDiffAt_const)
  have hf0 : (f ∘ H) 0 = (1,w) := by rw [Function.comp_apply,hz];exact hf
  have scomp : ContDiffAt ℂ 1 (f ∘ H) 0 := (show ContDiffAt ℂ 1 f (H 0) from hz.symm ▸ sf).comp _ sh
  let g := radial P ∘ f ∘ H
  refine ⟨L,g,by rw [show g 0 = radial P ((f ∘ H) 0) from rfl,hf0,radial_base],
    (show ContDiffAt ℂ 1 (radial P) ((f ∘ H) 0) from hf0.symm ▸ sm).comp _ scomp,?_,?_⟩
  · have lim : Tendsto (f ∘ H) (𝓝 0) (𝓝 (1,w)) := hf0 ▸ scomp.continuousAt.tendsto
    have limH : Tendsto H (𝓝 0) (𝓝 (A (radial P (1,w)))) := hz ▸ sh.continuousAt.tendsto
    have ne : ∀ᶠ v : ℂ × HChartSpace j in 𝓝 (1,w), v.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually_ne one_ne_zero
    filter_upwards [limH.eventually right,lim.eventually ne,
      (continuous_snd.continuousAt.tendsto.comp lim).eventually (P.lift.1.eventually_mem hw)] with z eq nz hu
    have e : A (g z) = H z := eq
    refine ⟨congrArg Prod.fst e,?_,sub_eq_iff_eq_add.mpr (congrArg Prod.snd e)⟩
    change projPt ((f (H z)).1 • P.g ((f (H z)).2)) ∈ Y
    change (f (H z)).1 ≠ 0 at nz
    rw [projPt_smul _ nz]
    exact (P.lift.2.2 _ hu).2
  rintro _ ⟨h,rfl⟩ h₁ h₂
  have e : T h = T 0 := by rw [map_zero];exact Prod.ext h₁ h₂
  rw [bij.1 e, map_zero]
end CentralPatch
end

noncomputable section
namespace CentralPatch
open OMA.S_wp_hodge_conjecture SupportDimension Filter Set MvPolynomial
open SmallHodge SmallHodge.Normal
open scoped Topology ContDiff
variable {N j : ℕ} {D : Type} [Fintype D]
variable {Y : Set (HSpace N)} {x : D → ℂ} {i : D}

def view (e : Fin (N+1) ≃ D) : (D → ℂ) →L[ℂ] HomVec N :=
  ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (e b)

omit [Fintype D] in
lemma nz (e : Fin (N+1) ≃ D) (hx : x i = 1) : view e x ≠ 0 := by
  intro h
  have h0 : x (e (e.symm i)) = 0 := congrFun h (e.symm i)
  rw [e.apply_symm_apply,hx] at h0
  exact one_ne_zero h0

lemma coordinates (e : Fin (N+1) ≃ D) (L : HomVec N →L[ℂ] HChartSpace j)
    (a : HomVec N) :
    ∃ f : Fin j → MvPolynomial D ℂ, (∀ z k, eval z (f k) = (L (view e z) - L a) k) ∧
    (∀ x v k, fderiv ℂ (fun z => eval z (f k)) x v = L (view e v) k) := by
  let B (b : Fin (N+1)) : HomVec N := Pi.single b 1
  let f (k : Fin j) := (∑ b : Fin (N+1), X (e b) * C (L (B b) k)) - C (L a k)
  have h (z : D → ℂ) (k : Fin j) : eval z (f k) = (L (view e z) - L a) k := by
    have split : view e z = ∑ b, z (e b) • B b := by
      ext b
      simp [view,B,Finset.sum_apply,Pi.single_apply]
    rw [split,map_sum]
    simp only [f,map_sub,map_sum,map_mul,eval_X,eval_C,map_smul,Pi.sub_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine ⟨f,h,?_⟩
  intro z v k
  let K : (D → ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.proj k).comp (L.comp (view e))
  rw [show (fun y => eval y (f k)) = fun y => K y - L a k from funext fun y => h y k]
  exact DFunLike.congr_fun ((K.hasFDerivAt (x:=z)).sub_const (L a k)).fderiv v

lemma vanishing (e : Fin (N+1) ≃ D) (sm : SmoothProj N j Y)
    (P : LiftChart Y j) {w} (hw : w ∈ P.U) (base : P.g w = view e x)
    {v : D → ℂ}
    (hv : ∀ p ∈ vanishingIdeal ℂ {z : D → ℂ | z i = 1 ∧ projPt (z ∘ e) ∈ Y},
      fderiv ℂ (fun z => eval z p) x v = 0) :
    (∃ h, tangent P w h = view e v) ∧ v i = 0 := by
  constructor
  · obtain ⟨_,_,F,_,_,cut,reg⟩ := regular_equations sm (e:=1) (by decide)
    apply (reg P w hw _).mp
    intro b
    rw [base]
    have h := hv (rename e (F b)) (by
      apply mem_vanishingIdeal_iff.mpr
      intro z hz
      change eval z (rename e (F b)) = 0
      rw [eval_rename]
      exact (cut _ (nz e hz.1)).mp hz.2 b)
    have he : (fun z => eval z (rename e (F b))) = value (F b) ∘ view e :=
      funext fun z => eval_rename e z (F b)
    rw [he,((diff_value (F b) _).hasFDerivAt.comp x (view e).hasFDerivAt).fderiv] at h
    exact h
  let K : (D → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h := hv (X i - C 1) (by
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    change eval z (X i - C 1) = 0
    rw [map_sub,eval_X,eval_C,hz.1,sub_self])
  have he : (fun z : D → ℂ => eval z (X i - C 1)) = fun z => K z - 1 := by
    ext z
    rw [map_sub,eval_X,eval_C];rfl
  rw [he,((K.hasFDerivAt (x:=x)).sub_const 1).fderiv] at h
  exact h

end CentralPatch
end


namespace CentralPatch
open OMA.S_wp_hodge_conjecture SupportDimension Filter Set MvPolynomial
open SmallHodge SmallHodge.Normal
open scoped Topology ContDiff
variable {N j : ℕ} {D : Type} [Fintype D]

theorem chart (e : Fin (N+1) ≃ D) {Y : Set (HSpace N)}
    (sm : SmoothProj N j Y) (i : D) (x : D → ℂ) (hx : x i = 1)
    (mem : projPt (x ∘ e) ∈ Y) :
    let S := {z : D → ℂ | z i = 1 ∧ projPt (z ∘ e) ∈ Y}
    ∃ (f : Fin j → MvPolynomial D ℂ) (ψ : (Fin j → ℂ) → D → ℂ), ψ 0 = x ∧
    (∀ k, AnalyticAt ℂ (fun z => ψ z k) 0) ∧
    (∀ᶠ z in 𝓝 0, ψ z ∈ S) ∧
    (∀ k, ∀ᶠ z in 𝓝 0, eval (ψ z) (f k) = z k) ∧
    (∀ v : D → ℂ, (∀ p ∈ vanishingIdeal ℂ S, fderiv ℂ (fun z => eval z p) x v = 0) →
      (∀ k, fderiv ℂ (fun z => eval z (f k)) x v = 0) → v = 0) := by
  intro S
  obtain ⟨P,w,hw,base⟩ := pointed sm (z:=view e x) ⟨nz e hx,mem⟩
  have hi : P.g w (e.symm i) = 1 := by
    rw [base]
    change x (e (e.symm i)) = 1
    rw [e.apply_symm_apply,hx]
  obtain ⟨L,g,at0,smooth,near,inj⟩ := parameters hw hi
  obtain ⟨f,ev,de⟩ := coordinates e L (P.g w)
  let ψ := fun z k => g z (e.symm k)
  have r (z) : view e (ψ z) = g z := by
    funext k
    change g z (e.symm (e k)) = g z k
    rw [e.symm_apply_apply]
  refine ⟨f,ψ,?_,?_,?_,?_,?_⟩
  · funext k
    change g 0 (e.symm k) = x k
    rw [at0,base]
    exact congrArg x (e.apply_symm_apply k)
  · intro k
    obtain ⟨U,op,hu,su⟩ := smooth.contDiffOn' le_rfl (by simp)
    simp only [insert_eq_of_mem (Set.mem_univ _), univ_inter] at su
    have an := RouteEight.TaylorRead.hol_analytic op (su.differentiableOn one_ne_zero) _ hu
    exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (N+1) => ℂ)
      (e.symm k)).analyticAt _).comp an
  · filter_upwards [near] with z h
    refine ⟨h.1,?_⟩
    change projPt (view e (ψ z)) ∈ Y
    rw [r]
    exact h.2.1
  · intro k
    filter_upwards [near] with z h
    rw [ev,r,h.2.2]
  intro v hv hf
  obtain ⟨ht,zero⟩ := vanishing e sm P hw base (i:=i) hv
  have he : view e v = 0 := by
    apply inj _ ht
    · change v (e (e.symm i)) = 0
      rw [e.apply_symm_apply,zero]
    funext k
    exact (de x v k).symm.trans (hf k)
  funext k
  exact (congrArg v (e.apply_symm_apply k)).symm.trans (congrFun he (e.symm k))

end CentralPatch

end
namespace GraphAtlas
open OMA.S_wp_hodge_conjecture
variable {n : ℕ}
lemma normalize_point {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt (coord k (projPt z)) = projPt z := by
  rw [normalize hk,projPt_smul _ (inv_ne_zero hk)]
-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
lemma projector_diff {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))

lemma coord_diff {k : Fin (n+1)} {x : HSpace n} (nk : x (k,k) ≠ 0) :
    DifferentiableAt ℝ (coord k) x := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : HSpace n => a (j,k)) x :=
    (ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) (j,k)).differentiableAt
  simp only [coord,div_eq_mul_inv]
  exact (e i).mul ((e k).inv nk)
end GraphAtlas
section

namespace FiberChart
open Set Filter Topology MvPolynomial
open scoped ContDiff
variable {D : Type} [Fintype D]

lemma extendReal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℝ → E} (a : AnalyticAt ℝ g 0) :
    ∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, γ t = g t := by
  obtain ⟨p,r,hp⟩ := a
  let q : FormalMultilinearSeries ℂ ℂ E := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n)
  have le : p.radius ≤ q.radius := by
    apply FormalMultilinearSeries.radius_le_of_le
    intro n
    dsimp only [q]
    rw [ContinuousMultilinearMap.norm_mkPiRing,p.norm_apply_eq_norm_coef]
  have hq := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le (hp.r_le.trans le))
  refine ⟨q.sum,⟨q,_,hq⟩,?_⟩
  have coef (n) : q.coeff n = p.coeff n := by
    change ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n) 1 = _
    rw [ContinuousMultilinearMap.mkPiRing_apply]; simp
  have lim : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto (x:=0)
  filter_upwards [hp.eventually_hasSum_sub,lim.eventually hq.eventually_hasSum_sub] with t ht hc
  simp only [sub_zero,FormalMultilinearSeries.apply_eq_pow_smul_coeff,coef,
    ← Complex.ofReal_pow,Complex.coe_smul] at hc ht
  exact hc.unique ht

lemma polynomial {γ : ℂ → D → ℂ} {t : ℂ} (a : AnalyticAt ℂ γ t) (p : MvPolynomial D ℂ) :
    AnalyticAt ℂ (fun z => eval (γ z) p) t := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C];exact analyticAt_const
  | add p q hp hq => simp only [map_add];exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : D => ℂ) i).analyticAt _).comp a)

lemma disk {j : ℕ} {S : Set (D → ℂ)} {T : Set (MvPolynomial D ℂ)}
    (hS : ∀ x, x ∈ S ↔ ∀ p ∈ T, eval x p = 0)
    {h : (Fin j → ℂ) → (D → ℂ)} {u : Fin j → ℂ}
    (hh : ContDiffAt ℝ ω h u) (hm : ∀ᶠ v in 𝓝 u, h v ∈ S) (w : Fin j → ℂ) :
    ∃ γ : ℂ → (D → ℂ), γ 0 = h u ∧ HasDerivAt γ (fderiv ℝ h u w) 0 ∧
      ∀ᶠ z in 𝓝 0, γ z ∈ S := by
  let l := fun t : ℝ => u + t • w
  have l0 : l 0 = u := by simp [l]
  have ld : HasDerivAt l w 0 := by
    simpa only [l,id_eq,one_smul] using! ((hasDerivAt_id (0:ℝ)).smul_const w).const_add u
  have la : AnalyticAt ℝ l 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have a : AnalyticAt ℝ (h ∘ l) 0 := (show AnalyticAt ℝ h (l 0) by rw [l0];exact hh.analyticAt).comp la
  obtain ⟨γ,hγ,eq⟩ := extendReal a
  have pt : γ 0 = h u := by simpa only [Complex.ofReal_zero,Function.comp_apply,l0] using eq.self_of_nhds
  refine ⟨γ,pt,?_,?_⟩
  · have dγ := hγ.differentiableAt.hasDerivAt
    have ofR : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
      simpa using! Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
    have realγ : HasDerivAt (fun t : ℝ => γ t) (deriv γ 0) 0 := by
      simpa only [one_smul] using! dγ.scomp_of_eq 0 ofR Complex.ofReal_zero.symm
    have realh : HasDerivAt (h ∘ l) (fderiv ℝ h u w) 0 := by
      have d : HasFDerivAt h (fderiv ℝ h u) (l 0) := by rw [l0]; exact hh.analyticAt.differentiableAt.hasFDerivAt
      exact d.comp_hasDerivAt 0 ld
    rw [← realγ.unique (realh.congr_of_eventuallyEq eq)]
    exact dγ
  obtain ⟨r,pos,ar⟩ := hγ.exists_ball_analyticOnNhd
  have along : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ S := by
    have lim := ld.continuousAt.tendsto
    rw [l0] at lim
    filter_upwards [eq,lim.eventually hm] with t e m
    exact e.symm ▸ m
  have tlim : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt (s:={(0:ℝ)}ᶜ) (x:=0)).tendsto_nhdsWithin
        (show MapsTo (fun t : ℝ => (t:ℂ)) {0}ᶜ {((0:ℝ):ℂ)}ᶜ by intro t; simp)
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) pos] with z hz
  apply (hS _).mpr
  intro p hp
  have an : AnalyticOnNhd ℂ (fun t => eval (γ t) p) (Metric.ball 0 r) :=
    fun t ht => polynomial (ar _ ht) p
  apply an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self pos) _ hz
  apply tlim.frequently
  exact ((along.filter_mono nhdsWithin_le_nhds).mono fun t ht => (hS _).mp ht p hp).frequently
end FiberChart
end
section
noncomputable section
open scoped ContDiff ENat
open Set Filter Topology
namespace FiberChart

variable {D : Type} [Fintype D] {j : ℕ} {S : Set (D → ℂ)}
  {h : (Fin j → ℂ) → (D → ℂ)} {u : Fin j → ℂ}

lemma inverse (hh : ContDiffAt ℝ ω h u) (hm : ∀ᶠ v in 𝓝 u, h v ∈ S)
    (ho : ∀ W ∈ 𝓝 u, ∀ᶠ y in 𝓝[S] (h u), y ∈ h '' W)
    (P : (D → ℂ) →L[ℝ] (Fin j → ℂ))
    (hi : Function.Injective (P ∘ fderiv ℝ h u)) :
    ∃ l : (Fin j → ℂ) → (Fin j → ℂ), l (P (h u)) = u ∧ ContDiffAt ℝ ω l (P (h u)) ∧
      (∀ᶠ v in 𝓝 (P (h u)), h (l v) ∈ S ∧ P (h (l v)) = v) ∧
      ∀ᶠ y in 𝓝 (h u), y ∈ S → h (l (P y)) = y := by
  let A := P.comp (fderiv ℝ h u)
  let B : (Fin j → ℂ) ≃L[ℝ] (Fin j → ℂ) :=
    (LinearEquiv.ofBijective A.toLinearMap
      ⟨hi,LinearMap.injective_iff_surjective.mp (show Function.Injective A.toLinearMap from hi)⟩).toContinuousLinearEquiv
  have dc : ContDiffAt ℝ ω (P ∘ h) u := P.contDiff.contDiffAt.comp u hh
  have d : HasFDerivAt (P ∘ h) (B : _ →L[ℝ] _) u :=
    P.hasFDerivAt.comp u (hh.differentiableAt (by simp)).hasFDerivAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let l := dc.localInverse d hn
  have l₀ : l (P (h u)) = u := dc.localInverse_apply_image d hn
  have dl : ContDiffAt ℝ ω l (P (h u)) := dc.to_localInverse d hn
  have hl : ∀ᶠ v in 𝓝 u, l (P (h v)) = v :=
    (dc.hasStrictFDerivAt' d hn).eventually_left_inverse
  have hr : ∀ᶠ v in 𝓝 (P (h u)), P (h (l v)) = v :=
    (dc.hasStrictFDerivAt' d hn).eventually_right_inverse
  refine ⟨l,l₀,dl,?_,?_⟩
  · have ht := dl.continuousAt.tendsto
    rw [l₀] at ht
    exact (ht.eventually hm).and hr
  · rw [← eventually_nhdsWithin_iff]
    filter_upwards [ho _ hl] with y hy
    obtain ⟨v,hv,rfl⟩ := hy
    exact congrArg h hv

lemma left_retract (hh : ContDiffAt ℝ ω h u) (hm : ∀ᶠ v in 𝓝 u, h v ∈ S)
    (ho : ∀ W ∈ 𝓝 u, ∀ᶠ y in 𝓝[S] (h u), y ∈ h '' W)
    (hi : Function.Injective (fderiv ℝ h u)) :
    ∃ r : (D → ℂ) → (Fin j → ℂ), r (h u) = u ∧ DifferentiableAt ℝ r (h u) ∧
      ∀ᶠ y in 𝓝 (h u), y ∈ S → h (r y) = y := by
  let A := (fderiv ℝ h u).toLinearMap
  obtain ⟨q,hq⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let P := q.toContinuousLinearMap
  have e (v) : P (fderiv ℝ h u v) = v := DFunLike.congr_fun hq v
  obtain ⟨l,le,dl,_,hl⟩ := inverse hh hm ho P (by
    intro v w hv
    exact (e v).symm.trans (hv.trans (e w)))
  exact ⟨l ∘ P,le,(dl.differentiableAt (by simp)).comp _ P.differentiableAt,hl⟩

lemma complex_projection {A : (Fin j → ℂ) →L[ℝ] (D → ℂ)} (hi : Function.Injective A)
    (hm : ∀ w (c : ℂ), ∃ v, A v = c • A w) :
    ∃ P : (D → ℂ) →L[ℂ] (Fin j → ℂ), Function.Injective (P ∘ A) := by
  let V := LinearMap.range A.toLinearMap
  let W : Submodule ℂ (D → ℂ) :=
    { V.toAddSubmonoid with
      smul_mem' := by
        rintro c _ ⟨w,rfl⟩
        exact hm w c }
  have hd : Module.finrank ℂ W = Module.finrank ℂ (Fin j → ℂ) := by
    have e : Module.finrank ℝ W = Module.finrank ℝ (Fin j → ℂ) :=
      LinearMap.finrank_range_of_inj (f := A.toLinearMap) hi
    rw [finrank_real_of_complex,finrank_real_of_complex] at e
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e
  obtain ⟨b⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hd
  obtain ⟨q,hq⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  refine ⟨(b.toLinearMap.comp q).toContinuousLinearMap,?_⟩
  have e (v) : W.subtype (q (A v)) = A v :=
    congrArg W.subtype (DFunLike.congr_fun hq (⟨A v, v,rfl⟩ : W))
  intro v w hv
  apply hi
  exact (e v).symm.trans ((congrArg W.subtype (b.injective hv)).trans (e w))

end FiberChart
end
end
section
noncomputable section
open scoped ContDiff ENat
open Set Filter Topology
namespace FiberChart
variable {D : Type} [Fintype D] {j : ℕ} {S : Set (D → ℂ)} {T : Set (MvPolynomial D ℂ)}
  {h : (Fin j → ℂ) → (D → ℂ)} {u : Fin j → ℂ}

lemma tangent (hS : ∀ x, x ∈ S ↔ ∀ p ∈ T, MvPolynomial.eval x p = 0)
    (hh : ContDiffAt ℝ ω h u) (hm : ∀ᶠ v in 𝓝 u, h v ∈ S)
    {r : (D → ℂ) → (Fin j → ℂ)} (hr : r (h u) = u)
    (dr : DifferentiableAt ℝ r (h u)) (he : ∀ᶠ y in 𝓝 (h u), y ∈ S → h (r y) = y)
    (w : Fin j → ℂ) (c : ℂ) :
    fderiv ℝ h u (fderiv ℝ r (h u) (c • fderiv ℝ h u w)) = c • fderiv ℝ h u w := by
  obtain ⟨γ,e,dγ,mγ⟩ := disk hS hh hm w
  have d := dγ.hasFDerivAt.restrictScalars ℝ
  have eq : (h ∘ r) ∘ γ =ᶠ[𝓝 0] γ := by
    rw [← e] at he
    filter_upwards [d.continuousAt.eventually he,mγ] with z ez hz using ez hz
  have d₁ : HasFDerivAt h (fderiv ℝ h u) (r (γ 0)) := by
    rw [e,hr]
    exact (hh.differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasFDerivAt r (fderiv ℝ r (h u)) (γ 0) := e.symm ▸ dr.hasFDerivAt
  have dl := (d₁.comp _ d₂).comp (0 : ℂ) d
  exact DFunLike.congr_fun ((dl.congr_of_eventuallyEq eq.symm).unique d) c

lemma complex_at (hS : ∀ x, x ∈ S ↔ ∀ p ∈ T, MvPolynomial.eval x p = 0)
    (hh : ContDiffAt ℝ ω h u) (hm : ∀ᶠ v in 𝓝 u, h v ∈ S)
    (P : (D → ℂ) →L[ℂ] (Fin j → ℂ))
    (hp : ∀ᶠ v in 𝓝 u, P (h v) = v)
    (he : ∀ᶠ y in 𝓝 (h u), y ∈ S → h (P y) = y) : DifferentiableAt ℂ h u := by
  let Q := P.restrictScalars ℝ
  have dh := (hh.differentiableAt (by simp)).hasFDerivAt
  have dq : HasFDerivAt P Q (h u) := Q.hasFDerivAt
  have idp : id =ᶠ[𝓝 u] (P ∘ h) := hp.mono fun _ h => h.symm
  have e (v) : P (fderiv ℝ h u v) = v :=
    DFunLike.congr_fun (((dq.comp u dh).congr_of_eventuallyEq idp).unique (hasFDerivAt_id u)) v
  have mul (c : ℂ) (v) : fderiv ℝ h u (c • v) = c • fderiv ℝ h u v := by
    have a := tangent hS hh hm hp.self_of_nhds dq.differentiableAt he v c
    rw [dq.fderiv] at a
    change fderiv ℝ h u (P (c • fderiv ℝ h u v)) = _ at a
    rwa [map_smul,e] at a
  let b : (Fin j → ℂ) →L[ℂ] (D → ℂ) :=
    { toFun := fderiv ℝ h u
      map_add' := map_add _
      map_smul' := mul
      cont := (fderiv ℝ h u).continuous }
  exact (differentiableAt_iff_restrictScalars ℝ dh.differentiableAt).mpr ⟨b,rfl⟩

lemma regular_chart (hS : ∀ x, x ∈ S ↔ ∀ p ∈ T, MvPolynomial.eval x p = 0)
    (hh : ContDiffAt ℝ ω h u) (hm : ∀ᶠ v in 𝓝 u, h v ∈ S)
    (ho : ∀ W ∈ 𝓝 u, ∀ᶠ y in 𝓝[S] (h u), y ∈ h '' W)
    (hi : Function.Injective (fderiv ℝ h u)) :
    ∃ (P : (D → ℂ) →L[ℂ] (Fin j → ℂ)) (f : (Fin j → ℂ) → (D → ℂ)),
      f (P (h u)) = h u ∧
      (∀ᶠ v in 𝓝 (P (h u)), DifferentiableAt ℂ f v ∧ f v ∈ S ∧ P (f v) = v) ∧
      ∀ᶠ y in 𝓝 (h u), y ∈ S → f (P y) = y := by
  obtain ⟨r,e,dr,hr⟩ := left_retract hh hm ho hi
  obtain ⟨P,hi'⟩ := complex_projection hi (fun w c => ⟨_,tangent hS hh hm e dr hr w c⟩)
  obtain ⟨l,le,dl,hl,hy⟩ := inverse hh hm ho (P.restrictScalars ℝ) hi'
  change l (P (h u)) = u at le
  let f := h ∘ l
  have e₀ : f (P (h u)) = h u := congrArg h le
  have df : ContDiffAt ℝ ω f (P (h u)) := ContDiffAt.comp _ (by rw [le]; exact hh) dl
  have ht := df.continuousAt.tendsto
  rw [e₀] at ht
  refine ⟨P,f,e₀,?_,hy⟩
  filter_upwards [df.eventually (by simp),eventually_eventually_nhds.mpr hl,
    ht.eventually (eventually_eventually_nhds.mpr hy)] with v dv hv ev
  exact ⟨complex_at hS dv (hv.mono fun _ h => h.1) P (hv.mono fun _ h => h.2) ev,
    hv.self_of_nhds⟩
end FiberChart
end
end
section
noncomputable section
open scoped ContDiff ENat
open Set Filter Topology OMA.S_wp_hodge_conjecture GraphAtlas
namespace FiberChart
variable {N j : ℕ} {X : Set (HSpace N)} {x : HSpace N} {i : Fin (N+1)}
def patch (X : Set (HSpace N)) (i : Fin (N+1)) : Set (Fin (N+1) → ℂ) :=
  {z | z i = 1 ∧ projPt z ∈ X}

lemma patch_ne {z : Fin (N+1) → ℂ} (hz : z ∈ patch X i) : z ≠ 0 :=
  fun h => one_ne_zero (hz.1.symm.trans (congrFun h i))

lemma patch_inv {z : Fin (N+1) → ℂ} (hz : z ∈ patch X i) :
    coord i (projPt z) = z := by
  rw [normalize (hz.1.trans_ne one_ne_zero),hz.1,inv_one,one_smul]

lemma patch_algebraic (ha : ProjAlg N X) (i : Fin (N+1)) :
    ∃ T : Set (MvPolynomial (Fin (N+1)) ℂ),
      ∀ z, z ∈ patch X i ↔ ∀ p ∈ T, MvPolynomial.eval z p = 0 := by
  obtain ⟨T,hom,he⟩ := ha
  refine ⟨insert (MvPolynomial.X i - 1) T,?_⟩
  intro z
  rw [Set.forall_mem_insert,map_sub,map_one,MvPolynomial.eval_X,sub_eq_zero]
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨w,nw,eq,hw⟩ := (he _).mp h
    obtain ⟨c,_,rfl⟩ := proportional (patch_ne (X := X) (i := i) (z := z) ⟨e,h⟩) nw eq.symm
    refine ⟨e,?_⟩
    intro p hp
    obtain ⟨r,hr⟩ := hom p hp
    rw [eval_smul hr,hw p hp,mul_zero]
  · rintro ⟨e,h⟩
    exact ⟨e,(he _).mpr ⟨z,fun hz => one_ne_zero (e.symm.trans (congrFun hz i)),rfl,h⟩⟩

lemma coord_analytic (hi : x (i,i) ≠ 0) :
    ContDiffAt ℝ ω (coord i) x := by
  apply contDiffAt_pi.mpr
  intro a
  simp only [coord,div_eq_mul_inv]
  exact (contDiffAt_apply ℝ ℂ (a,i) x).mul ((contDiffAt_apply ℝ ℂ (i,i) x).inv hi)

lemma patch_coord (ha : ProjAlg N X) (hx : x ∈ X) (hi : x (i,i) ≠ 0) :
    coord i x ∈ patch X i ∧ projPt (coord i x) = x := by
  obtain ⟨T,_,he⟩ := ha
  obtain ⟨z,_,rfl,_⟩ := (he _).mp hx
  have e := normalize_point (nonzero_at hi)
  exact ⟨⟨div_self hi,e.symm ▸ hx⟩,e⟩
lemma normalize_chart (ha : ProjAlg N X) (hi : x (i,i) ≠ 0)
    {d : HChartSpace j} {g : HChartSpace j → HSpace N}
    (e : g d = x) (dg : ContDiffAt ℝ ω g d) (ig : Function.Injective (fderiv ℝ g d))
    (hm : ∀ᶠ v in 𝓝 d, g v ∈ X)
    (ho : ∀ W ∈ 𝓝 d, ∀ᶠ y in 𝓝[X] x, y ∈ g '' W) :
    let h := coord i ∘ g
    ContDiffAt ℝ ω h d ∧ Function.Injective (fderiv ℝ h d) ∧
      (∀ᶠ v in 𝓝 d, h v ∈ patch X i) ∧
      (∀ W ∈ 𝓝 d, ∀ᶠ y in 𝓝[patch X i] (h d), y ∈ h '' W) := by
  subst x
  let h := coord i ∘ g
  have dh : ContDiffAt ℝ ω h d := (coord_analytic hi).comp d dg
  have h₀ := patch_coord ha hm.self_of_nhds hi
  have dp : DifferentiableAt ℝ projPt (h d) := projector_diff (patch_ne h₀.1)
  have near : ∀ᶠ v in 𝓝 d, h v ∈ patch X i ∧ projPt (h v) = g v := by
    have c : ContinuousAt (fun v => g v (i,i)) d :=
      (continuous_apply (i,i)).continuousAt.comp dg.continuousAt
    filter_upwards [hm,c.eventually_ne hi] with v hv nv using patch_coord ha hv nv
  refine ⟨dh,?_,near.mono fun _ h => h.1,?_⟩
  · have eq : projPt ∘ h =ᶠ[𝓝 d] g := near.mono fun _ h => h.2
    rw [← eq.fderiv_eq,fderiv_comp d dp (dh.differentiableAt (by simp))] at ig
    intro a b hab
    exact ig (congrArg (fderiv ℝ projPt (h d)) hab)
  · intro W hw
    have ht := dp.continuousAt.tendsto
    have e₀ : projPt (h d) = g d := h₀.2
    rw [e₀] at ht
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp (ho W hw))] with y hy my
    obtain ⟨w,mw,ew⟩ := hy my.2
    exact ⟨w,mw,(congrArg (coord i) ew).trans (patch_inv my)⟩
end FiberChart
end
end
section
noncomputable section
open scoped ContDiff ENat
open Set Filter Topology OMA.S_wp_hodge_conjecture GraphAtlas
namespace FiberChart

theorem smooth {N j : ℕ} {X : Set (HSpace N)} (ha : ProjAlg N X) (hc : IsConnected X)
    (h : ∀ x ∈ X, ∃ (d : HChartSpace j) (g : HChartSpace j → HSpace N),
      g d = x ∧ ContDiffAt ℝ ω g d ∧ Function.Injective (fderiv ℝ g d) ∧
      (∀ᶠ v in 𝓝 d, g v ∈ X) ∧ (∀ W ∈ 𝓝 d, ∀ᶠ y in 𝓝[X] x, y ∈ g '' W)) :
    SmoothProj N j X := by
  refine ⟨ha,hc,?_⟩
  intro x hx
  obtain ⟨d,g,e,dg,ig,mg,og⟩ := h x hx
  obtain ⟨i,hi⟩ : ∃ i, x (i,i) ≠ 0 := by
    obtain ⟨T,_,he⟩ := ha
    obtain ⟨z,nz,rfl,_⟩ := (he _).mp hx
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! hz
      exact nz (funext hz)
    exact ⟨i,diagonal hi⟩
  obtain ⟨dh,ih,mh,oh⟩ := normalize_chart ha hi e dg ig mg og
  obtain ⟨T,hT⟩ := patch_algebraic ha i
  obtain ⟨P,f,e₀,hf,hp⟩ := regular_chart hT dh mh oh ih
  simp only [Function.comp_apply,e] at e₀ hf hp
  let F := P ∘ coord i
  let G := projPt ∘ f
  have dF {y : HSpace N} (hy : y (i,i) ≠ 0) : DifferentiableAt ℝ F y :=
    (P.differentiableAt.restrictScalars ℝ).comp y (coord_diff hy)
  obtain ⟨B,hB,oB,mB⟩ := mem_nhds_iff.mp hf
  have dG {v} (hv : v ∈ B) : DifferentiableAt ℝ G v :=
    (projector_diff (patch_ne (hB hv).2.1)).comp v ((hB hv).1.restrictScalars ℝ)
  have eq {v} (hv : v ∈ B) : F (G v) = v :=
    (congrArg P (patch_inv (hB hv).2.1)).trans (hB hv).2.2
  have nc : ∀ᶠ y : HSpace N in 𝓝 x, y (i,i) ≠ 0 :=
    (continuous_apply (i,i)).continuousAt.eventually_ne hi
  have iv : ∀ᶠ y in 𝓝 x, y (i,i) ≠ 0 ∧ F y ∈ B ∧ (y ∈ X → G (F y) = y) := by
    filter_upwards [nc,(dF hi).continuousAt.eventually (oB.eventually_mem mB),
      (coord_diff hi).continuousAt.eventually hp] with y hy my ey
    refine ⟨hy,my,fun hxy => ?_⟩
    have a := patch_coord ha hxy hy
    exact (congrArg projPt (ey a.1)).trans a.2
  obtain ⟨V,hV,oV,mV⟩ := mem_nhds_iff.mp iv
  let U := B ∩ G ⁻¹' V
  have oU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    exact inter_mem (oB.mem_nhds hv.1) ((dG hv.1).continuousAt.preimage_mem_nhds (oV.mem_nhds hv.2))
  refine ⟨U,V,f,F,⟨oU,?_,?_⟩,oV,mV,?_,?_,?_,?_⟩
  · intro v hv
    exact (hB hv.1).1.differentiableWithinAt
  · intro v hv
    exact ⟨patch_ne (hB hv.1).2.1,(hB hv.1).2.1.2⟩
  · ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(hB hv.1).2.1.2,hv.2⟩
    · rintro ⟨hy,my⟩
      have a := (hV my).2.2 hy
      exact ⟨F y,⟨(hV my).2.1,show G (F y) ∈ V from a.symm ▸ my⟩,a⟩
  · intro y hy
    exact (dF (hV hy.2).1).continuousAt.continuousWithinAt
  · intro v hv
    exact eq hv.1
  · intro v hv
    have e' : F ∘ G =ᶠ[𝓝 v] id := (oB.eventually_mem hv.1).mono fun _ h => eq h
    have df := (dF (hV hv.2).1).hasFDerivAt.comp v (dG hv.1).hasFDerivAt
    have l := (df.congr_of_eventuallyEq e'.symm).unique (hasFDerivAt_id v)
    have r (w) : fderiv ℝ F (G v) (fderiv ℝ G v w) = w := DFunLike.congr_fun l w
    intro a b hab
    exact (r a).symm.trans ((congrArg (fderiv ℝ F (G v)) hab).trans (r b))
end FiberChart
end
end
section
noncomputable section
open OMA.S_wp_hodge_conjecture Set SegreGraph Ground Filter Topology
open scoped ContDiff
namespace IncidenceMark
theorem assembled (convert : ∀ {N j : ℕ} {Y : Set (HSpace N)},
    ProjAlg N Y → IsConnected Y → RealGerms Y j → SmoothProj N j Y) :
    OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro s n j t a K L ht D' B Q T q C hq hd hom pure conn charts x i h0 h1 h2 hx
  have hp : ∀ z ∈ zeros T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w := by
    intro z hz
    obtain ⟨r,v,w,h⟩ := pure z hz
    exact ⟨r,v,w,funext h⟩
  let k := (s+1)*(n+1)-1
  let N := 3*(k+1)-1
  have hk : 1 ≤ (s+1)*(n+1) := Nat.mul_pos (by omega) (by omega)
  let d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      dsimp [k]
      omega)
  let e : Fin (N+1) ≃ Fin 3 × Fin (k+1) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      dsimp [N]
      omega)
  let Y := pushPair d e t a '' family (zeros T) t a
  have alg : ProjAlg N Y := sliced_alg d e T t a hp hom
  have sm : SmoothProj N j Y :=
    convert alg (conn.image _ (pushDiff d e t a).continuous.continuousOn)
      (transport d e T t a charts)
  let S := {z : SegreGraph.D s n → ℂ | z (0,i) = 1 ∧ projPt (z ∘ flatten d e) ∈ Y}
  have identity : S = fib (0,i) (1,i) (2,i) T t a :=
    id_patch d e T t a hom hp i
  have mem : x ∈ S := identity.symm ▸ (show x ∈ fib (0,i) (1,i) (2,i) T t a from
    ⟨h0,h1,h2,hx⟩)
  have patch : GoodPatch S x j := CentralPatch.chart (flatten d e) sm (0,i) x h0 mem.2
  apply plane_regular (0,i) (1,i) (2,i) T Q x
  · rwa [h1]
  · rw [h1,h2]
    exact hq
  · rw [h1,h2]
    exact hd
  · rwa [h1,h2,← identity]
end IncidenceMark
end
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  apply IncidenceMark.assembled
  exact fun h c g => FiberChart.smooth h c g
