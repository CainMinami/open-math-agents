import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4. Credit: @drdedge.
/-!
# Normalized Segre patches and extraction of the spread

Parametrize the incidence in three groups of homogeneous coordinates. On
a patch where the zeroth block has a nonzero entry, divide by that entry.
Purity makes this one equation on the parameter pair sufficient for all
columns, even if the family equations have multiplicities. The resulting
normalized locus is an equality of sets, giving equality of vanishing ideals.

A graph over the projective incidence with an analytic section along the
marked set then gives the real analytic extension of the section as a
function on the full parameter and projector space. The two parameters
are ratios of partial traces. Taking a row twice recovers the final factor.
No regularity of the incidence away from the marked fibre is assumed.

Projective chart conventions follow Xavier Butler, OMA #412842.
https://github.com/lefttosolve2/open-math-agents/pull/412842
Adaptations of Apache-2.0 OMA projector calculations are credited below.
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
namespace SegreGraph
variable {m n a N s : ℕ}
def Rows (M : Set (HSpace m)) (F : HSpace m → HSpace n) :=
  ∀ z : V m, z ≠ 0 → projPt z ∈ M →
    ∃ σ : Fin (n+1) → Fin (m+1), z ∘ σ ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ M → w ∘ σ ≠ 0 → projPt (w ∘ σ) = F (projPt w)

theorem Rows.comp {M : Set (HSpace m)} {A : Set (HSpace a)}
    {F : HSpace m → HSpace a} {G : HSpace a → HSpace n}
    (hG : Rows A G) (hF : Rows M F) (into : MapsTo F M A) :
    Rows M (G ∘ F) := by
  intro z nz hz
  obtain ⟨σ,ns,eq⟩ := hF z nz hz
  obtain ⟨τ,nt,rel⟩ := hG (z ∘ σ) ns ((eq _ nz hz ns).symm ▸ into hz)
  refine ⟨σ ∘ τ,nt,?_⟩
  intro w nw hw hwt
  have ws : w ∘ σ ≠ 0 := fun e => hwt (congrArg (· ∘ τ) e)
  have ew := eq _ nw hw ws
  exact (rel (w ∘ σ) ws (ew.symm ▸ into hw) hwt).trans (congrArg G ew)

lemma form_rows (e : Fin (a+1) ≃ Fin (m+1) × Fin (n+1))
    {A : Set (HSpace a)}
    (pure : ∀ y ∈ A, ∃ (v : V m) (w : V n), v ≠ 0 ∧ w ≠ 0 ∧ y = projPt (tens e v w)) :
    Rows A (last e) := by
  intro z nz _
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  refine ⟨row e (e k).1,?_,?_⟩
  · intro he
    apply hk
    simpa [row] using congrFun he (e k).2
  intro w nw hw non
  obtain ⟨v,y,nv,ny,eq⟩ := pure _ hw
  rw [proj_tens] at eq
  rw [eq,last_enc e nv]
  exact row_proj e nv ny nw eq _ non

end SegreGraph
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

def triple_coord (i : Fin 3) (y : HSpace a) : ℂ := GraphAtlas.coord 0 (first e y) i

lemma triple_coord_diff {x : HSpace a} (h : first e x (0,0) ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ ω (triple_coord e i) x := by
  exact (contDiffAt_pi.mp (Resolve.coord_analytic h) i).comp _ (first_diff e).contDiffAt

def genuine (x : HSpace s × HSpace n) := ∃ (v : V s) (w : V n),
  v ≠ 0 ∧ w ≠ 0 ∧ (projPt v,projPt w) = x

lemma triple_eq {y : Triple s n} (h : genuine y.2.2) :
    first e (triple d e y) (0,0) ≠ 0 ∧ triple_coord e 1 (triple d e y) = y.1 ∧
    triple_coord e 2 (triple d e y) = y.2.1 ∧ last d (last e (triple d e y)) = y.2.2.2 := by
  rcases y with ⟨u,b,x⟩
  change genuine x at h
  obtain ⟨v,w,nv,nw,rfl⟩ := h
  simp only [triple,triple_coord,← proj_tens d,first_enc e _ (ne_tens d nv nw),last_enc e (basene _ _),
    GraphAtlas.normalize (base0 _ _)]
  exact ⟨GraphAtlas.diagonal (base0 _ _),by simp [base],by simp [base],by rw [proj_tens,last_enc d nv]⟩

def pureFamily (X : Set (HSpace a)) := ∀ y ∈ X, ∃ (r : V 2) (v : V s) (w : V n),
  r ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ y = projPt (tens e r (tens d v w))

lemma factor_rows {X : Set (HSpace a)} (pure : pureFamily d e X) :
    Rows X (last d ∘ last e) := by
  apply Rows.comp (A := last e '' X) _ _ (mapsTo_image _ _)
  · apply form_rows
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨r,v,w,nr,nv,nw,rfl⟩ := pure _ hy
    exact ⟨v,w,nv,nw,by rw [proj_tens e,last_enc e nr]⟩
  · apply form_rows
    intro y hy
    obtain ⟨r,v,w,nr,nv,nw,rfl⟩ := pure _ hy
    exact ⟨r,_,nr,ne_tens d nv nw,rfl⟩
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

/-- Transfer from a projective compactification with an analytic local section
along the marked fibre to the chart conclusion used for spreading. -/
theorem attach (q : ℂ → ℂ → ℂ) (C : ℂ → ℂ → Set (HSpace s × HSpace n))
    (t b : ℂ) (qt : q t b = 0) (gen : ∀ u v x, x ∈ C u v → genuine x)
    (X : Set (HSpace a)) (pure : pureFamily d e X)
    (forward : ∀ y : Triple s n, q y.1 y.2.1 = 0 → y.2.2 ∈ C y.1 y.2.1 → triple d e y ∈ X)
    (backward : ∀ z ∈ X, first e z (0,0) ≠ 0 →
      ∃ y : Triple s n, triple d e y = z ∧ q y.1 y.2.1 = 0 ∧ y.2.2 ∈ C y.1 y.2.1)
    (M : Set (HSpace m)) (A : HSpace m → HSpace a)
    (I : HSpace a → HSpace m) (rows : Rows M A) (ca : ContDiff ℝ ω A)
    (into : MapsTo A M X)
    (localI : ∀ x ∈ C t b,
      ∃ L : HSpace a → HSpace m, ContDiffAt ℝ ω L (triple d e (t,b,x)) ∧
        ∀ᶠ z in 𝓝[X] (triple d e (t,b,x)), L z = I z ∧ I z ∈ M ∧ A (I z) = z)
    (U W : Set ℂ) (hu : U ∈ 𝓝 t) (hw : W ∈ 𝓝 b) :
    ∃ F : HSpace m → HSpace n, Rows M F ∧
      ∃ (i : HSpace s × HSpace n → HSpace m) (p : HSpace m → ℂ),
        ∀ x ∈ C t b, ContDiffAt ℝ ω p (i x) ∧
        (∀ᶠ y in 𝓝[M] (i x), ∃ v z, p y ∈ U ∧ v ∈ W ∧ q (p y) v = 0 ∧ (z,F y) ∈ C (p y) v) ∧
        ∃ r : Triple s n → HSpace m, ContDiffAt ℝ ω r (t,b,x) ∧
        (∀ᶠ y in 𝓝[C t b] x, r (t,b,y) = i y) ∧
        ∀ᶠ y in 𝓝 (t,b,x), q y.1 y.2.1 = 0 → y.2.2 ∈ C y.1 y.2.1 →
          r y ∈ M ∧ p (r y) = y.1 ∧ F (r y) = y.2.2.2 := by
  let T := triple d e
  let i := fun x => I (T (t,b,x))
  let p := fun j => triple_coord e j ∘ A
  refine ⟨_,(factor_rows d e pure).comp rows into,i,p 1,?_⟩
  intro x hx
  obtain ⟨L,dL,hL⟩ := localI x hx
  have ev := eventually_nhdsWithin_iff.mp hL
  have eq : A (i x) = T (t,b,x) := (ev.self_of_nhds (forward (t,b,x) qt hx)).2.2
  have ne : first e (A (i x)) (0,0) ≠ 0 := by
    rw [eq]
    exact (triple_eq d e (y := (t,b,x)) (gen _ _ _ hx)).1
  have dp (j : Fin 3) : ContDiffAt ℝ ω (p j) (i x) :=
    (triple_coord_diff e ne j).comp _ ca.contDiffAt
  have hp := (dp 1).continuousAt
  have hb := (dp 2).continuousAt
  have ep : p 1 (i x) = t := by
    change triple_coord e 1 (A (i x)) = t
    rw [eq]
    exact (triple_eq d e (y := (t,b,x)) (gen _ _ _ hx)).2.1
  have eb : p 2 (i x) = b := by
    change triple_coord e 2 (A (i x)) = b
    rw [eq]
    exact (triple_eq d e (y := (t,b,x)) (gen _ _ _ hx)).2.2.1
  refine ⟨dp 1,?_,L ∘ T,dL.comp _ (triple_diff d e).contDiffAt,?_,?_⟩
  · apply eventually_nhdsWithin_iff.mpr
    have cn : Continuous (fun y => first e (A y) (0,0)) :=
      (continuous_apply _).comp ((first_diff e).continuous.comp ca.continuous)
    filter_upwards [cn.continuousAt.eventually_ne ne,
      hp.preimage_mem_nhds (ep.symm ▸ hu : U ∈ 𝓝 (p 1 (i x))),
      hb.preimage_mem_nhds (eb.symm ▸ hw : W ∈ 𝓝 (p 2 (i x)))] with y hy up wp
    intro my
    obtain ⟨z,ez,qz,cz⟩ := backward _ (into my) hy
    obtain ⟨_,pu,pv,pe⟩ := triple_eq d e (y := z) (gen _ _ _ cz)
    rw [ez] at pu pv pe
    change p 1 y = z.1 at pu
    change p 2 y = z.2.1 at pv
    refine ⟨z.2.1,z.2.2.1,up,pv ▸ (show p 2 y ∈ W from wp),pu.symm ▸ qz,?_⟩
    change (_,last d (last e (A y))) ∈ C _ _
    rw [pu,pe]
    exact cz
  · apply eventually_nhdsWithin_iff.mpr
    have c : Continuous (fun y => T (t,b,y)) :=
      (triple_diff d e).continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    filter_upwards [c.continuousAt.eventually ev] with y hy
    intro cy
    exact (hy (forward (t,b,y) qt cy)).1
  · filter_upwards [(triple_diff d e).continuous.continuousAt.eventually ev] with y hy
    intro qy cy
    obtain ⟨el,im,ea⟩ := hy (forward y qy cy)
    obtain ⟨_,pu,_,pe⟩ := triple_eq d e (y := y) (gen _ _ _ cy)
    change L (triple d e y) ∈ M ∧ triple_coord e 1 (A (L (triple d e y))) = y.1 ∧
        last d (last e (A (L (triple d e y)))) = y.2.2.2
    rw [el,ea]
    exact ⟨im,pu,pe⟩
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

def constraint (q : ℂ → ℂ → ℂ) (z : D s n → ℂ) :=
  ∀ i, z (0,i) ≠ 0 → q (z (1,i) / z (0,i)) (z (2,i) / z (0,i)) = 0

def locus (T : Set (D s n → ℂ)) (q : ℂ → ℂ → ℂ) :=
  {x : HSpace a | ∃ z ∈ T, z ≠ 0 ∧ constraint q z ∧ x = projPt (z ∘ flatten d e)}

variable (T : Set (D s n → ℂ)) (q : ℂ → ℂ → ℂ)

lemma into_locus (y : Triple s n) (qz : q y.1 y.2.1 = 0)
    (h : y.2.2 ∈ family T y.1 y.2.1) : triple d e y ∈ locus d e T q := by
  rcases y with ⟨u,b,x⟩
  change x ∈ family T u b at h
  obtain ⟨v,w,nv,nw,rfl,t⟩ := h
  refine ⟨_,t,?_,?_,?_⟩
  · intro z
    have hz := ne_tens e (basene u b) (ne_tens d nv nw)
    rw [← raw_eq,z] at hz
    exact hz rfl
  · rintro ⟨i,j⟩ ne
    simp [raw,base] at ne ⊢
    rw [mul_assoc,mul_div_cancel_right₀ _ (mul_ne_zero ne.1 ne.2),
        mul_assoc,mul_div_cancel_right₀ _ (mul_ne_zero ne.1 ne.2)]
    exact qz
  · rw [raw_eq,proj_tens,proj_tens]
    rfl

variable (pure : ∀ z ∈ T, ∃ (r : V 2) (v : V s) (w : V n), z = raw r v w)
include pure

lemma rep_locus (x) (h : x ∈ locus d e T q) :
    ∃ (r : V 2) (v : V s) (w : V n), r ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      x = projPt (tens e r (tens d v w)) ∧ raw r v w ∈ T ∧ constraint q (raw r v w) := by
  obtain ⟨z,t,nz,c,rfl⟩ := h
  obtain ⟨r,v,w,rfl⟩ := pure _ t
  refine ⟨r,v,w,?_,?_,?_,by rw [raw_eq],t,c⟩ <;>
    intro hz <;> apply nz <;> funext i <;> simp [raw,hz]

lemma pure_locus : pureFamily d e (locus d e T q) := by
  intro x hx
  obtain ⟨r,v,w,nr,nv,nw,eq,_⟩ := rep_locus d e T q pure x hx
  exact ⟨r,v,w,nr,nv,nw,eq⟩

lemma from_locus (x) (hx : x ∈ locus d e T q) (open0 : first e x (0,0) ≠ 0) :
    ∃ y : Triple s n, triple d e y = x ∧ q y.1 y.2.1 = 0 ∧ y.2.2 ∈ family T y.1 y.2.1 := by
  obtain ⟨r,v,w,nr,nv,nw,rfl,t,c⟩ := rep_locus d e T q pure x hx
  rw [proj_tens,first_enc e _ (ne_tens d nv nw)] at open0
  have n0 := GraphAtlas.nonzero_at open0
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact nv (funext h)
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by by_contra! h; exact nw (funext h)
  let u := r 1 / r 0
  let b := r 2 / r 0
  have rel (l : Fin 3) : base u b l * r 0 = r l := by
    fin_cases l <;> simp [base,u,b,div_mul_cancel₀ _ n0]
  have eq : raw (base u b) (r 0 • v) w = raw r v w := by
    funext l
    simp only [raw,Pi.smul_apply,smul_eq_mul,← mul_assoc,rel]
  refine ⟨(u,b,projPt (r 0 • v),projPt w),?_,?_,r 0 • v,w,smul_ne_zero n0 nv,nw,rfl,eq.symm ▸ t⟩
  · change enc e (projPt (base u b)) (enc d (projPt (r 0 • v)) (projPt w)) = _
    rw [← proj_tens d,← proj_tens e,← raw_eq,eq,raw_eq]
  · have cq := c (i,j) (mul_ne_zero (mul_ne_zero n0 hi) hj)
    simp only [raw,mul_div_mul_right _ _ hj,mul_div_mul_right _ _ hi] at cq
    exact cq
end SegreGraph
end
end
section
open Set MvPolynomial OMA.S_wp_hodge_conjecture
namespace SegreGraph
variable {L : Type} [CommRing L] [Algebra L ℂ]
namespace Dehom
variable {D : Type} {a : D}
def Frac (L : Type) [CommRing L] [Algebra L ℂ] (a : D) (f : (D → ℂ) → ℂ) : Prop :=
  ∃ d : ℕ, ∃ Q : MvPolynomial D L, Q.IsHomogeneous d ∧
    ∀ x : D → ℂ, x a ≠ 0 → eval₂Hom (algebraMap L ℂ) x Q = (x a)^d * f x
variable {f g : (D → ℂ) → ℂ}

lemma Frac.add (h : Frac L a f) (k : Frac L a g) : Frac L a (fun x => f x + g x) := by
  obtain ⟨d,P,hP,eP⟩ := h
  obtain ⟨e,Q,hQ,eQ⟩ := k
  refine ⟨d+e,P*X a^e + X a^d*Q, (hP.mul (isHomogeneous_X_pow _ _)).add
    ((isHomogeneous_X_pow _ _).mul hQ),?_⟩
  intro x hx
  simp only [map_add,map_mul,map_pow,eP x hx,eQ x hx,pow_add]
  simp
  ring

lemma Frac.mul (h : Frac L a f) (k : Frac L a g) : Frac L a (fun x => f x * g x) := by
  obtain ⟨d,P,hP,eP⟩ := h
  obtain ⟨e,Q,hQ,eQ⟩ := k
  refine ⟨d+e,P*Q,hP.mul hQ,?_⟩
  intro x hx
  rw [map_mul,eP x hx,eQ x hx,pow_add]
  ring

lemma constant (a : D) (c : L) : Frac L a (fun _ => algebraMap L ℂ c) := by
  refine ⟨0,C c,isHomogeneous_C _ _,?_⟩
  intro x hx
  simp

lemma ratio (L : Type) [CommRing L] [Algebra L ℂ] (a b : D) :
    Frac L a (fun x => x b / x a) := by
  refine ⟨1,X b,isHomogeneous_X _ _,?_⟩
  intro x hx
  simp
  field_simp

lemma lift {ι R : Type} [CommRing R]
    (k : (D → ℂ) → R →+* ℂ) (v : (D → ℂ) → ι → ℂ)
    (hk : ∀ c, Frac L a (fun x => k x c)) (hv : ∀ j, Frac L a (fun x => v x j))
    (P : MvPolynomial ι R) : Frac L a (fun x => eval₂Hom (k x) (v x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hk c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hv i)

lemma test (h : Frac L a f) :
    ∃ Q : MvPolynomial D L, (∃ d, Q.IsHomogeneous d) ∧
      ∀ x : D → ℂ, eval₂Hom (algebraMap L ℂ) x Q = 0 ↔ (x a ≠ 0 → f x = 0) := by
  obtain ⟨d,P,hP,eP⟩ := h
  refine ⟨X a * P,⟨1+d,(isHomogeneous_X _ _).mul hP⟩,?_⟩
  intro x
  by_cases ha : x a = 0
  · simp [ha]
  rw [map_mul,eP x ha]
  simp [ha]
end Dehom
noncomputable section
variable {s n k a : ℕ} (d : Fin (k+1) ≃ Fin (s+1) × Fin (n+1))
  (e : Fin (a+1) ≃ Fin 3 × Fin (k+1))

def atPair (Q : MvPolynomial Bool L) (u b : ℂ) :=
  eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b) Q

def zeros (T : Set (MvPolynomial (D s n) L)) :=
  {z : D s n → ℂ | ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) z P = 0}

lemma liftPair (Q : MvPolynomial Bool L) (i : Fin (s+1) × Fin (n+1)) :
    ∃ P : MvPolynomial (D s n) L, (∃ r, P.IsHomogeneous r) ∧ ∀ z : D s n → ℂ,
      eval₂Hom (algebraMap L ℂ) z P = 0 ↔
        (z (0,i) ≠ 0 → atPair Q (z (1,i) / z (0,i)) (z (2,i) / z (0,i)) = 0) := by
  let v := fun (z : D s n → ℂ) (j : Bool) => if j then z (1,i) / z (0,i) else z (2,i) / z (0,i)
  have hv : ∀ j, Dehom.Frac L (0,i) (fun z => v z j) := by
    intro j
    cases j <;> exact Dehom.ratio L _ _
  exact Dehom.test (Dehom.lift (fun _ => algebraMap L ℂ) v (Dehom.constant _) hv Q)

theorem locus_algebraic (T : Set (MvPolynomial (D s n) L)) (Q : MvPolynomial Bool L)
    (hom : ∀ P ∈ T, ∃ r, P.IsHomogeneous r) :
    ProjAlg a (locus d e (zeros T) (atPair Q)) := by
  choose P hP test using fun i : Fin (s+1) × Fin (n+1) => liftPair Q i
  let f := flatten d e
  let liftP := fun p : MvPolynomial (D s n) L => rename f.symm (MvPolynomial.map (algebraMap L ℂ) p)
  have ev (p : MvPolynomial (D s n) L) (w : V a) :
      eval w (liftP p) = eval₂Hom (algebraMap L ℂ) (w ∘ f.symm) p := by
    unfold liftP
    rw [eval_rename,eval_map]
    rfl
  refine ⟨liftP '' (T ∪ range P),?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    have hp' : ∃ r, p.IsHomogeneous r := by
      rcases hp with hp|⟨i,rfl⟩
      · exact hom _ hp
      · exact hP i
    obtain ⟨r,hr⟩ := hp'
    exact ⟨r,(hr.map (algebraMap L ℂ)).rename_isHomogeneous⟩
  intro x
  constructor
  · rintro ⟨z,hz,nz,c,rfl⟩
    have back : z ∘ f ∘ f.symm = z := by funext i; simp
    have non : z ∘ f ≠ 0 := fun h => nz (by rw [← back,← Function.comp_assoc,h]; rfl)
    refine ⟨z ∘ f,non,rfl,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [ev,Function.comp_assoc,back]
    rcases hp with hp|⟨i,rfl⟩
    · exact hz _ hp
    · exact (test i z).mpr (c i)
  · rintro ⟨w,nw,rfl,h⟩
    have back : (w ∘ f.symm) ∘ f = w := by funext i; simp
    have non : w ∘ f.symm ≠ 0 := fun he => nw (by rw [← back,he]; rfl)
    refine ⟨w ∘ f.symm,?_,non,?_,(congrArg projPt back).symm⟩
    · intro p hp
      rw [← ev]
      exact h _ ⟨p,Or.inl hp,rfl⟩
    · intro i
      apply (test i _).mp
      rw [← ev]
      exact h _ ⟨P i,Or.inr ⟨i,rfl⟩,rfl⟩
end
end SegreGraph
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

variable (i : Fin (s+1) × Fin (n+1))

include pure in
lemma constraint_of_fixed {z : D s n → ℂ} (h : z ∈ zeros T) (h0 : z (0,i) = 1)
    (he : q (z (1,i)) (z (2,i)) = 0) : constraint q z := by
  obtain ⟨r,v,w,hz⟩ := pure z h
  have eq (u : Fin 3) (j : Fin (s+1) × Fin (n+1)) (hj : z (0,j) ≠ 0) :
      z (u,j) / z (0,j) = r u / r 0 := by
    rw [hz] at hj ⊢
    simp [raw] at hj
    simp only [raw,mul_div_mul_right _ _ hj.2,mul_div_mul_right _ _ hj.1.2]
  have hi (u : Fin 3) : z (u,i) = r u / r 0 := by
    simpa only [h0,div_one] using eq u i (h0.trans_ne one_ne_zero)
  intro j hj
  rw [eq _ _ hj,eq _ _ hj,← hi,← hi]
  exact he

include pure hom in
lemma normalized_locus :
    {z : D s n → ℂ | z (0,i) = 1 ∧ projPt (z ∘ flatten d e) ∈ locus d e (zeros T) q} =
    {z : D s n → ℂ | z (0,i) = 1 ∧ q (z (1,i)) (z (2,i)) = 0 ∧ z ∈ zeros T} := by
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
  constructor
  · rintro ⟨h0,u,hu,nu,cu,eq⟩
    obtain ⟨c,nc,ez⟩ := GraphAtlas.proportional (nz' (nz h0)) (nz' nu) eq
    have ezu : z = c • u := by
      funext j
      obtain ⟨j,rfl⟩ := f.surjective j
      exact congrFun ez j
    refine ⟨h0,?_,ezu.symm ▸ scale_zero T hom hu c⟩
    rw [ezu] at h0 ⊢
    have ni : u (0,i) ≠ 0 := fun h => by simp [h] at h0
    have ci := cu i ni
    rw [← mul_div_mul_left (u (1,i)) _ nc,← mul_div_mul_left (u (2,i)) _ nc] at ci
    change c * u (0,i) = 1 at h0
    simpa only [h0,div_one,Pi.smul_apply,smul_eq_mul] using ci
  · rintro ⟨h0,he,h⟩
    exact ⟨h0,z,h,nz h0,constraint_of_fixed T q pure i h h0 he,rfl⟩
end SegreGraph
end
open OMA.S_wp_hodge_conjecture Set Filter Topology SegreGraph
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro s n l t a L _ _ H D' B Q T q Z C hq hom pure conn
  have hp : ∀ x ∈ zeros T, ∃ (r : V 2) (z : V s) (w : V n), x = raw r z w := by
    intro x hx
    obtain ⟨r,z,w,h⟩ := pure x hx
    exact ⟨r,z,w,funext h⟩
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
  let X := locus d e Z q
  let E := fun x : B => triple d e (t,a,x)
  have ce : Continuous E := (triple_diff d e).continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine ⟨N,flatten d e,X,E '' C t a,locus_algebraic d e T Q hom,?_,
    conn.image E ce.continuousOn,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact into_locus d e Z q (t,a,x) hq hx
  · rintro _ ⟨_,⟨v,w,nv,nw,rfl,hz⟩,rfl⟩
    obtain ⟨b,hb⟩ := Function.ne_iff.mp nv
    obtain ⟨c,hc⟩ := Function.ne_iff.mp nw
    change v b ≠ 0 at hb
    change w c ≠ 0 at hc
    let i := (b,c)
    let z := raw (base t a) v w
    let m := v b * w c
    have ne : m ≠ 0 := mul_ne_zero hb hc
    have eq (u : Fin 3) : (m⁻¹ • z) (u,i) = base t a u := by
      change m⁻¹ * (base t a u * v b * w c) = _
      rw [mul_assoc,← show m = v b * w c from rfl,mul_left_comm,inv_mul_cancel₀ ne,mul_one]
    refine ⟨i,m⁻¹ • z,scale_zero T hom hz _,eq 0,eq 1,eq 2,?_,normalized_locus d e T q hom hp i⟩
    change projPt (m⁻¹ • (z ∘ flatten d e)) = _
    rw [GraphAtlas.projPt_smul _ (inv_ne_zero ne)]
    unfold z
    rw [raw_eq,proj_tens,proj_tens]
    rfl
  · rintro ⟨m,M,A,J,sm,into,da,rows,sec⟩ U hu W hw
    have gen : ∀ u v x, x ∈ C u v → genuine x := by
      rintro u v _ ⟨z,w,nz,nw,rfl,_⟩
      exact ⟨z,w,nz,nw,rfl⟩
    obtain ⟨F,hr,hi⟩ := attach d e q C t a hq gen X (pure_locus d e Z q hp)
      (into_locus d e Z q) (from_locus d e Z q hp) M A J rows da into
      (fun x hx => sec _ (mem_image_of_mem E hx)) U W hu hw
    exact ⟨m,M,F,sm,hr,hi⟩
