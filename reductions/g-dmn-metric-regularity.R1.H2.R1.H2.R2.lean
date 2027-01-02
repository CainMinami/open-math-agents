import OMAReductions.R_g_dmn_metric_regularity_R1_H2_R1

-- Credit: @SultanovIlnur
-- Source: https://arxiv.org/abs/1304.7385 (Conjecture 4.7)
-- A common tilt can be perturbed to amplify the discrepancy of two
-- critical values. Only a little-o estimate on finite local fibers is needed.
open OMA.S_g_dmn_metric_regularity
namespace OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R2

/-- A geometric covering problem, with no reference to subgradients.
Bounded hypomonotone graphs have finite fibers on a dense set of slopes.
One possible route: use v + (r + 1) • p as a Lipschitz chart, then count
disjoint preimages by covering the chart with small cubes. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Space n → Space n → Prop) (x : Space n) (d r : ℝ),
    0 < d → 0 < r →
    (∀ p v, A p v → dist p x < d ∧ ‖v‖ < d) →
    (∀ p q v w, A p v → A q w →
      -(r * dist q p ^ 2) ≤ inner ℝ (w - v) (q - p)) →
    ∀ (z : Space n) (ε : ℝ), 0 < ε →
      ∃ w, dist w z < ε ∧ {p | A p w}.Finite

/-- It suffices to control the discrepancy to subquadratic order,
only for pairs lying inside a finite local fiber of the tilted problem. -/
def H2 : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (f : Space n → WithTop ℝ) (x : Space n) (a : ℝ),
    LowerSemicontinuous f → f x = ↑a → IsLocalMin f x → Subgrad f x 0 →
    ProxRegular f x a → SubdiffContinuous f x a → MetricRegular (Subgrad f) x →
    ∀ ε : ℝ, 0 < ε → ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧
    ∀ (p q w : Space n) (b c : ℝ), dist p x < ρ → dist q x < ρ → ‖w‖ < δ →
    f p = ↑b → f q = ↑c → Subgrad f p w → Subgrad f q w →
    (∃ R : ℝ, dist p x < R ∧ dist q x < R ∧ {y | dist y x < R ∧ Subgrad f y w}.Finite) →
    b - inner ℝ w p - (c - inner ℝ w q) ≤ ε * dist q p ^ 2

lemma choose_scale (r K : ℝ) (hr : 0 < r) (hK : 0 < K) :
    ∃ t : ℝ, 0 < t ∧ 4*K*t ≤ 1 ∧ (8*K + 16*r*K^2)*t ≤ 1/4 := by
  let c := 8*K + 16*r*K^2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min (1/(4*K)) ((1/4)/c), by positivity, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*K)).mp (min_le_left _ _)
  · rw [mul_comm]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)

variable {n : ℕ}

lemma tilt (p q v w : Space n) (t : ℝ) (ht : 0 < t)
    (hw : dist w (v + t • (q-p)) < t * dist q p / 2) :
    dist w v < 2*t*dist q p ∧
      t/2 * dist q p ^ 2 ≤ inner ℝ (w-v) (q-p) := by
  have he : ‖w - (v + t • (q-p))‖ < t * ‖q-p‖ / 2 := by
    simpa only [dist_eq_norm] using hw
  rw [dist_eq_norm, dist_eq_norm]
  constructor
  · have h := norm_add_le (w - (v + t • (q-p))) (t • (q-p))
    rw [show w - (v + t • (q-p)) + t • (q-p) = w - v by abel,
      norm_smul,Real.norm_of_nonneg ht.le] at h
    linarith [mul_nonneg ht.le (norm_nonneg (q-p))]
  · have h := (abs_le.mp (abs_real_inner_le_norm (w - (v + t • (q-p))) (q-p))).1
    rw [← sub_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    rw [← sub_sub] at he
    linarith only [h,mul_le_mul_of_nonneg_right he.le (norm_nonneg (q-p))]

lemma loss_bound {D r t K U V W : ℝ} (hr : 0 < r) (ht : 0 < t) (_hK : 0 < K)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 ≤ V) (_hW : 0 ≤ W)
    (hu : U ≤ 4*K*t*D) (hv : V ≤ 4*K*t*D) (hw : W ≤ 2*t*D)
    (hsmall : (8*K+16*r*K^2)*t ≤ 1/4) :
    W*U + r/2 * U^2 + r/2 * V^2 ≤ t/4 * D^2 := by
  calc
    _ ≤ (2*t*D)*(4*K*t*D) + r/2*(4*K*t*D)^2 + r/2*(4*K*t*D)^2 := by
      gcongr
    _ = ((8*K+16*r*K^2)*t) * (t*D^2) := by ring
    _ ≤ (1/4)*(t*D^2) := by gcongr
    _ = _ := by ring

lemma clash (p q v P Q w : Space n) (b c B C t r K : ℝ)
    (ht : 0 < t) (hr : 0 < r) (hK : 0 < K) (hqp : 0 < dist q p)
    (hs : 4*K*t ≤ 1) (hl : (8*K + 16*r*K^2)*t ≤ 1/4)
    (hb : c - inner ℝ v q ≤ b - inner ℝ v p)
    (hw : dist w (v + t • (q-p)) < t * dist q p / 2)
    (hP : dist P p ≤ 4*K*t*dist q p) (hQ : dist Q q ≤ 4*K*t*dist q p)
    (hp : b + inner ℝ v (P-p) - r/2 * dist P p ^ 2 ≤ B)
    (hq : C + inner ℝ w (q-Q) - r/2 * dist q Q ^ 2 ≤ c)
    (hgap : B - inner ℝ w P - (C - inner ℝ w Q) ≤ t/64 * dist Q P ^ 2) :
    False := by
  obtain ⟨small, gain⟩ := tilt p q v w t ht hw
  have loss := loss_bound hr ht hK hqp.le dist_nonneg dist_nonneg dist_nonneg hP hQ small.le hl
  have ip := (abs_le.mp (abs_real_inner_le_norm (w-v) (P-p))).2
  rw [← dist_eq_norm,← dist_eq_norm] at ip
  have hd : dist Q P ≤ 3 * dist q p := by
    have h := mul_le_mul_of_nonneg_right hs hqp.le
    linarith only [h,hP,hQ,dist_triangle Q q P,dist_triangle q p P,dist_comm p P]
  have htop : t/64 * dist Q P ^ 2 ≤ t/64 * (3 * dist q p) ^ 2 := by gcongr
  rw [dist_comm q Q] at hq
  simp only [inner_sub_left,inner_sub_right] at ip gain hp hq
  have hpos := mul_pos ht (sq_pos_of_pos hqp)
  linarith only [hb,ip,gain,loss,hp,hq,hgap,htop,hpos]

lemma common_support {f : Space n → WithTop ℝ} {x : Space n} {a : ℝ}
    (hp : ProxRegular f x a) (hc : SubdiffContinuous f x a) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧
    ∀ (p q v : Space n) (b c : ℝ), dist p x < d → dist q x < d → ‖v‖ < d →
      f p = ↑b → f q = ↑c → Subgrad f p v →
      b + inner ℝ v (q-p) - r/2 * dist q p ^ 2 ≤ c := by
  obtain ⟨e,r,he,hr,h⟩ := hp
  obtain ⟨s,hs,j⟩ := hc e he
  refine ⟨min e s,r,lt_min he hs,hr,?_⟩
  intro p q v b c hpx hqx hv hb hc hsub
  obtain ⟨hpe,hps⟩ := lt_min_iff.mp hpx
  obtain ⟨hve,hvs⟩ := lt_min_iff.mp hv
  have hq := (lt_min_iff.mp hqx).1
  have hb' := j p v b hsub hps hvs hb
  have bound := h p v q b hpe.le hq.le hve.le hb hb'.le hsub
  rwa [hc,WithTop.coe_le_coe] at bound

lemma finite_near (geom : H1) {f : Space n → WithTop ℝ} {x : Space n}
    {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (supp : ∀ (p q v : Space n) (b c : ℝ), dist p x < d → dist q x < d → ‖v‖ < d →
      f p = ↑b → f q = ↑c → Subgrad f p v →
      b + inner ℝ v (q-p) - r/2 * dist q p ^ 2 ≤ c)
    (z : Space n) (ε : ℝ) (hε : 0 < ε) :
    ∃ w, dist w z < ε ∧ (‖w‖ < d → {p | dist p x < d ∧ Subgrad f p w}.Finite) := by
  let A : Space n → Space n → Prop := fun p v => dist p x < d ∧ ‖v‖ < d ∧ Subgrad f p v
  have hypo : ∀ p q v w, A p v → A q w →
      -(r * dist q p ^ 2) ≤ inner ℝ (w-v) (q-p) := by
    rintro p q v w ⟨hp,hv,h⟩ ⟨hq,hw,k⟩
    obtain ⟨b,hb,_⟩ := id h
    obtain ⟨c,hc,_⟩ := id k
    have a1 := supp p q v b c hp hq hv hb hc h
    have a2 := supp q p w c b hq hp hw hc hb k
    rw [dist_comm p q] at a2
    simp only [inner_sub_left,inner_sub_right] at a1 a2 ⊢
    linarith only [a1,a2]
  obtain ⟨w,hw,hf⟩ := geom n A x d r hd hr (fun _ _ h => ⟨h.1,h.2.1⟩) hypo z ε hε
  exact ⟨w,hw,fun h => hf.subset (fun _ k => ⟨k.1,h,k.2⟩)⟩

theorem main : H1 → H2 → OMA.R_g_dmn_metric_regularity_R1_H2_R1.H2 := by
  intro geom asymp n hn f x a hls ha hmin hzero hp hc hm
  obtain ⟨d,r,hd,hr,supp⟩ := common_support hp hc
  obtain ⟨μ,K,hμ,hK,move⟩ := id hm
  obtain ⟨t,ht,hs,hl⟩ := choose_scale r K hr hK
  obtain ⟨ρ,δ,hρ,hδ,est⟩ :=
    asymp n hn f x a hls ha hmin hzero hp hc hm (t/64) (by positivity)
  let R := min (min d μ) (min ρ δ)
  have hR : 0 < R := lt_min (lt_min hd hμ) (lt_min hρ hδ)
  have rd : R ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have rm : R ≤ μ := (min_le_left _ _).trans (min_le_right _ _)
  have rp : R ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have rv : R ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  let u := min (R/4) (R/(8*t))
  have hu : 0 < u := by unfold u; positivity
  have u4 : u ≤ R/4 := min_le_left _ _
  have u8 : u*(8*t) ≤ R := (le_div_iff₀ (by positivity : 0 < 8*t)).mp (min_le_right _ _)
  have ur : u < R := by linarith only [u4,hR]
  have order : ∀ (p q v : Space n) (b c : ℝ),
      dist p x < u → dist q x < u → ‖v‖ < R/4 →
      f p = ↑b → f q = ↑c → Subgrad f p v → Subgrad f q v →
      b - inner ℝ v p ≤ c - inner ℝ v q := by
    intro p q v b c hpx hqx hv hb he hsp hsq
    by_contra! bad
    have ne : q ≠ p := by
      rintro rfl
      have eq : b = c := WithTop.coe_injective (hb.symm.trans he)
      rw [eq] at bad
      exact (lt_irrefl _ bad)
    have hqp := dist_pos.mpr ne
    have db : dist q p < 2*u := by
      linarith only [hpx,hqx,dist_triangle q x p,dist_comm x p]
    obtain ⟨w,hw,hfin⟩ := finite_near geom hd hr supp (v + t • (q-p))
      (t * dist q p / 2) (by positivity)
    have small := (tilt p q v w t ht hw).1
    have hwR : ‖w‖ < R := by
      have tri := dist_triangle w v 0
      rw [dist_zero_right,dist_zero_right] at tri
      linarith only [tri,hv,hR,small,u8,mul_lt_mul_of_pos_left db ht]
    have hvd : ‖v‖ < d := by linarith only [hv,hR,rd]
    have lift : ∀ y : Space n, dist y x < u → Subgrad f y v →
        ∃ Y : Space n, Subgrad f Y w ∧ dist Y y ≤ 4*K*t*dist q p ∧ dist Y x < R := by
      intro y hy sy
      obtain ⟨Y,sy',dy⟩ := move y w (((hy.trans ur).trans_le rm)) (hwR.trans_le rm)
        (2*t*dist q p) ⟨v,sy,small⟩
      have dy' : dist Y y ≤ 4*K*t*dist q p := by
        rw [dist_comm]
        linarith only [dy,mul_pos (mul_pos hK ht) hqp]
      refine ⟨Y,sy',dy',?_⟩
      linarith only [dy',dist_triangle Y y x,hy,u4,hR,db,mul_le_mul_of_nonneg_right hs hqp.le]
    obtain ⟨P,sP,dP,pR⟩ := lift p hpx hsp
    obtain ⟨Q,sQ,dQ,qR⟩ := lift q hqx hsq
    obtain ⟨B,hB,_⟩ := id sP
    obtain ⟨C,hC,_⟩ := id sQ
    have hwd := hwR.trans_le rd
    have pd := pR.trans_le rd
    have qd := qR.trans_le rd
    exact clash p q v P Q w b c B C t r K ht hr hK hqp hs hl bad.le hw dP dQ
      (supp p P v b B ((hpx.trans ur).trans_le rd) pd hvd hb hB hsp)
      (supp Q q w C c qd ((hqx.trans ur).trans_le rd) hwd hC he sQ)
      (est P Q w B C (pR.trans_le rp) (qR.trans_le rp) (hwR.trans_le rv) hB hC sP sQ
        ⟨d,pd,qd,hfin hwd⟩)
  refine ⟨u,R/4,hu,by positivity,?_⟩
  intro p q v b c hpx hqx hv hb he hsp hsq
  exact le_antisymm (order p q v b c hpx hqx hv hb he hsp hsq)
    (order q p v c b hqx hpx hv he hb hsq hsp)

end OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R2
