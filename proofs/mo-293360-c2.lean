import OMAStatements.S_mo_293360_c2
open OMA.S_mo_293360_c2 Filter Topology
noncomputable section

namespace Example293360

def g (x : ℝ) := (x^6 - 2*x^4 + x^2)/8
def d (x : ℝ) := (6*x^5 - 8*x^3 + 2*x)/8
def e (x : ℝ) := (30*x^4 - 24*x^2 + 2)/8
def F (p : ℝ × ℝ) := p.1^2 / 2 + p.2 / 2 + p.2^2
def H (p : ℝ × ℝ) := p.2 + g p.1

lemma adjust {u : ℝ → ℝ} {a b c : ℝ} (h : HasDerivAt u b a) (eq : b = c) :
    HasDerivAt u c a := eq ▸ h

lemma dg {u : ℝ → ℝ} {a b : ℝ} (hu : HasDerivAt u b a) :
    HasDerivAt (fun t => g (u t)) (d (u a) * b) a := by
  refine adjust ((((hu.fun_pow 6).fun_sub ((hu.fun_pow 4).const_mul 2)).fun_add
    (hu.fun_pow 2)).div_const 8) ?_
  norm_num [g, d]
  ring

lemma dd {u : ℝ → ℝ} {a b : ℝ} (hu : HasDerivAt u b a) :
    HasDerivAt (fun t => d (u t)) (e (u a) * b) a := by
  refine adjust (((((hu.fun_pow 5).const_mul 6).fun_sub ((hu.fun_pow 3).const_mul 8)).fun_add
    (hu.const_mul 2)).div_const 8) ?_
  norm_num [d, e]
  ring

lemma regular (x y : ℝ) : dy H x y = 1 := by
  exact ((hasDerivAt_id' y).add_const (g x)).deriv

lemma formula (x y m : ℝ) :
    kkt F H (x,y,m) = (x + m*d x, 1/2 + 2*y + m, y + g x) := by
  have a : dx F x y = x := by
    unfold dx F
    rw [(((((hasDerivAt_id' x).fun_pow 2).div_const 2).add_const (y/2)).add_const
      (y^2)).deriv]
    norm_num
  have b : dy F x y = 1/2 + 2*y := by
    unfold dy F
    rw [((((hasDerivAt_id' y).div_const 2).const_add (x^2/2)).fun_add
      ((hasDerivAt_id' y).fun_pow 2)).deriv]
    norm_num
  have c : dx H x y = d x := by
    simpa [dx, H] using ((dg (hasDerivAt_id' x)).const_add y).deriv
  simp [kkt, a, b, c, regular, H]

lemma line (x a : ℝ) :
    HasDerivAt (fun t : ℝ => x + t * (a-x)) (a-x) 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (a-x)).const_add x)

lemma system (x y m a b c : ℝ) :
    step F H (x,y,m) (a,b,c) ↔
      a + c*d x + m*e x*(a-x) = 0 ∧ 1/2 + 2*b + c = 0 ∧
      b + g x + d x*(a-x) = 0 := by
  have hx := line x a
  have hy := line y b
  have hm := line m c
  have ha := (hx.fun_add (hm.fun_mul (dd hx))).deriv
  have hb := (((hy.const_mul 2).const_add (1/2)).fun_add hm).deriv
  have hc := (hy.fun_add (dg hx)).deriv
  simp only [step, lin, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.smul_mk,
    smul_eq_mul, formula]
  rw [ha, hb, hc]
  simp only [zero_mul, add_zero]
  apply and_congr
  · constructor <;> intro h <;> linarith
  apply and_congr <;> constructor <;> intro h <;> linarith

def bad (n : ℕ) : State := (if n % 2 = 0 then 1 else -1, 0, -1/2)
def good (n : ℕ) : State := (if n = 0 then 1 else 0, 0, if n = 0 then 0 else -1/2)

lemma bad_run : run F H bad := by
  rintro n ⟨a,b,c⟩
  rcases show n % 2 = 0 ∨ n % 2 = 1 by omega with hn | hn
  · have ht : (n+1) % 2 = 1 := by omega
    norm_num [bad, hn, ht, system, d, e, g, Prod.mk.injEq]
    constructor <;> rintro ⟨h,i,j⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith
  · have ht : (n+1) % 2 = 0 := by omega
    norm_num [bad, hn, ht, system, d, e, g, Prod.mk.injEq]
    constructor <;> rintro ⟨h,i,j⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

lemma good_run : run F H good := by
  rintro (_ | n) ⟨a,b,c⟩
  · norm_num [good, system, d, e, g]
    intro _
    constructor <;> rintro ⟨h,i⟩ <;> constructor <;> linarith
  · norm_num [good, system, d, e, g, Prod.mk.injEq]
    constructor <;> rintro ⟨h,i,j⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

lemma oscillates : ¬ ∃ p, Tendsto bad atTop (𝓝 p) := by
  rintro ⟨p,h⟩
  have even : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have he : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 p.1) := by
    simpa [Function.comp_def, bad] using ((continuous_fst.tendsto p).comp h).comp even
  have ho : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 p.1) := by
    have hh : ∀ n : ℕ, (2*n+1)%2 = 1 := by intro n; omega
    simpa [Function.comp_def, bad, hh] using ((continuous_fst.tendsto p).comp h).comp odd
  linarith [tendsto_nhds_unique he tendsto_const_nhds,
    tendsto_nhds_unique ho tendsto_const_nhds]

lemma minimum (a b : ℝ) (h : H (a,b) = 0) : F (0,0) ≤ F (a,b) := by
  norm_num [F]
  by_cases ha : a^2 ≤ 1
  · change b + (a^6 - 2*a^4 + a^2)/8 = 0 at h
    nlinarith [mul_nonneg (sq_nonneg (a^2)) (sub_nonneg.mpr ha), sq_nonneg a,
      sq_nonneg (a^2), sq_nonneg b]
  · nlinarith [sq_nonneg (b+1/4)]

end Example293360
open Example293360

theorem OMA.solution : type_of% @OMA.S_mo_293360_c2.main := by
  refine ⟨F,H,1,0,-1/2,bad,good,(0,0,-1/2),?_,?_,?_,?_,?_,?_,bad_run,
    oscillates,?_,good_run,?_,?_,minimum⟩
  · unfold F
    fun_prop
  · unfold H g
    fun_prop
  · simp [regular]
  · norm_num [H,g]
  · intro t ht
    norm_num [OMA.S_mo_293360_c2.residual, formula, d]
    have hn : 1/2+t ≠ 0 := by intro he; apply ht; linarith
    nlinarith [sq_pos_of_ne_zero hn]
  · norm_num [bad]
  · norm_num [good]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [good, hn.ne']
  · norm_num [formula, g, d, Prod.ext_iff]
