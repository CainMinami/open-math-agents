import OMAStatements.S_mo_418877_c2

/-!
# Comparing successive weights by matching output laws

Write m = n-k-1. Merging a unit weight into the weight k increases the
probability of output zero at fixed p. We can therefore increase the new
parameter to t until the original output law is restored (`match_output`).
It suffices to show that the expected conditional entropy has decreased.

For H(j) = binEntropy(q(j)), choose c so that the merge at p leaves the
expectation of F = H - c q unchanged. The amount lost in a merge at x is
x(1-x) times `delta m k x c`. Unimodality of the first differences of F
and a binomial sign argument imply that delta stays nonnegative for x ≥ p.

The key derivative estimate (`d_nonneg`) then shows that the expectation
of F after merging decreases on [p,1]. For k ≤ m+1 we use the increasing
ratio d(k+j)/d(j), where d(j) = q(j)-q(j+1). For larger k we additionally
bound a weighted average of the entropy slopes using a binomial moment
identity (`moment`) and sum lower bounds on the slope increments (`spread`).
At t the linear correction cancels. The construction works for every p,
so taking separate suprema gives the desired result.
-/

open OMA.S_mo_418877_c2 Real Set
namespace Reciprocal
noncomputable section

def E (m : ℕ) (p : ℝ) (f : ℕ → ℝ) := trials p f m 0
variable {m k j : ℕ} {p t c : ℝ} {f h : ℕ → ℝ}

lemma shift (m j : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    trials p f m j = E m p (fun i => f (j+i)) := by
  suffices ∀ a, trials p f m (j+a) = trials p (fun i => f (j+i)) m a by
    simpa [E] using this 0
  induction m with
  | zero => simp [trials]
  | succ m ih => intro a; simp only [trials, Nat.add_assoc, ih]

lemma step (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    E (m+1) p f = (1-p)*E m p f + p*E m p (fun j => f (j+1)) := by
  unfold E
  rw [trials, shift m 1]
  simp [E, Nat.add_comm]

lemma e_add (m : ℕ) (p : ℝ) (f h : ℕ → ℝ) :
    E m p (fun j => f j + h j) = E m p f + E m p h := by
  induction m generalizing f h with
  | zero => simp [E,trials]
  | succ m ih => simp only [step, ih]; ring

lemma e_sub (m : ℕ) (p : ℝ) (f h : ℕ → ℝ) :
    E m p (fun j => f j - h j) = E m p f - E m p h := by
  induction m generalizing f h with
  | zero => simp [E,trials]
  | succ m ih => simp only [step, ih]; ring

lemma e_mul (m : ℕ) (p a : ℝ) (f : ℕ → ℝ) :
    E m p (fun j => a * f j) = a * E m p f := by
  induction m generalizing f with
  | zero => simp [E,trials]
  | succ m ih => simp only [step, ih]; ring

lemma e_right (m : ℕ) (p a : ℝ) (f : ℕ → ℝ) :
    E m p (fun j => f j * a) = a * E m p f := by
  simp only [mul_comm _ a, e_mul]

lemma e_const (m : ℕ) (p a : ℝ) : E m p (fun _ => a) = a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [step, ih]; ring

lemma e_le (hp : p ∈ Icc (0:ℝ) 1) (le : ∀ j ≤ m, f j ≤ h j) :
    E m p f ≤ E m p h := by
  induction m generalizing f h with
  | zero => exact le 0 le_rfl
  | succ m ih =>
    rw [step, step m p h]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun j hj => le j (by omega)) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (ih (f := fun j => f (j+1)) (h := fun j => h (j+1))
        fun j hj => le (j+1) (by omega)) hp.1)

lemma e_nn (hp : p ∈ Icc (0:ℝ) 1) (le : ∀ j ≤ m, 0 ≤ f j) :
    0 ≤ E m p f := (e_const m p 0).symm.le.trans (e_le hp le)

lemma collapse (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    E (m+1) p f = E m p (fun j => (1-p)*f j + p*f (j+1)) := by
  rw [step, e_add, e_mul, e_mul]

/-- The expectation of a sequence crossing zero upwards can only cross upwards. -/
lemma crossing (hp : p ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (pt : p ≤ t)
    (hf : ∀ j, 0 ≤ f j → 0 ≤ f (j+1)) (he : 0 ≤ E m p f) : 0 ≤ E m t f := by
  have keep (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (u : ℕ → ℝ)
      (hu : ∀ j, 0 ≤ u j → 0 ≤ u (j+1)) (j : ℕ) :
      0 ≤ (1-a)*u j + a*u (j+1) → 0 ≤ (1-a)*u (j+1) + a*u (j+1+1) := by
    intro h
    have b : 0 ≤ u (j+1) := by
      by_contra! h'
      have x : u j < 0 := lt_of_not_ge fun v => h'.not_ge (hu j v)
      rcases ha.1.eq_or_lt with ha0 | ha0
      · simp [← ha0] at h; exact x.not_ge h
      exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2) x.le)
        (mul_neg_of_pos_of_neg ha0 h')).not_ge h
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) b) (mul_nonneg ha.1 (hu _ b))
  induction m generalizing f with
  | zero => exact he
  | succ m ih =>
    rw [collapse]
    apply ih (keep t ht f hf)
    rw [e_add, e_mul, e_mul]
    rw [step] at he
    have up : 0 ≤ E m p f → 0 ≤ E m p (fun j => f (j+1)) := by
      clear he ih
      induction m generalizing f with
      | zero => exact hf 0
      | succ n ih => rw [collapse, collapse n p (fun j => f (j+1))]; exact ih (keep p hp f hf)
    by_cases a : 0 ≤ E m p f
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) a) (mul_nonneg ht.1 (up a))
    have b : E m p f ≤ E m p (fun j => f (j+1)) := by
      by_contra! b
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.1 (sub_nonpos.mpr b.le)]
    nlinarith [mul_nonneg (sub_nonneg.mpr pt) (sub_nonneg.mpr b)]

lemma bias (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    E (m+1) p (fun j => (j:ℝ)*f j) = (m+1:ℝ)*p*E m p (fun j => f (j+1)) := by
  induction m generalizing f with
  | zero => simp [E, trials]
  | succ m ih =>
    rw [step, ih]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, e_add, ih]
    rw [step m p (fun j => f (j+1))]
    ring

lemma bias' (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    E (m+1) p (fun j => (m+1-(j:ℝ))*f j) = (m+1:ℝ)*(1-p)*E m p f := by
  simp only [sub_mul, e_sub, e_mul, bias]
  rw [step]
  ring

lemma e_cont (m : ℕ) (f : ℕ → ℝ) : Continuous fun p => E m p f := by
  induction m generalizing f with
  | zero => exact continuous_const
  | succ m ih =>
    simp only [step]
    exact (continuous_const.sub continuous_id |>.mul (ih f)).add
      (continuous_id.mul (ih (fun j => f (j+1))))

lemma e_der (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    HasDerivAt (fun t => E (m+1) t f)
      ((m+1:ℝ) * E m p (fun j => f (j+1) - f j)) p := by
  induction m generalizing f with
  | zero =>
    simp [E, trials]
    convert (((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)).mul_const (f 0)).add
      ((hasDerivAt_id' p).mul_const (f 1)) using 1 <;> try rfl
    ring
  | succ m ih =>
    simp only [step (m+1) _ f]
    convert (((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)).mul (ih f)).add
      ((hasDerivAt_id' p).mul (ih (fun j => f (j+1)))) using 1 <;> try rfl
    simp only [Pi.sub_apply, step, e_sub, Nat.cast_succ]
    ring

def A (m k : ℕ) (p : ℝ) (f : ℕ → ℝ) :=
  (1-p)*E m p f + p*E m p (fun j => f (k+j))

lemma a_cont (m k : ℕ) (f : ℕ → ℝ) : Continuous fun p => A m k p f :=
  (continuous_const.sub continuous_id |>.mul (e_cont m f)).add
      (continuous_id.mul (e_cont m (fun j => f (k+j))))

def D (m k : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  f j - f (k+j+1) + (m-(j:ℝ))*(f j - f (j+1)) + j*(f (k+j) - f (k+j+1))

lemma a_der (m k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    HasDerivAt (fun t => A m (k+1) t f) (-E m p (D m k f)) p := by
  unfold A D
  simp only [Nat.add_right_comm k 1]
  cases m with
  | zero =>
    simp [E, trials]
    convert (((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)).mul_const (f 0)).add
      ((hasDerivAt_id' p).mul_const (f (k+1))) using 1 <;> try rfl
    ring
  | succ m =>
    convert (((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)).mul (e_der m p f)).add
      ((hasDerivAt_id' p).mul (e_der m p (fun j => f (k+j+1)))) using 1 <;> try rfl
    simp only [Pi.sub_apply, Nat.cast_succ, e_add, bias', bias, e_sub, Nat.add_assoc]
    ring

lemma merge (m k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    A m (k+1) p f - A (m+1) k p f =
      p*(1-p)*(E m p (fun j => f j - f (j+1)) -
        E m p (fun j => f (k+j) - f (k+j+1))) := by
  simp only [A, step, e_sub, Nat.add_right_comm k 1, Nat.add_assoc]
  ring

def H (j : ℕ) := binEntropy (q j)
def d (j : ℕ) : ℝ := 1 / (((j:ℝ)+5)*(j+6))
def s (j : ℕ) := (H j - H (j+1)) / d j
def F (c : ℝ) (j : ℕ) := H j - c*q j

lemma dp (j : ℕ) : 0 < d j := by unfold d; positivity

lemma dq (j : ℕ) : q j - q (j+1) = d j := by
  simp only [q, d, Nat.cast_succ]
  field_simp
  ring

lemma df (c : ℝ) (j : ℕ) : F c j - F c (j+1) = d j * (s j - c) := by
  unfold F s
  rw [mul_sub, mul_div_cancel₀ _ (dp j).ne', ← dq]
  ring

lemma bounds (j : ℕ) : log (j+4:ℝ) ≤ s j ∧ s j ≤ log (j+5:ℝ) := by
  have h : q (j+1) < q j := sub_pos.mp ((dq j).symm ▸ dp j : 0 < q j - q (j+1))
  have a : 0 < q (j+1) := by unfold q; positivity
  have b : q j < 1 := by unfold q; apply (div_lt_one (by positivity)).2; linarith [(Nat.cast_nonneg (α:=ℝ) j)]
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope binEntropy
    (fun x => log (1-x) - log x) h binEntropy_continuous.continuousOn
    (fun x hx => hasDerivAt_binEntropy (a.trans hx.1).ne' (hx.2.trans b).ne)
  have xp := a.trans hx.1
  have x1 := hx.2.trans b
  rw [dq] at he
  change _ = s j at he
  rw [← he, ← log_div (by linarith) xp.ne']
  constructor
  · apply log_le_log (by positivity)
    apply (le_div_iff₀ xp).2
    have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < j+5)).1 hx.2
    linarith
  · apply log_le_log (by exact div_pos (by linarith) xp)
    apply (div_le_iff₀ xp).2
    have hh := hx.1
    simp only [q, Nat.cast_succ] at hh
    have hh' := (div_lt_iff₀ (by positivity : (0:ℝ) < j+1+5)).1 hh
    linarith

lemma sm : Monotone s := by
  apply monotone_nat_of_le_succ
  intro j
  have ha := (bounds (j+1)).1
  rw [Nat.cast_succ, show (j:ℝ)+1+4 = j+5 by ring] at ha
  exact (bounds j).2.trans ha

lemma dm : Antitone d := by
  intro a b hab
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  unfold d
  gcongr

lemma qm : Antitone q := by
  intro a b hab
  unfold q
  gcongr

lemma ratio (k : ℕ) {i j : ℕ} (ij : i ≤ j) :
    d (k+i) * d j ≤ d (k+j) * d i := by
  have a : (i:ℝ) ≤ j := by exact_mod_cast ij
  have h (r : ℝ) : ((k:ℝ)+j+r)*(i+r) ≤ (k+i+r)*(j+r) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr a)]
  simp only [d, Nat.cast_add]
  field_simp
  nlinarith only [mul_le_mul (h 5) (h 6) (by positivity) (by positivity)]

lemma edp (m : ℕ) (hp : p ∈ Icc (0:ℝ) 1) : 0 < E m p d := by
  apply (dp m).trans_le
  rw [← e_const m p (d m)]
  exact e_le hp (fun j hj => dm hj)

def slopeMean (m : ℕ) (p : ℝ) := E m p (fun j => d j * s j) / E m p d

lemma center (m : ℕ) (hp : p ∈ Icc (0:ℝ) 1) :
    E m p (fun j => d j * (s j - slopeMean m p)) = 0 := by
  simp only [mul_sub, mul_comm _ (slopeMean m p), e_sub, e_mul]
  unfold slopeMean
  rw [div_mul_cancel₀ _ (edp m hp).ne', sub_self]

lemma tilt (k : ℕ) (hp : p ∈ Icc (0:ℝ) 1)
    (hc : E m p (fun i => d i * (s i - c)) = 0) :
    0 ≤ E m p (fun i => d (k+i) * (s i - c)) := by
  have pair (i j : ℕ) :
      d (k+j) * (d i * (s i-c)) + d (k+i) * (d j * (s j-c)) ≤
      d j * (d (k+i) * (s i-c)) + d i * (d (k+j) * (s j-c)) := by
    rcases le_total i j with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (ratio k h)) (sub_nonneg.mpr (sm h))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (ratio k h)) (sub_nonneg.mpr (sm h))]
  have aux (j : ℕ) := e_le (m := m) hp (fun i _ => pair i j)
  simp only [e_add, e_mul, e_right, hc, mul_zero, zero_add] at aux
  have a := e_le (m := m) hp (fun j _ => aux j)
  simp only [e_add, e_right, hc, mul_zero] at a
  apply nonneg_of_mul_nonneg_right _ (edp m hp)
  linarith

lemma bias_lower (hp : p ∈ Icc (0:ℝ) 1) (hf : Antitone f) (m : ℕ) :
    E m p (fun j => (j:ℝ)*f j) ≤ (m:ℝ)*p*E m p f := by
  cases m with
  | zero => simp [E,trials]
  | succ m =>
    rw [bias, Nat.cast_succ]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hp.1)
    rw [collapse]
    exact e_le hp fun j _ => by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr (hf (Nat.le_succ j)))]

def u (j : ℕ) : ℝ := d j / (j+4)
def v (j : ℕ) : ℝ := 1 / (((j:ℝ)+3)*(j+4)*(j+5))

lemma moment (m : ℕ) (hp : p ∈ Icc (0:ℝ) 1) :
    ((m:ℝ)*p+5)*E m p u ≤ (3/2)*E m p d := by
  have ha : (m:ℝ)*p*E m p u ≤ E m p (fun j => (j:ℝ)*v j) := by
    cases m with
    | zero => simp [E,trials]
    | succ m =>
      rw [bias, Nat.cast_succ]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hp.1)
      have hv : (fun j => v (j+1)) = u := by
        funext j
        simp only [v, u, d, Nat.cast_succ]
        field_simp
        ring
      rw [hv, collapse]
      apply e_le hp
      intro j _
      have h : u (j+1) ≤ u j := by
        unfold u
        have dd := (dp j).le
        gcongr
        · exact dm (Nat.le_succ j)
        · omega
      nlinarith only [mul_nonneg hp.1 (sub_nonneg.mpr h)]
  have hb (j : ℕ) : (j:ℝ)*v j + 5*u j ≤ (3/2)*d j := by
    unfold v u d
    field_simp
    nlinarith [sq_nonneg ((j:ℝ)-1)]
  have h := e_le (m:=m) hp fun j _ => hb j
  rw [e_add, e_mul, e_mul] at h
  linarith


lemma log_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ x / y - 1 := by
  rw [← log_div hx.ne' hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

lemma mean_lower (m : ℕ) (hp : p ∈ Icc (0:ℝ) 1) :
    log ((m:ℝ)*p+5) - slopeMean m p ≤ 1/2 := by
  let b := (m:ℝ)*p+5
  have bp : 0 < b := by have := hp.1; unfold b; positivity
  have h (j : ℕ) : log b * d j - d j*s j ≤ b*u j - d j := by
    have hh := (sub_le_sub_left (bounds j).1 (log b)).trans (log_bound bp (by positivity))
    calc
      _ = d j * (log b - s j) := by ring
      _ ≤ d j * (b / (j+4:ℝ) - 1) := mul_le_mul_of_nonneg_left hh (dp j).le
      _ = _ := by unfold u; ring
  have he := e_le (m:=m) hp fun j _ => h j
  simp only [e_sub, e_mul] at he
  have hh : b*E m p u ≤ 3/2*E m p d := moment m hp
  change log b - _ ≤ _
  unfold slopeMean
  rw [sub_le_comm, le_div_iff₀ (edp m hp)]
  linarith

lemma upper (m k : ℕ) (hp : p ∈ Icc (0:ℝ) 1) :
    E m p (fun j => d (k+j)*(s j - slopeMean m p)) ≤
      (1/2)*E m p (fun j => d (k+j)) := by
  let b := (m:ℝ)*p+5
  have bp : 0 < b := by have := hp.1; unfold b; positivity
  have h (j : ℕ) : b * (d (k+j)*(s j - slopeMean m p)) ≤
      (b/2 - m*p)*d (k+j) + j*d (k+j) := by
    have a := log_bound (by positivity : (0:ℝ) < j+5) bp
    have a' := (le_div_iff₀ bp).mp (show log (j+5:ℝ) - log b + 1 ≤ (j+5)/b by linarith)
    have hl : log b - slopeMean m p ≤ 1/2 := mean_lower m hp
    have hh' : b*(s j - slopeMean m p) ≤ b/2 - m*p + j := by
      have eb : b = (m:ℝ)*p+5 := rfl
      nlinarith only [eb, a', mul_le_mul_of_nonneg_left (bounds j).2 bp.le,
        mul_le_mul_of_nonneg_left hl bp.le]
    nlinarith only [mul_le_mul_of_nonneg_right hh' (dp (k+j)).le]
  have he := e_le (m:=m) hp fun j _ => h j
  simp only [e_add, e_mul] at he
  have ha := bias_lower hp (f:=fun j => d (k+j))
    (fun i j hij => dm (Nat.add_le_add_left hij k)) m
  apply le_of_mul_le_mul_left _ bp
  linarith

/- The increments of the adjusted entropy form a unimodal sequence.
They are samples of a unimodal function, by the mean value theorem. -/
def curve (c x : ℝ) := c * (1 / (x+5)) - binEntropy (1 / (x+5))
def speed (c x : ℝ) := (log (x+4)-c)/(x+5)^2
def accel (c x : ℝ) := ((x+5)/(x+4) - 2*(log (x+4)-c))/(x+5)^3

lemma curve_der (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (curve c) (speed c x) x := by
  have hp : 0 < 1 / (x+5) := by positivity
  have hq : 1 / (x+5) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have dh := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).add_const 5)
    (show x+5 ≠ 0 by positivity)
  have de := (hasDerivAt_binEntropy hp.ne' hq.ne).comp x dh
  convert (dh.const_mul c).sub de using 1 <;> try rfl
  change speed c x = c * _ - (log (1 - 1 / (x+5)) - log (1 / (x+5))) * _
  rw [← log_div (by linarith) hp.ne', show (1-1/(x+5))/(1/(x+5)) = x+4 by field_simp; ring]
  unfold speed
  ring

lemma speed_der (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (speed c) (accel c x) x := by
  have dh := (((hasDerivAt_id' x).add_const 4).log (by dsimp; positivity)).sub_const c
  convert dh.div (((hasDerivAt_id' x).add_const 5).pow 2) (by dsimp; positivity) using 1 <;> try rfl
  unfold accel
  norm_num
  field_simp

lemma mvt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (f g : ℝ → ℝ)
    (hf : ∀ {x}, 0 ≤ x → HasDerivAt f (g x) x) :
    ∃ x ∈ Ioo a b, g x = (f b - f a) / (b-a) :=
  exists_hasDerivAt_eq_slope f g hab
    (fun _ hx => (hf (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => hf (ha.trans hx.1.le))

lemma falling (c : ℝ) {x y z : ℝ} (hx : 0 ≤ x) (xy : x < y) (yz : y < z)
    (h : speed c y ≤ speed c x) : speed c z ≤ speed c y := by
  obtain ⟨a, ha, ea⟩ := mvt hx xy _ _ (speed_der c)
  obtain ⟨b, hb, eb⟩ := mvt (hx.trans xy.le) yz _ _ (speed_der c)
  have ap := hx.trans_lt ha.1
  have ab := ha.2.trans hb.1
  have bp := ap.trans ab
  have aa : accel c a ≤ 0 := ea.trans_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr xy.le))
  unfold accel at aa
  rw [div_le_iff₀ (by positivity), zero_mul] at aa
  have hh : (b+5)/(b+4) ≤ (a+5)/(a+4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hl := log_le_log (by positivity : 0 < a+4) (show a+4 ≤ b+4 by linarith)
  have bn : accel c b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [eb, div_le_iff₀ (sub_pos.mpr yz), zero_mul] at bn
  exact sub_nonpos.mp bn

def g (c : ℝ) (j : ℕ) := F c j - F c (j+1)

lemma sample (c : ℝ) (j : ℕ) :
    ∃ x ∈ Ioo (j:ℝ) (j+1), speed c x = g c j := by
  obtain ⟨x, hx, he⟩ := mvt (Nat.cast_nonneg (α:=ℝ) j) (lt_add_one _) _ _ (curve_der c)
  refine ⟨x, hx, he.trans ?_⟩
  simp only [curve, g, F, H, q, Nat.cast_succ]
  ring

lemma fall_g (c : ℝ) {i j l : ℕ} (ij : i < j) (jl : j < l)
    (h : g c j ≤ g c i) : g c l ≤ g c j := by
  obtain ⟨x, hx, ex⟩ := sample c i
  obtain ⟨y, hy, ey⟩ := sample c j
  obtain ⟨z, hz, ez⟩ := sample c l
  rw [← ex, ← ey] at h
  rw [← ey, ← ez]
  exact falling c ((Nat.cast_nonneg i).trans hx.1.le)
    (hx.2.trans_le (by exact (show (i:ℝ)+1 ≤ j by exact_mod_cast ij).trans hy.1.le))
    (hy.2.trans_le (by exact (show (j:ℝ)+1 ≤ l by exact_mod_cast jl).trans hz.1.le)) h

lemma cross_g (c : ℝ) (hk : 1 ≤ k) (j : ℕ) (h : 0 ≤ g c j - g c (k+j)) :
    0 ≤ g c (j+1) - g c (k+(j+1)) := by
  apply sub_nonneg.mpr
  rcases le_total (g c (j+1)) (g c j) with h1 | h1
  · exact fall_g c (by omega : j < j+1) (by omega) h1
  · exact (fall_g c (by omega : j < k+j) (by omega) (sub_nonneg.mp h)).trans
      ((sub_nonneg.mp h).trans h1)

def L (k : ℕ) (c : ℝ) (j : ℕ) := d (k+j) * (s j-c)
def W (k j : ℕ) := d (k+j) / ((k:ℝ)+j+4)

lemma inc {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (j : ℕ) :
    ((i:ℝ)-1)*W k j ≤ d (i+j)*(s (i+j) - s j) := by
  have a : (1:ℝ) ≤ i := by exact_mod_cast hi
  have b : (i:ℝ) ≤ k := by exact_mod_cast hik
  have h1 : ((i:ℝ)-1)/(i+j+4) ≤ s (i+j) - s j := by
    have hl := log_bound (by positivity : (0:ℝ) < j+5) (by positivity : (0:ℝ) < i+j+4)
    have lo := (bounds (i+j)).1
    rw [Nat.cast_add] at lo
    have hh : ((i:ℝ)-1)/(i+j+4) = 1 - (j+5)/(i+j+4) := by field_simp; ring
    linarith [(bounds j).2]
  unfold W
  rw [show ((i:ℝ)-1)*(d (k+j)/(k+j+4)) = d (k+j)*(((i:ℝ)-1)/(k+j+4)) by ring]
  apply mul_le_mul (dm (by omega)) _ (by apply div_nonneg (by linarith) (by positivity)) (dp _).le
  exact le_trans (by gcongr) h1

lemma spread (k j : ℕ) (c : ℝ) :
    (q j - q (k+j+1))*(s j-c) + (k:ℝ)*(k-1)/2*W k j ≤ F c j - F c (k+j+1) := by
  suffices ∀ i : ℕ, i ≤ k →
      (q j - q (i+j+1))*(s j-c) + (i:ℝ)*(i-1)/2*W k j ≤ F c j - F c (i+j+1) from
    this k le_rfl
  intro i
  induction i with
  | zero => simp [dq, df]
  | succ i ih =>
    intro hi
    have a := inc (by omega : 1 ≤ i+1) hi j
    have b := df c (i+1+j)
    have h := dq (i+1+j)
    rw [Nat.add_right_comm i 1] at a b h ⊢
    push_cast at a ⊢
    linarith only [a, b, congrArg (fun x => x * (s j - c)) h, ih (by omega)]

/-- A multiple of the merge difference can be removed from the derivative. -/
lemma decomp (m j : ℕ) (hk : 1 ≤ k) (c r : ℝ) (hr : 0 ≤ r) :
    r * (g c j - g c (k+j)) + ((m:ℝ)+6-r)*g c j -
      ((k:ℝ)+5-r)*L k c j + ((k:ℝ)-1)*(k/2+j+r)*W k j ≤ D m k (F c) j := by
  have a := spread k j c
  have b := mul_le_mul_of_nonneg_left (inc hk le_rfl j)
    (show 0 ≤ (j:ℝ)+r by positivity)
  have q0 : q j = ((j:ℝ)+6)*d j := by unfold q d; field_simp
  have q1 : q (k+j+1) = ((k:ℝ)+j+5)*d (k+j) := by
    simp only [q, d, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [q0, q1] at a
  unfold D g L
  rw [df c j, df c (k+j)]
  linarith only [a,b]

lemma coeff (j : ℕ) (hk : m+2 ≤ k) (hm : 1 ≤ m) :
    ((k:ℝ)+5-(2*m/3+4)) * (1/2) * d (k+j) ≤
      ((k:ℝ)-1)*(k/2+j+(2*m/3+4))*W k j := by
  have a : (1:ℝ) ≤ m := by exact_mod_cast hm
  have b : (m:ℝ)+2 ≤ k := by exact_mod_cast hk
  unfold W
  rw [← mul_div_assoc _ (d (k+j)), le_div_iff₀ (by positivity)]
  have ht : ((k:ℝ)+5-(2*m/3+4)) * (1/2) * (k+j+4) ≤
      ((k:ℝ)-1)*(k/2+j+(2*m/3+4)) := by
    have h1 : (3:ℝ) ≤ k := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg (α:=ℝ) j),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h1)]
  linarith only [mul_le_mul_of_nonneg_right ht (dp (k+j)).le]

lemma budget (hj : j ≤ m) (hk : m+2 ≤ k) :
    ((k:ℝ)+5-(2*m/3+4))*d (k+j) ≤ ((m:ℝ)+6-(2*m/3+4))*d j := by
  have a : (j:ℝ) ≤ m := by exact_mod_cast hj
  have b : (m:ℝ)+2 ≤ k := by exact_mod_cast hk
  have h1 : ((k:ℝ)+5-(2*m/3+4))*d (k+j) ≤ ((m:ℝ)+6-(2*m/3+4))*d j := by
    apply le_of_mul_le_mul_right _ (dp m)
    have h2 : ((k:ℝ)+5-(2*m/3+4))*d (k+m) ≤ ((m:ℝ)+6-(2*m/3+4))*d m := by
      simp only [d, Nat.cast_add]
      field_simp
      have h3 : (3*(k:ℝ)-2*m+3)*(m+6) ≤ ((k:ℝ)+m+6)^2 := by
        nlinarith [sq_nonneg (2*(k:ℝ)-m-6)]
      have h4 : ((k:ℝ)+m+6)*(m+5) ≤ ((k:ℝ)+m+5)*(m+6) := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (m:ℝ)+5),
        mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (k:ℝ)+m+6)]
    linarith only [mul_le_mul_of_nonneg_left (ratio k hj)
      (show 0 ≤ (k:ℝ)+5-(2*m/3+4) by linarith), mul_le_mul_of_nonneg_right h2 (dp j).le]
  exact h1

def delta (m k : ℕ) (p c : ℝ) := E m p (fun j => g c j - g c (k+j))
def weight (m k : ℕ) (p : ℝ) := E m p (fun j => d j - d (k+j))

lemma wp (m : ℕ) (hk : 1 ≤ k) (hp : p ∈ Icc (0:ℝ) 1) : 0 < weight m k p := by
  have pos (j : ℕ) : 0 < d j - d (k+j) := by
    apply sub_pos.mpr
    unfold d
    apply one_div_lt_one_div_of_lt (by positivity)
    have h : j < k+j := by omega
    gcongr
  suffices ∀ (n : ℕ) (f : ℕ → ℝ), (∀ j, 0 < f j) → 0 < E n p f from
    this m _ pos
  intro n
  induction n with
  | zero => exact fun f hf => hf 0
  | succ n ih =>
    intro f hf
    rw [step]
    rcases hp.1.eq_or_lt with he | he
    · simpa [← he] using ih f hf
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp.2) (ih f hf).le)
      (mul_pos he (ih _ (fun j => hf (j+1))))

lemma delta_change (m k : ℕ) (p c b : ℝ) :
    delta m k p c = delta m k p b + (b-c)*weight m k p := by
  unfold delta weight
  rw [← e_mul, ← e_add]
  congr 1
  funext j
  unfold g
  simp only [df]
  ring

lemma centered (m k : ℕ) (hp : p ∈ Icc (0:ℝ) 1) :
    delta m k p (slopeMean m p) ≤ 0 := by
  unfold delta g
  rw [e_sub]
  simp only [df, center m hp, zero_sub, neg_nonpos]
  apply (tilt k hp (center m hp)).trans
  exact e_le hp fun j _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (sm (by omega : j ≤ k+j)) _) (dp _).le

lemma choose_c (m : ℕ) (hk : 1 ≤ k) (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ c, delta m k p c = 0 := by
  refine ⟨delta m k p 0 / weight m k p, ?_⟩
  rw [delta_change _ _ _ _ 0, zero_sub, neg_mul, div_mul_cancel₀ _ (wp m hk hp).ne']
  ring

lemma below (hk : 1 ≤ k) (hp : p ∈ Icc (0:ℝ) 1) (hc : 0 ≤ delta m k p c) :
    c ≤ slopeMean m p := by
  rw [delta_change m k p c (slopeMean m p)] at hc
  by_contra! a
  linarith only [hc, centered m k hp, mul_neg_of_neg_of_pos (sub_neg.mpr a) (wp m hk hp)]

lemma mean_g (m : ℕ) (hp : p ∈ Icc (0:ℝ) 1) (c : ℝ) :
    E m p (g c) = (slopeMean m p - c)*E m p d := by
  have h : g c = fun j => d j*(s j-slopeMean m p) + (slopeMean m p-c)*d j := by
    funext j; unfold g; rw [df]; ring
  rw [h, e_add, center m hp, e_mul, zero_add]

lemma mean_L (m k : ℕ) (p c : ℝ) :
    E m p (L k c) = E m p (L k (slopeMean m p)) +
      (slopeMean m p - c)*E m p (fun j => d (k+j)) := by
  rw [← e_mul, ← e_add]
  congr 1
  funext j
  unfold L
  ring

lemma d_bound (hk : 1 ≤ k) (hp : p ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ delta m k p c) (r : ℝ) (hr : 0 ≤ r) (z : ℕ → ℝ)
    (hz : ∀ j, z j ≤ ((k:ℝ)-1)*(k/2+j+r)*W k j) :
    ((m:ℝ)+6-r)*E m p (g c) - ((k:ℝ)+5-r)*E m p (L k c) + E m p z ≤
      E m p (D m k (F c)) := by
  apply le_trans (b := r*delta m k p c + ((m:ℝ)+6-r)*E m p (g c) -
      ((k:ℝ)+5-r)*E m p (L k c) + E m p z)
  · linarith only [mul_nonneg hr hc]
  unfold delta
  rw [← e_mul, ← e_mul, ← e_mul, ← e_add, ← e_sub, ← e_add]
  exact e_le hp fun j _ => (add_le_add le_rfl (hz j)).trans (decomp m j hk c r hr)

lemma d_small (hk : 1 ≤ k) (hp : p ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ delta m k p c) (h : k ≤ m+1) : 0 ≤ E m p (D m k (F c)) := by
  have hl : 0 ≤ E m p (L k c) := by
    rw [mean_L]
    exact add_nonneg (tilt k hp (center m hp))
      (mul_nonneg (sub_nonneg.mpr (below hk hp hc)) (e_nn hp fun j _ => (dp _).le))
  have a : (k:ℝ)+5 ≤ m+6 := by
    have : (k:ℝ) ≤ m+1 := by exact_mod_cast h
    linarith
  have h0 := d_bound hk hp hc (m+6) (by positivity) (fun _ => 0) (by
    intro j
    have hj : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold W d
    have h1 : 0 ≤ (k:ℝ)-1 := by linarith
    positivity)
  rw [e_const] at h0
  linarith only [h0, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) hl]

lemma d_large (hk : 1 ≤ k) (hp : p ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ delta m k p c) (h : m+2 ≤ k) (hm : 1 ≤ m) :
    0 ≤ E m p (D m k (F c)) := by
  let r := 2*(m:ℝ)/3+4
  have h0 := d_bound hk hp hc r (by unfold r; positivity)
    (fun j => ((k:ℝ)+5-r)*(1/2)*d (k+j)) (fun j => coeff j h hm)
  rw [mean_g m hp, mean_L, e_mul] at h0
  have h1 : ((k:ℝ)+5-r)*E m p (fun j => d (k+j)) ≤ ((m:ℝ)+6-r)*E m p d := by
    rw [← e_mul, ← e_mul]
    exact e_le hp fun j hj => budget hj h
  have h2 : 0 ≤ (k:ℝ)+5-r := by
    have : (m:ℝ)+2 ≤ k := by exact_mod_cast h
    unfold r
    linarith
  have hu : E m p (L k (slopeMean m p)) ≤ (1/2)*E m p (fun j => d (k+j)) := upper m k hp
  linarith only [h0, mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (below hk hp hc)),
    mul_le_mul_of_nonneg_left hu h2]


lemma d_nonneg (hk : 1 ≤ k) (hp : p ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ delta m k p c) : 0 ≤ E m p (D m k (F c)) := by
  by_cases h : k ≤ m+1
  · exact d_small hk hp hc h
  by_cases hm : 1 ≤ m
  · exact d_large hk hp hc (by omega) hm
  have em : m = 0 := by omega
  subst m
  have h0 := below hk hp hc
  have sc : c ≤ s 0 := by
    simpa [slopeMean, E, trials, mul_div_cancel_left₀ _ (dp 0).ne'] using h0
  have hf : Antitone (F c) := by
    apply antitone_nat_of_succ_le
    intro j
    apply sub_nonneg.mp
    rw [df]
    exact mul_nonneg (dp j).le (sub_nonneg.mpr (sc.trans (sm (Nat.zero_le j))))
  simpa [E, trials, D] using sub_nonneg.mpr (hf (Nat.zero_le (k+1)))

lemma adjusted (hk : 1 ≤ k) (hp : p ∈ Icc (0:ℝ) 1)
    (hc : delta m k p c = 0) (ht : t ∈ Icc p 1) :
    A m (k+1) t (F c) ≤ A (m+1) k p (F c) := by
  have he : A m (k+1) p (F c) = A (m+1) k p (F c) := by
    apply sub_eq_zero.mp
    rw [merge]
    unfold delta g at hc
    rw [e_sub] at hc
    rw [hc, mul_zero]
  rw [← he]
  have hn : AntitoneOn (fun x => A m (k+1) x (F c)) (Icc p 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -E m x (D m k (F c)))
      (convex_Icc _ _) (a_cont m (k+1) (F c)).continuousOn
    · intro x _
      exact (a_der m k x (F c)).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Icc p 1 := interior_subset hx
      have hx0 : x ∈ Icc (0:ℝ) 1 := ⟨hp.1.trans hx'.1,hx'.2⟩
      exact neg_nonpos.mpr (d_nonneg hk hx0
        (crossing hp hx0 hx'.1 (cross_g c hk) hc.ge))
  exact hn ⟨le_rfl,hp.2⟩ ht ht.1


lemma match_output (m k : ℕ) (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ t ∈ Icc p 1, A m (k+1) t q = A (m+1) k p q := by
  apply intermediate_value_Icc' hp.2 (a_cont m (k+1) q).continuousOn
  constructor
  · have last (n : ℕ) (f : ℕ → ℝ) : E n 1 f = f n := by
      induction n generalizing f with
      | zero => rfl
      | succ n ih => rw [step, ih (fun j => f (j+1))]; ring
    have h1 : A m (k+1) 1 q = q (k+1+m) := by simp [A,last]
    rw [h1]
    have h2 : q (k+1+m) ≤ E (m+1) p q := by
      rw [← e_const (m+1) p (q (k+1+m))]
      exact e_le hp fun j hj => qm (by omega)
    have h3 : q (k+1+m) ≤ E (m+1) p (fun j => q (k+j)) := by
      rw [← e_const (m+1) p (q (k+1+m))]
      exact e_le hp fun j hj => qm (by omega)
    unfold A
    linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left h3 hp.1]
  · apply sub_nonneg.mp
    rw [merge]
    simp only [dq]
    exact mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
      (sub_nonneg.mpr (e_le hp fun j _ => dm (by omega)))

lemma a_linear (m k : ℕ) (p c : ℝ) :
    A m k p (F c) = A m k p H - c*A m k p q := by
  unfold A F
  simp only [e_sub, e_mul]
  ring

lemma av (n k : ℕ) (p : ℝ) (f : ℕ → ℝ) : average n k p f = A (n-k) k p f := by
  unfold average A
  rw [shift (n-k) k]
  rfl

lemma improve (hk : 1 ≤ k) (hp : p ∈ Icc (0:ℝ) 1) (m : ℕ) :
    ∃ t ∈ Icc (0:ℝ) 1, binEntropy (A (m+1) k p q) - A (m+1) k p H ≤
      binEntropy (A m (k+1) t q) - A m (k+1) t H := by
  obtain ⟨t,ht,he⟩ := match_output m k hp
  obtain ⟨c,hc⟩ := choose_c m hk hp
  have h := adjusted hk hp hc ht
  rw [a_linear, a_linear, he] at h
  refine ⟨t, ⟨hp.1.trans ht.1, ht.2⟩, ?_⟩
  rw [he]
  linarith

lemma info_cont (n k : ℕ) : Continuous (information n k) := by
  unfold information
  simp only [av]
  exact (binEntropy_continuous.comp (a_cont (n-k) k q)).sub (a_cont (n-k) k H)

end
end Reciprocal

open Reciprocal

theorem OMA.solution : type_of% @OMA.S_mo_418877_c2.main := by
  intro n k hk hkn
  unfold capacity
  apply csSup_le ((nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨t,ht,he⟩ := improve hk hp (n-(k+1))
  apply le_trans _ (le_csSup (isCompact_Icc.bddAbove_image
    (info_cont n (k+1)).continuousOn) (mem_image_of_mem _ ht))
  simp only [information, av, show n-k = n-(k+1)+1 by omega]
  exact he
