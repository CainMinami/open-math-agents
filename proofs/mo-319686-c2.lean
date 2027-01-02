import OMAStatements.S_mo_319686_c2

open OMA.S_mo_319686_c2 Filter

namespace EuclidArithmetic

section Upper

variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  (D : DiscreteNat M) {E : M → M → M} (I : BoundedInduction E)

omit [IsStrictOrderedRing M] in
include D in
private lemma one_le_of_positive {x : M} (hx : 0 < x) : 1 ≤ x := by
  simpa using D.2.1 0 x hx

include D in
private lemma bounded_quotient {d a : M} (hd : 0 < d) (h : d ∣ a) :
    ∃ q ≤ a, a = d * q := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, le_mul_of_one_le_left (D.1 q) (one_le_of_positive D hd), rfl⟩

/- 在上界 n 固定时，以 (n+1)^i 为界，找出公倍数构造第一次失败的位置。
   在最内层等式中，变量 0, 1, 2 分别表示商、除数、公倍数。 -/
include D I in
private lemma multiple (e0 : ∀ a, E a 0 = 1) (es : ∀ a b, E a (b + 1) = E a b * a)
    (n : M) : ∃ m : M, PrimeMultiple n m := by
  let P := fun i : M => ∃ m ≤ E (n + 1) i, 0 < m ∧
    ∀ d ≤ i, 0 < d → ∃ q ≤ m, m = d * q
  suffices h : P n by
    obtain ⟨m, _, hm, h⟩ := h
    refine ⟨m, hm, fun d hd hp => ?_⟩
    obtain ⟨q, _, hq⟩ := h d hd (zero_lt_one.trans hp.1)
    exact ⟨q, hq⟩
  by_contra bad
  let f : BF := .conj (.neg (.lt (.var 1) (.var 0)))
    (.neg (.ex (.exp (.add (.var 1) .one) (.var 0))
      (.conj (.lt .zero (.var 0))
        (.all (.var 1) (.imp (.lt .zero (.var 0))
          (.ex (.var 1) (.eq (.var 2) (.mul (.var 1) (.var 0)))))))))
  have hmin := I f (fun _ => n)
  change (∃ i, ¬ n < i ∧ ¬ P i) →
    ∃ i, (¬ n < i ∧ ¬ P i) ∧ ∀ j, (¬ n < j ∧ ¬ P j) → i ≤ j at hmin
  obtain ⟨i, ⟨hin, hi⟩, hleast⟩ := hmin ⟨n, lt_irrefl _, bad⟩
  apply hi
  rcases (D.1 i).eq_or_lt with h | h
  · subst i
    exact ⟨1, (e0 _).ge, zero_lt_one, fun _ hd hp => (hp.not_ge hd).elim⟩
  obtain ⟨j, hj⟩ := D.2.2 _ _ (one_le_of_positive D h)
  rw [add_comm] at hj
  have hji : j < i := hj ▸ lt_add_of_pos_right j zero_lt_one
  have hprev : P j := by
    by_contra hf
    exact hji.not_ge (hleast j ⟨not_lt.mpr (hji.le.trans (le_of_not_gt hin)), hf⟩)
  obtain ⟨m, hm, hm0, hdiv⟩ := hprev
  have hb : m * i ≤ E (n + 1) i := by
    calc
      m * i ≤ E (n + 1) j * (n + 1) :=
        mul_le_mul hm ((le_of_not_gt hin).trans (le_add_of_nonneg_right zero_le_one))
          (D.1 _) (D.1 _)
      _ = E (n + 1) i := by rw [hj, es]
  refine ⟨m * i, hb, mul_pos hm0 h, fun d hdi hd => bounded_quotient D hd ?_⟩
  rcases hdi.eq_or_lt with rfl | hlt
  · exact dvd_mul_left _ _
  have hdj : d ≤ j := (add_le_add_iff_right (1 : M)).mp (hj ▸ D.2.1 d i hlt)
  obtain ⟨q, _, hq⟩ := hdiv d hdj hd
  exact dvd_mul_of_dvd_left ⟨q, hq⟩ _

include D I in
private lemma prime_factor (a : M) (ha : 1 < a) : ∃ p : M, IsPrime p ∧ p ∣ a := by
  let f : BF := .conj (.lt .one (.var 0))
    (.ex (.var 1) (.eq (.var 2) (.mul (.var 1) (.var 0))))
  have hmin := I f (fun _ => a)
  let P := fun d : M => 1 < d ∧ ∃ q ≤ a, a = d * q
  change (∃ d, P d) → ∃ d, P d ∧ ∀ e, P e → d ≤ e at hmin
  obtain ⟨p, ⟨hp, q, _, hq⟩, hleast⟩ := hmin ⟨a, ha, 1, ha.le, (mul_one _).symm⟩
  have hpa : p ∣ a := ⟨q, hq⟩
  refine ⟨p, ⟨hp, fun d hd => ?_⟩, hpa⟩
  have hp0 := zero_lt_one.trans hp
  obtain ⟨k, hk⟩ := hd
  have hd0 : 0 < d := (D.1 d).lt_of_ne (by
    intro he
    exact hp0.ne' (by rw [hk, ← he, zero_mul]))
  have hk0 : 0 < k := (D.1 k).lt_of_ne (by
    intro he
    exact hp0.ne' (by rw [hk, ← he, mul_zero]))
  rcases (one_le_of_positive D hd0).eq_or_lt with he | hgt
  · exact Or.inl he.symm
  right
  apply le_antisymm
  · rw [hk]
    exact le_mul_of_one_le_right hd0.le (one_le_of_positive D hk0)
  · exact hleast d ⟨hgt, bounded_quotient D hd0 (dvd_trans ⟨k, hk⟩ hpa)⟩

include D I in
private lemma upper (e0 : ∀ a, E a 0 = 1) (es : ∀ a b, E a (b + 1) = E a b * a)
    (n : M) : ∃ m : M, PrimeMultiple n m ∧ ∃ p : M, IsPrime p ∧ n < p ∧ p ∣ m + 1 := by
  obtain ⟨m, hm⟩ := multiple D I e0 es n
  obtain ⟨p, hp, hpm⟩ := prime_factor D I (m + 1) (lt_add_of_pos_left 1 hm.1)
  refine ⟨m, hm, p, hp, ?_, hpm⟩
  by_contra! h
  obtain ⟨r, hr⟩ := hm.2 p h hp
  obtain ⟨s, hs⟩ := hpm
  have hrs : r < s := by
    by_contra! hsr
    have hle := mul_le_mul_of_nonneg_left hsr (D.1 p)
    rw [← hr, ← hs] at hle
    exact (lt_add_of_pos_right m zero_lt_one).not_ge hle
  have hle := mul_le_mul_of_nonneg_left (D.2.1 r s hrs) (D.1 p)
  rw [mul_add, mul_one, ← hr, ← hs] at hle
  exact hp.1.not_ge ((add_le_add_iff_left m).mp hle)

end Upper

noncomputable section

/- 在自然数的超幂中，取被某个标准次数的多项式控制的初段。 -/
private abbrev U := hyperfilter ℕ
private abbrev H := Germ (U : Filter ℕ) ℕ
private def seq (f : ℕ → ℕ) : H := ↑f

private lemma seq_eq {f g : ℕ → ℕ} : seq f = seq g ↔ ∀ᶠ i in U, f i = g i :=
  Germ.coe_eq

private lemma seq_le {f g : ℕ → ℕ} : seq f ≤ seq g ↔ ∀ᶠ i in U, f i ≤ g i :=
  Germ.coe_le

private lemma seq_lt {f g : ℕ → ℕ} : seq f < seq g ↔ ∀ᶠ i in U, f i < g i :=
  Germ.coe_lt

private def B : H := seq (fun i => i + 2)

private lemma two_le_B : 2 ≤ B :=
  (seq_le (f := fun _ => 2) (g := fun i => i + 2)).mpr
    (Eventually.of_forall fun _ => Nat.le_add_left _ _)

private def cut : Subsemiring H where
  carrier := {x | ∃ k : ℕ, x ≤ B ^ k}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨k, hx⟩ ⟨l, hy⟩
    exact ⟨k + l, by rw [pow_add]; exact mul_le_mul hx hy zero_le zero_le⟩
  add_mem' := by
    rintro x y ⟨k, hx⟩ ⟨l, hy⟩
    have hb : 1 ≤ B := one_le_two.trans two_le_B
    refine ⟨k + l + 1, ?_⟩
    calc
      x + y ≤ B ^ (k+l) + B ^ (k+l) :=
        add_le_add (hx.trans (pow_le_pow_right₀ hb (Nat.le_add_right k l)))
          (hy.trans (pow_le_pow_right₀ hb (Nat.le_add_left l k)))
      _ ≤ B ^ (k+l+1) := by
        rw [← mul_two, pow_succ]
        exact mul_le_mul_of_nonneg_left two_le_B zero_le

private abbrev C := ↥cut

private lemma initial {x : H} {y : C} (h : x ≤ y.val) : x ∈ cut := by
  obtain ⟨k, hk⟩ := y.property
  exact ⟨k, h.trans hk⟩

private lemma represent (x : C) : ∃ f : ℕ → ℕ, x.val = seq f := by
  exact Germ.inductionOn x.val (p := fun t => ∃ f, t = seq f) (fun f => ⟨f, rfl⟩)

private lemma discrete_cut : DiscreteNat C := by
  refine ⟨fun x => (show (0 : H) ≤ x.val from zero_le), ?_, ?_⟩
  · intro x y h
    obtain ⟨f, hf⟩ := represent x
    obtain ⟨g, hg⟩ := represent y
    change x.val < y.val at h
    change x.val + 1 ≤ y.val
    rw [hf, hg] at h ⊢
    exact (seq_le (f := fun i => f i + 1) (g := g)).mpr (seq_lt.mp h)
  · intro x y h
    obtain ⟨z, hz⟩ := exists_add_of_le (show x.val ≤ y.val from h)
    have hz' : z ≤ y.val := hz ▸ le_add_self
    exact ⟨⟨z, initial hz'⟩, Subtype.ext hz⟩

/- 逐项、逐公式证明有界公式在初段中保持真值。
   w i 是第 i 个坐标上的整个变量赋值。 -/
private def Env (v : ℕ → C) (w : ℕ → ℕ → ℕ) : Prop :=
  ∀ j, (v j).val = seq (fun i => w i j)

private lemma push_env {v w} (h : Env v w) {x : C} {f} (hx : x.val = seq f) :
    Env (push x v) (fun i => push (f i) (w i)) := by
  rintro (_ | j)
  · exact hx
  · exact h j

private def plain {A : Type} [Zero A] (_ _ : A) : A := 0

private lemma eval_term (t : Tm) {v w} (h : Env v w) :
    (t.eval plain v).val = seq (fun i => t.eval plain (w i)) := by
  induction t with
  | var j => exact h j
  | zero | one | exp => rfl
  | add a b ha hb =>
    change (a.eval plain v).val + (b.eval plain v).val = _
    rw [ha, hb]
    rfl
  | mul a b ha hb =>
    change (a.eval plain v).val * (b.eval plain v).val = _
    rw [ha, hb]
    rfl

private lemma select_nat {R : ℕ → ℕ → Prop} (h : ∀ᶠ i in U, ∃ n, R i n) :
    ∃ f : ℕ → ℕ, ∀ᶠ i in U, R i (f i) :=
  ⟨fun i => Classical.epsilon (R i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

private lemma transfer_ex {b : C} {g} (hb : b.val = seq g)
    {P : C → Prop} {Q : ℕ → ℕ → Prop}
    (ht : ∀ (x : C) (f : ℕ → ℕ), x.val = seq f → (P x ↔ ∀ᶠ i in U, Q i (f i))) :
    (∃ x ≤ b, P x) ↔ ∀ᶠ i in U, ∃ n ≤ g i, Q i n := by
  constructor
  · rintro ⟨x, hx, hp⟩
    obtain ⟨f, hf⟩ := represent x
    change x.val ≤ b.val at hx
    rw [hf, hb] at hx
    exact ((seq_le.mp hx).and ((ht x f hf).mp hp)).mono fun i hi => ⟨f i, hi⟩
  · intro he
    obtain ⟨f, hf⟩ := select_nat he
    have hle : seq f ≤ b.val := by
      rw [hb]
      exact seq_le.mpr (hf.mono fun _ hi => hi.1)
    let x : C := ⟨seq f, initial hle⟩
    exact ⟨x, hle, (ht x f rfl).mpr (hf.mono fun _ hi => hi.2)⟩

private lemma transfer (p : BF) {v w} (h : Env v w) :
    p.holds plain v ↔ ∀ᶠ i in U, p.holds plain (w i) := by
  induction p generalizing v w with
  | eq a b =>
    simp only [BF.holds, ← Subtype.val_inj, eval_term a h, eval_term b h, seq_eq]
  | lt a b =>
    change (a.eval plain v).val < (b.eval plain v).val ↔ _
    rw [eval_term a h, eval_term b h]
    exact seq_lt
  | neg p ih =>
    simp only [BF.holds, ih h, Ultrafilter.eventually_not]
  | conj p q ih iq =>
    simp only [BF.holds, ih h, iq h, eventually_and]
  | imp p q ih iq =>
    simp only [BF.holds, ih h, iq h, Ultrafilter.eventually_imp]
  | ex t p ih =>
    simp only [BF.holds]
    exact transfer_ex (eval_term t h) (Q := fun i n => p.holds plain (push n (w i)))
      (fun _ _ hx => ih (push_env h hx))
  | all t p ih =>
    simp only [BF.holds]
    rw [← not_iff_not, ← Ultrafilter.eventually_not]
    simp only [not_forall, exists_prop]
    exact transfer_ex (eval_term t h) (P := fun x => ¬ p.holds plain (push x v))
      (Q := fun i n => ¬ p.holds plain (push n (w i)))
      (fun _ _ hx => by rw [Ultrafilter.eventually_not, ih (push_env h hx)])

private lemma cut_induction : BoundedInduction (fun _ _ : C => 0) := by
  classical
  intro p v
  change (∃ x, p.holds plain (push x v)) →
    ∃ x, p.holds plain (push x v) ∧ ∀ y, p.holds plain (push y v) → x ≤ y
  rintro ⟨x, hx⟩
  choose a ha using fun j => represent (v j)
  let w := fun i j => a j i
  have hv : Env v w := ha
  let R := fun i n => p.holds plain (push n (w i))
  obtain ⟨f, hf⟩ := represent x
  have he : ∀ᶠ i in U, R i (f i) := (transfer p (push_env hv hf)).mp hx
  have hm : ∀ᶠ i in U, ∃ n, R i n ∧ ∀ k, R i k → n ≤ k := by
    filter_upwards [he] with i hi
    have h : ∃ n, R i n := ⟨_, hi⟩
    exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩
  obtain ⟨g, hg⟩ := select_nat hm
  have hle : seq g ≤ x.val := by
    rw [hf]
    exact seq_le.mpr ((hg.and he).mono fun _ hi => hi.1.2 _ hi.2)
  let z : C := ⟨seq g, initial hle⟩
  have hz : z.val = seq g := rfl
  refine ⟨z, (transfer p (push_env hv hz)).mpr (hg.mono fun _ hi => hi.1), ?_⟩
  intro y hy
  obtain ⟨b, hb⟩ := represent y
  have hy' := (transfer p (push_env hv hb)).mp hy
  change z.val ≤ y.val
  rw [hz, hb]
  exact seq_le.mpr ((hg.and hy').mono fun _ hi => hi.1.2 _ hi.2)

/- Bertrand 定理只在元理论中使用。每增加一个二倍区间就能从公倍数
   中剥去一个新的素因子，因而公倍数超过任意预先指定的多项式界。 -/
private lemma growth (a : ℕ) (ha : 0 < a) (k m : ℕ) (hm : 0 < m)
    (h : ∀ d ≤ 2 ^ k * a, Nat.Prime d → d ∣ m) : a ^ k ≤ m := by
  induction k generalizing m with
  | zero => simpa using (show 1 ≤ m from hm)
  | succ k ih =>
    rw [pow_succ', mul_assoc] at h
    obtain ⟨p, hp, hlt, hle⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ k * a) (by positivity)
    obtain ⟨q, rfl⟩ := h p hle hp
    have hq : 0 < q := Nat.pos_of_ne_zero (by intro he; simp [he] at hm)
    have hdiv : ∀ d ≤ 2 ^ k * a, Nat.Prime d → d ∣ q := by
      intro d hd pd
      have hdp := hd.trans_lt hlt
      rcases pd.dvd_mul.mp (h d (hdp.le.trans hle) pd) with he | he
      · exact ((hp.eq_one_or_self_of_dvd d he).elim pd.ne_one hdp.ne).elim
      · exact he
    rw [pow_succ']
    have hap : a ≤ p :=
      (le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))).trans hlt.le
    exact Nat.mul_le_mul hap (ih q hq hdiv)
private lemma transfer_prime {x : C} {p : ℕ → ℕ} (hx : x.val = seq p)
    (hp : ∀ᶠ i in U, Nat.Prime (p i)) : IsPrime x := by
  constructor
  · change (1 : H) < x.val
    rw [hx]
    exact (seq_lt (f := fun _ => 1) (g := p)).mpr (hp.mono fun _ hi => hi.one_lt)
  · rintro d ⟨q, hq⟩
    obtain ⟨f, hf⟩ := represent d
    obtain ⟨g, hg⟩ := represent q
    have he : x.val = d.val * q.val := congrArg Subtype.val hq
    rw [hx, hf, hg] at he
    have hfg := (seq_eq (f := p) (g := fun i => f i * g i)).mp he
    have hd : ∀ᶠ i in U, f i = 1 ∨ f i = p i :=
      (hp.and hfg).mono fun i hi => hi.1.eq_one_or_self_of_dvd _ ⟨g i, hi.2⟩
    rcases Ultrafilter.eventually_or.mp hd with h | h
    · exact Or.inl (Subtype.ext (hf.trans ((seq_eq (g := fun _ => 1)).mpr h)))
    · exact Or.inr (Subtype.ext (hf.trans ((seq_eq.mpr h).trans hx.symm)))

private lemma no_multiple : ∃ n : C, ¬ ∃ m : C, PrimeMultiple n m := by
  let n : C := ⟨B ^ 2, 2, le_rfl⟩
  have hn : n.val = seq (fun i => (i + 2) ^ 2) := rfl
  refine ⟨n, ?_⟩
  rintro ⟨m, hm, hd⟩
  obtain ⟨f, hf⟩ := represent m
  obtain ⟨k, hk⟩ := m.property
  change (0 : H) < m.val at hm
  rw [hf] at hm hk
  have hpos := (seq_lt (f := fun _ => 0) (g := f)).mp hm
  have hsmall := (seq_le (f := f) (g := fun i => (i+2) ^ k)).mp hk
  have hlarge : ∀ᶠ i in U, 2 ^ (k+1) ≤ i :=
    (eventually_ge_atTop _).filter_mono Nat.hyperfilter_le_atTop
  have hmiss : ∀ᶠ i in U, ∃ p ≤ (i + 2) ^ 2, Nat.Prime p ∧ ¬ p ∣ f i := by
    filter_upwards [hpos, hsmall, hlarge] with i hi hs hl
    by_contra! hall
    have hbound : 2 ^ (k+1) * (i+2) ≤ (i+2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (hl.trans (Nat.le_add_right _ _))
    have hg := growth (i+2) (by omega) (k+1) (f i) hi
      (fun d h pd => hall d (h.trans hbound) pd)
    exact (pow_lt_pow_right₀ (by omega : 1 < i + 2) (Nat.lt_succ_self k)).not_ge (hg.trans hs)
  obtain ⟨p, hp⟩ := select_nat hmiss
  have hle : seq p ≤ n.val := by
    rw [hn]
    exact seq_le.mpr (hp.mono fun _ hi => hi.1)
  let x : C := ⟨seq p, initial hle⟩
  have hx : x.val = seq p := rfl
  have hprime := transfer_prime hx (hp.mono fun _ hi => hi.2.1)
  obtain ⟨q, hq⟩ := hd x hle hprime
  obtain ⟨g, hg⟩ := represent q
  have he : m.val = x.val * q.val := congrArg Subtype.val hq
  rw [hf, hx, hg] at he
  have hfg := (seq_eq (f := f) (g := fun i => p i * g i)).mp he
  obtain ⟨i, hi, hmul⟩ := (hp.and hfg).exists
  exact hi.2.2 ⟨g i, hmul⟩

end
end EuclidArithmetic

open EuclidArithmetic

theorem OMA.solution : type_of% @OMA.S_mo_319686_c2.main := by
  constructor
  · intro M _ _ _ D E e0 es I
    exact upper D I e0 es
  · intro h
    obtain ⟨n, hn⟩ := no_multiple
    exact hn (h C discrete_cut cut_induction n)
