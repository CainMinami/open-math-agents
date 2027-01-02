import OMAStatements.S_mo_394324_c2

/-!
用任意自映射 T 的迭代来读数。若 R 固定零并将 T 的一步变成 s 步，
从高位向低位读入 d 时，先施行 R，再走 d 步。用一元函数记录各后缀的值。
另取与 T 交换的 U，令 U(0) 为从零走 b 步的结果。于是走 a 步 U 等于走
a * b 步 T。反方向在有限循环群上取平移作为这两个自映射。
-/

open OMA.S_mo_394324_c2

namespace MultiplicationTest

def Scale (m : M) (s : ℕ) (r t : m.F) : Prop :=
  m.ap r m.z = m.z ∧
  ∀ x, m.ap r (m.ap t x) = (m.ap t)^[s] (m.ap r x)

/-- h 存储后缀值，w 在当前数码内记录每一次迭代。 -/
def Readout (m : M) (r t d h : m.F) : Prop :=
  ∀ i, ∃ w : m.F,
    m.ap w (m.ap d i) = m.ap h i ∧
    (∀ x y, succR m x y → m.ap w y = m.ap t (m.ap w x)) ∧
    ((∀ j, m.lt i j → m.ap d j = m.z) → m.ap w m.z = m.z) ∧
    (∀ j, succR m i j → m.ap w m.z = m.ap r (m.ap h j))

def Test (m : M) (s : ℕ) (x y z : m.F) : Prop :=
  ∀ r t u a b c : m.F, Scale m s r t → Scale m s r u →
  Function.Commute (m.ap u) (m.ap t) →
  Readout m r u x a → Readout m r t y b → Readout m r t z c →
  m.ap u m.z = m.ap b m.z → m.ap a m.z = m.ap c m.z

/- 展开为原语言的公式。外层六个量词之下，函数变量从 0 开始
依次为 c, b, a, u, t, r, x, y, z。 -/

def repeatTerm (t : Fin 9) : ℕ → T 1 9 → T 1 9
  | 0, e => e
  | k+1, e => .app t (repeatTerm t k e)

lemma term_repeat (m : M) (v : Fin 1 → m.N) (w : Fin 9 → m.F)
    (t : Fin 9) (k : ℕ) (e : T 1 9) :
    term m v w (repeatTerm t k e) = (m.ap (w t))^[k] (term m v w e) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatTerm, term, ih, Function.iterate_succ_apply']

def scaleForm (s : ℕ) (r t : Fin 9) : P 0 9 :=
  .conj (.eq (.app r .zero) .zero)
    (.allN (.eq (.app r (.app t (.var 0))) (repeatTerm t s (.app r (.var 0)))))

lemma sat_scale (m : M) (v : Fin 0 → m.N) (w : Fin 9 → m.F)
    (s : ℕ) (r t : Fin 9) :
    sat m v w (scaleForm s r t) ↔ Scale m s (w r) (w t) := by
  simp only [scaleForm, sat, term, term_repeat, Fin.cons_zero, Scale]

def nextForm {n f : ℕ} (x y : Fin n) : P n f :=
  .conj (.lt (.var x) (.var y))
    (.neg (.exN (.conj (.lt (.var x.succ) (.var 0)) (.lt (.var 0) (.var y.succ)))))

lemma sat_next {n f : ℕ} (m : M) (v : Fin n → m.N) (w : Fin f → m.F)
    (x y : Fin n) : sat m v w (nextForm x y) ↔ succR m (v x) (v y) := by
  simp only [nextForm, sat, term, Fin.cons_zero, Fin.cons_succ, succR]

def readForm (r t d h : Fin 9) : P 0 9 :=
  .allN (.exF (
    .conj (.eq (.app 0 (.app d.succ (.var 0))) (.app h.succ (.var 0)))
    (.conj (.allN (.allN (.imp (nextForm 1 0)
      (.eq (.app 0 (.var 0)) (.app t.succ (.app 0 (.var 1)))))))
    (.conj (.imp (.allN (.imp (.lt (.var 1) (.var 0))
        (.eq (.app d.succ (.var 0)) .zero))) (.eq (.app 0 .zero) .zero))
      (.allN (.imp (nextForm 1 0)
        (.eq (.app 0 .zero) (.app r.succ (.app h.succ (.var 0))))))))))

lemma sat_read (m : M) (v : Fin 0 → m.N) (w : Fin 9 → m.F)
    (r t d h : Fin 9) :
    sat m v w (readForm r t d h) ↔ Readout m (w r) (w t) (w d) (w h) := by
  simp only [readForm, sat, sat_next, term, Fin.cons_zero, Fin.cons_succ, Readout]
  rfl

def body (s : ℕ) : P 0 9 :=
  .imp (scaleForm s 5 4) <|
  .imp (scaleForm s 5 3) <|
  .imp (.allN (.eq (.app 3 (.app 4 (.var 0))) (.app 4 (.app 3 (.var 0))))) <|
  .imp (readForm 5 3 6 2) <|
  .imp (readForm 5 4 7 1) <|
  .imp (readForm 5 4 8 0) <|
  .imp (.eq (.app 3 .zero) (.app 1 .zero)) (.eq (.app 2 .zero) (.app 0 .zero))

def formula (s : ℕ) : P 0 3 :=
  .allF (.allF (.allF (.allF (.allF (.allF (body s))))))

lemma sat_formula (m : M) (w : Fin 3 → m.F) (s : ℕ) :
    sat m Fin.elim0 w (formula s) ↔ Test m s (w 0) (w 1) (w 2) := by
  simp only [formula, body, sat, sat_scale, sat_read, term, Fin.cons_zero]
  rfl

/- 从语义条件推出正确性。这里无需假设任意一元函数都在函数域中。 -/

lemma through_digit {m : M} {w t : m.F}
    (step : ∀ x y, succR m x y → m.ap w y = m.ap t (m.ap w x))
    {k : ℕ} {x : m.N} (hx : num m k x) :
    m.ap w x = (m.ap t)^[k] (m.ap w m.z) := by
  induction k generalizing x with
  | zero =>
    rw [num] at hx
    subst x
    rfl
  | succ k ih =>
    rw [num] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [step y x hxy, ih hy, Function.iterate_succ_apply']

lemma scaled_iterate {m : M} {r t : m.F} {s : ℕ} (hr : Scale m s r t) (k : ℕ) :
    m.ap r ((m.ap t)^[k] m.z) = (m.ap t)^[s * k] m.z := by
  induction k with
  | zero => simpa using hr.1
  | succ k ih =>
    rw [Function.iterate_succ_apply', hr.2, ih, Nat.mul_succ, Nat.add_comm,
      Function.iterate_add_apply]

lemma split_digit (s n i : ℕ) :
    (n / s^i) % s + s * (n / s^(i+1)) = n / s^i := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]

lemma top_small {s : ℕ} (hs : 1 < s) (n : ℕ) : n / s^(Nat.log s n) < s := by
  have h := Nat.lt_pow_succ_log_self hs n
  rw [pow_succ, Nat.mul_comm] at h
  exact (Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < s) _)).2 h

lemma read_value {m : M} {s n : ℕ} {r t d h : m.F} (hs : 1 < s)
    (hd : digits m s n d) (hr : Scale m s r t) (hh : Readout m r t d h) :
    m.ap h m.z = (m.ap t)^[n] m.z := by
  obtain ⟨p, hp, hsucc, hdigit, htail⟩ := hd
  have go (i : ℕ) (hi : i ≤ Nat.log s n) :
      m.ap h (p i) = (m.ap t)^[n / s^i] m.z := by
    refine Nat.decreasingInduction
      (motive := fun j _ => m.ap h (p j) = (m.ap t)^[n / s^j] m.z) ?_ ?_ hi
    · intro j hj ih
      obtain ⟨w, hw, hwstep, _, hwstart⟩ := hh (p j)
      rw [← hw, through_digit hwstep (hdigit j hj.le),
        hwstart _ (hsucc j hj), ih, scaled_iterate hr,
        ← Function.iterate_add_apply, split_digit]
    · obtain ⟨w, hw, hwstep, hwlast, _⟩ := hh (p (Nat.log s n))
      rw [← hw, through_digit hwstep (hdigit _ le_rfl), hwlast htail,
        Nat.mod_eq_of_lt (top_small hs n)]
  simpa [hp] using go 0 (Nat.zero_le _)

lemma commute_steps {α : Type} {u t : α → α} {o : α} {b : ℕ}
    (h : Function.Commute u t) (hu : u o = t^[b] o) (a : ℕ) :
    u^[a] o = t^[a * b] o := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, h.iterate_right (a * b) o, hu,
      Nat.succ_mul, Function.iterate_add_apply]

lemma correct {s a b c : ℕ} (hs : 1 < s) (he : a * b = c) : prov s a b c (formula s) := by
  intro m _ w hx hy hz
  apply (sat_formula m w s).2
  intro r t u ha hb hc ht hu hcomm hxa hyb hzc hstart
  rw [read_value hs hy ht hyb] at hstart
  rw [read_value hs hx hu hxa, read_value hs hz ht hzc, commute_steps hcomm hstart, he]

/- 分离模型。数按标准剩余代表元排序，函数域取全体一元函数。
群运算只在外部用于挑选函数，并未加入对象语言。 -/

def segment (q : ℕ) : M where
  N := ZMod q
  F := ZMod q → ZMod q
  z := 0
  f0 := id
  lt x y := x.val < y.val
  ap g x := g x

section
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma cast_val {i : ℕ} (hi : i < q) : (i : ZMod q).val = i := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]

lemma segment_step (x y : ZMod q) :
    succR (segment q) x y ↔ y.val = x.val + 1 := by
  change (x.val < y.val ∧ ¬ ∃ z : ZMod q, x.val < z.val ∧ z.val < y.val) ↔ _
  constructor
  · rintro ⟨hlt, hgap⟩
    by_contra h
    have hk : x.val + 1 < y.val := by omega
    have hv := cast_val (hk.trans (ZMod.val_lt y))
    exact hgap ⟨↑(x.val + 1), by rw [hv]; omega, by rw [hv]; exact hk⟩
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hx, hy⟩
    omega

lemma segment_ind (p : ZMod q → Prop) (hz : p 0)
    (step : ∀ x y, p x → succR (segment q) x y → p y) (x : ZMod q) : p x := by
  have aux (i : ℕ) (hi : i < q) : p (i : ZMod q) := by
    induction i with
    | zero => simpa using hz
    | succ i ih =>
      have hi' : i < q := by omega
      apply step _ _ (ih hi')
      rw [segment_step, cast_val hi', cast_val hi]
  simpa only [ZMod.natCast_zmod_val] using aux x.val (ZMod.val_lt x)

lemma segment_theory (q : ℕ) [NeZero q] : theory (segment q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∀ x : ZMod q, ¬ x.val < (0 : ZMod q).val
    simp
  · change ∀ x y : ZMod q, x = y ∨ x.val < y.val ∨ y.val < x.val
    intro x y
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (ZMod.val_injective q h)
    · exact Or.inr (Or.inr h)
  · exact fun _ _ _ h k => Nat.lt_trans h k
  · intro n f p v w hz step
    exact segment_ind (fun x => sat (segment q) (Fin.cons x v) w p) hz step
  · change ∀ (g : ZMod q → ZMod q) (c i : ZMod q), ∃ h : ZMod q → ZMod q,
      h i = c ∧ ∀ x, x ≠ i → g x = h x
    intro g c i
    exact ⟨Function.update g i c, Function.update_self ..,
      fun x hx => (Function.update_of_ne hx c g).symm⟩
  · change ∃ x : ZMod q, ∀ y : ZMod q, x = y ∨ y.val < x.val
    have hq := NeZero.pos q
    have hk : q - 1 < q := by omega
    refine ⟨↑(q - 1), fun y => ?_⟩
    have hy := ZMod.val_lt y
    rw [cast_val hk]
    by_cases he : q - 1 = y.val
    · exact Or.inl (ZMod.val_injective q ((cast_val hk).trans he))
    · exact Or.inr (by omega)

lemma segment_num {i : ℕ} (hi : i < q) : num (segment q) i (i : ZMod q) := by
  induction i with
  | zero => exact (by simp : ((0 : ℕ) : ZMod q) = 0)
  | succ i ih =>
    have hi' : i < q := by omega
    refine ⟨(i : ZMod q), ih hi', ?_⟩
    exact (segment_step (i : ZMod q) (i.succ : ZMod q)).2 (by rw [cast_val hi, cast_val hi'])

def expansion (s n : ℕ) (i : ZMod q) : ZMod q := ↑((n / s^i.val) % s)

omit [NeZero q] in
lemma log_bound {s n : ℕ} (hn : n < q) : Nat.log s n < q :=
  lt_of_le_of_lt (Nat.log_le_self _ _) hn

lemma beyond {s n i : ℕ} (hs : 1 < s) (hi : Nat.log s n < i) : n / s^i = 0 := by
  exact Nat.div_eq_of_lt ((Nat.lt_pow_succ_log_self hs n).trans_le
    (Nat.pow_le_pow_right (by omega) hi))

lemma segment_digits {s n : ℕ} (hs : 1 < s) (hq : s < q) (hn : n < q) :
    digits (segment q) s n (expansion s n) := by
  have hk : Nat.log s n < q := log_bound hn
  refine ⟨fun i => (i : ZMod q), ?_, ?_, ?_, ?_⟩
  · exact (by simp : ((0 : ℕ) : ZMod q) = 0)
  · intro i hi
    change succR (segment q) (i : ZMod q) (↑(i+1) : ZMod q)
    rw [segment_step, cast_val (hi.trans hk), cast_val (lt_of_le_of_lt hi hk)]
  · intro i hi
    change num (segment q) _ (expansion s n (i : ZMod q))
    rw [expansion, cast_val (hi.trans_lt hk)]
    exact segment_num ((Nat.mod_lt _ (by omega : 0 < s)).trans hq)
  · intro y hy
    change (Nat.log s n : ZMod q).val < ZMod.val (n := q) y at hy
    rw [cast_val hk] at hy
    change expansion s n y = (0 : ZMod q)
    simp [expansion, beyond hs hy]

omit [NeZero q] in
lemma zero_tail {s n : ℕ} (hs : 1 < s) (hq : s < q) (hn : n < q) (i : ZMod q)
    (h : ∀ j : ZMod q, i.val < j.val → expansion s n j = 0) :
    n / s^(i.val+1) = 0 := by
  apply beyond hs
  by_contra! hsmall
  have hn0 : n ≠ 0 := by
    intro he
    subst n
    simp at hsmall
  have hk : Nat.log s n < q := log_bound hn
  have he := h (↑(Nat.log s n)) (by rw [cast_val hk]; omega)
  have ht := top_small hs n
  rw [expansion, cast_val hk, Nat.mod_eq_of_lt ht] at he
  have hv := congrArg ZMod.val he
  rw [cast_val (ht.trans hq), ZMod.val_zero] at hv
  exact (Nat.div_pos (Nat.pow_log_le_self s hn0) (pow_pos (by omega) _)).ne' hv

def shift (v x : ZMod q) : ZMod q := x + v

def stretch (s : ℕ) (x : ZMod q) : ZMod q := s * x

def suffixValue (s n : ℕ) (v i : ZMod q) : ZMod q := ↑(n / s^i.val) * v

omit [NeZero q] in
lemma shift_iter (v x : ZMod q) (k : ℕ) : (shift v)^[k] x = x + k * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shift, Nat.cast_succ]
    ring

omit [NeZero q] in
lemma shift_scale (s : ℕ) (v : ZMod q) : Scale (segment q) s (stretch s) (shift v) := by
  change stretch s (0 : ZMod q) = 0 ∧
    ∀ x : ZMod q, stretch s (shift v x) = (shift v)^[s] (stretch s x)
  refine ⟨by simp [stretch], fun x => ?_⟩
  rw [shift_iter, shift, stretch, stretch, mul_add]

lemma shift_read {s n : ℕ} (hs : 1 < s) (hq : s < q) (hn : n < q) (v : ZMod q) :
    Readout (segment q) (stretch s) (shift v) (expansion s n) (suffixValue s n v) := by
  intro i
  change ZMod q at i
  let w : ZMod q → ZMod q := fun x => (↑x.val + (s : ZMod q) * ↑(n / s^(i.val+1))) * v
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · change w (expansion s n i) = suffixValue s n v i
    have hd : n / s^i.val % s < q := (Nat.mod_lt _ (by omega : 0 < s)).trans hq
    dsimp only [w, expansion, suffixValue]
    rw [cast_val hd, ← Nat.cast_mul, ← Nat.cast_add, split_digit]
  · intro x y h
    have hv := (segment_step x y).1 h
    change w y = shift v (w x)
    dsimp only [w, shift]
    rw [hv, Nat.cast_add, Nat.cast_one]
    ring
  · intro h
    have hz := zero_tail hs hq hn i h
    change w 0 = 0
    simp [w, hz]
  · intro j hj
    have hv := (segment_step i j).1 hj
    change w 0 = stretch s (suffixValue s n v j)
    simp [w, stretch, suffixValue, hv, mul_assoc]

lemma test_on_segment {s a b c : ℕ} (hs : 1 < s) (hq : s < q)
    (ha : a < q) (hb : b < q) (hc : c < q)
    (test : Test (segment q) s (expansion s a) (expansion s b) (expansion s c)) :
    (↑(a*b) : ZMod q) = ↑c := by
  have comm : Function.Commute (shift (b : ZMod q)) (shift 1) := by
    intro x
    dsimp only [shift]
    ring
  have start : shift (b : ZMod q) 0 = suffixValue s b 1 0 := by
    simp [shift, suffixValue]
  have he := test (stretch s) (shift (1 : ZMod q)) (shift (b : ZMod q))
    (suffixValue s a (b : ZMod q)) (suffixValue s b (1 : ZMod q)) (suffixValue s c (1 : ZMod q))
    (shift_scale s (1 : ZMod q)) (shift_scale s (b : ZMod q)) comm
    (shift_read hs hq ha (b : ZMod q)) (shift_read hs hq hb 1) (shift_read hs hq hc 1) start
  change suffixValue s a (b : ZMod q) 0 = suffixValue s c 1 0 at he
  simpa [suffixValue] using he

end

lemma reflects {s a b c : ℕ} (hs : 1 < s) (h : prov s a b c (formula s)) : a * b = c := by
  let q := s + a + b + c + a*b + 1
  have hq : s < q := by unfold q; omega
  have ha : a < q := by unfold q; omega
  have hb : b < q := by unfold q; omega
  have hc : c < q := by unfold q; omega
  have hab : a * b < q := by unfold q; omega
  let _ : NeZero q := ⟨by omega⟩
  let w : Fin 3 → (segment q).F :=
    ![expansion (q := q) s a, expansion (q := q) s b, expansion (q := q) s c]
  have hsat := h (segment q) (segment_theory q) w (segment_digits hs hq ha)
    (segment_digits hs hq hb) (segment_digits hs hq hc)
  have he := test_on_segment hs hq ha hb hc ((sat_formula (segment q) w s).1 hsat)
  have hv := congrArg ZMod.val he
  rw [cast_val hab, cast_val hc] at hv
  exact hv

end MultiplicationTest

open MultiplicationTest

theorem OMA.solution : type_of% @OMA.S_mo_394324_c2.main := by
  intro s hs
  exact ⟨formula s, fun _ _ _ => ⟨correct hs, reflects hs⟩⟩
