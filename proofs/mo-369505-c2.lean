import OMAStatements.S_mo_369505_c2

namespace OMA.S_mo_369505_c2


namespace Q
variable (M : Q)

theorem embed : Function.Injective M.num := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact (M.nz _ h.symm).elim
  | succ m ih =>
    cases n with
    | zero => exact (M.nz _ h).elim
    | succ n => exact congrArg Nat.succ (ih (M.inj h))

@[simp] theorem add_num (a b : ℕ) : M.add (M.num a) (M.num b) = M.num (a+b) := by
  induction b with
  | zero => exact M.az _
  | succ b ih => rw [num, M.asuc, ih]; rfl

@[simp] theorem mul_num (a b : ℕ) : M.mul (M.num a) (M.num b) = M.num (a*b) := by
  induction b with
  | zero => exact M.mz _
  | succ b ih => rw [num, M.msuc, ih, add_num, Nat.mul_succ]

def leq (x y : M.D) := ∃ d, M.add d x = y

theorem small {x : M.D} {n : ℕ} (h : M.leq x (M.num n)) :
    ∃ i ≤ n, x = M.num i := by
  obtain ⟨d, hd⟩ := h
  induction n generalizing x with
  | zero =>
    rcases M.pred x with rfl | ⟨u, rfl⟩
    · exact ⟨0, le_rfl, rfl⟩
    · rw [M.asuc] at hd
      exact (M.nz _ hd).elim
  | succ n ih =>
    rcases M.pred x with rfl | ⟨u, rfl⟩
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · rw [M.asuc] at hd
      obtain ⟨i, hi, rfl⟩ := ih (M.inj hd)
      exact ⟨i+1, Nat.succ_le_succ hi, rfl⟩

@[simp] theorem le_num (i j : ℕ) : M.leq (M.num i) (M.num j) ↔ i ≤ j := by
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := M.small h
    exact (M.embed e).symm ▸ hk
  · intro h
    exact ⟨M.num (j-i), by rw [M.add_num, Nat.sub_add_cancel h]⟩

theorem splitAt (n : ℕ) (y : M.D) :
    (∃ i ≤ n, y = M.num i) ∨ M.leq (M.num (n+1)) y := by
  induction n generalizing y with
  | zero =>
    rcases M.pred y with rfl | ⟨u, rfl⟩
    · exact .inl ⟨0, le_rfl, rfl⟩
    · exact .inr ⟨u, by change M.add u (M.s M.z) = _; rw [M.asuc, M.az]⟩
  | succ n ih =>
    rcases M.pred y with rfl | ⟨u, rfl⟩
    · exact .inl ⟨0, Nat.zero_le _, rfl⟩
    rcases ih u with ⟨i, hi, rfl⟩ | ⟨d, rfl⟩
    · exact .inl ⟨i+1, Nat.succ_le_succ hi, rfl⟩
    · exact .inr ⟨d, M.asuc _ _⟩
end Q


abbrev F := Form Empty
abbrev E {n : ℕ} (p : F n) (M : Q) := p.eval M Empty.elim
abbrev R (p : F 2) (M : Q) := Holds p M Empty.elim

open Term Form

def leF : F 2 := ex (eq (add (var 0) (var 1)) (var 2))
def L {n} (a b : Term n) : F n := leF.sub ![a,b]
def B {n} (p : F 2) (a b : Term n) : F n := p.sub ![a,b]
def C {n} (p : F 3) (a b c : Term n) : F n := p.sub ![a,b,c]

variable {n : ℕ} (M : Q)
theorem evalL (v : Fin n → M.D) (a b : Term n) :
    (L a b).eval M Empty.elim v ↔ M.leq (a.val M v) (b.val M v) := Iff.rfl

theorem evalB (v : Fin n → M.D) (a b : Term n) (p : F 2) :
    (B p a b).eval M Empty.elim v ↔ R p M (a.val M v) (b.val M v) := by
  unfold B R Holds
  rw [Form.eval]
  have h : (fun i => (![a,b] i).val M v) = ![a.val M v, b.val M v] := by
    funext i; fin_cases i <;> rfl
  rw [h]

theorem evalC (v : Fin n → M.D) (a b c : Term n) (p : F 3) :
    (C p a b c).eval M Empty.elim v ↔ E p M ![a.val M v, b.val M v, c.val M v] := by
  unfold C E
  rw [Form.eval]
  have h : (fun i => (![a,b,c] i).val M v) = ![a.val M v,b.val M v,c.val M v] := by
    funext i; fin_cases i <;> rfl
  rw [h]

def pairF : F 3 :=
  conj (L (var 0) (var 2)) (conj (L (var 1) (var 2))
    (disj (conj (L (succ (var 0)) (var 1))
      (eq (add (mul (var 1) (var 1)) (var 0)) (var 2)))
      (conj (L (var 1) (var 0))
        (eq (add (add (mul (var 0) (var 0)) (var 0)) (var 1)) (var 2)))))

theorem pairSpec (a b : ℕ) (z : M.D) :
    E pairF M ![M.num a, M.num b,z] ↔ M.num (Nat.pair a b) = z := by
  unfold E pairF
  simp only [Form.eval, evalL]
  change M.leq (M.num a) z ∧ M.leq (M.num b) z ∧
    (M.leq (M.num (a+1)) (M.num b) ∧ M.add (M.mul (M.num b) (M.num b)) (M.num a) = z ∨
     M.leq (M.num b) (M.num a) ∧ M.add (M.add (M.mul (M.num a) (M.num a)) (M.num a)) (M.num b) = z) ↔ _
  simp only [Q.add_num, Q.mul_num, Q.le_num]
  constructor
  · rintro ⟨_, _, ⟨h,e⟩ | ⟨h,e⟩⟩
    · rwa [Nat.pair, if_pos (show a < b from h)]
    · rwa [Nat.pair, if_neg (not_lt.mpr h)]
  · rintro rfl
    have ha := Nat.unpair_left_le (Nat.pair a b)
    have hb := Nat.unpair_right_le (Nat.pair a b)
    rw [Nat.unpair_pair] at ha hb
    refine ⟨(M.le_num _ _).2 ha, (M.le_num _ _).2 hb, ?_⟩
    unfold Nat.pair
    split
    · exact .inl ⟨by omega, rfl⟩
    · exact .inr ⟨by omega, rfl⟩

theorem unpairSpec (x y : M.D) (k : ℕ) :
    E pairF M ![x,y,M.num k] ↔ x = M.num k.unpair.1 ∧ y = M.num k.unpair.2 := by
  constructor
  · intro h
    have h' : M.leq x (M.num k) ∧ M.leq y (M.num k) ∧ _ := h
    obtain ⟨a, _, rfl⟩ := M.small h'.1
    obtain ⟨b, _, rfl⟩ := M.small h'.2.1
    have e := M.embed ((pairSpec M a b _).mp h)
    rw [← e, Nat.unpair_pair]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rw [pairSpec, Nat.pair_unpair]


/- 余数和商都加上界，以便在 Q 中把标准输入的见证限制到标准数。 -/
def remF : F 3 :=
  conj (L (var 2) (var 1)) (ex (conj (L (var 0) (var 1))
    (eq (add (var 3) (mul (succ (var 2)) (var 0))) (var 1))))

theorem remSpec (a b : ℕ) (y : M.D) :
    E remF M ![M.num a,M.num b,y] ↔ M.num (a % (b+1)) = y := by
  unfold E remF
  simp only [Form.eval, evalL]
  change M.leq y (M.num b) ∧ (∃ q, M.leq q (M.num a) ∧
    M.add y (M.mul (M.num (b+1)) q) = M.num a) ↔ _
  constructor
  · rintro ⟨hy,q,hq,e⟩
    obtain ⟨r,hr,rfl⟩ := M.small hy
    obtain ⟨d,_,rfl⟩ := M.small hq
    rw [M.mul_num, M.add_num] at e
    rw [← M.embed e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr)]
  · rintro rfl
    exact ⟨(M.le_num _ _).2 (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))),
      M.num (a/(b+1)), (M.le_num _ _).2 (Nat.div_le_self _ _),
      by rw [M.mul_num, M.add_num, Nat.mod_add_div]⟩

def betaF : F 3 :=
  ex (ex (conj (C pairF (var 1) (var 0) (var 2))
    (C remF (var 1) (mul (succ (var 3)) (var 0)) (var 4))))

theorem betaSpec (k i : ℕ) (y : M.D) :
    E betaF M ![M.num k,M.num i,y] ↔ M.num (k.beta i) = y := by
  unfold E betaF
  simp only [Form.eval, evalC]
  change (∃ a b, E pairF M ![a,b,M.num k] ∧
    E remF M ![a,M.mul (M.num (i+1)) b,y]) ↔ _
  simp only [unpairSpec, and_assoc, exists_and_left, exists_eq_left, Q.mul_num, remSpec, Nat.beta]

/-- 只在计算有结果时要求公式精确刻画其唯一值。 -/
def Tracks (p : F 2) (f : ℕ →. ℕ) : Prop :=
  ∀ (M : Q) (a b : ℕ), b ∈ f a → ∀ y, R p M (M.num a) y ↔ M.num b = y

def pairOut (p q : F 2) : F 2 :=
  ex (ex (conj (B p (var 2) (var 1))
    (conj (B q (var 2) (var 0)) (C pairF (var 1) (var 0) (var 3)))))

theorem tracksPair {p q : F 2} {f g : ℕ →. ℕ} (hp : Tracks p f) (hq : Tracks q g) :
    Tracks (pairOut p q) (fun n => Nat.pair <$> f n <*> g n) := by
  intro M a b h y
  simp [Seq.seq] at h
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  unfold R Holds pairOut
  simp only [Form.eval, evalB, evalC]
  change (∃ x z, R p M (M.num a) x ∧ R q M (M.num a) z ∧ E pairF M ![x,z,y]) ↔ _
  simp only [hp M a u hu, hq M a v hv, exists_and_left, exists_eq_left', pairSpec]

def composeF (p q : F 2) : F 2 :=
  ex (conj (B q (var 1) (var 0)) (B p (var 0) (var 2)))

theorem tracksComp {p q : F 2} {f g : ℕ →. ℕ} (hp : Tracks p f) (hq : Tracks q g) :
    Tracks (composeF p q) (fun n => g n >>= f) := by
  intro M a b h y
  obtain ⟨u,hu,hb⟩ := Part.mem_bind_iff.mp h
  unfold R Holds composeF
  simp only [Form.eval, evalB]
  change (∃ x, R q M (M.num a) x ∧ R p M x y) ↔ _
  simp only [hq M a u hu, exists_eq_left', hp M u b hb]

def findF (p : F 2) : F 2 :=
  conj (ex (conj (C pairF (var 1) (var 2) (var 0)) (B p (var 0) zero)))
    (all (imp (L (succ (var 0)) (var 2))
      (all (imp (C pairF (var 2) (var 1) (var 0))
        (imp (B p (var 0) zero) (eq (succ zero) zero))))))

theorem tracksFind {p : F 2} {f : ℕ →. ℕ} (hp : Tracks p f) :
    Tracks (findF p) (fun a => Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)) := by
  intro M a b h y
  have hb := Nat.rfind_spec h
  simp at hb
  have earlier (i : ℕ) (hi : i < b) : ¬ R p M (M.num (Nat.pair a i)) M.z := by
    have h' := Nat.rfind_min h hi
    simp at h'
    obtain ⟨v,hv,hn⟩ := h'
    intro e
    exact hn (M.embed (show M.num v = M.num 0 from (hp M _ _ hv _).mp e))
  unfold R Holds findF
  simp only [Form.eval, evalC, evalB, evalL]
  change (∃ z, E pairF M ![M.num a,y,z] ∧ R p M z M.z) ∧
    (∀ i, M.leq (M.s i) y → ∀ z, E pairF M ![M.num a,i,z] →
      R p M z M.z → M.s M.z = M.z) ↔ _
  constructor
  · rintro ⟨⟨z,hz,hp'⟩,hl⟩
    rcases M.splitAt b y with ⟨i,hi,rfl⟩ | hbig
    · rw [pairSpec] at hz
      subst z
      rcases hi.eq_or_lt with rfl | hlt
      · rfl
      · exact (earlier i hlt hp').elim
    · exact (M.nz _ (hl (M.num b) hbig _ ((pairSpec M a b _).mpr rfl)
        ((hp M _ 0 hb _).mpr rfl))).elim
  · rintro rfl
    refine ⟨⟨_,(pairSpec M a b _).mpr rfl,(hp M _ 0 hb _).mpr rfl⟩, ?_⟩
    intro i hi z hz he
    obtain ⟨k,hk,ek⟩ := M.small hi
    cases k with
    | zero => exact (M.nz _ ek).elim
    | succ k =>
      have ei : i = M.num k := M.inj ek
      subst i
      rw [pairSpec] at hz
      subst z
      exact (earlier k hk he).elim


/- 每个可解码的后继值都必须有可解码的前驱值。
   即使模型中的非标准编码不能唯一解码，也能反向追溯到初值。 -/
def nextF (q : F 2) : F 3 :=
  all (imp (C betaF (var 3) (succ (var 2)) (var 0))
    (ex (conj (C betaF (var 4) (var 3) (var 0))
      (ex (conj (C pairF (var 4) (var 1) (var 0))
        (ex (conj (C pairF (var 4) (var 1) (var 0))
          (B q (var 0) (var 3)))))))))

def Next (q : F 2) (a i k : M.D) :=
  ∀ v, E betaF M ![k,M.s i,v] →
    ∃ u, E betaF M ![k,i,u] ∧ ∃ t, E pairF M ![i,u,t] ∧
      ∃ w, E pairF M ![a,t,w] ∧ R q M w v

theorem nextSpec (q : F 2) (a i k : M.D) :
    E (nextF q) M ![a,i,k] ↔ Next M q a i k := by
  unfold E nextF
  simp only [Form.eval, evalC, evalB]
  exact Iff.rfl

def traceF (p q : F 2) : F 3 :=
  ex (conj (C betaF (var 0) (var 2) (var 3))
    (conj (all (imp (C betaF (var 1) zero (var 0)) (B p (var 2) (var 0))))
      (all (imp (L (succ (var 0)) (var 3)) (C (nextF q) (var 2) (var 0) (var 1))))))

def precF (p q : F 2) : F 2 :=
  ex (ex (conj (C pairF (var 1) (var 0) (var 2))
    (C (traceF p q) (var 1) (var 0) (var 3))))

theorem traceSpec (p q : F 2) (a n : ℕ) (y : M.D) :
    E (traceF p q) M ![M.num a,M.num n,y] ↔
    ∃ k, E betaF M ![k,M.num n,y] ∧
      (∀ u, E betaF M ![k,M.num 0,u] → R p M (M.num a) u) ∧
      (∀ i : ℕ, i < n → Next M q (M.num a) (M.num i) k) := by
  unfold E traceF
  simp only [Form.eval, evalC, evalB, evalL, nextSpec]
  refine exists_congr fun k => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  change (∀ i, M.leq (M.s i) (M.num n) → Next M q (M.num a) i k) ↔ _
  constructor
  · intro h i hi
    exact h _ ((M.le_num (i+1) n).mpr hi)
  · intro h i hi
    obtain ⟨j,hj,ej⟩ := M.small hi
    cases j with
    | zero => exact (M.nz _ ej).elim
    | succ j =>
      rw [show i = M.num j from M.inj ej]
      exact h j hj

theorem codeSeq (t : ℕ → ℕ) (n : ℕ) : ∃ k : ℕ, ∀ i ≤ n, k.beta i = t i := by
  let l := List.ofFn fun i : Fin (n+1) => t i
  refine ⟨Nat.unbeta l, fun i hi => ?_⟩
  have hi' : i < l.length := by simpa [l] using Nat.lt_succ_of_le hi
  calc
    _ = l[i] := Nat.beta_unbeta_coe l ⟨i,hi'⟩
    _ = t i := by simp only [l, List.getElem_ofFn]

def run (f g : ℕ →. ℕ) (a : ℕ) (n : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (f a)
    (fun i r => r.bind fun u => g (Nat.pair a (Nat.pair i u))) n

theorem runSeq {f g : ℕ →. ℕ} {a n b : ℕ} (h : b ∈ run f g a n) :
    ∃ t : ℕ → ℕ, t n = b ∧ t 0 ∈ f a ∧
      ∀ i < n, t (i+1) ∈ g (Nat.pair a (Nat.pair i (t i))) := by
  induction n generalizing b with
  | zero => exact ⟨fun _ => b,rfl,h,by simp⟩
  | succ n ih =>
    change b ∈ (run f g a n).bind (fun u => g (Nat.pair a (Nat.pair n u))) at h
    obtain ⟨u,hu,hb⟩ := Part.mem_bind_iff.mp h
    obtain ⟨t,rfl,h0,ht⟩ := ih hu
    refine ⟨fun i => if i = n+1 then b else t i, by simp, by simpa using h0, ?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
    · simpa using hb
    · simp only [if_neg (show i+1 ≠ n+1 by omega), if_neg (show i ≠ n+1 by omega)]
      exact ht i hlt

theorem tracksTrace {p q : F 2} {f g : ℕ →. ℕ} (hp : Tracks p f) (hq : Tracks q g)
    {a n b : ℕ} (h : b ∈ run f g a n) (y : M.D) :
    E (traceF p q) M ![M.num a,M.num n,y] ↔ M.num b = y := by
  obtain ⟨t,rfl,h0,ht⟩ := runSeq h
  rw [traceSpec]
  constructor
  · rintro ⟨k,hy,hs,hn⟩
    suffices ∀ i ≤ n, ∀ v, E betaF M ![k,M.num i,v] → M.num (t i) = v from
      this n le_rfl y hy
    intro i
    induction i with
    | zero =>
      intro _ v hv
      exact (hp M a _ h0 v).mp (hs v hv)
    | succ i ih =>
      intro hi v hv
      obtain ⟨u,hu,d,hd,w,hw,hv'⟩ := hn i hi v hv
      have eu := ih (Nat.le_of_succ_le hi) u hu
      subst u
      rw [pairSpec] at hd
      subst d
      rw [pairSpec] at hw
      subst w
      exact (hq M _ _ (ht i hi) v).mp hv'
  · rintro rfl
    obtain ⟨k,hk⟩ := codeSeq t n
    have dec (i : ℕ) (hi : i ≤ n) (v : M.D) :
        E betaF M ![M.num k,M.num i,v] ↔ M.num (t i) = v := by
      rw [betaSpec, hk i hi]
    refine ⟨M.num k,(dec n le_rfl _).mpr rfl, ?_, ?_⟩
    · intro u hu
      exact (hp M _ _ h0 u).mpr ((dec 0 (Nat.zero_le n) u).mp hu)
    · intro i hi v hv
      exact ⟨_,(dec i hi.le _).mpr rfl, _, (pairSpec M _ _ _).mpr rfl,
        _,(pairSpec M _ _ _).mpr rfl,(hq M _ _ (ht i hi) v).mpr ((dec (i+1) hi v).mp hv)⟩

theorem tracksPrec {p q : F 2} {f g : ℕ →. ℕ} (hp : Tracks p f) (hq : Tracks q g) :
    Tracks (precF p q) (Nat.unpaired (run f g)) := by
  intro M a b h y
  unfold R Holds precF
  simp only [Form.eval, evalC]
  change (∃ x z, E pairF M ![x,z,M.num a] ∧ E (traceF p q) M ![x,z,y]) ↔ _
  simp only [unpairSpec, and_assoc, exists_and_left, exists_eq_left]
  exact tracksTrace M hp hq (a := a.unpair.1) (n := a.unpair.2) h y

theorem represent {f : ℕ →. ℕ} (hf : Nat.Partrec f) : ∃ p, Tracks p f := by
  induction hf with
  | zero =>
    refine ⟨eq zero (var 1), ?_⟩
    intro M a b h y
    have hb : b = 0 := Part.mem_some_iff.mp h
    subst b
    exact Iff.rfl
  | succ =>
    refine ⟨eq (succ (var 0)) (var 1), ?_⟩
    intro M a b h y
    have hb : b = a.succ := Part.mem_some_iff.mp h
    subst b
    exact Iff.rfl
  | left =>
    refine ⟨ex (C pairF (var 2) (var 0) (var 1)), ?_⟩
    intro M a b h y
    have hb : b = a.unpair.1 := Part.mem_some_iff.mp h
    subst b
    unfold R Holds
    simp only [Form.eval, evalC]
    change (∃ z, E pairF M ![y,z,M.num a]) ↔ _
    simp [unpairSpec, eq_comm]
  | right =>
    refine ⟨ex (C pairF (var 0) (var 2) (var 1)), ?_⟩
    intro M a b h y
    have hb : b = a.unpair.2 := Part.mem_some_iff.mp h
    subst b
    unfold R Holds
    simp only [Form.eval, evalC]
    change (∃ z, E pairF M ![z,y,M.num a]) ↔ _
    simp [unpairSpec, eq_comm]
  | pair _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨_,tracksPair hp hq⟩
  | comp _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨_,tracksComp hp hq⟩
  | prec _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨_,tracksPrec hp hq⟩
  | rfind _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨_,tracksFind hp⟩


def standard : Q where
  D := ℕ
  z := 0
  s := Nat.succ
  add := Nat.add
  mul := Nat.mul
  nz := Nat.succ_ne_zero
  inj := Nat.succ_injective
  pred := by rintro (_|n); exact .inl rfl; exact .inr ⟨n,rfl⟩
  az := Nat.add_zero
  asuc := Nat.add_succ
  mz := Nat.mul_zero
  msuc := Nat.mul_succ

def totalize (p : F 2) : F 2 :=
  disj p (imp (ex (B p (var 1) (var 0))) (eq (succ zero) zero))

theorem totalSpec (p : F 2) (P : Empty → Prop) (x y : M.D) :
    Holds (totalize p) M P x y ↔ R p M x y ∨ ¬ ∃ z, R p M x z := by
  have e : P = Empty.elim := by funext u; exact u.elim
  rw [e]
  unfold Holds totalize
  simp only [Form.eval, evalB]
  change R p M x y ∨ ((∃ z, R p M x z) → M.s M.z = M.z) ↔ _
  simp only [M.nz, imp_false]

theorem compOrbit {f : ℕ → ℕ} (hf : Computable f) : Computable (orbit f) := by
  have hs : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => f p.2) :=
    (hf.comp (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec Computable.id (Computable.const 0) hs).of_eq
  intro n
  unfold orbit
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact congrArg f ih

theorem positive (f : ℕ → ℕ) (hf : Computable f) :
    ∃ p : F 2, (∀ T : Set Q, T.Nonempty → Strong T p (orbit f)) ∧ ∀ (M : Q) (P : Empty → Prop) (m : ℕ) (y : M.D),
      Holds p M P (M.num m) y ↔ M.num (orbit f m) = y := by
  obtain ⟨p,hp⟩ := represent (Partrec.nat_iff.mp (compOrbit hf).partrec)
  have graph (M : Q) (P : Empty → Prop) (m : ℕ) (y : M.D) :
      Holds (totalize p) M P (M.num m) y ↔ M.num (orbit f m) = y := by
    have h := hp M m (orbit f m) (Part.mem_some_iff.mpr rfl)
    rw [totalSpec, h, or_iff_left (not_not.mpr ⟨_, (h _).mpr rfl⟩)]
  refine ⟨totalize p, ?_, graph⟩
  rintro T ⟨N,hN⟩
  constructor
  · intro M _ P x
    by_cases h : ∃ y, R p M x y
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,(totalSpec M p P x y).mpr (.inl hy)⟩
    · exact ⟨M.z,(totalSpec M p P x _).mpr (.inr h)⟩
  · intro m n
    constructor
    · rintro rfl M _ P
      exact (graph M P m _).mpr rfl
    · intro h
      exact N.embed ((graph N Empty.elim m _).mp (h N hN Empty.elim))

/- 同一个公式在不同模型中可能给出额外的数值对。用一个新的
   零元谓词切换两张图，二者在第二步相遇，但初始轨道不同。 -/
abbrev U := Form Unit 2

def testFun (a b m : ℕ) := if m = 1 then a else b

theorem compTest (a b : ℕ) : Computable (testFun a b) := by
  have c : Computable (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const 1)).to_comp
  apply (Computable.cond c (Computable.const a) (Computable.const b)).of_eq
  intro n
  by_cases h : n = 1 <;> simp [testFun, h]

def numeral {n : ℕ} : ℕ → Term n
  | 0 => zero
  | i+1 => succ (numeral i)

theorem numeralSpec {n} (v : Fin n → M.D) (i : ℕ) : (numeral i).val M v = M.num i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [numeral, Term.val, ih]; rfl

def testForm (a b : ℕ) : U :=
  conj (imp (eq (var 0) (numeral 1)) (eq (numeral a) (var 1)))
    (disj (eq (var 0) (numeral 1)) (eq (numeral b) (var 1)))

theorem testSpec (P : Unit → Prop) (a b m n : ℕ) :
    Holds (testForm a b) M P (M.num m) (M.num n) ↔ testFun a b m = n := by
  unfold Holds testForm
  simp only [Form.eval, numeralSpec, Term.val]
  change ((M.num m = M.num 1 → M.num a = M.num n) ∧
    (M.num m = M.num 1 ∨ M.num b = M.num n)) ↔ _
  by_cases h : m = 1 <;> simp [M.embed.eq_iff, testFun, h]

def flag : U := atom ()
def offFlag : U := imp flag (eq (succ zero) zero)
def zeros : U := eq zero (var 1)
def gp : U := disj (testForm 2 1) (conj flag zeros)
def hpForm : U := disj (testForm 0 2) (conj offFlag zeros)
def mix : U := disj (conj flag gp) (conj offFlag hpForm)

theorem flagSpec (P : Unit → Prop) (x y : M.D) : Holds flag M P x y ↔ P () := Iff.rfl
theorem offSpec (P : Unit → Prop) (x y : M.D) : Holds offFlag M P x y ↔ ¬ P () := by
  change (P () → M.s M.z = M.z) ↔ _
  simp only [M.nz, imp_false]

theorem gpSpec (P : Unit → Prop) (x y : M.D) :
    Holds gp M P x y ↔ Holds (testForm 2 1) M P x y ∨ P () ∧ M.z = y := Iff.rfl

theorem hpSpec (P : Unit → Prop) (x y : M.D) :
    Holds hpForm M P x y ↔ Holds (testForm 0 2) M P x y ∨ ¬ P () ∧ M.z = y := by
  change Holds (testForm 0 2) M P x y ∨ Holds offFlag M P x y ∧ M.z = y ↔ _
  rw [offSpec]

theorem mixSpec (P : Unit → Prop) (x y : M.D) :
    Holds mix M P x y ↔ (P () ∧ Holds gp M P x y) ∨ (¬ P () ∧ Holds hpForm M P x y) := by
  change P () ∧ Holds gp M P x y ∨ Holds offFlag M P x y ∧ Holds hpForm M P x y ↔ _
  rw [offSpec]


theorem testTotal (P : Unit → Prop) (a b : ℕ) (x : M.D) :
    ∃ y, Holds (testForm a b) M P x y := by
  unfold Holds testForm
  simp only [Form.eval, numeralSpec, Term.val]
  change ∃ y, (x = M.num 1 → M.num a = y) ∧ (x = M.num 1 ∨ M.num b = y)
  by_cases h : x = M.num 1
  · exact ⟨_,fun _ => rfl, .inl h⟩
  · exact ⟨_,fun e => (h e).elim, .inr rfl⟩

theorem strongG {T : Set Q} (hT : T.Nonempty) : Strong T gp (testFun 2 1) := by
  constructor
  · intro M _ P x
    obtain ⟨y,hy⟩ := testTotal M P 2 1 x
    exact ⟨y,(gpSpec M P x y).mpr (.inl hy)⟩
  · intro m n
    simp only [gpSpec, testSpec]
    obtain ⟨N,hN⟩ := hT
    exact ⟨fun e _ _ _ => .inl e, fun h => (h N hN (fun _ => False)).resolve_right
      (fun e => e.1)⟩

theorem strongH {T : Set Q} (hT : T.Nonempty) : Strong T hpForm (testFun 0 2) := by
  constructor
  · intro M _ P x
    obtain ⟨y,hy⟩ := testTotal M P 0 2 x
    exact ⟨y,(hpSpec M P x y).mpr (.inl hy)⟩
  · intro m n
    simp only [hpSpec, testSpec]
    obtain ⟨N,hN⟩ := hT
    exact ⟨fun e _ _ _ => .inl e, fun h => (h N hN (fun _ => True)).resolve_right
      (fun e => e.1 trivial)⟩

theorem mixZero (P : Unit → Prop) (x : M.D) : Holds mix M P x M.z := by
  rw [mixSpec, gpSpec, hpSpec]
  by_cases h : P ()
  · exact .inl ⟨h,.inr ⟨h,rfl⟩⟩
  · exact .inr ⟨h,.inr ⟨h,rfl⟩⟩

theorem strongMix {T : Set Q} (hT : T.Nonempty) : Strong T mix (fun _ => 0) := by
  refine ⟨fun M _ P x => ⟨_,mixZero M P x⟩, ?_⟩
  intro m n
  constructor
  · rintro rfl M _ P
    exact mixZero M P _
  · intro h
    obtain ⟨N,hN⟩ := hT
    have ht := h N hN (fun _ => True)
    have hf := h N hN (fun _ => False)
    have hz : N.z = N.num n ↔ 0 = n := by
      change N.num 0 = N.num n ↔ 0 = n
      exact N.embed.eq_iff
    change 0 = n
    simp only [mixSpec, gpSpec, hpSpec, testSpec, hz] at ht hf
    by_cases e : m = 1 <;> simp [testFun,e] at ht hf <;> omega

theorem noTemplate (T : Set Q) (hT : T.Nonempty) :
    ¬ ∃ K : U → U, LocalOperator K ∧
      ∀ (f : ℕ → ℕ) (p : U), Computable f → Strong T p f → Strong T (K p) (orbit f) := by
  rintro ⟨K,loc,h⟩
  have hg := (h _ _ (compTest 2 1) (strongG hT)).2 2 2
  have hh := (h _ _ (compTest 0 2) (strongH hT)).2 2 2
  have hz := (h _ _ (Computable.const 0) (strongMix hT)).2 2 2
  have bad : orbit (fun _ => 0) 2 = 2 := by
    apply hz.mpr
    intro M hM P
    by_cases e : P ()
    · have same : ∀ x y, Holds mix M P x y ↔ Holds gp M P x y := by
        intro x y
        simp [mixSpec, e]
      exact (loc _ _ M P same _ _).mpr (hg.mp rfl M hM P)
    · have same : ∀ x y, Holds mix M P x y ↔ Holds hpForm M P x y := by
        intro x y
        simp [mixSpec, e]
      exact (loc _ _ M P same _ _).mpr (hh.mp rfl M hM P)
  exact (by decide : (0 : ℕ) ≠ 2) bad

end OMA.S_mo_369505_c2

open OMA.S_mo_369505_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_369505_c2.main := ⟨positive, noTemplate⟩
