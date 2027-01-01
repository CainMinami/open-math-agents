import OMAStatements.S_mo_510456_c2

open OMA.S_mo_510456_c2

namespace PackedDigits

/- 每层由等长的二进制块组成。 -/
def row (b l : ℕ) (f : Fin l → ℕ) := ∑ i, f i * b ^ i.val

variable {b l : ℕ}

lemma row_succ (f : Fin (l+1) → ℕ) :
    row b (l+1) f = f 0 + b * row b l (fun i => f i.succ) := by
  unfold row
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma row_last (f : Fin (l+1) → ℕ) :
    row b (l+1) f = row b l (fun i => f i.castSucc) + f (Fin.last l) * b ^ l := by
  unfold row
  rw [Fin.sum_univ_castSucc]
  rfl

lemma row_add (f g : Fin l → ℕ) :
    row b l (fun i => f i + g i) = row b l f + row b l g := by
  simp only [row, add_mul, Finset.sum_add_distrib]

lemma row_mul (f : Fin l → ℕ) (c : ℕ) :
    row b l (fun i => f i * c) = row b l f * c := by
  simp only [row, Finset.sum_mul, mul_right_comm _ c]

lemma row_lmul (f : Fin l → ℕ) (c : ℕ) :
    row b l (fun i => c * f i) = c * row b l f := by
  simp only [row, Finset.mul_sum, mul_assoc]

lemma ones (hb : 1 < b) (l : ℕ) :
    row b l (fun _ => 1) = geo b l := by
  have h : row b l (fun _ => 1) * (b - 1) + 1 = b ^ l := by
    induction l with
    | zero => simp [row]
    | succ l ih =>
      rw [row_last, pow_succ, add_mul, one_mul, Nat.mul_sub (b ^ l), mul_one]
      have hh := Nat.mul_le_mul_left (b ^ l) hb.le
      rw [mul_one] at hh
      omega
  unfold geo
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

lemma row_const (hb : 1 < b) (l c : ℕ) :
    row b l (fun _ => c) = geo b l * c := by
  rw [← ones hb, ← row_mul]
  simp only [one_mul]

lemma indices (hb : 1 < b) (l : ℕ) :
    row b l (fun i => i.val) = ramp b l := by
  have h : row b l (fun i => i.val) * (b-1) + b * row b l (fun _ => 1) = l * b ^ l := by
    induction l with
    | zero => simp [row]
    | succ l ih =>
      rw [row_last, row_last (f := fun _ : Fin (l+1) => 1)]
      simp only [Fin.val_castSucc, Fin.val_last, one_mul, pow_succ, add_mul, mul_add]
      rw [Nat.mul_sub (l * b ^ l), mul_one]
      have hh := Nat.mul_le_mul_left (l * b ^ l) hb.le
      rw [mul_one] at hh
      rw [← mul_assoc l, mul_comm b (b ^ l)]
      omega
  unfold ramp
  rw [← ones hb, ← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

lemma powers {a : ℕ} (hab : 1 < a * b) (l : ℕ) :
    row b l (fun i => a ^ i.val) = geo (a * b) l := by
  rw [← ones hab]
  simp only [row, mul_pow, one_mul]

def Binary (b : ℕ) := ∃ e : ℕ, b = 2 ^ e

lemma Binary.pos (hb : Binary b) : 0 < b := by
  obtain ⟨e, rfl⟩ := hb
  positivity

lemma Binary.double (hb : Binary b) : Binary (2*b) := by
  obtain ⟨e, rfl⟩ := hb
  exact ⟨e+1, by rw [pow_succ, mul_comm]⟩

lemma Binary.pow (hb : Binary b) (l : ℕ) : Binary (b^l) := by
  obtain ⟨e, rfl⟩ := hb
  exact ⟨e*l, (pow_mul _ _ _).symm⟩

lemma and_join (hb : Binary b) {x y : ℕ} (hx : x < b) (hy : y < b) (s t : ℕ) :
    ((x + b*s) &&& (y + b*t)) = (x &&& y) + b * (s &&& t) := by
  obtain ⟨e, rfl⟩ := hb
  refine (Nat.mod_add_div _ (2^e)).symm.trans ?_
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_div_left _ _ (by positivity), Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, zero_add, zero_add]

lemma row_and (hb : Binary b) (f g : Fin l → ℕ) (hf : ∀ i, f i < b) (hg : ∀ i, g i < b) :
    row b l f &&& row b l g = row b l (fun i => f i &&& g i) := by
  induction l with
  | zero => simp [row]
  | succ l ih =>
    rw [row_succ, row_succ g, row_succ (fun i => f i &&& g i), and_join hb (hf 0) (hg 0),
      ih _ _ (fun i => hf i.succ) (fun i => hg i.succ)]

lemma row_lt (f : Fin l → ℕ) (hf : ∀ i, f i < b) : row b l f < b^l := by
  induction l with
  | zero => simp [row]
  | succ l ih =>
    rw [row_succ, pow_succ']
    have h := Nat.mul_le_mul_left b (ih (fun i => f i.succ) (fun i => hf i.succ))
    rw [Nat.mul_succ] at h
    have := hf 0
    omega

lemma row_zero (hb : 0 < b) (f : Fin l → ℕ) : row b l f = 0 ↔ ∀ i, f i = 0 := by
  simp [row, Finset.sum_eq_zero_iff, hb.ne']

structure Grid {I : Type} (b c : ℕ) (P : (I → ℕ) → ℕ) : Prop where
  lt : ∀ f, (∀ i, f i < b) → P f < c
  zero : ∀ f, P f = 0 ↔ ∀ i, f i = 0
  add : ∀ f g, P (fun i => f i + g i) = P f + P g
  band : ∀ f g, (∀ i, f i < b) → (∀ i, g i < b) →
    P f &&& P g = P (fun i => f i &&& g i)

lemma grid_row (hb : Binary b) (l : ℕ) : Grid b (b^l) (row b l) :=
  ⟨row_lt, row_zero hb.pos, row_add, row_and hb⟩

variable {I : Type} {c : ℕ} {P : (I → ℕ) → ℕ}

def stack (a l : ℕ) (P : (I → ℕ) → ℕ) (f : Fin l × I → ℕ) :=
  row a l (fun i => P (fun j => f (i,j)))

lemma Grid.stack {a : ℕ} (G : Grid b c P) (ha : Binary a) (hc : c ≤ a) (l : ℕ) :
    Grid b (a^l) (PackedDigits.stack a l P) := by
  unfold PackedDigits.stack
  constructor
  · intro f hf
    exact row_lt _ (fun i => (G.lt _ fun j => hf (i,j)).trans_le hc)
  · intro f
    simp only [row_zero ha.pos, G.zero, Prod.forall]
  · intro f g
    simp only [G.add, row_add]
  · intro f g hf hg
    rw [row_and ha _ _ (fun i => (G.lt _ fun j => hf (i,j)).trans_le hc)
      (fun i => (G.lt _ fun j => hg (i,j)).trans_le hc)]
    apply congrArg (row a l)
    funext i
    exact G.band _ _ (fun j => hf (i,j)) (fun j => hg (i,j))

lemma Grid.sub (G : Grid b c P) (f g : I → ℕ) (h : ∀ i, g i ≤ f i) :
    P f - P g = P (fun i => f i - g i) := by
  have he : P (fun i => f i - g i) + P g = P f := by
    rw [← G.add]
    exact congrArg P (funext fun i => Nat.sub_add_cancel (h i))
  omega

open Classical in
noncomputable def flag (H : ℕ) (p : Prop) : ℕ := if p then H else 0

variable {H : ℕ}

lemma flag_zero (h : 0 < H) (p : Prop) : flag H p = 0 ↔ ¬p := by
  by_cases hp : p <;> simp [flag, hp, h.ne']

lemma flag_lt (h : 0 < H) (p : Prop) : flag H p < 2 * H := by
  unfold flag
  split <;> omega

lemma Grid.cmp (G : Grid (2*H) c P) (h : Binary H) (x y : I → ℕ)
    (hx : ∀ i, x i < H) (hy : ∀ i, y i < H) :
    geMask (P (fun _ => H)) (P x) (P y) = P (fun i => flag H (y i ≤ x i)) := by
  have hp := h.pos
  unfold geMask
  rw [← G.add, G.sub _ _ (fun i => by have := hy i; omega),
    G.band _ _ (fun i => by have := hx i; omega) (fun i => by omega)]
  apply congrArg P
  funext i
  have h1 := hx i
  have h2 := hy i
  by_cases e : y i ≤ x i
  · have q := and_join h (show x i - y i < H by omega) hp 1 1
    rw [show H + x i - y i = (x i - y i) + H * 1 by omega]
    simpa [flag, e] using q
  · have q := and_join h (show H + x i - y i < H by omega) hp 0 1
    simpa [flag, e] using q

lemma Grid.meet (G : Grid (2*H) c P) (h : Binary H) (p q : I → Prop) :
    P (fun i => flag H (p i)) &&& P (fun i => flag H (q i)) =
      P (fun i => flag H (p i ∧ q i)) := by
  rw [G.band _ _ (fun i => flag_lt h.pos _) (fun i => flag_lt h.pos _)]
  apply congrArg P
  funext i
  by_cases hp : p i <;> by_cases hq : q i <;> simp [flag, hp, hq]

lemma Grid.emptyMask (G : Grid (2*H) c P) (h : Binary H) (x : I → ℕ)
    (hx : ∀ i, x i < H) :
    geMask (P (fun _ => H)) 0 (P x) = P (fun i => flag H (x i = 0)) := by
  have eq := G.cmp h (fun _ => 0) x (fun _ => h.pos) hx
  rw [(G.zero _).mpr (fun _ => rfl)] at eq
  simpa only [Nat.le_zero] using eq

/- 只允许非零前缀，保证不把前导零算作数字。 -/
variable {n m K X : ℕ}

lemma digit_iff (hn : 1 < n) (x d : ℕ) :
    d ∈ Nat.digits n x ↔ ∃ j : ℕ, 0 < x / n^j ∧ x / n^j % n = d := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · simp [h]
    rw [Nat.digits_eq_cons_digits_div hn h, List.mem_cons, ih _ (Nat.div_lt_self (by omega) hn)]
    constructor
    · rintro (e | ⟨j, hj, he⟩)
      · exact ⟨0, by simpa using Nat.pos_of_ne_zero h, by simpa using e.symm⟩
      · exact ⟨j+1, by simpa only [Nat.div_div_eq_div_mul, pow_succ'] using And.intro hj he⟩
    · rintro ⟨j, hj, he⟩
      cases j with
      | zero => left; simpa using he.symm
      | succ j =>
        right
        exact ⟨j, by simpa only [Nat.div_div_eq_div_mul, pow_succ'] using And.intro hj he⟩

def Seen (n m k d : ℕ) := ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ d ∈ Nat.digits n (i*m)
def Full (n m k : ℕ) := ∀ d < n, Seen n m k d

lemma full_bound (hn : 1 < n) (hm : n < m) : Full n m (n^2) := by
  intro d hd
  by_cases h : d = 0
  · subst d
    refine ⟨n, by omega, by nlinarith, (digit_iff hn _ _).mpr ⟨0, ?_, ?_⟩⟩
    · simp only [pow_zero, Nat.div_one]
      exact Nat.mul_pos (by omega) (by omega)
    · simp
  let j := Nat.log n m + 1
  let p := n^j
  have hp : m < p := Nat.lt_pow_succ_log_self hn m
  have hm0 : 0 < m := by omega
  have hp' : p ≤ m*n := by
    unfold p j
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hm0.ne')
  let i := d*p/m + 1
  have hi : i ≤ n^2 := by
    have he : d*p/m ≤ d*n := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hm0).mpr
      calc
        d*p ≤ d*(m*n) := Nat.mul_le_mul_left _ hp'
        _ < (d*n+1)*m := by nlinarith
    unfold i
    nlinarith
  refine ⟨i, Nat.succ_pos _, hi, (digit_iff hn _ _).mpr ⟨j, ?_⟩⟩
  have he : i*m / p = d := by
    have h1 := Nat.mod_add_div' (d*p) m
    have h2 := Nat.mod_lt (d*p) hm0
    unfold i
    apply Nat.div_eq_of_lt_le <;> rw [add_mul, one_mul] <;> try rw [add_mul, one_mul]
    all_goals omega
  change 0 < i*m / p ∧ i*m / p % n = d
  rw [he, Nat.mod_eq_of_lt hd]
  exact ⟨by omega, rfl⟩

abbrev Cell (K X : ℕ) := Fin K × Fin X × Fin X

def hit (n m k d : ℕ) (z : Cell K X) : Prop :=
  let i := z.1.val + 1
  let w := n ^ z.2.2.val
  let lo := (z.2.1.val * n + d) * w
  ((i ≤ k ∧ 1 ≤ lo) ∧ lo ≤ i*m) ∧ i*m+1 ≤ lo+w

lemma hit_iff (hn : 1 < n) (hX : X = K*m+1) (k : Fin K) (d : Fin n) :
    (∃ z : Cell K X, hit n m k.val d.val z) ↔ Seen n m k.val d.val := by
  constructor
  · rintro ⟨⟨i,t,j⟩, h⟩
    simp only [hit] at h
    obtain ⟨⟨⟨hi, hp⟩, hlo⟩, hhi⟩ := h
    refine ⟨i.val+1, by omega, hi, (digit_iff hn _ _).mpr ⟨j.val, ?_⟩⟩
    have e := Nat.div_eq_of_lt_le hlo (by rw [add_mul (t.val*n+d.val), one_mul]; exact hhi)
    rw [e, add_comm (t.val*n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt]
    constructor
    · by_contra! h0
      rw [add_comm, Nat.eq_zero_of_le_zero h0, zero_mul] at hp
      omega
    · rfl
  · rintro ⟨i, hi, hik, hd⟩
    obtain ⟨j, hj, he⟩ := (digit_iff hn _ _).mp hd
    let q := i*m / n^j
    have hq : 0 < q := hj
    have hn' : 0 < n^j := pow_pos (by omega) _
    have hx : i*m < X := by
      have := Nat.mul_le_mul_right m (show i ≤ K by omega)
      omega
    have hjX : j < X := by
      have hh := (Nat.le_div_iff_mul_le hn').mp hj
      change 1 * n^j ≤ i*m at hh
      rw [one_mul] at hh
      exact (Nat.lt_pow_self hn).trans_le (hh.trans hx.le)
    have htX : q/n < X := (Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt hx)
    refine ⟨(⟨i-1, by omega⟩, ⟨q/n, htX⟩, ⟨j, hjX⟩), ?_⟩
    have eq : q/n*n + d.val = q := by
      rw [add_comm, ← he]
      exact Nat.mod_add_div' _ _
    simp only [hit, Nat.sub_add_cancel hi, eq]
    have l : q * n^j ≤ i*m := (Nat.le_div_iff_mul_le hn').mp le_rfl
    have u : i*m < (q+1) * n^j := (Nat.div_lt_iff_lt_mul hn').mp (Nat.lt_succ_self q)
    rw [add_mul, one_mul] at u
    exact ⟨⟨⟨hik, Nat.mul_pos hq hn'⟩, l⟩, u⟩

/- 展开五个坐标。最内层 j 的权重是 n^j，因而几何级数的公比为 nB。 -/
abbrev Index (K n X : ℕ) := Fin K × Fin n × Cell K X

def cells (K X H C D : ℕ) := stack D K (stack C X (row (2*H) X))
def table (K n X H C D V Z : ℕ) := stack Z K (stack V n (cells K X H C D))

variable {C D V Z : ℕ}

set_option maxHeartbeats 800000 in
lemma hits_eq (hn : 1 < n) (hH : Binary H) (hC : 1 < C) (hD : 1 < D)
    (hV : 1 < V) (hZ : 1 < Z) (K X m : ℕ) :
    let P := table K n X H C D V Z
    let cut := fun z : Index K n X => z.1.val
    let i := fun z : Index K n X => z.2.2.1.val + 1
    let w := fun z : Index K n X => n ^ z.2.2.2.2.val
    let lo := fun z : Index K n X => (z.2.2.2.1.val * n + z.2.1.val) * w z
    let s := P (fun _ => H)
    hits n m K X H C D V Z =
      geMask s (P cut) (P i) &&& geMask s (P lo) (P (fun _ => 1)) &&&
      geMask s (P (fun z => i z * m)) (P lo) &&&
      geMask s (P (fun z => lo z + w z)) (P (fun z => i z*m+1)) := by
  have hB : 1 < 2*H := by have := hH.pos; omega
  have hNB : 1 < n*(2*H) := by nlinarith
  simp only [hits, table, cells, stack, row_add, row_mul, row_lmul, indices hZ, indices hV,
    indices hC, indices hD, powers hNB, row_const hB, row_const hC, row_const hD,
    row_const hV, row_const hZ]
  congr 1 <;> congr 1 <;> ring_nf

set_option maxHeartbeats 800000 in
lemma hits_spec (hn : 1 < n) (hH : Binary H) (hC : 1 < C) (hD : 1 < D)
    (hV : 1 < V) (hZ : 1 < Z) (hX : X = K*m+1)
    (hbig : (X*n+n)*n^X + X + K + 1 < H)
    (G : Grid (2*H) (Z^K) (table K n X H C D V Z)) :
    hits n m K X H C D V Z = table K n X H C D V Z
      (fun z => flag H (hit n m z.1.val z.2.1.val z.2.2)) := by
  let cut := fun z : Index K n X => z.1.val
  let i := fun z : Index K n X => z.2.2.1.val + 1
  let w := fun z : Index K n X => n ^ z.2.2.2.2.val
  let lo := fun z : Index K n X => (z.2.2.2.1.val * n + z.2.1.val) * w z
  have hc : ∀ z, cut z < H := fun z => z.1.isLt.trans (by omega)
  have hi : ∀ z, i z < H := by
    intro z
    have := z.2.2.1.isLt
    unfold i
    omega
  have hm : ∀ z, i z * m + 1 < H := by
    intro z
    have := Nat.mul_le_mul_right m (show i z ≤ K from z.2.2.1.isLt)
    omega
  have hl : ∀ z, lo z + w z < H := by
    intro z
    have ht := Nat.mul_le_mul_right n z.2.2.2.1.isLt.le
    have hd := z.2.1.isLt
    have hw : w z ≤ n^X := Nat.pow_le_pow_of_le hn z.2.2.2.2.isLt.le
    unfold lo
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul (show z.2.2.2.1.val * n + z.2.1.val + 1 ≤ X*n+n by omega)
      hw).trans_lt (by omega)
  rw [hits_eq hn hH hC hD hV hZ,
    G.cmp hH cut i hc hi, G.cmp hH lo (fun _ => 1) (fun z => by have := hl z; omega)
      (fun _ => by omega),
    G.cmp hH (fun z => i z * m) lo (fun z => by have := hm z; omega)
      (fun z => by have := hl z; omega),
    G.cmp hH _ _ hl hm, G.meet hH, G.meet hH, G.meet hH]
  rfl

/- 第一次按块判零，得到每个截止下标缺失的数字。 -/
variable {U W : ℕ}

lemma missing_spec (hn : 1 < n) (hH : Binary H) (hU : Binary U)
    (hC : 1 < C) (hD : 1 < D) (hZ : 1 < Z) (hX : X = K*m+1)
    (hbig : (X*n+n)*n^X + X + K + 1 < H)
    (G : Grid (2*H) (Z^K) (table K n X H C D (2*U) Z))
    (A : Grid (2*H) U (cells K X H C D))
    (L : Grid (2*U) (Z^K) (stack Z K (row (2*U) n))) :
    geMask (geo Z K * geo (2*U) n * U) 0 (hits n m K X H C D (2*U) Z) =
      stack Z K (row (2*U) n) (fun z => flag U (¬Seen n m z.1.val z.2.val)) := by
  have hV : 1 < 2*U := by have := hU.pos; omega
  let x := fun z : Fin K × Fin n =>
    cells K X H C D (fun a => flag H (hit n m z.1.val z.2.val a))
  have he : hits n m K X H C D (2*U) Z = stack Z K (row (2*U) n) x :=
    hits_spec hn hH hC hD hV hZ hX hbig G
  have hs : geo Z K * geo (2*U) n * U = stack Z K (row (2*U) n) (fun _ => U) := by
    rw [stack, row_const hV, row_const hZ, mul_assoc]
  rw [he, hs, L.emptyMask hU x (fun z => A.lt _ (fun _ => flag_lt hH.pos _))]
  apply congrArg (stack Z K (row (2*U) n))
  funext z
  apply congrArg (flag U)
  exact propext (by simp only [x, A.zero, flag_zero hH.pos, ← hit_iff hn hX, not_exists])

/- 第二次按块判零并取补，保留尚未完成覆盖的截止下标。 -/
lemma bad_spec (hU : Binary U) (hW : Binary W) (hw : W = (2*U)^n) (K m : ℕ) :
    let top := geo (2*W) K * W
    let miss := stack (2*W) K (row (2*U) n) (fun z => flag U (¬Seen n m z.1.val z.2.val))
    top - geMask top 0 miss =
      row (2*W) K (fun k => flag W (¬Full n m k.val)) := by
  let x := fun k : Fin K => row (2*U) n (fun d => flag U (¬Seen n m k.val d.val))
  have hx : ∀ k, x k < W := by
    intro k
    rw [hw]
    exact row_lt _ (fun _ => flag_lt hU.pos _)
  have hZ : 1 < 2*W := by have := hW.pos; omega
  have G := grid_row hW.double K
  change geo (2*W) K * W - geMask (geo (2*W) K * W) 0 (row (2*W) K x) = _
  rw [← row_const hZ, G.emptyMask hW x hx,
    G.sub _ _ (fun k => by unfold flag; split <;> omega)]
  apply congrArg (row (2*W) K)
  funext k
  have he : x k = 0 ↔ Full n m k.val := by
    simp only [x, row_zero hU.double.pos, flag_zero hU.pos, not_not, Full, Fin.forall_iff]
  by_cases h : Full n m k.val <;> simp [flag, he, h]

lemma row_log (f : Fin K → ℕ) (hf : ∀ i, f i < b) (a : ℕ) (ha : a < K)
    (hp : ∀ i, i.val = a → 0 < f i) (hz : ∀ i, a < i.val → f i = 0) :
    Nat.log b (row b K f) = a := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases e : a = K
    · subst a
      apply Nat.log_eq_of_pow_le_of_lt_pow _ (row_lt f hf)
      rw [row_last]
      have h := Nat.mul_le_mul_right (b^K) (show 1 ≤ f (Fin.last K) from hp _ rfl)
      rw [one_mul] at h
      omega
    · rw [row_last, hz _ (by simp; omega), zero_mul, add_zero]
      exact ih _ (fun i => hf i.castSucc) (by omega)
        (fun i => hp i.castSucc) (fun i => hz i.castSucc)

lemma finish (hn : 1 < n) (hW : 0 < W) (hb : Full n m K) :
    IsCoverTime n m (Nat.log (2*W) (row (2*W) K
      (fun k => flag W (¬Full n m k.val))) + 1) := by
  classical
  have ex : ∃ r, Full n m r := ⟨K, hb⟩
  let s := Nat.find ex
  have hs : Full n m s := Nat.find_spec ex
  have hle : s ≤ K := Nat.find_min' ex hb
  have hp : 0 < s := by
    obtain ⟨i, hi, his, _⟩ := hs 0 (by omega)
    omega
  have he : ∀ k, Full n m k ↔ s ≤ k := by
    intro k
    refine ⟨fun h => Nat.find_min' ex h, ?_⟩
    intro h d hd
    obtain ⟨i, hi, his, hm⟩ := hs d hd
    exact ⟨i, hi, his.trans h, hm⟩
  rw [row_log _ (fun i => flag_lt hW _) (s-1) (by omega) ?_ ?_, Nat.sub_add_cancel hp]
  · exact ⟨hs, fun k hk => (he k).mp hk⟩
  · intro i hi
    have h : ¬Full n m i.val := by rw [he]; omega
    simpa [flag, h] using hW
  · intro i hi
    have h : Full n m i.val := (he _).mpr (by omega)
    simp [flag, h]

set_option maxHeartbeats 800000 in
lemma solve (hn : 1 < n) (hm : n < m) : IsCoverTime n m (formula n m) := by
  let K := n^2
  let X := K*m+1
  let H := 2 ^ ((X*n+n)*n^X + X + K + 1)
  let C := (2*H)^X
  let D := C^X
  let U := D^K
  let V := 2*U
  let W := V^n
  let Z := 2*W
  have hH : Binary H := ⟨_, rfl⟩
  have hC : Binary C := hH.double.pow X
  have hD : Binary D := hC.pow X
  have hU : Binary U := hD.pow K
  have hV : Binary V := hU.double
  have hW : Binary W := hV.pow n
  have hZ : Binary Z := hW.double
  have hx : X ≠ 0 := Nat.succ_ne_zero _
  have hc : 1 < C := one_lt_pow₀ (show 1 < 2*H by have := hH.pos; omega) hx
  have hd : 1 < D := one_lt_pow₀ hc hx
  have hz : 1 < Z := show 1 < 2*W by have := hW.pos; omega
  have A : Grid (2*H) U (cells K X H C D) :=
    ((grid_row hH.double X).stack hC le_rfl X).stack hD le_rfl K
  have G : Grid (2*H) (Z^K) (table K n X H C D V Z) :=
    (A.stack hV (by unfold V; omega) n).stack hZ (show W ≤ 2*W by omega) K
  have L : Grid V (Z^K) (stack Z K (row V n)) :=
    (grid_row hV n).stack hZ (show W ≤ 2*W by omega) K
  have eq := missing_spec hn hH hU hc hd hz (show X = K*m+1 from rfl)
    Nat.lt_two_pow_self G A L
  change IsCoverTime n m (Nat.log Z (geo Z K * W - geMask (geo Z K * W) 0
    (geMask (geo Z K * geo V n * U) 0 (hits n m K X H C D V Z))) + 1)
  rw [eq, bad_spec hU hW (show W = (2*U)^n from rfl)]
  exact finish hn hW.pos (full_bound hn hm)

end PackedDigits

theorem OMA.solution : type_of% @OMA.S_mo_510456_c2.main := by
  intro n m hn hm
  exact PackedDigits.solve hn hm
