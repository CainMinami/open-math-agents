import OMAStatements.S_mo_233818_c2

open OMA.S_mo_233818_c2 Filter Finset
open scoped Topology
namespace Counterexample

def term (n : ℕ) := n * Nat.fermatNumber n
def seq (i : ℕ) := term (i + 2)

/- a 保存输入，b 是用于测长的副本，c 和 d 保存相同的候选下标。
在 scan 入口，已跳过 2^n 位，u = 2^n，v = 0。试读下一块时将
u 逐个移到 v。整块读完就把 v 加倍移回，并对两个下标做二进制进位。
提前读完输入就原样移回，转入低位和高位比较。 -/
inductive Phase where
  | scan | grow | carry | rewind | restore | low | high
  deriving DecidableEq

open Phase

instance : Fintype Phase :=
  ⟨{scan, grow, carry, rewind, restore, low, high}, by intro q; cases q <;> simp⟩

def machine : Machine Phase where
  start := scan
  a := .input 0
  b := .input 4
  c := .literal 2
  d := .literal 2
  u := 4
  v := 0
  control q a b c d u v := match q with
    | scan =>
      if u then .move grow .stay .stay .stay .stay .stay .stay
      else if b.empty then .move restore .stay .stay .stay .stay .stay .stay
      else .move scan .stay .pop .stay .stay .dec .inc
    | grow =>
      if v then .move carry .stay .stay .stay .stay .stay .stay
      else .move grow .stay .stay .stay .stay .twiceInc .dec
    | carry =>
      if c.bit then .move carry .stay .stay .pop .pop .stay .inc
      else .move rewind .stay .stay .writeOne .writeOne .stay .stay
    | rewind =>
      if v then .move scan .stay .stay .stay .stay .stay .stay
      else .move rewind .stay .stay .pushZero .pushZero .stay .dec
    | restore =>
      if v then .move low .stay .stay .stay .stay .stay .stay
      else .move restore .stay .stay .stay .stay .inc .dec
    | low =>
      if u then .move high .stay .stay .stay .stay .stay .stay
      else if a.bit = c.bit then .move low .pop .stay .pop .stay .dec .stay
      else .halt false
    | high =>
      if d.empty then .halt a.empty
      else if a.bit = d.bit then .move high .pop .stay .stay .pop .stay .stay
      else .halt false

abbrev cfg := Config Phase

def Run (s t : cfg) (k : ℕ) : Prop :=
  ∃ i ≤ k, machine.step^[i] s = t

def Done (s : cfg) (P : Prop) (k : ℕ) : Prop :=
  ∃ i r, i ≤ k ∧ machine.fetch (machine.step^[i] s) = .halt r ∧ (r = true ↔ P)

variable {s t w : cfg} {i j k : ℕ} {P : Prop}

lemma Run.join (h : Run s t i) (g : Run t w j) (e : i + j ≤ k) : Run s w k := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨b + a, by omega, Function.iterate_add_apply ..⟩

lemma Run.finish (h : Run s t i) (g : Done t P j) (e : i + j ≤ k) : Done s P k := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, r, hb, h₁, h₂⟩ := g
  exact ⟨b + a, r, by omega, by rw [Function.iterate_add_apply]; exact h₁, h₂⟩

lemma stepRun (h : machine.step s = t) : Run s t 1 := ⟨1, le_rfl, h⟩

lemma stop {r : Bool} (h : machine.fetch s = .halt r) (e : r = true ↔ P) :
    Done s P k := ⟨0, r, Nat.zero_le _, h, e⟩

lemma highDone (x n : ℕ) :
    Done ⟨high,x,0,0,n,0,0⟩ (x = n) (n+1) := by
  by_cases hn : n = 0
  · subst n
    exact stop (r := decide (x = 0)) (by rfl) (by simp)
  by_cases hb : (x % 2 = 1 ↔ n % 2 = 1)
  · have h : Run ⟨high,x,0,0,n,0,0⟩ ⟨high,x/2,0,0,n/2,0,0⟩ 1 :=
      stepRun (by simp [Machine.step, Machine.fetch, machine, top, hn, hb,
        BitOp.apply, CountOp.apply])
    rw [show (x = n) = (x / 2 = n / 2) by apply propext; omega]
    exact h.finish (highDone (x/2) (n/2)) (by omega)
  · apply stop (r := false)
    · simp [Machine.fetch, machine, top, hn, hb]
    · simp; omega
termination_by n

lemma lowDone (x n m k : ℕ) (hm : m < 2^k) :
    Done ⟨low,x,0,m,n,k,0⟩ (x = 2^k * n + m) (k+n+2) := by
  induction k generalizing x m with
  | zero =>
    have : m = 0 := by simpa using hm
    subst m
    simp only [pow_zero, one_mul, add_zero]
    exact (stepRun (s := ⟨low,x,0,0,n,0,0⟩) (t := ⟨high,x,0,0,n,0,0⟩) rfl).finish
      (highDone x n) (by omega)
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    rw [pow_succ'] at hm
    by_cases hb : (x % 2 = 1 ↔ m % 2 = 1)
    · have h : Run ⟨low,x,0,m,n,k+1,0⟩ ⟨low,x/2,0,m/2,n,k,0⟩ 1 :=
        stepRun (by simp [Machine.step, Machine.fetch, machine, top, hb,
          BitOp.apply, CountOp.apply])
      rw [show (x = 2 * (2^k * n) + m) = (x/2 = 2^k * n + m/2) by apply propext; omega]
      exact h.finish (ih (x/2) (m/2) (by omega)) (by omega)
    · apply stop (r := false)
      · simp [Machine.fetch, machine, top, hb]
      · simp; omega

lemma incRun (x z n k v : ℕ) :
    Run ⟨carry,x,z,n,n,k,v⟩ ⟨rewind,x,z,n+1,n+1,k,v⟩ (2*n+1) := by
  by_cases h : n % 2 = 1
  · have h₁ : Run ⟨carry,x,z,n,n,k,v⟩ ⟨carry,x,z,n/2,n/2,k,v+1⟩ 1 :=
      stepRun (by simp [Machine.step, Machine.fetch, machine, top, h, BitOp.apply, CountOp.apply])
    have h₂ : Run ⟨rewind,x,z,n/2+1,n/2+1,k,v+1⟩ ⟨rewind,x,z,n+1,n+1,k,v⟩ 1 :=
      stepRun (by simp [Machine.step, Machine.fetch, machine, BitOp.apply, CountOp.apply,
        show 2 * (n/2+1) = n+1 by omega])
    exact h₁.join ((incRun x z (n/2) k (v+1)).join h₂ (k := 2*(n/2)+2) (by omega)) (by omega)
  · exact ⟨1, by omega, by
      rw [Function.iterate_one]
      simp [Machine.step, Machine.fetch, machine, top, h, BitOp.apply, CountOp.apply,
        show 2 * (n/2) = n by omega]⟩
termination_by n

lemma growRun (x z n k v : ℕ) :
    Run ⟨grow,x,z,n,n,k,v⟩ ⟨carry,x,z,n,n,k+2*v,0⟩ (v+1) := by
  induction v generalizing k with
  | zero => simp only [mul_zero, add_zero]; exact stepRun rfl
  | succ v ih =>
    rw [show k+2*(v+1) = k+2+2*v by omega]
    exact (stepRun (s := ⟨grow,x,z,n,n,k,v+1⟩) (t := ⟨grow,x,z,n,n,k+2,v⟩) rfl).join
      (ih (k+2)) (by omega)

lemma restoreRun (x n k v : ℕ) :
    Run ⟨restore,x,0,n,n,k,v⟩ ⟨low,x,0,n,n,k+v,0⟩ (v+1) := by
  induction v generalizing k with
  | zero => exact stepRun rfl
  | succ v ih =>
    rw [show k+(v+1) = k+1+v by omega]
    exact (stepRun (s := ⟨restore,x,0,n,n,k,v+1⟩) (t := ⟨restore,x,0,n,n,k+1,v⟩) rfl).join
      (ih (k+1)) (by omega)

lemma sizeDiv (x k : ℕ) : (x / 2^k).size = x.size - k := by
  have eq : ∀ j, (x / 2^k).size ≤ j ↔ x.size - k ≤ j := by
    intro j
    rw [Nat.size_le, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← Nat.size_le,
      Nat.sub_le_iff_le_add]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

lemma half (x : ℕ) : (x/2).size = x.size - 1 := sizeDiv x 1

lemma fullRun (x z n k v : ℕ) (h : k ≤ z.size) :
    Run ⟨scan,x,z,n,n,k,v⟩ ⟨grow,x,z/2^k,n,n,0,v+k⟩ (k+1) := by
  induction k generalizing z v with
  | zero => simp only [pow_zero, Nat.div_one, add_zero]; exact stepRun rfl
  | succ k ih =>
    have hz : z ≠ 0 := by intro e; simp [e] at h
    have hs : k ≤ (z/2).size := by
      rw [half]; omega
    have h₁ : Run ⟨scan,x,z,n,n,k+1,v⟩ ⟨scan,x,z/2,n,n,k,v+1⟩ 1 :=
      stepRun (by simp [Machine.step, Machine.fetch, machine, top, hz, BitOp.apply, CountOp.apply])
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show v+(k+1) = v+1+k by omega]
    exact h₁.join (ih (z/2) (v+1) hs) (by omega)

lemma partialRun (x z n k v : ℕ) (hk : z.size < k) :
    Run ⟨scan,x,z,n,n,k,v⟩ ⟨low,x,0,n,n,k+v,0⟩ (2*k+v+2) := by
  induction k generalizing z v with
  | zero => omega
  | succ k ih =>
    by_cases hz : z = 0
    · subst z
      exact (stepRun (s := ⟨scan,x,0,n,n,k+1,v⟩) (t := ⟨restore,x,0,n,n,k+1,v⟩) rfl).join
        (restoreRun x n (k+1) v) (by omega)
    · have h₁ : Run ⟨scan,x,z,n,n,k+1,v⟩ ⟨scan,x,z/2,n,n,k,v+1⟩ 1 :=
        stepRun (by simp [Machine.step, Machine.fetch, machine, top, hz, BitOp.apply, CountOp.apply])
      have hs : (z/2).size < k := by
        rw [half]
        have := Nat.size_pos.mpr (Nat.pos_of_ne_zero hz)
        omega
      rw [show k+1+v = k+(v+1) by omega]
      exact h₁.join (ih (z/2) (v+1) hs) (by omega)

def entry (x n : ℕ) : cfg := ⟨scan,x,x / 2^(2^n),n,n,2^n,0⟩

lemma nextRun (x n : ℕ) (h : 2^(n+1) ≤ x.size) :
    Run (entry x n) (entry x (n+1)) (8 * 2^n) := by
  rw [pow_succ'] at h
  let k := 2^n
  let z := x / 2^k
  have hs : k ≤ z.size := by
    dsimp [z, k]
    rw [sizeDiv]; omega
  have hk : n < k := Nat.lt_two_pow_self
  have h₁ : Run (entry x n) ⟨grow,x,z/2^k,n,n,0,k⟩ (k+1) := by
    simpa only [zero_add, entry] using fullRun x z n k 0 hs
  have h₂ : Run ⟨grow,x,z/2^k,n,n,0,k⟩ ⟨carry,x,z/2^k,n,n,2*k,0⟩ (k+1) := by
    simpa only [zero_add] using growRun x (z/2^k) n 0 k
  have h₃ := incRun x (z/2^k) n (2*k) 0
  have h₄ : Run ⟨rewind,x,z/2^k,n+1,n+1,2*k,0⟩ ⟨scan,x,z/2^k,n+1,n+1,2*k,0⟩ 1 :=
    stepRun rfl
  have he : entry x (n+1) = ⟨scan,x,z/2^k,n+1,n+1,2*k,0⟩ := by
    unfold entry
    rw [pow_succ' 2 n]
    change Config.mk _ _ (x / 2^(2*k)) _ _ _ _ = _
    rw [two_mul, pow_add, ← Nat.div_div_eq_div_mul]
  rw [he]
  exact ((h₁.join h₂ (k := 2*k+2) (by omega)).join h₃ (k := 2*k+2*n+3)
    (by omega)).join h₄ (by change _ ≤ 8*k; omega)

lemma reach (x n : ℕ) (hn : 2 ≤ n) (h : n = 2 ∨ 2^n ≤ x.size) :
    Run (machine.init x) (entry x n) (8 * 2^n) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, Nat.zero_le _, by simp [machine, Machine.init, Load.read, entry]⟩
  | succ n hn ih =>
    have hx : 2^(n+1) ≤ x.size := h.resolve_left (by omega)
    have hx' : 2^n ≤ x.size := by rw [pow_succ'] at hx; omega
    exact (ih (Or.inr hx')).join (nextRun x n hx) (by rw [pow_succ' 2 n]; omega)

lemma small (n : ℕ) : n < 2^(2^n) :=
  lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self

lemma term_eq (n : ℕ) : term n = 2^(2^n) * n + n := by
  simp [term, Nat.fermatNumber, mul_add, mul_comm]

lemma termSize (n : ℕ) (hn : 2 ≤ n) :
    2^n ≤ (term n).size ∧ (term n).size < 2^(n+1) := by
  have he : term n / 2^(2^n) = n := by
    rw [term_eq, add_comm, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (small n), zero_add]
  have hs := sizeDiv (term n) (2^n)
  rw [he] at hs
  have hp := Nat.size_pos.mpr (show 0 < n by omega)
  have hl : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hu : n < 2^n := Nat.lt_two_pow_self
  rw [pow_succ']
  omega

def index (x : ℕ) := max 2 (x.size.size - 1)

lemma index_term (n : ℕ) (hn : 2 ≤ n) : index (term n) = n := by
  obtain ⟨h₁,h₂⟩ := termSize n hn
  have := Nat.lt_size.mpr h₁
  have := Nat.size_le.mpr h₂
  unfold index
  omega

lemma membership (x : ℕ) : x ∈ Set.range seq ↔ x = term (index x) := by
  constructor
  · rintro ⟨i, rfl⟩
    unfold seq
    rw [index_term _ (by omega)]
  · intro h
    refine ⟨index x - 2, ?_⟩
    unfold seq
    rw [Nat.sub_add_cancel (show 2 ≤ index x from le_max_left ..)]
    exact h.symm

lemma linear : LinearDecider (Set.range seq) := by
  refine ⟨Phase, inferInstance, machine, 60, fun x => ?_⟩
  change Done (machine.init x) (x ∈ Set.range seq) (60 * (x.size + 1))
  rw [membership, term_eq]
  let n := index x
  have hn : 2 ≤ n := le_max_left ..
  have h : n = 2 ∨ 2^n ≤ x.size := by
    rw [← Nat.lt_size]
    unfold n index
    omega
  have hu : x.size < 2^(n+1) := Nat.size_le.mp (by unfold n index; omega)
  have hs : (x / 2^(2^n)).size < 2^n := by
    rw [sizeDiv]
    rw [pow_succ'] at hu
    omega
  have h₁ := reach x n hn h
  have h₂ := partialRun x (x / 2^(2^n)) n (2^n) 0 hs
  have h₃ := lowDone x n n (2^n) (small n)
  have hb : 2^n ≤ x.size + 4 := by
    rcases h with e | e
    · rw [e]; omega
    · omega
  have hl : n < 2^n := Nat.lt_two_pow_self
  exact (h₁.join h₂ (k := 10 * 2^n + 2) (by omega)).finish h₃ (by omega)

lemma seq_mono : StrictMono seq := by
  intro i j hij
  have h : i+2 < j+2 := by omega
  exact lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right h (show 0 < Nat.fermatNumber (i+2) by
      have := Nat.two_lt_fermatNumber (i+2); omega))
    (Nat.mul_le_mul_left _ (Nat.fermatNumber_mono h.le))

lemma seq_pos (i : ℕ) : 0 < seq i :=
  Nat.mul_pos (by omega : 0 < i+2) (by have := Nat.two_lt_fermatNumber (i+2); omega)

lemma composite (i : ℕ) : ¬ Nat.Prime (seq i) := by
  intro hp
  have h := (Nat.dvd_prime hp).mp (show i+2 ∣ seq i from dvd_mul_right ..)
  have hl : i+2 < seq i := by
    unfold seq term
    exact lt_mul_of_one_lt_right (by omega) (by have := Nat.two_lt_fermatNumber (i+2); omega)
  omega

lemma positive_expected : ∀ᶠ n in atTop, 0 < expected seq n := by
  filter_upwards [eventually_ge_atTop 34] with n hn
  unfold expected
  apply Finset.sum_pos
  · intro i hi
    have hi' := (mem_filter.mp hi).2.1
    exact one_div_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < seq i by omega)))
  · exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),
      by change 2 ≤ 34 ∧ 34 ≤ n; omega⟩⟩

lemma fails : ¬ Tendsto (ratio seq) atTop (𝓝 1) := by
  have e : ratio seq = fun _ => 0 := by
    funext n
    simp [ratio, composite]
  rw [e]
  intro h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/- 每个固定素数至多整除一个费马数。-/
lemma eventualAvoid (p : ℕ) (hp : Nat.Prime p) :
    ∀ᶠ n : ℕ in atTop, ¬ p ∣ Nat.fermatNumber n := by
  by_cases h : ∃ i, p ∣ Nat.fermatNumber i
  · obtain ⟨i, hi⟩ := h
    filter_upwards [eventually_gt_atTop i] with n hn hd
    have hc := Nat.coprime_fermatNumber_fermatNumber hn.ne
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hi hd : p ∣ 1)
  · exact Eventually.of_forall (not_exists.mp h)

lemma eventuallyCoprime (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∀ᶠ i : ℕ in atTop, (∀ p ∈ s, ¬ p ∣ seq i) ↔ (∏ p ∈ s, p).Coprime (i+2) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ p ∈ s, ¬ p ∣ Nat.fermatNumber n :=
    (eventually_all_finset s).mpr fun p hp => eventualAvoid p (hs p hp)
  obtain ⟨B,hB⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop B] with i hi
  rw [Nat.coprime_prod_left_iff]
  exact forall_congr' fun p => forall_congr' fun hp => by
    rw [(hs p hp).coprime_iff_not_dvd, seq, term, (hs p hp).dvd_mul]
    simp [hB (i+2) (by omega) p hp]

lemma shift_count (d a : ℕ) :
    Nat.count (fun j => d.Coprime (a+j)) d = d.totient := by
  have h : Nat.count d.Coprime (a+d) = Nat.count d.Coprime d + Nat.count d.Coprime a := by
    rw [Nat.count_add']
    simp only [Nat.count_eq_card_filter_range]
    simp [add_comm]
  rw [Nat.count_add] at h
  rw [Nat.totient_eq_card_coprime, ← Nat.count_eq_card_filter_range]
  omega

lemma block_count (p : ℕ → Prop) [DecidablePred p] (d B : ℕ)
    (h : ∀ i ≥ B, p i ↔ d.Coprime (i+2)) (n : ℕ) (hn : B ≤ n) :
    Nat.count p (n+d) = Nat.count p n + d.totient := by
  rw [Nat.count_add, ← shift_count d (n+2)]
  congr 1
  simp only [Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  rw [h (n+j) (by omega), show n+j+2 = n+2+j by omega]

lemma bounded_error (p : ℕ → Prop) [DecidablePred p] (d B : ℕ) (hd : 0 < d)
    (h : ∀ i ≥ B, p i ↔ d.Coprime (i+2)) (n : ℕ) :
    |(Nat.count p n : ℝ) * d - n * (d.totient : ℝ)| ≤ ((B:ℝ)+d) * d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : B + d ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
      rw [add_comm d m, block_count p d B h m (by omega)]
      push_cast
      convert ih m (by omega) using 2
      ring
    · have h₁ : (Nat.count p n : ℝ) ≤ (B:ℝ)+d := by
        exact_mod_cast (Nat.count_le p (n := n)).trans (by omega : n ≤ B+d)
      have h₂ : (n:ℝ) ≤ (B:ℝ)+d := by exact_mod_cast (by omega : n ≤ B+d)
      have h₃ : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
      apply abs_sub_le_iff.mpr
      constructor
      · exact (sub_le_self _ (by positivity)).trans (by gcongr)
      · exact (sub_le_self _ (by positivity)).trans (by gcongr)

lemma count_limit (p : ℕ → Prop) [DecidablePred p] (d : ℕ) (hd : 0 < d)
    (h : ∀ᶠ i : ℕ in atTop, p i ↔ d.Coprime (i+2)) :
    Tendsto (fun n : ℕ => (((range n).filter p).card : ℝ) / n)
      atTop (𝓝 ((d.totient : ℝ) / d)) := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 h
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (((B:ℝ)+d)/ε))] with n hn hn'
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ := (div_lt_iff₀ hε).mp hn'
  rw [Real.dist_eq, ← Nat.count_eq_card_filter_range,
    div_sub_div _ _ hn₀.ne' hd'.ne', abs_div, abs_of_pos (mul_pos hn₀ hd'),
    div_lt_iff₀ (mul_pos hn₀ hd')]
  exact lt_of_le_of_lt (bounded_error p d B hd hB n) (by nlinarith)

lemma law : SieveLaw seq := by
  intro s hs
  let d := ∏ p ∈ s, p
  have hd : 0 < d := prod_pos fun p hp => (hs p hp).pos
  have he : d.primeFactors = s := Nat.primeFactors_prod hs
  have hf := Nat.totient_eq_mul_prod_factors d
  rw [he] at hf
  have hr : (d.totient : ℝ) = d * ∏ p ∈ s, (1 - (p:ℝ)⁻¹) := by
    simpa using congrArg (fun y : ℚ => (y:ℝ)) hf
  have eq : (d.totient : ℝ) / d = ∏ p ∈ s, (1 - 1/(p:ℝ)) := by
    rw [hr, mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
    simp only [one_div]
  rw [← eq]
  exact count_limit _ d hd (eventuallyCoprime s hs)

end Counterexample

open Counterexample

theorem OMA.solution : type_of% @OMA.S_mo_233818_c2.main :=
  ⟨seq, seq_mono, seq_pos, linear, law, positive_expected, fails⟩
