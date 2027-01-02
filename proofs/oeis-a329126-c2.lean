import OMAStatements.S_oeis_a329126_c2

/-!
# A329126 的反例 n = 517 = 11 × 47

先构造一个小于 10^2208 的合格数，给真正的十进制最小值提供上界。
再证明此范围中的合格数不可能恰有 517 个 1。

将指数按模 10 的行和模 46 的列排列。行和是 11 的倍数，列和是 47 的倍数。
若共 517 项，则它们同奇偶，至多占五行，恰占十一列。每格至多十项，
故每行至多 110 项。若至多一行达到 110，总数至多 110 + 4 × 99 = 506。
于是有两行在这十一列都占满，但任意两行至多能在十列同时占满。
-/

open Finset OMA.S_oeis_a329126_c2

namespace A329126

def valid (n : ℕ) (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ ∀ b : ℕ, 2 ≤ b → n ∣ ∑ i ∈ s, b ^ i

/- 对素数 p，在所有非零剩余类上对多项式乘以一个幂再求和，
   就能单独读出指数模 p - 1 的每个剩余类的项数。 -/

def part (s : Finset ℕ) (d r : ℕ) := s.filter (fun i => i % d = r)

lemma shift (i d r : ℕ) (hr : r < d) :
    d ∣ i + (d - r) ↔ i % d = r := by
  have hd : 0 < d := by omega
  have hi := Nat.mod_lt i hd
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
  by_cases h : i % d + (d - r) < d
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma necessary {s : Finset ℕ} {n p : ℕ} [Fact (Nat.Prime p)]
    (hs : valid n s) (hp : p ∣ n) (r : ℕ) (hr : r < p - 1) :
    p ∣ (part s (p - 1) r).card := by
  have hz (x : (ZMod p)ˣ) : ∑ i ∈ s, (x : ZMod p) ^ i = 0 := by
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr
      (hp.trans (hs.2 ((x : ZMod p).val + p) (by omega)))
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_self, add_zero] using h
  have h : (∑ x : (ZMod p)ˣ, ∑ i ∈ s, (x : ZMod p) ^ (i + (p - 1 - r))) = 0 := by
    apply sum_eq_zero
    intro x _
    simp only [pow_add, ← sum_mul, hz, zero_mul]
  rw [sum_comm] at h
  simp only [FiniteField.sum_pow_units, ZMod.card, shift _ _ _ hr] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_neg_one, neg_eq_zero] at h
  exact (ZMod.natCast_eq_zero_iff _ p).mp h

lemma sufficient {s : Finset ℕ} {p : ℕ} [Fact (Nat.Prime p)]
    (hs : ∀ i ∈ s, i ≠ 0)
    (hc : ∀ r < p - 1, p ∣ (part s (p - 1) r).card) (b : ℕ) :
    p ∣ ∑ i ∈ s, b ^ i := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [Nat.cast_pow]
  by_cases hb : (b : ZMod p) = 0
  · exact sum_eq_zero fun i hi => by rw [hb, zero_pow (hs i hi)]
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  rw [← sum_fiberwise_of_maps_to (s := s) (t := range (p-1))
    (g := fun i => i % (p - 1)) (fun i _ => mem_range.mpr (Nat.mod_lt i hp))]
  apply sum_eq_zero
  intro r hr
  have he (i : ℕ) (hi : i ∈ part s (p - 1) r) : (b : ZMod p) ^ i = (b : ZMod p) ^ r := by
    have h := Nat.mod_add_div i (p - 1)
    rw [(mem_filter.mp hi).2] at h
    calc
      _ = (b : ZMod p) ^ (r + (p - 1) * (i / (p - 1))) := congrArg _ h.symm
      _ = _ := by rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hb, one_pow, mul_one]
  change ∑ i ∈ part s (p - 1) r, (b : ZMod p) ^ i = 0
  rw [sum_eq_card_nsmul he, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ p).mpr
    (hc r (mem_range.mp hr)), zero_mul]

/- 沿等差数列数出所选位置。以下有限计算都由内核归约。 -/
def hits (f : ℕ → Bool) (r d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hits f r d k + if f (r + d*k) then 1 else 0

lemma hits_eq (f : ℕ → Bool) (r d k : ℕ) :
    hits f r d k = ((range k).filter fun j => f (r + d*j)).card := by
  rw [card_filter]
  induction k with
  | zero => simp [hits]
  | succ k ih => rw [hits, sum_range_succ, ih]

lemma progression (s : Finset ℕ) (f : ℕ → Bool) (r d k : ℕ)
    (hf : ∀ i, i ∈ s ↔ f i = true) (hr : r < d)
    (hb : ∀ i ∈ s, i < d*k) : (part s d r).card = hits f r d k := by
  rw [hits_eq]
  have hd : 0 < d := by omega
  have key (i : ℕ) (hi : i ∈ part s d r) : r + d*(i/d) = i := by
    rw [← (mem_filter.mp hi).2, Nat.mod_add_div]
  apply card_bij' (fun i _ => i / d) (fun j _ => r + d*j)
  · intro i hi
    have hm := (mem_filter.mp hi).1
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr ?_), ?_⟩
    · rw [mul_comm]
      exact hb i hm
    · rw [key i hi]
      exact (hf i).mp hm
  · intro j hj
    exact mem_filter.mpr ⟨(hf _).mpr (mem_filter.mp hj).2, by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
  · exact key
  · intro j _
    rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, zero_add]

/- 取 22 个奇数列，每列先取 48 项，再各删一项，
   使指数模 10 的五个奇数类分别有 198, 209, 209, 209, 209 项。 -/
def keep (i : ℕ) : Bool :=
  decide (i < 2208) && i % 2 == 1 && i % 46 != 45 &&
    !(decide (i < 230) && (((decide (i % 46 ≤ 21) || i % 46 == 25) && i % 10 == 1) ||
      i == 23 || (decide (73 ≤ i) && decide (i ≤ 89))))

def witness := (range 2208).filter fun i => keep i

lemma mem_witness (i : ℕ) : i ∈ witness ↔ keep i = true := by
  simp only [witness, mem_filter, mem_range, and_iff_right_iff_imp]
  simp [keep]
  aesop

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma rows_ok : ∀ r : Fin 10, 11 ∣ hits keep r.val 10 221 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma cols_ok : ∀ r : Fin 46, 47 ∣ hits keep r.val 46 48 := by decide +kernel

lemma witness_valid : valid 517 witness := by
  have hz : ∀ i ∈ witness, i ≠ 0 := by
    rintro i hi rfl
    exact (by decide : keep 0 ≠ true) ((mem_witness _).mp hi)
  have hb (i : ℕ) (hi : i ∈ witness) : i < 2208 := mem_range.mp (mem_filter.mp hi).1
  refine ⟨⟨3, (mem_witness _).mpr (by decide)⟩, fun b _ => ?_⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 11 47 by decide)
  · apply sufficient hz _ b
    intro r hr
    change r < 10 at hr
    rw [progression witness keep r 10 221 mem_witness hr (fun i hi => by
      have := hb i hi
      omega)]
    exact rows_ok ⟨r, hr⟩
  · apply sufficient hz _ b
    intro r hr
    change r < 46 at hr
    rw [progression witness keep r 46 48 mem_witness hr hb]
    exact cols_ok ⟨r, hr⟩

/- 将指数按模 10 的行和模 46 的列分组。在 [0,2208) 中，
   每格至多 10 项。只有前 3 个位置对应的行可在该列达到 10 项。
   任意两行能同时达到 10 项的列至多有 10 个。 -/
def rowTest (r i : ℕ) : Bool := decide (i < 2208) && i % 10 == r

def possible (r c : ℕ) : Bool :=
  c % 10 == r || (c+46) % 10 == r || (c+92) % 10 == r

set_option maxHeartbeats 3000000 in
lemma cell_table : ∀ r : Fin 10, ∀ c : Fin 46,
    hits (rowTest r.val) c.val 46 48 ≤ 10 ∧
    (hits (rowTest r.val) c.val 46 48 = 10 → possible r.val c.val = true) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma pair_table : ∀ r t : Fin 10, r ≠ t →
    hits (fun c => possible r.val c && possible t.val c) 0 1 46 ≤ 10 := by
  decide +kernel

lemma cell_bound {s : Finset ℕ} (hs : s ⊆ range 2208) {r c : ℕ}
    (hr : r < 10) (hc : c < 46) :
    (part (part s 10 r) 46 c).card ≤ 10 ∧
    ((part (part s 10 r) 46 c).card = 10 → possible r c = true) := by
  have sub : part (part s 10 r) 46 c ⊆ part (part (range 2208) 10 r) 46 c :=
    filter_subset_filter _ (filter_subset_filter _ hs)
  have h := card_le_card sub
  have hf (i : ℕ) : i ∈ part (range 2208) 10 r ↔ rowTest r i = true := by
    simp [part, rowTest]
  rw [progression _ _ _ _ 48 hf hc (fun i hi => mem_range.mp (mem_filter.mp hi).1)] at h
  obtain ⟨hu, he⟩ := cell_table ⟨r, hr⟩ ⟨c, hc⟩
  exact ⟨h.trans hu, fun hx => he (le_antisymm hu (hx.ge.trans h))⟩

lemma not_both {cols : Finset ℕ} (hcols : cols ⊆ range 46) (hn : cols.card = 11)
    {r t : ℕ} (hr : r < 10) (ht : t < 10) (hne : r ≠ t)
    (h₁ : ∀ c ∈ cols, possible r c = true)
    (h₂ : ∀ c ∈ cols, possible t c = true) : False := by
  have hh := pair_table ⟨r,hr⟩ ⟨t,ht⟩ (fun he => hne (congrArg Fin.val he))
  rw [hits_eq] at hh
  apply absurd (card_le_card (s := cols) (t := (range 46).filter
    (fun j => (possible r (0 + 1*j) && possible t (0 + 1*j)) = true)) (fun c hc =>
      mem_filter.mpr ⟨hcols hc, by simp [h₁ c hc, h₂ c hc]⟩))
  exact Nat.not_le_of_gt (by rw [hn]; exact Nat.lt_succ_of_le hh)

/- 按任意覆盖所有出现过的剩余类的集合求和。 -/
lemma partition_card {s u : Finset ℕ} {d : ℕ}
    (h : ∀ i ∈ s, i % d ∈ u) : s.card = ∑ r ∈ u, (part s d r).card :=
  card_eq_sum_card_fiberwise (f := fun i => i % d) (s := s) (t := u) h

lemma even_dvd {s : Finset ℕ} {d p : ℕ} (hd : 0 < d) (he : 2 ∣ d)
    (h : ∀ r < d, p ∣ (part s d r).card) : p ∣ (part s 2 0).card := by
  rw [partition_card (d := d) (u := range d) (fun i _ => mem_range.mpr (Nat.mod_lt i hd))]
  apply dvd_sum
  intro r hr
  by_cases hpar : r % 2 = 0
  · have eq : part (part s 2 0) d r = part s d r := by
      ext i
      simp only [part, mem_filter]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      rw [← Nat.mod_mod_of_dvd i he, h.2, hpar]
    rw [eq]
    exact h r (mem_range.mp hr)
  · have eq : part (part s 2 0) d r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hm, hi⟩ := mem_filter.mp hi
      exact hpar (by rw [← hi, Nat.mod_mod_of_dvd i he]; exact (mem_filter.mp hm).2)
    rw [eq, card_empty]
    exact dvd_zero _

lemma one_parity {s : Finset ℕ} (hn : s.card = 517)
    (h₁ : ∀ r < 10, 11 ∣ (part s 10 r).card)
    (h₂ : ∀ c < 46, 47 ∣ (part s 46 c).card) :
    ∃ j < 2, ∀ i ∈ s, i % 2 = j := by
  have hd : 517 ∣ (part s 2 0).card :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 11 47 by decide)
      (even_dvd (by decide) (by decide) h₁) (even_dvd (by decide) (by decide) h₂)
  have sub : part s 2 0 ⊆ s := filter_subset _ _
  have hle := card_le_card sub
  by_cases hz : (part s 2 0).card = 0
  · refine ⟨1, by decide, fun i hi => ?_⟩
    have hne : i % 2 ≠ 0 := by
      intro he
      have hm : i ∈ part s 2 0 := mem_filter.mpr ⟨hi, he⟩
      rw [card_eq_zero.mp hz] at hm
      exact notMem_empty _ hm
    omega
  · have he : part s 2 0 = s := eq_of_subset_of_card_le sub (by omega)
    exact ⟨0, by decide, fun i hi => (mem_filter.mp (show i ∈ part s 2 0 from he.symm ▸ hi)).2⟩

lemma columns {s : Finset ℕ} (hs : s ⊆ range 2208) (hn : s.card = 517)
    (hc : ∀ c < 46, 47 ∣ (part s 46 c).card) :
    ∃ cols : Finset ℕ, cols ⊆ range 46 ∧ cols.card = 11 ∧ ∀ i ∈ s, i % 46 ∈ cols := by
  let cols := s.image fun i => i % 46
  have hm : ∀ i ∈ s, i % 46 ∈ cols := fun i hi => mem_image_of_mem _ hi
  have sub : cols ⊆ range 46 := by
    intro c h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  have he (c : ℕ) (h : c ∈ cols) : (part s 46 c).card = 47 := by
    have hd := hc c (mem_range.mp (sub h))
    obtain ⟨i, hi, hi'⟩ := mem_image.mp h
    have hp : 0 < (part s 46 c).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hi'⟩⟩
    have hb : (part s 46 c).card ≤ (range 48).card := by
      apply card_le_card_of_injOn (fun j => j / 46)
      · intro j hj
        have := mem_range.mp (hs (mem_filter.mp hj).1)
        exact mem_range.mpr (show j / 46 < 48 from (Nat.div_lt_iff_lt_mul (by decide)).mpr this)
      · intro j hj k hk hjk
        have h₁ : j % 46 = c := (mem_filter.mp hj).2
        have h₂ : k % 46 = c := (mem_filter.mp hk).2
        change j / 46 = k / 46 at hjk
        omega
    rw [card_range] at hb
    omega
  have hh := partition_card hm
  rw [sum_const_nat he] at hh
  exact ⟨cols, sub, by omega, hm⟩

lemma row_bound {s cols : Finset ℕ} (hs : s ⊆ range 2208)
    (hc : cols ⊆ range 46) (hn : cols.card = 11) (hm : ∀ i ∈ s, i % 46 ∈ cols)
    (r : ℕ) (hr : r < 10) : (part s 10 r).card ≤ 110 ∧
      ((part s 10 r).card = 110 → ∀ c ∈ cols, possible r c = true) := by
  have he := partition_card (s := part s 10 r) (d := 46) (u := cols)
    (fun i hi => hm i (mem_filter.mp hi).1)
  have hb (c : ℕ) (h : c ∈ cols) := cell_bound hs hr (mem_range.mp (hc h))
  have hle : ∀ c ∈ cols, (part (part s 10 r) 46 c).card ≤ 10 := fun c h => (hb c h).1
  have total : ∑ _c ∈ cols, (10 : ℕ) = 110 := by simp [hn]
  constructor
  · rw [he, ← total]
    exact sum_le_sum hle
  · intro heq c h
    apply (hb c h).2
    exact (sum_eq_sum_iff_of_le hle).mp (he.symm.trans (heq.trans total.symm)) c h

lemma two_rows {rows : Finset ℕ} {f : ℕ → ℕ} (hn : rows.card = 5)
    (hs : ∑ r ∈ rows, f r = 517)
    (hb : ∀ r ∈ rows, f r ≤ 110) (hd : ∀ r ∈ rows, 11 ∣ f r) :
    ∃ r ∈ rows, ∃ t ∈ rows, r ≠ t ∧ f r = 110 ∧ f t = 110 := by
  have small (r : ℕ) (hr : r ∈ rows) (hne : f r ≠ 110) : f r ≤ 99 := by
    have := hb r hr
    have := hd r hr
    omega
  have first : ∃ r ∈ rows, f r = 110 := by
    by_contra! h
    have hle := sum_le_card_nsmul rows f 99 (fun r hr => small r hr (h r hr))
    rw [hs, hn] at hle
    exact (by decide : ¬ 517 ≤ (5 : ℕ) • (99 : ℕ)) hle
  obtain ⟨r, hr, hfr⟩ := first
  refine ⟨r, hr, ?_⟩
  by_contra h
  have hle : ∑ t ∈ rows, f t ≤ ∑ t ∈ rows, (99 + if t = r then 11 else 0 : ℕ) := by
    apply sum_le_sum
    intro t ht
    by_cases he : t = r
    · simp [he, hfr]
    · rw [if_neg he, add_zero]
      exact small t ht (fun hft => h ⟨t, ht, Ne.symm he, hfr, hft⟩)
  simp [hs, sum_add_distrib, hn, hr] at hle

lemma exclude {s : Finset ℕ} (hv : valid 517 s) (hs : s ⊆ range 2208)
    (hn : s.card = 517) : False := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  have h₁ : ∀ r < 10, 11 ∣ (part s 10 r).card := necessary hv (by decide : 11 ∣ 517)
  have h₂ : ∀ c < 46, 47 ∣ (part s 46 c).card := necessary hv (by decide : 47 ∣ 517)
  obtain ⟨cols, hc, hnc, hm⟩ := columns hs hn h₂
  obtain ⟨j, hj, he⟩ := one_parity hn h₁ h₂
  let rows := part (range 10) 2 j
  have hnr : rows.card = 5 := by
    unfold rows
    interval_cases j <;> decide
  have hr (r : ℕ) (h : r ∈ rows) : r < 10 := mem_range.mp (mem_filter.mp h).1
  have hmem (i : ℕ) (hi : i ∈ s) : i % 10 ∈ rows :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10), he i hi]⟩
  have hb := row_bound hs hc hnc hm
  obtain ⟨r, hR, t, hT, hne, hfr, hft⟩ :=
    two_rows (f := fun r => (part s 10 r).card) hnr ((partition_card hmem).symm.trans hn)
      (fun r h => (hb r (hr r h)).1) (fun r h => h₁ r (hr r h))
  exact not_both hc hnc (hr r hR) (hr t hT) hne
    ((hb r (hr r hR)).2 hfr) ((hb t (hr t hT)).2 hft)

lemma decimal_bound {s t : Finset ℕ} {k : ℕ} (ht : t ⊆ range k)
    (hle : (∑ i ∈ s, 10 ^ i : ℕ) ≤ ∑ i ∈ t, 10 ^ i) : s ⊆ range k := by
  have hg : (∑ i ∈ range k, 10 ^ i : ℕ) * 9 + 1 = 10 ^ k := geom_sum_mul_add 9 k
  have hlt : (∑ i ∈ range k, 10 ^ i : ℕ) < 10 ^ k := by omega
  intro i hi
  apply mem_range.mpr
  by_contra! hik
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 10) hik).trans
    ((single_le_sum (f := fun i => (10 : ℕ) ^ i) (fun _ _ => Nat.zero_le _) hi).trans
      (hle.trans (sum_le_sum_of_subset ht))))) hlt

/- 从最高位逐次插入 1，中间补零。 -/
lemma encode (s : Finset ℕ) :
    (∀ d ∈ Nat.digits 10 (∑ i ∈ s, 10 ^ i), d ≤ 1) ∧
    ∀ b : ℕ, Nat.ofDigits b (Nat.digits 10 (∑ i ∈ s, 10 ^ i)) = ∑ i ∈ s, b ^ i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert k s hk ih =>
    have hnot : k ∉ s := fun h => (lt_irrefl k) (hk k h)
    let m : ℕ := ∑ i ∈ s, 10 ^ i
    have hl : (Nat.digits 10 m).length ≤ k := by
      apply (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr
      have hsub : s ⊆ range k := fun i hi => mem_range.mpr (hk i hi)
      have hg : (∑ i ∈ range k, 10 ^ i : ℕ) * 9 + 1 = 10 ^ k := geom_sum_mul_add 9 k
      exact lt_of_le_of_lt (sum_le_sum_of_subset hsub) (by omega)
    let z := k - (Nat.digits 10 m).length
    have he : (Nat.digits 10 m).length + z = k := Nat.add_sub_of_le hl
    have hd := Nat.digits_append_zeroes_append_digits (n := m) (k := z)
      (by decide : 1 < 10) (by decide : 0 < 1)
    rw [he, mul_one, Nat.digits_of_lt 10 1 (by decide) (by decide)] at hd
    rw [sum_insert hnot, add_comm, ← hd]
    constructor
    · intro d hd'
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd'
      rcases hd' with ((h | h) | h)
      · exact ih.1 d h
      · omega
      · omega
    · intro b
      rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
        Nat.ofDigits_singleton, List.length_append, List.length_replicate, he,
        mul_zero, add_zero, mul_one, ih.2 b, sum_insert hnot, add_comm]

/- 反向将 0、1 数位列表还原为位置集合，同时记录 1 的个数。 -/
lemma decode (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 1) :
    ∃ s : Finset ℕ, s.card = l.count 1 ∧ ∀ b : ℕ, Nat.ofDigits b l = ∑ i ∈ s, b ^ i := by
  induction l with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons d l ih =>
    obtain ⟨s, hc, hs⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    let t := s.image Nat.succ
    have ht : t.card = s.card := card_image_of_injective _ Nat.succ_injective
    have hz : 0 ∉ t := by simp [t]
    have hv (b : ℕ) : (∑ i ∈ t, b ^ i) = b * Nat.ofDigits b l := by
      unfold t
      rw [sum_image Nat.succ_injective.injOn, hs, mul_sum]
      simp only [pow_succ']
    have hd := hl d (by simp)
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact ⟨t, by simp [ht, hc], fun b => by rw [Nat.ofDigits_cons, zero_add, hv]⟩
    · exact ⟨insert 0 t, by simp [hz, ht, hc], fun b => by
        rw [Nat.ofDigits_cons, sum_insert hz, pow_zero, hv]⟩

lemma realizes {s : Finset ℕ} (hs : valid 517 s) :
    IsTransBasic 517 (∑ i ∈ s, 10 ^ i) := by
  obtain ⟨hd, he⟩ := encode s
  exact ⟨sum_pos (fun _ _ => by positivity) hs.1, hd, fun b hb => by
    rw [he b]
    exact hs.2 b hb⟩

end A329126

open A329126

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329126_c2.main) := by
  intro h
  have hw := realizes witness_valid
  have ha : IsTransBasic 517 (a 517) :=
    Nat.sInf_mem (s := {m | IsTransBasic 517 m}) ⟨_, hw⟩
  obtain ⟨s, hc, hs⟩ := decode _ ha.2.1
  have hn := hc.trans (h.1 517 (by decide))
  have hv : valid 517 s := by
    refine ⟨card_pos.mp (by omega), fun b hb => ?_⟩
    rw [← hs b]
    exact ha.2.2 b hb
  have hle : (∑ i ∈ s, 10 ^ i : ℕ) ≤ ∑ i ∈ witness, 10 ^ i := by
    rw [← hs 10, Nat.ofDigits_digits]
    exact Nat.sInf_le (s := {m | IsTransBasic 517 m}) hw
  exact exclude hv (decimal_bound (filter_subset _ _) hle) hn
