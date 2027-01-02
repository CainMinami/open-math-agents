import OMAStatements.S_mo_313768_c2

open Finset OMA.S_mo_313768_c2

namespace Erasure

def diff (B : Finset ℕ) (f : Finset ℕ → ℤ) : ℤ :=
  ∑ D ∈ B.powerset, (-1 : ℤ) ^ D.card * f D

lemma diff_add (B : Finset ℕ) (f g : Finset ℕ → ℤ) :
    diff B (fun D => f D + g D) = diff B f + diff B g := by
  simp only [diff, mul_add, sum_add_distrib]

lemma diff_mul (B : Finset ℕ) (a : ℤ) (f : Finset ℕ → ℤ) :
    diff B (fun D => a * f D) = a * diff B f := by
  unfold diff
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/- 选取一个字母后，它不能再属于被排除的集合 D。 -/
lemma diff_sum (B U : Finset ℕ) (f : ℕ → Finset ℕ → ℤ) :
    diff B (fun D => ∑ x ∈ U \ D, f x D) =
      ∑ x ∈ U, diff (B.erase x) (f x) := by
  have aux (D : Finset ℕ) : U \ D = U.filter (fun x => x ∉ D) := by
    ext x
    simp
  unfold diff
  simp_rw [aux, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have he : (B.erase x).powerset = B.powerset.filter (fun D => x ∉ D) := by
    ext D
    simp only [mem_powerset, mem_filter]
    constructor
    · intro h
      exact ⟨h.trans (erase_subset _ _), fun hx => notMem_erase _ _ (h hx)⟩
    · rintro ⟨h, hn⟩ y hy
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hy), h hy⟩
  rw [he, sum_filter]
  exact sum_congr rfl fun D _ => by by_cases h : x ∈ D <;> simp [h]

lemma diff_one (B : Finset ℕ) :
    diff B (fun _ => 1) = if B = ∅ then 1 else 0 := by
  simp only [diff, mul_one]
  exact sum_powerset_neg_one_pow_card

/- 后段长 r，须覆盖 B。若 r ≤ |B|，仅当 r = |B| 且 B 中的字母
均可用于后段时有贡献，此时恰为排列数乘以后段权重。 -/
lemma tail (U : Finset ℕ) (v : ℤ) (r : ℕ) (B : Finset ℕ) (hr : r ≤ B.card) :
    diff B (fun D => (v * ((U \ D).card : ℤ)) ^ r) =
      if B.card = r ∧ B ⊆ U then (r.factorial : ℤ) * v ^ r else 0 := by
  induction r generalizing B with
  | zero =>
    by_cases h : B = ∅ <;> simp [diff_one, h]
  | succ r ih =>
    have expand (D : Finset ℕ) : (v * ((U \ D).card : ℤ)) ^ (r + 1) =
        ∑ _x ∈ U \ D, v * (v * ((U \ D).card : ℤ)) ^ r := by
      rw [pow_succ', sum_const, nsmul_eq_mul]
      ring
    simp_rw [expand]
    rw [diff_sum]
    simp_rw [diff_mul]
    have hv (x : ℕ) (hx : x ∈ U) :
        diff (B.erase x) (fun D => (v * ((U \ D).card : ℤ)) ^ r) =
          if x ∈ B ∧ B.card = r + 1 ∧ B ⊆ U then (r.factorial : ℤ) * v ^ r else 0 := by
      by_cases hb : x ∈ B
      · have hc := card_erase_of_mem hb
        have he : B.erase x ⊆ U ↔ B ⊆ U := by
          constructor
          · intro h y hy
            by_cases e : y = x
            · exact e.symm ▸ hx
            exact h (mem_erase.mpr ⟨e, hy⟩)
          · exact fun h => (erase_subset _ _).trans h
        rw [ih _ (by omega)]
        simp only [he, hb, true_and, show (B.erase x).card = r ↔ B.card = r + 1 by omega]
      · rw [erase_eq_of_notMem hb, ih _ (by omega)]
        simp [hb, show B.card ≠ r by omega]
    rw [sum_congr rfl fun x hx => congrArg (v * ·) (hv x hx)]
    by_cases h : B.card = r + 1 ∧ B ⊆ U
    · rw [if_pos h, ← sum_subset h.2 (fun x _ hx => by simp [hx])]
      rw [sum_congr rfl (fun x hx => by rw [if_pos ⟨hx, h⟩]), sum_const,
        nsmul_eq_mul, h.1, Nat.factorial_succ, pow_succ]
      push_cast
      ring
    · simp [h]

def legal (B : Finset ℕ) (i s : ℕ) := B.filter fun x => (i + 1) ∣ s + x

lemma legal_empty (B : Finset ℕ) (i s : ℕ) :
    legal B i s = ∅ ↔ ∀ x ∈ B, ¬ (i + 1) ∣ s + x := by
  simp [legal, Finset.filter_eq_empty_iff]

/- 在证明中用无重复的递推解释容斥的结果。 -/
def score (u v : ℕ) : ℕ → Finset ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | r + 1, B, i, s =>
      (if legal B i s = ∅ then (r + 1).factorial * v ^ (r + 1) else 0) +
      ∑ x ∈ legal B i s, u * score u v r (B.erase x) (i + 1) (s + x)

lemma filter_sub (I D : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (I \ D).filter p = (I.filter p) \ D := by
  ext x
  simp only [mem_filter, mem_sdiff]
  tauto

/- 用 r 个位置覆盖 B。位置不足时，所有项相消。位置恰够时，
只有每步取一个尚未用过的数字才能对总和有贡献。 -/
lemma project (I : Finset ℕ) (u v r : ℕ) (B : Finset ℕ) (i s : ℕ)
    (hB : B ⊆ I) (hr : r ≤ B.card) :
    diff B (fun D => transfer (I \ D) u v r i s) =
      if B.card = r then (score u v r B i s : ℤ) else 0 := by
  induction r generalizing B i s with
  | zero => simp [transfer, score, diff_one]
  | succ r ih =>
    let U := I.filter fun x => ¬ (i + 1) ∣ s + x
    have hu : B ⊆ U ↔ legal B i s = ∅ := by
      rw [legal_empty]
      exact ⟨fun h x hx => (mem_filter.mp (h hx)).2,
        fun h x hx => mem_filter.mpr ⟨hB hx, h x hx⟩⟩
    have expand (D : Finset ℕ) :
        transfer (I \ D) u v (r + 1) i s =
          ((v : ℤ) * ((U \ D).card : ℤ)) ^ (r + 1) +
          ∑ x ∈ legal I i s \ D, (u : ℤ) * transfer (I \ D) u v r (i+1) (s+x) := by
      rw [transfer, ← sum_filter, filter_sub, filter_sub]
      rfl
    simp_rw [expand]
    rw [diff_add, tail U _ _ _ hr, diff_sum]
    simp_rw [diff_mul]
    have sub : legal B i s ⊆ legal I i s := by
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hB a,b⟩
    rw [← sum_subset sub (fun x hx hn => by
      have h : x ∉ B := fun a => hn (mem_filter.mpr ⟨a, (mem_filter.mp hx).2⟩)
      rw [erase_eq_of_notMem h, ih B _ _ hB (by omega), if_neg (by omega), mul_zero])]
    have aux (x : ℕ) (hx : x ∈ legal B i s) :
        diff (B.erase x) (fun D => transfer (I \ D) u v r (i+1) (s+x)) =
          if B.card = r + 1 then (score u v r (B.erase x) (i+1) (s+x) : ℤ) else 0 := by
      have hc := card_erase_of_mem (mem_filter.mp hx).1
      rw [ih _ _ _ ((erase_subset _ _).trans hB) (by omega)]
      simp only [show (B.erase x).card = r ↔ B.card = r + 1 by omega]
    rw [sum_congr rfl fun x hx => congrArg ((u : ℤ) * ·) (aux x hx)]
    by_cases e : B.card = r + 1
    · simp [e, hu, score, apply_ite (Nat.cast : ℕ → ℤ)]
    · simp [e]

lemma score_stop (u v r : ℕ) (B : Finset ℕ) (i s : ℕ)
    (h : legal B i s = ∅) : score u v r B i s = r.factorial * v ^ r := by
  cases r <;> simp [score, h]

lemma lower (u v : ℕ) {B : Finset ℕ} {i s k : ℕ} (p : Play B i s k)
    (r : ℕ) (hr : B.card = r) :
    k ≤ r ∧ u ^ k * v ^ (r - k) ≤ score u v r B i s := by
  induction p generalizing r with
  | @stop B i s h =>
    rw [score_stop u v r B i s ((legal_empty _ _ _).mpr h)]
    simp only [zero_le, pow_zero, Nat.sub_zero, true_and]
    exact Nat.mul_le_mul_right _ (Nat.factorial_pos _)
  | @step B i s k x hx hd rest ih =>
    have hc := card_pos.mpr (show B.Nonempty from ⟨x, hx⟩)
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨hk, h⟩ := ih r (by rw [card_erase_of_mem hx, hr]; omega)
      refine ⟨by omega, ?_⟩
      rw [score, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
      refine le_trans (Nat.mul_le_mul_left u h) (le_trans ?_ (Nat.le_add_left _ _))
      exact single_le_sum (f := fun y => u * score u v r (B.erase y) (i+1) (s+y))
        (fun _ _ => Nat.zero_le _) (show x ∈ legal B i s from mem_filter.mpr ⟨hx, hd⟩)

lemma upper (u v r : ℕ) (B : Finset ℕ) (i s : ℕ) (hr : B.card = r) :
    ∃ k, Play B i s k ∧ score u v r B i s ≤ r.factorial * (u ^ k * v ^ (r-k)) := by
  induction r generalizing B i s with
  | zero =>
    have hb := card_eq_zero.mp hr
    exact ⟨0, .stop (by simp [hb]), by simp [score]⟩
  | succ r ih =>
    by_cases h : legal B i s = ∅
    · exact ⟨0, .stop ((legal_empty _ _ _).mp h), by simp [score_stop _ _ _ _ _ _ h]⟩
    let f := fun x => u * score u v r (B.erase x) (i+1) (s+x)
    obtain ⟨x,hx,hm⟩ := exists_max_image (legal B i s) f (nonempty_iff_ne_empty.mpr h)
    obtain ⟨hb,hd⟩ := mem_filter.mp hx
    obtain ⟨k,hk,hw⟩ := ih (B.erase x) (i+1) (s+x) (by rw [card_erase_of_mem hb, hr]; omega)
    refine ⟨k+1, .step hb hd hk, ?_⟩
    rw [score, if_neg h, zero_add, Nat.succ_sub_succ_eq_sub]
    have hc : (legal B i s).card ≤ r + 1 := hr ▸ card_le_card (filter_subset _ B)
    calc
      ∑ y ∈ legal B i s, f y ≤ (legal B i s).card • f x :=
        sum_le_card_nsmul _ _ _ hm
      _ ≤ (r + 1) * (u * (r.factorial * (u ^ k * v ^ (r-k)))) := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul hc (Nat.mul_le_mul_left _ hw)
      _ = _ := by rw [Nat.factorial_succ, pow_succ]; ring

lemma eval_eq (M u v : ℕ) :
    evalSum M u v = score u v M (Icc 1 M) 0 0 := by
  have h : (Icc 1 M).card = M := by simp
  have he := project (Icc 1 M) u v M (Icc 1 M) 0 0 (Subset.refl _) h.ge
  rw [if_pos h] at he
  unfold diff at he
  simp only [evalSum, he, Int.toNat_natCast]

/- 只需比较最大的单项和总和。底数大于 M!，故较小各项的贡献
连同最大项也不够进到下一位。 -/
lemma readout (M b u v : ℕ) (w : ℕ → ℕ) (hb : M.factorial < b)
    (hw : ∀ j, u ^ j * v ^ (M-j) = b ^ w j) :
    ∃ k, canStop M k ∧ k ≤ M ∧ Nat.log b (evalSum M u v) = w k ∧
      ∀ j, canStop M j → j ≤ M ∧ w j ≤ w k := by
  have hc : (Icc 1 M).card = M := by simp
  have hb' : 1 < b := lt_of_le_of_lt (Nat.factorial_pos M) hb
  obtain ⟨k, hp, h⟩ := upper u v M (Icc 1 M) 0 0 hc
  obtain ⟨hk, hl⟩ := lower u v hp M hc
  rw [hw] at h hl
  rw [eval_eq]
  have hu : score u v M (Icc 1 M) 0 0 < b ^ (w k + 1) := by
    rw [pow_succ']
    exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right hb (by positivity))
  refine ⟨k, hp, hk, Nat.log_eq_of_pow_le_of_lt_pow hl hu, ?_⟩
  intro j hj
  obtain ⟨hj', hl'⟩ := lower u v hj M hc
  rw [hw] at hl'
  refine ⟨hj', ?_⟩
  by_contra! hlt
  exact (not_lt_of_ge (((Nat.pow_le_pow_iff_right hb').mpr hlt).trans hl')) hu

/- 每个长度 i + 1 的整块都含有一个余数合适的数。若有 i + 1 个
这样的整块，先前擦去的 i 个数不可能把它们全部覆盖。 -/
lemma blocks (M i s : ℕ) (B : Finset ℕ)
    (hc : (Icc 1 M \ B).card ≤ i) (stop : ∀ x ∈ B, ¬ (i + 1) ∣ s + x) :
    M < (i + 1) ^ 2 := by
  by_contra! hM
  let f := fun j => (i + 1) * (j + 1) - s % (i + 1)
  have hr := Nat.mod_lt s (show 0 < i + 1 by omega)
  have hpos (j : ℕ) : s % (i + 1) < (i + 1) * (j + 1) := by
    rw [Nat.mul_succ]
    omega
  have hi : Set.InjOn f (↑(range (i + 1)) : Set ℕ) := by
    intro j _ l _ e
    dsimp [f] at e
    have he : (i+1) * (j+1) = (i+1) * (l+1) := by
      have := hpos j
      have := hpos l
      omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (by omega) he)
  have sub : (range (i+1)).image f ⊆ Icc 1 M \ B := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have h := hpos j
    have hm : (i+1) * (j+1) ≤ M := by
      rw [pow_two] at hM
      exact (Nat.mul_le_mul_left (i+1) (mem_range.mp hj)).trans hM
    refine mem_sdiff.mpr ⟨mem_Icc.mpr (by dsimp [f]; omega), ?_⟩
    intro hb
    apply stop _ hb
    refine ⟨s / (i + 1) + (j + 1), ?_⟩
    rw [mul_add]
    dsimp [f]
    have := Nat.mod_add_div s (i+1)
    omega
  have h := (card_le_card sub).trans hc
  rw [card_image_of_injOn hi, card_range] at h
  omega

lemma short_bound (M : ℕ) {B : Finset ℕ} {i s k : ℕ} (p : Play B i s k)
    (hc : (Icc 1 M \ B).card ≤ i) : M < (i + k + 1) ^ 2 := by
  induction p with
  | stop h => exact blocks _ _ _ _ hc h
  | @step B i s k x _ _ _ ih =>
    have hs : Icc 1 M \ B.erase x ⊆ insert x (Icc 1 M \ B) := by
      intro y hy
      simp only [mem_sdiff, mem_erase, mem_insert] at hy ⊢
      tauto
    have he := (card_le_card hs).trans (card_insert_le _ _)
    rw [show i + (k + 1) = i + 1 + k by omega]
    exact ih (by omega)

/- 顺次擦去奇数，前 i 个奇数之和是 i²。奇数用完后仍可走到某个终局。 -/
lemma odds (n i : ℕ) (B : Finset ℕ)
    (ho : ∀ j, i ≤ j → j < n → 2 * j + 1 ∈ B) :
    ∃ k, Play B i (i ^ 2) k ∧ n ≤ i + k := by
  induction r : n - i generalizing i B with
  | zero =>
    obtain ⟨k, hp, _⟩ := upper 1 1 B.card B i (i^2) rfl
    exact ⟨k, hp, by omega⟩
  | succ r ih =>
    have hx := ho i le_rfl (by omega)
    have h : ∀ j, i + 1 ≤ j → j < n → 2*j+1 ∈ B.erase (2*i+1) := by
      intro j hj hn
      exact mem_erase.mpr ⟨by omega, ho j (by omega) hn⟩
    obtain ⟨k, hp, hk⟩ := ih (i+1) _ h (by omega)
    have he : i^2 + (2*i+1) = (i+1)^2 := by ring
    refine ⟨k+1, .step hx ?_ (by rw [he]; exact hp), by omega⟩
    rw [he, pow_two]
    exact dvd_mul_right _ _

end Erasure

theorem OMA.solution : type_of% @OMA.S_mo_313768_c2.main := by
  intro M _
  let b := M.factorial + 1
  have hb : M.factorial < b := Nat.lt_succ_self _
  have hs : IsLeast {k | canStop M k} (shortest M) := by
    obtain ⟨k, hp, hk, he, h⟩ :=
      Erasure.readout M b 1 b (fun j => M - j) hb (by simp)
    have e : shortest M = k := by
      change M - Nat.log b (evalSum M 1 b) = k
      rw [he]
      omega
    rw [e]
    refine ⟨hp, ?_⟩
    intro j hj
    obtain ⟨_, hj'⟩ := h j hj
    omega
  have hl : IsGreatest {k | canStop M k} (longest M) := by
    obtain ⟨k, hp, _, he, h⟩ :=
      Erasure.readout M b b 1 (fun j => j) hb (by simp)
    have e : longest M = k := he
    rw [e]
    exact ⟨hp, fun j hj => (h j hj).2⟩
  refine ⟨hs, hl, ?_, ?_⟩
  · have hp : Play (Icc 1 M) 0 0 (shortest M) := hs.1
    simpa using Erasure.short_bound M hp (by simp)
  · obtain ⟨k, hp, hk⟩ := Erasure.odds ((M + 1) / 2) 0 (Icc 1 M)
      (fun j _ hj => mem_Icc.mpr (by omega))
    have h : k ≤ longest M := hl.2 (show canStop M k from hp)
    omega
