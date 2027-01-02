import OMAStatements.S_mo_442690_c2

namespace OMA.S_mo_442690_c2
open Finset

variable {d t i : ℕ}

lemma inside {S : Finset (Point d)} (h : Reach i S) (hi : i ≤ t) :
    S ⊆ box d t := by
  induction h generalizing t with
  | zero =>
    simp [box, Fintype.mem_piFinset]
  | @step i S T h m ih =>
    obtain ⟨f, hf, rfl⟩ := m
    refine union_subset (ih (by omega)) (image_subset_iff.mpr fun p hp => ?_)
    have hp' := ih (t := i) le_rfl hp
    simp only [box, Fintype.mem_piFinset, mem_Icc] at hp' ⊢
    intro j
    have hj := (single_le_sum (f := fun a => |f p a - p a|)
      (fun _ _ => abs_nonneg _) (mem_univ j)).trans_eq (hf p hp)
    rw [abs_le] at hj
    specialize hp' j
    omega

lemma powerPath (A B : State d t) (ha : A.val = {0}) (hi : i ≤ t) :
    0 < (transfer d t ^ i) A B ↔ Reach i B.val := by
  classical
  induction i generalizing B with
  | zero =>
    have : Reach 0 B.val ↔ B.val = {0} :=
      ⟨fun h => by generalize B.val = s at *; cases h; rfl, fun h => h ▸ Reach.zero⟩
    rw [this, ← ha, pow_zero, Matrix.one_apply]
    split_ifs with h <;> simp [h, eq_comm]
  | succ i ih =>
    have (C : State d t) : 0 < transfer d t C B ↔ Move C.val B.val := by
      simp [transfer, Nat.pos_iff_ne_zero]
    simp only [pow_succ, Matrix.mul_apply, sum_pos_iff, CanonicallyOrderedAdd.mul_pos, this,
      ih _ (by omega : i ≤ t), mem_univ, true_and]
    refine ⟨fun ⟨C, hc, hm⟩ => hc.step hm, fun h => ?_⟩
    obtain _ | ⟨hs, hm⟩ := h
    exact ⟨⟨_, mem_powerset.mpr (inside hs (by omega))⟩, hs, hm⟩

lemma reachable (hd : 0 < d) (n : ℕ) : ∃ S : Finset (Point d), Reach n S := by
  induction n with
  | zero => exact ⟨_, Reach.zero⟩
  | succ n ih =>
    obtain ⟨S, hs⟩ := ih
    exact ⟨_, hs.step ⟨(· + Pi.single ⟨0, hd⟩ 1), fun p _ => by
      simp [Adj, Pi.single_apply, apply_ite (abs : ℤ → ℤ)], rfl⟩⟩

lemma generalCount (hd : 0 < d) (n : ℕ) :
    IsGreatest {k : ℕ | ∃ S : Finset (Point d), Reach n S ∧ S.card = k} (count d n) := by
  classical
  have mem {S : Finset (Point d)} (h : Reach n S) : S ∈ (box d n).powerset :=
    mem_powerset.mpr (inside h le_rfl)
  let A : State d n := ⟨{0}, mem_powerset.mpr (inside Reach.zero n.zero_le)⟩
  have corr (B : State d n) : (0 < ∑ C : State d n, if C.val = {0} then (transfer d n ^ n) C B
      else 0) ↔ Reach n B.val := by
    have (C : State d n) : C.val = {0} ↔ C = A := (Subtype.ext_iff (a2 := A)).symm
    simp [this, powerPath A B rfl le_rfl]
  obtain ⟨S, hs⟩ := reachable hd n
  obtain ⟨m, hm, hmax⟩ := exists_max_image (univ.filter fun B : State d n => Reach n B.val)
    (fun B => B.val.card) ⟨⟨S, mem hs⟩, by simpa⟩
  have hlog : count d n = m.val.card := by
    simp only [count, corr]
    rw [← sum_filter]
    refine Nat.log_eq_of_pow_le_of_lt_pow (single_le_sum (f := fun B : State d n =>
      (Fintype.card (State d n) + 1) ^ B.val.card) (fun _ _ => Nat.zero_le _) hm)
      ((sum_le_card_nsmul _ _ _ fun x hx =>
        Nat.pow_le_pow_right (Nat.succ_pos _) (hmax x hx)).trans_lt ?_)
    rw [pow_succ', smul_eq_mul]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le (card_le_univ _)) (by positivity)
  rw [hlog]
  refine ⟨⟨_, (mem_filter.mp hm).2, rfl⟩, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  exact hmax ⟨T, mem ht⟩ (by simpa)


noncomputable section

abbrev Plane := Point 2

def xy (x y : ℤ) : Plane := ![x, y]

lemma adj2 (p q : Plane) :
    Adj p q ↔ |q 0 - p 0| + |q 1 - p 1| = 1 := by
  simp [Adj, Fin.sum_univ_two]

/- 以第一条边的两个端点为中心。横坐标为 -k 和 k+1 的两列到该边的水平距离均为 k。 -/
def dx (x : ℤ) : ℤ := max (-x) (x - 1)

def cols (k : ℕ) (l u : ℤ) : Finset Plane :=
  Fintype.piFinset ![{-(k:ℤ), (k:ℤ) + 1}, Icc l u]

lemma cols_mem (k : ℕ) (l u : ℤ) (p : Plane) :
    p ∈ cols k l u ↔ dx (p 0) = k ∧ l ≤ p 1 ∧ p 1 ≤ u := by
  simp [cols, Fin.forall_fin_two, dx]
  omega

lemma cols_card (k : ℕ) (l u : ℤ) :
    (cols k l u).card = 2 * (u + 1 - l).toNat := by
  simp [cols, Fin.prod_univ_two, card_pair (show -(k:ℤ) ≠ k+1 by omega)]


def region (m b : ℕ) : Finset Plane :=
  (range m).biUnion fun k => cols (m-1-k) (-k) (k+b)

lemma region_mem (m b : ℕ) (p : Plane) :
    p ∈ region m b ↔ dx (p 0) < m ∧ dx (p 0) + 1 - m ≤ p 1 ∧
      p 1 ≤ ↑m - 1 - dx (p 0) + b := by
  simp only [region, mem_biUnion, mem_range, cols_mem]
  constructor
  · rintro ⟨k, hk, he, h⟩
    omega
  · intro h
    refine ⟨(m - 1 - dx (p 0)).toNat, ?_⟩
    unfold dx at *
    omega

lemma region_card (m b : ℕ) : (region m b).card = 2*m^2 + 2*m*b := by
  rw [region, card_biUnion]
  · have (k : ℕ) : ((k:ℤ) + b + 1 - -k).toNat = 2*k+b+1 := by omega
    simp only [cols_card, this]
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  · intro j hj k hk hjk
    refine disjoint_left.mpr fun p hp hq => ?_
    simp only [cols_mem, coe_range, Set.mem_Iio] at hp hq hj hk
    omega


def rad (p : Plane) := dx (p 0) + |p 1|

lemma lipschitz {p q : Plane} (h : Adj p q) : rad q ≤ rad p + 1 := by
  rw [adj2] at h
  simp only [rad, dx, abs_eq_max_neg] at *
  omega

lemma orient {q : Plane} (h : Adj 0 q) :
    ∃ e : Plane → Plane, Function.Injective e ∧
      (∀ p r, Adj p r → Adj (e p) (e r)) ∧ rad (e 0) = 0 ∧ rad (e q) = 0 := by
  rw [adj2] at h
  refine ⟨fun p => xy (q 0 * p 0 + q 1 * p 1) (q 0 * p 1 - q 1 * p 0), ?_⟩
  have : q 0 = 1 ∧ q 1 = 0 ∨ q 0 = -1 ∧ q 1 = 0 ∨ q 0 = 0 ∧ q 1 = 1 ∨ q 0 = 0 ∧ q 1 = -1 := by
    simp only [Pi.zero_apply, sub_zero, abs_eq_max_neg] at h
    omega
  obtain ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ := this <;>
    refine ⟨fun p r h => ?_, fun p r h => ?_, ?_, ?_⟩ <;>
    simp_all [adj2, xy, rad, dx, funext_iff, Fin.forall_fin_two] <;>
    simp only [abs_eq_max_neg] at * <;> omega

def far (e : Plane → Plane) (S : Finset Plane) (k : ℤ) :=
  S.filter fun p => k ≤ rad (e p)

lemma far_move {S T : Finset Plane} (h : Move S T) (e : Plane → Plane)
    (he : ∀ p q, Adj p q → Adj (e p) (e q)) (k : ℤ) :
    (far e T k).card ≤ (far e S k).card + (far e S (k-1)).card := by
  obtain ⟨f, hf, rfl⟩ := h
  simp only [far, filter_union, filter_image]
  refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (card_le_card fun p hp => ?_)) _)
  rw [mem_filter] at hp ⊢
  have := lipschitz (he p _ (hf p hp.1))
  exact ⟨hp.1, by omega⟩


/- 首次选点后再走 n 步。距离至少 n 的点至多两个，距离至少 n-1 的点至多 2n+2 个。 -/
lemma layers (n : ℕ) {S : Finset Plane} (h : Reach (n+1) S) :
    ∃ e : Plane → Plane, Function.Injective e ∧ (∀ p q, Adj p q → Adj (e p) (e q)) ∧
      (∀ p ∈ S, rad (e p) ≤ n) ∧ (far e S n).card ≤ 2 ∧
      (far e S (↑n-1)).card ≤ 2*n + 2 := by
  induction n generalizing S with
  | zero =>
    obtain _ | ⟨hs, hm⟩ := h
    cases hs
    obtain ⟨f, hf, rfl⟩ := hm
    obtain ⟨e, hinj, he, h0, hq⟩ := orient (hf 0 (by simp))
    have hc : (({0} : Finset Plane) ∪ ({0} : Finset Plane).image f).card ≤ 2 :=
      (card_union_le _ _).trans (by simp)
    exact ⟨e, hinj, he, by simp [h0, hq], (card_filter_le _ _).trans hc, (card_filter_le _ _).trans hc⟩
  | succ n ih =>
    cases h with | @step _ T _ ht hm =>
    obtain ⟨e, hinj, he, hr, h1, h2⟩ := ih ht
    have hb := far_move hm e he (↑n+1)
    rw [show far e T (↑n+1) = ∅ from filter_eq_empty_iff.mpr fun p hp => by
      have := hr p hp; omega, card_empty, add_sub_cancel_right] at hb
    have hc := far_move hm e he n
    refine ⟨e, hinj, he, ?_, ?_, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := hm
      simp only [forall_mem_union, forall_mem_image]
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · have := hr p hp
        omega
      · have := hr p hp
        have := lipschitz (he p _ (hf p hp))
        omega
    all_goals
      push_cast
      try rw [add_sub_cancel_right]
      omega

lemma upper (m : ℕ) {S : Finset Plane} (hs : Reach (m+2) S) :
    S.card ≤ 2*m^2 + 2*m + 4 := by
  obtain ⟨e, hi, _, _, _, h⟩ := layers (m+1) hs
  push_cast at h
  rw [add_sub_cancel_right] at h
  have sub : S.image e ⊆ region m 0 ∪ (far e S m).image e := by
    refine image_subset_iff.mpr fun p hp => ?_
    by_cases hk : (m : ℤ) ≤ rad (e p)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hp, hk⟩))
    · apply mem_union_left
      rw [region_mem]
      simp only [rad, abs_eq_max_neg] at hk
      omega
  have hb := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ hi, card_image_of_injective _ hi, region_card] at hb
  omega


/- 每个横轴上的点依次向外、向上、向下发送。离开横轴后沿竖直方向延伸。 -/
def send (n : ℕ) (p : Plane) : Plane :=
  if p 1 = 0 ∧ dx (p 0) = n then
    xy (if p 0 ≤ 0 then p 0 - 1 else p 0 + 1) 0
  else if 0 < p 1 ∨ (p 1 = 0 ∧ dx (p 0) + 1 = n) then
    xy (p 0) (p 1 + 1)
  else xy (p 0) (p 1 - 1)

lemma send_adj (n : ℕ) (p : Plane) : Adj p (send n p) := by
  unfold send
  split_ifs <;> simp_all [adj2, xy]

def filled (n : ℕ) (p : Plane) : Prop :=
  (p 1 = 0 ∧ dx (p 0) ≤ n) ∨ (0 < p 1 ∧ dx (p 0) + p 1 + 1 ≤ n) ∨
    (p 1 < 0 ∧ dx (p 0) - p 1 + 2 ≤ n)

lemma filled_step (n : ℕ) (p : Plane) (hp : filled (n+1) p) :
    filled n p ∨ ∃ q, filled n q ∧ send n q = p := by
  refine or_iff_not_imp_left.mpr fun old => ?_
  unfold filled dx at hp old
  obtain h | h | h := lt_trichotomy (p 1) 0
  · refine ⟨xy (p 0) (p 1 + 1), by simp [filled, dx, xy]; omega, ?_⟩
    rw [send, if_neg, if_neg] <;> simp [xy, dx, funext_iff, Fin.forall_fin_two] <;> omega
  · refine ⟨xy (if p 0 ≤ 0 then p 0 + 1 else p 0 - 1) 0,
      by simp [filled, dx, xy]; split_ifs <;> omega, ?_⟩
    rw [send, if_pos] <;> simp [xy, dx, funext_iff, Fin.forall_fin_two] <;>
      (try split_ifs) <;> omega
  · refine ⟨xy (p 0) (p 1 - 1), by simp [filled, dx, xy]; omega, ?_⟩
    rw [send, if_neg, if_pos] <;> simp [xy, dx, funext_iff, Fin.forall_fin_two] <;> omega


lemma build (n : ℕ) : ∃ S : Finset Plane, Reach (n+1) S ∧ ∀ p, filled n p → p ∈ S := by
  induction n with
  | zero =>
    refine ⟨_, Reach.step Reach.zero ⟨fun _ => xy 1 0, by simp [adj2, xy], rfl⟩, fun p hp => ?_⟩
    have : p = 0 ∨ p = xy 1 0 := by
      unfold filled dx at hp
      simp [funext_iff, Fin.forall_fin_two, xy]
      omega
    simpa
  | succ n ih =>
    obtain ⟨S, hs, hfill⟩ := ih
    refine ⟨_, Reach.step hs ⟨send n, fun p _ => send_adj n p, rfl⟩, fun p hp => ?_⟩
    rcases filled_step n p hp with ho | ⟨q, hq, he⟩
    · exact mem_union_left _ (hfill _ ho)
    · exact mem_union_right _ (mem_image.mpr ⟨q, hfill _ hq, he⟩)

lemma lower (m : ℕ) : ∃ S : Finset Plane, Reach (m+2) S ∧ 2*m^2 + 2*m + 4 ≤ S.card := by
  obtain ⟨S, hs, hf⟩ := build (m+1)
  have sub : region m 1 ∪ (cols m 0 0 ∪ cols (m+1) 0 0) ⊆ S := by
    intro p hp
    apply hf
    simp only [mem_union, cols_mem, region_mem] at hp
    unfold filled
    omega
  have hc := card_le_card sub
  rw [card_union_of_disjoint, card_union_of_disjoint, region_card, cols_card, cols_card] at hc
  · exact ⟨S, hs, by omega⟩
  all_goals
    refine disjoint_left.mpr fun p h k => ?_
    simp only [region_mem, mem_union, cols_mem] at h k
    omega


lemma planarCount (n : ℕ) :
    IsGreatest {k : ℕ | ∃ S : Finset Plane, Reach n S ∧ S.card = k} (planar n) := by
  match n with
  | 0 =>
    refine ⟨⟨_, Reach.zero, by simp [planar]⟩, ?_⟩
    rintro _ ⟨S, hs, rfl⟩
    cases hs
    simp [planar]
  | 1 =>
    have two {S : Finset Plane} (h : Reach 1 S) : S.card = 2 := by
      obtain _ | ⟨hs, hm⟩ := h
      cases hs
      obtain ⟨f, hf, rfl⟩ := hm
      have hn : 0 ≠ f 0 := fun he => by simpa [Adj, ← he] using hf 0 (by simp)
      simp [hn]
    obtain ⟨S, hs⟩ := reachable (d := 2) two_pos 1
    refine ⟨⟨S, hs, two hs⟩, ?_⟩
    rintro _ ⟨T, ht, rfl⟩
    exact (two ht).le
  | m+2 =>
    have form : planar (m+2) = 2*m^2 + 2*m + 4 := by
      rw [planar, if_neg (by omega), Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    rw [form]
    obtain ⟨S, h, hl⟩ := lower m
    refine ⟨⟨S, h, le_antisymm (upper m h) hl⟩, ?_⟩
    rintro _ ⟨T, ht, rfl⟩
    exact upper m ht

end
end OMA.S_mo_442690_c2

theorem OMA.solution : type_of% @OMA.S_mo_442690_c2.main :=
  ⟨fun _ hd => OMA.S_mo_442690_c2.generalCount hd, OMA.S_mo_442690_c2.planarCount⟩
