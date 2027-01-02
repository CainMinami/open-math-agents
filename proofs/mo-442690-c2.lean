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
    apply union_subset (ih (by omega))
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hp' := ih (t := i) le_rfl hp
    simp only [box, Fintype.mem_piFinset, mem_Icc] at hp' ⊢
    intro j
    have hj : |f p j - p j| ≤ (1 : ℤ) := by
      rw [← hf p hp]
      exact single_le_sum (f := fun a => |f p a - p a|)
        (fun _ _ => abs_nonneg _) (mem_univ j)
    rw [abs_le] at hj
    specialize hp' j
    omega

lemma positiveSum {α : Type} [Fintype α] (f : α → ℕ) :
    0 < ∑ a, f a ↔ ∃ a, 0 < f a := by
  simp [Nat.pos_iff_ne_zero, Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Nat.zero_le (f a))]

lemma powerPath (A B : State d t) (ha : A.val = {0}) (hi : i ≤ t) :
    0 < (transfer d t ^ i) A B ↔ Reach i B.val := by
  classical
  induction i generalizing B with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    constructor
    · intro h
      split at h
      · subst B
        rw [ha]
        exact Reach.zero
      · omega
    · intro h
      have hb : B.val = {0} := by generalize B.val = s at *; cases h; rfl
      rw [if_pos (Subtype.ext (ha.trans hb.symm))]
      decide
  | succ i ih =>
    rw [pow_succ, Matrix.mul_apply, positiveSum]
    have aux (C : State d t) : 0 < (transfer d t ^ i) A C * transfer d t C B ↔
        Reach i C.val ∧ Move C.val B.val := by
      rw [← ih C (by omega)]
      have he : transfer d t C B = if Move C.val B.val then 1 else 0 := rfl
      rw [he]
      by_cases hm : Move C.val B.val <;> simp [hm]
    simp only [aux]
    constructor
    · rintro ⟨C, hc, hm⟩
      exact Reach.step hc hm
    · intro h
      generalize he : B.val = s at h
      cases h with
      | @step _ S _ hs hm =>
        exact ⟨⟨S, mem_powerset.mpr (inside hs (by omega))⟩, hs, hm⟩


lemma extractMax {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (size : α → ℕ) (hne : ∃ a, P a) :
    IsGreatest {n : ℕ | ∃ a, P a ∧ size a = n}
      (Nat.log (Fintype.card α + 1)
        (∑ a, if P a then (Fintype.card α + 1) ^ size a else 0)) := by
  obtain ⟨a, ha⟩ := hne
  let b := Fintype.card α + 1
  let w := fun x => if P x then b ^ size x else 0
  have hb : 1 < b := Nat.succ_lt_succ (Fintype.card_pos_iff.mpr ⟨a⟩)
  obtain ⟨m, hm, hmax⟩ := exists_max_image (univ.filter P) size
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hp := (mem_filter.mp hm).2
  have hlo : b ^ size m ≤ ∑ x, w x := by
    calc
      _ = w m := (if_pos hp).symm
      _ ≤ _ := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ m)
  have hhi : ∑ x, w x < b ^ (size m + 1) := by
    calc
      _ ≤ ∑ _x : α, b ^ size m := by
        apply sum_le_sum
        intro x hx
        dsimp [w]
        split
        · exact Nat.pow_le_pow_right (by omega) (hmax x (mem_filter.mpr ⟨hx, by assumption⟩))
        · exact Nat.zero_le _
      _ = Fintype.card α * b ^ size m := by simp
      _ < _ := by
        rw [pow_succ, mul_comm (b ^ size m)]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
  have hlog : Nat.log b (∑ x, w x) = size m := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  change IsGreatest _ (Nat.log b (∑ x, w x))
  rw [hlog]
  refine ⟨⟨m, hp, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmax x (mem_filter.mpr ⟨mem_univ _, hx⟩)

lemma reachable (hd : 0 < d) (n : ℕ) : ∃ S : Finset (Point d), Reach n S := by
  induction n with
  | zero => exact ⟨_, Reach.zero⟩
  | succ n ih =>
    obtain ⟨S, hs⟩ := ih
    let j : Fin d := ⟨0, hd⟩
    let f := fun (p : Point d) (k : Fin d) => p k + if k = j then 1 else 0
    refine ⟨_, Reach.step hs ⟨f, ?_, rfl⟩⟩
    intro p _
    simp [Adj, f, apply_ite (abs : ℤ → ℤ)]

lemma generalCount (hd : 0 < d) (n : ℕ) :
    IsGreatest {k : ℕ | ∃ S : Finset (Point d), Reach n S ∧ S.card = k} (count d n) := by
  let P := fun B : State d n =>
    0 < ∑ A : State d n, (if A.val = {0} then (transfer d n ^ n) A B else 0)
  have corr (B : State d n) : P B ↔ Reach n B.val := by
    unfold P
    rw [positiveSum]
    constructor
    · rintro ⟨A, h⟩
      split at h
      · exact (powerPath A B (by assumption) le_rfl).mp h
      · omega
    · intro h
      let A : State d n := ⟨{0}, mem_powerset.mpr (inside Reach.zero (Nat.zero_le n))⟩
      exact ⟨A, by rw [if_pos (show A.val = {0} from rfl)]
                   exact (powerPath A B rfl le_rfl).mpr h⟩
  have hn : ∃ B, P B := by
    obtain ⟨S, h⟩ := reachable hd n
    exact ⟨⟨S, mem_powerset.mpr (inside h le_rfl)⟩, (corr _).mpr h⟩
  have eq : {k : ℕ | ∃ S : Finset (Point d), Reach n S ∧ S.card = k} =
      {k : ℕ | ∃ B, P B ∧ B.val.card = k} := by
    ext k
    constructor
    · rintro ⟨S, h, rfl⟩
      exact ⟨⟨S, mem_powerset.mpr (inside h le_rfl)⟩, (corr _).mpr h, rfl⟩
    · rintro ⟨B, h, rfl⟩
      exact ⟨B.val, (corr _).mp h, rfl⟩
  rw [eq]
  exact extractMax P (fun B => B.val.card) hn


noncomputable section

abbrev Plane := Point 2

def xy (x y : ℤ) : Plane := ![x, y]

lemma coords (p : Plane) : xy (p 0) (p 1) = p := by
  funext j
  fin_cases j <;> rfl

lemma adj2 (p q : Plane) :
    Adj p q ↔ |q 0 - p 0| + |q 1 - p 1| = 1 := by
  simp [Adj, Fin.sum_univ_two]

/- 以第一条边的两个端点为中心。横坐标为 -k 和 k+1 的两列到该边的水平距离均为 k。 -/
def dx (x : ℤ) : ℤ := max (-x) (x - 1)

def cols (k : ℕ) (l u : ℤ) : Finset Plane :=
  (Icc l u).image (xy (-↑k)) ∪ (Icc l u).image (xy (↑k + 1))

lemma line_mem (x l u : ℤ) (p : Plane) :
    p ∈ (Icc l u).image (xy x) ↔ p 0 = x ∧ l ≤ p 1 ∧ p 1 ≤ u := by
  constructor
  · rintro hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    exact ⟨rfl, mem_Icc.mp hy⟩
  · rintro ⟨rfl, h⟩
    exact mem_image.mpr ⟨p 1, mem_Icc.mpr h, coords p⟩

lemma cols_mem (k : ℕ) (l u : ℤ) (p : Plane) :
    p ∈ cols k l u ↔ dx (p 0) = k ∧ l ≤ p 1 ∧ p 1 ≤ u := by
  simp only [cols, mem_union, line_mem, dx]
  omega

lemma cols_card (k : ℕ) (l u : ℤ) :
    (cols k l u).card = 2 * (u + 1 - l).toNat := by
  have inj (x : ℤ) : Function.Injective (xy x) := by
    intro y z h
    exact congrFun h 1
  unfold cols
  rw [card_union_of_disjoint, card_image_of_injective _ (inj _),
    card_image_of_injective _ (inj _), Int.card_Icc, two_mul]
  rw [disjoint_left]
  intro p hp hq
  rw [line_mem] at hp hq
  omega


def region (m b : ℕ) : Finset Plane :=
  (range m).biUnion fun k => cols k (↑k + 1 - ↑m) (↑m - 1 - ↑k + ↑b)

lemma region_mem (m b : ℕ) (p : Plane) :
    p ∈ region m b ↔ dx (p 0) < m ∧ dx (p 0) + 1 - m ≤ p 1 ∧
      p 1 ≤ ↑m - 1 - dx (p 0) + b := by
  simp only [region, mem_biUnion, mem_range, cols_mem]
  constructor
  · rintro ⟨k, hk, he, h⟩
    omega
  · intro h
    refine ⟨(dx (p 0)).toNat, ?_⟩
    unfold dx at *
    omega

lemma region_card (m b : ℕ) : (region m b).card = 2*m^2 + 2*m*b := by
  unfold region
  rw [card_biUnion]
  · simp only [cols_card]
    have eq (k : ℕ) (hk : k ∈ range m) :
        2 * ((↑m - 1 - ↑k + ↑b : ℤ) + 1 - (↑k + 1 - ↑m)).toNat + (4*k + 2) =
        4*m + 2*b := by
      rw [mem_range] at hk
      omega
    have hh := sum_congr (s₁ := range m) rfl eq
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, sum_const,
      card_range, smul_eq_mul, smul_eq_mul] at hh
    have ht : 2 * ∑ k ∈ range m, k = m * (m - 1) := by
      simpa [mul_comm] using sum_range_id_mul_two m
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one] at ht
      rw [← mul_sum]
      nlinarith
  · intro j _ k _ hjk
    apply disjoint_left.mpr
    intro p hp hq
    simp only [cols_mem] at hp hq
    omega


def rad (p : Plane) := dx (p 0) + |p 1|

lemma lipschitz {p q : Plane} (h : Adj p q) : rad q ≤ rad p + 1 := by
  rw [adj2] at h
  simp only [rad, dx, abs_eq_max_neg] at *
  omega

lemma orient {q : Plane} (h : Adj 0 q) :
    ∃ e : Plane → Plane, Function.Injective e ∧
      (∀ p r, Adj p r → Adj (e p) (e r)) ∧ rad (e 0) = 0 ∧ rad (e q) = 0 := by
  simp only [adj2, Pi.zero_apply, sub_zero, abs_eq_max_neg] at h
  have casesq : (q 0 = 1 ∧ q 1 = 0) ∨ (q 0 = -1 ∧ q 1 = 0) ∨
      (q 1 = 1 ∧ q 0 = 0) ∨ (q 1 = -1 ∧ q 0 = 0) := by omega
  rcases casesq with hq | hq | hq | hq
  · refine ⟨id, Function.injective_id, fun _ _ h' => h', ?_, ?_⟩ <;>
      norm_num [rad, dx, hq.1, hq.2]
  · refine ⟨fun p => xy (-p 0) (p 1), ?_, ?_, ?_, ?_⟩
    · intro p r he
      have h0 : -p 0 = -r 0 := congrFun he 0
      have h1 : p 1 = r 1 := congrFun he 1
      funext j
      fin_cases j
      · exact neg_inj.mp h0
      · exact h1
    · intro p r hp
      simp only [adj2, xy, Matrix.cons_val_zero, Matrix.cons_val_one, abs_eq_max_neg] at *
      omega
    · norm_num [rad, dx, xy]
    · norm_num [rad, dx, xy, hq.1, hq.2]
  · refine ⟨fun p => xy (p 1) (p 0), ?_, ?_, ?_, ?_⟩
    · intro p r he
      funext j
      fin_cases j
      · exact congrFun he 1
      · exact congrFun he 0
    · intro p r hp
      simpa [adj2, xy, add_comm] using hp
    · norm_num [rad, dx, xy]
    · norm_num [rad, dx, xy, hq.1, hq.2]
  · refine ⟨fun p => xy (-p 1) (p 0), ?_, ?_, ?_, ?_⟩
    · intro p r he
      have h1 : -p 1 = -r 1 := congrFun he 0
      funext j
      fin_cases j
      · exact congrFun he 1
      · exact neg_inj.mp h1
    · intro p r hp
      simp only [adj2, xy, Matrix.cons_val_zero, Matrix.cons_val_one, abs_eq_max_neg] at *
      omega
    · norm_num [rad, dx, xy]
    · norm_num [rad, dx, xy, hq.1, hq.2]

def far (e : Plane → Plane) (S : Finset Plane) (k : ℤ) :=
  S.filter fun p => k ≤ rad (e p)

lemma far_move {S T : Finset Plane} (h : Move S T) (e : Plane → Plane)
    (he : ∀ p q, Adj p q → Adj (e p) (e q)) (k : ℤ) :
    (far e T k).card ≤ (far e S k).card + (far e S (k-1)).card := by
  obtain ⟨f, hf, rfl⟩ := h
  have sub : far e (S ∪ S.image f) k ⊆ far e S k ∪ (far e S (k-1)).image f := by
    intro q hq
    obtain ⟨hq, hk⟩ := mem_filter.mp hq
    rcases mem_union.mp hq with hq | hq
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,hk⟩)
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have hle := lipschitz (he p _ (hf p hp))
      exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, by omega⟩, rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))


/- 首次选点后再走 n 步。距离至少 n 的点至多两个，距离至少 n-1 的点至多 2n+2 个。 -/
lemma layers (n : ℕ) {S : Finset Plane} (h : Reach (n+1) S) :
    ∃ e : Plane → Plane, Function.Injective e ∧ (∀ p q, Adj p q → Adj (e p) (e q)) ∧
      (∀ p ∈ S, rad (e p) ≤ n) ∧ (far e S n).card ≤ 2 ∧
      (far e S (↑n-1)).card ≤ 2*n + 2 := by
  induction n generalizing S with
  | zero =>
    cases h with
    | step hs hm =>
      cases hs
      obtain ⟨f, hf, rfl⟩ := hm
      obtain ⟨e, hinj, he, h0, hq⟩ := orient (hf 0 (by simp))
      have hc : (({0} : Finset Plane) ∪ ({0} : Finset Plane).image f).card ≤ 2 :=
        (card_union_le _ _).trans (by simp)
      refine ⟨e, hinj, he, ?_, (card_filter_le _ _).trans hc, (card_filter_le _ _).trans hc⟩
      simp [h0, hq]
  | succ n ih =>
    cases h with
    | @step _ T _ ht hm =>
      obtain ⟨e, hinj, he, hr, h1, h2⟩ := ih ht
      refine ⟨e, hinj, he, ?_, ?_, ?_⟩
      · obtain ⟨f, hf, rfl⟩ := hm
        intro q hq
        rcases mem_union.mp hq with hq | hq
        · have := hr q hq
          omega
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          have := hr p hp
          have := lipschitz (he p _ (hf p hp))
          omega
      · have hem : far e T (↑n+1) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hp, hk⟩ := mem_filter.mp hp
          have := hr p hp
          omega
        push_cast
        have hb := far_move hm e he (↑n+1)
        rw [hem, card_empty, add_sub_cancel_right] at hb
        omega
      · push_cast
        rw [add_sub_cancel_right]
        have hb := far_move hm e he n
        omega

lemma upper (m : ℕ) {S : Finset Plane} (hs : Reach (m+2) S) :
    S.card ≤ 2*m^2 + 2*m + 4 := by
  obtain ⟨e, hi, _, _, _, h⟩ := layers (m+1) hs
  push_cast at h
  rw [add_sub_cancel_right] at h
  have sub : S.image e ⊆ region m 0 ∪ (far e S m).image e := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    by_cases hk : (m : ℤ) ≤ rad (e p)
    · exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hk⟩, rfl⟩)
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
  rw [adj2]
  unfold send
  split
  · rename_i h
    split <;> simp [xy, h.1]
  · split <;> simp [xy]

def filled (n : ℕ) (p : Plane) : Prop :=
  (p 1 = 0 ∧ dx (p 0) ≤ n) ∨ (0 < p 1 ∧ dx (p 0) + p 1 + 1 ≤ n) ∨
    (p 1 < 0 ∧ dx (p 0) - p 1 + 2 ≤ n)

lemma filled_step (n : ℕ) (p : Plane) (hp : filled (n+1) p) :
    filled n p ∨ ∃ q, filled n q ∧ send n q = p := by
  by_cases old : filled n p
  · exact Or.inl old
  right
  unfold filled at hp old
  rcases lt_trichotomy (p 1) 0 with h | h | h
  · refine ⟨xy (p 0) (p 1 + 1), ?_, ?_⟩
    · simp only [filled, xy, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · have a : ¬ (p 1 + 1 = 0 ∧ dx (p 0) = n) := by omega
      have b : ¬ (0 < p 1 + 1 ∨ (p 1 + 1 = 0 ∧ dx (p 0) + 1 = n)) := by omega
      simp only [send, xy, Matrix.cons_val_zero, Matrix.cons_val_one, if_neg a, if_neg b,
        add_sub_cancel_right]
      exact coords p
  · unfold dx at hp old
    by_cases hx : p 0 ≤ 0
    · have ha : p 0 + 1 ≤ 0 := by omega
      have he : dx (p 0 + 1) = n := by unfold dx; omega
      refine ⟨xy (p 0 + 1) 0, Or.inl ⟨rfl, le_of_eq he⟩, ?_⟩
      simp only [send, xy, Matrix.cons_val_zero, Matrix.cons_val_one, he, and_self,
        if_true, if_pos ha, add_sub_cancel_right]
      simpa only [h, xy] using coords p
    · have ha : ¬ (p 0 - 1 ≤ 0) := by omega
      have he : dx (p 0 - 1) = n := by unfold dx; omega
      refine ⟨xy (p 0 - 1) 0, Or.inl ⟨rfl, le_of_eq he⟩, ?_⟩
      simp only [send, xy, Matrix.cons_val_zero, Matrix.cons_val_one, he, and_self,
        if_true, if_neg ha, sub_add_cancel]
      simpa only [h, xy] using coords p
  · refine ⟨xy (p 0) (p 1 - 1), ?_, ?_⟩
    · simp only [filled, xy, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · have a : ¬ (p 1 - 1 = 0 ∧ dx (p 0) = n) := by omega
      have b : 0 < p 1 - 1 ∨ (p 1 - 1 = 0 ∧ dx (p 0) + 1 = n) := by omega
      simp only [send, xy, Matrix.cons_val_zero, Matrix.cons_val_one, if_neg a, if_pos b,
        sub_add_cancel]
      exact coords p


lemma build (n : ℕ) : ∃ S : Finset Plane, Reach (n+1) S ∧ ∀ p, filled n p → p ∈ S := by
  induction n with
  | zero =>
    let q := xy 1 0
    have h : Adj 0 q := by norm_num [adj2, q, xy]
    refine ⟨_, Reach.step Reach.zero ⟨fun _ => q, ?_, rfl⟩, ?_⟩
    · simpa using h
    · intro p hp
      simp only [filled, dx] at hp
      have h0 : p 0 = 0 ∨ p 0 = 1 := by omega
      have h1 : p 1 = 0 := by omega
      have he := coords p
      rcases h0 with hz | hz
      · rw [hz, h1] at he
        have hzero : xy 0 0 = 0 := by funext j; fin_cases j <;> rfl
        rw [hzero] at he
        exact mem_union_left _ (mem_singleton.mpr he.symm)
      · rw [hz, h1] at he
        exact mem_union_right _ (mem_image.mpr ⟨0, mem_singleton_self _, he⟩)
  | succ n ih =>
    obtain ⟨S, hs, hfill⟩ := ih
    refine ⟨_, Reach.step hs ⟨send n, fun p _ => send_adj n p, rfl⟩, ?_⟩
    intro p hp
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
  have h₁ : Disjoint (cols m 0 0) (cols (m+1) 0 0) := by
    apply disjoint_left.mpr
    intro p h k
    rw [cols_mem] at h k
    omega
  have h₂ : Disjoint (region m 1) (cols m 0 0 ∪ cols (m+1) 0 0) := by
    apply disjoint_left.mpr
    intro p h k
    simp only [region_mem, mem_union, cols_mem] at h k
    omega
  have hc := card_le_card sub
  rw [card_union_of_disjoint h₂, card_union_of_disjoint h₁, region_card, cols_card, cols_card] at hc
  exact ⟨S, hs, by omega⟩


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
      cases h with
      | step hs hm =>
        cases hs
        obtain ⟨f, hf, rfl⟩ := hm
        have hn : f 0 ≠ 0 := by
          intro he
          have hx := hf 0 (by simp)
          simp [Adj, he] at hx
        simp [Ne.symm hn]
    obtain ⟨S, hs⟩ := reachable (d := 2) (by decide) 1
    refine ⟨⟨S, hs, two hs⟩, ?_⟩
    rintro _ ⟨T, ht, rfl⟩
    exact le_of_eq (two ht)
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
