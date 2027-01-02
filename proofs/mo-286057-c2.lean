import OMAStatements.S_mo_286057_c2

/-!
受 Dev Singh (iis:2611.00536) 的交替环切割构造启发。
这里用沿交替路径移动切口的双射证明计数不变，避免对有色子图作容斥。
-/

open Equiv Finset SimpleGraph
open scoped Classical
noncomputable section
namespace CutMatching

variable {X : Type}

def blue (r p : Perm X) : Perm X := p * r * p⁻¹

lemma blue_act (r p : Perm X) (x : X) : blue r p (p x) = p (r x) := by
  simp [blue]

abbrev H (r : Perm X) := Subgroup.centralizer ({r} : Set (Perm X))

lemma central {r u : Perm X} : u ∈ H r ↔ r * u = u * r := by
  simp [H, Subgroup.mem_centralizer_iff]

lemma acts {r : Perm X} (u : H r) (x : X) : r (u.val x) = u.val (r x) :=
  DFunLike.congr_fun (central.mp u.property) x

variable [DecidableEq X] [Fintype X]

def Small (r p : Perm X) : Prop :=
  ∀ x : X, ∃ S : Finset X, x ∈ S ∧ 10 * S.card ≤ 9 * Fintype.card X ∧
    (∀ z ∈ S, r z ∈ S) ∧ (∀ z ∈ S, blue r p z ∈ S)

lemma small_relabel {r p : Perm X} (h : Small r p) (u v : H r) :
    Small r (u.val * p * v.val) := by
  intro x
  obtain ⟨S, hx, hc, hr, hb⟩ := h (u.val.symm x)
  refine ⟨S.image u.val, mem_image.mpr ⟨_, hx, by simp⟩, ?_, ?_, ?_⟩
  · rwa [card_image_of_injective _ u.val.injective]
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_, hr w hw, (acts u w).symm⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨_, hb w hw, ?_⟩
    have he : blue r (u.val * p * v.val) * u.val = u.val * blue r p := by
      unfold blue
      rw [mul_assoc (u.val * p) v.val r, ← central.mp v.property]
      group
    exact (DFunLike.congr_fun he w).symm

omit [DecidableEq X] in
lemma component_bound {r p : Perm X} (G : SimpleGraph X)
    (hg : ∀ x y, G.Adj x y ↔ r x = y) (h : Small r p)
    (S : Finset X)
    (hs : ∀ u ∈ S, ∀ v ∈ S, (G ⊔ G.map p.toEmbedding).Reachable u v) :
    10 * S.card ≤ 9 * Fintype.card X := by
  rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  obtain ⟨C, hxC, hc, hr, hb⟩ := h x
  suffices S ⊆ C from le_trans (Nat.mul_le_mul_left _ (card_le_card this)) hc
  intro y hy
  have path := (reachable_iff_reflTransGen _ _).mp (hs x hx y hy)
  clear hy
  induction path with
  | refl => exact hxC
  | @tail a b _ edge ih =>
    rcases edge with e | e
    · rw [← (hg a b).mp e]
      exact hr a ih
    · obtain ⟨w,z,had,hw,hz⟩ := (map_adj _ _ _ _).mp e
      have eq : blue r p a = b := by
        rw [← hw]
        change blue r p (p w) = b
        rw [blue_act, (hg w z).mp had]
        exact hz
      rw [← eq]
      exact hb a ih

-- x i 和 r (x i) 是沿交替路径经过的第 i 条红边。
structure Trail (r p : Perm X) where
  x : ℕ → X
  step : ∀ i, blue r p (r (x i)) = x (i+1)

variable {r p : Perm X}

omit [DecidableEq X] [Fintype X] in
lemma blue_inv (hr : Function.Involutive r) : Function.Involutive (blue r p) := by
  intro z
  obtain ⟨w,rfl⟩ := p.surjective z
  rw [blue_act, blue_act, hr w]

omit [DecidableEq X] [Fintype X] in
lemma blue_free (hf : ∀ z, r z ≠ z) (z : X) : blue r p z ≠ z := by
  obtain ⟨w,rfl⟩ := p.surjective z
  rw [blue_act]
  exact p.injective.ne (hf w)

namespace Trail
variable (t : Trail r p)

omit [DecidableEq X] [Fintype X] in
lemma across (hr : Function.Involutive r) (hf : ∀ z, r z ≠ z) (i j : ℕ) :
    r (t.x i) ≠ t.x j := by
  suffices aux : ∀ m a b : ℕ, b = a + m → r (t.x a) ≠ t.x b by
    rcases le_total i j with h|h
    · exact aux (j-i) i j (by omega)
    · intro e
      exact aux (i-j) j i (by omega) (by rw [← e, hr _])
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b he e
    cases m with
    | zero => exact hf _ (by simpa [he] using e)
    | succ m =>
      have e' : t.x (a+1) = r (t.x (a+m)) := by
        rw [← t.step a, e, show b = a+m+1 by omega, ← t.step (a+m), blue_inv hr _]
      cases m with
      | zero => exact blue_free (p := p) hf (r (t.x a)) (by rw [t.step, e']; rfl)
      | succ m =>
        exact ih m (by omega) (a+1) (a+m.succ) (by omega) (by rw [e', hr _])

def block (d : ℕ) := (range d).image t.x ∪ (range d).image (fun i => r (t.x i))

omit [Fintype X] in
lemma mem_block (d : ℕ) (z : X) :
    z ∈ t.block d ↔ ∃ i < d, t.x i = z ∨ r (t.x i) = z := by
  simp only [block, mem_union, mem_image, mem_range]
  grind

omit [Fintype X] in
lemma block_card_le (d : ℕ) : (t.block d).card ≤ 2*d := by
  apply le_trans (card_union_le _ _)
  have a : ((range d).image t.x).card ≤ d := by simpa using
    (card_image_le (s := range d) (f := t.x))
  have b : ((range d).image (fun i => r (t.x i))).card ≤ d := by simpa using
    (card_image_le (s := range d) (f := fun i => r (t.x i)))
  omega

omit [Fintype X] in
lemma red_closed (hr : Function.Involutive r) (d : ℕ) :
    ∀ z ∈ t.block d, r z ∈ t.block d := by
  intro z hz
  obtain ⟨i,hi,h|h⟩ := (t.mem_block d z).mp hz
  · exact (t.mem_block _ _).mpr ⟨i,hi,Or.inr (by rw [h])⟩
  · exact (t.mem_block _ _).mpr ⟨i,hi,Or.inl (by rw [← h, hr _])⟩

omit [Fintype X] in
lemma closed {q : Perm X} (hr : Function.Involutive r) {d : ℕ} (hd : 0 < d)
    (h : ∀ i < d, blue r q (r (t.x i)) = t.x (if i+1 = d then 0 else i+1)) :
    ∀ z ∈ t.block d, blue r q z ∈ t.block d := by
  intro z hz
  obtain ⟨i,hi,e|e⟩ := (t.mem_block d z).mp hz
  · obtain ⟨j,hj,he⟩ : ∃ j < d, (if j+1 = d then 0 else j+1) = i := by
      by_cases h0 : i = 0
      · exact ⟨d-1, by omega, by split <;> omega⟩
      · exact ⟨i-1, by omega, by split <;> omega⟩
    refine (t.mem_block _ _).mpr ⟨j,hj,Or.inr ?_⟩
    rw [← e, ← he, ← h j hj, blue_inv hr _]
  · rw [← e, h i hi]
    exact (t.mem_block _ _).mpr ⟨_, by split <;> omega, Or.inl rfl⟩

end Trail

namespace Trail
variable (t : Trail r p) {d : ℕ}

def Fresh (d : ℕ) : Prop :=
  ∀ i < 2*d, ∀ j < 2*d, t.x i = t.x j → i = j

omit [DecidableEq X] [Fintype X] in
lemma fresh_of_no_return (nr : ∀ j, 0 < j → j < 2*d → t.x j ≠ t.x 0) :
    t.Fresh d := by
  intro i
  induction i with
  | zero =>
    intro hi j hj e
    by_contra h
    exact nr j (by omega) hj e.symm
  | succ i ih =>
    intro hi j hj e
    cases j with
    | zero => exact (nr _ (by omega) hi e).elim
    | succ j =>
      rw [← t.step i, ← t.step j] at e
      exact congrArg Nat.succ (ih (by omega) _ (by omega)
        (r.injective ((blue r p).injective e)))

lemma exists_fresh (hr : Function.Involutive r) (hc : Fintype.card X = 8*d)
    (bad : ¬ Small r p) : ∃ s : Trail r p, s.Fresh d := by
  unfold Small at bad
  push Not at bad
  obtain ⟨x,hx⟩ := bad
  let s : Trail r p := ⟨fun i => (fun z => blue r p (r z))^[i] x,
    fun i => (Function.iterate_succ_apply' (fun z => blue r p (r z)) i x).symm⟩
  refine ⟨s, s.fresh_of_no_return ?_⟩
  intro j hj hj' e
  have h0 : x ∈ s.block j := (s.mem_block _ _).mpr ⟨0,hj,Or.inl rfl⟩
  have sz : 10 * (s.block j).card ≤ 9 * Fintype.card X := by
    have := s.block_card_le j
    omega
  have cl : ∀ z ∈ s.block j, blue r p z ∈ s.block j := by
    apply s.closed hr hj
    intro i hi
    rw [s.step]
    split
    · rename_i hij
      rwa [hij]
    · rfl
  obtain ⟨z,hz,hn⟩ := hx _ h0 sz (s.red_closed hr j)
  exact hn (cl z hz)

def cut (d i : ℕ) : Perm X := swap (t.x i) (t.x (d+i)) * p

-- 切口把前 d 条红边封成一个分量。该集合至少有 d 个、至多有 2d 个顶点，
-- 因而它和补集的大小都不超过 8d 个顶点的 90%。
lemma cut_small (hr : Function.Involutive r) (hf : ∀ z, r z ≠ z)
    (hc : Fintype.card X = 8*d) (hd : 0 < d) (fr : t.Fresh d) :
    Small r (t.cut d 0) := by
  have hcl : ∀ z ∈ t.block d, blue r (t.cut d 0) z ∈ t.block d := by
    apply t.closed hr hd
    intro i hi
    have hq : blue r (t.cut d 0) =
        swap (t.x 0) (t.x d) * blue r p * swap (t.x 0) (t.x d) := by
      simp [cut, blue, mul_assoc]
    rw [hq, Perm.mul_apply, Perm.mul_apply,
      swap_apply_of_ne_of_ne (t.across hr hf i 0) (t.across hr hf i d), t.step]
    split
    · rename_i he
      rw [he, swap_apply_right]
    · rename_i he
      exact swap_apply_of_ne_of_ne
        (fun h => by have := fr (i+1) (by omega) 0 (by omega) h; omega)
        (fun h => he (fr (i+1) (by omega) d (by omega) h))
  have lo : d ≤ (t.block d).card := by
    have hi : Set.InjOn t.x (↑(range d) : Set ℕ) := by
      intro i hi j hj he
      simp only [mem_coe, mem_range] at hi hj
      exact fr i (by omega) j (by omega) he
    calc
      d = ((range d).image t.x).card := by rw [card_image_of_injOn hi, card_range]
      _ ≤ _ := card_le_card subset_union_left
  have compl_closed (f : Perm X) (h : Function.Involutive f)
      (cl : ∀ z ∈ t.block d, f z ∈ t.block d) :
      ∀ z ∈ (t.block d)ᶜ, f z ∈ (t.block d)ᶜ := by
    intro z hz
    apply mem_compl.mpr
    intro hz'
    exact mem_compl.mp hz (by simpa only [h z] using cl _ hz')
  intro z
  by_cases hz : z ∈ t.block d
  · refine ⟨_, hz, ?_, t.red_closed hr d, hcl⟩
    have := t.block_card_le d
    omega
  · refine ⟨_, mem_compl.mpr hz, ?_, compl_closed r hr (t.red_closed hr d),
      compl_closed _ (blue_inv hr) hcl⟩
    rw [card_compl]
    omega

end Trail

-- 在同一种匹配中交换两条边的两个端点，给出该匹配的自同构。
omit [Fintype X] in
lemma pair_swap {s : Perm X} (hs : Function.Involutive s)
    (a b : X) (haa : s a ≠ a) (hab : s a ≠ b) (hba : s b ≠ a) (hbb : s b ≠ b) :
    swap a b * swap (s a) (s b) ∈ H s := by
  apply central.mpr
  rw [← mul_assoc, mul_swap_eq_swap_mul s a b, mul_assoc,
    mul_swap_eq_swap_mul s (s a) (s b), hs a, hs b, ← mul_assoc,
    mul_swap_eq_swap_mul (swap (s a) (s b)) a b,
    swap_apply_of_ne_of_ne haa.symm hba.symm, swap_apply_of_ne_of_ne hab.symm hbb.symm]

namespace Trail
variable (t : Trail r p) {d : ℕ}

def Hit {k : ℕ} (b : Fin k ↪ X) (d i : ℕ) (u : H r) : Prop :=
  ∃ j, b j = u.val (t.x i) ∨ b j = u.val (t.x (d+i))

omit [Fintype X] in
lemma slide (hr : Function.Involutive r) (hf : ∀ z, r z ≠ z)
    (fr : t.Fresh d) (i : ℕ) (hi : i < d) :
    ∃ u v : H r, u.val * t.cut d i * v.val = t.cut d (i+1) ∧
      ∀ j ≤ i, (u.val (t.x j) = t.x j ∧ u.val (t.x (d+j)) = t.x (d+j)) ∨
        (u.val (t.x j) = t.x (d+j) ∧ u.val (t.x (d+j)) = t.x j) := by
  let a := t.x i
  let b := t.x (d+i)
  let c := swap (r a) (r b)
  let e := swap (blue r p (r a)) (blue r p (r b))
  have hu : swap a b * c ∈ H r := pair_swap hr a b (hf _) (t.across hr hf _ _)
    (t.across hr hf _ _) (hf _)
  have hw : c * e ∈ H (blue r p) := by
    apply pair_swap (blue_inv hr) (r a) (r b) (blue_free hf _) _ _ (blue_free hf _)
    · unfold a b
      rw [t.step]
      exact (t.across hr hf _ _).symm
    · unfold a b
      rw [t.step]
      exact (t.across hr hf _ _).symm
  have hv : p⁻¹ * (c * e) * p ∈ H r := by
    have h := central.mp hw
    unfold blue at h
    apply central.mpr
    calc
      _ = p⁻¹ * (p * r * p⁻¹ * (c * e)) * p := by group
      _ = _ := by rw [h]; group
  refine ⟨⟨_,hu⟩, ⟨_,hv⟩, ?_, ?_⟩
  · change swap a b * c * (swap a b * p) * (p⁻¹ * (c * e) * p) = _
    have comm : c * swap a b = swap a b * c := by
      rw [mul_swap_eq_swap_mul]
      unfold c a b
      rw [swap_apply_of_ne_of_ne (t.across hr hf _ _).symm (t.across hr hf _ _).symm,
        swap_apply_of_ne_of_ne (t.across hr hf _ _).symm (t.across hr hf _ _).symm]
    rw [mul_assoc (swap a b) c, ← mul_assoc c, comm]
    have ec : e * p = t.cut d (i+1) := by
      unfold e a b cut
      rw [t.step, t.step, Nat.add_assoc]
    rw [← ec]
    simp [mul_assoc, c]
  · intro j hj
    change ((swap a b * c) (t.x j) = _ ∧ (swap a b * c) (t.x (d+j)) = _) ∨
      ((swap a b * c) (t.x j) = _ ∧ (swap a b * c) (t.x (d+j)) = _)
    have fixc (l : ℕ) : c (t.x l) = t.x l :=
      swap_apply_of_ne_of_ne (t.across hr hf _ _).symm (t.across hr hf _ _).symm
    simp only [Perm.mul_apply, fixc]
    rcases hj.eq_or_lt with h|h
    · subst j
      right
      exact ⟨swap_apply_left .., swap_apply_right ..⟩
    · left
      unfold a b
      constructor <;> apply swap_apply_of_ne_of_ne <;> intro he <;>
        have := fr _ (by omega) _ (by omega) he <;> omega

end Trail

variable {k d : ℕ}

def score (a b : Fin k ↪ X) (q : Perm X) : ℕ :=
  if ∀ j, q (a j) = b j then 1 else 0

def tally (a b : Fin k ↪ X) (P : H r → Prop) (q : Perm X) : ℕ :=
  ∑ u : H r, ∑ v : H r, if P u then score a b (u.val * q * v.val) else 0

lemma partition_tally (a b : Fin k ↪ X) (P Q : H r → Prop) (q : Perm X) :
    tally a b P q = tally a b (fun u => P u ∧ Q u) q +
      tally a b (fun u => P u ∧ ¬Q u) q := by
  unfold tally
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : Q u <;> simp [h]

lemma reindex_tally (a b : Fin k ↪ X) (P : H r → Prop) (q : Perm X) (s w : H r)
    (hp : ∀ u, P (u*s) ↔ P u) :
    tally a b P (s.val * q * w.val) = tally a b P q := by
  unfold tally
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight s)]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft w)]
  refine sum_congr rfl fun v _ => ?_
  change _ = if P (u*s) then score a b ((u.val*s.val) * q * (w.val*v.val)) else 0
  simp only [hp, mul_assoc]

namespace Trail
variable (t : Trail r p)

lemma miss (a b : Fin k ↪ X) (P : H r → Prop) (d i : ℕ) :
    tally a b (fun u => P u ∧ ¬t.Hit b d i u) (t.cut d i) =
    tally a b (fun u => P u ∧ ¬t.Hit b d i u) p := by
  unfold tally
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split
  · rename_i h
    have fix (j : Fin k) :
        swap (t.x i) (t.x (d+i)) (u.val.symm (b j)) = u.val.symm (b j) := by
      apply swap_apply_of_ne_of_ne
      · exact fun e => h.2 ⟨j,Or.inl (u.val.symm_apply_eq.mp e)⟩
      · exact fun e => h.2 ⟨j,Or.inr (u.val.symm_apply_eq.mp e)⟩
    have he (j : Fin k) :
        (u.val * t.cut d i * v.val) (a j) = b j ↔ (u.val * p * v.val) (a j) = b j := by
      simp only [cut, Perm.mul_apply, ← u.val.eq_symm_apply, swap_apply_eq_iff, fix]
    simp only [score, he]
  · rfl

def prior (b : Fin k ↪ X) (d i : ℕ) (u : H r) : Prop :=
  ∀ j < i, t.Hit b d j u

omit [DecidableEq X] [Fintype X] in
lemma exhausted (fr : t.Fresh d) (hk : k < d) (b : Fin k ↪ X) (u : H r) :
    ¬ t.prior b d d u := by
  intro h
  have hn (j : Fin d) := h j.val j.isLt
  unfold Hit at hn
  choose f hf using hn
  have inj : Function.Injective f := by
    intro i j e
    have hi := hf i
    rw [e] at hi
    have hj := hf j
    have eq {m n : ℕ} (hm : m < 2*d) (hn : n < 2*d) (h1 : b (f j) = u.val (t.x m))
        (h2 : b (f j) = u.val (t.x n)) : m = n :=
      fr m hm n hn (u.val.injective (h1.symm.trans h2))
    apply Fin.ext
    rcases hi with h1|h1 <;> rcases hj with h2|h2 <;>
      have := eq (by omega) (by omega) h1 h2 <;> omega
  have := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at this
  omega

-- 只在前 i 个位置都被命中的样本上比较计数。若第 i 个位置未被命中，
-- 交换不影响元组。若命中，就移动切口并对两侧自同构重新编号。
lemma tally_eq (hr : Function.Involutive r) (hf : ∀ z, r z ≠ z) (fr : t.Fresh d)
    (hk : k < d) (a b : Fin k ↪ X) (i : ℕ) (hi : i ≤ d) :
    tally a b (t.prior b d i) (t.cut d i) = tally a b (t.prior b d i) p := by
  induction hi using Nat.decreasingInduction with
  | self =>
    simp [tally, t.exhausted fr hk b]
  | of_succ i hi ih =>
    obtain ⟨s,w,hs,ha⟩ := t.slide hr hf fr i hi
    have hp (u : H r) : t.prior b d (i+1) (u*s) ↔ t.prior b d (i+1) u := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      unfold Hit
      change (∃ l, b l = u.val (s.val (t.x j)) ∨ b l = u.val (s.val (t.x (d+j)))) ↔ _
      rcases ha j (by omega) with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2]
      · simp only [h1,h2, or_comm]
    have step : (fun u => t.prior b d i u ∧ t.Hit b d i u) = t.prior b d (i+1) := by
      funext u
      apply propext
      constructor
      · rintro ⟨h1,h2⟩ j hj
        rcases (show j ≤ i by omega).eq_or_lt with h|h
        · rwa [h]
        · exact h1 j h
      · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
    rw [partition_tally a b (t.prior b d i) (t.Hit b d i) (t.cut d i),
        partition_tally a b (t.prior b d i) (t.Hit b d i) p, step, t.miss]
    rw [← reindex_tally a b _ (t.cut d i) s w hp, hs, ih]

end Trail

-- 对每个均匀抽到的 p 选择一次切割。选择与随后测试的元组无关。
lemma modify (r : Perm X) (hr : Function.Involutive r) (hf : ∀ z, r z ≠ z)
    (hc : Fintype.card X = 8*d) (hd : 0 < d) (p : Perm X) :
    ∃ q : Perm X, Small r q ∧ ∀ k < d, ∀ a b : Fin k ↪ X,
      tally a b (fun _ : H r => True) q = tally a b (fun _ : H r => True) p := by
  by_cases ok : Small r p
  · exact ⟨p, ok, fun _ _ _ _ => rfl⟩
  obtain ⟨s,fr⟩ := Trail.exists_fresh hr hc ok
  refine ⟨_, s.cut_small hr hf hc hd fr, ?_⟩
  intro k hk a b
  have he : s.prior b d 0 = fun _ => True := by
    funext u
    simp [Trail.prior]
  rw [← he]
  exact s.tally_eq hr hf fr hk a b 0 (Nat.zero_le _)

abbrev Space (r : Perm X) := Perm X × H r × H r

def draw (r : Perm X) (f : Perm X → Perm X) (ω : Space r) : Perm X :=
  ω.2.1.val * f ω.1 * ω.2.2.val

lemma expand_sum (r : Perm X) (f : Perm X → Perm X) (a b : Fin k ↪ X) :
    (∑ ω : Space r, score a b (draw r f ω)) =
      ∑ p : Perm X, tally a b (fun _ : H r => True) (f p) := by
  simp only [Space, Fintype.sum_prod_type, draw, tally, if_true]

lemma uniform_perm (a b c : Fin k ↪ X) :
    (∑ p : Perm X, score a b p) = ∑ p : Perm X, score a c p := by
  obtain ⟨σ,hs⟩ := Perm.exists_extending_pair b c b.injective c.injective
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  apply sum_congr rfl
  intro p _
  have he (i : Fin k) : (σ * p) (a i) = c i ↔ p (a i) = b i := by
    rw [Perm.mul_apply, ← hs i, σ.injective.eq_iff]
  change _ = score a c (σ * p)
  simp only [score, he]

lemma uniform_space (r : Perm X) (a b c : Fin k ↪ X) :
    (∑ p : Perm X, tally a b (fun _ : H r => True) p) =
    ∑ p : Perm X, tally a c (fun _ : H r => True) p := by
  simp only [tally, if_true]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  let e := (Equiv.mulLeft u.val).trans (Equiv.mulRight v.val)
  exact (Equiv.sum_comp e (score a b)).trans
    ((uniform_perm a b c).trans (Equiv.sum_comp e (score a c)).symm)

lemma count_uniform {Ω : Type} [Fintype Ω] (π : Ω → Perm X) (a b : Fin k ↪ X)
    [dec : DecidablePred (fun ω => ∀ j, π ω (a j) = b j)]
    (hu : ∀ c : Fin k ↪ X, (∑ ω, score a c (π ω)) = ∑ ω, score a b (π ω)) :
    Fintype.card Ω = (Fintype.card X).descFactorial k *
      (univ.filter (fun ω => ∀ j, π ω (a j) = b j)).card := by
  have one (ω : Ω) : (∑ c : Fin k ↪ X, score a c (π ω)) = 1 := by
    let y := a.trans (π ω).toEmbedding
    have he (c : Fin k ↪ X) : (∀ j, π ω (a j) = c j) ↔ y = c :=
      ⟨fun h => Function.Embedding.ext h, fun h => by subst c; intro j; rfl⟩
    simp only [score, he]
    simp
  calc
    Fintype.card Ω = ∑ ω : Ω, ∑ c : Fin k ↪ X, score a c (π ω) := by simp [one]
    _ = ∑ _c : Fin k ↪ X, ∑ ω : Ω, score a b (π ω) := by
      rw [sum_comm]
      exact sum_congr rfl (fun c _ => hu c)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        smul_eq_mul]
      have hb := sum_boole (R := ℕ) (fun ω => ∀ j, π ω (a j) = b j) (univ : Finset Ω)
      rw [Nat.cast_id] at hb
      rw [← hb]
      apply congrArg (fun n : ℕ => (Fintype.card X).descFactorial k * n)
      refine sum_congr rfl fun ω _ => ?_
      by_cases h : ∀ j, π ω (a j) = b j <;> simp [score, h]

end CutMatching

open CutMatching in
theorem OMA.solution : type_of% @OMA.S_mo_286057_c2.main := by
  intro K N
  let d := N + K + 1
  let X := Fin (4*d) × Bool
  let flip : X → X := fun x => (x.1, !x.2)
  have hflip : Function.Involutive flip := by
    intro x
    simp [flip]
  let r : Perm X := ⟨flip, flip, hflip, hflip⟩
  have hr : Function.Involutive r := hflip
  have hf : ∀ x, r x ≠ x := by
    rintro ⟨x,b⟩
    change (x, !b) ≠ (x,b)
    cases b <;> simp
  have hc : Fintype.card X = 8*d := by
    simp [X, Fintype.card_prod]
    omega
  have hd : 0 < d := by omega
  let G : SimpleGraph X := {
    Adj := fun x y => r x = y
    symm := ⟨fun x y e => by rw [← e, hr x]⟩
    loopless := ⟨hf⟩ }
  choose f hsmall hcount using CutMatching.modify r hr hf hc hd
  refine ⟨X, Space r, inferInstance, inferInstance, G, draw r f,
    by omega, Fintype.card_pos, ?_, ?_, ?_⟩
  · intro x
    exact ⟨r x, rfl, fun y h => Eq.symm h⟩
  · intro k hk a b
    refine @count_uniform X _ _ k (Space r) _ (draw r f) a b ?_ ?_
    intro c
    rw [expand_sum, expand_sum]
    have aux (z : Fin k ↪ X) :
        (∑ p, tally a z (fun _ : H r => True) (f p)) =
          ∑ p, tally a z (fun _ : H r => True) p :=
      sum_congr rfl fun p _ => hcount p k (by omega) a z
    rw [aux, aux]
    exact uniform_space r a c b
  · intro ω S hs
    exact component_bound G (fun _ _ => Iff.rfl)
      (small_relabel (hsmall ω.1) ω.2.1 ω.2.2) S hs
