import OMAStatements.S_mo_455774_c2

open scoped Classical Pointwise ENNReal commutatorElement
open Finset OMA.S_mo_455774_c2

namespace Growth455774
variable {G : Type} [Group G] {S : Finset G}

private lemma inv_dir {a : G} (ha : a ∈ directions S) : a⁻¹ ∈ directions S := by
  obtain ⟨hn, h⟩ := mem_erase.mp ha
  refine mem_erase.mpr ⟨by simpa using hn, mem_union.mpr ?_⟩
  rcases mem_union.mp h with h | h
  · exact Or.inr (mem_inv.mpr ⟨a, h, rfl⟩)
  · obtain ⟨b, hb, rfl⟩ := mem_inv.mp h
    exact Or.inl (by simpa)

/- 至多两个方向时，任意两个方向的乘积都在同一个循环子群中。
   这个子群的指数至多为二。 -/
private lemma degree (hn : ¬ Group.IsVirtuallyNilpotent G)
    (hs : Subgroup.closure (S : Set G) = ⊤) : 3 ≤ (directions S).card := by
  by_contra! h
  obtain ⟨a,b,hab⟩ : ∃ a b : G, ∀ x ∈ directions S, x = a ∨ x = b := by
    rcases (show (directions S).card = 0 ∨ (directions S).card = 1 ∨
        (directions S).card = 2 by omega) with h0|h1|h2
    · exact ⟨1,1,by simp [card_eq_zero.mp h0]⟩
    · obtain ⟨a,ha⟩ := card_eq_one.mp h1
      exact ⟨a,a,by simp [ha]⟩
    · obtain ⟨a,b,_,he⟩ := card_eq_two.mp h2
      exact ⟨a,b,by simp [he]⟩
  let H := Subgroup.zpowers (a⁻¹ * b)
  have hd (x : G) (hx : x ∈ directions S) : a⁻¹ * x ∈ H := by
    rcases hab x hx with rfl|rfl
    · simp
    · exact Subgroup.mem_zpowers _
  have step (x y : G) (hx : x = 1 ∨ x ∈ directions S)
      (hy : y ∈ H ∨ a⁻¹ * y ∈ H) : x * y ∈ H ∨ a⁻¹ * (x * y) ∈ H := by
    rcases hx with rfl|hx
    · simpa using hy
    rcases hy with hy|hy
    · exact Or.inr (by simpa [mul_assoc] using H.mul_mem (hd x hx) hy)
    · exact Or.inl (by simpa [mul_assoc] using H.mul_mem (H.inv_mem (hd _ (inv_dir hx))) hy)
  have gen (x : G) (hx : x ∈ (S : Set G)) : x = 1 ∨ x ∈ directions S :=
    or_iff_not_imp_left.mpr fun e => mem_erase.mpr ⟨e, mem_union_left _ hx⟩
  have cover (z : G) : z ∈ H ∨ a⁻¹ * z ∈ H := by
    have hz : z ∈ Subgroup.closure (S : Set G) := hs.symm ▸ Subgroup.mem_top z
    induction hz using Subgroup.closure_induction_left with
    | one => exact Or.inl H.one_mem
    | mul_left x hx y _ ih => exact step x y (gen x hx) ih
    | inv_mul_cancel x hx y _ ih =>
      exact step x⁻¹ y ((gen x hx).imp (fun e => by rw [e, inv_one]) inv_dir) ih
  apply hn
  refine ⟨H, ?_, Subgroup.finiteIndex_iff_finite_quotient.mpr ?_⟩
  · let _ : CommGroup H := IsCyclic.commGroup
    infer_instance
  · refine Finite.of_surjective (fun i : Bool => (↑(if i then a else (1 : G)) : G ⧸ H)) ?_
    intro q
    obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective q
    rcases cover z with h|h
    · exact ⟨false, QuotientGroup.eq.mpr (by simpa using h)⟩
    · exact ⟨true, QuotientGroup.eq.mpr h⟩

private lemma avoid (h : 3 ≤ (directions S).card) (a b : G) :
    ∃ x ∈ directions S, x ≠ a ∧ x ≠ b := by
  obtain ⟨x,hx,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset G).card < (directions S).card from
      lt_of_le_of_lt card_le_two h)
  exact ⟨x,hx,by simpa using hne⟩

/-- 从单位元出发，第一步禁走 t，以后不立即折返。
记录终点和到达后禁止的方向，以便继续拼接。 -/
private noncomputable def walks (S : Finset G) : ℕ → G → Finset (G × G)
  | 0, t => {(1,t)}
  | n+1, t => ((directions S).erase t).biUnion fun a =>
      (walks S n a⁻¹).image fun p => (a * p.1, p.2)

private lemma walk_step {n : ℕ} {a t x b : G} (ha : a ∈ directions S) (hne : a ≠ t)
    (hx : (x,b) ∈ walks S n a⁻¹) : (a*x,b) ∈ walks S (n+1) t := by
  rw [walks]
  exact mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨hne,ha⟩, mem_image.mpr ⟨(x,b),hx,rfl⟩⟩

private lemma walk_join {n m : ℕ} {x y a b c : G} (hx : (x,b) ∈ walks S n a)
    (hy : (y,c) ∈ walks S m b) : (x*y,c) ∈ walks S (n+m) a := by
  induction n generalizing a x with
  | zero =>
    simp [walks] at hx
    simp [hx.1, ← hx.2, hy]
  | succ n ih =>
    rw [walks] at hx
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
    obtain ⟨⟨w,d⟩,hw,he⟩ := mem_image.mp hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rw [Nat.succ_add, mul_assoc]
    exact walk_step (mem_erase.mp hz).2 (mem_erase.mp hz).1 (ih hw)

private lemma walk_card {n : ℕ} {t : G} (ht : t ∈ directions S) :
    (walks S n t).card ≤ ((directions S).card - 1)^n := by
  induction n generalizing t with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks, pow_succ', ← card_erase_of_mem ht]
    apply card_biUnion_le_card_mul
    intro a ha
    exact card_image_le.trans (by rw [card_erase_of_mem ht]; exact ih (inv_dir (mem_erase.mp ha).2))

/-- 正反两个方向都可拼接的约化词。a 是首字母，b 是末字母的逆。 -/
private def Segment (S : Finset G) (n : ℕ) (a b x : G) : Prop :=
  (∀ t, a ≠ t → (x,b) ∈ walks S n t) ∧
  (∀ t, b ≠ t → (x⁻¹,a) ∈ walks S n t)

private lemma letter {a : G} (ha : a ∈ directions S) : Segment S 1 a a⁻¹ a := by
  constructor
  · intro t ht
    simpa using walk_step ha ht (n := 0) (x := 1) (b := a⁻¹) (by simp [walks])
  · intro t ht
    simpa using walk_step (inv_dir ha) ht (n := 0) (x := 1) (b := a) (by simp [walks])

private lemma Segment.rev {n : ℕ} {a b x : G} (h : Segment S n a b x) :
    Segment S n b a x⁻¹ := ⟨h.2, by simpa using h.1⟩

private lemma Segment.join {n m : ℕ} {a b c d x y : G} (h : Segment S n a b x)
    (h' : Segment S m c d y) (hne : b ≠ c) : Segment S (n+m) a d (x*y) := by
  constructor
  · exact fun t ht => walk_join (h.1 t ht) (h'.1 _ hne.symm)
  · intro t ht
    rw [mul_inv_rev, Nat.add_comm]
    exact walk_join (h'.2 t ht) (h.2 _ hne)

/-- 递归选取连接处的字母，使交换子在三个拼接处都不发生抵消。 -/
private lemma derived_segment (hd : 3 ≤ (directions S).card) (i : ℕ)
    {a b : G} (ha : a ∈ directions S) (hb : b ∈ directions S) :
    ∃ x ∈ derivedSeries G i, Segment S (3 * 4^i) a b x := by
  induction i generalizing a b with
  | zero =>
    obtain ⟨c,hc,hca,hcb⟩ := avoid hd a⁻¹ b
    have w := ((letter ha).join (letter hc) hca.symm).join (letter hb).rev
      (show c⁻¹ ≠ b⁻¹ from fun e => hcb (inv_injective e))
    exact ⟨_,by simp, w⟩
  | succ i ih =>
    obtain ⟨p,hp,hpb,_⟩ := avoid hd b b
    obtain ⟨r,hr,hrp,hra⟩ := avoid hd p a
    obtain ⟨x,hx,u⟩ := ih ha hp
    obtain ⟨y,hy,v⟩ := ih hb hr
    refine ⟨⁅x,y⁆, Subgroup.commutator_mem_commutator hx hy, ?_⟩
    rw [commutatorElement_def, show 3 * 4 ^ (i+1) =
        3 * 4^i + 3 * 4^i + 3 * 4^i + 3 * 4^i by ring]
    exact (((u.join v hpb).join u.rev hrp).join v.rev hra.symm)

/-- 选取两条首尾方向分别为 a、b 的词。交换次序后终点不变，末步却不同，
所以忘掉末步的投影严格缩小基数。 -/
private lemma collision (hd : 3 ≤ (directions S).card) {i : ℕ}
    (h : derivedSeries G (i+1) = ⊥) {t : G} (ht : t ∈ directions S) :
    ((walks S (6 * 4^i) t).image Prod.fst).card ≤
      ((directions S).card - 1) ^ (6 * 4^i) - 1 := by
  obtain ⟨a,ha,hat,_⟩ := avoid hd t t
  obtain ⟨b,hb,hbt,hba⟩ := avoid hd t a
  obtain ⟨x,hx,u⟩ := derived_segment hd i ha ha
  obtain ⟨y,hy,v⟩ := derived_segment hd i hb hb
  have hxy : x*y = y*x := by
    have z : ⁅x,y⁆ ∈ derivedSeries G (i+1) := Subgroup.commutator_mem_commutator hx hy
    rw [h, Subgroup.mem_bot] at z
    exact commutatorElement_eq_one_iff_mul_comm.mp z
  have lt : ((walks S (6 * 4^i) t).image Prod.fst).card < (walks S (6 * 4^i) t).card := by
    apply lt_of_le_of_ne card_image_le
    intro e
    rw [show 6 * 4^i = 3 * 4^i + 3 * 4^i by ring] at e
    have he := card_image_iff.mp e ((u.join v hba.symm).1 t hat) ((v.join u hba).1 t hbt) hxy
    exact hba (congrArg Prod.snd he)
  have := lt.trans_le (walk_card ht)
  omega

private lemma ball_add (S : Finset G) (n k : ℕ) : ball S (n+k) = ball S n * ball S k :=
  pow_add _ _ _

private lemma ball_right (S : Finset G) (n : ℕ) :
    ball S (n+1) = ball S n * insert 1 (directions S) := pow_succ _ _

private lemma ball_mono (S : Finset G) : Monotone (ball S) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [ball_right]
  exact mem_mul.mpr ⟨x,hx,1,mem_insert_self ..,mul_one x⟩

/-- 若一条路径把距原点 n+1 的点推进到距离 n+k+1，它不能折返。 -/
private lemma extend_walk {n k : ℕ} {x t y : G}
    (hx : x ∈ ball S (n+1)) (ht : x*t ∈ ball S n) (hy : y ∈ ball S k)
    (hout : x*y ∉ ball S (n+k)) : ∃ b, (y,b) ∈ walks S k t := by
  induction k generalizing n x t y with
  | zero =>
    simp [ball] at hy
    exact ⟨t,by simp [walks,hy]⟩
  | succ k ih =>
    rw [show ball S (k+1) = insert 1 (directions S) * ball S k from pow_succ' _ _] at hy
    obtain ⟨a,ha,y,hy',rfl⟩ := mem_mul.mp hy
    rw [← mul_assoc, show n + (k+1) = n+1+k by omega] at hout
    have hxa : x*a ∉ ball S (n+1) := by
      intro h
      exact hout (by rw [ball_add]; exact mul_mem_mul h hy')
    have hne : a ≠ t := fun e => hxa (e.symm ▸ ball_mono S (Nat.le_succ n) ht)
    have had : a ∈ directions S := (mem_insert.mp ha).resolve_left fun e =>
      hxa (by rw [e,mul_one]; exact hx)
    obtain ⟨b,hb⟩ := ih (show x*a ∈ ball S (n+1+1) by
      rw [ball_right]; exact mul_mem_mul hx ha)
      (show x*a*a⁻¹ ∈ ball S (n+1) by simpa) hy' hout
    exact ⟨b,walk_step had hne hb⟩

private noncomputable def sphere (S : Finset G) (n : ℕ) :=
  ball S (n+1) \ ball S n

private lemma predecessor {n : ℕ} {x : G} (hx : x ∈ sphere S n) :
    ∃ t ∈ directions S, x*t ∈ ball S n := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  rw [ball_right] at h1
  obtain ⟨z,hz,a,ha,rfl⟩ := mem_mul.mp h1
  rcases mem_insert.mp ha with rfl|ha
  · exact (h2 (by simpa)).elim
  · exact ⟨a⁻¹, inv_dir ha, by simpa⟩


private lemma sphere_bound {L Q : ℕ}
    (hc : ∀ t ∈ directions S, ((walks S L t).image Prod.fst).card ≤ Q) (n : ℕ) :
    (sphere S (n+L)).card ≤ (sphere S n).card * Q := by
  choose! t ht hp using fun x (hx : x ∈ sphere S n) => predecessor hx
  let f := fun x : G => ((walks S L (t x)).image Prod.fst).image (x * ·)
  have sub : sphere S (n+L) ⊆ (sphere S n).biUnion f := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    rw [show n+L+1 = n+1+L by omega, ball_add] at h1
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp h1
    have hx' : x ∈ sphere S n := mem_sdiff.mpr ⟨hx, fun e =>
      h2 (by rw [ball_add]; exact mul_mem_mul e hy)⟩
    obtain ⟨b,hb⟩ := extend_walk hx (hp x hx') hy h2
    exact mem_biUnion.mpr ⟨x,hx',mem_image.mpr ⟨y,mem_image.mpr ⟨(y,b),hb,rfl⟩,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun x hx =>
    card_image_le.trans (hc _ (ht x hx)))

private lemma sphere_add (S : Finset G) (n : ℕ) :
    (sphere S n).card + (ball S n).card = (ball S (n+1)).card :=
  card_sdiff_add_card_eq_card (ball_mono S (Nat.le_succ n))

private lemma ball_bound {L Q : ℕ}
    (hc : ∀ t ∈ directions S, ((walks S L t).image Prod.fst).card ≤ Q) (n : ℕ) :
    (ball S (n+L)).card ≤ (ball S L).card + (ball S n).card * Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, ← sphere_add, ← sphere_add S n, Nat.add_mul]
    have := sphere_bound hc n
    omega

private lemma blocks {L Q : ℕ} (hQ : 2 ≤ Q)
    (hc : ∀ t ∈ directions S, ((walks S L t).image Prod.fst).card ≤ Q) (k : ℕ) :
    (ball S (L*k)).card + (ball S L).card ≤ ((ball S 0).card + (ball S L).card) * Q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ, ← Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right Q ih)
    rw [Nat.add_mul]
    have hb := ball_bound hc (L*k)
    have he := Nat.mul_le_mul_left (ball S L).card hQ
    omega

/-- 共轭类计数单调，故在 L 的倍数上测得的对数增长率恰为原来的 L 倍。 -/
private lemma rate_bound {L Q : ℕ} (hL : L ≠ 0) (hQ : 2 ≤ Q)
    (hc : ∀ t ∈ directions S, ((walks S L t).image Prod.fst).card ≤ Q) :
    (L : EReal) * conjugacyRate S ≤ ENNReal.log (Q : ℝ≥0∞) := by
  let u : ℕ → ℝ≥0∞ := fun n => (((ball S n).image ConjClasses.mk).card : ℝ≥0∞)
  have hu : Monotone u := by
    intro n m h
    exact Nat.cast_le.mpr (card_le_card (image_subset_image (ball_mono S h)))
  change (L : EReal) * ExpGrowth.expGrowthSup u ≤ _
  rw [← hu.expGrowthSup_comp_mul hL, ← ExpGrowth.expGrowthSup_pow]
  refine ExpGrowth.expGrowthSup_le_of_eventually_le
    (b := (((ball S 0).card + (ball S L).card : ℕ) : ℝ≥0∞)) (by simp)
    (Filter.Eventually.of_forall fun k => ?_)
  dsimp [u]
  exact_mod_cast (show ((ball S (L*k)).image ConjClasses.mk).card ≤
    ((ball S 0).card + (ball S L).card) * Q^k from
    card_image_le.trans ((Nat.le_add_right _ _).trans (blocks hQ hc k)))

end Growth455774

open Growth455774

theorem OMA.solution : type_of% @OMA.S_mo_455774_c2.main := by
  intro G _ S h hn hs
  let i := derivedLength G h - 1
  let L := 6 * 4 ^ i
  let q := (directions S).card - 1
  have hd := degree hn hs
  have hq : 2 ≤ q := by unfold q; omega
  have hL : 2 ≤ L := by
    have : 0 < 4 ^ i := by positivity
    unfold L
    omega
  have hpow : 4 ≤ q^L := by
    calc
      4 = 2^2 := rfl
      _ ≤ q^2 := Nat.pow_le_pow_left hq _
      _ ≤ q^L := Nat.pow_le_pow_right (by omega) hL
  have hlast : derivedSeries G (i+1) = ⊥ := by
    have he : derivedSeries G (derivedLength G h) = ⊥ := Nat.find_spec h.1.solvable
    exact le_bot_iff.mp ((derivedSeries_antitone G
      (show derivedLength G h ≤ i+1 by unfold i; omega)).trans he.le)
  change (L : EReal) * conjugacyRate S ≤ ENNReal.log ((q^L-1 : ℕ) : ℝ≥0∞) ∧
    ENNReal.log ((q^L-1 : ℕ) : ℝ≥0∞) < (L : EReal) * ENNReal.log (q : ℝ≥0∞)
  constructor
  · exact rate_bound (by omega) (by omega) fun _ ht => collision hd hlast ht
  · rw [← ENNReal.log_pow, ENNReal.log_lt_log_iff, ← Nat.cast_pow]
    exact Nat.cast_lt.mpr (by omega)

