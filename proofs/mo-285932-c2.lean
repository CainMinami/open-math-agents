import OMAStatements.S_mo_285932_c2

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace CyclicTail

variable {n k : ℕ} [NeZero n]

/- 每次展开 Z 都选取一条边 (i, i+d)。在两个顶点集上分别记录已经出现的下标。
   从每侧删去至多 s 个下标后，留下的长度 k 的窗口两两不交。 -/
def hood (k : ℕ) (A : Finset (ZMod n)) :=
  A.biUnion fun x => (Ioo (-k : ℤ) k).image fun d : ℤ => x + d

lemma hood_card {r : ℕ} (A : Finset (ZMod n)) (h : A.card ≤ r) :
    ((hood k A).card : ℝ) ≤ r * (2 * k) := by
  exact_mod_cast (card_biUnion_le_card_mul _ _ _ fun _ _ =>
    card_image_le.trans (by simp; omega : _ ≤ 2 * k)).trans (Nat.mul_le_mul_right _ h)

def Sparse (k s : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∃ G ⊆ A, (A \ G).card ≤ s ∧ ∀ x ∈ G, ∀ y ∈ G, ∀ d ∈ range k, ∀ e ∈ range k,
    x + (d : ZMod n) = y + (e : ZMod n) → d = e

lemma close_of_overlap {A : Finset (ZMod n)} {x y : ZMod n} {d e : ℕ} (hy : y ∈ A)
    (hd : d ∈ range k) (he : e ∈ range k) (h : x + (d : ZMod n) = y + (e : ZMod n)) :
    x ∈ hood k A :=
  mem_biUnion.2 ⟨y, hy, mem_image.2
    ⟨e - d, by simp at *; omega, by push_cast; linear_combination -h⟩⟩

lemma window_inj (hk : k ≤ n) (i : ZMod n) :
    Set.InjOn (fun d : ℕ => i + (d : ZMod n)) ↑(range k) := fun _ hd _ he h =>
  CharP.natCast_injOn_Iio (ZMod n) n ((mem_range.1 hd).trans_le hk)
    ((mem_range.1 he).trans_le hk) (add_left_cancel h)

def bump (k : ℕ) (A B : Finset (ZMod n)) (i j : ZMod n) : ℕ :=
  if (i ∉ A ∧ i ∈ hood k A) ∨ (j ∉ B ∧ j ∈ hood k B) then 1 else 0

lemma sparse_insert {s z : ℕ} {A : Finset (ZMod n)} {i : ZMod n}
    (h : Sparse k s A) (hk : k ≤ n) (hz : i ∉ A → i ∈ hood k A → z = 1) :
    Sparse k (s + z) (insert i A) := by
  obtain ⟨G, hG, hc, ha⟩ := h
  by_cases hi : i ∈ A
  · rw [insert_eq_of_mem hi]
    exact ⟨G, hG, by omega, ha⟩
  by_cases hn : i ∈ hood k A
  · refine ⟨G, hG.trans (subset_insert _ _), ?_, ha⟩
    rw [hz hi hn, insert_sdiff_of_notMem _ (mt (@hG _) hi)]
    exact (card_insert_le _ _).trans (by omega)
  refine ⟨insert i G, insert_subset_insert i hG, ?_, fun x hx y hy d hd e he hxy => ?_⟩
  · rw [insert_sdiff_insert]
    exact (card_le_card (sdiff_subset_sdiff subset_rfl (subset_insert _ _))).trans (by omega)
  rcases mem_insert.1 hx with rfl | hxg <;> rcases mem_insert.1 hy with rfl | hyg
  exacts [window_inj hk _ hd he hxy, absurd (close_of_overlap (hG hyg) hd he hxy) hn,
    absurd (close_of_overlap (hG hxg) he hd hxy.symm) hn, ha x hxg y hyg d hd e he hxy]

def mark (A : Finset (ZMod n)) (i : ZMod n) : ℝ := if i ∈ A then 1 else 0

lemma mark_nn (A : Finset (ZMod n)) (i : ZMod n) : 0 ≤ mark A i := by
  unfold mark; positivity

lemma sum_mark (A : Finset (ZMod n)) : ∑ i, mark A i = (A.card : ℝ) := by
  simp [mark]

lemma sum_sparse {G : Finset (ZMod n)} (f : ℕ → ZMod n)
    (h : ∀ d ∈ range k, ∀ e ∈ range k, f d ∈ G → f e ∈ G → d = e) :
    ∑ d ∈ range k, mark G (f d) ≤ 1 := by
  simp only [mark, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, and_imp]
  exact fun a ha x b hb => h a ha b hb x

def edges (k : ℕ) (f : ZMod n → ZMod n → ℝ) : ℝ :=
  ∑ i, ∑ d ∈ range k, f i (i + (d : ZMod n))

lemma edges_swap (f : ZMod n → ZMod n → ℝ) :
    edges k f = ∑ j, ∑ d ∈ range k, f (j - (d : ZMod n)) j := by
  unfold edges
  refine sum_comm.trans (.trans (sum_congr rfl fun d _ => ?_) sum_comm)
  simpa using Equiv.sum_comp (Equiv.addRight (d : ZMod n)) fun j => f (j - d) j

lemma edges_mono {f g : ZMod n → ZMod n → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    edges k f ≤ edges k g :=
  sum_le_sum fun i _ => sum_le_sum fun _ _ => h i _

lemma edges_add (f g : ZMod n → ZMod n → ℝ) :
    edges k (fun i j => f i j + g i j) = edges k f + edges k g := by
  simp only [edges, sum_add_distrib]

lemma edges_sep (f g : ZMod n → ℝ) :
    edges k (fun i j => f i + g j) = k * (∑ i, f i + ∑ j, g j) := by
  have h : edges k (fun _ j => g j) = k * ∑ j, g j := by rw [edges_swap]; simp [← mul_sum]
  rw [edges_add, h]
  simp [edges, ← mul_sum, mul_add]

lemma rect {c : ℝ} (A B : Finset (ZMod n)) (h : ∀ i, ∑ d ∈ range k, mark B (i + d) ≤ c) :
    edges k (fun i j => mark A i * mark B j) ≤ A.card * c := by
  unfold edges
  rw [← sum_mark A, sum_mul]
  exact sum_le_sum fun i _ => by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h i) (mark_nn A i)

lemma rect' {c : ℝ} (A B : Finset (ZMod n)) (h : ∀ j, ∑ d ∈ range k, mark A (j - d) ≤ c) :
    edges k (fun i j => mark A i * mark B j) ≤ B.card * c := by
  rw [edges_swap, ← sum_mark B, sum_mul]
  exact sum_le_sum fun j _ => by
    rw [← sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (h j) (mark_nn B j)

lemma old_edges {r b : ℕ} {A B : Finset (ZMod n)} (hk : k ≤ n)
    (ca : A.card ≤ r) (cb : B.card ≤ r) (sa : Sparse k b A) (sb : Sparse k b B) :
    edges k (fun i j => mark A i * mark B j) ≤ 2 * r + (b : ℝ)^2 := by
  obtain ⟨G, _, cg, hg⟩ := sa
  obtain ⟨H, _, ch, hh⟩ := sb
  refine (edges_mono (g := fun i j => mark G i * mark B j + mark A i * mark H j +
    mark (A \ G) i * mark (B \ H) j) fun i j => by clear hg hh; unfold mark; split_ifs <;> simp_all).trans ?_
  rw [edges_add, edges_add, two_mul, sq]
  refine add_le_add (add_le_add
    ((rect' G B fun j => sum_sparse (fun d : ℕ => j - (d : ZMod n))
      fun d hd e he x y => hg _ x _ y d hd e he (by simp)).trans (by simpa using cb))
    ((rect A H fun i => sum_sparse (fun d : ℕ => i + (d : ZMod n))
      fun d hd e he x y => hh _ y _ x d hd e he (by abel)).trans (by simpa using ca)))
    ((rect (A \ G) (B \ H) (c := (B \ H).card) fun i => ?_).trans (by gcongr))
  rw [← sum_image (f := mark (B \ H)) (window_inj hk i), ← sum_mark (B \ H)]
  exact sum_le_univ_sum_of_nonneg (mark_nn _)

/- 已知 A、B 中的变量都取 1 时，新边需要额外满足的概率为 cost。
   如果新下标靠近同侧已选下标，就给这一步乘上权重 L。 -/
def cost (p : ℝ) (A B : Finset (ZMod n)) (i j : ZMod n) : ℝ :=
  (if i ∈ A then 1 else p) * (if j ∈ B then 1 else p)

lemma cost_le {p L : ℝ} (hp : 0 ≤ p) (hL : 1 ≤ L) (A B : Finset (ZMod n)) (i j : ZMod n) :
    cost p A B i j * L ^ bump k A B i j ≤
      (p^2 + L * p * mark A i + L * p^2 * mark (hood k A) i) +
        (L * p * mark B j + L * p^2 * mark (hood k B) j) + mark A i * mark B j := by
  have hL0 : 0 ≤ L := by linarith
  by_cases i ∈ A <;> by_cases j ∈ B <;>
    by_cases i ∈ hood k A <;> by_cases j ∈ hood k B <;>
    simp [cost, bump, mark, *] <;>
    nlinarith only [sq_nonneg p, hp, mul_nonneg hL0 hp, mul_nonneg hL0 (sq_nonneg p),
      mul_le_mul_of_nonneg_right hL hp]

lemma weighted {r b : ℕ} {A B : Finset (ZMod n)} (hk : k ≤ n) (hk0 : 0 < k)
    (ca : A.card ≤ r) (cb : B.card ≤ r) (sa : Sparse k b A) (sb : Sparse k b B)
    (L : ℝ) (hL : 1 ≤ L) :
    edges k (fun i j => cost (1 / k) A B i j * L ^ bump k A B i j) ≤
      (n : ℝ) / k + 2 * r + (b : ℝ)^2 + 6 * r * L := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  apply (edges_mono (cost_le (k := k) (p := 1 / k) (by positivity) hL A B)).trans
  rw [edges_add, edges_sep]
  simp [sum_add_distrib, ← mul_sum, sum_mark]
  grw [old_edges hk ca cb sa sb, hood_card (k := k) A ca, hood_card (k := k) B cb,
    Nat.cast_le.2 ca, Nat.cast_le.2 cb]
  exact le_of_eq (by field_simp; ring)

def hit {Ω : Type} (X Y : ZMod n → Ω → ℝ) (A B : Finset (ZMod n)) : Set Ω :=
  ⋂ u ∈ A.disjSum B, Sum.elim X Y u ⁻¹' {1}

end CyclicTail

open CyclicTail

theorem OMA.solution : type_of% @OMA.S_mo_285932_c2.main := by
  intro Ω m P hP n k hn hk0 hk X Y mx my bx by' px py hi ε hε μ t tail
  have ht : 0 < t := by
    have := hk0.trans_le hk
    dsimp only [t, μ]; positivity
  have mem : ∀ A B ω, ω ∈ hit X Y A B ↔ (∀ i ∈ A, X i ω = 1) ∧ ∀ j ∈ B, Y j ω = 1 := by
    simp [hit, Sum.forall]
  have meas : ∀ A B, MeasurableSet (hit X Y A B) := fun A B =>
    Finset.measurableSet_biInter _ fun u _ =>
      (Sum.forall.2 ⟨mx, my⟩ : ∀ u, Measurable (Sum.elim X Y u)) u (measurableSet_singleton _)
  have law : ∀ A B, P.real (hit X Y A B) = (1 / (k : ℝ))^(A.card + B.card) := fun A B => by
    have h : ∀ u : ZMod n ⊕ ZMod n, P (Sum.elim X Y u ⁻¹' {1}) = ENNReal.ofReal (1 / k) :=
      Sum.forall.2 ⟨px, py⟩
    rw [measureReal_def, hit, hi.measure_inter_preimage_eq_mul (A.disjSum B)
      (sets := fun _ => {1}) (fun _ _ => measurableSet_singleton _)]
    simp [h]
  refine ⟨fun r b L hL budget => ?_, fun a ha hta => ?_⟩
  · let E := {ω | t ≤ ∑ i, X i ω * ∑ d ∈ range k, Y (i + (d : ZMod n)) ω}
    have mE : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
    have step : ∀ A B, t * P.real (E ∩ hit X Y A B) ≤
        edges k (fun i j => P.real (E ∩ hit X Y (insert i A) (insert j B))) := fun A B => by
      have ms : ∀ C D, MeasurableSet (E ∩ hit X Y C D) := fun C D => mE.inter (meas C D)
      have hf : ∀ i j,
          Integrable ((E ∩ hit X Y (insert i A) (insert j B)).indicator (1 : Ω → ℝ)) P :=
        fun _ _ => (integrable_const 1).indicator (ms _ _)
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const t (ms A B), edges, ← sum_product']
      simp only [← integral_indicator_one (ms _ _)]
      refine (integral_mono ((integrable_const _).indicator (ms A B))
        (integrable_finsetSum _ fun p _ => hf p.1 (p.1 + (p.2 : ZMod n))) fun ω => ?_).trans_eq
        (integral_finsetSum _ fun _ _ => hf _ _)
      by_cases h : ω ∈ E ∩ hit X Y A B
      · rw [Set.indicator_of_mem h, sum_product]
        refine le_trans h.1 (sum_le_sum fun i _ => ?_)
        rw [mul_sum]
        refine sum_le_sum fun d _ => ?_
        dsimp only
        generalize i + (d : ZMod n) = j
        rcases bx i ω with hx | hx <;> rcases by' j ω with hy | hy <;>
          simp [hx, hy, Set.indicator_nonneg]
        rw [Set.indicator_of_mem]
        exacts [le_rfl, ⟨h.1, by simp_all⟩]
      · rw [Set.indicator_of_notMem h]
        exact sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hL0 : 0 < L := by linarith
    let q := ((n : ℝ) / k + 8 * r + (b : ℝ)^2) / t
    have hq : 0 ≤ q := div_nonneg (by positivity) ht.le
    have big : ∀ A B x, 1 ≤ x → P.real (E ∩ hit X Y A B) ≤ P.real (hit X Y A B) * x :=
      fun A B x h => (measureReal_mono Set.inter_subset_right).trans
        (le_mul_of_one_le_right measureReal_nonneg h)
    have main : ∀ d s (A B : Finset (ZMod n)), A.card + d ≤ r → B.card + d ≤ r →
        Sparse k s A → Sparse k s B →
        P.real (E ∩ hit X Y A B) ≤ P.real (hit X Y A B) * (q^d + L^s / L^b) := by
      intro d
      induction d with
      | zero =>
        intro s A B _ _ _ _
        exact big _ _ _ (le_add_of_le_of_nonneg (pow_zero q).ge (by positivity))
      | succ d ih =>
        intro s A B ca cb sa sb
        by_cases hs : b ≤ s
        · exact big _ _ _ (le_add_of_nonneg_of_le (by positivity)
            ((one_le_div (by positivity)).2 (pow_le_pow_right₀ hL hs)))
        have mono : ∀ C : Finset (ZMod n), Sparse k s C → Sparse k b C :=
          fun C ⟨G, h1, h2, h3⟩ => ⟨G, h1, h2.trans (by omega), h3⟩
        have W := weighted hk hk0 (by omega : A.card ≤ r) (by omega : B.card ≤ r)
          (mono A sa) (mono B sb)
        have plain := (W 1 le_rfl).trans_eq (show _ = t * q by unfold q; field_simp; ring)
        simp only [one_pow, mul_one] at plain
        have tilt := (W L hL).trans budget
        refine le_of_mul_le_mul_left ((step A B).trans ?_) ht
        refine (edges_mono (g := fun i j => P.real (hit X Y A B) * q^d * cost (1 / k) A B i j +
          P.real (hit X Y A B) * (L^s / L^b) * (cost (1 / k) A B i j * L ^ bump k A B i j))
          fun i j => ?_).trans ?_
        · have more : P.real (hit X Y (insert i A) (insert j B)) =
              P.real (hit X Y A B) * cost (1 / k) A B i j := by
            rw [law, law]
            by_cases i ∈ A <;> by_cases j ∈ B <;> simp [cost, *, pow_add] <;> ring
          refine (ih (s + bump k A B i j) (insert i A) (insert j B)
            (by have := card_insert_le i A; omega) (by have := card_insert_le j B; omega)
            (sparse_insert sa hk fun h₁ h₂ => if_pos (.inl ⟨h₁, h₂⟩))
            (sparse_insert sb hk fun h₁ h₂ => if_pos (.inr ⟨h₁, h₂⟩))).trans_eq ?_
          rw [more, pow_add]; ring
        unfold edges at plain tilt ⊢
        simp only [sum_add_distrib, ← mul_sum]
        grw [plain, tilt]
        exact le_of_eq (by ring)
    change P.real E ≤ q^r + (1 / L)^b
    have h0 : Sparse (n := n) k 0 ∅ := ⟨∅, by simp⟩
    simpa [hit, div_pow] using main r 0 ∅ ∅ (by simp) (by simp) h0 h0
  · have inj := CharP.natCast_injOn_Iio (ZMod n) n
    let A := (range a).image ((↑) : ℕ → ZMod n)
    let B := (Ico a (a + a)).image ((↑) : ℕ → ZMod n)
    have ca : A.card = a := (card_image_of_injOn (inj.mono fun d hd => by
      simp at hd ⊢; omega)).trans (card_range a)
    have cb : B.card = a := (card_image_of_injOn (inj.mono fun d hd => by
      simp at hd ⊢; omega)).trans (by simp)
    have nn : ∀ x : ℝ, x = 0 ∨ x = 1 → 0 ≤ x := by rintro x (rfl | rfl) <;> norm_num
    rw [show (1 / (k : ℝ))^(2 * a) = P.real (hit X Y A B) by rw [law, ca, cb, two_mul]]
    refine measureReal_mono fun ω h => le_trans (b := ∑ _i ∈ A, (a : ℝ))
      (by simpa [ca, sq] using hta)
      (le_trans (sum_le_sum fun i hi => ?_) (sum_le_univ_sum_of_nonneg fun i =>
        mul_nonneg (nn _ (bx i ω)) (sum_nonneg fun _ _ => nn _ (by' _ ω))))
    rw [((mem _ _ _).1 h).1 i hi, one_mul, ← sum_image (f := fun j => Y j ω) (window_inj hk i)]
    refine le_trans (b := ∑ j ∈ B, Y j ω)
      (by rw [sum_congr rfl ((mem _ _ _).1 h).2]; simp [cb])
      (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => nn _ (by' j ω))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
    simp at hx hy
    exact mem_image.2 ⟨y - x, mem_range.2 (by omega), by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]⟩

end
