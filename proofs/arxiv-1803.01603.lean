import OMAStatements.S_arxiv_1803_01603
import Mathlib

/-!
Proof of Sahin's Conjecture 1 (arXiv:1803.01603). The recurrence was first proved by
N. Kravitz (arXiv:1807.08875); the argument below is a direct elementary one.

For a partition L with d-distinct parts (a set of parts), let hv p = p + #{q ∈ L, q < p} (for
p in L the first-column hook length of the row of p). The hook length in column j of the row of
p is hv p + 1 - hv (j + 1) (`hook_add`), and these are exactly the differences hv p - y for the
y < hv p that are not first-column hook lengths (`hv_succ_ne`, `surj`), so L is u-core iff for every p
with u ≤ hv p some first-column hook equals hv p - u (`core_iff`). Consecutive first-column hooks
differ by at least d + 1 (`gap`). With t = s + r and r ≤ d this forces (`good_iff`): either every
hook is below s, i.e. max L + |L| ≤ s, or the top first-column hook is s + m where m = min L < r.
The first family has c(s) members, where c counts sets with max + card ≤ k and satisfies
c 0 = c 1 = 1, c (k+1) = c k + c (k-d) (remove the largest part). For each 1 ≤ m < r the second
family is in bijection (remove m, shift down by m+d-1) with the sets whose max + card is exactly
s + 1 - d, counted by c (s+1-d) - c (s-d). Hence the count is c s + (r-1) (c (s+1-d) - c (s-d)),
which satisfies Sahin's recurrence.
-/

namespace OMA.P1803

open OMA.S_arxiv_1803_01603 Finset

/-- first-column hook length of the row of part p -/
def hv (L : Finset ℕ) (p : ℕ) : ℕ := p + (L.filter (· < p)).card

theorem hv_mono (L : Finset ℕ) : StrictMono (hv L) :=
  strictMono_id.add_monotone fun _ _ h => card_le_card
    (monotone_filter_right L fun _ _ hx => lt_of_lt_of_le hx h)

theorem hv_lt {L : Finset ℕ} {p q : ℕ} (hq : q ∈ L) (h : q < p) : hv L q + p < hv L p + q := by
  have : (L.filter (· < q)).card < (L.filter (· < p)).card := card_lt_card
    ⟨monotone_filter_right L fun _ _ hx => hx.trans h,
      fun hs => by simpa using hs (mem_filter.2 ⟨hq, h⟩)⟩
  unfold hv; omega

theorem hook_add (L : Finset ℕ) {p j : ℕ} (hj : j < p) : hook L p j + hv L (j + 1) = hv L p + 1 := by
  have : (L.filter (· < j + 1)).card + (L.filter (fun q => j < q ∧ q < p)).card
      = (L.filter (· < p)).card := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ _ _ => by omega), ← filter_or]
    exact congrArg card (filter_congr fun _ _ => by omega)
  unfold hook hv; omega

theorem hv_succ_ne {L : Finset ℕ} {j q : ℕ} (hq : q ∈ L) : hv L q + 1 ≠ hv L (j + 1) := by
  rcases Nat.lt_or_ge j q with h | h
  · have := (hv_mono L).monotone (show j + 1 ≤ q from h); omega
  · have := hv_lt hq (show q < j + 1 by omega); omega

theorem surj {L : Finset ℕ} {p y : ℕ} (hy : y < hv L p)
    (hne : ∀ q ∈ L, hv L q ≠ y) : ∃ j < p, hv L (j + 1) = y + 1 := by
  have h : (range p).image (hv L ∘ Nat.succ) ∪ (L.filter (· < p)).image (Nat.succ ∘ hv L)
      = Ioc 0 (hv L p) := by
    refine eq_of_subset_of_card_le (union_subset (image_subset_iff.2 fun j hj => ?_)
      (image_subset_iff.2 fun q hq => ?_)) (le_of_eq ?_)
    · exact mem_Ioc.2 ⟨(Nat.succ_pos j).trans_le (Nat.le_add_right _ _),
        (hv_mono L).monotone (mem_range.1 hj)⟩
    · exact mem_Ioc.2 ⟨Nat.succ_pos _, hv_mono L (mem_filter.1 hq).2⟩
    · rw [card_union_of_disjoint (disjoint_left.2 fun a ha hb => ?_),
        card_image_of_injective _ ((hv_mono L).injective.comp Nat.succ_injective),
        card_image_of_injective _ (Nat.succ_injective.comp (hv_mono L).injective),
        Nat.card_Ioc, card_range]
      · rfl
      obtain ⟨j, _, rfl⟩ := mem_image.1 ha
      obtain ⟨q, hq, e⟩ := mem_image.1 hb
      exact hv_succ_ne (mem_filter.1 hq).1 e
  have : y + 1 ∈ Ioc 0 (hv L p) := mem_Ioc.2 ⟨Nat.succ_pos y, hy⟩
  rw [← h, mem_union, mem_image, mem_image] at this
  rcases this with ⟨j, hj, e⟩ | ⟨q, hq, e⟩
  · exact ⟨j, mem_range.1 hj, e⟩
  · exact absurd (Nat.succ_injective e) (hne q (mem_filter.1 hq).1)

theorem core_iff {L : Finset ℕ} {u : ℕ} (hu : 1 ≤ u) :
    IsCore L u ↔ ∀ p ∈ L, u ≤ hv L p → ∃ q ∈ L, hv L q + u = hv L p := by
  refine ⟨fun hc p hp _ => ?_, fun h p hp j hj e => ?_⟩
  · by_contra! hno
    obtain ⟨j, hj, e⟩ := surj (show hv L p - u < hv L p by omega)
      fun q hq _ => hno q hq (by omega)
    have := hook_add L hj
    exact hc p hp j hj (by omega)
  · have := hook_add L hj
    have : j + 1 ≤ hv L (j + 1) := Nat.le_add_right _ _
    obtain ⟨q, hq, e2⟩ := h p hp (by omega)
    exact hv_succ_ne hq (by omega : hv L q + 1 = hv L (j + 1))

theorem gap {L : Finset ℕ} {d p q : ℕ} (hD : DDistinct d L) (hp : p ∈ L) (hq : q ∈ L)
    (hqp : q < p) : hv L q + d + 1 ≤ hv L p := by
  have := hv_lt hq hqp
  have := hD.2 p hp q hq hqp
  omega

theorem hv_max {L : Finset ℕ} {P : ℕ} (hP : P ∈ L) (hmax : ∀ q ∈ L, q ≤ P) :
    hv L P + 1 = P + L.card := by
  have : L.filter (· < P) = L.erase P := by
    rw [← filter_ne']; exact filter_congr fun x hx => by have := hmax x hx; omega
  rw [hv, this, add_assoc, card_erase_add_one hP]

theorem hv_min {L : Finset ℕ} {m : ℕ} (hmin : ∀ q ∈ L, m ≤ q) : hv L m = m := by
  rw [hv, filter_false_of_mem fun x hx => not_lt.2 (hmin x hx), card_empty, add_zero]

/-- every part p satisfies p + |L| ≤ k (for nonempty L: max L + |L| ≤ k) -/
def Bd (L : Finset ℕ) (k : ℕ) : Prop := ∀ p ∈ L, p + L.card ≤ k
/-- some part p has p + |L| = k -/
def Top (L : Finset ℕ) (k : ℕ) : Prop := ∃ p ∈ L, p + L.card = k

theorem good_iff {d r s : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) (hs : 1 ≤ s) {L : Finset ℕ}
    (hD : DDistinct d L) :
    (IsCore L s ∧ IsCore L (s + r)) ↔
      (Bd L s ∨ ∃ m ∈ L, m < r ∧ (∀ q ∈ L, m ≤ q) ∧ Bd L (s + m + 1) ∧ Top L (s + m + 1)) := by
  rw [core_iff hs, core_iff (by omega)]
  have hle : ∀ p ∈ L, hv L p + 1 ≤ p + L.card := fun p hp =>
    Nat.add_le_add_left (card_lt_card (s := L.filter (· < p))
      (filter_ssubset.2 ⟨p, hp, lt_irrefl p⟩)) p
  constructor
  · rintro ⟨hcs, hct⟩
    rcases L.eq_empty_or_nonempty with rfl | hne
    · simp [Bd]
    obtain ⟨P, hP, hmax⟩ : ∃ P ∈ L, ∀ q ∈ L, q ≤ P := ⟨_, L.max'_mem hne, L.le_max'⟩
    have := hv_max hP hmax
    by_cases h1 : hv L P < s
    · exact Or.inl fun p hp => by have := hmax p hp; omega
    obtain ⟨q, hq, eq⟩ := hcs P hP (by omega)
    by_cases h2 : s + r ≤ hv L P
    · obtain ⟨q', hq', eq'⟩ := hct P hP h2
      rcases lt_trichotomy q' q with h | rfl | h
      · have := gap hD hq hq' h; omega
      · omega
      · have := gap hD hq' hq h; omega
    have hmin : ∀ q' ∈ L, q ≤ q' := fun q' hq' => by
      by_contra! h
      have := gap hD hq hq' h
      omega
    have := hv_min hmin
    refine Or.inr ⟨q, hq, by omega, hmin, fun p hp => ?_, P, hP, by omega⟩
    have := hmax p hp
    omega
  · rintro (hb | ⟨m, hm, hmr, hmin, hb, P, hP, hPe⟩)
    · constructor <;> intro p hp _ <;> exfalso <;> have := hle p hp <;> have := hb p hp <;> omega
    · have hmax : ∀ q ∈ L, q ≤ P := fun q hq => by have := hb q hq; omega
      have := hv_max hP hmax
      have := hv_min hmin
      constructor <;> intro p hp _
      · rcases (hmax p hp).eq_or_lt with rfl | h
        · exact ⟨m, hm, by omega⟩
        have := gap hD hP hp h
        exfalso; omega
      · exfalso
        have := hle p hp
        have := hb p hp
        omega

/-! ## Counting -/

def A (d k : ℕ) : Set (Finset ℕ) := {L | DDistinct d L ∧ Bd L k}
def E (d k : ℕ) : Set (Finset ℕ) := {L | DDistinct d L ∧ Bd L k ∧ Top L k}

theorem A_fin (d k : ℕ) : (A d k).Finite :=
  (range (k + 1)).powerset.finite_toSet.subset fun _ hL => mem_powerset.2 fun p hp =>
    mem_range.2 (by have := hL.2 p hp; omega)

theorem A_mono {d a b : ℕ} (h : a ≤ b) : A d a ⊆ A d b :=
  fun _ hL => ⟨hL.1, fun p hp => (hL.2 p hp).trans h⟩

theorem A_small (d k : ℕ) (hk : k ≤ 1) : (A d k).ncard = 1 := by
  refine Set.ncard_eq_one.2 ⟨∅, Set.eq_singleton_iff_unique_mem.2 ⟨by simp [A, DDistinct, Bd],
    fun L ⟨hD, hb⟩ => eq_empty_of_forall_notMem fun p hp => ?_⟩⟩
  have := hb p hp
  have := ne_of_mem_of_not_mem hp hD.1
  have := card_pos.2 ⟨p, hp⟩
  omega

theorem A_split (d k : ℕ) : (E d k).ncard + (A d (k - 1)).ncard = (A d k).ncard := by
  have h : E d k = A d k \ A d (k - 1) := by
    ext L
    refine ⟨fun ⟨hD, hb, p, hp, e⟩ => ⟨⟨hD, hb⟩, fun h => ?_⟩,
      fun ⟨⟨hD, hb⟩, h⟩ => ⟨hD, hb, by_contra fun h' => h ⟨hD, fun p hp => ?_⟩⟩⟩
    · have := h.2 p hp
      have := card_pos.2 ⟨p, hp⟩
      omega
    · have := hb p hp
      have : p + L.card ≠ k := fun e => h' ⟨p, hp, e⟩
      omega
  rw [h]
  exact Set.ncard_sdiff_add_ncard_of_subset (A_mono (Nat.sub_le k 1)) (A_fin d k)

theorem E_bij (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (E d (k + 1)).ncard = (A d (k - d)).ncard := by
  have key : ∀ L ∈ A d (k - d), 0 < k - L.card ∧ ∀ q ∈ L, q + d ≤ k - L.card := fun L hL => by
    refine ⟨?_, fun q hq => by
      have := hL.2 q hq; have := ne_of_mem_of_not_mem hq hL.1.1; omega⟩
    rcases L.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · simpa
    · have := hL.2 q hq
      have := ne_of_mem_of_not_mem hq hL.1.1
      omega
  have hn : ∀ L ∈ A d (k - d), k - L.card ∉ L := fun L hL h => by
    have := (key L hL).2 _ h; omega
  symm
  apply Set.ncard_congr (fun L _ => insert (k - L.card) L)
  · intro L hL
    obtain ⟨h0, h1⟩ := key L hL
    have hc := card_insert_of_notMem (hn L hL)
    refine ⟨⟨?_, ?_⟩, ?_, _, mem_insert_self _ _, by omega⟩
    · rw [mem_insert]
      rintro (h | h)
      · omega
      · exact hL.1.1 h
    · simp only [forall_mem_insert]
      exact ⟨⟨by omega, fun q hq _ => h1 q hq⟩,
        fun p hp => ⟨fun _ => by have := h1 p hp; omega, hL.1.2 p hp⟩⟩
    · simp only [Bd, forall_mem_insert, hc]
      exact ⟨by omega, fun p hp => by have := h1 p hp; omega⟩
  · intro L M hL hM he
    have hc := congrArg card he
    rw [card_insert_of_notMem (hn L hL), card_insert_of_notMem (hn M hM),
      Nat.add_right_cancel_iff] at hc
    have := congrArg (erase · (k - L.card)) he
    rwa [erase_insert (hn L hL), hc, erase_insert (hn M hM)] at this
  · rintro L ⟨hD, hb, P, hP, hPe⟩
    have hc := card_erase_add_one hP
    refine ⟨L.erase P, ⟨⟨fun h => hD.1 (mem_of_mem_erase h), fun p hp q hq =>
      hD.2 p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)⟩, fun q hq => ?_⟩, ?_⟩
    · obtain ⟨_, hq⟩ := mem_erase.1 hq
      have := hb q hq
      have := hD.2 P hP q hq (by omega)
      omega
    · rw [show k - (L.erase P).card = P by omega, insert_erase hP]

def Br (d s r : ℕ) : Set (Finset ℕ) :=
  {L | DDistinct d L ∧ ∃ m ∈ L, m < r ∧ (∀ q ∈ L, m ≤ q) ∧ Bd L (s + m + 1) ∧ Top L (s + m + 1)}

theorem Br_card (d s r : ℕ) (hd : 1 ≤ d) (hs : 1 ≤ s) :
    (Br d s r).ncard = (r - 1) * (E d (s + 1 - d)).ncard := by
  have big : ∀ m, ∀ L ∈ E d (s + 1 - d), ∀ z ∈ L.image (· + (m + d - 1)), m + d ≤ z :=
    fun m L hL => forall_mem_image.2 fun x hx => by
      have := ne_of_mem_of_not_mem hx hL.1.1
      omega
  have hn : ∀ m, ∀ L ∈ E d (s + 1 - d), m ∉ L.image (· + (m + d - 1)) := fun m L hL h => by
    have := big m L hL m h; omega
  rw [← Set.ncard_Ico_nat 1 r, ← Set.ncard_prod]
  symm
  apply Set.ncard_congr (fun x _ => insert x.1 (x.2.image (· + (x.1 + d - 1))))
  · rintro ⟨m, L⟩ ⟨⟨_, hmr⟩, hL⟩
    dsimp only at hL ⊢
    have hc : (insert m (L.image (· + (m + d - 1)))).card = L.card + 1 := by
      rw [card_insert_of_notMem (hn m L hL), card_image_of_injective _ (add_left_injective _)]
    have h0 := fun x (hx : x ∈ L) => ne_of_mem_of_not_mem hx hL.1.1
    obtain ⟨y, hy, hye⟩ := hL.2.2
    have := h0 y hy
    have := card_pos.2 ⟨y, hy⟩
    refine ⟨⟨?_, ?_⟩, m, mem_insert_self _ _, hmr,
      (forall_mem_insert _ _ _).2 ⟨le_rfl, fun q hq => le_of_add_le_left (big m L hL q hq)⟩, ?_,
      y + (m + d - 1), mem_insert_of_mem (mem_image_of_mem _ hy), by omega⟩
    · rw [mem_insert]
      rintro (h | h)
      · omega
      · have := big m L hL 0 h; omega
    · simp only [forall_mem_insert, forall_mem_image]
      refine ⟨⟨by omega, fun x hx _ => by have := h0 x hx; omega⟩,
        fun x hx => ⟨fun _ => by have := h0 x hx; omega, fun y hy _ => ?_⟩⟩
      have := hL.1.2 x hx y hy (by omega)
      omega
    · simp only [Bd, forall_mem_insert, forall_mem_image, hc]
      have := hL.2.1 y hy
      exact ⟨by omega, fun x hx => by have := hL.2.1 x hx; omega⟩
  · rintro ⟨m, L⟩ ⟨n, M⟩ ⟨_, hL⟩ ⟨_, hM⟩ he
    have h1 := (mem_insert.1 ((Finset.ext_iff.1 he m).1 (mem_insert_self _ _))).imp_right
      (big n M hM m)
    have h2 := (mem_insert.1 ((Finset.ext_iff.1 he n).2 (mem_insert_self _ _))).imp_right
      (big m L hL n)
    obtain rfl : m = n := by omega
    have := congrArg (erase · m) he
    rw [erase_insert (hn m L hL), erase_insert (hn m M hM)] at this
    rw [image_injective (add_left_injective _) this]
  · rintro L ⟨hD, m, hm, hmr, hmin, hb, P, hP, hPe⟩
    have hbig : ∀ z ∈ L.erase m, m + d ≤ z := fun z hz => by
      obtain ⟨h, hz⟩ := mem_erase.1 hz
      exact hD.2 z hz m hm (lt_of_le_of_ne (hmin z hz) h.symm)
    have hPm : P ≠ m := by
      rintro rfl
      obtain ⟨z, hz⟩ := card_pos.1 (show 0 < (L.erase P).card by rw [card_erase_of_mem hm]; omega)
      have := hbig z hz
      have := hb z (mem_of_mem_erase hz)
      omega
    have hP' := mem_erase.2 ⟨hPm, hP⟩
    have hmap : ((L.erase m).image (· - (m + d - 1))).image (· + (m + d - 1)) = L.erase m := by
      rw [image_image]
      exact (image_congr fun z hz => Nat.sub_add_cancel (by have := hbig z hz; omega)).trans image_id
    have hc := card_image_of_injective ((L.erase m).image (· - (m + d - 1)))
      (add_left_injective (m + d - 1))
    rw [hmap, card_erase_of_mem hm] at hc
    have := hbig P hP'
    have := card_pos.2 ⟨m, hm⟩
    refine ⟨(m, (L.erase m).image (· - (m + d - 1))),
      ⟨⟨Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hm hD.1), hmr⟩, ⟨fun h => ?_, ?_⟩, ?_,
        P - (m + d - 1), mem_image_of_mem _ hP', by dsimp only; omega⟩, ?_⟩
    · obtain ⟨z, hz, e⟩ := mem_image.1 h
      have := hbig z hz
      omega
    · simp only [forall_mem_image]
      intro z hz w hw _
      have := hbig z hz
      have := hbig w hw
      have := hD.2 z (mem_of_mem_erase hz) w (mem_of_mem_erase hw) (by omega)
      omega
    · simp only [Bd, forall_mem_image, ← hc]
      intro z hz
      have := hbig z hz
      have := hb z (mem_of_mem_erase hz)
      omega
    · exact (congrArg (insert m) hmap).trans (insert_erase hm)

/-- Arithmetic: the closed count satisfies Sahin's recurrence. -/
theorem arith (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (c : ℕ → ℕ) (c1 : ∀ k ≤ 1, c k = 1)
    (crec : ∀ k, 1 ≤ k → c (k + 1) = c k + c (k - d)) (mono : Monotone c) :
    ∀ s, 1 ≤ s → c s + (r - 1) * (c (s + 1 - d) - c (s - d)) = Nseq d r s := by
  have csmall : ∀ k, 1 ≤ k → k ≤ d + 1 → c k = k := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => c1 1 le_rfl
    | succ k h ih => intro _; rw [crec k h, ih (by omega), c1 (k - d) (by omega)]
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rw [Nseq]
    split_ifs with h1 h2
    · rw [csmall s hs (by omega), c1 (s + 1 - d) (by omega), c1 (s - d) (by omega)]
      simp
    · rw [h2, csmall (d + 1) (by omega) le_rfl, show d + 1 + 1 - d = 1 + 1 by omega,
        show d + 1 - d = 1 by omega, crec 1 le_rfl, c1 (1 - d) (by omega), c1 1 le_rfl]
      simp
      omega
    · obtain ⟨n, rfl, hn⟩ : ∃ n, s = n + d + 1 ∧ 1 ≤ n := ⟨s - d - 1, by omega, by omega⟩
      rw [show n + d + 1 - 1 = n + d by omega, show n + d + 1 - (d + 1) = n by omega,
        ← ih (n + d) (by omega) (by omega), ← ih n (by omega) hn,
        show n + d + 1 + 1 - d = n + 1 + 1 by omega, show n + d + 1 - d = n + 1 by omega,
        crec (n + d) (by omega), Nat.add_sub_cancel]
      have e : c (n + 1 + 1) - c (n + 1) = (c (n + 1) - c n) + (c (n + 1 - d) - c (n - d)) := by
        have := mono (show n - d ≤ n + 1 - d by omega)
        have := crec (n + 1) (by omega)
        have := crec n hn
        omega
      rw [e, mul_add]
      ring

end OMA.P1803

open OMA.S_arxiv_1803_01603 OMA.P1803 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01603.main := by
  intro d r s hr hrd hs
  have hd : 1 ≤ d := by omega
  have hset : {L : Finset ℕ | DDistinct d L ∧ IsCore L s ∧ IsCore L (s + r)} =
      A d s ∪ Br d s r := by
    ext L
    exact (and_congr_right (good_iff hr hrd hs)).trans and_or_left
  have hdisj : Disjoint (A d s) (Br d s r) :=
    Set.disjoint_left.2 fun _ h ⟨_, _, _, _, _, _, P, hP, _⟩ => by have := h.2 P hP; omega
  rw [hset, Set.ncard_union_eq hdisj (A_fin d s) ((A_fin d (s + r)).subset
      fun _ ⟨hD, _, _, _, _, hb, _⟩ => ⟨hD, fun p hp => by have := hb p hp; omega⟩),
    Br_card d s r hd hs,
    show (E d (s + 1 - d)).ncard = (A d (s + 1 - d)).ncard - (A d (s - d)).ncard by
      have := A_split d (s + 1 - d)
      rw [show s + 1 - d - 1 = s - d by omega] at this
      omega]
  refine arith d r hd hr (fun k => (A d k).ncard) (A_small d) (fun k hk => ?_)
    (fun _ _ h => Set.ncard_le_ncard (A_mono h) (A_fin d _)) s hs
  show (A d (k + 1)).ncard = (A d k).ncard + (A d (k - d)).ncard
  rw [← E_bij d k hd hk]
  exact (A_split d (k + 1)).symm.trans (add_comm _ _)
