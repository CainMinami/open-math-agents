import OMAStatements.S_arxiv_2310_09695

/-!
# Simultaneous binary rearrangement and the maximum number of quads

The XOR basics, energy, complement and recurrence arguments are adapted from
@fundedkaizen (#53200) and @Pascallisch (#88877) in the Left to Solve repository.
The new injection translates each fiber by one solution. It works simultaneously
for any number of homogeneous binary linear equations on arbitrary input sets.
See also Huczynska, Rakhmonov and Yip, arXiv:2609.07855, for the single-equation
rearrangement and applications.
Here the complement identity comes from counting, for each x, the a with both a and
a ^^^ x in an initial interval; the energy is the sum of the squares of these counts.
The EvenQuads maximum was also obtained by Aiba, Catalá, Goldberg,
Gopalakrishnan, Harrelson, Rose and Watson (MAA-SE, March 2026).
https://detoasty3.github.io/presentations/MAASE26_Quads.pdf
-/

namespace QuadsProof

open Finset Nat OMA.S_arxiv_2310_09695

/-! ### XOR basics -/

theorem xor_lt_of_bit {i v x : ℕ} (hvi : v.testBit i = true)
    (hv : ∀ j, i < j → v.testBit j = false) (hx : x.testBit i = true) : x ^^^ v < x :=
  lt_of_testBit i (by simp [*]) hx fun j hj => by simp [hv j hj]

/-- The ordered quadruples of elements of `A` with XOR zero. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L118-L119 (via LTS Wiki)
def Z (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter (fun t => t.1 ^^^ t.2.1 ^^^ t.2.2.1 ^^^ t.2.2.2 = 0)

/-- The additive energy of `A`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L122-L122 (via LTS Wiki)
def E (A : Finset ℕ) : ℕ := (Z A).card

theorem mem_Z {A : Finset ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ Z A ↔ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2.1 ∈ A ∧ t.2.2.2 ∈ A ∧
      t.1 ^^^ t.2.1 ^^^ t.2.2.1 ^^^ t.2.2.2 = 0 := by
  simp [Z, and_assoc]

/-! ### Compression along a direction v with pivot i -/

def mask (i v x : ℕ) := if x.testBit i then v else 0

def proj (i v x : ℕ) := x ^^^ mask i v x

def phi (i v : ℕ) (A : Finset ℕ) (x : ℕ) :=
  if x ^^^ v ∈ A then x else proj i v x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L39-L39 (via LTS Wiki)
def comp (i v : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (phi i v A)

theorem phi_injOn (i v : ℕ) (A : Finset ℕ) : Set.InjOn (phi i v A) A := by
  intro x hx y hy hxy
  simp only [mem_coe] at hx hy
  unfold phi proj mask at hxy
  split_ifs at hxy <;> (try simp only [Nat.xor_zero] at hxy) <;> grind [Nat.xor_left_inj]

theorem mask_xor (i v x y : ℕ) :
    mask i v (x ^^^ y) = mask i v x ^^^ mask i v y := by
  unfold mask
  rw [testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> simp

theorem proj_add_mask {i v : ℕ} (hv : v.testBit i = true) (x y : ℕ) :
    proj i v (x ^^^ mask i v y) = proj i v x := by
  have h : mask i v (mask i v y) = mask i v y := by
    unfold mask
    cases y.testBit i <;> simp [hv]
  unfold proj
  rw [mask_xor, h, Nat.xor_right_comm x, Nat.xor_assoc, Nat.xor_xor_cancel_right]

/-- Translate by the pivot bit of another member of the same fiber.
A doubleton is unchanged as a set, while a singleton lands at its projection. -/
theorem translate_mem {i v x y : ℕ} {A : Finset ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (h : proj i v y = proj i v x) : x ^^^ mask i v y ∈ comp i v A := by
  by_cases hf : x ^^^ v ∈ A
  · unfold mask
    split
    · exact mem_image.mpr ⟨_, hf, by simp [phi, hx]⟩
    · exact mem_image.mpr ⟨_, hx, by simp [phi, hf]⟩
  · have he : x = y := by
      unfold proj mask at h
      split_ifs at h <;> (try simp only [Nat.xor_zero] at h) <;> grind [Nat.xor_left_inj, Nat.xor_xor_cancel_right]
    subst y
    exact mem_image.mpr ⟨_, hx, by rw [phi, if_neg hf]; rfl⟩

/-! ### Arbitrary systems of homogeneous binary equations -/

variable {ι κ : Type}

/-- A list of columns encodes a row over the binary field, with multiplicities
taken modulo two. -/
def lin (x : ι → ℕ) : List ι → ℕ
  | [] => 0
  | j :: r => x j ^^^ lin x r

theorem lin_translate (i v : ℕ) (x y : ι → ℕ) (r : List ι) :
    lin (fun j => x j ^^^ mask i v (y j)) r = lin x r ^^^ mask i v (lin y r) := by
  induction r with
  | nil => simp [lin, mask]
  | cons j r ih =>
    simp only [lin, ih, mask_xor]
    ac_rfl

variable [Fintype ι] [DecidableEq ι]

noncomputable def sols (A : ι → Finset ℕ) (L : κ → List ι) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset A).filter fun x => ∀ k, lin x (L k) = 0

theorem mem_sols {A : ι → Finset ℕ} {L : κ → List ι} {x : ι → ℕ} :
    x ∈ sols A L ↔ (∀ j, x j ∈ A j) ∧ (∀ k, lin x (L k) = 0) := by
  classical
  simp [sols, Fintype.mem_piFinset]

/-- Choose one feasible tuple over each projected label. Translating all
pivot bits by its pivot bits preserves all equations and clears every forced bit. -/
theorem sols_le_comp (A : ι → Finset ℕ) (L : κ → List ι) {i v : ℕ}
    (hv : v.testBit i = true) :
    (sols A L).card ≤ (sols (comp i v ∘ A) L).card := by
  classical
  let lab (x : ι → ℕ) := fun j => proj i v (x j)
  let rep (z : ι → ℕ) := if h : ∃ y ∈ sols A L, lab y = z then h.choose else fun _ => 0
  let f (x : ι → ℕ) := fun j => x j ^^^ mask i v (rep (lab x) j)
  apply card_le_card_of_injOn f
  · intro x hx
    have h : ∃ y ∈ sols A L, lab y = lab x := ⟨x, hx, rfl⟩
    have hy : rep (lab x) ∈ sols A L ∧ lab (rep (lab x)) = lab x := by
      simp only [rep, dif_pos h]
      exact h.choose_spec
    obtain ⟨hxA, hxL⟩ := mem_sols.mp hx
    obtain ⟨hyA, hyL⟩ := mem_sols.mp hy.1
    refine mem_sols.mpr ⟨fun j => translate_mem (hxA j) (hyA j) (congrFun hy.2 j), ?_⟩
    intro k
    unfold f
    rw [lin_translate, hxL, hyL]
    simp [mask]
  · have hf (x) : lab (f x) = lab x := funext fun _ => proj_add_mask hv _ _
    intro x _ y _ he
    have h : lab x = lab y := by rw [← hf x, ← hf y, he]
    funext j
    have hj := congrFun he j
    simp only [f, h] at hj
    exact Nat.xor_left_inj.1 hj

/-- Compressing in all directions rearranges the sets to initial intervals
without decreasing the number of simultaneous solutions. -/
theorem rearrangement (A : ι → Finset ℕ) (L : κ → List ι) :
    (sols A L).card ≤ (sols (fun j => range (A j).card) L).card := by
  generalize hw : (∑ j, ∑ x ∈ A j, x) = w
  induction w using Nat.strong_induction_on generalizing A with
  | _ w ih =>
    by_cases hd : ∀ j, ∀ x ∈ A j, ∀ y < x, y ∈ A j
    · have hs (j) : A j = range (A j).card := by
        refine eq_of_subset_of_card_le ?_ (card_range _).le
        intro x hx
        have h : range (x+1) ⊆ A j := fun y hy =>
          (Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hy)).elim (hd j x hx y) (· ▸ hx)
        exact mem_range.mpr (by simpa using card_le_card h)
      rw [← funext hs]
    · push Not at hd
      obtain ⟨j, x, hx, y, hyx, hy⟩ := hd
      obtain ⟨i, hi, hhi⟩ := exists_most_significant_bit
        (show x ^^^ y ≠ 0 from fun he => hyx.ne' (Nat.eq_of_xor_eq_zero he))
      let v := x ^^^ y
      have hxi : x.testBit i = true := by
        by_contra! hf
        have hlt := xor_lt_of_bit (x := y) hi hhi (by simpa [hf] using hi)
        simp [Nat.xor_comm x] at hlt
        omega
      have hle (k) (z : ℕ) : phi i v (A k) z ≤ z := by
        unfold phi proj mask
        split_ifs with _ hz
        · exact le_rfl
        · exact (xor_lt_of_bit hi hhi hz).le
        · simp
      have hw' : (∑ k, ∑ z ∈ (comp i v ∘ A) k, z) < w := by
        rw [← hw]
        simp only [Function.comp_apply, comp, sum_image (phi_injOn _ _ _)]
        refine sum_lt_sum (fun k _ => sum_le_sum (fun z _ => hle k z))
          ⟨j, mem_univ _, sum_lt_sum (fun z _ => hle j z) ⟨x, hx, ?_⟩⟩
        simpa [phi, proj, mask, v, ← Nat.xor_assoc, hxi, hy] using hyx
      have h := ih _ hw' (comp i v ∘ A) rfl
      simp only [Function.comp_apply, comp, Finset.card_image_of_injOn (phi_injOn _ _ _)] at h
      exact (sols_le_comp A L hi).trans h

/-! ### Four coordinates and one equation -/

theorem E_eq_sols (A : Finset ℕ) :
    E A = (sols (fun _ : Fin 4 => A) (fun _ : Unit => [0,1,2,3])).card := by
  unfold E
  apply card_nbij' (fun t => ![t.1,t.2.1,t.2.2.1,t.2.2.2]) (fun x => (x 0,x 1,x 2,x 3))
  · intro t ht
    simpa [mem_sols, Fin.forall_fin_succ, lin, Nat.xor_assoc, and_assoc] using mem_Z.mp ht
  · intro x hx
    simpa [mem_Z, Fin.forall_fin_succ, lin, Nat.xor_assoc, and_assoc] using mem_sols.mp hx
  · intro t _
    rfl
  · intro x _
    funext j
    fin_cases j <;> rfl

theorem E_le_range (A : Finset ℕ) : E A ≤ E (range A.card) := by
  rw [E_eq_sols, E_eq_sols]
  exact rearrangement _ _


private theorem tri {α : Type} (S : Finset α) (f g : α → ℕ) {i j k : ℕ}
    (h₁ : (S.filter fun x => f x < g x).card = i)
    (h₂ : (S.filter fun x => f x = g x).card = j)
    (h₃ : (S.filter fun x => g x < f x).card = k) : S.card = i + j + k := by
  rw [← h₁, ← h₂, ← h₃]
  simp only [card_filter, ← sum_add_distrib]
  symm
  conv_rhs => rw [← mul_one S.card]
  apply sum_const_nat
  intro x _
  split_ifs <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L754-L761 (via LTS Wiki)
theorem bridge (A : Finset ℕ) : E A + 2 * A.card = 24 * quads A + 3 * (A.card * A.card) := by
  -- Order each pair, then put the pair with smaller first entry first.
  let B := (Z A).filter fun t => t.1 < t.2.1
  let C := B.filter fun t => t.2.2.1 < t.2.2.2
  let D := C.filter fun t => t.1 < t.2.2.1
  -- In D, b can be in any of three positions relative to c < d.
  let F := D.filter fun t => t.2.2.1 < t.2.1
  let P := A ×ˢ A
  let W := P.filter fun t => t.1 < t.2
  -- The two nonempty equality cases have sizes P.card and W.card.
  suffices (Z A).card = B.card + P.card + B.card ∧
      B.card = C.card + 0 + C.card ∧ C.card = D.card + W.card + D.card ∧
      D.card = quads A + 0 + F.card ∧ F.card = quads A + 0 + quads A ∧
      P.card = W.card + A.card + W.card by
    have hp : P.card = A.card * A.card := card_product A A
    unfold E
    omega
  unfold quads
  refine ⟨tri _ (·.1) (·.2.1) rfl
      (card_nbij' (fun (a, _, c, _) => (a, c)) (fun (a, c) => (a, a, c, c)) ?_ ?_ ?_ ?_)
      (card_nbij' (fun (a, b, c, d) => (b, a, c, d)) (fun (a, b, c, d) => (b, a, c, d)) ?_ ?_ ?_ ?_),
    tri _ (·.2.2.1) (·.2.2.2) rfl (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_))
      (card_nbij' (fun (a, b, c, d) => (a, b, d, c)) (fun (a, b, c, d) => (a, b, d, c)) ?_ ?_ ?_ ?_),
    tri _ (·.1) (·.2.2.1) rfl
      (card_nbij' (fun (a, b, _, _) => (a, b)) (fun (a, b) => (a, b, a, b)) ?_ ?_ ?_ ?_)
      (card_nbij' (fun (a, b, c, d) => (c, d, a, b)) (fun (a, b, c, d) => (c, d, a, b)) ?_ ?_ ?_ ?_),
    tri _ (·.2.1) (·.2.2.1) (congrArg card (Finset.ext ?_))
      (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)) rfl,
    tri _ (·.2.1) (·.2.2.2)
      (card_nbij' (fun (a, b, c, d) => (a, c, b, d)) (fun (a, b, c, d) => (a, c, b, d)) ?_ ?_ ?_ ?_)
      (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_))
      (card_nbij' (fun (a, b, c, d) => (a, c, d, b)) (fun (a, b, c, d) => (a, d, b, c)) ?_ ?_ ?_ ?_),
    tri _ (·.1) (·.2) rfl (card_nbij' Prod.fst (fun a => (a, a)) ?_ ?_ ?_ ?_)
      (card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_)⟩
  all_goals
    simp only [Set.MapsTo, Set.RightInvOn, Set.LeftInvOn, Prod.forall, Prod.mk.injEq,
      B, C, D, F, P, W, mem_coe, mem_filter, mem_product, mem_Z, Prod.swap,
      Nat.xor_left_comm, Nat.xor_comm]
    grind [Nat.eq_of_xor_eq_zero]
/-! ### The complement formula for the energy -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L766-L767 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L933-L951 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L958-L977 (via LTS Wiki)

def r (m x : ℕ) := ((range m).filter fun a => a ^^^ x < m).card

theorem cnt {k w m : ℕ} (hw : w < 2 ^ k) (hm : m ≤ 2 ^ k) :
    ((range (2 ^ k)).filter fun b => w ^^^ b < m).card = m := by
  conv_rhs => rw [← card_range m]
  apply card_nbij' (w ^^^ ·) (w ^^^ ·)
  all_goals intro a ha; simp_all
  exact xor_lt_two_pow hw (by omega)

theorem E_sum {k m : ℕ} (hm : m ≤ 2 ^ k) : E (range m) = ∑ x ∈ range (2 ^ k), r m x ^ 2 := by
  simp only [E, r, sq, ← card_product, ← card_sigma]
  apply card_nbij' (fun (a, b, c, _) => ⟨a ^^^ b, a, c⟩)
    (fun ⟨x, a, c⟩ => (a, a ^^^ x, c, c ^^^ x))
  · rintro ⟨a, b, c, d⟩ h
    simp [mem_Z] at h ⊢
    obtain ⟨ha, hb, hc, hd, h⟩ := h
    subst h
    refine ⟨xor_lt_two_pow (by omega) (by omega), ⟨ha, by simpa⟩, hc, by simpa [Nat.xor_comm] using hd⟩
  · rintro ⟨x, a, c⟩ h
    simp [mem_Z] at h ⊢
    simp [h, Nat.xor_comm x]
  · rintro ⟨a, b, c, d⟩ h
    obtain rfl : a ^^^ b ^^^ c = d := Nat.eq_of_xor_eq_zero (mem_Z.1 h).2.2.2.2
    simp [Nat.xor_comm]
  · rintro ⟨x, a, c⟩ _
    simp

theorem comp_r {k p q x : ℕ} (h : p + q = 2 ^ k) (hx : x < 2 ^ k) : r q x + p = q + r p x := by
  have hm : ∀ a < 2 ^ k, (2 ^ k - 1) ^^^ a = 2 ^ k - 1 - a := fun a ha => by
    simpa [-BitVec.allOnes_xor, Nat.mod_eq_of_lt ha] using
      congrArg BitVec.toNat (BitVec.allOnes_xor (x := BitVec.ofNat k a))
  have e : r q x = ((range (2 ^ k)).filter fun b => p ≤ b ∧ p ≤ b ^^^ x).card := by
    apply card_nbij' ((2 ^ k - 1) ^^^ ·) ((2 ^ k - 1) ^^^ ·)
    · intro a ha
      simp at ha ⊢
      rw [Nat.xor_assoc, hm a (by omega), hm (a ^^^ x) (by omega)]
      omega
    · intro b hb
      simp at hb ⊢
      rw [Nat.xor_assoc, hm b hb.1, hm _ (xor_lt_two_pow hb.1 hx)]
      omega
    all_goals intro a _; simp
  have h1 := cnt (k := k) (w := 0) (m := p) (Nat.two_pow_pos k) (by omega)
  have h2 := cnt hx (show p ≤ 2 ^ k by omega)
  simp only [Nat.zero_xor, Nat.xor_comm x] at h1 h2
  have h3 : r p x = ((range (2 ^ k)).filter fun b => b < p ∧ b ^^^ x < p).card := by
    unfold r
    congr 1
    ext a
    simp
    omega
  have h4 : ((range (2 ^ k)).filter fun b => p ≤ b ∧ p ≤ b ^^^ x).card
        + ((range (2 ^ k)).filter fun b => b < p).card
        + ((range (2 ^ k)).filter fun b => b ^^^ x < p).card
      = (range (2 ^ k)).card + ((range (2 ^ k)).filter fun b => b < p ∧ b ^^^ x < p).card := by
    simp only [card_filter, card_eq_sum_ones (range _), ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by split_ifs <;> omega
  rw [card_range, h1, h2, ← e, ← h3] at h4
  omega

theorem complement {k p q : ℕ} (h : p + q = 2 ^ k) :
    (E (range q) : ℤ) = E (range p) + 2 * ((q : ℤ) - p) * p ^ 2 + (p + q) * ((q : ℤ) - p) ^ 2 := by
  have hs : ∑ x ∈ range (2 ^ k), r p x = p ^ 2 := by
    simp only [r, card_filter]
    rw [sum_comm, sum_congr rfl fun a ha => (card_filter _ _).symm.trans
      (cnt (k := k) (by simp at ha; omega) (by omega)), sum_const, card_range, smul_eq_mul, sq]
  have hr : ∀ x ∈ range (2 ^ k), (r q x : ℤ) = r p x + ((q : ℤ) - p) := fun x hx => by
    have := comp_r h (mem_range.1 hx)
    omega
  rw [E_sum (k := k) (by omega), E_sum (k := k) (by omega)]
  push_cast
  rw [sum_congr rfl fun x hx => by rw [hr x hx, add_sq], sum_add_distrib, sum_add_distrib,
    ← sum_mul, ← mul_sum, sum_const, card_range, ← Nat.cast_sum, hs, ← h]
  push_cast [nsmul_eq_mul]
  ring

/-! ### The formula -/

theorem choose2 (n : ℕ) : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_succ', choose_one_right]
    push_cast
    linear_combination ih

theorem choose3 (n : ℕ) :
    (6 : ℤ) * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_succ']
    push_cast
    linear_combination 3 * choose2 n + ih

theorem quads_range_eq : ∀ k p : ℕ, p ≤ 2 ^ k → (quads (range p) : ℤ) = Fk k p := by
  intro k
  induction k with
  | zero =>
    intro p hp
    simp at hp
    interval_cases p <;> rfl
  | succ k ih =>
    intro p hp
    rw [Fk]
    split_ifs with h
    · exact ih p h
    · obtain ⟨q, hq⟩ := Nat.le.dest hp
      have hc := complement hq
      have bp := congrArg (Nat.cast : ℕ → ℤ) (bridge (range p))
      have bq := congrArg (Nat.cast : ℕ → ℤ) (bridge (range q))
      push_cast [card_range] at bp bq
      rw [show 2 ^ (k + 1) - p = q by omega, ← ih q (by rw [pow_succ] at hq; omega)]
      have h2 : 2 * (3 * (p.choose 3 : ℤ) - q * p.choose 2 + p * q.choose 2 - 3 * q.choose 3)
          = 24 * ((quads (range p) : ℤ) - quads (range q)) := by
        linear_combination choose3 p - q * choose2 p + p * choose2 q - choose3 q + hc + bp - bq
      omega

end QuadsProof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L1104-L1119 (via LTS Wiki)
open OMA.S_arxiv_2310_09695 QuadsProof Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09695.main := by
  intro n ℓ _
  have hF : (quads (range ℓ) : ℤ) = F ℓ := quads_range_eq ℓ ℓ Nat.lt_two_pow_self.le
  refine ⟨fun A _ hcard => ?_, hF⟩
  have h1 := E_le_range A
  have b1 := bridge A
  have b2 := bridge (range A.card)
  rw [card_range] at b2
  rw [hcard] at h1 b1 b2
  rw [← hF]
  exact_mod_cast (show quads A ≤ quads (range ℓ) by omega)
