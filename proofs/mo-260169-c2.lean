import OMAStatements.S_mo_260169_c2

-- 两步邻域的估计思路来自 Bocheng Li 和 Qingzhong Ji 的
-- A linear algebraic proof of the Laplacian spread conjecture (arXiv:2607.03711)。
-- 在覆盖边情形，直接对两侧顶点之间的项配平方，余图可用无覆盖边的估计。
noncomputable section
open Finset
open scoped Classical
namespace PairEnergy

variable {n : ℕ}

def D (z : Fin n → ℝ) (i j : Fin n) := (z i - z j)^2

lemma flipD (z : Fin n → ℝ) (i j : Fin n) : D z i j = D z j i := sub_sq_comm ..

lemma posD (z : Fin n → ℝ) (i j : Fin n) : 0 ≤ D z i j := sq_nonneg _

lemma variance (z : Fin n → ℝ) (s : Finset (Fin n)) (c : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, D z i j) =
    2 * ((s.card : ℝ) * (∑ i ∈ s, (z i - c)^2) - (∑ i ∈ s, (z i - c))^2) := by
  have h (i j : Fin n) : D z i j =
      (z i - c)^2 + (z j - c)^2 - 2 * (z i - c) * (z j - c) := by unfold D; ring
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

lemma row (z : Fin n → ℝ) (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1)
    (a : Fin n) : ∑ i, D z a i = 1 + n * z a ^ 2 := by
  simp [D, sub_sq, sum_add_distrib, ← mul_sum, h, h']
  ring

lemma total (z : Fin n → ℝ) (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) :
    ∑ i, ∑ j, D z i j = 2 * (n : ℝ) := by
  simp [variance z univ 0, h, h']

abbrev Reln (n : ℕ) := Fin n → Fin n → Prop

def cost (A : Reln n) (z : Fin n → ℝ) (i j : Fin n) :=
  if A i j then D z i j else 0

def E (A : Reln n) (z : Fin n → ℝ) := ∑ i, ∑ j, cost A z i j

def near (A : Reln n) (i j : Fin n) := A i j ∨ ∃ k, A k i ∧ A k j

lemma nsymm {A : Reln n} (hs : ∀ i j, A i j ↔ A j i) {i j} (h : near A i j) : near A j i :=
  h.imp (hs i j).mp fun ⟨k, h₁, h₂⟩ => ⟨k, h₂, h₁⟩

def nb (A : Reln n) (i : Fin n) := univ.filter (A i)

def wt (A : Reln n) (z : Fin n → ℝ) (i j : Fin n) := (nb A i).card * cost A z i j

-- 对各邻域的方差不等式求和，每对顶点的重数等于公共邻居数。
lemma common (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (z : Fin n → ℝ) :
    (∑ i, ∑ j, ((nb A i ∩ nb A j).card : ℝ) * D z i j) ≤
    2 * (∑ i, ∑ j, wt A z i j) := by
  have h : (∑ i, ∑ j, ((nb A i ∩ nb A j).card : ℝ) * D z i j) =
      ∑ k, ∑ i ∈ nb A k, ∑ j ∈ nb A k, D z i j := by
    have en (i) : nb A i = univ.filter (A · i) := filter_congr fun j _ => hs i j
    conv_lhs => simp only [en]
    simp only [nb, ← filter_and, ← nsmul_eq_mul, ← sum_const, sum_filter, ite_sum_zero, ← ite_and]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  rw [h, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [variance z _ (z k)]
  have e : (∑ j, wt A z k j) = (nb A k).card * ∑ j ∈ nb A k, (z j - z k)^2 := by
    simp only [wt, cost, ← mul_sum, nb, sum_filter, flipD z k]
    rfl
  rw [e]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by norm_num)

lemma short (A : Reln n) (hs : ∀ i j, A i j ↔ A j i)
    (h : ∀ i j, A i j → ∃ k, ¬ A i k ∧ ¬ A j k) (z : Fin n → ℝ) :
    E (near A) z ≤ n * E A z := by
  have one (i j : Fin n) :
      cost (near A) z i j + (wt A z i j + wt A z j i) ≤
      n * cost A z i j + ((nb A i ∩ nb A j).card : ℝ) * D z i j := by
    have hd := posD z i j
    by_cases hij : A i j
    · obtain ⟨k, hi, hj⟩ := h i j hij
      have hu : (nb A i ∪ nb A j).card < n := by
        simpa using card_lt_univ_of_notMem (show k ∉ nb A i ∪ nb A j by simp [nb, hi, hj])
      have hc := card_union_add_card_inter (nb A i) (nb A j)
      have he : 1 + ((nb A i).card : ℝ) + (nb A j).card ≤
          n + ((nb A i ∩ nb A j).card : ℝ) := by exact_mod_cast (by omega :
            1 + (nb A i).card + (nb A j).card ≤ n + (nb A i ∩ nb A j).card)
      simp only [wt, cost, if_pos hij, if_pos ((hs i j).mp hij), if_pos (show near A i j from .inl hij),
        flipD z j i]
      linarith only [mul_le_mul_of_nonneg_right he hd]
    · simp only [wt, cost, if_neg hij, if_neg (mt (hs j i).mp hij), mul_zero, add_zero, zero_add]
      split_ifs with hn
      · obtain ⟨k, hk, hk'⟩ := hn.resolve_left hij
        exact le_mul_of_one_le_left hd (Nat.one_le_cast.mpr (card_pos.mpr ⟨k, by simp [nb, hs _ k, hk, hk']⟩))
      · positivity
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  simp only [sum_add_distrib, ← mul_sum] at hh
  rw [sum_comm (f := fun i j => wt A z j i)] at hh
  unfold E
  linarith only [hh, common A hs z]

-- X、Y 分别为只邻接覆盖边一个端点的其余顶点。单独保留两侧之间的差平方和。
def diff (z : Fin n → ℝ) (a b i : Fin n) := D z a i - D z b i

lemma cross (X Y : Finset (Fin n)) (z : Fin n → ℝ) (a b : Fin n) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧
      0 ≤ (n : ℝ) * (n * (p*q*D z a b) + q * (∑ i ∈ X, diff z a b i)
        - p * (∑ i ∈ Y, diff z a b i)) + ∑ i ∈ X, ∑ j ∈ Y, D z i j := by
  by_cases he : X.card + Y.card = 0
  · exact ⟨1, 0, by norm_num, le_rfl, add_zero _, by simp_all⟩
  let t : ℝ := ((X.card : ℝ) + Y.card)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨X.card * t, Y.card * t, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_mul]
    exact mul_inv_cancel₀ (mod_cast he)
  have one (i j : Fin n) :
      0 ≤ ((n : ℝ)*t)^2 * D z a b + n*t * diff z a b i
        - n*t * diff z a b j + D z i j := by
    unfold diff D
    linarith only [sq_nonneg ((z i - z j) - n*t*(z a - z b))]
  have H := sum_nonneg (s := X) fun i _ => sum_nonneg (s := Y) fun j _ => one i j
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at H
  linarith only [H]

def side (A : Reln n) (a b : Fin n) :=
  univ.filter fun i => i ≠ a ∧ i ≠ b ∧ ¬ A b i

lemma star (A : Reln n) (a b : Fin n) (hab : a ≠ b) (ha : A a b) (hb : A b a)
    (hd : ∀ i, A a i ∨ A b i) (z : Fin n → ℝ)
    (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) :
    (n : ℝ) * (1 + D z a b) ≤
      n * (∑ i, (cost A z a i + cost A z b i)) +
        ∑ i ∈ side A a b, ∑ j ∈ side A b a, D z i j := by
  obtain ⟨p, q, hp, hq, hpq, hc⟩ := cross (side A a b) (side A b a) z a b
  have one (i : Fin n) :
      p * D z a i + q * D z b i + (if i = a then p * D z a b else 0) +
      (if i = b then q * D z a b else 0) +
      q * (if i ∈ side A a b then diff z a b i else 0) -
      p * (if i ∈ side A b a then diff z a b i else 0) ≤
      cost A z a i + cost A z b i := by
    have e (u : ℝ) : p * u + q * u = u := by rw [← add_mul, hpq, one_mul]
    by_cases ia : i = a
    · subst i
      simp [side, cost, hab, hb, flipD z b a, show D z a a = 0 by simp [D]] <;>
        linarith only [e (D z a b)]
    by_cases ib : i = b
    · subst i
      simp [side, cost, hab.symm, ha, show D z b b = 0 by simp [D]] <;>
        linarith only [e (D z a b)]
    have := e (D z a i)
    have := e (D z b i)
    have := mul_nonneg hp (posD z b i)
    have := mul_nonneg hq (posD z a i)
    have h0 := hd i
    by_cases hj : A b i <;> by_cases hk : A a i <;>
      simp [side, cost, diff, ia, ib, hj, hk] at h0 ⊢ <;> linarith
  have hs := sum_le_sum (s := univ) fun i _ => one i
  simp [sum_add_distrib, ← mul_sum, row z h h'] at hs
  have hv : p*q*D z a b ≤ p * z a ^ 2 + q * z b ^ 2 := by
    obtain rfl := eq_sub_of_add_eq' hpq
    unfold D
    linarith only [sq_nonneg (p * z a + (1-p) * z b)]
  have hh : 1 + D z a b + (n : ℝ) * (p*q*D z a b) +
      q * (∑ i ∈ side A a b, diff z a b i) -
      p * (∑ i ∈ side A b a, diff z a b i) ≤
      ∑ i, (cost A z a i + cost A z b i) := by
    rw [sum_add_distrib]
    linarith only [hs, hpq, congrArg (fun r : ℝ => r * D z a b) hpq,
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)]
  linarith only [hc, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)]

def cut (A : Reln n) (s : Finset (Fin n)) : Reln n :=
  fun i j => i ∉ s ∧ j ∉ s ∧ A i j

lemma splitE (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (a b : Fin n)
    (hab : a ≠ b) (ha : A a b) (z : Fin n → ℝ) :
    E A z = E (cut A {a,b}) z + 2 * (∑ i, (cost A z a i + cost A z b i)) - 2 * D z a b := by
  have one (s : Finset (Fin n)) : E (cut A s) z = E A z - (∑ i ∈ s, ∑ j, cost A z i j)
      - (∑ i, ∑ j ∈ s, cost A z i j) + ∑ i ∈ s, ∑ j ∈ s, cost A z i j := by
    have h (i j : Fin n) : cost (cut A s) z i j = cost A z i j - (if i ∈ s then cost A z i j else 0)
        - (if j ∈ s then cost A z i j else 0)
        + (if i ∈ s then if j ∈ s then cost A z i j else 0 else 0) := by
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [cost, cut, hi, hj]
    simp only [E, h, sum_add_distrib, sum_sub_distrib, ← ite_sum_zero, sum_ite_mem, univ_inter]
  have cs (i j : Fin n) : cost A z i j = cost A z j i := by simp only [cost, hs i j, flipD z i j]
  have e : ∑ i, (cost A z i a + cost A z i b) = ∑ i, (cost A z a i + cost A z b i) :=
    sum_congr rfl fun i _ => by rw [cs i a, cs i b]
  have eab : cost A z a b = D z a b := if_pos ha
  have self (i : Fin n) : cost A z i i = 0 := by simp [cost, D]
  rw [one {a,b}]
  simp only [sum_pair hab, ← sum_add_distrib, e, cs b a, eab, self]
  ring

def block (X Y : Finset (Fin n)) (z : Fin n → ℝ) (i j : Fin n) :=
  if i ∈ X then (if j ∈ Y then D z i j else 0) else 0

lemma sum_block (X Y : Finset (Fin n)) (z : Fin n → ℝ) :
    (∑ i, ∑ j, block X Y z i j) = ∑ i ∈ X, ∑ j ∈ Y, D z i j := by
  simp only [block, ← ite_sum_zero, sum_ite_mem, univ_inter]

lemma cover (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (a b : Fin n) (z : Fin n → ℝ)
    (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) (hd : ∀ i, A a i ∨ A b i)
    (hsc : ∀ i j, cut A {a,b} i j ↔ cut A {a,b} j i) :
    E (near A) z + 2 * (∑ i ∈ side A a b, ∑ j ∈ side A b a, D z i j) ≤
      2 * (n : ℝ) + E (near (cut A {a,b})) z := by
  have aux (i j : Fin n) (hi : i ∈ side A a b) (hj : j ∈ side A b a) :
      near A i j → near (cut A {a,b}) i j := by
    simp only [side, mem_filter, mem_univ, true_and] at hi hj
    obtain ⟨ia, ib, hi⟩ := hi
    obtain ⟨jb, ja, hj⟩ := hj
    have hi' : i ∉ ({a,b} : Finset _) := by simp [ia, ib]
    have hj' : j ∉ ({a,b} : Finset _) := by simp [ja, jb]
    rintro (e | ⟨k, ki, kj⟩)
    · exact .inl ⟨hi', hj', e⟩
    · have hk : k ∉ ({a,b} : Finset _) := by
        rw [mem_insert, mem_singleton]
        rintro (rfl | rfl)
        exacts [hj kj, hi ki]
      exact .inr ⟨k, ⟨hk, hi', ki⟩, hk, hj', kj⟩
  have dis (i : Fin n) (hi : i ∈ side A a b) (hi' : i ∈ side A b a) : False :=
    (hd i).elim (mem_filter.mp hi').2.2.2 (mem_filter.mp hi).2.2.2
  have one (i j : Fin n) :
      cost (near A) z i j + block (side A a b) (side A b a) z i j
        + block (side A a b) (side A b a) z j i ≤ D z i j + cost (near (cut A {a,b})) z i j := by
    have h1 := aux i j
    have h2 : j ∈ side A a b → i ∈ side A b a → near A i j → near (cut A {a,b}) i j :=
      fun hj hi e => nsymm hsc (aux j i hj hi (nsymm hs e))
    have := dis i
    have := dis j
    have := posD z i j
    unfold block cost
    rw [flipD z j i]
    split_ifs <;> first | linarith | tauto
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => block _ _ z j i), sum_block, total z h h'] at hh
  unfold E
  linarith only [hh]

lemma two_steps (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (hl : ∀ i, ¬ A i i)
    (z : Fin n → ℝ) (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) :
    E (near A) z ≤ n * E A z := by
  by_cases hh : ∀ i j, A i j → ∃ k, ¬ A i k ∧ ¬ A j k
  · exact short A hs hh z
  push Not at hh
  obtain ⟨a, b, ha, hd⟩ := hh
  have hab : a ≠ b := by rintro rfl; exact hl a ha
  have dom (i) : A a i ∨ A b i := or_iff_not_imp_left.mpr (hd i)
  have hsc (i j) : cut A {a,b} i j ↔ cut A {a,b} j i := by
    simp only [cut, hs i j]; tauto
  have hc := short (cut A {a,b}) hsc (fun _ _ _ => ⟨a, by simp [cut]⟩) z
  rw [splitE A hs a b hab ha, mul_sub, mul_add]
  linarith only [hc, cover A hs a b z h h' dom hsc, star A a b hab ha ((hs a b).mp ha) dom z h h']

-- 两步能量未计入的非对角项，两个端点都在 far 中。
def far (A : Reln n) := univ.filter fun i => ∃ j, i ≠ j ∧ ¬ near A i j

lemma far_bound (A : Reln n) (hs : ∀ i j, A i j ↔ A j i) (hl : ∀ i, ¬ A i i)
    (z : Fin n → ℝ) (h : ∑ i, z i = 0) (h' : ∑ i, z i ^ 2 = 1) :
    2 * (n : ℝ) ≤ n * E A z + 2 * (far A).card := by
  have one (i j : Fin n) : D z i j ≤ cost (near A) z i j + block (far A) (far A) z i j := by
    by_cases e : i = j
    · subst j; simp [block, cost, D]
    by_cases hn : near A i j
    · simp only [cost, if_pos hn, le_add_iff_nonneg_right, block]
      split_ifs <;> simp [posD]
    have hi : i ∈ far A := mem_filter.mpr ⟨mem_univ _, j, e, hn⟩
    have hj : j ∈ far A := mem_filter.mpr ⟨mem_univ _, i, Ne.symm e, mt (nsymm hs) hn⟩
    simp [cost, hn, block, hi, hj]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  simp only [sum_add_distrib, sum_block, total z h h', variance z (far A) 0, sub_zero] at hh
  have hz : (∑ i ∈ far A, z i ^ 2) ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun i => sq_nonneg (z i)).trans_eq h'
  change 2 * (n : ℝ) ≤ E (near A) z + _ at hh
  linarith only [hh, two_steps A hs hl z h h', sq_nonneg (∑ i ∈ far A, z i),
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) (far A).card)]

lemma complementary (A B : Reln n) (hs : ∀ i j, A i j ↔ A j i)
    (hc : ∀ i j, i ≠ j → ¬ A i j → B i j) :
    (far A).card + (far B).card ≤ n := by
  have dis : Disjoint (far A) (far B) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j, ij, nj⟩ := (mem_filter.mp hi).2
    obtain ⟨k, ik, nk⟩ := (mem_filter.mp hi').2
    have bj := hc j i ij.symm (fun e => nj (.inl ((hs j i).mp e)))
    by_cases h : A i k
    · have jk : j ≠ k := by rintro rfl; exact nj (.inl h)
      have bk := hc j k jk (fun e => nj (.inr ⟨k, (hs i k).mp h, (hs j k).mp e⟩))
      exact nk (.inr ⟨j, bj, bk⟩)
    · exact nk (.inl (hc i k ik h))
  rw [← card_union_of_disjoint dis]
  simpa using card_le_univ (far A ∪ far B)

def small (f g : Fin n → ℝ) := ∑ i, ∑ j, min (D f i j) (D g i j)
def big (f g : Fin n → ℝ) := ∑ i, ∑ j, max (D f i j) (D g i j)

lemma lower (hn : 3 ≤ n) (f g : Fin n → ℝ)
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (hf' : ∑ i, f i ^ 2 = 1) (hg' : ∑ i, g i ^ 2 = 1) :
    2 ≤ small f g := by
  let A : Reln n := fun i j => i ≠ j ∧ D f i j ≤ D g i j
  let B : Reln n := fun i j => i ≠ j ∧ D g i j < D f i j
  have sa (i j) : A i j ↔ A j i := by
    simp only [A, flipD f i j, flipD g i j, ne_comm (a := i) (b := j)]
  have sb (i j) : B i j ↔ B j i := by
    simp only [B, flipD f i j, flipD g i j, ne_comm (a := i) (b := j)]
  have card : ((far A).card : ℝ) + (far B).card ≤ n := by
    exact_mod_cast complementary A B sa (fun i j e h => ⟨e, lt_of_not_ge fun h' => h ⟨e, h'⟩⟩)
  have he : small f g = E A f + E B g := by
    simp only [small, E, cost, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · simp [e, A, B, D]
    simp only [A, B, e, min_def, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> linarith
  rw [he]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ hn'
  linarith only [card, far_bound A sa (by simp [A]) f hf hf', far_bound B sb (by simp [B]) g hg hg']

lemma totals (f g : Fin n → ℝ)
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (hf' : ∑ i, f i ^ 2 = 1) (hg' : ∑ i, g i ^ 2 = 1) :
    small f g + big f g = 4 * (n : ℝ) := by
  unfold small big
  simp only [← sum_add_distrib, min_add_max]
  simp only [sum_add_distrib, total f hf hf', total g hg hg']
  ring

lemma ratio (hn : 3 ≤ n) (f g : Fin n → ℝ)
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (hf' : ∑ i, f i ^ 2 = 1) (hg' : ∑ i, g i ^ 2 = 1) :
    (1 : ℝ) / (2 * n - 1) ≤ small f g / big f g := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 2 * (n : ℝ) ≤ big f g := by
    rw [← total f hf hf']
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => le_max_left ..
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith only [totals f g hf hg hf' hg',
    mul_le_mul_of_nonneg_left (lower hn f g hf hg hf' hg') (Nat.cast_nonneg (α := ℝ) n)]

lemma sharp (hn : 3 ≤ n) (f g : Fin n → ℝ)
    (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (hf' : ∑ i, f i ^ 2 = 1) (hg' : ∑ i, g i ^ 2 = 1)
    (c : Fin n) (hc : f c = 0) (hconst : ∀ i j, i ≠ c → j ≠ c → g i = g j) :
    small f g / big f g = (1 : ℝ) / (2 * n - 1) := by
  let F (i j : Fin n) := if i = c then D f c j else 0
  have one (i j : Fin n) : min (D f i j) (D g i j) ≤ F i j + F j i := by
    by_cases hi : i = c
    · refine (min_le_left ..).trans ?_
      simp [F, hi, D]
    by_cases hj : j = c
    · refine (min_le_left ..).trans ?_
      simp [F, hi, hj, flipD f i]
    simp only [F, if_neg hi, if_neg hj, zero_add]
    exact (min_le_right _ _).trans (by simp [D, hconst i j hi hj])
  have sf : (∑ i, ∑ j, F i j) = 1 := by
    rw [sum_comm]
    simp [F, row f hf hf', hc]
  have hs : small f g = 2 := by
    refine le_antisymm ((sum_le_sum fun i _ => sum_le_sum fun j _ => one i j).trans_eq ?_)
      (lower hn f g hf hg hf' hg')
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => F j i), sf, one_add_one_eq_two]
  rw [show big f g = 2 * (2 * (n : ℝ) - 1) by linarith [totals f g hf hg hf' hg'], hs,
    div_mul_cancel_left₀ two_ne_zero, one_div]

lemma witness (hn : 3 ≤ n) :
    ∃ f g : Fin n → ℝ, (∑ i, f i) = 0 ∧ (∑ i, g i) = 0 ∧
        (∑ i, f i * g i) = 0 ∧
        (∑ i, f i ^ 2) = 1 ∧ (∑ i, g i ^ 2) = 1 ∧
        small f g / big f g = (1 : ℝ) / (2 * n - 1) := by
  obtain ⟨a, b, c, ab, ca, cb⟩ : ∃ a b c : Fin n, a ≠ b ∧ c ≠ a ∧ c ≠ b :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) * (n - 1) := mul_pos (by linarith) (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u^2 = 1 / 2 := ⟨_, Real.sq_sqrt (by norm_num)⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, (n : ℝ) * (n - 1) * v^2 = 1 :=
    ⟨√(1 / ((n : ℝ) * (n - 1))), by rw [Real.sq_sqrt (by positivity), mul_one_div_cancel hpos.ne']⟩
  let f := fun i : Fin n => (if i = a then u else 0) - (if i = b then u else 0)
  let g := fun i : Fin n => (if i = c then (n : ℝ) * v else 0) - v
  have hf : ∑ i, f i = 0 := by simp [f, sum_sub_distrib]
  have hg : ∑ i, g i = 0 := by simp [g, sum_sub_distrib]
  have hc : f c = 0 := by simp [f, ca, cb]
  have hfg : ∑ i, f i * g i = 0 := by
    simp [g, mul_sub, sum_sub_distrib, ← sum_mul, hf, hc]
  have hf' : ∑ i, f i ^ 2 = 1 := by
    simp [f, sub_sq, sum_add_distrib, sum_sub_distrib, ite_pow, ab.symm, hu]
    norm_num
  have hg' : ∑ i, g i ^ 2 = 1 := by
    simp [g, sub_sq, sum_add_distrib, sum_sub_distrib, ite_pow]
    linear_combination hv
  exact ⟨f, g, hf, hg, hfg, hf', hg', sharp hn f g hf hg hf' hg' c hc
    (fun i j hi hj => by simp [g, hi, hj])⟩

end PairEnergy
end

theorem OMA.solution : type_of% @OMA.S_mo_260169_c2.main := by
  exact fun n hn => ⟨fun f g hf hg _ hf' hg' => PairEnergy.ratio hn f g hf hg hf' hg',
    PairEnergy.witness hn⟩
