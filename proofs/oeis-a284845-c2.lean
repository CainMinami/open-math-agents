import OMAStatements.S_oeis_a284845_c2

open OMA.S_oeis_a284845_c2 Finset Equiv
open scoped BigOperators
namespace Counting
noncomputable section
open scoped Classical

abbrev P (n : ℕ) := Perm (Fin (n+4))

/- 把最大标签置于位置 g，旧位置按原先的顺序跳过 g。 -/
def grow {m : ℕ} (p : Perm (Fin m)) (g : Fin (m+1)) : Perm (Fin (m+1)) :=
  Equiv.ofBijective (Fin.snoc (α := fun _ => Fin (m+1)) (fun i => g.succAbove (p i)) g)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp [Fin.succAbove_ne, Ne.symm (Fin.succAbove_ne _ _),
          Fin.succAbove_right_injective.eq_iff], rfl⟩)

@[simp] lemma old {m} (p : Perm (Fin m)) (g : Fin (m+1)) (i : Fin m) :
    grow p g i.castSucc = g.succAbove (p i) := by simp [grow]

@[simp] lemma fresh {m} (p : Perm (Fin m)) (g : Fin (m+1)) :
    grow p g (Fin.last m) = g := by simp [grow]

def insertion (m : ℕ) : (Perm (Fin m) × Fin (m+1)) ≃ Perm (Fin (m+1)) :=
  Equiv.ofBijective (fun x => grow x.1 x.2)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
      rintro ⟨p,g⟩ ⟨q,h⟩ (e : grow p g = grow q h)
      have : g = h := by simpa using DFunLike.congr_fun e (Fin.last m)
      subst h
      have : p = q := by
        ext i : 1
        exact Fin.succAbove_right_injective (p := g) (by
          simpa only [old] using DFunLike.congr_fun e i.castSucc)
      rw [this], by simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]⟩)

def pos {n} (p : P n) (i : ℕ) : Fin (n+4) := p (Fin.ofNat (n+4) i)

lemma at_lt {n} (p : P n) (i : ℕ) (hi : i < n+4) :
    pos p i = p ⟨i,hi⟩ := by
  unfold pos
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hi)

def line {n} (p : P n) (i : ℕ) := (pos p (i+4)).val = (pos p i).val + 1
def good {n} (p : P n) (s : Finset ℕ) := p 0 = 0 ∧ ∀ i ∈ s, line p i
def rooted (n : ℕ) (s : Finset ℕ) := univ.filter fun p : P n => good p s
def events (n i : ℕ) := univ.filter fun p : P n => edge n p i

lemma linear {n} (p : P n) (hp : p 0 = 0) (i : ℕ) (hi : i < n) :
    edge n p i ↔ line p i := by
  have hne : (p ⟨i+4, by omega⟩).val ≠ 0 := by
    intro h
    have he : (⟨i+4, by omega⟩ : Fin (n+4)) = 0 :=
      p.injective ((Fin.ext h).trans hp.symm)
    have hh : i+4 = 0 := congrArg Fin.val he
    omega
  unfold line edge
  rw [at_lt _ _ (by omega), at_lt _ _ (by omega)]
  rw [show (∃ h : i < n, p ⟨i+4, by omega⟩ = p ⟨i, by omega⟩ + 1) ↔ p ⟨i+4, by omega⟩ = p ⟨i, by omega⟩ + 1 from ⟨fun ⟨_,e⟩ => e, fun e => ⟨hi,e⟩⟩]
  rw [Fin.ext_iff, Fin.val_add_one]
  split
  · rename_i h; rw [h, Fin.val_last]; omega
  · rfl

def shift {n} (a : Fin (n+4)) : Perm (P n) where
  toFun p := p.trans (Equiv.addRight a)
  invFun p := p.trans (Equiv.addRight (-a))
  left_inv p := by ext x : 1; simp
  right_inv p := by ext x : 1; simp

/- 按标签 0 的位置分组。平移位置保持圆周相邻关系。 -/
lemma rotate {n} (s : Finset ℕ) (hs : s ⊆ range n) :
    #(s.inf (events n)) = (n+4) * #(rooted n s) := by
  rw [card_eq_sum_card_fiberwise (f := fun p : P n => p 0) (t := univ)
    (by intro p _; exact mem_univ _)]
  trans ∑ _ : Fin (n+4), #(rooted n s)
  · refine sum_congr rfl fun a _ => Eq.symm (card_equiv (shift a) ?_)
    intro p
    unfold rooted
    rw [mem_filter]
    simp only [mem_filter, mem_univ, true_and, good, mem_inf, events,
      shift, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.coe_addRight]
    rw [and_comm (a := ∀ i ∈ s, _)]
    simp only [add_eq_right]
    refine and_congr_right fun hp => forall_congr' fun i => forall_congr' fun hi => ?_
    rw [← linear p hp i (mem_range.mp (hs hi))]
    simp [edge, add_right_comm _ a (1 : Fin (n+4))]
  · simp

lemma pos_old {n} (p : P n) (g : Fin (n+5)) (i : ℕ) (hi : i < n+4) :
    pos (n := n+1) (grow p g) i = g.succAbove (pos p i) := by
  rw [at_lt _ i (by omega), at_lt p i hi]
  exact old p g ⟨i,hi⟩

lemma keep {n} (p : P n) (g : Fin (n+5)) (i : ℕ) (hi : i < n) :
    line (n := n+1) (grow p g) i ↔ line p i ∧ g ≠ (pos p i).succ := by
  unfold line
  rw [pos_old p g _ (by omega), pos_old p g _ (by omega)]
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Ne, Fin.ext_iff]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

lemma newest {n} (p : P n) (g : Fin (n+5)) :
    line (n := n+1) (grow p g) n ↔ g = (pos p n).succ := by
  unfold line
  rw [pos_old p g n (by omega), at_lt _ _ (by omega)]
  change (grow p g (Fin.last (n+4))).val = _ ↔ _
  rw [fresh]
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.ext_iff]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]
  all_goals omega

/- 位置 0 留给起始标签。每条指定边还禁止在它的两端之间插入。 -/
def blocked {n} (p : P n) (s : Finset ℕ) : Finset (Fin (n+5)) :=
  insert 0 (s.image fun i => (pos p i).succ)

lemma preserved {n} (p : P n) (g : Fin (n+5)) (s : Finset ℕ) (hs : s ⊆ range n) :
    good (n := n+1) (grow p g) s ↔ good p s ∧ g ∉ blocked p s := by
  have z : grow p g 0 = 0 ↔ p 0 = 0 ∧ g ≠ 0 := by
    change grow p g (0 : Fin (n+4)).castSucc = 0 ↔ _
    rw [old]
    by_cases h : g = 0
    · subst g; simp
    · simp [Fin.succAbove_eq_zero_iff h, h]
  simp only [good, z, blocked, mem_insert, mem_image]
  have k := fun i (hi : i ∈ s) => keep p g i (mem_range.mp (hs hi))
  grind

lemma count_step {n : ℕ} (s t : Finset ℕ) (G : P n → Finset (Fin (n+5))) (k : ℕ)
    (size : ∀ p, #(G p) = k)
    (ok : ∀ (p : P n) (g : Fin (n+5)),
      good (n := n+1) (grow p g) t ↔ good p s ∧ g ∈ G p) :
    #(rooted (n+1) t) = #(rooted n s) * k := by
  unfold rooted
  rw [card_filter, ← Fintype.sum_equiv (insertion (n+4))
    (fun x => if good (n := n+1) (grow x.1 x.2) t then (1 : ℕ) else 0) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  conv_rhs => rw [← smul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [ok]
  by_cases h : good p s
  · simp [h, size]
  · simp [h]

lemma distinct_pos {n} (p : P n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (e : (pos p i).succ = (pos p j).succ) : i = j := by
  rw [at_lt p i (by omega), at_lt p j (by omega)] at e
  exact congrArg Fin.val (p.injective (Fin.succ_injective _ e))

lemma free_step {n} (s : Finset ℕ) (hs : s ⊆ range n) :
    #(rooted (n+1) s) = #(rooted n s) * (n+4 - #s) := by
  apply count_step s s (fun p => (blocked p s)ᶜ)
  · intro p
    have inj : Set.InjOn (fun i => (pos p i).succ) ↑s :=
      fun i hi j hj => distinct_pos p (mem_range.mp (hs hi)).le (mem_range.mp (hs hj)).le
    rw [card_compl, Fintype.card_fin, blocked, card_insert_of_notMem (by simp),
      card_image_of_injOn inj]
    omega
  · intro p g
    rw [preserved p g s hs, mem_compl]

lemma forced_step {n} (s : Finset ℕ) (hs : s ⊆ range n) :
    #(rooted (n+1) (insert n s)) = #(rooted n s) := by
  conv_rhs => rw [← mul_one (#(rooted n s))]
  apply count_step s _ (fun p => {(pos p n).succ})
  · intro p; simp
  intro p g
  have avail : (pos p n).succ ∉ blocked p s := by
    simp only [blocked, mem_insert, mem_image]
    rintro (h | ⟨i,hi,e⟩)
    · exact Fin.succ_ne_zero _ h
    · exact (mem_range.mp (hs hi)).ne (distinct_pos p (mem_range.mp (hs hi)).le le_rfl e)
  have ins (q : P (n+1)) : good q (insert n s) ↔ good q s ∧ line q n := by
    simp only [good, forall_mem_insert]; tauto
  rw [ins, preserved p g s hs, newest, mem_singleton]
  grind

/- 如果新边必须出现，则插入位置唯一。否则可用位置数正好给出阶乘递推的因子。 -/
lemma count_rooted (n) (s : Finset ℕ) (hs : s ⊆ range n) :
    #(rooted n s) = (n+3 - #s).factorial := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := by simpa using hs
    subst s
    have h := rotate ∅ (n := 0) (by simp)
    simp [P, Fintype.card_perm, Nat.factorial] at h ⊢
    omega
  | succ n ih =>
    by_cases h : n ∈ s
    · have sub : s.erase n ⊆ range n := by
        intro i hi
        obtain ⟨hne, hm⟩ := mem_erase.mp hi
        have := mem_range.mp (hs hm)
        exact mem_range.mpr (by omega)
      have e := forced_step _ sub
      rw [insert_erase h, ih _ sub, card_erase_of_mem h] at e
      have := card_pos.mpr ⟨n,h⟩
      rw [e, show n+3-(#s-1) = n+1+3-#s by omega]
    · have sub : s ⊆ range n := by
        intro i hi
        have := mem_range.mp (hs hi)
        have : i ≠ n := by rintro rfl; contradiction
        exact mem_range.mpr (by omega)
      have le := card_le_card sub
      rw [card_range] at le
      rw [free_step _ sub, ih _ sub, show n+1+3-#s = (n+3-#s)+1 by omega,
        Nat.factorial_succ, mul_comm]

end
end Counting

open Counting

/- 对所有禁边用容斥原理，再按所选边数合并各项。 -/
theorem OMA.solution : type_of% @OMA.S_oeis_a284845_c2.main := by
  classical
  intro n _
  have eq : A284845 n = #((range n).inf fun i => (events n i)ᶜ) := by
    unfold A284845
    congr 1
    ext p
    simp [mem_inf, events]
  rw [eq, inclusion_exclusion_card_inf_compl]
  let f (j : ℕ) := (-1 : ℤ)^j * ((n+4 : ℕ) : ℤ) * ((n+3-j).factorial : ℤ)
  trans ∑ s ∈ (range n).powerset, f #s
  · refine sum_congr rfl fun s hs => ?_
    have sub := mem_powerset.mp hs
    rw [rotate s sub, count_rooted n s sub, Nat.cast_mul, ← mul_assoc]
  rw [sum_powerset_apply_card f, card_range, A277609, Nat.add_sub_cancel, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp [f]
  ring
