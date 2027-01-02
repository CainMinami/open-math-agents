import OMAStatements.S_arxiv_2012_13484_c2
open OMA.S_arxiv_2012_13484_c2 Finset
noncomputable section
abbrev Boxes (m : ℕ) := Fin 4 × Fin m
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
def first (i : Fin 2) : Fin 4 := if i = 0 then 0 else 1
/- 每区有 m 个箱子。玩家 0 先查区 0，玩家 1 先查区 1。
若首区出现对方钥匙，接着查对方的首区。否则分别查区 2 和区 3。
下表按区号给出访问次序，从 0 开始。 -/
def rankB (i : Fin 2) (x : Bool) : Fin 4 → Fin 4 :=
  if i = 0 then (if x then ![0,1,2,3] else ![0,2,1,3])
  else (if x then ![1,0,2,3] else ![2,0,3,1])

variable {m : ℕ}
def hit (i : Fin 2) (f : Fin 2 ↪ Boxes m) : Bool :=
  decide ((f (other i)).1 = first i)
def stamp (i : Fin 2) (f : Fin 2 ↪ Boxes m) (b : Boxes m) :=
  (rankB i (hit i f) b.1).val * m + b.2.val

lemma zeroB : ∀ i x b, rankB i x b = 0 ↔ b = first i := by decide
lemma injB : ∀ i x a b, rankB i x a = rankB i x b → a = b := by decide

def protocol (m : ℕ) : Plan 2 (Boxes m) where
  time := stamp
  bounded i f b := by
    simp only [Boxes, Fintype.card_prod, Fintype.card_fin, stamp]
    have := Nat.mul_le_mul_right m (show (rankB i (hit i f) b.1).val + 1 ≤ 4 by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  separate i f := by
    intro b c e
    unfold stamp at e
    have aux : ∀ u v : ℕ, u * m + b.2.val = v * m + c.2.val → u = v := by
      intro u v h
      rcases lt_trichotomy u v with l|l|l
      · have := Nat.mul_le_mul_right m l
        rw [Nat.succ_mul] at this
        omega
      · exact l
      · have := Nat.mul_le_mul_right m l
        rw [Nat.succ_mul] at this
        omega
    have h := injB i (hit i f) b.1 c.1 (Fin.ext (aux _ _ e))
    rw [h] at e
    exact Prod.ext h (Fin.ext (by omega))
  localChoice i f g a h b := by
    by_cases ha : a < m
    · have small : ∀ u : Fin 2 ↪ Boxes m, stamp i u b = a ↔ b.1 = first i ∧ b.2.val = a := by
        intro u
        unfold stamp
        rw [← zeroB i (hit i u)]
        by_cases z : rankB i (hit i u) b.1 = 0
        · simp [z]
        · have := Nat.mul_le_mul_right m (show 1 ≤ (rankB i (hit i u) b.1).val by omega)
          simp only [one_mul] at this
          omega
      rw [small, small]
    · have early : ∀ c : Boxes m, c.1 = first i → stamp i f c < a := by
        intro c hc
        simp [stamp, (zeroB i (hit i f) c.1).mpr hc]
        omega
      have eq : hit i f = hit i g := by
        unfold hit
        apply decide_eq_decide.mpr
        constructor
        · intro e
          rwa [← h (other i) (Or.inl (early _ e))]
        · intro e
          rwa [h (other i) (Or.inr (early _ e))]
      simp only [stamp, eq]

/- 前四种区号组合无需改变路线。第五种组合中，两人都在首区
发现对方的钥匙，随后互换搜索区域。每种组合有 m² 个不同摆放。 -/
def zones : Fin 5 → Fin 2 → Fin 4 :=
  ![![0,1], ![0,3], ![2,1], ![2,3], ![1,0]]
lemma distinctZ : ∀ k i j, zones k i = zones k j → i = j := by decide
lemma uniqueZ : ∀ k l, zones k 0 = zones l 0 → zones k 1 = zones l 1 → k = l := by decide
lemma fastZ : ∀ k i, (rankB i (decide (zones k (other i) = first i)) (zones k i)).val ≤ 1 := by decide

abbrev Sample (m : ℕ) := Fin 5 × (Fin 2 → Fin m)
def place (s : Sample m) : Fin 2 ↪ Boxes m :=
  ⟨fun i => (zones s.1 i, s.2 i), fun i j e => distinctZ s.1 i j (congrArg Prod.fst e)⟩

lemma place_inj : Function.Injective (@place m) := by
  intro s t e
  have h (i : Fin 2) : (zones s.1 i, s.2 i) = (zones t.1 i, t.2 i) :=
    DFunLike.congr_fun e i
  exact Prod.ext (uniqueZ _ _ (congrArg Prod.fst (h 0)) (congrArg Prod.fst (h 1)))
    (funext fun i => congrArg Prod.snd (h i))

lemma excluded (hm : 0 < m) (label : Fin 2 ↪ Boxes m) :
    ¬ keyZero (protocol m) label := by
  intro h
  have seen (k : Fin 5) : ∃ i, zones k i = (label 0).1 := by
    let f := place (m := m) (k, fun _ => ⟨0, hm⟩)
    obtain ⟨z,r⟩ := h 0 f
    by_cases e : (protocol m).time 0 f (f 0) = 0
    · exact ⟨0, congrArg Prod.fst ((protocol m).separate 0 f (e.trans z.symm))⟩
    obtain ⟨j,hj,_⟩ := r (label 0) (by omega)
    exact ⟨j, congrArg Prod.fst hj⟩
  obtain ⟨i, hi⟩ := seen 0
  obtain ⟨j, hj⟩ := seen 3
  exact (show ∀ i j, zones 0 i ≠ zones 3 j by decide) i j (hi.trans hj.symm)

lemma countWins (a : ℕ) (ha : 2*m ≤ a) :
    5*m^2 ≤ (univ.filter (fun f : Fin 2 ↪ Boxes m => winners (protocol m) f a = 2)).card := by
  have hc : Fintype.card (Sample m) = 5*m^2 := by
    simp [Sample]
  rw [← hc, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun s : Sample m => ⟨place s, ?_⟩)
    (fun s t e => place_inj (congrArg Subtype.val e))
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have win (i : Fin 2) : (protocol m).time i (place s) (place s i) < a := by
    have := Nat.mul_le_mul_right m (fastZ s.1 i)
    rw [one_mul] at this
    change (rankB i (decide (zones s.1 (other i) = first i)) (zones s.1 i)).val * m +
      (s.2 i).val < a
    omega
  simp [winners, win]

lemma sizeB (m : ℕ) : Fintype.card (Boxes m) = 4*m := by
  simp [Boxes]

lemma massBound (hm : 0 < m) (a : ℕ) (ha : 2*m ≤ a) :
    (5:ℝ)/16 ≤ mass (protocol m) a 2 := by
  unfold mass
  have den : Fintype.card (Fin 2 ↪ Boxes m) = (4*m-1)*(4*m) := by
    rw [Fintype.card_embedding_eq, sizeB, Fintype.card_fin]
    simp [Nat.descFactorial]
  rw [den, le_div_iff₀ (by have : 0 < 4*m-1 := (by omega); positivity)]
  have bd : (4*m-1)*(4*m) ≤ 16*m^2 := by
    calc
      _ ≤ (4*m)*(4*m) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = _ := by ring
  have br : (((4*m-1)*(4*m) : ℕ) : ℝ) ≤ 16*(m:ℝ)^2 := by exact_mod_cast bd
  refine le_trans ?_ (Nat.cast_le.mpr (countWins a ha) : ((5*m^2 : ℕ) : ℝ) ≤ _)
  push_cast
  push_cast at br
  linarith

lemma randBound (hm : 0 < m) (a : ℕ) (ha : 10*a ≤ 21*m) :
    randomMass (4*m) 2 a 2 ≤ (21/40:ℝ)^2 := by
  have h : (a:ℝ) / (4*m:ℕ) ≤ 21/40 := by
    rw [div_le_iff₀ (by positivity)]
    have hr : 10*(a:ℝ) ≤ 21*m := by exact_mod_cast ha
    push_cast
    linarith
  simpa [randomMass] using pow_le_pow_left₀ (by positivity) h 2

/- 取 m = 10k。在 20k ≤ a < 21k 上，双赢概率至少为 5/16，
随机策略的双赢概率至多为 (21/40)²。仅累加这一列即可。 -/
lemma gap (k : ℕ) (hk : 0 < k) : (1:ℝ)/4000 ≤ error (protocol (10*k)) := by
  unfold error
  rw [sizeB]
  let d (a w : ℕ) := |mass (protocol (10*k)) a w - randomMass (4*(10*k)) 2 a w|
  let u := Ico (20*k) (21*k)
  have sub : u ⊆ Icc 1 (4*(10*k)) := by
    intro a h
    obtain ⟨l,r⟩ := mem_Ico.mp h
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have cu : u.card = k := by simp only [u, Nat.card_Ico]; omega
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _a ∈ u, (3:ℝ)/100 := by
      rw [sum_const, cu, nsmul_eq_mul]
      push_cast
      linarith
    _ ≤ ∑ a ∈ u, ∑ w ∈ range (2+1), d a w := by
      refine sum_le_sum fun a h => ?_
      obtain ⟨l,r⟩ := mem_Ico.mp h
      refine le_trans ?_ (single_le_sum (f := d a) (fun w _ => abs_nonneg _) (show 2 ∈ range (2+1) by decide))
      apply le_trans _ (le_abs_self _)
      have b := massBound (m := 10*k) (by omega) a (by omega)
      have c := randBound (m := 10*k) (by omega) a (by omega)
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun a _ _ => sum_nonneg fun w _ => abs_nonneg _

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_13484_c2.main) := by
  intro h
  obtain ⟨δ, hd, hδ⟩ := h.2 (1/4000) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (2/δ)
  have pos : (0:ℝ) < k := lt_trans (by positivity) hk
  have kp : 0 < k := by exact_mod_cast pos
  have ratio : (2:ℝ) / Fintype.card (Boxes (10*k)) < δ := by
    rw [sizeB, div_lt_iff₀ (by positivity)]
    push_cast
    have := (div_lt_iff₀ hd).mp hk
    linarith
  exact (gap k kp).not_gt (hδ 2 (Boxes (10*k)) (by decide) (by rw [sizeB]; omega)
    (by simpa using ratio) (protocol _) (excluded (by omega)))
