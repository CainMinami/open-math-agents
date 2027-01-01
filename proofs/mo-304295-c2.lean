import OMAStatements.S_mo_304295_c2

open OMA.S_mo_304295_c2 Finset Filter Asymptotics
open scoped Classical Topology

namespace APCount

variable {t n x a d l : ℕ} {U B S : Finset ℕ} {P : Finset (Finset ℕ)}

lemma mem_parts : P ∈ parts t U ↔
    (∀ C ∈ P, C ⊆ U) ∧ (∀ C ∈ P, IsBlock t C) ∧
    ∀ y ∈ U, ∃! C, C ∈ P ∧ y ∈ C := by
  simp only [parts, mem_filter, mem_powerset, subset_iff]

lemma mem_choices : B ∈ choices t U x ↔ B ⊆ U ∧ IsBlock t B ∧ x ∈ B := by
  simp [choices]

lemma empty_count (ht : 3 ≤ t) : count t ∅ = 1 := by
  have h : parts t ∅ = {∅} := by
    ext P
    rw [mem_parts, mem_singleton]
    constructor
    · rintro ⟨hs, hb, -⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro C hC
      have h := (hb C hC).1
      have he : C = ∅ := by simpa using hs C hC
      simp [he] at h
      omega
    · rintro rfl
      simp
  simp [count, h]

lemma insert_part (hB : B ∈ choices t U x) (hP : P ∈ parts t (U \ B)) :
    insert B P ∈ parts t U := by
  obtain ⟨hs, hb, hx⟩ := mem_choices.mp hB
  obtain ⟨hp, hq, hr⟩ := mem_parts.mp hP
  refine mem_parts.mpr ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases mem_insert.mp hC with rfl | hc
    · exact hs
    · exact (hp C hc).trans sdiff_subset
  · simpa using And.intro hb hq
  intro y hy
  by_cases h : y ∈ B
  · refine ⟨B, ⟨mem_insert_self .., h⟩, ?_⟩
    rintro C ⟨hc, hyc⟩
    exact (mem_insert.mp hc).resolve_right fun hc' => (mem_sdiff.mp (hp C hc' hyc)).2 h
  · obtain ⟨D, ⟨hd, hyd⟩, hu⟩ := hr y (mem_sdiff.mpr ⟨hy, h⟩)
    refine ⟨D, ⟨mem_insert_of_mem hd, hyd⟩, ?_⟩
    rintro C ⟨hc, hyc⟩
    exact hu C ⟨(mem_insert.mp hc).resolve_left (by rintro rfl; contradiction), hyc⟩

lemma erase_part (hP : P ∈ parts t U) (hB : B ∈ P) :
    P.erase B ∈ parts t (U \ B) := by
  obtain ⟨hp, hq, hr⟩ := mem_parts.mp hP
  refine mem_parts.mpr ⟨?_, fun C hc => hq C (mem_erase.mp hc).2, ?_⟩
  · intro C hc y hy
    obtain ⟨hne, hc'⟩ := mem_erase.mp hc
    have h := hp C hc' hy
    exact mem_sdiff.mpr ⟨h, fun hyb => hne ((hr y h).unique ⟨hc', hy⟩ ⟨hB, hyb⟩)⟩
  intro y hy
  obtain ⟨hy', hn⟩ := mem_sdiff.mp hy
  obtain ⟨C, ⟨hc, hyc⟩, hu⟩ := hr y hy'
  exact ⟨C, ⟨mem_erase.mpr ⟨by rintro rfl; contradiction, hc⟩, hyc⟩,
    fun D hd => hu D ⟨(mem_erase.mp hd.1).2, hd.2⟩⟩

lemma drop_insert (hB : B ∈ choices t U x) (hP : P ∈ parts t (U \ B)) :
    (insert B P).erase B = P := by
  apply erase_insert
  intro h
  have hx := (mem_choices.mp hB).2.2
  exact (mem_sdiff.mp ((mem_parts.mp hP).1 B h hx)).2 hx

/- 插入或删除含 x 的唯一块，在无序划分与依赖对之间建立双射。 -/
lemma recur (t : ℕ) (hx : x ∈ U) :
    count t U = ∑ C ∈ choices t U x, count t (U \ C) := by
  unfold count
  symm
  rw [← card_sigma]
  refine card_bij (fun z _ => insert z.1 z.2) ?_ ?_ ?_
  · intro z hz
    exact insert_part (mem_sigma.mp hz).1 (mem_sigma.mp hz).2
  · rintro ⟨C,Q⟩ h₁ ⟨D,R⟩ h₂ he
    obtain ⟨hc,hq⟩ := mem_sigma.mp h₁
    obtain ⟨hd,hr⟩ := mem_sigma.mp h₂
    change insert C Q = insert D R at he
    have e : C = D := ((mem_parts.mp (insert_part hc hq)).2.2 x hx).unique
      ⟨mem_insert_self .., (mem_choices.mp hc).2.2⟩
      ⟨by rw [he]; exact mem_insert_self .., (mem_choices.mp hd).2.2⟩
    subst D
    have eq := congrArg (fun V : Finset (Finset ℕ) => V.erase C) he
    change (insert C Q).erase C = (insert C R).erase C at eq
    rw [drop_insert hc hq, drop_insert hd hr] at eq
    change Q = R at eq
    subst R
    rfl
  · intro Q hq
    obtain ⟨hs,hb,hu⟩ := mem_parts.mp hq
    obtain ⟨C, ⟨hc, hxc⟩, -⟩ := hu x hx
    exact ⟨⟨C, Q.erase C⟩, mem_sigma.mpr
      ⟨mem_choices.mpr ⟨hs C hc, hb C hc, hxc⟩, erase_part hq hc⟩, insert_erase hc⟩

set_option maxHeartbeats 600000 in
lemma branch {D : Finset ℕ} {f : ℕ → Finset ℕ} {b : ℕ}
    (hx : x ∈ U) (hf : Set.InjOn f ↑D)
    (hc : ∀ i ∈ D, f i ∈ choices t U x)
    (hb : ∀ i ∈ D, b ≤ count t (U \ f i)) :
    D.card * b ≤ count t U := by
  rw [recur t hx]
  have h : D.image f ⊆ choices t U x := image_subset_iff.mpr hc
  calc
    _ = ∑ _i ∈ D, b := by simp
    _ ≤ ∑ i ∈ D, count t (U \ f i) := by apply sum_le_sum; exact hb
    _ = ∑ C ∈ D.image f, count t (U \ C) := by rw [sum_image hf]
    _ ≤ _ := by apply sum_le_sum_of_subset h

lemma extend (ht : 3 ≤ t) (hs : B ⊆ U) (hb : IsBlock t B) :
    count t (U \ B) ≤ count t U := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card from lt_of_lt_of_le (by omega) hb.1)
  rw [recur t (hs hx)]
  exact single_le_sum (f := fun C => count t (U \ C)) (fun _ _ => Nat.zero_le _)
    (mem_choices.mpr ⟨hs,hb,hx⟩)

lemma mem_prog : x ∈ progression a d l ↔ ∃ i < l, a + i * d = x := by
  simp [progression]

lemma prog_card (a l : ℕ) (hd : 0 < d) : (progression a d l).card = l := by
  unfold progression
  rw [card_image_of_injective, card_range]
  exact fun _ _ he => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)

lemma block (a : ℕ) (hd : 0 < d) (hl : t ≤ l) : IsBlock t (progression a d l) := by
  unfold IsBlock
  rw [prog_card a l hd]
  exact ⟨hl, a, d, hd, rfl⟩

lemma num_choices (ht : 3 ≤ t) (hs : U ⊆ range n) (hu : U.Nonempty) :
    (choices t U (U.min' hu)).card ≤ (n + 1)^2 := by
  let x := U.min' hu
  let V := range (n+1) ×ˢ range (n+1)
  have hh : choices t U x ⊆ V.image (fun z => progression x z.1 z.2) := by
    intro C hc
    obtain ⟨hC, ⟨hl,a,d,hd,he⟩,hx⟩ := mem_choices.mp hc
    have ha : a ∈ C := by
      rw [he]
      exact mem_prog.mpr ⟨0, by omega, by simp⟩
    have hxa : x ≤ a := min'_le _ _ (hC ha)
    rw [he] at hx
    obtain ⟨i, -, hi⟩ := mem_prog.mp hx
    have hax : a = x := by omega
    subst a
    have h1 : x + d ∈ C := by
      rw [he]
      exact mem_prog.mpr ⟨1, by omega, by simp⟩
    have h2 := mem_range.mp (hs (hC h1))
    have h3 := card_le_card (hC.trans hs)
    rw [card_range] at h3
    exact mem_image.mpr ⟨(d,C.card), mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩, he.symm⟩
  exact (card_le_card hh).trans (card_image_le.trans (by simp [V, sq]))

lemma upper (ht : 3 ≤ t) (hs : U ⊆ range n) :
    count t U ≤ ((n + 1)^2)^(U.card / t) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · simp [empty_count ht]
    let x := U.min' hu
    rw [recur t (min'_mem U hu)]
    by_cases h : U.card < t
    · have he : choices t U x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro C hc
        obtain ⟨hC,hb,-⟩ := mem_choices.mp hc
        exact h.not_ge (hb.1.trans (card_le_card hC))
      rw [he, sum_empty]
      exact Nat.zero_le _
    have ht' : 0 < t := by omega
    have hq : 1 ≤ U.card / t := (Nat.le_div_iff_mul_le ht').mpr (by omega)
    let b := (n+1)^2
    calc
      _ ≤ (choices t U x).card • (b^(U.card / t - 1)) := by
        apply sum_le_card_nsmul
        intro C hc
        obtain ⟨hC,hb,-⟩ := mem_choices.mp hc
        have hh := card_sdiff_add_card_eq_card hC
        have hl := hb.1
        have hlt : U \ C ⊂ U := ssubset_iff_of_subset sdiff_subset |>.mpr
          ⟨x, min'_mem _ hu, fun h' => (mem_sdiff.mp h').2 (mem_choices.mp hc).2.2⟩
        refine (ih _ hlt (sdiff_subset.trans hs)).trans ?_
        apply Nat.pow_le_pow_right (by positivity)
        have hd := Nat.div_mul_le_self (U \ C).card t
        have hq' : (U \ C).card / t + 1 ≤ U.card / t := by
          rw [Nat.le_div_iff_mul_le ht', add_mul, one_mul]
          omega
        grind
      _ ≤ b * b^(U.card / t - 1) := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (num_choices ht hs hu)
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hq]

lemma interval_mem : x ∈ progression a 1 l ↔ a ≤ x ∧ x < a + l := by
  simp only [mem_prog, mul_one]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨x-a, by omega, by omega⟩

lemma pad (ht : 3 ≤ t) {m : ℕ} (hn : m + t ≤ n) :
    count t (range m) ≤ count t (range n) := by
  have hs : progression m 1 (n-m) ⊆ range n := by
    intro y hy
    rw [interval_mem] at hy
    exact mem_range.mpr (by omega)
  have he : range n \ progression m 1 (n-m) = range m := by
    ext y
    simp only [Finset.mem_sdiff, mem_range, interval_mem]
    omega
  rw [← he]
  exact extend ht hs (block _ (by decide) (by omega))

/- 每段长 3t，可在 t 个不同的位置切成两个长度至少为 t 的区间。 -/
lemma intervals (ht : 3 ≤ t) (r : ℕ) (hn : t + 3*t*r ≤ n) :
    t^r ≤ count t (range n) := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero, ← empty_count ht, ← range_zero]
    apply pad ht
    omega
  | succ r ih =>
    rw [Nat.mul_succ] at hn
    let m := n - 3*t
    have hm : m + 3*t = n := by unfold m; omega
    let f := fun i => progression m 1 (t+i)
    have hf : Set.InjOn f ↑(range t) := by
      intro i _ j _ h
      have hh := congrArg Finset.card h
      simp only [f, prog_card _ _ Nat.one_pos] at hh
      omega
    have hc : ∀ i ∈ range t, f i ∈ choices t (range n) m := by
      intro i hi
      rw [mem_range] at hi
      refine mem_choices.mpr ⟨?_, block _ Nat.one_pos (by omega), interval_mem.mpr (by omega)⟩
      intro y hy
      have := interval_mem.mp hy
      exact mem_range.mpr (by omega)
    rw [pow_succ']
    have h := branch (b := t^r) (mem_range.mpr (show m < n by omega)) hf hc
    rw [card_range] at h
    apply h
    intro i hi
    rw [mem_range] at hi
    let z := m + (t+i)
    have hz : z + t ≤ n := by unfold z; omega
    have hs : progression z 1 (n-z) ⊆ range n \ f i := by
      intro y hy
      rw [interval_mem] at hy
      simp only [Finset.mem_sdiff, mem_range, f, interval_mem]
      unfold z at *
      omega
    have he : (range n \ f i) \ progression z 1 (n-z) = range m := by
      ext y
      simp only [Finset.mem_sdiff, mem_range, f, interval_mem]
      unfold z at *
      omega
    refine le_trans ?_ (extend ht hs (block _ Nat.one_pos (by omega)))
    rw [he]
    exact ih (by omega)

variable {m k i j : ℕ}

/- 把长 m·r 的区间排成 r 行，每行只保留列号属于 S 的元素。 -/
def grid (m r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range (m*r)).filter fun y => y % m ∈ S

lemma grid_mem (hm : 0 < m) {r : ℕ} :
    x ∈ grid m r S ↔ x / m < r ∧ x % m ∈ S := by
  simp [grid, Nat.div_lt_iff_lt_mul hm, Nat.mul_comm r m]

lemma grid_full (hm : 0 < m) :
    grid m t (range m) = range (m*t) := by
  ext y
  simp [grid, Nat.mod_lt y hm]

lemma grid_diff (m t : ℕ) (S B : Finset ℕ) :
    grid m t (S \ B) = grid m t S \ grid m t B := by
  ext y
  simp only [grid, mem_filter, Finset.mem_sdiff]
  tauto

lemma grid_one (hs : S ⊆ range m) : grid m 1 S = S := by
  ext y
  simp only [grid, mul_one, mem_filter, mem_range]
  constructor
  · rintro ⟨hy,h⟩
    rwa [Nat.mod_eq_of_lt hy] at h
  · intro h
    have hy := mem_range.mp (hs h)
    exact ⟨hy, by rwa [Nat.mod_eq_of_lt hy]⟩

lemma grid_col (hx : x < m) :
    grid m t {x} = progression x m t := by
  have hm : 0 < m := by omega
  ext y
  rw [grid_mem hm, mem_singleton, mem_prog]
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨y/m, hy, by rw [← h, mul_comm, Nat.mod_add_div]⟩
  · rintro ⟨i,hi,rfl⟩
    rw [mul_comm i, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hx,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, zero_add]
    exact ⟨hi,rfl⟩

lemma grid_base (ht : 3 ≤ t) (hs : S ⊆ range m) : 1 ≤ count t (grid m t S) := by
  induction S using Finset.induction_on with
  | empty => simp [grid, empty_count ht]
  | @insert y S hy ih =>
    have h := mem_range.mp (hs (mem_insert_self y S))
    have he : grid m t (insert y S) \ progression y m t = grid m t S := by
      rw [← grid_col h, ← grid_diff]
      congr 1
      ext z
      simp only [Finset.mem_sdiff, mem_insert, mem_singleton]
      grind
    have hb : progression y m t ⊆ grid m t (insert y S) := by
      rw [← grid_col h]
      intro z hz
      simp only [grid, mem_filter, mem_singleton, mem_insert] at *
      exact ⟨hz.1, Or.inl hz.2⟩
    have hh := extend ht hb (block _ (by omega) le_rfl)
    rw [he] at hh
    exact (ih (subset_insert _ _ |>.trans hs)).trans hh

lemma row_mem (hm : 0 < m) (hs : progression a d t ⊆ range m) :
    x ∈ progression (j*m+a) d t ↔ x/m = j ∧ x%m ∈ progression a d t := by
  rw [mem_prog]
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h : a + u*d ∈ progression a d t := mem_prog.mpr ⟨u,hu,rfl⟩
    have hlt := mem_range.mp (hs h)
    rw [add_assoc, add_comm (j*m), mul_comm j, Nat.add_mul_div_left _ _ hm,
      Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_add]
    exact ⟨rfl,h⟩
  · rintro ⟨hx,h⟩
    obtain ⟨u,hu,he⟩ := mem_prog.mp h
    exact ⟨u,hu,by rw [add_assoc,he,← hx,mul_comm, Nat.div_add_mod]⟩

/- 首行的块已选定。在其余各行插入同一个块的平移副本。 -/
lemma grid_lift (ht : 3 ≤ t) (hm : 0 < m) (hs : S ⊆ range m)
    (hd : 0 < d) (hb : progression a d t ⊆ S) :
    count t (grid m t (S \ progression a d t)) ≤
      count t (grid m t S \ progression a d t) := by
  let B := progression a d t
  have h : ∀ r : ℕ, 1 ≤ r → r ≤ t →
      count t (grid m t S \ grid m r B) ≤ count t (grid m t S \ B) := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro hr hrt
      by_cases hz : r = 0
      · subst r
        rw [grid_one (hb.trans hs)]
      let R := progression (r*m+a) d t
      have hR : R ⊆ grid m t S \ grid m r B := by
        intro y hy
        obtain ⟨h1,h2⟩ := (row_mem hm (hb.trans hs)).mp hy
        rw [Finset.mem_sdiff, grid_mem hm, grid_mem hm]
        exact ⟨⟨by omega, hb h2⟩, fun hn => (by omega : ¬ y/m < r) hn.1⟩
      have he : grid m t S \ grid m (r+1) B = (grid m t S \ grid m r B) \ R := by
        ext y
        simp only [Finset.mem_sdiff, grid_mem hm, R, row_mem hm (hb.trans hs), B]
        grind
      rw [he]
      exact (extend ht hR (block _ hd le_rfl)).trans (ih (by omega) (by omega))
  rw [grid_diff]
  exact h t (by omega) le_rfl

/- 对固定起点，每个已占位置至多排除 t 个公差。
候选公差不小于 k，保证后续起点仍然可用。 -/
lemma slopes (ht : 3 ≤ t) (hi : i < k) (hw : 4*t^3*k ≤ m)
    (hsize : (range m \ S).card ≤ i*t) (hmem : i ∈ S) :
    ∃ D : Finset ℕ, k ≤ D.card ∧
      ∀ d ∈ D, k ≤ d ∧ progression i d t ⊆ S := by
  let L := k + 2*(k*t*t)
  let bad := ((range m \ S) ×ˢ range t).image (fun p => (p.1 - i) / p.2)
  have hb : bad.card ≤ k*t*t := by
    refine card_image_le.trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right t (hsize.trans (Nat.mul_le_mul_right t hi.le))
  have hkt : k ≤ k*t := Nat.le_mul_of_pos_right _ (by omega)
  have hkt' : k*t ≤ k*t*t := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨Ico k L \ bad, ?_, ?_⟩
  · have he := card_le_card (show Ico k L ⊆ (Ico k L \ bad) ∪ bad by
      intro y hy
      by_cases h : y ∈ bad
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩))
    have hh := he.trans (card_union_le _ _)
    rw [Nat.card_Ico] at hh
    unfold L at *
    omega
  intro d hd
  obtain ⟨hd',hne⟩ := mem_sdiff.mp hd
  obtain ⟨hkd,hdl⟩ := mem_Ico.mp hd'
  refine ⟨hkd, ?_⟩
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_prog.mp hy
  by_cases hz : j = 0
  · simpa [hz] using hmem
  have hwidth : i + j*d < m := by
    have hz' : k*t*t ≤ k*t*t*t := Nat.le_mul_of_pos_right _ (by omega)
    calc
      _ < k + t*L := Nat.add_lt_add_of_lt_of_le hi (Nat.mul_le_mul hj.le hdl.le)
      _ = k + k*t + 2*(k*t*t*t) := by unfold L; ring
      _ ≤ 4*(k*t*t*t) := by omega
      _ = 4*t^3*k := by ring
      _ ≤ m := hw
  by_contra h
  apply hne
  refine mem_image.mpr ⟨(i+j*d,j), mem_product.mpr
    ⟨mem_sdiff.mpr ⟨mem_range.mpr hwidth,h⟩, mem_range.mpr hj⟩, ?_⟩
  simp only [Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel_left d (by omega)

lemma slope_le {e : ℕ} (ht : 3 ≤ t) (he : 0 < e)
    (h : progression i e t = progression i d t) : d ≤ e := by
  have h1 : i + e ∈ progression i e t := mem_prog.mpr ⟨1, by omega, by simp⟩
  rw [h] at h1
  obtain ⟨j,-,hj⟩ := mem_prog.mp h1
  have hz : 0 < j := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hj
    omega
  exact (Nat.le_mul_of_pos_left d hz).trans (by omega)

/- 依次使用起点 0 到 k−1，每步至少有 k 个不同的块可选。最后将剩余各列作为块。 -/
lemma grid_bound (ht : 3 ≤ t) (hm : 0 < m) (hw : 4*t^3*k ≤ m)
    (r : ℕ) (hr : i + r = k) (hs : S ⊆ range m)
    (hsize : (range m \ S).card ≤ i*t)
    (hfree : ∀ j, i ≤ j → j < k → j ∈ S) :
    k^r ≤ count t (grid m t S) := by
  induction r generalizing i S with
  | zero => simpa using grid_base ht hs
  | succ r ih =>
    have hi : i < k := by omega
    have hiS := hfree i le_rfl hi
    obtain ⟨D,hD,hgood⟩ := slopes ht hi hw hsize hiS
    let f := fun d => progression i d t
    have hp : ∀ d ∈ D, 0 < d := by
      intro d hd
      exact lt_of_lt_of_le (by omega) (hgood d hd).1
    have hsub : S ⊆ grid m t S := by
      intro y hy
      have hlt := mem_range.mp (hs hy)
      rw [grid_mem hm, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
      exact ⟨by omega, hy⟩
    have hf : Set.InjOn f ↑D := by
      intro d hd e he h
      exact le_antisymm (slope_le ht (hp e he) h.symm) (slope_le ht (hp d hd) h)
    have hc : ∀ d ∈ D, f d ∈ choices t (grid m t S) i := by
      intro d hd
      exact mem_choices.mpr ⟨(hgood d hd).2.trans hsub, block _ (hp d hd) le_rfl,
        mem_prog.mpr ⟨0,by omega,by simp⟩⟩
    rw [pow_succ']
    refine (Nat.mul_le_mul_right _ hD).trans (branch (hsub hiS) hf hc ?_)
    intro d hd
    obtain ⟨hkd,hb⟩ := hgood d hd
    refine le_trans ?_ (grid_lift ht hm hs (hp d hd) hb)
    apply ih (i := i+1) (by omega) (sdiff_subset.trans hs)
    · have hsub' : range m \ (S \ progression i d t) ⊆ (range m \ S) ∪ progression i d t := by
        intro y hy
        simp only [Finset.mem_sdiff, mem_union] at *
        tauto
      refine (card_le_card hsub').trans ((card_union_le _ _).trans ?_)
      rw [prog_card _ _ (hp d hd), Nat.succ_mul]
      omega
    · intro y hy hyk
      refine mem_sdiff.mpr ⟨hfree y (by omega) hyk, ?_⟩
      intro hy'
      obtain ⟨u,-,hu⟩ := mem_prog.mp hy'
      by_cases hz : u = 0
      · simp [hz] at hu
        omega
      · have := Nat.le_mul_of_pos_left d (show 0 < u by omega)
        omega

lemma lower (ht : 3 ≤ t) (hn : t + 4*t^4*k ≤ n) : k^k ≤ A n t := by
  by_cases hk : k = 0
  · subst k
    simpa [A] using (intervals ht 0 (n := n) (by omega))
  let m := 4*t^3*k
  have hm : 0 < m := by unfold m; positivity
  have hn' : m*t + t ≤ n := by
    rw [show m*t+t = t+4*t^4*k by unfold m; ring]
    exact hn
  refine le_trans ?_ (pad ht hn')
  rw [← grid_full hm]
  apply grid_bound (i := 0) ht hm le_rfl _ (by omega) (by exact Subset.rfl) (by simp)
  intro j _ hj
  have h : k ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  exact mem_range.mpr (hj.trans_le h)

lemma top_bound (n : ℕ) (ht : 3 ≤ t) : A n t ≤ ((n+1)^2)^(n/t) := by
  simpa [A] using upper ht (show range n ⊆ range n from Subset.rfl)

lemma log_upper (ht : 3 ≤ t) (hn : 2 ≤ n) :
    Real.log (A n t) ≤ 4 * n * Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog := Real.log_natCast_nonneg n
  have hh : (n : ℝ) + 1 ≤ (n : ℝ)^2 := by nlinarith
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hl
  by_cases hz : A n t = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]
    positivity
  have h : (A n t : ℝ) ≤ (((n : ℝ)+1)^2)^(n/t) := by
    exact_mod_cast top_bound n ht
  have hq : ((n/t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n t
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_pow, Real.log_pow]
  push_cast at *
  calc
    _ ≤ (n : ℝ) * (2 * (2 * Real.log n)) :=
      mul_le_mul hq (by gcongr) (by have := Real.log_nonneg (show (1:ℝ) ≤ n+1 by linarith); positivity) hn0.le
    _ = _ := by ring

lemma quotient_bound {b : ℕ} (hb : 0 < b) (hn : 2*b ≤ n) :
    2 ≤ n / b ∧ n ≤ 2*b*(n/b) := by
  have hq := (Nat.le_div_iff_mul_le hb).mpr hn
  have h := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (n/b))
  rw [Nat.succ_mul, mul_comm (n/b)] at h
  have hh := Nat.mul_le_mul_left b hq
  rw [show 2*b*(n/b) = 2*(b*(n/b)) by ring]
  omega

lemma fixed_lower (ht : 3 ≤ t) (hn : (2*(8*t^4))^2 ≤ n) :
    (n : ℝ) * Real.log n ≤ 2 * (2*(8*(t:ℝ)^4)) * Real.log (A n t) := by
  let b := 8*t^4
  let k := n / b
  have hb : 0 < b := by unfold b; positivity
  change (2*b)^2 ≤ n at hn
  have h2 : 2*b ≤ n := by nlinarith
  obtain ⟨hk,hk'⟩ := quotient_bound hb h2
  change 2 ≤ k at hk
  change n ≤ 2*b*k at hk'
  have hc : 2*b ≤ k := Nat.le_of_mul_le_mul_left (by nlinarith : 2*b*(2*b) ≤ 2*b*k)
    (by positivity)
  have hn' : t + 4*t^4*k ≤ n := by
    have hd : k * b ≤ n := Nat.div_mul_le_self n b
    have ht4 : t ≤ t^4 := Nat.le_self_pow (by decide) _
    have htk := Nat.le_mul_of_pos_right (t^4) (show 0 < k by omega)
    unfold b at hd
    rw [show k * (8*t^4) = 2*(4*t^4*k) by ring] at hd
    omega
  have hlo : (k:ℝ)^k ≤ A n t := by exact_mod_cast lower ht hn'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow] at h1
  have h2' : (n:ℝ) ≤ (k:ℝ)^2 := by
    exact_mod_cast (hk'.trans (by rw [sq]; exact Nat.mul_le_mul_right k hc))
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 := Real.log_le_log hn0 h2'
  rw [Real.log_pow, Nat.cast_ofNat] at h3
  have h4 : (n:ℝ) ≤ (2*(8*(t:ℝ)^4)) * k := by exact_mod_cast hk'
  have := Real.log_natCast_nonneg n
  calc
    _ ≤ (2*(8*(t:ℝ)^4)) * k * (2 * Real.log k) :=
      mul_le_mul h4 h3 this (by positivity)
    _ = 2 * (2*(8*(t:ℝ)^4)) * (k * Real.log k) := by ring
    _ ≤ _ := by gcongr

lemma fixed (ht : 3 ≤ t) :
    (fun n : ℕ => Real.log (A n t)) =Θ[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
  constructor
  · apply IsBigO.of_bound 4
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))]
    rw [← mul_assoc]
    exact log_upper ht hn
  · apply IsBigO.of_bound (2 * (2*(8*(t:ℝ)^4)))
    filter_upwards [eventually_ge_atTop ((2*(8*t^4))^2)] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))]
    exact fixed_lower ht hn

/- 利用区间分割下界和统一上界，将双对数与 log n 的误差控制到 log log n 加常数。 -/
lemma log_sandwich {c : ℝ} (hc : 0 < c) (ht : 3 ≤ t) (hn : 12*t ≤ n)
    (htc : (t:ℝ) ≤ c * Real.log n) :
    (Real.log n - Real.log (Real.log n) - (Real.log (12*c) - Real.log (Real.log 2))) ≤
      Real.log (Real.log (A n t)) ∧
    Real.log (Real.log (A n t)) ≤ Real.log n + Real.log (Real.log n) + Real.log 4 := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hln := Real.log_pos hn1
  have hn0 : (0:ℝ) < n := by linarith
  let r := n / (6*t)
  obtain ⟨hr,hr'⟩ := quotient_bound (b := 6*t) (by omega) (by omega : 2*(6*t) ≤ n)
  change 2 ≤ r at hr
  change n ≤ 2*(6*t)*r at hr'
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hnr : t + 3*t*r ≤ n := by
    have hd : r*(6*t) ≤ n := Nat.div_mul_le_self n (6*t)
    have htr := Nat.le_mul_of_pos_right t (show 0 < r by omega)
    nlinarith
  have hlow : (2:ℝ)^r ≤ A n t := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 2 ≤ t) r).trans (intervals ht r hnr)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hla := Real.log_le_log (by positivity) hlow
  rw [Real.log_pow] at hla
  have hla' := mul_pos hr0 hlog2
  constructor
  · have hnle : (n:ℝ) ≤ 12*c*Real.log n*r := by
      calc
        _ ≤ 2*(6*(t:ℝ))*r := by exact_mod_cast hr'
        _ ≤ 2*(6*(c * Real.log n))*r := by gcongr
        _ = _ := by ring
    have hh := Real.log_le_log hn0 hnle
    rw [Real.log_mul (by positivity) hr0.ne', Real.log_mul (by positivity) hln.ne'] at hh
    have hh' := Real.log_le_log hla' hla
    rw [Real.log_mul hr0.ne' hlog2.ne'] at hh'
    linarith
  · have h := Real.log_le_log (hla'.trans_le hla) (log_upper ht hn2)
    rw [Real.log_mul (by positivity) hln.ne', Real.log_mul (by norm_num) hn0.ne'] at h
    linarith

lemma growing (T : ℕ → ℕ) (ht : ∀ᶠ n in atTop, 3 ≤ T n)
    (hO : (fun n => (T n : ℝ)) =O[atTop] (fun n : ℕ => Real.log n)) :
    Tendsto (fun n : ℕ => Real.log (Real.log (A n (T n))) / Real.log n) atTop (𝓝 1) := by
  obtain ⟨c,hc,hcT⟩ := hO.exists_pos
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hsmall : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  let C := Real.log (12*c) - Real.log (Real.log 2)
  have hl : Tendsto (fun n : ℕ => 1 - Real.log (Real.log n) / Real.log n - C / Real.log n)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hsmall).sub (hlog.const_div_atTop C)
  have hu : Tendsto (fun n : ℕ => 1 + Real.log (Real.log n) / Real.log n +
      Real.log 4 / Real.log n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add hsmall).add
      (hlog.const_div_atTop (Real.log 4))
  have hbounds : ∀ᶠ n : ℕ in atTop,
      (1 - Real.log (Real.log n) / Real.log n - C / Real.log n ≤
        Real.log (Real.log (A n (T n))) / Real.log n) ∧
      (Real.log (Real.log (A n (T n))) / Real.log n ≤
        1 + Real.log (Real.log n) / Real.log n + Real.log 4 / Real.log n) := by
    have he := hcast.eventually (Real.isLittleO_log_id_atTop.bound
      (show 0 < 1 / (12*c) by positivity))
    filter_upwards [ht, hcT.bound, he, eventually_gt_atTop 1] with n htn htc he' hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hp := Real.log_pos hn'
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos hp,
      abs_of_nonneg (show (0 : ℝ) ≤ T n by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
      at htc he'
    have htn' : 12*T n ≤ n := by
      have h : 12*(T n : ℝ) ≤ n := by
        calc
          _ ≤ 12*c * Real.log n := by linarith
          _ ≤ 12*c * (1 / (12*c) * n) := by gcongr
          _ = _ := by field_simp
      exact_mod_cast h
    obtain ⟨h₁,h₂⟩ := log_sandwich hc htn htn' htc
    have l := div_le_div_of_nonneg_right h₁ hp.le
    have u := div_le_div_of_nonneg_right h₂ hp.le
    rw [sub_div, sub_div, div_self hp.ne'] at l
    rw [add_div, add_div, div_self hp.ne'] at u
    exact ⟨l,u⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

end APCount

open APCount in
theorem OMA.solution : type_of% @OMA.S_mo_304295_c2.main := by
  exact ⟨fun t ht => ⟨empty_count ht, fun _ _ hx => recur t hx⟩,
    fun n _ ht => top_bound n ht, fun _ _ _ ht hn => lower ht hn,
    fun _ _ r ht hn => intervals ht r hn, fun _ ht => fixed ht, growing⟩
