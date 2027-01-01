import OMAStatements.S_mo_429378_c2

open Finset OMA.S_mo_429378_c2

namespace GraphObstruction

variable {V X A : Type} {H : Set (Set V)} {m : Fin 4 ↪ Set V}

private lemma ap_unique [AddCommGroup A]
    (h₂ : Function.Injective (fun d : A => 2 • d))
    (h₃ : Function.Injective (fun d : A => 3 • d))
    {l r : Fin 4 → A} (hl : FourAP l) (hr : FourAP r)
    {i j : Fin 4} (hne : i ≠ j) (hi : l i = r i) (hj : l j = r j) : l = r := by
  wlog hlt : i < j generalizing i j
  · exact this hne.symm hj hi (by omega)
  obtain ⟨a, d, ha⟩ := hl
  obtain ⟨b, e, hb⟩ := hr
  rw [ha, hb] at hi hj
  let k := j.val - i.val
  have hk : j.val = i.val + k := by unfold k; omega
  rw [hk, add_smul, add_smul, ← add_assoc, ← add_assoc, hi] at hj
  have hs := add_left_cancel hj
  have hd : d = e := by
    have h : k = 1 ∨ k = 2 ∨ k = 3 := by unfold k; omega
    rcases h with h | h | h
    · simpa [h] using hs
    · apply h₂
      simpa only [h] using hs
    · apply h₃
      simpa only [h] using hs
  subst e
  have hab := add_right_cancel hi
  subst b
  funext t
  rw [ha, hb]

/-- 有两条读数边避开此点，因此改变此点不会改变数列。 -/
private def Low (m : Fin 4 ↪ Set V) (v : V) : Prop :=
  ∃ i j, i ≠ j ∧ v ∉ m i ∧ v ∉ m j

private lemma heavy_unique (hG : IsGraph H) (hm : ∀ i, m i ∈ H)
    {u v : V} (hu : ¬ Low m u) (hv : ¬ Low m v) : u = v := by
  classical
  by_contra huv
  have exceptOne (w : V) (hw : ¬ Low m w) : ∃ i, ∀ j, j ≠ i → w ∈ m j := by
    by_cases h : ∃ i, w ∉ m i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hj => Classical.byContradiction fun hn => hw ⟨j, i, hj, hn, hi⟩⟩
    · push Not at h
      exact ⟨0, fun j _ => h j⟩
  obtain ⟨i, hi⟩ := exceptOne u hu
  obtain ⟨j, hj⟩ := exceptOne v hv
  have four : ∀ a b : Fin 4, ∃ c d, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by decide
  obtain ⟨c, d, hcd, ca, cb, da, db⟩ := four i j
  have edge (k) (ki : k ≠ i) (kj : k ≠ j) : m k = {u,v} := by
    have hu' := hi k ki
    have hv' := hj k kj
    obtain ⟨p, q, _, h⟩ := hG _ (hm k)
    rw [h] at hu' hv' ⊢
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu' hv' ⊢
    grind
  exact hcd (m.injective ((edge c ca cb).trans (edge d da db).symm))

private lemma pick_edge (hG : IsGraph H) (hm : ∀ i, m i ∈ H) :
    ∃ i u v, u ≠ v ∧ m i = {u,v} ∧ Low m v ∧ (Low m u ∨ ∀ j, u ∈ m j) := by
  classical
  by_cases h : ∀ u, Low m u
  · obtain ⟨u,v,huv,he⟩ := hG _ (hm 0)
    exact ⟨0,u,v,huv,he,h v,Or.inl (h u)⟩
  push Not at h
  obtain ⟨w, hw⟩ := h
  have low (u : V) (hne : u ≠ w) : Low m u :=
    Classical.byContradiction fun hn => hne (heavy_unique hG hm hn hw)
  by_cases h : ∀ i, w ∈ m i
  · obtain ⟨u,v,huv,he⟩ := hG _ (hm 0)
    have hmem := h 0
    rw [he, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨0,w,v,huv,he,low v huv.symm,Or.inr h⟩
    · exact ⟨0,w,u,huv.symm,he.trans (Set.pair_comm _ _),low u huv,Or.inr h⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨u,v,huv,he⟩ := hG _ (hm i)
  rw [he, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
  exact ⟨i,u,v,huv,he,low v (Ne.symm hi.2),Or.inl (low u (Ne.symm hi.1))⟩

variable [Fintype V] [Fintype X] [Nonempty X]

open Classical in
private lemma large_slice (C : Finset (V → X)) {u v : V} (huv : u ≠ v) :
    ∃ D ⊆ C, C.card * Fintype.card X ^ 2 ≤ D.card * Fintype.card (V → X) ∧
      ∀ x ∈ D, ∀ y ∈ D, ∀ w, w ≠ u → w ≠ v → x w = y w := by
  classical
  let R := (univ.erase u).erase v
  let f : (V → X) → (↥R → X) := fun x w => x w
  let fiber (z : ↥R → X) := C.filter (fun x => f x = z)
  obtain ⟨z, _, hz⟩ := univ.exists_max_image (fun z => (fiber z).card) univ_nonempty
  have hc : C.card ≤ Fintype.card (↥R → X) * (fiber z).card := by
    have h := sum_le_sum hz
    simpa [fiber, sum_card_fiberwise_eq_card_filter] using h
  have hR : Fintype.card (↥R → X) * Fintype.card X ^ 2 = Fintype.card (V → X) := by
    rw [Fintype.card_fun, Fintype.card_fun, ← pow_add, Fintype.card_coe]
    have h₁ := card_erase_add_one (mem_univ u)
    have h₂ := card_erase_add_one (show v ∈ univ.erase u from mem_erase.mpr ⟨huv.symm, mem_univ _⟩)
    rw [card_univ] at h₁
    congr 1
    unfold R
    omega
  refine ⟨fiber z, filter_subset _ _, ?_, ?_⟩
  · calc
      _ ≤ _ := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [← hR]; ring
  · intro x hx y hy w hwu hwv
    have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact congrFun hxy ⟨w, by simp [R, hwu, hwv]⟩

/-- 按 u 分行，选一列 b，保留所有在该列出现过的行。 -/
private lemma many_rows (D : Finset (V → X)) (u v : V)
    (hinj : ∀ x ∈ D, ∀ y ∈ D, x u = y u → x v = y v → x = y) :
    ∃ b : X, ∃ B ⊆ D, D.card ^ 2 ≤ B.card * Fintype.card X ^ 2 ∧
      ∀ x ∈ B, ∃ y ∈ D, x u = y u ∧ y v = b := by
  classical
  let row (a : X) := D.filter fun x => x u = a
  let d (a : X) := (row a).card
  let W (b : X) := ∑ x ∈ D with x v = b, d (x u)
  have htot : ∑ a, d a = D.card := by
    simpa [d, row] using sum_card_fiberwise_eq_card_filter D univ (fun x => x u)
  have hsq : ∑ b, W b = ∑ a, d a ^ 2 := by
    unfold W
    rw [sum_fiberwise D (fun x => x v) (fun x => d (x u)), ← sum_fiberwise D (fun x => x u) (fun x => d (x u))]
    apply sum_congr rfl
    intro a _
    calc
      _ = ∑ _x ∈ row a, d a := by
        apply sum_congr rfl
        intro x hx
        exact congrArg d (mem_filter.mp hx).2
      _ = _ := by rw [sum_const, smul_eq_mul, pow_two]
  have hcs : D.card ^ 2 ≤ Fintype.card X * ∑ b, W b := by
    rw [hsq, ← htot]
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℕ)) d
  obtain ⟨b, _, hb⟩ := univ.exists_max_image W univ_nonempty
  let col := D.filter fun x => x v = b
  refine ⟨b, col.biUnion (fun y => row (y u)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hy).1
  · have hdis : (↑col : Set (V → X)).PairwiseDisjoint (fun y => row (y u)) := by
      intro x hx y hy hne
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨hxD, hxv⟩ := mem_filter.mp hx
      obtain ⟨hyD, hyv⟩ := mem_filter.mp hy
      exact hne (hinj x hxD y hyD ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2)
        (hxv.trans hyv.symm))
    rw [card_biUnion hdis]
    have hw : ∑ a, W a ≤ Fintype.card X * W b := by simpa using sum_le_sum hb
    calc
      _ ≤ _ := hcs.trans (Nat.mul_le_mul_left _ hw)
      _ = W b * Fintype.card X ^ 2 := by ring
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hx
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hxy).2, (mem_filter.mp hy).2⟩

omit [Fintype V] [Fintype X] [Nonempty X] in
private lemma move_low [AddCommGroup A]
    (h₂ : Function.Injective (fun d : A => 2 • d))
    (h₃ : Function.Injective (fun d : A => 3 • d))
    {L : (V → X) → Fin 4 → A} (hl : ReadsEdges m L)
    {x y : V → X} (hx : FourAP (L x)) (hy : FourAP (L y))
    {v : V} (hv : Low m v) (hxy : ∀ w, w ≠ v → x w = y w) : L x = L y := by
  obtain ⟨i,j,hij,hi,hj⟩ := hv
  have fixed (k) (hk : v ∉ m k) : L x k = L y k :=
    hl k x y fun w hw => hxy w (fun h => hk (h ▸ hw))
  exact ap_unique h₂ h₃ hx hy hij (fixed i hi) (fixed j hj)

omit [Nonempty X] in
private lemma member {S : Finset (V → X)} {x : V → X} :
    x ∈ copies H S ↔ ∀ e ∈ H, ∃ y ∈ S, Set.EqOn x y e := by
  classical
  simp only [copies, mem_filter, mem_univ, true_and]

open Classical in
private lemma extract (hG : IsGraph H) (hm : ∀ i, m i ∈ H) [AddCommGroup A]
    (h₂ : Function.Injective (fun d : A => 2 • d))
    (h₃ : Function.Injective (fun d : A => 3 • d))
    (S : Finset (V → X)) (L : (V → X) → Fin 4 → A)
    (hl : ReadsEdges m L) (hd : ∀ x ∈ S, Diagonal (L x))
    (hap : ∀ x ∈ copies H S, FourAP (L x)) :
    ∃ T ⊆ S, (copies H S).card ^ 2 * Fintype.card X ^ 2 ≤
      T.card * Fintype.card (V → X) ^ 2 ∧ ∀ x ∈ copies H T, Diagonal (L x) := by
  obtain ⟨i,u,v,huv,he,hv,hu⟩ := pick_edge hG hm
  obtain ⟨D,hD,hsize,hslice⟩ := large_slice (copies H S) huv
  have inj (x) (hx : x ∈ D) (y) (hy : y ∈ D) (h : x u = y u) (k : x v = y v) :
      x = y := by
    funext w
    by_cases hwu : w = u
    · exact hwu.symm ▸ h
    by_cases hwv : w = v
    · exact hwv.symm ▸ k
    exact hslice x hx y hy w hwu hwv
  obtain ⟨b,B,hB,hcount,hrow⟩ := many_rows D u v inj
  have sameRow (x) (hx : x ∈ D) (y) (hy : y ∈ D) (h : x u = y u) : L x = L y := by
    apply move_low h₂ h₃ hl (hap x (hD hx)) (hap y (hD hy)) hv
    intro w hw
    by_cases hwu : w = u
    · rw [hwu]; exact h
    exact hslice x hx y hy w hwu hw
  have agree (x) (hx : x ∈ B) (y) (hy : y ∈ B)
      (h : (∀ j, u ∈ m j) → x u = y u) : L x = L y := by
    rcases hu with hu | hu
    · obtain ⟨x',hx',hxu,hxv⟩ := hrow x hx
      obtain ⟨y',hy',hyu,hyv⟩ := hrow y hy
      rw [sameRow x (hB hx) x' hx' hxu, sameRow y (hB hy) y' hy' hyu]
      apply move_low h₂ h₃ hl (hap x' (hD hx')) (hap y' (hD hy')) hu
      intro w hw
      by_cases hwv : w = v
      · rw [hwv, hxv, hyv]
      exact hslice x' hx' y' hy' w hw hwv
    · exact sameRow x (hB hx) y (hB hy) (h hu)
  -- 通过第 i 条边，把切片中的点送回最初的平凡副本。
  let T := S.filter fun s => ∃ x ∈ B, Set.EqOn x s (m i)
  have hT : T ⊆ S := filter_subset _ _
  have hu' : u ∈ m i := by simp [he]
  have hv' : v ∈ m i := by simp [he]
  have hBT : B.card ≤ T.card := by
    have witness (x) (hx : x ∈ B) : ∃ s ∈ S, Set.EqOn x s (m i) :=
      member.mp (hD (hB hx)) _ (hm i)
    choose! f hf hEq using witness
    apply card_le_card_of_injOn f
    · intro x hx
      exact mem_filter.mpr ⟨hf x hx, x, hx, hEq x hx⟩
    · intro x hx y hy heq
      apply inj x (hB hx) y (hB hy)
      · exact (hEq x hx hu').trans ((congrFun heq u).trans (hEq y hy hu').symm)
      · exact (hEq x hx hv').trans ((congrFun heq v).trans (hEq y hy hv').symm)
  refine ⟨T, hT, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card X ^ 2 by positivity)
    calc
      _ = ((copies H S).card * Fintype.card X ^ 2)^2 := by ring
      _ ≤ (D.card * Fintype.card (V → X))^2 := Nat.pow_le_pow_left hsize 2
      _ = D.card ^ 2 * Fintype.card (V → X) ^ 2 := mul_pow _ _ _
      _ ≤ T.card * Fintype.card X ^ 2 * Fintype.card (V → X) ^ 2 :=
        Nat.mul_le_mul_right _ (hcount.trans (Nat.mul_le_mul_right _ hBT))
      _ = _ := by ring
  · intro z hz j
    have read (k) : ∃ x ∈ B, L z k = L x i ∧ ((∀ r, u ∈ m r) → x u = z u) := by
      obtain ⟨s, hs, hzs⟩ := member.mp hz _ (hm k)
      obtain ⟨hs',x,hx,hxs⟩ := mem_filter.mp hs
      refine ⟨x, hx, ?_, fun h => (hxs hu').trans (hzs (h k)).symm⟩
      rw [hl k z s hzs, hl i x s hxs, hd s hs' k, hd s hs' i]
    obtain ⟨x,hx,hxj,huX⟩ := read j
    obtain ⟨y,hy,hy0,huY⟩ := read 0
    rw [hxj, hy0, agree x hx y hy (fun h => (huX h).trans (huY h).symm)]

/- 四面体构造。公差是四个坐标之和的相反数。
   第 i 个坐标在第 i 个读数中的系数恰为零。 -/
private def face : Fin 4 ↪ Set (Fin 4) where
  toFun i := {j | j ≠ i}
  inj' := by
    intro i j h
    by_contra hij
    have hi : i ∈ ({k | k ≠ j} : Set (Fin 4)) := hij
    change {k | k ≠ i} = {k | k ≠ j} at h
    rw [← h] at hi
    exact hi rfl

private def total [AddCommGroup A] (x : Fin 4 → A) := x 0 + x 1 + x 2 + x 3

private def start [AddCommGroup A] (x : Fin 4 → A) := x 1 + 2 • x 2 + 3 • x 3

private def readFace [AddCommGroup A] (x : Fin 4 → A) (i : Fin 4) :=
  start x + i.val • (-total x)

private lemma locality [AddCommGroup A] : ReadsEdges face (readFace (A := A)) := by
  intro i x y h
  have he (j : Fin 4) (hji : j ≠ i) : x j = y j := h hji
  fin_cases i
  · simp [readFace, start, he 1 (by decide), he 2 (by decide), he 3 (by decide)]
  · simp only [readFace, start, total, he 0 (by decide), he 2 (by decide), he 3 (by decide)]
    change _ + 1 • _ = _ + 1 • _
    abel
  · simp only [readFace, start, total, he 0 (by decide), he 1 (by decide), he 3 (by decide)]
    change _ + 2 • _ = _ + 2 • _
    abel
  · simp only [readFace, start, total, he 0 (by decide), he 1 (by decide), he 2 (by decide)]
    change _ + 3 • _ = _ + 3 • _
    abel

private lemma flat [AddCommGroup A] (x : Fin 4 → A) :
    Diagonal (readFace x) ↔ total x = 0 := by
  constructor
  · intro h
    have e := h 1
    simpa [readFace] using e
  · intro h i
    simp [readFace, h]

private def liftTriple [AddCommGroup A] (p : A × A × A) : Fin 4 → A :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  ![-a + b + 2 • c, a - 2 • b - 3 • c, b, c]

private lemma lift_total [AddCommGroup A] (p : A × A × A) : total (liftTriple p) = 0 := by
  simp [total, liftTriple]
  abel

private lemma lift_start [AddCommGroup A] (p : A × A × A) : start (liftTriple p) = p.1 := by
  simp [start, liftTriple]
  abel

private lemma recover [AddCommGroup A] {x y : Fin 4 → A}
    (hx : total x = 0) (hy : total y = 0) (i : Fin 4) (h : Set.EqOn x y (face i)) :
    x = y := by
  have he (j : Fin 4) (hji : j ≠ i) : x j = y j := h hji
  have eq : total x = total y := hx.trans hy.symm
  unfold total at eq
  funext j
  by_cases hji : j = i
  · subst j
    fin_cases i
    · rw [he 1 (by decide), he 2 (by decide), he 3 (by decide)] at eq
      exact add_right_cancel (add_right_cancel (add_right_cancel eq))
    · rw [he 0 (by decide), he 2 (by decide), he 3 (by decide)] at eq
      exact add_left_cancel (add_right_cancel (add_right_cancel eq))
    · rw [he 0 (by decide), he 1 (by decide), he 3 (by decide)] at eq
      exact add_left_cancel (add_right_cancel eq)
    · rw [he 0 (by decide), he 1 (by decide), he 2 (by decide)] at eq
      exact add_left_cancel eq
  exact he j hji

private lemma tetrahedron :
    ∃ m : Fin 4 ↪ Set (Fin 4), (∀ i, m i = {j | j ≠ i}) ∧
      ∀ (A : Type) [Fintype A] [AddCommGroup A] (D : Finset A),
      ∃ (S : Finset (Fin 4 → A)) (L : (Fin 4 → A) → Fin 4 → A),
        Packed (Set.range m) S ∧ ReadsEdges m L ∧
        S.card = D.card * Fintype.card A ^ 2 ∧
        ∀ x ∈ copies (Set.range m) S, FourAP (L x) ∧
          (∀ i, L x i ∈ D) ∧ (Diagonal (L x) ↔ x ∈ S) := by
  classical
  refine ⟨face, fun _ => rfl, ?_⟩
  intro G _ _ D
  let P := D ×ˢ (univ ×ˢ (univ : Finset G) : Finset (G × G))
  let S := P.image liftTriple
  have info (x) (hx : x ∈ S) : total x = 0 ∧ start x ∈ D := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨lift_total p, by rw [lift_start]; exact (mem_product.mp hp).1⟩
  refine ⟨S,readFace,?_,locality,?_,?_⟩
  · rintro e ⟨i,rfl⟩ x hx y hy h
    exact recover (info x hx).1 (info y hy).1 i h
  · have inj : Function.Injective (liftTriple (A := G)) := by
      intro p q h
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simpa only [lift_start] using congrArg start h
      · exact congrFun h 2
      · exact congrFun h 3
    simp [S, card_image_of_injective _ inj, P, pow_two]
  · intro x hx
    have edge (i : Fin 4) := member.mp hx (face i) ⟨i,rfl⟩
    refine ⟨⟨start x, -total x, fun _ => rfl⟩, ?_, ?_⟩
    · intro i
      obtain ⟨y,hy,hxy⟩ := edge i
      rw [locality i x y hxy, (flat y).mpr (info y hy).1 i]
      simpa [readFace] using (info y hy).2
    · rw [flat]
      refine ⟨fun ht => ?_, fun hs => (info x hs).1⟩
      obtain ⟨y,hy,hxy⟩ := edge 0
      rwa [recover ht (info y hy).1 0 hxy]

end GraphObstruction

open GraphObstruction

theorem OMA.solution : type_of% @OMA.S_mo_429378_c2.main := by
  classical
  refine ⟨?_, tetrahedron⟩
  intro V _ H hG m hm
  constructor
  · intro X A _ _ _ h₂ h₃ S L _ hl hd hap
    exact extract hG hm h₂ h₃ S L hl hd hap
  constructor
  case mpr =>
    intro h ε hε
    obtain ⟨δ,hδ,h'⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro X _ _ S hp hs
    have hi : Function.Injective (fun x : ℤ => 2 • x) := by
      intro a b h
      simp at h
      omega
    have hj : Function.Injective (fun x : ℤ => 3 • x) := by
      intro a b h
      simp at h
      omega
    have hc := h' X ℤ hi hj S (fun _ _ => 0) hp (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => ⟨0,0,fun i => by simp⟩) hs
    exact hc.trans (Nat.cast_le.mpr (card_filter_le _ _))
  intro removal ε hε
  obtain ⟨ρ,hρ,h₁⟩ := removal ε hε
  obtain ⟨δ,hδ,h₂'⟩ := removal (ρ ^ 2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro X A _ _ _ h₂ h₃ S L hp hl hd hap hS
  obtain ⟨T,hT,ht,hdiag⟩ := extract hG hm h₂ h₃ S L hl hd hap
  have hpack : Packed H T := fun e he x hx y hy => hp e he x (hT hx) y (hT hy)
  have hlarge : ρ ^ 2 * (Fintype.card X : ℝ) ^ 2 ≤ T.card := by
    have hpos : 0 < (Fintype.card (V → X) : ℝ) ^ 2 := by positivity
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = (ρ * (Fintype.card (V → X) : ℝ)) ^ 2 * (Fintype.card X : ℝ) ^ 2 := by ring
      _ ≤ ((copies H S).card : ℝ) ^ 2 * (Fintype.card X : ℝ) ^ 2 := by
        gcongr
        exact h₁ X S hp hS
      _ ≤ _ := by exact_mod_cast ht
  apply (h₂' X T hpack hlarge).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨member.mpr ?_, hdiag x hx⟩
  intro e he
  obtain ⟨y, hy, hxy⟩ := member.mp hx e he
  exact ⟨y, hT hy, hxy⟩
