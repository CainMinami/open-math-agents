import OMAStatements.S_mo_20135_c2
open OMA.S_mo_20135_c2 Finset Filter
open scoped Classical

private lemma upper (n k : ℕ) : n.choose k * k ^ k ≤ (3*n)^k := by
  have h : k ^ k ≤ 3 ^ k * k.factorial := by
    have a := Real.pow_div_factorial_le_exp k (by positivity) k
    have b : Real.exp k ≤ (3:ℝ)^k := by
      simpa using (Real.exp_nat_mul 1 k).le.trans
        (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) k)
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp (a.trans b)
  calc
    _ ≤ n.choose k * (3^k * k.factorial) := Nat.mul_le_mul_left _ h
    _ = 3^k * n.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

private lemma ratio {N m t : ℕ} (ht : t ≤ m) :
    (N+1-t)^t * (N-t).choose (m-t) ≤ m^t * N.choose m := by
  calc
    _ ≤ N.descFactorial t * (N-t).choose (m-t) :=
      Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial _ _)
    _ = m.descFactorial t * N.choose m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc, ← Nat.choose_mul ht,
        Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)

private lemma badBound {n s d N : ℕ} (hs : 0 < s) (hd : 2 ≤ d)
    (h : 6912*d^2*s ≤ n) (hN : n*n ≤ 4*N) :
    4^s * (n.choose s * ((s*s).choose (2*s) * (N-2*s).choose (d*n-2*s))) ≤
      N.choose (d*n) := by
  have hsn : s ≤ n := by nlinarith [Nat.mul_le_mul_right s (show 1 ≤ d^2 by nlinarith)]
  have ht : 2*s ≤ d*n := Nat.mul_le_mul hd hsn
  have hn : 16*s ≤ n := by nlinarith [Nat.mul_le_mul_right s (show 1 ≤ d^2 by nlinarith)]
  have hL : n*n ≤ 8*(N+1-2*s) := by
    have : 16*s ≤ n*n := by nlinarith
    omega
  have base : 4 * (3*n) * (3*(s*s))^2 * (d*n)^2 ≤ s*s^2*(N+1-2*s)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
    calc
      _ = s*s^2 * ((6912*d^2*s)*n^3) := by ring
      _ ≤ s*s^2 * (n*n^3) := by gcongr
      _ = s*s^2 * (n*n)^2 := by ring
      _ ≤ s*s^2 * (8*(N+1-2*s))^2 := by gcongr
      _ = _ := by ring
  have u : (s*s).choose (2*s) * s^(2*s) ≤ (3*(s*s))^(2*s) :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show s ≤ 2*s by omega) _)) (upper _ _)
  let L := N+1-2*s
  have hl : 0 < L := by unfold L; nlinarith
  let B := 4^s * n.choose s * (s*s).choose (2*s)
  have key : B * (d*n)^(2*s) ≤ L^(2*s) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s^s * s^(2*s) by positivity)
    calc
      _ = 4^s * (n.choose s * s^s) * ((s*s).choose (2*s) * s^(2*s)) * (d*n)^(2*s) := by
        unfold B; ring
      _ ≤ 4^s * (3*n)^s * (3*(s*s))^(2*s) * (d*n)^(2*s) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (upper n s)) u)
      _ ≤ _ := by
        rw [pow_mul, pow_mul, pow_mul, pow_mul]
        simpa only [mul_pow, L] using Nat.pow_le_pow_left base s
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L^(2*s) by positivity)
  calc
    _ = B * (L^(2*s) * (N-2*s).choose (d*n-2*s)) := by unfold B; ring
    _ ≤ B * ((d*n)^(2*s) * N.choose (d*n)) := Nat.mul_le_mul_left _ (ratio ht)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ key


private lemma unionBound {α β : Type} [DecidableEq β] (S : Finset α)
    (f : α → Finset β) (b : ℕ) (h : ∀ x ∈ S, #(f x) ≤ b) :
    #(S.biUnion f) ≤ #S * b := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum h

private abbrev Ed (n : ℕ) := Finset (Fin n × Fin n)
private def pool (n : ℕ) : Ed n := univ.filter fun p => p.1 < p.2

/- 枚举违规见证。先选 s 个点，再选内部的 2s 条边，最后补足其余边。 -/
private def bad (n m s : ℕ) : Finset (Ed n) :=
  if s * Nat.log 2 s ≤ n then
    (univ.powersetCard s : Finset (Finset (Fin n))).biUnion fun S =>
      (((pool n) ∩ (S ×ˢ S)).powersetCard (2*s)).biUnion fun T =>
        (((pool n) \ T).powersetCard (m-2*s)).image (fun R => T ∪ R)
  else ∅


private lemma poolSize {n : ℕ} (hn : 2 ≤ n) : n*n ≤ 4 * #(pool n) := by
  have h : (univ : Ed n) ⊆ pool n ∪ (pool n).image Prod.swap ∪
      (univ.image fun i : Fin n => (i,i)) := by
    rintro ⟨i,j⟩ _
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact mem_union_left _ (mem_union_left _ (by simp [pool,hij]))
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j,i), by simp [pool,hij], rfl⟩))
  have a := (card_le_card h).trans (card_union_le _ _)
  have b := a.trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _)) card_image_le)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at b
  nlinarith

private lemma badSize {n d s : ℕ} (hs : 0 < s) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hbig : (6912*d^2)*2^(6912*d^2) ≤ n) :
    4^s * #(bad n (d*n) s) ≤ (#(pool n)).choose (d*n) := by
  unfold bad
  split
  next h =>
    have hsmall : 6912*d^2*s ≤ n := by
      rcases le_total s (2^(6912*d^2)) with h' | h'
      · exact (Nat.mul_le_mul_left _ h').trans hbig
      · rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_log_of_pow_le (by decide) h')).trans h
    refine le_trans (Nat.mul_le_mul_left _ ?_) (badBound hs hd hsmall (poolSize hn))
    refine (unionBound _ _ ((s*s).choose (2*s) * (#(pool n)-2*s).choose (d*n-2*s)) ?_).trans
      (by simp)
    intro S hS
    have hc := (mem_powersetCard.mp hS).2
    refine (unionBound _ _ ((#(pool n)-2*s).choose (d*n-2*s)) ?_).trans ?_
    · intro T hT
      obtain ⟨ht,he⟩ := mem_powersetCard.mp hT
      refine card_image_le.trans ?_
      rw [card_powersetCard, card_sdiff_of_subset (ht.trans inter_subset_left), he]
    · rw [card_powersetCard]
      apply Nat.mul_le_mul_right
      apply Nat.choose_le_choose
      exact (card_le_card inter_subset_right).trans (by simp [hc])
  next => simp

private lemma geomBound (f : ℕ → ℕ) (M k : ℕ) (h : ∀ i, 4^(i+1)*f i ≤ M) :
    2 * (∑ i ∈ range k, f i) ≤ M := by
  induction k generalizing f M with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    have a := ih (fun i => f (i+1)) (M/4) (by
      intro i
      apply Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.mpr
      have := h (i+1)
      rw [pow_succ] at this
      convert this using 1
      ring)
    have b := h 0
    norm_num at b
    omega

private def good (n m : ℕ) : Finset (Ed n) :=
  (pool n).powersetCard m \ (range n).biUnion (fun i => bad n m (i+1))

private lemma sparse {n m s : ℕ} {E : Ed n} (he : E ∈ good n m)
    (S : Finset (Fin n)) (hc : #S = s) (hs : s * Nat.log 2 s ≤ n) :
    #(E ∩ (S ×ˢ S)) ≤ 2*s := by
  by_cases h : s = 0
  · simp [card_eq_zero.mp (hc.trans h), h]
  obtain ⟨a,b⟩ := mem_sdiff.mp he
  obtain ⟨a,c⟩ := mem_powersetCard.mp a
  by_contra! hh
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq hh.le
  have te := ht.trans inter_subset_left
  have sn : s ≤ n := by simpa [hc] using card_le_univ S
  apply b
  refine mem_biUnion.mpr ⟨s-1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s), bad, if_pos hs]
  refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hc⟩, ?_⟩
  refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨subset_inter (te.trans a)
    (ht.trans inter_subset_right), ct⟩, ?_⟩
  refine mem_image.mpr ⟨E \ T, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun x hx => mem_sdiff.mpr ⟨a (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  · rw [card_sdiff_of_subset te,c,ct]
  · ext x
    simp only [mem_union,Finset.mem_sdiff]
    exact ⟨fun hx => hx.elim (@te x) And.left, fun hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩⟩


private noncomputable def arcs {n : ℕ} (G : SimpleGraph (Fin n)) : Ed n :=
  univ.filter fun p => G.Adj p.1 p.2

/- 每条无向边计两个方向，故 4s 个有向对等价于至多 2s 条边。 -/
private def A : Family := fun n G =>
  ∀ s (e : Fin s ↪ Fin n), #(arcs (G.comap e)) ≤ 4*s

private def graph {n : ℕ} (E : Ed n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => (x,y) ∈ E

private lemma arcBound {n m s : ℕ} {E : Ed n} (he : E ∈ good n m)
    (hs : s * Nat.log 2 s ≤ n) (e : Fin s ↪ Fin n) :
    #(arcs ((graph E).comap e)) ≤ 4*s := by
  let S := univ.image e
  let T := E ∩ (S ×ˢ S)
  have h : #T ≤ 2*s := sparse he S (by simp [S, card_image_of_injective _ e.injective]) hs
  have h' : #(T ∪ T.image Prod.swap) ≤ 4*s := by
    have := (card_union_le T (T.image Prod.swap)).trans (Nat.add_le_add_left card_image_le _)
    omega
  refine le_trans (card_le_card_of_injOn (fun p => (e p.1,e p.2)) ?_ ?_) h'
  · rintro ⟨i,j⟩ hij
    have hi : e i ∈ S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have hj : e j ∈ S := mem_image.mpr ⟨j,mem_univ _,rfl⟩
    have ha := (mem_filter.mp hij).2
    simp only [SimpleGraph.comap_adj, graph, SimpleGraph.fromRel_adj] at ha
    rcases ha.2 with a | a
    · exact mem_union_left _ (mem_inter.mpr ⟨a,mem_product.mpr ⟨hi,hj⟩⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(e j,e i),
        mem_inter.mpr ⟨a,mem_product.mpr ⟨hj,hi⟩⟩, rfl⟩)
  · intro x _ y _ hxy
    exact Prod.ext (e.injective (congrArg Prod.fst hxy)) (e.injective (congrArg Prod.snd hxy))


private lemma recover {n m : ℕ} {E : Ed n} (he : E ∈ good n m) :
    (pool n) ∩ arcs (graph E) = E := by
  have a := (mem_powersetCard.mp (mem_sdiff.mp he).1).1
  ext ⟨i,j⟩
  simp only [pool, mem_inter,mem_filter,mem_univ,true_and,arcs,graph,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h,_,h' | h'⟩
    · exact h'
    · exact absurd (mem_filter.mp (a h')).2 (not_lt_of_ge h.le)
  · intro h
    have hij : i < j := (mem_filter.mp (a h)).2
    exact ⟨hij,hij.ne,Or.inl h⟩

private lemma goodCount (n m : ℕ) :
    #(good n m) ≤ {G | localClass A n G}.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn graph ?_ ?_
  · intro E he s hs e t f
    have hts : t ≤ s := by simpa using Fintype.card_le_of_injective f f.injective
    exact arcBound he ((Nat.mul_le_mul hts (Nat.log_mono_right hts)).trans hs) (f.trans e)
  · intro E he F hf h
    exact (recover he).symm.trans ((congrArg (fun G => pool n ∩ arcs G) h).trans (recover hf))

private lemma smallCount (n : ℕ) (hn : 2 ≤ n) :
    {G | A n G}.ncard ≤ 2 ^ (24 * (n * Nat.log 2 n)) := by
  let U : Ed n := univ
  let W := (range (4*n+1)).biUnion fun i => U.powersetCard i
  have h : {G | A n G}.ncard ≤ #W := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn arcs ?_ ?_
    · intro G hG
      have a : #(arcs G) ≤ 4*n := hG n (Function.Embedding.refl _)
      exact mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le a),
        mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
    · intro G _ H _ he
      ext i j
      have a : (i,j) ∈ arcs G ↔ (i,j) ∈ arcs H := by rw [he]
      simpa [arcs] using a
  have hw : #W ≤ (4*n+1)*(n*n)^(4*n) := by
    unfold W
    refine (unionBound _ _ ((n*n)^(4*n)) ?_).trans (by simp)
    intro i hi
    simp only [card_powersetCard,U,card_univ,Fintype.card_prod,Fintype.card_fin]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by positivity)
      (Nat.le_of_lt_succ (mem_range.mp hi)))
  have hn' : 4*n+1 ≤ n^4 := by
    have a : 4 ≤ n^2 := by nlinarith
    nlinarith [show n^2 * 4 ≤ n^2*n^2 from Nat.mul_le_mul_left _ a]
  have hl : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa)
  calc
    _ ≤ _ := h.trans hw
    _ ≤ n^4*(n*n)^(4*n) := Nat.mul_le_mul_right _ hn'
    _ = n^(4+8*n) := by rw [show n*n = n^2 by ring, ← pow_mul, ← pow_add]; ring_nf
    _ ≤ (2^(Nat.log 2 n + 1))^(4+8*n) :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) n).le _
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith


private lemma largeChoose {n N k : ℕ} (hN : n*n ≤ 4*N) (hn : (8*(2*k))^2 ≤ n)
    (hk : 1 ≤ k) : n^(k*n) ≤ N.choose (2*k*n) := by
  let m := 2*k*n
  have hn' : 8*(2*k) ≤ n := by nlinarith
  have a : n*n ≤ 8*(N+1-m) := by
    have b : 8*m ≤ n*n := by unfold m; nlinarith
    omega
  have b : m^2*n ≤ (N+1-m)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
    calc
      _ = (8*(2*k))^2*n^3 := by unfold m; ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hn
      _ = (n*n)^2 := by ring
      _ ≤ (8*(N+1-m))^2 := Nat.pow_le_pow_left a _
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
  calc
    _ ≤ m^m*n^(k*n) := Nat.mul_le_mul_right _ (Nat.factorial_le_pow m)
    _ = (m^2*n)^(k*n) := by rw [mul_pow (m^2) n, ← pow_mul, ← mul_assoc 2 k n]
    _ ≤ ((N+1-m)^2)^(k*n) := Nat.pow_le_pow_left b _
    _ = (N+1-m)^m := by rw [← pow_mul, ← mul_assoc 2 k n]
    _ ≤ N.descFactorial m := Nat.pow_sub_le_descFactorial _ _
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _


theorem OMA.solution : type_of% @OMA.S_mo_20135_c2.main := by
  refine ⟨A, ?_, ⟨24, eventually_atTop.2 ⟨2, smallCount⟩⟩, ?_⟩
  · intro n G h s e t f
    exact h t (f.trans e)
  intro D
  /- 对每个 D 固定边数 dn。各个 s 的违规比例至多为 4⁻ˢ，合计至多一半。 -/
  let d := 2*(D+1)
  have hd : 2 ≤ d := by unfold d; omega
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((8*d)^2),
    eventually_ge_atTop ((6912*d^2)*2^(6912*d^2))] with n hn hn' hbig
  let M := (#(pool n)).choose (d*n)
  have hM : 2 * 2^(D*(n*Nat.log 2 n)) ≤ M := by
    calc
      _ ≤ n^n * (2^Nat.log 2 n)^(D*n) := by
        rw [← pow_mul, show Nat.log 2 n * (D*n) = D*(n*Nat.log 2 n) by ring]
        exact Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by omega) _))
      _ ≤ n^n * n^(D*n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.pow_log_le_self 2 (by omega)) _)
      _ = n^((D+1)*n) := by rw [← pow_add]; ring_nf
      _ ≤ M := largeChoose (poolSize hn) hn' (by omega)
  have hb : 2 * #((range n).biUnion fun i => bad n (d*n) (i+1)) ≤ M :=
    (Nat.mul_le_mul_left _ card_biUnion_le).trans
      (geomBound (fun i => #(bad n (d*n) (i+1))) M n
        (fun i => badSize (by omega) hd hn hbig))
  apply le_trans _ (goodCount n (d*n))
  unfold good
  have h := le_card_sdiff ((range n).biUnion fun i => bad n (d*n) (i+1))
    ((pool n).powersetCard (d*n))
  rw [card_powersetCard] at h
  unfold M at *
  omega

