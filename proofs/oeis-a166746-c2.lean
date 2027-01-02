import OMAStatements.S_oeis_a166746_c2

open Filter Topology Finset
namespace OMA.S_oeis_a166746_c2

private theorem inWords (x : Word) (n : ℕ) : x ∈ words n ↔ x.length ≤ n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih => cases x <;> simp [words, ih]

private theorem mem (x : Word) (n : ℕ) :
    x ∈ theorems n ↔ x.length ≤ n ∧ Taut x := by
  classical
  simp [theorems, inWords]

/-- Skip to the closing parenthesis of the current group, with k nested groups open. -/
private def scan : Word → ℕ → Word
  | [], _ => []
  | d :: xs, k =>
    if d = 9 then scan xs (k+1) else if d = 0 then
      match k with
      | 0 => xs
      | j+1 => scan xs j
    else scan xs k

private theorem balanced {b x p} (h : Reads b x p) (t : Word) (k : ℕ) :
    scan (x ++ t) k = scan t k := by
  induction h generalizing t k with
  | var hne hd =>
    clear hne
    rename_i b x
    induction x with
    | nil => rfl
    | cons d xs ih =>
      have e := hd d (by simp)
      have r := ih (fun a ha => hd a (by simp [ha]))
      rcases e with rfl | rfl <;> simpa [scan] using r
  | neg _ ih => simpa [scan] using ih t k
  | group _ ih =>
    simp only [List.cons_append, List.append_assoc]
    change scan ( _ ++ 0 :: t) (k+1) = _
    rw [ih]
    rfl
  | binary op _ _ _ il ir =>
    rw [List.append_assoc, il, List.cons_append]
    cases op <;> exact ir t k

private def wrap (x : Word) : Word := 9 :: (x ++ [0])

private theorem wrap_inj : Function.Injective wrap := by
  intro x y h
  exact List.append_cancel_right (List.cons.inj h).2

private def joinWords (z : Word × Word) : Word := wrap z.1 ++ 6 :: wrap z.2

private theorem recover {x y : Word} (hx : Taut x) :
    scan (joinWords (x,y)).tail 0 = 6 :: wrap y := by
  obtain ⟨p,h,_⟩ := hx
  change scan ((x ++ [0]) ++ 6 :: wrap y) 0 = _
  rw [List.append_assoc, balanced h]
  rfl

private theorem uniquePair {u v : Word × Word} (hu : Taut u.1) (hv : Taut v.1)
    (e : joinWords u = joinWords v) : u = v := by
  obtain ⟨x,y⟩ := u
  obtain ⟨z,w⟩ := v
  have r := congrArg (fun s : Word => scan s.tail 0) e
  change scan (joinWords (x,y)).tail 0 = scan (joinWords (z,w)).tail 0 at r
  rw [recover hu, recover hv] at r
  have hy : y = w := wrap_inj (List.cons.inj r).2
  subst w
  exact Prod.ext (wrap_inj (List.append_cancel_right
    (show wrap x ++ 6 :: wrap y = wrap z ++ 6 :: wrap y from e))) rfl

private theorem joined {x y : Word} (hx : Taut x) (hy : Taut y) :
    Taut (joinWords (x,y)) := by
  obtain ⟨p,hp,tp⟩ := hx
  obtain ⟨q,hq,_⟩ := hy
  exact ⟨_, Reads.binary .disj (by decide : (6 : Fin 10).val ≤ 8)
    (.group hp) (.group hq), fun v => Or.inl (tp v)⟩

private theorem grows (n : ℕ) (hn : 1 ≤ n) : a n + 1 ≤ a (n+2) := by
  have ha : ∀ b, Reads b [1] (fun v => v [1]) :=
    fun _ => .var (by simp) (by simp)
  have ht : Taut [1,7,1] :=
    ⟨_, Reads.binary .imp (by decide : (7 : Fin 10).val ≤ 8) (ha _) (ha _),
      fun _ h => h⟩
  have hsub : insert ([1,7,1] : Word) ((theorems n).image wrap) ⊆ theorems (n+2) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact (mem _ _).mpr ⟨by simp; omega, ht⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨yl,p,hp,tp⟩ := (mem _ _).mp hy
    exact (mem _ _).mpr ⟨by simp [wrap]; omega, p, .group hp, tp⟩
  have hout : ([1,7,1] : Word) ∉ (theorems n).image wrap := by
    simp [wrap]
  have h := card_le_card hsub
  rw [card_insert_of_notMem hout, card_image_of_injective _ wrap_inj] at h
  exact h

private noncomputable def layer (i : ℕ) := theorems (i+1) \ theorems i

private theorem inLayer {i : ℕ} {x : Word} (h : x ∈ layer i) :
    x.length = i+1 ∧ Taut x := by
  obtain ⟨pos,neg⟩ := Finset.mem_sdiff.mp h
  obtain ⟨le,t⟩ := (mem _ _).mp pos
  have lt : ¬ x.length ≤ i := fun e => neg ((mem _ _).mpr ⟨e,t⟩)
  exact ⟨by omega, t⟩

private theorem layerCard (i : ℕ) :
    ((layer i).card : ℝ) = (a (i+1) : ℝ) - a i := by
  have s : theorems i ⊆ theorems (i+1) := by
    intro x hx
    rw [mem] at hx ⊢
    exact ⟨by omega, hx.2⟩
  rw [layer, card_sdiff_of_subset s, Nat.cast_sub (card_le_card s)]
  rfl

/-- Vary the length of the left formula. The same output cannot occur
for two different lengths, since the closing delimiter is recoverable. -/
private theorem convolution (n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n) :
    (∑ i ∈ s, (layer i).card * a (n-i)) ≤ a (n+6) := by
  let pairs := fun i => layer i ×ˢ theorems (n-i)
  have hd : (↑s : Set ℕ).PairwiseDisjoint pairs := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    have h1 := (inLayer (mem_product.mp hi).1).1
    have h2 := (inLayer (mem_product.mp hj).1).1
    omega
  have good : ∀ z ∈ s.biUnion pairs, Taut z.1 ∧ joinWords z ∈ theorems (n+6) := by
    rintro ⟨x,y⟩ hz
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hl,ht⟩ := inLayer hx
    obtain ⟨hr,hu⟩ := (mem _ _).mp hy
    have := hs i hi
    refine ⟨ht, (mem _ _).mpr ⟨?_, joined ht hu⟩⟩
    simp [joinWords, wrap] at hl hr ⊢
    omega
  have hsub : (s.biUnion pairs).image joinWords ⊆ theorems (n+6) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact (good z hz).2
  have inj : Set.InjOn joinWords ↑(s.biUnion pairs) :=
    fun _ hx _ hy e => uniquePair (good _ hx).1 (good _ hy).1 e
  have h := card_le_card hsub
  rw [card_image_iff.mpr inj, card_biUnion hd] at h
  simpa only [pairs, card_product, a] using h

private theorem base_gt_one {D C : ℝ} (hD : 0 < D)
    (h : Tendsto (fun n : ℕ => (a n : ℝ) / D ^ n) atTop (𝓝 C)) : 1 < D := by
  by_contra! le
  obtain ⟨n, hn, h1, h2⟩ := ((eventually_ge_atTop 1).and
    ((h.eventually_const_le (show C-1/3 < C by linarith)).and
      ((h.comp (tendsto_add_atTop_nat 2)).eventually_le_const
        (show C < C+1/3 by linarith)))).exists
  change (a (n+2) : ℝ) / D^(n+2) ≤ C+1/3 at h2
  have h3 : (a n : ℝ) + 1 ≤ a (n+2) := by exact_mod_cast grows n hn
  have h4 : (a n : ℝ) / D^n + 1 ≤ (a (n+2) : ℝ) / D^(n+2) := by
    calc
      _ ≤ ((a n : ℝ) + 1) / D^n := by
        rw [add_div]
        exact add_le_add_right (one_le_div (by positivity) |>.mpr
          (pow_le_one₀ hD.le le)) _
      _ ≤ (a (n+2) : ℝ) / D^n := div_le_div_of_nonneg_right h3 (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one hD.le le (by omega))
  linarith


private theorem layer_limit {D C : ℝ} (hD : 0 < D)
    (h : Tendsto (fun n : ℕ => (a n : ℝ) / D ^ n) atTop (𝓝 C)) :
    Tendsto (fun i => ((layer i).card : ℝ) / D^i) atTop (𝓝 (D*C-C)) := by
  refine (((h.comp (tendsto_add_atTop_nat 1)).const_mul D).sub h).congr' ?_
  filter_upwards with i
  change D * ((a (i+1) : ℝ) / D^(i+1)) - (a i : ℝ) / D^i = _
  rw [layerCard, pow_succ]
  field_simp

/-- After normalization, each admissible split contributes a fixed positive
amount for sufficiently large lengths, contradicting boundedness. -/
private theorem impossible {D C : ℝ} (hD : 0 < D) (hC : 0 < C)
    (h : Tendsto (fun n : ℕ => (a n : ℝ) / D ^ n) atTop (𝓝 C)) : False := by
  have gt := base_gt_one hD h
  let L := (D*C-C)/2
  have delta : 0 < D*C-C := by nlinarith
  have lp : 0 < L := half_pos delta
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((layer_limit hD h).eventually_const_le (half_lt_self delta)).and
    ((h.eventually_const_le (half_lt_self hC)).and
      (h.eventually_le_const (show C < C+1 by linarith))))
  obtain ⟨k,hk⟩ := exists_nat_gt ((C+1)*D^6 / (L*(C/2)))
  have big := (div_lt_iff₀ (show 0 < L*(C/2) by positivity)).mp hk
  let n := N+k+N
  let s := Finset.Ico N (N+k)
  have bounds : ∀ i ∈ s, N ≤ i ∧ i ≤ n ∧ N ≤ n-i := by
    intro i hi
    obtain ⟨_,_⟩ := Finset.mem_Ico.mp hi
    dsimp [n]
    omega
  have lower : (k : ℝ) * (L*(C/2)) ≤ (a (n+6) : ℝ) / D^n := by
    calc
      _ = ∑ _i ∈ s, L*(C/2) := by simp [s, Nat.card_Ico]
      _ ≤ ∑ i ∈ s, (((layer i).card : ℝ) * a (n-i)) / D^n := by
        apply sum_le_sum
        intro i hi
        obtain ⟨lo,mid,hi'⟩ := bounds i hi
        have hm := mul_le_mul (show L ≤ ((layer i).card : ℝ) / D^i from (hN i lo).1)
          (show C/2 ≤ (a (n-i) : ℝ) / D^(n-i) from (hN _ hi').2.1)
          (half_pos hC).le (by positivity)
        conv_rhs at hm => rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le mid]
        exact hm
      _ ≤ _ := by
        rw [← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast convolution n s (fun i hi => (bounds i hi).2.1)
  have upper : (a (n+6) : ℝ) / D^(n+6) ≤ C+1 :=
    (hN (n+6) (by dsimp [n]; omega)).2.2
  rw [pow_add, ← div_div] at upper
  exact (not_lt_of_ge (lower.trans ((div_le_iff₀ (by positivity)).mp upper))) big

end OMA.S_oeis_a166746_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a166746_c2.main) := by
  rintro ⟨D,hD,C,hC,h⟩
  exact OMA.S_oeis_a166746_c2.impossible hD hC h
