import OMAStatements.S_oeis_a286430_c2
open OMA.S_oeis_a286430_c2 Finset PowerSeries
open scoped Pointwise
namespace Water
noncomputable section
abbrev core (n : ℕ) := square 2 ((n:ℤ)-2)
abbrev rim (n : ℕ) := inside n \ core n
variable {n H : ℕ} {I W : Finset Cell} {h : Cell → ℕ}

lemma shift (a : Island n H h I W) (p : Cell) (hp : p ∈ I)
    (x y : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    p + (x,y) ∈ inside n := by
  by_cases e : p + (x,y) ∈ I
  · exact a.landInterior e
  exact a.waterInterior (a.surround (mem_sdiff.mpr
    ⟨mem_add.mpr ⟨p,hp,(x,y),by simpa [square] using And.intro hx hy,rfl⟩,e⟩))

lemma bound (a : Island n H h I W) : I ⊆ core n := by
  intro p hp
  have l := shift a p hp (-1) (-1) (by decide) (by decide)
  have u := shift a p hp 1 1 (by decide) (by decide)
  simp [inside,core,square] at l u ⊢
  omega

lemma inc : core n ⊆ inside n := by
  intro p hp
  simp [inside,core,square] at hp ⊢
  omega

lemma sub : inside n ⊆ board n := by
  intro p hp
  simp [inside,board,square] at hp ⊢
  omega

lemma cover (hn : 4 ≤ n) : halo (core n) = inside n := by
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,he⟩ := mem_add.mp h
    rw [← he]
    simp [core,inside,square] at hp hq ⊢
    omega
  · intro h
    simp [inside,square] at h
    let a := max 2 (min x ((n:ℤ)-2))
    let b := max 2 (min y ((n:ℤ)-2))
    apply mem_add.mpr
    refine ⟨(a,b),?_,(x-a,y-b),?_,?_⟩ <;> simp [core,square,a,b] <;> omega

lemma line (g : ℤ → Bool) (a b : ℤ) (hab : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → g i = g (i+1)) : g a = g b := by
  induction b, hab using Int.leInduction with
  | base => rfl
  | succ b hb ih =>
    exact (ih (fun i hi hi' => step i hi (by omega))).trans (step b hb (by omega))

lemma landLink : Linked Near (core n) := by
  intro f hf
  suffices ∀ p ∈ core n, f (2,2) = f p from
    fun p hp q hq => (this p hp).symm.trans (this q hq)
  rintro ⟨x,y⟩ h
  simp [core,square] at h
  refine (line (fun i => f (i,2)) 2 x (by omega) ?_).trans
    (line (fun i => f (x,i)) 2 y (by omega) ?_) <;>
    intro i hi hj <;> apply hf <;> simp [core,square,Near] <;> omega

lemma waterLink : Linked Rook (rim n) := by
  intro f hf
  let m := (n:ℤ)-1
  have top (x : ℤ) (hx : 1 ≤ x) (hu : x ≤ m) :
      f (1,1) = f (x,1) := by
    unfold m at hu
    apply line (fun i => f (i,1)) 1 x hx
    intro i hi hj
    apply hf <;> simp [rim,inside,core,square,Rook] <;> omega
  have left (y : ℤ) (hy : 1 ≤ y) (hu : y ≤ m) :
      f (1,1) = f (1,y) := by
    unfold m at hu
    apply line (fun i => f (1,i)) 1 y hy
    intro i hi hj
    apply hf <;> simp [rim,inside,core,square,Rook] <;> omega
  suffices ∀ p ∈ rim n, f (1,1) = f p from
    fun p hp q hq => (this p hp).symm.trans (this q hq)
  rintro ⟨x,y⟩ h
  simp [rim,inside,core,square] at h
  by_cases e : x = 1 ∨ x = (n:ℤ)-1
  · refine (top x (by omega) (by unfold m; omega)).trans
      (line (fun i => f (x,i)) 1 y (by omega) ?_)
    intro i hi hj
    apply hf <;> simp [rim,inside,core,square,Rook] <;> omega
  · refine (left y (by omega) (by unfold m; omega)).trans
      (line (fun i => f (i,y)) 1 x (by omega) ?_)
    intro i hi hj
    apply hf <;> simp [rim,inside,core,square,Rook] <;> omega

lemma labels (S : Finset Cell) : ∃ f : Cell → ℕ,
    Set.InjOn f (S : Set Cell) ∧ (∀ p ∈ S, 1 ≤ f p ∧ f p ≤ S.card) ∧
    2 * ∑ p ∈ S, f p = S.card * (S.card+1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨f,hf,b,t⟩ := ih
    let g := fun p => if p = a then S.card+1 else f p
    have eg : ∀ p ∈ S, g p = f p := fun p hp =>
      if_neg (show p ≠ a from fun e => ha (e ▸ hp))
    have ga : g a = S.card+1 := if_pos rfl
    refine ⟨g,?_,?_,?_⟩
    · intro p hp0 q hq0 e
      rcases mem_insert.mp hp0 with rfl|hp <;> rcases mem_insert.mp hq0 with rfl|hq
      · rfl
      · rw [ga,eg q hq] at e
        have := b q hq
        omega
      · rw [eg p hp,ga] at e
        have := b p hp
        omega
      · rw [eg p hp,eg q hq] at e
        exact hf hp hq e
    · intro p hp
      rw [card_insert_of_notMem ha]
      rcases mem_insert.mp hp with rfl|hp
      · rw [ga]; omega
      rw [eg p hp]
      have := b p hp
      omega
    · rw [sum_insert ha,ga,sum_congr rfl eg,card_insert_of_notMem ha]
      nlinarith


lemma lower (S : Finset Cell) (f : Cell → ℕ) (inj : Set.InjOn f (S : Set Cell))
    (pos : ∀ p ∈ S, 1 ≤ f p) : S.card*(S.card+1) ≤ 2 * ∑ p ∈ S, f p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨x,hx,mx⟩ := exists_max_image S f ne
    have le : S.card ≤ f x := by
      have h : S.card ≤ (Icc 1 (f x)).card :=
        card_le_card_of_injOn f (fun p hp => mem_Icc.mpr ⟨pos p hp,mx p hp⟩) inj
      simpa using h
    have h := ih (S.erase x) (erase_ssubset hx) (inj.mono (by simp))
      (fun p hp => pos p (mem_of_mem_erase hp))
    have c := card_erase_add_one hx
    rw [← add_sum_erase S f hx]
    rw [← c] at le ⊢
    nlinarith

lemma build (B S : Finset Cell) (s : Cell) (sb : S ⊆ B) (hs : s ∈ B) (ns : s ∉ S) :
    ∃ f : Cell → ℕ, Set.InjOn f (B : Set Cell) ∧
      (∀ p ∈ B, 1 ≤ f p ∧ f p ≤ B.card) ∧
      f s = S.card+1 ∧ (∀ p ∈ S, f p < S.card+1) ∧
      (∀ p ∈ B, p ∉ S → p ≠ s → S.card+1 < f p) ∧
      2 * volume f (S.card+1) S = S.card*(S.card+1) := by
  let D := B \ insert s S
  have c := card_sdiff_add_card_eq_card (show insert s S ⊆ B from insert_subset hs sb)
  rw [card_insert_of_notMem ns] at c
  change D.card + (S.card+1) = B.card at c
  obtain ⟨u,iu,bu,tu⟩ := labels S
  obtain ⟨v,iv,bv,_⟩ := labels D
  let f := fun p => if p ∈ S then S.card+1-u p else
    if p = s then S.card+1 else S.card+1+v p
  have fs : f s = S.card+1 := by simp [f,ns]
  have low (p) (hp : p ∈ S) : 1 ≤ f p ∧ f p < S.card+1 ∧
      S.card+1-f p = u p := by
    have := bu p hp
    simp only [f,if_pos hp]
    omega
  have high (p) (hp : p ∈ D) : S.card+1 < f p ∧ f p ≤ B.card ∧
      f p = S.card+1+v p := by
    obtain ⟨lo,up⟩ := bv p hp
    have np : p ∉ S := fun e => (mem_sdiff.mp hp).2 (mem_insert_of_mem e)
    have ne : p ≠ s := fun e => (mem_sdiff.mp hp).2 (by simp [e])
    simp only [f,if_neg np,if_neg ne]
    exact ⟨Nat.lt_add_of_pos_right lo, by rw [Nat.add_comm,← c]; exact Nat.add_le_add_right up _,trivial⟩
  have splitB (p) (hp : p ∈ B) : p = s ∨ p ∈ S ∨ p ∈ D := by
    simp [D,hp]
    tauto
  refine ⟨f,?_,?_,fs,fun p hp => (low p hp).2.1,?_,?_⟩
  · intro p hp q hq e
    rcases splitB p hp with rfl|pl|ph <;> rcases splitB q hq with rfl|ql|qh
    · rfl
    · have := low q ql; omega
    · have := high q qh; omega
    · have := low p pl; omega
    · have := low p pl
      have := low q ql
      exact iu pl ql (by omega)
    · have := low p pl
      have := high q qh
      omega
    · have := high p ph; omega
    · have := high p ph
      have := low q ql
      omega
    · have := high p ph
      have := high q qh
      exact iv ph qh (by omega)
  · intro p hp
    rcases splitB p hp with rfl|pl|ph
    · omega
    · have := low p pl; omega
    · have := high p ph; omega
  · intro p hp np ne
    exact (high p (by simp [D,hp,np,ne])).1
  · unfold volume
    rw [sum_congr rfl (show ∀ p ∈ S, S.card+1-f p = u p from fun p hp => (low p hp).2.2)]
    exact tu

lemma witness (hn : 4 ≤ n) : ∃ f H, Terrain n f ∧ Island n H f (core n) (rim n) ∧
    2 * volume f H (rim n) = (rim n).card*((rim n).card+1) := by
  let s : Cell := (0,1)
  have hs : s ∈ board n := by simp [s,board,square]; omega
  have ns : s ∉ inside n := by simp [s,inside,square]
  have rs : rim n ⊆ board n := sdiff_subset.trans sub
  obtain ⟨f,inj,b,fs,wet,high,t⟩ := build (board n) (rim n) s rs hs
    (fun h => ns (mem_sdiff.mp h).1)
  have c : (board n).card = (n+1)^2 := by
    simp [board,square,Int.card_Icc,pow_two]
  refine ⟨f,(rim n).card+1,⟨by simpa [c] using b,inj⟩,?_,t⟩
  refine ⟨⟨(2,2),by simp [core,square]; omega⟩,inc,sdiff_subset,landLink,waterLink,
    ?_,wet,by rw [cover hn],?_,?_⟩
  · intro p hp
    exact high p (sub (inc hp)) (fun e => (mem_sdiff.mp e).2 hp)
      (fun e => ns (e ▸ inc hp))
  · intro p _ q hq _ nq
    by_cases e : q = s
    · exact (e ▸ fs.symm.le : _)
    exact (high q hq nq e).le
  · exact ⟨(1,1),by simp [rim,inside,core,square]; omega,s,hs,
      by simp [s,Rook],fs,s,mem_sdiff.mpr ⟨hs,ns⟩,.refl⟩

lemma optimal (hn : 4 ≤ n) :
    2 * leastWater n = (rim n).card*((rim n).card+1) := by
  obtain ⟨f,L,t,a,v⟩ := witness hn
  have lg : largest n = (core n).card := by
    apply IsGreatest.csSup_eq
    refine ⟨Or.inr ⟨f,L,core n,rim n,t,a,rfl⟩,?_⟩
    rintro k (rfl|⟨g,M,J,U,_,j,rfl⟩)
    · exact Nat.zero_le _
    exact card_le_card (bound j)
  have eq : leastWater n = volume f L (rim n) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨f,L,core n,rim n,t,a,lg.symm,rfl⟩,?_⟩
    rintro k ⟨g,M,J,U,tg,j,c,rfl⟩
    have e := eq_of_subset_of_card_le (bound j) (c.trans lg).symm.le
    subst J
    have r : rim n ⊆ U := by
      have z := j.surround
      rw [cover hn] at z
      exact z
    have l := lower U (fun p => M-g p) (by
      intro p hp q hq he
      have b := j.wet p hp
      have d := j.wet q hq
      apply tg.inj (sub (j.waterInterior hp)) (sub (j.waterInterior hq))
      dsimp at he
      omega) (by intro p hp; have := j.wet p hp; omega)
    have m := card_le_card r
    have z := Nat.mul_le_mul m (Nat.add_le_add_right m 1)
    unfold volume at *
    omega
  rw [eq,v]

lemma small (hn : n < 4) : leastWater n = 0 := by
  have e : volumes n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro k ⟨f,L,J,U,_,j,_,_⟩
    obtain ⟨p,hp⟩ := j.land
    have b := bound j hp
    simp [core,square] at b
    omega
  simp [leastWater,e]

lemma formula (n : ℕ) (hn : 4 ≤ n) :
    (leastWater n : ℤ) = 8*(n:ℤ)^2-30*n+28 := by
  have c := card_sdiff_add_card_eq_card (@inc n)
  change (rim n).card + (core n).card = (inside n).card at c
  have d : ((rim n).card : ℤ) = 4*n-8 := by
    have z := congrArg (fun k : ℕ => (k : ℤ)) c
    simp only [core,inside,square,card_product,Int.card_Icc,Nat.cast_add,Nat.cast_mul,
      Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-2+1-2 by omega),
      Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-1+1-1 by omega)] at z
    linarith
  have z := congrArg (fun k : ℕ => (k : ℤ)) (optimal hn)
  push_cast at z
  rw [d] at z
  linarith

lemma recurrence (n : ℕ) (hn : 6 < n) :
    (leastWater n:ℤ) = 3*(leastWater (n-1):ℤ)-3*(leastWater (n-2):ℤ)+leastWater (n-3) := by
  rw [formula n (by omega),formula (n-1) (by omega),formula (n-2) (by omega),
    formula (n-3) (by omega)]
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n)]
  norm_num
  ring

lemma gf : series leastWater*(1-X)^3 = 2*X^4*(18-15*X+5*X^2) := by
  let F := series leastWater
  have e : F*(1-X)^3 = F - (3:ℕ) • (F*X^1) + (3:ℕ) • (F*X^2) - F*X^3 := by
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have d : (2*X^4*(18-15*X+5*X^2) : OMA.S_oeis_a286430_c2.Series) =
      (36:ℕ) • X^4 - (30:ℕ) • X^5 + (10:ℕ) • X^6 := by
    simp only [nsmul_eq_mul]
    push_cast
    ring
  change F * _ = _
  rw [e,d]
  apply PowerSeries.ext
  intro k
  simp only [map_sub,map_add,map_nsmul,coeff_X_pow,coeff_mul_X_pow',F,series,
    coeff_mk]
  simp only [nsmul_eq_mul]
  by_cases hk : 6 < k
  · simp only [if_pos (show 1 ≤ k by omega),if_pos (show 2 ≤ k by omega),
      if_pos (show 3 ≤ k by omega),if_neg (show k ≠ 4 by omega),
      if_neg (show k ≠ 5 by omega),if_neg (show k ≠ 6 by omega)]
    push_cast
    linarith [recurrence k hk]
  · have h4 := formula 4 (by decide)
    have h5 := formula 5 (by decide)
    have h6 := formula 6 (by decide)
    have k6 : k ≤ 6 := by omega
    interval_cases k <;> norm_num [small (n:=0) (by decide),small (n:=1) (by decide),
      small (n:=2) (by decide),small (n:=3) (by decide),h4,h5,h6]

end
end Water

theorem OMA.solution : type_of% @OMA.S_oeis_a286430_c2.main :=
  ⟨Water.formula, Water.recurrence, Water.gf⟩
