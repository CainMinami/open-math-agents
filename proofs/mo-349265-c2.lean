import OMAStatements.S_mo_349265_c2
open OMA.S_mo_349265_c2
namespace TripleProof

private lemma bound {t : T} {x : ℕ} (h : Valid t) (hx : Has t x) :
    t ≤ (x^2,x^2,x^2) := by
  obtain ⟨a,b,c⟩ := t
  change 0 < a ∧ a ≤ b ∧ a^2 + b^2 = c^2 at h
  obtain ⟨ha,hb,e⟩ := h
  have bc : b < c := by nlinarith
  have ca : c ≤ a^2 := by nlinarith [Nat.pow_le_pow_left (show b+1 ≤ c by omega) 2]
  change a ≤ x^2 ∧ b ≤ x^2 ∧ c ≤ x^2
  change x = a ∨ x = b ∨ x = c at hx
  rcases hx with rfl | rfl | rfl <;> constructor <;> try constructor
  all_goals nlinarith

private lemma earlier {s : T} {m n : ℕ} (h : m ≤ n) (hs : s ∈ round n) :
    s ∈ round m := by
  induction h with
  | refl => exact hs
  | step _ ih => exact ih hs.1

private lemma neighbor {t : T} (ht : Stable t) {x : ℕ} (hx : Has t x) :
    ∃ s, Stable s ∧ s ≠ t ∧ Has s x := by
  classical
  by_contra bad
  let A : Set T := {s | Valid s ∧ s ≠ t ∧ Has s x}
  have fin : A.Finite := (Set.finite_Iic (x^2,x^2,x^2)).subset
    (fun _ hs => bound hs.1 hs.2.2)
  have out (s : T) (hs : s ∈ A) : ∃ n, s ∉ round n := by
    by_contra! hn
    exact bad ⟨s,hn,hs.2⟩
  choose f hf using out
  let := fin.fintype
  obtain ⟨N,hN⟩ := (Set.finite_univ.image (fun s : A => f s.val s.property)).bddAbove
  obtain ⟨s,hs,ne,mem⟩ := (ht (N+1)).2 x hx
  have sa : s ∈ A := ⟨earlier (Nat.zero_le _) hs,ne,mem⟩
  exact hf s sa (earlier (hN (Set.mem_image_of_mem _ (show (⟨s,sa⟩ : A) ∈ Set.univ from trivial))) hs)

private lemma sq (a : ℕ) :
    (a^2 % 16 = 0 ∧ 4 ∣ a) ∨ a^2 % 16 = 1 ∨ a^2 % 16 = 4 ∨ a^2 % 16 = 9 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 16)
  generalize he : a % 16 = r at *
  interval_cases r <;> norm_num <;> omega

private lemma leg {t : T} (h : Valid t) : ∃ y, Has t y ∧ 4 ∣ y := by
  obtain ⟨a,b,c⟩ := t
  have e : a^2 + b^2 = c^2 := h.2.2
  by_cases ha : 4 ∣ a
  · exact ⟨a,Or.inl rfl,ha⟩
  by_cases hb : 4 ∣ b
  · exact ⟨b,Or.inr (Or.inl rfl),hb⟩
  have sa := sq a
  have sb := sq b
  have sc := sq c
  omega

private lemma long (u : ℕ) (hu : 12 ≤ u) :
    ∃ v w : ℕ, 2*u < v ∧ u^2 + v^2 = w^2 := by
  obtain ⟨k,hk⟩ : ∃ k, u = 2*k ∨ u = 2*k+1 := ⟨u/2,by omega⟩
  rcases hk with rfl | rfl
  · refine ⟨k^2-1,k^2+1,?_,?_⟩
    · have : 6 ≤ k := by omega
      have : 4*k+1 < k^2 := by nlinarith
      omega
    · have : 1 ≤ k^2 := by nlinarith
      zify [this]
      ring
  · exact ⟨2*k*(k+1),2*k*(k+1)+1,by nlinarith,by ring⟩

private def mulT (t : T) (i : ℕ) : T := (i*t.1,i*t.2.1,i*t.2.2)

private lemma pos {t : T} (ht : Valid t) {i : ℕ} (hi : Has t i) : 0 < i := by
  obtain ⟨a,b,c⟩ := t
  simp only [Valid, Has] at ht hi
  rcases hi with rfl | rfl | rfl <;> nlinarith [ht.1,ht.2.1,ht.2.2]

private lemma scaled {t : T} (ht : Valid t) {i : ℕ} (hi : 0 < i) :
    Valid (mulT t i) := by
  refine ⟨Nat.mul_pos hi ht.1,Nat.mul_le_mul_left i ht.2.1,?_⟩
  simp only [mulT,mul_pow,← mul_add,ht.2.2]

private lemma entries (t : T) (i x : ℕ) :
    Has (mulT t i) x ↔ ∃ j, Has t j ∧ x = i*j := by
  simp [Has,mulT,or_and_right,exists_or]

private lemma stays {F : Set T} (h : Supported F) : ∀ t ∈ F, Stable t := by
  intro t ht n
  induction n generalizing t with
  | zero => exact (h t ht).1
  | succ n ih =>
    refine ⟨ih t ht,fun x hx => ?_⟩
    obtain ⟨s,hs,ne,mem⟩ := (h t ht).2 x hx
    exact ⟨s,ih s hs,ne,mem⟩

private lemma grid (u : ℕ) (hu : 12 ≤ u) :
    ∃ F : Set T, F.Finite ∧ Supported F ∧ ∃ t ∈ F, Has t (4*u) := by
  obtain ⟨v,w,hv,hw⟩ := long u hu
  let A : T := (3,4,5)
  let B : T := (u,v,w)
  have ha : Valid A := ⟨by norm_num [A],by norm_num [A],by norm_num [A]⟩
  have hb : Valid B := ⟨by change 0 < u; omega,by change u ≤ v; omega,hw⟩
  let I (t : T) : Set ℕ := {i | Has t i}
  have fin (t : T) : (I t).Finite := by
    exact (Set.finite_singleton t.2.2 |>.insert t.2.1 |>.insert t.1)
  let F := (mulT B '' I A) ∪ (mulT A '' I B)
  have diff (i j : ℕ) (hi : i ∈ I A) : mulT B i ≠ mulT A j := by
    intro e
    have e₁ : i*u = j*3 := congrArg Prod.fst e
    have e₂ : i*v = j*4 := congrArg (fun t : T => t.2.1) e
    nlinarith [Nat.mul_lt_mul_of_pos_left hv (pos ha hi)]
  refine ⟨F,((fin A).image _).union ((fin B).image _),?_,
    mulT B 4,Or.inl ⟨4,Or.inr (Or.inl rfl),rfl⟩,Or.inl rfl⟩
  rintro t (⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩)
  · refine ⟨scaled hb (pos ha hi),fun x hx => ?_⟩
    obtain ⟨j,hj,rfl⟩ := (entries B i x).mp hx
    exact ⟨mulT A j,Or.inr ⟨j,hj,rfl⟩,(diff i j hi).symm,
      (entries A j _).mpr ⟨i,hi,mul_comm _ _⟩⟩
  · refine ⟨scaled ha (pos hb hj),fun x hx => ?_⟩
    obtain ⟨i,hi,rfl⟩ := (entries A j x).mp hx
    exact ⟨mulT B i,Or.inl ⟨i,hi,rfl⟩,diff i j hi,
      (entries B i _).mpr ⟨j,hj,mul_comm _ _⟩⟩

end TripleProof
open TripleProof

theorem OMA.solution : type_of% @OMA.S_mo_349265_c2.main := by
  rintro x ⟨t,ht,hx⟩
  by_cases big : ∃ u, 12 ≤ u ∧ Connected x (4*u)
  · obtain ⟨u,hu,conn⟩ := big
    obtain ⟨F,hf,hs,s,mem,h⟩ := grid u hu
    exact ⟨F,hf,hs,stays hs,s,mem,4*u,h,conn⟩
  let F : Set T := {s | Stable s ∧ ∃ z, Has s z ∧ Connected x z}
  have reach (s : T) (hs : s ∈ F) (y : ℕ) (hy : Has s y) : Connected x y := by
    obtain ⟨st,z,hz,hc⟩ := hs
    exact Relation.ReflTransGen.tail hc ⟨s,st,hz,hy⟩
  have reflx : Connected x x := Relation.ReflTransGen.refl
  refine ⟨F,?_,?_,fun _ hs => hs.1,t,⟨ht,x,hx,reflx⟩,x,hx,reflx⟩
  · apply (Set.finite_Iic ((48:ℕ)^2,(48:ℕ)^2,(48:ℕ)^2)).subset
    intro s hs
    have val : Valid s := hs.1 0
    obtain ⟨y,hy,u,rfl⟩ := leg val
    have small : 4*u ≤ 48 := by
      have : ¬ 12 ≤ u := fun hu => big ⟨u,hu,reach s hs _ hy⟩
      omega
    have h := Nat.pow_le_pow_left small 2
    exact le_trans (bound val hy) ⟨h,h,h⟩
  · intro s hs
    refine ⟨hs.1 0,fun y hy => ?_⟩
    obtain ⟨r,hr,ne,mem⟩ := neighbor hs.1 hy
    exact ⟨r,⟨hr,y,mem,reach s hs y hy⟩,ne,mem⟩
