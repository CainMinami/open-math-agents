import OMAStatements.S_mo_515131_c3

/-!
Proof of `OMA.S_mo_515131_c3.main`, adapting the framework of `mo-515131-c2`.

Part 1 (coded reduction in `RCA_0`): a cut `x` is assigned to the least index `r` whose closed set
contains it. The output code records a rational interval `(a, b)` around `x` and a bound `B` for the
witnesses showing that every earlier index misses `x`, so it is `Delta^0_0`-definable. A single
`Sigma^0_1` induction finds `r`, `a`, `b` and `B` together.
Part 2 (uncoded reduction): codes the family via `BOOT` and invokes Part 1.
-/

namespace OMA.P_mo_515131_c3

open OMA.S_mo_515131_c3

section Part1

variable {N : Type} [LinearOrder N] (M : Arithmetic N)

lemma rca_comp_delta0 (h : RCA₀ M) {P : N → Prop} (hP : Delta0 M (fun z => P (M.fst z))) :
    {z | P z} ∈ M.sets :=
  have : Nonempty N := ⟨M.zero⟩
  h.comp ⟨fun z _ => P z, hP, fun _ => (exists_const N).symm⟩
    ⟨fun z _ => ¬ P z, .neg hP, fun _ => (exists_const N).symm⟩

def GoodBound (Q X : Set N) (n m a b B : N) : Prop :=
  ∀ t, t ≤ m → t < m → M.fst t ≤ n →
    ∃ c, c ≤ B ∧ ∃ d, d ≤ B ∧
      M.pair t (M.pair c d) ∈ X ∧ Below M Q c a ∧ Below M Q b d

def Output (Q X : Set N) (n : N) : Set N :=
  {z |
    let l := M.snd (M.fst z)
    let m := M.pair (M.fst (M.fst z)) (M.fst l)
    let a := M.fst (M.fst (M.snd l))
    let b := M.snd (M.fst (M.snd l))
    ¬ GoodBound M Q X n m a b (M.snd (M.snd l)) ∨ M.pair m (M.snd z) ∈ X ∨
      M.snd (M.snd z) = a ∨ M.fst (M.snd z) = b}

def Hit (Q X x : Set N) (n m : N) : Prop :=
  M.fst m ≤ n ∧ ClosedAt M Q X m x

lemma no_hit {Q X x : Set N} {n m a b B t : N} (hg : GoodBound M Q X n m a b B)
    (ha : ¬ Above M Q x a) (hb : b ∉ x) (ht : t < m) : ¬ Hit M Q X x n t := fun ⟨htn, htx⟩ => by
  obtain ⟨c, _, d, _, he, ca, bd⟩ := hg t ht.le ht htn
  exact htx c d he (of_not_not fun hc => ha ⟨c, hc, ca⟩) ⟨b, hb, bd⟩

lemma first_hit (h : RCA₀ M) {Q X x : Set N} (hq : RationalOrder M Q) (hX : X ∈ M.sets)
    (hx : RealCut M Q x) {n : N} (hex : ∃ m, Hit M Q X x n m) :
    ∃ r, Hit M Q X x n r ∧ ∃ a b B, ¬ Above M Q x a ∧ b ∉ x ∧ GoodBound M Q X n r a b B := by
  obtain ⟨hQ, _, tr, tri, _⟩ := id hq
  obtain ⟨hxm, ⟨a, ha⟩, ⟨b, hb⟩, down, up⟩ := id hx
  have below : ∀ a ∈ x, ¬ Above M Q x a := fun a ha ⟨t, ht, ta⟩ => ht (down _ _ ta ha)
  by_contra hno
  have hall := h.induction (P := fun m => ∃ B, ∃ a, a ≤ B ∧ ∃ b, b ≤ B ∧
      a ∈ x ∧ b ∉ x ∧ GoodBound M Q X n m a b B)
    ⟨_, by repeat' first | assumption | constructor, fun _ => .rfl⟩
    ⟨max a b, a, le_max_left _ _, b, le_max_right _ _, ha, hb,
      fun t _ ht => (not_lt_of_ge (h.bottom t) ht).elim⟩
    (fun m ⟨B, a, haB, b, hbB, ha, hb, hg⟩ => by
      by_cases hmn : M.fst m ≤ n
      swap
      · refine ⟨B, a, haB, b, hbB, ha, hb, fun t _ ht htn => ?_⟩
        rcases ((h.step t m).mp ht).eq_or_lt with rfl | htm
        exacts [(hmn htn).elim, hg t htm.le htm htn]
      have hm : ¬ Hit M Q X x n m := fun hm => hno ⟨m, hm, a, b, B, below a ha, hb, hg⟩
      simp [Hit, ClosedAt, hmn] at hm
      obtain ⟨c, d, hcd, hc, t, ht, td⟩ := hm
      obtain ⟨c', hc', cc'⟩ := up c hc
      obtain ⟨u, hu, au, cu⟩ : ∃ u, u ∈ x ∧
          (∀ e, Below M Q e a → Below M Q e u) ∧ Below M Q c u := by
        rcases tri a c' with l | rfl | l
        exacts [⟨c', hc', fun _ he => tr _ _ _ he l, cc'⟩, ⟨a, ha, fun _ => id, cc'⟩,
          ⟨a, ha, fun _ => id, tr _ _ _ cc' l⟩]
      obtain ⟨v, hv, bv, vd⟩ : ∃ v, v ∉ x ∧
          (∀ f, Below M Q b f → Below M Q v f) ∧ Below M Q v d := by
        rcases tri b t with l | rfl | l
        exacts [⟨b, hb, fun _ => id, tr _ _ _ l td⟩, ⟨b, hb, fun _ => id, td⟩,
          ⟨t, ht, fun _ => tr _ _ _ l, td⟩]
      refine ⟨max B (max u (max v (max c d))), u, by simp, v, by simp, hu, hv, fun t _ ht htn => ?_⟩
      rcases ((h.step t m).mp ht).eq_or_lt with rfl | htm
      · exact ⟨c, by simp, d, by simp, hcd, cu, vd⟩
      · obtain ⟨e, he, f, hf, hef, ea, bf⟩ := hg t htm.le htm htn
        exact ⟨e, le_max_of_le_left he, f, le_max_of_le_left hf, hef, au _ ea, bv _ bf⟩)
  obtain ⟨m, hm⟩ := hex
  obtain ⟨B, a, _, b, _, ha, hb, hg⟩ := hall (M.succ m)
  exact no_hit M hg (below a ha) hb ((h.step m m).mpr le_rfl) hm

lemma survive (h : RCA₀ M) {Q X x : Set N} (hq : RationalOrder M Q) (hx : RealCut M Q x)
    {n i : N} (hy : SigmaAt M Q (Output M Q X n) i x) :
    ∃ k, ClosedAt M Q X (M.pair i k) x ∧ ∀ t, t < M.pair i k → ¬ Hit M Q X x n t := by
  obtain ⟨l, hl⟩ := hy
  simp only [ClosedAt, Output, Set.mem_ofPred_eq, h.left, h.right] at hl
  obtain ⟨u, hu⟩ := hx.2.1
  obtain ⟨t, ht⟩ := hx.2.2.1
  obtain ⟨_, v, _, tv⟩ := hq.2.2.2.2.2 t
  have hv : Above M Q x v := ⟨t, ht, tv⟩
  exact ⟨M.fst l, fun c d he => hl c d (.inr (.inl he)), fun _ => no_hit M
    (of_not_not fun bad => hl u v (.inl bad) hu hv) (hl u _ (.inr (.inr (.inl rfl))) hu)
    (fun hb => hl _ v (.inr (.inr (.inr rfl))) hb hv)⟩

lemma coded (h : RCA₀ M) : CodedReduction M := by
  intro Q hq n X hX cover
  have := hq.1
  refine ⟨Output M Q X n, rca_comp_delta0 M h
      (by repeat' first | assumption | constructor),
    fun i _ x hx hy => (survive M h hq hx hy).imp fun _ => And.left, fun x hx => ?_⟩
  obtain ⟨i, hin, k, hk⟩ := cover x hx
  obtain ⟨r, hr, a, b, B, ha, hb, hg⟩ := first_hit M h hq hX hx (n := n) ⟨M.pair i k, by rwa [h.left], hk⟩
  refine ⟨M.fst r, ⟨hr.1, M.pair (M.snd r) (M.pair (M.pair a b) B), ?_⟩, fun j ⟨hjn, hj⟩ => ?_⟩
  · simp only [ClosedAt, Output, Set.mem_ofPred_eq, h.left, h.right, h.unpack]
    rintro u v (bad | he | rfl | rfl) hu hv
    exacts [bad hg, hr.2 u v he hu hv, ha hv, hb hu]
  · obtain ⟨l, hl, early⟩ := survive M h hq hx hj
    rcases lt_trichotomy (M.pair j l) r with hlt | rfl | hgt
    exacts [(no_hit M hg ha hb hlt ⟨by rwa [h.left], hl⟩).elim, (h.left _ _).symm,
      (early r hgt hr).elim]

end Part1

section Part2

variable {N : Type} [LinearOrder N] (M : HigherArithmetic N)

lemma uncoded_boot (h : RCA₀_BOOT M) : UncodedReduction M := by
  intro Q hq n F hF hclosed hcover
  have := hq.1
  let Bad : Set N := {z | ∃ y ∈ M.sets, y ∈ {y : Set N |
    M.fst (M.snd z) ∈ y ∧ Above M.1 Q y (M.snd (M.snd z)) ∧ y ∈ F (M.fst z) ∧
    (∃ a, a ∈ y) ∧ (∃ b, b ∉ y) ∧ (∀ a b, Below M.1 Q a b → b ∈ y → a ∈ y) ∧
    (∀ a, a ∈ y → ∃ b, b ∈ y ∧ Below M.1 Q a b)}}
  have hBad : Bad ∈ M.sets := h.boot _ (h.famComp
    (by repeat' first | assumption | constructor))
  have hX : Badᶜ ∈ M.sets := rca_comp_delta0 M.1 h.rca
    (by repeat' first | assumption | constructor)
  have hiff : ∀ i, i ≤ n → ∀ k x, RealCut M.1 Q x →
      (x ∈ F (M.pair i k) ↔ ClosedAt M.1 Q Badᶜ (M.pair i k) x) := by
    intro i hi k x hx
    refine ⟨fun hxm a b hab hax hxb => hab ⟨x, hx.1, by
        simp only [Set.mem_ofPred_eq, h.rca.left, h.rca.right]; exact ⟨hax, hxb, hxm, hx.2⟩⟩,
      fun hcl => by_contra fun hnx => ?_⟩
    obtain ⟨a, b, hax, hxb, havoid⟩ := hclosed i hi k x hx hnx
    refine hcl a b (fun ⟨y, hyM, hay, hyb, hym, hy⟩ => ?_) hax hxb
    simp only [h.rca.left, h.rca.right] at hay hyb hym
    exact havoid y ⟨hyM, hy⟩ hay hyb hym
  obtain ⟨Y, hY, href, huniq⟩ := coded M.1 h.rca Q hq n _ hX fun x hx =>
    let ⟨i, hi, k, hk⟩ := hcover x hx
    ⟨i, hi, k, (hiff i hi k x hx).1 hk⟩
  refine ⟨fun z => {y | ClosedAt M.1 Q Y z y},
    h.famComp (by repeat' first | assumption | constructor),
    fun i _ l x _ hx => ?_,
    fun i hi x hx hl => (href i hi x hx hl).imp fun k => (hiff i hi k x hx).2, huniq⟩
  simp [ClosedAt] at hx
  obtain ⟨a, b, hab, ha, hb⟩ := hx
  exact ⟨a, b, ha, hb, fun _ _ hay hby hy => hy a b hab hay hby⟩

end Part2

end OMA.P_mo_515131_c3

theorem OMA.solution : type_of% @OMA.S_mo_515131_c3.main :=
  ⟨fun _ _ M h => OMA.P_mo_515131_c3.coded M h,
   fun _ _ M h => OMA.P_mo_515131_c3.uncoded_boot M h⟩
