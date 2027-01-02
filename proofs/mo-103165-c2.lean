import OMAStatements.S_mo_103165_c2

namespace OMA.S_mo_103165_c2

open Filter Topology
open scoped Classical

-- 第一位选择对角线斜率，第二位区分朝前的两条边与朝后的两条边的补集。
private abbrev Dir := Bool × Bool

private def bit : Dir → Tile → Prop
  | (true, true), a => a = .east ∨ a = .north
  | (true, false), a => ¬ (a = .west ∨ a = .south)
  | (false, true), a => a = .east ∨ a = .south
  | (false, false), a => ¬ (a = .west ∨ a = .north)

private lemma distinguish (a b : Tile) (h : ∀ d, bit d a ↔ bit d b) : a = b := by
  have h₁ := h (true,true)
  have h₂ := h (true,false)
  have h₃ := h (false,true)
  have h₄ := h (false,false)
  cases a <;> cases b <;> simp_all [bit]

private def line (c : ℕ) (d : Dir) (x y : ℤ) : ℤ :=
  if d.1 then x - y + c else x + y

-- 一格若未指向正方形内部，另一对角的格就必须指向内部。
private lemma rising {t : Board} {x y : ℤ} (h : Legal t x y) (b : Bool) :
    bit (true,b) (t (x+1,y+1)) → bit (true,b) (t (x,y)) := by
  unfold Legal at h
  cases b <;> simp only [bit] <;> grind

private lemma falling {t : Board} {x y : ℤ} (h : Legal t x y) (b : Bool) :
    bit (false,b) (t (x+1,y)) → bit (false,b) (t (x,y+1)) := by
  unfold Legal at h
  cases b <;> simp only [bit] <;> grind

private lemma earlier {r c : ℕ} {t : Board} (ht : Window r c t) (d : Dir)
    (x y u v : ℤ) (hx : 0 ≤ x) (hu : u < (r : ℤ))
    (hy : 0 ≤ y) (hy' : y < (c : ℤ)) (hv : 0 ≤ v) (hv' : v < (c : ℤ))
    (hle : x ≤ u) (he : line c d x y = line c d u v)
    (hb : bit d (t (u,v))) : bit d (t (x,y)) := by
  obtain ⟨a,b⟩ := d
  induction u, hle using Int.leInduction generalizing v with
  | base =>
    have : y = v := by cases a <;> simp [line] at he <;> omega
    rwa [this]
  | succ u hlu ih =>
    cases a
    · simp [line] at he
      have hs := falling (ht u v (by omega) hu hv (by omega)) b hb
      apply ih (v+1) (by omega) (by omega) (by omega) _ hs
      simp [line]
      omega
    · simp [line] at he
      have hl := ht u (v-1) (by omega) hu (by omega) (by omega)
      have hs := rising hl b
      rw [sub_add_cancel] at hs
      apply ih (v-1) (by omega) (by omega) (by omega) _ (hs hb)
      simp [line]
      omega

private abbrev Patch (r c : ℕ) := Fin r × Fin c → Tile
private abbrev Code (r c : ℕ) := Dir → Fin (r+c) → Fin (r+1)

variable {r c : ℕ}

private noncomputable def active (p : Patch r c) (d : Dir) (k : Fin (r+c)) :
    Finset (Fin r) :=
  Finset.univ.filter fun i => ∃ j : Fin c,
    line c d i.val j.val = (k.val : ℤ) ∧ bit d (p (i,j))

private noncomputable def encode (p : Patch r c) : Code r c :=
  fun d k => ⟨(active p d k).card, Nat.lt_succ_of_le (by
    simpa using Finset.card_le_univ (active p d k))⟩

private lemma recover {s t : Board} (hs : Window r c s) (ht : Window r c t)
    (he : encode (patch r c s) = encode (patch r c t)) (d : Dir) (i : Fin r) (j : Fin c)
    (hi : bit d (s (i.val,j.val))) : bit d (t (i.val,j.val)) := by
  have hl : 0 ≤ line c d i.val j.val ∧ line c d i.val j.val < ((r+c : ℕ) : ℤ) := by
    unfold line
    split <;> omega
  let k : Fin (r+c) := ⟨(line c d i.val j.val).toNat, by omega⟩
  have hk : line c d i.val j.val = (k.val : ℤ) := (Int.toNat_of_nonneg hl.1).symm
  have hc : (active (patch r c s) d k).card = (active (patch r c t) d k).card :=
    congrArg Fin.val (congrFun (congrFun he d) k)
  by_contra hn
  have below : ∀ u ∈ active (patch r c t) d k, u.val < i.val := by
    intro u hu
    obtain ⟨v,hv,hb⟩ := (Finset.mem_filter.mp hu).2
    by_contra! h
    exact hn (earlier ht d i.val j.val u.val v.val (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (hk.trans hv.symm) hb)
  have hsub : active (patch r c t) d k ⊂ active (patch r c s) d k := by
    constructor
    · intro u hu
      have hu' := below u hu
      obtain ⟨v,hv,_⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv,
        earlier hs d u.val v.val i.val j.val (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (hv.trans hk.symm) hi⟩
    · intro h
      exact (lt_irrefl i.val) (below i (h (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, j, hk, hi⟩)))
  exact (Finset.card_lt_card hsub).ne hc.symm

-- 在计数上界中只保留完整方块的约束，使同一编码也能用于平面图案。
private noncomputable def windowCount (r c : ℕ) : ℕ :=
  (Set.range fun t : {t : Board // Window r c t} => patch r c t.val).ncard

private lemma window_bound (r c : ℕ) : windowCount r c ≤ (r+1) ^ (4*(r+c)) := by
  have hc : (Set.univ : Set (Code r c)).ncard = (r+1) ^ (4*(r+c)) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    simp [Code, Dir, ← pow_mul, Nat.mul_comm]
  rw [← hc]
  apply Set.ncard_le_ncard_of_injOn encode (fun _ _ => Set.mem_univ _)
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ he
  funext ⟨i,j⟩
  exact distinguish _ _ fun d =>
    ⟨recover s.property t.property he d i j, recover t.property s.property he.symm d i j⟩

private lemma rectangle_bound (r c : ℕ) : rectangleCount r c ≤ (r+1) ^ (4*(r+c)) := by
  refine le_trans ?_ (window_bound r c)
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨⟨t.val, t.property.1⟩, rfl⟩

-- 围绕原点逐层铺设方环。H 和 V 分别记录水平骨牌的左端与竖直骨牌的下端。
private def H (x y : ℤ) : Prop :=
  (-y ≤ x ∧ x < y ∧ (x+y) % 2 = 0) ∨
  (y < x ∧ x < -y ∧ (x+y) % 2 = 1)

private def V (x y : ℤ) : Prop :=
  (-x < y ∧ y < x ∧ (x+y) % 2 = 1) ∨
  (x ≤ y ∧ y < -x ∧ (x+y) % 2 = 0)

private noncomputable def rings : Board := fun (x,y) =>
  if H x y then .east else if H (x-1) y then .west else
  if V x y then .north else if V x (y-1) then .south else .mono

private lemma rings_e (x y : ℤ) : rings (x,y) = .east ↔ H x y := by
  simp only [rings]
  split_ifs <;> simp_all

private lemma rings_w (x y : ℤ) : rings (x,y) = .west ↔ H (x-1) y := by
  simp only [rings]
  split_ifs <;> simp_all
  unfold H at *
  omega

private lemma rings_n (x y : ℤ) : rings (x,y) = .north ↔ V x y := by
  simp only [rings]
  split_ifs <;> simp_all <;> simp only [H,V] at * <;> omega

private lemma rings_s (x y : ℤ) : rings (x,y) = .south ↔ V x (y-1) := by
  simp only [rings]
  split_ifs <;> simp_all <;> simp only [H,V] at * <;> omega

private noncomputable def vortex : Plane :=
  ⟨rings, fun x y => by
    simp only [Legal, rings_e, rings_w, rings_n, rings_s, add_sub_cancel_right,
      iff_self, true_and]
    unfold H V
    omega⟩

private lemma at_origin : vortex.val (0,0) = .mono := by
  norm_num [vortex, rings, H, V]

private lemma entropy :
    Tendsto (fun n : ℕ => Real.log (patternCount n : ℝ) / (n : ℝ)^2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 16 * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (16 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => div_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < patternCount n := by
    unfold patternCount
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, vortex, rfl⟩
  have hw : patternCount n ≤ windowCount n n := by
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨t.val, fun x y _ _ _ _ => t.property x y⟩, rfl⟩
  have hsq : n+1 ≤ n^2 := by nlinarith
  have hb : patternCount n ≤ (n^2) ^ (4*(n+n)) :=
    (hw.trans (window_bound n n)).trans (Nat.pow_le_pow_left hsq _)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ Real.log (((n : ℝ)^2) ^ (4*(n+n))) / (n : ℝ)^2 :=
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp)
        (by exact_mod_cast hb)) (sq_nonneg _)
    _ = _ := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      field_simp
      ring

-- 单格出现后，沿东北对角线永远不能再出现单格。
private def cylinder : Set Plane := {t | t.val (0,0) = .mono}

private lemma cyl_open : IsOpen cylinder :=
  (isOpen_discrete ({Tile.mono} : Set Tile)).preimage
    ((continuous_apply ((0,0) : ℤ × ℤ)).comp (continuous_subtype_val (p := fun t : Board =>
      ∀ x y, Legal t x y)))

private lemma cyl_nonempty : cylinder.Nonempty := ⟨vortex, at_origin⟩

private lemma no_return {t : Plane} (h : t ∈ cylinder) (n : ℕ) :
    shift ((n:ℤ)+1,(n:ℤ)+1) t ∉ cylinder := by
  change t.val (0,0) = .mono at h
  have hf (k : ℕ) : ¬ bit (true,true) (t.val (k,k)) := by
    induction k with
    | zero => simp [h,bit]
    | succ k ih =>
      rw [Nat.cast_succ]
      exact fun hb => ih (rising (t.property k k) true hb)
  intro hr
  change t.val ((n:ℤ)+1+0,(n:ℤ)+1+0) = .mono at hr
  rw [add_zero] at hr
  obtain ⟨_,ht,_,hright,hsq⟩ := t.property n n
  apply hf n
  rcases hsq with he | he | hn | hn
  · exact Or.inl he
  · have hw := ht.mp he
    rw [hr] at hw
    contradiction
  · exact Or.inr hn
  · have hs := hright.mp hn
    rw [hr] at hs
    contradiction

private lemma not_dense : ¬ Dense {t : Plane | Periodic t} := by
  intro hd
  obtain ⟨t,ht,hm⟩ := hd.exists_mem_open cyl_open cyl_nonempty
  obtain ⟨n,hn,hx,hy⟩ := ht
  have hxy : shift (n,n) t = t := by
    calc
      _ = shift (n,0) (shift (0,n) t) := by
        apply Subtype.ext
        funext p
        simp [shift]
      _ = t := by rw [hy,hx]
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.cast_succ] at hxy
    exact no_return hm k (hxy.symm ▸ hm)

private lemma not_mixing : ¬ Mixing := by
  intro hm
  have hf := eventually_cofinite.mp
    (hm cylinder cylinder cyl_open cyl_open cyl_nonempty cyl_nonempty)
  let f : ℕ → ℤ × ℤ := fun n => ((n:ℤ)+1, (n:ℤ)+1)
  have hi : Function.Injective f := by
    intro a b h
    simpa [f] using congrArg Prod.fst h
  apply Set.infinite_range_of_injective hi
  apply hf.subset
  rintro _ ⟨n,rfl⟩ ⟨t,ht,hr⟩
  exact no_return ht n hr

end OMA.S_mo_103165_c2

open OMA.S_mo_103165_c2

theorem OMA.solution : type_of% @OMA.S_mo_103165_c2.main :=
  ⟨rectangle_bound, entropy, not_dense, not_mixing⟩
