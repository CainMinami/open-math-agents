import OMAStatements.S_oeis_a397059
import Mathlib

/-! Author: NOELOO6. License: Apache-2.0. -/

/-! # Disproof of the proposed common exponential growth rate for tree polyplets

Every rooted connected shape can be grown by adding one adjacent site at a time.
A rooted tree is grown by single-contact additions, so it has no adjacency
triangle.  Each cell of a tree with at least two cells is next to a vacant site
that would complete a triangle.  After any set of these sites is added, all cells
belonging to triangles lie in the nine-site boxes of the additions.  Counting
these decorations gives an exponential inequality excluding a common growth rate.
-/
namespace Conjectures.Polyplet
open Finset hiding box
open Filter OMA.S_oeis_a397059
open scoped Topology
noncomputable section
open Classical

theorem adj_symm {u v : Cell} (h : Adj u v) : Adj v u :=
  ⟨h.1.symm, by obtain ⟨_, _⟩ := h; omega⟩
theorem mem_box {u v : Cell} (h : Adj u v) : v ∈ box u :=
  mem_product.mpr ⟨mem_Icc.mpr ⟨h.2.1,h.2.2.1⟩,mem_Icc.mpr h.2.2.2⟩
theorem fringe_bound (s : Shape) : (fringe s).card ≤ s.card*9 :=
  card_biUnion_le_card_mul _ _ _ fun u _ => by simp [box,add_assoc]

theorem mem_child {t : Bool} {s a : Shape} : a ∈ child t s ↔
    ∃ v ∉ s, (∃ u ∈ s, Adj u v) ∧
      (t = true → ∀ u ∈ s, ∀ w ∈ s, Adj u v → Adj w v → u = w) ∧ insert v s = a := by
  simp only [child,mem_image,mem_filter,and_assoc]
  exact exists_congr fun v => and_iff_right_of_imp fun ⟨_,⟨u,hu,h⟩,_⟩ =>
    mem_biUnion.mpr ⟨u,hu,mem_box h⟩

theorem grown_props (t : Bool) : ∀ n, ∀ s ∈ grown t n,
    s.card = n ∧ (0,0) ∈ s ∧ (2 ≤ n → ∀ v ∈ s, ∃ u ∈ s, Adj u v)
  | 0, _, h => by simp [grown] at h
  | 1, _, h => by simp_all [grown]
  | n+2, _, h => by
    obtain ⟨a,ha,hc⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,⟨u,hu,had⟩,_,rfl⟩ := mem_child.mp hc
    obtain ⟨hsize,hzero,hold⟩ := grown_props t (n+1) a ha
    refine ⟨by simp [hw,hsize],mem_insert_of_mem hzero,fun _ v hv => ?_⟩
    obtain rfl|hv := mem_insert.mp hv
    · exact ⟨u,mem_insert_of_mem hu,had⟩
    by_cases htwo : 2 ≤ n+1
    · obtain ⟨z,hz,hzv⟩ := hold htwo v hv
      exact ⟨z,mem_insert_of_mem hz,hzv⟩
    exact ⟨w,mem_insert_self ..,card_le_one.mp (by omega) _ hv _ hu ▸ adj_symm had⟩

theorem tree_sub : ∀ n, grown true n ⊆ grown false n
  | 0 | 1 => fun _ => id
  | n+2 => (biUnion_subset_biUnion_of_subset_left _ (tree_sub (n+1))).trans
      (biUnion_mono fun _ _ => image_subset_image
        (monotone_filter_right _ fun _ _ h => ⟨h.1,h.2.1,nofun⟩))

def Triangle (s : Shape) (v : Cell) : Prop :=
  ∃ u ∈ s, ∃ w ∈ s, Adj u w ∧ Adj u v ∧ Adj w v

theorem tree_no_triangle : ∀ n, ∀ s ∈ grown true n, ∀ v ∈ s, ¬Triangle s v
  | 0, _, h => by simp [grown] at h
  | 1, _, h => by simp_all [grown,Triangle,Adj]
  | n+2, _, h => fun v hv ⟨u,hus,w,hws,huw,huv,hwv⟩ => by
    obtain ⟨a,ha,hc⟩ := mem_biUnion.mp h
    obtain ⟨q,_,_,hq,rfl⟩ := mem_child.mp hc
    have key (x) (hx : x ∈ a) (y) (hy : y ∈ a) (h₁ : Adj x q) (h₂ : Adj y q) (h₃ : Adj x y) : False :=
      h₃.1 (hq rfl x hx y hy h₁ h₂)
    obtain rfl|hva := mem_insert.mp hv
    · exact key u (mem_of_mem_insert_of_ne hus huv.1) w (mem_of_mem_insert_of_ne hws hwv.1) huv hwv huw
    obtain rfl|hua := mem_insert.mp hus
    · exact key w (mem_of_mem_insert_of_ne hws huw.1.symm) v hva (adj_symm huw) (adj_symm huv) hwv
    obtain rfl|hwa := mem_insert.mp hws
    · exact key u hua v hva huw (adj_symm hwv) huv
    exact tree_no_triangle (n+1) a ha v hva ⟨u,hua,w,hwa,huw,huv,hwv⟩

theorem corner {u v : Cell} (h : Adj u v) : ∃ w, Adj u w ∧ Adj v w := by
  -- The two off-edge corners, or a perpendicular step for an axial edge.
  refine ⟨if u.1 = v.1 then (u.1+1,u.2) else if u.2 = v.2 then (u.1,u.2+1) else (u.1,v.2),?_⟩
  simp only [Adj,ne_eq,Prod.ext_iff] at h ⊢
  split_ifs <;> dsimp <;> omega

def sites (s : Shape) : Shape := (fringe s).filter fun v => v ∉ s ∧ Triangle s v
def marked (s : Shape) : Shape := s.filter (Triangle s)

theorem sites_large {n : ℕ} {s : Shape} (hs : s ∈ grown true n) (hn : 2 ≤ n) :
    n ≤ (sites s).card*9 := by
  have hc : s ⊆ fringe (sites s) := fun v hv => by
    obtain ⟨u,hu,hav⟩ := (grown_props _ _ _ hs).2.2 hn v hv
    obtain ⟨w,huw,hvw⟩ := corner hav
    have tr : Triangle s w := ⟨u,hu,v,hv,hav,huw,hvw⟩
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨v,hv,mem_box hvw⟩,fun h => tree_no_triangle n s hs w h tr,tr⟩,
      mem_box (adj_symm hvw)⟩
  exact (grown_props _ _ _ hs).1.ge.trans ((card_le_card hc).trans (fringe_bound _))

theorem union_grown {n : ℕ} {s d : Shape} (hs : s ∈ grown true n) (hd : d ⊆ sites s) :
    s ∪ d ∈ grown false (n+d.card) := by
  obtain _|n := n
  · simp [grown] at hs
  rw [Nat.add_right_comm]
  induction d using Finset.induction_on with
  | empty => simpa using tree_sub _ hs
  | @insert v d hv ih =>
    obtain ⟨h1,u,hu,_,_,_,huv,_⟩ := (mem_filter.mp (hd (mem_insert_self ..))).2
    rw [card_insert_of_notMem hv,union_insert]
    exact mem_biUnion.mpr ⟨_,ih ((subset_insert ..).trans hd),mem_child.mpr
      ⟨v,notMem_union.mpr ⟨h1,hv⟩,⟨u,mem_union_left _ hu,huv⟩,nofun,rfl⟩⟩

theorem marked_bound {n : ℕ} {s d : Shape} (hs : s ∈ grown true n) :
    (marked (s∪d)).card ≤ d.card*9 := by
  refine (card_le_card fun v hv => ?_).trans (fringe_bound _)
  obtain ⟨hval,u,hus,w,hws,had,huv,hwv⟩ := mem_filter.mp hv
  by_cases vd : v ∈ d
  · exact mem_biUnion.mpr ⟨v,vd,by simp [box]⟩
  by_cases ud : u ∈ d
  · exact mem_biUnion.mpr ⟨u,ud,mem_box huv⟩
  by_cases wd : w ∈ d
  · exact mem_biUnion.mpr ⟨w,wd,mem_box hwv⟩
  exact (tree_no_triangle n s hs v ((mem_union.mp hval).resolve_right vd)
    ⟨u,(mem_union.mp hus).resolve_right ud,w,(mem_union.mp hws).resolve_right wd,had,huv,hwv⟩).elim

theorem orbit_self {s : Shape} (h : (0,0) ∈ s) : s ∈ orbit s :=
  mem_biUnion.mpr ⟨_,h,mem_image.mpr ⟨0,mem_univ _,by simp [orient]⟩⟩

theorem orbit_bound (s : Shape) : (orbit s).card ≤ s.card*8 :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le (s := univ)

theorem rooted_bound (t : Bool) (n : ℕ) : (grown t n).card ≤ (n*8)*count t n :=
  card_le_mul_card_image _ _ fun z hz => by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rw [← (grown_props _ _ _ ha).1]
    refine (card_le_card fun s hs => ?_).trans (orbit_bound a)
    obtain ⟨h,he⟩ := mem_filter.mp hs
    exact he ▸ orbit_self (grown_props _ _ _ h).2.1

def choices (n k : ℕ) := (grown true n).sigma fun s => (sites s).powersetCard k

theorem choose_lower (b : ℕ) : ∀ k, b^k ≤ (b*k).choose k
  | 0 => by simp
  | k+1 => by
    rw [Nat.mul_succ,Nat.add_choose_eq,pow_succ]
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _)
      (show (k,1) ∈ antidiagonal (k+1) by simp))
    simpa using Nat.mul_le_mul_right b (choose_lower b k)

theorem choices_lower {n k b : ℕ} (hn : 2 ≤ n) (hnk : 9*(b*k) ≤ n) :
    count true n * b^k ≤ (choices n k).card := by
  rw [choices,card_sigma]
  refine (Nat.mul_le_mul_right _ card_image_le).trans (card_nsmul_le_sum _ _ _ fun s hs => ?_)
  rw [card_powersetCard]
  exact (choose_lower b k).trans (Nat.choose_le_choose k (by have := sites_large hs hn; omega))

theorem choices_upper (n k : ℕ) : (choices n k).card ≤ 512^k * (grown false (n+k)).card := by
  refine card_le_mul_card_image_of_maps_to (f := fun p => p.1 ∪ p.2) ?_ _ fun z _ => ?_
  · rintro ⟨s,d⟩ hp
    obtain ⟨hs,hd⟩ := mem_sigma.mp hp
    obtain ⟨hd',rfl⟩ := mem_powersetCard.mp hd
    exact union_grown hs hd'
  obtain h|⟨⟨a,e⟩,hp⟩ := ((choices n k).filter fun p => p.1 ∪ p.2 = z).eq_empty_or_nonempty
  · simp [h]
  obtain ⟨he,hz⟩ := mem_filter.mp hp
  obtain ⟨ha,he⟩ := mem_sigma.mp he
  have hm : (marked z).card ≤ k*9 := (mem_powersetCard.mp he).2 ▸ hz ▸ marked_bound ha
  refine (card_le_card (t := (marked z).powerset.image fun d => ⟨z \ d,d⟩) ?_).trans
    (card_image_le.trans ?_)
  · rintro ⟨s,d⟩ h
    obtain ⟨h',rfl : s ∪ d = z⟩ := mem_filter.mp h
    have hd := (mem_powersetCard.mp (mem_sigma.mp h').2).1
    refine mem_image.mpr ⟨d,mem_powerset.mpr fun v hv => ?_,by
      simp [union_sdiff_cancel_right (disjoint_left.mpr fun x hs hx => (mem_filter.mp (hd hx)).2.1 hs)]⟩
    obtain ⟨u,hu,w,hw,h⟩ := (mem_filter.mp (hd hv)).2.2
    exact mem_filter.mpr ⟨mem_union_right _ hv,u,mem_union_left _ hu,w,mem_union_left _ hw,h⟩
  rw [card_powerset]
  exact (Nat.pow_le_pow_right two_pos hm).trans_eq (by rw [pow_mul']; rfl)

theorem sampled {f : ℕ → ℕ} {L : ℝ} (hf : Tendsto (rate f) atTop (𝓝 L)) (c : ℕ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => (f (c*k) : ℝ) ^ (k⁻¹ : ℝ)) atTop (𝓝 (L^c)) :=
  ((hf.comp (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hc) tendsto_id)).pow c).congr fun k => by
    dsimp [rate]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),Nat.cast_mul,mul_inv_rev,
      inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr hc.ne')]

theorem animals_nonempty : ∀ n, (grown false (n+1)).Nonempty
  | 0 => singleton_nonempty _
  | n+1 => by
    obtain ⟨s,hs⟩ := animals_nonempty n
    obtain ⟨u,hu,hmax⟩ := s.exists_max_image Prod.fst ⟨_,(grown_props _ _ _ hs).2.1⟩
    exact ⟨_,mem_biUnion.mpr ⟨s,hs,mem_child.mpr ⟨(u.1+1,u.2),fun h => (lt_add_one u.1).not_ge (hmax _ h),
      ⟨u,hu,by simp [Adj,Prod.ext_iff]; omega⟩,nofun,rfl⟩⟩⟩

theorem no_common_growth :
    ¬∃ L : ℝ, Tendsto (rate (count true)) atTop (𝓝 L) ∧
      Tendsto (rate (count false)) atTop (𝓝 L) := by
  rintro ⟨L,hT,hA⟩
  have hL : 1 ≤ L := ge_of_tendsto hA <| .of_forall fun
    | 0 => by simp [rate]
    | n+1 => Real.one_le_rpow (mod_cast card_pos.mpr ((animals_nonempty n).image orbit)) (by positivity)
  obtain ⟨b,hb⟩ := exists_nat_gt (2048*L)
  have hbpos : 0 < b := Nat.cast_pos.mp (by linarith : (0:ℝ) < b)
  have hlim : L^(9*b)*(b:ℝ) ≤ L^(9*b+1)*2048 := by
    refine le_of_tendsto_of_tendsto ((sampled hT _ (by omega)).mul_const _)
      ((sampled hA _ (by omega)).mul_const _) ?_
    filter_upwards [eventually_ge_atTop (8*(9*b+1)),eventually_ne_atTop 0] with k hbig hk
    have ht : k ≤ 2^k := Nat.lt_two_pow_self.le
    have hn : count true (9*b*k)*b^k ≤ 2048^k*count false ((9*b+1)*k) := calc
      _ ≤ (choices (9*b*k) k).card :=
        choices_lower (by nlinarith [Nat.mul_pos hbpos (Nat.pos_of_ne_zero hk)]) (mul_assoc ..).ge
      _ ≤ 512^k * (grown false (9*b*k+k)).card := choices_upper _ _
      _ ≤ 512^k * (4^k * count false (9*b*k+k)) :=
        Nat.mul_le_mul_left _ ((rooted_bound _ _).trans (Nat.mul_le_mul_right _ (calc
          _ = 8*(9*b+1)*k := by ring
          _ ≤ 2^k*2^k := Nat.mul_le_mul (hbig.trans ht) ht
          _ = 4^k := by rw [← mul_pow]; rfl)))
      _ = _ := by rw [← mul_assoc,← mul_pow,add_one_mul]; rfl
    have := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hn : (count true (9*b*k) : ℝ)*(b:ℝ)^k ≤ 2048^k*count false ((9*b+1)*k))
      (by positivity : (0:ℝ) ≤ (k:ℝ)⁻¹)
    simpa (disch := positivity) [Real.mul_rpow,Real.pow_rpow_inv_natCast,hk,mul_comm] using this
  rw [pow_succ,mul_assoc] at hlim
  have := le_of_mul_le_mul_left hlim (pow_pos (zero_lt_one.trans_le hL) _)
  linarith

end
end Conjectures.Polyplet

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a397059.main) :=
  Conjectures.Polyplet.no_common_growth
