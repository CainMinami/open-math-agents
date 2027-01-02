import OMAStatements.S_mo_444702_c2

open OMA.S_mo_444702_c2 Denumerable Finset
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_bound evaln_mono evaln_complete primrec_evaln)

namespace MO444702

def REC : Family := {f | Computable f}

theorem base : RCA0Omega REC := by
  intro f h
  apply RecursiveIn.partrec_of_oracle _ h.recursiveIn
  rintro g ⟨a, ha, rfl⟩
  exact (show Computable a from ha).partrec

def runAt (k e n : ℕ) := evaln k (ofNat Code e) n

theorem universal {f : ℕ → ℕ} (hf : f ∈ REC) :
    ∃ e, ∀ n, ∃ k, runAt k e n = some (f n) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (show Computable f from hf).partrec)
  refine ⟨Encodable.encode c, fun n => ?_⟩
  unfold runAt
  rw [ofNat_encode]
  apply evaln_complete.mp
  rw [hc]
  exact Part.mem_some _

theorem prRun {α : Type} [Primcodable α] {k e n : α → ℕ}
    (hk : Primrec k) (he : Primrec e) (hn : Primrec n) :
    Primrec fun i => runAt (k i) (e i) (n i) :=
  primrec_evaln.comp ((hk.pair ((Primrec.ofNat Code).comp he)).pair hn)

/- 给程序 e 分配精度 e + r。仅在首次观察到停机时输出一个非空区间。 -/

def emit (r e k : ℕ) : ℕ :=
  if runAt k e (e + r) = none then
    if runAt (k+1) e (e+r) = none then 0
    else Nat.pair (e+r) ((runAt (k+1) e (e+r)).getD 0) + 1
  else 0

def cover (r i : ℕ) := emit r (Nat.unpair i).1 (Nat.unpair i).2

theorem cover_rec (r : ℕ) : cover r ∈ REC := by
  have he := Primrec.fst.comp Primrec.unpair
  have hk := Primrec.snd.comp Primrec.unpair
  have hn := Primrec.nat_add.comp he (Primrec.const r)
  have ha := prRun hk he hn
  have hb := prRun (Primrec.succ.comp hk) he hn
  exact (Primrec.ite (Primrec.eq.comp ha (Primrec.const none))
    (Primrec.ite (Primrec.eq.comp hb (Primrec.const none)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec₂.natPair.comp hn
        (Primrec.option_getD.comp hb (Primrec.const 0))))) (Primrec.const 0)).to_comp

theorem hits (r : ℕ) (x : ℝ) (hx : UnitReal REC x) : ∃ i, InInterval x (cover r i) := by
  obtain ⟨_, a, ha, hax⟩ := hx
  obtain ⟨e, he⟩ := universal ha
  have h := he (e+r)
  have hs := Nat.find_spec h
  generalize ht : Nat.find h = t at hs
  cases t with
  | zero => exact absurd (evaln_bound hs) (Nat.not_lt_zero _)
  | succ k =>
    have prev : runAt k e (e+r) = none := by
      cases hh : runAt k e (e+r) with
      | none => rfl
      | some v =>
        have hv : runAt (k+1) e (e+r) = some v := evaln_mono (Nat.le_succ k) hh
        rw [hs] at hv
        have heq := Option.some.inj hv
        apply False.elim
        apply Nat.find_min h (show k < Nat.find h by omega)
        exact hh.trans (congrArg some heq.symm)
    refine ⟨Nat.pair e k, ?_⟩
    simpa [cover, emit, prev, hs, InInterval] using hax (e+r)

theorem active {r e k : ℕ} (h : emit r e k ≠ 0) :
    runAt k e (e+r) = none ∧ runAt (k+1) e (e+r) ≠ none ∧
    lengthOf (emit r e k) = 2 * mesh (e+r) := by
  unfold emit at *
  split_ifs at h with ha hb
  · contradiction
  · exact ⟨ha, hb, by simp [ha, hb, lengthOf]⟩
  · contradiction

theorem ordered {r e j k : ℕ} (hj : emit r e j ≠ 0) (hk : emit r e k ≠ 0) : k ≤ j := by
  by_contra! lt
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (active hj).2.1
  have hk' : runAt k e (e+r) = some v := evaln_mono lt hv
  rw [(active hk).1] at hk'
  contradiction

theorem cost (r N : ℕ) : ∑ i ∈ range N, lengthOf (cover r i) ≤ 4 * mesh r := by
  let s := (range N).filter fun i => cover r i ≠ 0
  let idx := fun i => (Nat.unpair i).1
  have inj : Set.InjOn idx ↑s := by
    intro i hi j hj hij
    have ai := (mem_filter.mp hi).2
    have aj := (mem_filter.mp hj).2
    unfold cover at ai aj
    unfold idx at hij
    rw [hij] at ai
    have eq := le_antisymm (ordered aj ai) (ordered ai aj)
    exact (Nat.pair_unpair i).symm.trans (by rw [hij, eq, Nat.pair_unpair])
  have hg := hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have bound : ∑ e ∈ s.image idx, mesh e ≤ 2 := by
    have h := hg.summable.sum_le_tsum (s.image idx) (fun i _ => by positivity)
    rw [hg.tsum_eq] at h
    norm_num [mesh] at h ⊢
    exact h
  calc
    _ = ∑ i ∈ s, lengthOf (cover r i) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      have hz : cover r i = 0 := by simpa [s, hi] using hn
      rw [hz, lengthOf]
    _ = ∑ i ∈ s, 2 * mesh (idx i + r) :=
      sum_congr rfl fun i hi => (active (r := r) (e := idx i) (k := (Nat.unpair i).2)
        (mem_filter.mp hi).2).2.2
    _ = (∑ e ∈ s.image idx, mesh e) * (2 * mesh r) := by
      rw [sum_image inj, sum_mul]
      apply sum_congr rfl
      intro i _
      simp only [mesh, pow_add]
      ring
    _ ≤ 2 * (2 * mesh r) := mul_le_mul_of_nonneg_right bound (by unfold mesh; positivity)
    _ = _ := by ring

/- 同一覆盖收进模型里的所有单位区间实数，因此对任何闭集列都适用。 -/
theorem php : PHP REC := by
  intro _ _ _ ε hε
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
    (show (1/2 : ℚ) < 1 by norm_num)
  refine ⟨cover r, cover_rec r, ⟨4 * (1/2 : ℚ)^r, by linarith, ?_⟩, fun x hx _ => hits r x hx⟩
  intro N
  push_cast
  exact cost r N

/- 在第 n 层模拟前 n 个程序。程序 e 若算出了长度 e+2 的前缀，
就在该层删去此前缀的所有延伸。 -/

def allows (e i : ℕ) : Prop :=
  runAt (Nat.unpair i).1 e (e+2) ≠ some ((Nat.unpair i).2 % 2^(e+2))

def keep (i : ℕ) := ∀ e < (Nat.unpair i).1, allows e i

open scoped Classical in
noncomputable def tree (i : ℕ) : ℕ := if keep i then 1 else 0

theorem tree_rec : tree ∈ REC := by
  classical
  have hp : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have ha : PrimrecRel allows := by
    have hu : Primrec fun p : ℕ × ℕ => Nat.unpair p.2 := Primrec.unpair.comp Primrec.snd
    have hl : Primrec fun p : ℕ × ℕ => p.1 + 2 :=
      Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
    have hrun := prRun (Primrec.fst.comp hu) Primrec.fst hl
    have hv := Primrec.nat_mod.comp (Primrec.snd.comp hu) (hp.comp (Primrec.const 2) hl)
    exact (Primrec.eq.comp hrun (Primrec.option_some.comp hv)).not
  have hk : PrimrecPred keep := ha.forall_lt.comp (Primrec.fst.comp Primrec.unpair) Primrec.id
  exact (Primrec.ite hk (Primrec.const 1) (Primrec.const 0)).to_comp

theorem node (n y : ℕ) : y ∈ level tree n ↔
    y < 2^n ∧ ∀ e < n, runAt n e (e+2) ≠ some (y % 2^(e+2)) := by
  simp [level, tree, keep, allows]

theorem tree_closed : IsTree tree := by
  intro n y hy m hm
  refine (node _ _).mpr ⟨Nat.mod_lt _ (by positivity), ?_⟩
  intro e he hv
  have hb := evaln_bound hv
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb.le)] at hv
  exact ((node n y).mp hy).2 e (lt_of_lt_of_le he hm) (evaln_mono hm hv)

theorem pathless : ¬ HasPath REC tree := by
  rintro ⟨p,hp,hmem,hcompat⟩
  obtain ⟨e,he⟩ := universal hp
  obtain ⟨n,hn⟩ := he (e+2)
  have hb : e + 2 < n := evaln_bound hn
  apply ((node n _).mp (hmem n)).2 e (by omega)
  rw [hcompat n (e+2) hb.le]
  exact hn

def deleted (n e : ℕ) : Finset ℕ :=
  (range (2^n)).filter fun y => runAt n e (e+2) = some (y % 2^(e+2))

theorem deleted_bound {n e : ℕ} (he : e < n-1) :
    (deleted n e).card ≤ 2^(n-(e+2)) := by
  rw [← card_range (2^(n-(e+2)))]
  apply card_le_card_of_injOn (fun y => y / 2^(e+2))
  · intro y hy
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^(e+2))).mpr
    rw [← pow_add, Nat.sub_add_cancel (by omega : e+2 ≤ n)]
    exact mem_range.mp (mem_filter.mp hy).1
  · intro y hy z hz hq
    have hr := Option.some.inj ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2)
    change y / 2^(e+2) = z / 2^(e+2) at hq
    exact (Nat.mod_add_div y (2^(e+2))).symm.trans (by rw [hr,hq,Nat.mod_add_div])

theorem budget (n k : ℕ) (hk : k ≤ n-1) :
    2 * (∑ e ∈ range k, (2:ℕ)^(n-(e+2))) + 2^(n-k) = 2^n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (2:ℕ)^(n-k) = 2^(n-(k+1)) * 2 := by
      rw [← pow_succ, show n-(k+1)+1 = n-k by omega]
    have h₂ : (2:ℕ)^(n-(k+1)) = 2^(n-(k+2)) * 2 := by
      rw [← pow_succ, show n-(k+2)+1 = n-(k+1) by omega]
    rw [sum_range_succ]
    specialize ih (by omega)
    omega

theorem width (n : ℕ) : 2^n ≤ 2 * (level tree n).card := by
  have hs : range (2^n) \ level tree n ⊆ (range (n-1)).biUnion (deleted n) := by
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    rw [node, not_and] at hn
    specialize hn (mem_range.mp hy)
    push Not at hn
    obtain ⟨e, _, hv⟩ := hn
    have hb : e + 2 < n := evaln_bound hv
    exact mem_biUnion.mpr ⟨e,mem_range.mpr (by omega),mem_filter.mpr ⟨hy,hv⟩⟩
  have count : (range (2^n) \ level tree n).card ≤
      ∑ e ∈ range (n-1), 2^(n-(e+2)) :=
    (card_le_card hs).trans (card_biUnion_le.trans
      (sum_le_sum fun _ he => deleted_bound (mem_range.mp he)))
  have total := card_sdiff_add_card_eq_card
    (show level tree n ⊆ range (2^n) from filter_subset _ _)
  rw [card_range] at total
  have h := budget n (n-1) le_rfl
  have hbound := (Nat.le_add_right _ _).trans_eq h
  omega

end MO444702

open MO444702

theorem OMA.solution : type_of% @OMA.S_mo_444702_c2.main := by
  refine ⟨REC, base, php, ?_, ?_⟩
  · intro h
    apply pathless
    apply h tree tree_rec tree_closed
    intro n
    have hw := width n
    have hp : 0 < (2:ℕ)^n := by positivity
    exact card_pos.mp (by omega)
  · intro h
    exact pathless (h tree tree_rec tree_closed ⟨2,width⟩)
