import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic
/-!
# An explicit high-density range at 797/2000 for the sparse-half problem

Every finite triangle-free graph with 4000 m ≥ 797 n² (ordered density
2m/n² ≥ 0.3985) has a set of exactly floor(n/2) vertices spanning at most
n²/50 edges. Equality, odd orders, and the empty graph are included.
No colourability, edit promise, independent seed, or unmerged PR is
required by the theorem `HighCore44.actual`; only its attachment to
the inherited residual uses the parent's extra hypotheses.

In a counterexample every independent set has size below 2n/5. Remove
low degree vertices, then count contacts with a shortest odd cycle to
find a five-cycle whose five vertices all have high degree. Around this
cycle, five common-neighbour classes form an induced C5 blow-up subgraph.
Their pairwise capacity inequalities bound missing legal edges. Sampling
one vertex independently in each class and charging missing pairs gives
a new actual five-cycle of smaller total deficiency; four exact rational
steps leave at most 81n/10000 exceptional vertices. Each exceptional
vertex has independent neighbourhood, so its five core contact masses
satisfy a quadratic missing-edge bound. Choosing its best cycle colour
costs at most 57n/1000 forbidden contacts. Total ordered edit density
is then below 1/1000. The merged pentagon theorem finishes the rounding.

The resampling and recolouring proof is by @damred. Credit: Keevash and
Sudakov and Norin and Yepremyan for the high-density/stability framework;
Razborov for the large-independent-set criterion; @iskamag's R2 for the
three shortest-odd-walk lemmas inlined here (the desk allows only parent
imports), @Need17Bread and @damred for the merged `fullPentagon2000`,
and prior independent work by Cui Xinghui for the explicit 0.3998 band
(certXiv:2612.00160v4). This is a density-range proof, not a resolution
of arbitrary Erdős #128 or a claim that the constant is optimal.
-/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R3
namespace ComplementaryShore32
open Finset
private def total {V:Type} [Fintype V] (w:V→ℚ):ℚ:=∑i,w i
end ComplementaryShore32
namespace DensityPair42
open Finset SimpleGraph ComplementaryShore32
variable {V:Type} [Fintype V]
private def av (w f:V→ℚ):ℚ:=∑i,w i*f i
theorem av_congr(w:V→ℚ){f g:V→ℚ}(h:∀i,f i=g i):av w f=av w g:=congrArg (av w) (funext h)
theorem av_mono{w f g:V→ℚ}(wn:∀i,0≤ w i)(h:∀i,f i≤ g i):av w f≤ av w g:=
  sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h i) (wn i))
theorem av_const(w:V→ℚ)(c:ℚ):av w (fun _=>c)=c*total w:=by
  unfold av total;rw[←sum_mul,mul_comm]
theorem av_add(w f g:V→ℚ):av w (fun i=>f i+g i)=av w f+av w g:=by
  unfold av;simp only[mul_add,sum_add_distrib]
theorem av_sub(w f g:V→ℚ):av w (fun i=>f i-g i)=av w f-av w g:=by
  unfold av;simp only[mul_sub,sum_sub_distrib]
theorem av_scale(w f:V→ℚ)(c:ℚ):av w (fun i=>c*f i)=c*av w f:=by
  unfold av;rw[mul_sum];apply sum_congr rfl;intro i _;ring
end DensityPair42


/- # Finite pentagon contact types and the missing-edge price. -/
namespace HighCore44
open Finset
noncomputable section
private abbrev I := Fin 5
private def cyc(i j:I):Bool := i+1==j || j+1==i
private def cls(m:I→ Bool):Fin 6 :=
 if m 1 && m 4 then 0 else if m 2 && m 0 then 1 else if m 3 && m 1 then 2 else if m 4 && m 2 then 3 else if m 0 && m 3 then 4 else 5
private def legal(m:I→ Bool):Bool := (List.finRange 5).all fun i=> !(m i && m (i+1))
private def num(m:I→ Bool):Nat := ((List.finRange 5).filter (fun i=>m i)).length
theorem mask_count : ∀m:I→ Bool, legal m=true → num m+(if cls m=5 then 1 else 0)≤2:=by decide +kernel
theorem ownContacts :∀m:I→ Bool,∀i k:I,cls m=i.castSucc → cyc i k=true → m k=true:=by decide +kernel
theorem commonColour: ∀i j:I,cyc i j=false →((List.finRange 5).any fun k=>cyc i k && cyc j k)=true:=by decide +kernel
theorem mask_shared(m q:I→ Bool)(i j:I)(mi:cls m=i.castSucc)(qj:cls q=j.castSucc)(ij:cyc i j=false):∃k:I,m k=true ∧ q k=true:=by
 obtain ⟨k,_,h⟩:=List.any_eq_true.mp (commonColour i j ij)
 have h1:cyc i k=true ∧ cyc j k=true:=by simpa using h
 exact ⟨k,ownContacts m i k mi h1.1,ownContacts q j k qj h1.2⟩
theorem cyc_sym(i j:I):cyc i j=cyc j i:=by unfold cyc;rw[Bool.or_comm]
theorem cyc_cases :∀i j:I,cyc i j=true ↔ j=i+1 ∨ j=i+4:=by decide +kernel
theorem step_ne :∀i:I,i≠i+1:=by decide +kernel
theorem expand5(f:I→ℚ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4:=by simp[Fin.sum_univ_succ];ring
theorem expand6(f:Fin 6→ℚ):(∑i,f i)= (∑j:I,f j.castSucc)+f 5:=Fin.sum_univ_castSucc f
theorem rotate(f:I→ℚ)(a:I):(∑i,f (a+i))=∑i,f i:=Equiv.sum_comp (Equiv.addLeft a) f
theorem oddShift(f:I→ℚ):(∑i,f (i+1))=∑i,f i:=Equiv.sum_comp (Equiv.addRight 1) f
theorem scalarCover(a b c d e M q:ℚ)(bn:0≤ b)(cn:0≤ c)(dn:0≤ d)(en:0≤ e)
 (ba:b≤ a)(ea:e≤ a)(bad:a*b+b*c+c*d+d*e+e*a≤ M)(qn:0≤ q)(cap:3*M≤ q^2):
 b+min c d+e≤ q:=by
 let m:=min c d
 have mn:0≤ m:=le_min cn dn
 have mc:m≤ c:=min_le_left ..;have md:m≤ d:=min_le_right ..
 have mm:m^2≤ c*d:=by nlinarith only[mul_le_mul mc md mn cn]
 have bb:b^2≤ a*b:=by nlinarith only[mul_nonneg (sub_nonneg.mpr ba) bn]
 have ee:e^2≤ e*a:=by nlinarith only[mul_nonneg en (sub_nonneg.mpr ea)]
 have sm:(b+m+e)^2≤3*M:=by nlinarith only[bad,mm,bb,ee,mul_nonneg bn cn,mul_nonneg dn en,sq_nonneg (b-m),sq_nonneg (m-e),sq_nonneg (b-e)]
 change b+m+e≤ q
 by_contra! h
 have neg:=mul_pos (sub_pos.mpr h) (show 0< b+m+e+q by linarith)
 nlinarith only[sm,cap,neg]
theorem chooseColor (a:I→ℚ)(nn:∀i,0≤ a i){M q:ℚ}(bound:(∑i,a i*a (i+1))≤ M)(qn:0≤ q)(qM:3*M≤ q^2):
 ∃j:I,(∑k:I,if cyc j k=true then 0 else a k)≤ q:=by
 obtain ⟨i,-,mi⟩:=Finset.exists_max_image (Finset.univ:Finset I) a Finset.univ_nonempty
 have high(k:I):a k≤ a i:=mi k (mem_univ k)
 let t:I→ℚ:=fun h=>a (i+h)
 have rot:(∑h,t h*t (h+1))=∑k,a k*a (k+1):=by
   simpa only[t,add_assoc] using rotate (fun k=>a k*a (k+1)) i
 have b:t 0*t 1+t 1*t 2+t 2*t 3+t 3*t 4+t 4*t 0≤ M:=by
   have e:=rot.trans_le bound
   rw[expand5]at e;exact e
 have h:=scalarCover (t 0) (t 1) (t 2) (t 3) (t 4) M q (nn _) (nn _) (nn _) (nn _) (by simpa[t] using high (i+1)) (by simpa[t] using high (i+4)) b qn qM
 by_cases cd:t 2≤ t 3
 · rw[min_eq_left cd]at h;refine ⟨i+4,?_⟩
   fin_cases i <;> simpa [t,expand5,cyc,add_assoc,add_comm,add_left_comm] using h
 · rw[min_eq_right (le_of_not_ge cd)]at h;refine ⟨i+1,?_⟩
   fin_cases i <;> simpa [t,expand5,cyc,add_assoc,add_comm,add_left_comm] using h
end
end HighCore44

/- The following three exact shortest-odd-walk lemmas are due to @iskamag, already merged in R2;
 inlined solely because the desk permits only the filed parent import. -/
namespace HighCoreOdd44
open Finset SimpleGraph
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]
lemma exists_shortest_odd_walk_of_nonbip {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hnot2col : ¬ G.Colorable 2) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      (∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1))) ∧
      ∃ f : ℕ → V, f L = f 0 ∧ (∀ i < L, G.Adj (f i) (f (i + 1))) ∧
        (∀ i j, i < j → j < L → f i ≠ f j) ∧
        (∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j)) := by
  classical
  have hex_odd : ∃ L : ℕ, Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnot2col
    push Not at hnot2col
    obtain ⟨u, w, hneven⟩ := hnot2col
    refine ⟨w.length, Nat.not_even_iff_odd.mp hneven, fun i => w.getVert i, ?_, ?_⟩
    · simp
    · intro i hi
      exact w.adj_getVert_succ hi
  set L := Nat.find hex_odd with hL_def
  have hL_spec : Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) :=
    Nat.find_spec hex_odd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)) :=
    fun L' hlt hodd => fun h => Nat.find_min hex_odd hlt ⟨hodd, h⟩
  obtain ⟨hL_odd, f, hf_loop, hf_adj⟩ := hL_spec
  have hL5 : 5 ≤ L := by
    obtain ⟨k, hk⟩ := hL_odd
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      rw [show (0 + 1 : ℕ) = L by omega, hf_loop] at h01
      exact G.loopless.irrefl _ h01
    have hk1 : k ≠ 1 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      have h12 := hf_adj 1 (by omega)
      have h23 := hf_adj 2 (by omega)
      rw [show (2 + 1 : ℕ) = L by omega, hf_loop] at h23
      exact not_adj_of_cliqueFree_three hTF h01 h12 h23.symm
    omega
  have hf_inj : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j hij hjL heq
    by_cases hodd1 : Odd (j - i)
    · apply hL_min (j - i) (by omega) hodd1
      refine ⟨fun t => f (i + t), ?_, ?_⟩
      · dsimp only; rw [show i + (j - i) = j by omega, add_zero, heq.symm]
      · intro t ht
        dsimp only
        rw [show i + (t + 1) = (i + t) + 1 by omega]
        exact hf_adj (i + t) (by omega)
    · have hodd2 : Odd (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hodd1
        exact ⟨a - b, by omega⟩
      apply hL_min (L - (j - i)) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else f (t - (L - j)), ?_, ?_⟩
      · dsimp only
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_pos (by omega), if_pos (by omega), show j + (L - (j - 0)) = L by omega, add_zero, hf_loop, heq]
        · rw [if_neg (by omega), if_pos (by omega), show L - (j - i) - (L - j) = i by omega, add_zero, heq]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            rw [if_pos (le_refl _), if_neg (by omega), show j + (L - j) = L by omega, hf_loop,
              show L - j + 1 - (L - j) = 1 by omega]
            exact hf_adj 0 (by omega)
          · rw [if_neg ht0, if_neg ht1, show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
            exact hf_adj (t - (L - j)) (by omega)
  have hf_nochord : ∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j) := by
    intro i j hij hjL hgap hadj
    by_cases heven1 : Even (j - i)
    · have hodd1 : Odd (j - i + 1) := by obtain ⟨b, hb⟩ := heven1; exact ⟨b, by omega⟩
      apply hL_min (j - i + 1) (by omega) hodd1
      refine ⟨fun t => if t ≤ j - i then f (i + t) else f i, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ j - i
        · rw [if_pos (by omega), if_pos ht1, show i + (t + 1) = (i + t) + 1 by omega]
          exact hf_adj (i + t) (by omega)
        · have hteq : t = j - i := by omega
          subst hteq
          rw [if_pos (le_refl _), if_neg (by omega), show i + (j - i) = j by omega]
          exact hadj.symm
    · have heven2 : Even (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp heven1
        exact ⟨a - b, by omega⟩
      have hodd2 : Odd (L - (j - i) + 1) := by obtain ⟨b, hb⟩ := heven2; exact ⟨b, by omega⟩
      apply hL_min (L - (j - i) + 1) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else if t ≤ L - (j - i) then f (t - (L - j)) else f j, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                show j + (L - j) = L by omega, hf_loop]
              exact hadj
            · rw [if_pos (le_refl _), if_neg (by omega), if_pos (by omega),
                show j + (L - j) = L by omega, hf_loop, show L - j + 1 - (L - j) = 1 by omega]
              exact hf_adj 0 (by omega)
          · by_cases ht2 : t + 1 ≤ L - (j - i)
            · rw [if_neg ht0, if_pos (by omega), if_neg ht1, if_pos ht2,
                show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
              exact hf_adj (t - (L - j)) (by omega)
            · have hteq : t = L - (j - i) := by omega
              subst hteq
              rw [if_neg ht0, if_pos (le_refl _), if_neg ht1, if_neg (by omega),
                show L - (j - i) - (L - j) = i by omega]
              exact hadj
  exact ⟨L, hL_odd, hL5, hL_min, f, hf_loop, hf_adj, hf_inj, hf_nochord⟩
lemma shortest_odd_walk_deg_le_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {L : ℕ} (hL_odd : Odd L) (hL5 : 5 ≤ L)
    (hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)))
    {f : ℕ → V} (hf_loop : f L = f 0) (hf_adj : ∀ i < L, G.Adj (f i) (f (i + 1)))
    (w : V) :
    #((Finset.range L).filter (fun i => G.Adj w (f i))) ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ #((Finset.range L).filter (fun i => G.Adj w (f i))) := by omega
  obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, rfl⟩ := Finset.card_eq_three.mp hT3
  -- Sort {a0, b0, c0} into i < j < k < L
  have hsort : ∃ i j k : ℕ, i < j ∧ j < k ∧ k < L ∧ G.Adj w (f i) ∧ G.Adj w (f j) ∧ G.Adj w (f k) := by
    have ha := Finset.mem_filter.mp (hTsub (by simp : a0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hb := Finset.mem_filter.mp (hTsub (by simp : b0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hc := Finset.mem_filter.mp (hTsub (by simp : c0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have haL := Finset.mem_range.mp ha.1
    have hbL := Finset.mem_range.mp hb.1
    have hcL := Finset.mem_range.mp hc.1
    rcases lt_or_gt_of_ne hab0 with hab | hba <;>
    rcases lt_or_gt_of_ne hbc0 with hbc | hcb <;>
    rcases lt_or_gt_of_ne hac0 with hac | hca
    · exact ⟨a0, b0, c0, hab, hbc, hcL, ha.2, hb.2, hc.2⟩
    · omega
    · exact ⟨a0, c0, b0, hac, hcb, hbL, ha.2, hc.2, hb.2⟩
    · exact ⟨c0, a0, b0, hca, hab, hbL, hc.2, ha.2, hb.2⟩
    · exact ⟨b0, a0, c0, hba, hac, hcL, hb.2, ha.2, hc.2⟩
    · exact ⟨b0, c0, a0, hbc, hca, haL, hb.2, hc.2, ha.2⟩
    · omega
    · exact ⟨c0, b0, a0, hcb, hba, haL, hc.2, hb.2, ha.2⟩
  obtain ⟨i, j, k, hij, hjk, hkL, hwi, hwj, hwk⟩ := hsort
  -- No two of i, j, k can be adjacent on the cycle (triangle-free)
  have hd1 : 2 ≤ j - i := by
    by_contra h1
    have hj_eq : j = i + 1 := by omega
    rw [hj_eq] at hwj
    exact not_adj_of_cliqueFree_three hTF hwi (hf_adj i (by omega)) hwj
  have hd2 : 2 ≤ k - j := by
    by_contra h2
    have hk_eq : k = j + 1 := by omega
    rw [hk_eq] at hwk
    exact not_adj_of_cliqueFree_three hTF hwj (hf_adj j (by omega)) hwk
  have hd3 : 2 ≤ L - (k - i) := by
    by_contra h3
    have hki : k = L - 1 ∧ i = 0 := by omega
    have hk_adj : G.Adj (f k) (f 0) := by
      have := hf_adj k (by omega)
      rwa [show k + 1 = L by omega, hf_loop] at this
    rw [hki.2] at hwi
    exact not_adj_of_cliqueFree_three hTF hwk hk_adj hwi
  -- Helper: an odd arc from p to q (with p < q < L, q - p + 2 < L) gives a shorter odd closed walk via w
  have harc_short : ∀ p q : ℕ, p < q → q < L → Odd (q - p) → q - p + 2 < L →
      G.Adj w (f p) → G.Adj w (f q) → False := by
    intro p q hpq hqL hodd hshort hwp hwq
    have hodd2 : Odd (q - p + 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    apply hL_min (q - p + 2) hshort hodd2
    refine ⟨fun t => if t = 0 then w else if t ≤ q - p + 1 then f (p + (t - 1)) else w, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro t ht
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
        simpa using hwp
      · by_cases ht1 : t + 1 ≤ q - p + 1
        · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
            show p + (t + 1 - 1) = (p + (t - 1)) + 1 by omega]
          exact hf_adj (p + (t - 1)) (by omega)
        · have hteq : t = q - p + 1 := by omega
          subst hteq
          rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
            show p + (q - p + 1 - 1) = q by omega]
          exact hwq.symm
  -- Since (j - i) + (k - j) + (L - (k - i)) = L is odd, at least one of the three arcs is odd!
  by_cases ho1 : Odd (j - i)
  · exact harc_short i j hij (by omega) ho1 (by omega) hwi hwj
  · by_cases ho2 : Odd (k - j)
    · exact harc_short j k hjk hkL ho2 (by omega) hwj hwk
    · -- Third arc L - (k - i) must be odd, length d3 + 2 <= L - 2 < L
      have ho3 : Odd (L - (k - i) + 2) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp ho1
        obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp ho2
        exact ⟨a - b - c + 1, by omega⟩
      apply hL_min (L - (k - i) + 2) (by omega) ho3
      refine ⟨fun t =>
        if t = 0 then w
        else if t ≤ L - k + 1 then f (k + (t - 1))
        else if t ≤ L - (k - i) + 1 then f (t - (L - k + 1))
        else w, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · intro t ht
        dsimp only
        by_cases ht0 : t = 0
        · subst ht0
          rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
          simpa using hwk
        · by_cases ht1 : t + 1 ≤ L - k + 1
          · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
              show k + (t + 1 - 1) = (k + (t - 1)) + 1 by omega]
            exact hf_adj (k + (t - 1)) (by omega)
          · by_cases ht2 : t ≤ L - k + 1
            · have hteq : t = L - k + 1 := by omega
              subst hteq
              by_cases hi0 : i = 0
              · subst hi0
                rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop]
                exact hwi.symm
              · rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_pos (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop,
                  show L - k + 1 + 1 - (L - k + 1) = 1 by omega]
                exact hf_adj 0 (by omega)
            · by_cases ht3 : t + 1 ≤ L - (k - i) + 1
              · rw [if_neg ht0, if_neg ht2, if_pos (by omega), if_neg (by omega), if_neg ht1, if_pos ht3,
                  show t + 1 - (L - k + 1) = (t - (L - k + 1)) + 1 by omega]
                exact hf_adj (t - (L - k + 1)) (by omega)
              · have hteq : t = L - (k - i) + 1 := by omega
                subst hteq
                rw [if_neg ht0, if_neg ht2, if_pos (le_refl _), if_neg (by omega), if_neg ht1, if_neg (by omega),
                  show L - (k - i) + 1 - (L - k + 1) = i by omega]
                exact hwi.symm

end HighCoreOdd44

/- # Exact finite weighted block identities. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def bv (p:Prop):ℚ:=if p then 1 else 0
theorem bv0(p:Prop):0≤ bv p:=by unfold bv;split <;> norm_num
theorem bv1(p:Prop):bv p≤1:=by unfold bv;split <;> norm_num
private def atag(w:V→ℚ)(l:V→ Fin 6)(j:Fin 6)(x:V):ℚ:=if l x=j then w x else 0
omit [Fintype V] in
theorem ann{w:V→ℚ}(wn:∀x,0≤ w x)(l:V→ Fin 6)(j:Fin 6)(x:V):0≤ atag w l j x:=by unfold atag;split <;> simp[wn]
theorem av_part(w g:V→ℚ)(l:V→ Fin 6):av w g=∑j,av (atag w l j) g:=by
 unfold av;rw[sum_comm];apply sum_congr rfl;intro x _;simp[atag,ite_mul]
theorem total_part(w:V→ℚ)(l:V→ Fin 6):total w=∑j,total (atag w l j):=by
 simpa only[av_const,one_mul] using av_part w (fun _=>1) l
private def bi(u v:V→ℚ)(g:V→ V→ℚ):ℚ:=av u (fun x=>av v (g x))
theorem bi_swap(u v:V→ℚ)(g:V→ V→ℚ):bi u v g=bi v u (fun x y=>g y x):=by
 unfold bi av;simp only[mul_sum];rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _;ring
theorem bi_mono{u v:V→ℚ}(un:∀x,0≤ u x)(vn:∀x,0≤ v x){f g:V→ V→ℚ}(h:∀x y,f x y≤ g x y):bi u v f≤ bi u v g:=
 av_mono un (fun x=>av_mono vn (h x))
theorem bi_const(u v:V→ℚ)(k:ℚ):bi u v (fun _ _=>k)=k*total u*total v:=by simp[bi,av_const];ring
theorem av_fin_sum {J:Type}[Fintype J](u:V→ℚ)(g:J→ V→ℚ):av u (fun x=>∑j,g j x)=∑j,av u (g j):=by
 unfold av;simp only[mul_sum];rw[sum_comm]
theorem bi_partL(w v:V→ℚ)(l:V→ Fin 6)(g:V→ V→ℚ):bi w v g=∑j,bi (atag w l j) v g:=av_part .. 
theorem bi_partR(u w:V→ℚ)(l:V→ Fin 6)(g:V→ V→ℚ):bi u w g=∑j,bi u (atag w l j) g:=by
 calc _=av u (fun x=>∑j,av (atag w l j) (g x)):=av_congr _ (fun x=>av_part ..)
      _=_:=av_fin_sum .. 
private def ed (G:SimpleGraph V)(u v:V→ℚ):ℚ:=bi u v (fun x y=>bv (G.Adj x y))
private def deg (G:SimpleGraph V)(w:V→ℚ)(x:V):ℚ:=av w (fun y=>bv (G.Adj x y))
theorem ed_sym(G:SimpleGraph V)(u v:V→ℚ):ed G u v=ed G v u:=by
 unfold ed;rw[bi_swap];congr 1;funext x y;rw[G.adj_comm y x]
theorem ed_nn(G:SimpleGraph V){u v:V→ℚ}(un:∀x,0≤ u x)(vn:∀x,0≤ v x):0≤ ed G u v:=by
 calc (0:ℚ)=bi u v (fun _ _=>0):=by rw[bi_const];ring
      _≤_:=bi_mono un vn (fun x y=>bv0 _)
theorem ed_cap(G:SimpleGraph V){u v:V→ℚ}(un:∀x,0≤ u x)(vn:∀x,0≤ v x):ed G u v≤ total u*total v:=by
 calc _≤ bi u v (fun _ _=>1):=bi_mono un vn (fun x y=>bv1 _)
      _=_:=by rw[bi_const];ring
theorem ed_const(G:SimpleGraph V)(c:ℚ)(x:V):deg G (fun _=>c) x=c*(G.degree x:ℚ):=by
 classical
 unfold deg av bv
 have q:(univ:Finset V).filter (G.Adj x)=G.neighborFinset x:=by ext y;simp
 simp only[mul_ite,mul_one,mul_zero,←sum_filter,q,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,mul_comm]
theorem frameCount (A:Fin 6→ Fin 6→ℚ)(sym:∀i j,A i j=A j i)
 (zero:∀i j:I,cyc i j=false→ A i.castSucc j.castSucc=0):
 (∑i,∑j,A i j)=2*(∑i:I,A i.castSucc (i+1).castSucc)+2*(∑i:I,A 5 i.castSucc)+A 5 5:=by
 have Z(i j:I)(z:cyc i j=false):=zero i j z
 -- The 5-cycle has five unoriented legal pairs.
 rw[expand6]
 simp only[expand6,expand5]
 have z00: A 0 0=0:=Z 0 0 (by decide +kernel)
 have z02: A 0 2=0:=Z 0 2 (by decide +kernel)
 have z03: A 0 3=0:=Z 0 3 (by decide +kernel)
 have z11: A 1 1=0:=Z 1 1 (by decide +kernel)
 have z13: A 1 3=0:=Z 1 3 (by decide +kernel)
 have z14: A 1 4=0:=Z 1 4 (by decide +kernel)
 have z20: A 2 0=0:=Z 2 0 (by decide +kernel)
 have z22: A 2 2=0:=Z 2 2 (by decide +kernel)
 have z24: A 2 4=0:=Z 2 4 (by decide +kernel)
 have z30: A 3 0=0:=Z 3 0 (by decide +kernel)
 have z31: A 3 1=0:=Z 3 1 (by decide +kernel)
 have z33: A 3 3=0:=Z 3 3 (by decide +kernel)
 have z41: A 4 1=0:=Z 4 1 (by decide +kernel)
 have z42: A 4 2=0:=Z 4 2 (by decide +kernel)
 have z44: A 4 4=0:=Z 4 4 (by decide +kernel)
 change (A 0 0 + A 0 1 + A 0 2 + A 0 3 + A 0 4 + A 0 5) + (A 1 0 + A 1 1 + A 1 2 + A 1 3 + A 1 4 + A 1 5) + (A 2 0 + A 2 1 + A 2 2 + A 2 3 + A 2 4 + A 2 5) + (A 3 0 + A 3 1 + A 3 2 + A 3 3 + A 3 4 + A 3 5) + (A 4 0 + A 4 1 + A 4 2 + A 4 3 + A 4 4 + A 4 5) + (A 5 0 + A 5 1 + A 5 2 + A 5 3 + A 5 4 + A 5 5)=2*(A 0 1 + A 1 2 + A 2 3 + A 3 4 + A 4 0)+2*(A 5 0 + A 5 1 + A 5 2 + A 5 3 + A 5 4)+A 5 5
 simp only[z00,z02,z03,z11,z13,z14,z20,z22,z24,z30,z31,z33,z41,z42,z44]
 linarith only[sym 0 1,sym 0 4,sym 0 5,sym 1 2,sym 1 5,sym 2 3,sym 2 5,sym 3 4,sym 3 5,sym 4 5]
theorem classRange(a:I→ℚ)(r:ℚ)(tot:(∑i,a i)+r=1)(ind:∀i,a i+a (i+2)≤2/5):
 ∀i,1/5-r≤ a i ∧ a i≤1/5+r:=by
 have p0:=ind 0;have p1:=ind 1;have p2:=ind 2;have p3:=ind 3;have p4:=ind 4
 rw[expand5] at tot
 change a 0+a 2 ≤2/5 at p0
 change a 1+a 3 ≤2/5 at p1
 change a 2+a 4 ≤2/5 at p2
 change a 3+a 0 ≤2/5 at p3
 change a 4+a 1 ≤2/5 at p4
 intro i;fin_cases i <;> constructor <;> dsimp <;> linarith
theorem capSum(a:I→ℚ)(r:ℚ)(rn:0≤ r)(nn:∀i,0≤ a i)(tot:(∑i,a i)+r=1)(ind:∀i,a i+a (i+2)≤2/5):
 (∑i,a i*a (i+1))≤(1-r)/5 ∧ (∑i,a i*a (i+1))≤1/5-(2/5)*r+5*r^2:=by
 have v:=classRange a r tot ind
 have q:(∑i,a i*(a (i+4)+a (i+1)))≤∑i,a i*(2/5):=by
   apply sum_le_sum;intro i _;apply mul_le_mul_of_nonneg_left _ (nn _)
   have b:=ind (i+4);have z:∀i:I,i+4+2=i+1:=by decide +kernel
   rwa[z]at b
 have z(k:I):(a k-1/5)*(a (k+1)-1/5)≤ r^2:=by
   have x:=v k;have y:=v (k+1)
   by_cases pos:0≤ a k-1/5
   · have h:=mul_le_mul_of_nonneg_left (show a (k+1)-1/5≤ r by linarith only[y.2]) pos
     nlinarith only[h,mul_le_mul_of_nonneg_right (show a k-1/5≤ r by linarith only[x.2]) rn]
   · have h:=mul_le_mul_of_nonpos_left (show -r≤ a (k+1)-1/5 by linarith only[y.1]) (le_of_not_ge pos)
     nlinarith only[h,mul_le_mul_of_nonneg_right (show 1/5-a k≤ r by linarith only[x.1]) rn]
 have s:=sum_le_sum (s:=univ) (fun k _=>z k)
 rw[expand5] at tot
 simp only[expand5] at q s ⊢
 change a 0*(a 4+a 1) + a 1*(a 0+a 2) + a 2*(a 1+a 3) + a 3*(a 2+a 4) + a 4*(a 3+a 0)≤ a 0*(2/5) + a 1*(2/5) + a 2*(2/5) + a 3*(2/5) + a 4*(2/5) at q
 change (a 0-1/5)*(a 1-1/5) + (a 1-1/5)*(a 2-1/5) + (a 2-1/5)*(a 3-1/5) + (a 3-1/5)*(a 4-1/5) + (a 4-1/5)*(a 0-1/5)≤ r^2+r^2+r^2+r^2+r^2 at s
 change (a 0*a 1 + a 1*a 2 + a 2*a 3 + a 3*a 4 + a 4*a 0≤(1-r)/5) ∧ (a 0*a 1 + a 1*a 2 + a 2*a 3 + a 3*a 4 + a 4*a 0≤1/5-2/5*r+5*r^2)
 constructor <;> nlinarith only[tot,q,s]
end
end HighCore44

/- # Resampling one vertex per pentagon class, with rational product probabilities. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def five(w:I→ V→ℚ)(h:(I→ V)→ℚ):ℚ:=
 av (w 0) fun a=>av (w 1) fun b=>av (w 2) fun c=>av (w 3) fun d=>av (w 4) fun e=>h ![a,b,c,d,e]
theorem five_mono{u:I→ V→ℚ}{f g:(I→ V)→ℚ}(wn:∀i x,0≤ u i x)(h:∀t,f t≤ g t):five u f≤ five u g:=
 av_mono (wn _) fun _=>av_mono (wn _) fun _=>av_mono (wn _) fun _=>av_mono (wn _) fun _=>av_mono (wn _) fun _=>h _
theorem five_const(u:I→ V→ℚ)(mw:∀i,total (u i)=1)(c:ℚ):five u (fun _=>c)=c:=by simp[five,av_const,mw]
theorem five_add(u:I→ V→ℚ)(f g:(I→ V)→ℚ):five u (fun t=>f t+g t)=five u f+five u g:=by simp only[five,av_add]
theorem five_scale(u:I→ V→ℚ)(f:(I→ V)→ℚ)(c:ℚ):five u (fun t=>c*f t)=c*five u f:=by simp only[five,av_scale]
theorem five_sum(u:I→ V→ℚ)(f:I→(I→ V)→ℚ):
 five u (fun t=>∑i,f i t)=∑i,five u (f i):=by simp only[expand5,five_add]
theorem five_one(u:I→ V→ℚ)(mw:∀i,total (u i)=1)(i:I)(g:V→ℚ):
 five u (fun t=>g (t i))=av (u i) g:=by
 fin_cases i <;> simp [five,av_const,mw]
theorem av_swap2(a b:V→ℚ)(h:V→ V→ℚ):av a (fun x=>av b (fun y=>h x y))=av b (fun y=>av a (fun x=>h x y)):=by
 unfold av;simp only[mul_sum];rw[sum_comm];apply sum_congr rfl;intro y _;apply sum_congr rfl;intro x _;ring
theorem five_two(u:I→ V→ℚ)(mw:∀i,total (u i)=1)(i:I)(g:V→ V→ℚ):
 five u (fun t=>g (t i) (t (i+1)))=av (u i) (fun x=>av (u (i+1)) (fun y=>g x y)):=by
 fin_cases i <;> simp [five,av_const,mw]
 exact av_swap2 _ _ _
private def miss(G:SimpleGraph V)(u v:V→ℚ):ℚ:=av u (fun x=>av v (fun y=>if G.Adj x y then 0 else 1))
theorem resample(G:SimpleGraph V)(u:I→ V→ℚ)(un:∀i x,0≤ u i x)(mw:∀i,total (u i)=1)
 (gap:V→ℚ)(gn:∀x,0≤ gap x)(q:ℚ)(qn:0≤ q)
 (price:(∑i,av (u i) gap)+q*(∑i,miss G (u i) (u (i+1)))< q):
 ∃f:I→ V,(∀i,G.Adj (f i) (f (i+1))) ∧ (∑i,gap (f i))≤ q:=by
 by_contra! h
 let d:(I→ V)→ℚ:=fun f=>∑i,gap (f i)
 let e:(I→ V)→ℚ:=fun f=>∑i,if G.Adj (f i) (f (i+1)) then 0 else 1
 have path (f:I→ V):q≤ d f+q*e f:=by
   have nn:0≤ d f:=sum_nonneg fun i _=>gn _
   by_cases good:∀i,G.Adj (f i) (f (i+1))
   · have ev:e f=0:=by simp[e,good]
     rw[ev,mul_zero,add_zero];exact (h f good).le
   · push Not at good;obtain ⟨i,hi⟩:=good
     have s:1≤ e f:=calc
       (1:ℚ)=(if G.Adj (f i) (f (i+1)) then 0 else 1):=by rw[if_neg hi]
       _≤_:=single_le_sum (f:=fun (j:I)=>if G.Adj (f j) (f (j+1)) then (0:ℚ) else 1) (fun j (_:j∈(univ:Finset I))=>by split_ifs <;> norm_num) (mem_univ i)
     linarith only[nn,mul_le_mul_of_nonneg_left s qn]
 have avq:=five_mono un path
 rw[five_const _ mw,five_add,five_scale]at avq
 have dd:five u d=∑i,av (u i) gap:=by dsimp only[d];rw[five_sum];simp_rw[five_one _ mw]
 have ee:five u e=∑i,miss G (u i) (u (i+1)):=by
   dsimp only[e];rw[five_sum];apply sum_congr rfl;intro i _
   exact five_two _ mw i (fun x y=>if G.Adj x y then 0 else 1)
 rw[dd,ee]at avq;exact (not_lt_of_ge avq) price
end
end HighCore44

/- # The common-neighbour pentagonal core cut out by a five-walk. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def walk(G:SimpleGraph V)(f:I→ V):Prop:=∀i,G.Adj (f i) (f (i+1))
private def mask(G:SimpleGraph V)(f:I→ V)(x:V)(i:I):Bool:=decide (G.Adj x (f i))
private def label(G:SimpleGraph V)(f:I→ V)(x:V):Fin 6:=cls (mask G f x)
omit [Fintype V] in
theorem noTri(G:SimpleGraph V)(tri:G.CliqueFree 3){u v x:V}(uv:G.Adj u v)(vx:G.Adj v x)(ux:G.Adj u x):False:=
 tri {u,v,x} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,ux,vx⟩)
omit [Fintype V] in
theorem maskOK(G:SimpleGraph V)(tri:G.CliqueFree 3){f:I→ V}(fw:walk G f)(x:V):legal (mask G f x)=true:=by
 apply List.all_eq_true.mpr;intro i _
 by_cases h:G.Adj x (f i)
 · have n:¬G.Adj x (f (i+1)):=fun hn=>noTri G tri h (fw i) hn
   simp[mask,h,n]
 · simp[mask,h]
omit [Fintype V] in
theorem coreAdj(G:SimpleGraph V)(tri:G.CliqueFree 3){f:I→ V}{x y:V}{i j:I}
 (xi:label G f x=i.castSucc)(yj:label G f y=j.castSucc)(ij:cyc i j=false):¬G.Adj x y:=by
 obtain ⟨k,hx,hy⟩:=mask_shared _ _ _ _ xi yj ij
 have xk:G.Adj x (f k):=of_decide_eq_true hx
 have yk:G.Adj y (f k):=of_decide_eq_true hy
 exact fun xy=>noTri G tri xy yk xk
theorem num_count(m:I→ Bool):((num m:Nat):ℚ)=∑i:I,bv (m i=true):=by
 have q:∀m:I→ Bool,num m=(if m 0 then 1 else 0)+(if m 1 then 1 else 0)+(if m 2 then 1 else 0)+(if m 3 then 1 else 0)+(if m 4 then 1 else 0):=by decide +kernel
 rw[q,expand5];unfold bv;split_ifs <;> norm_num
theorem exceptionalBound(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(wn:∀x,0≤ w x)(mw:total w=1)
 {f:I→ V}(fw:walk G f):total (atag w (label G f) 5)≤∑i,(2/5-deg G w (f i)):=by
 let out:=fun x=>bv (label G f x=5)
 let seen:=fun (i:I) (x:V)=>bv (G.Adj x (f i))
 have per(x:V):out x+(∑i,seen i x)≤2:=by
   have e:=mask_count (mask G f x) (maskOK G tri fw x)
   have ec:((num (mask G f x):Nat):ℚ)+(if cls (mask G f x)=5 then (1:ℚ) else 0)≤2:=by
     split_ifs at * <;> exact_mod_cast e
   rw[num_count] at ec
   change bv (label G f x=5)+(∑i,bv (G.Adj x (f i)))≤2
   by_cases z:cls (mask G f x)=5 <;> simp only[label,bv,mask,decide_eq_true_eq] at * <;> simp_all[add_comm]
 have a:=av_mono wn per
 have ov:av w out=total (atag w (label G f) 5):=by unfold av total out bv atag;apply sum_congr rfl;intro x _;split_ifs <;> simp
 have sm(i:I):av w (seen i)=deg G w (f i):=by apply av_congr;intro x;dsimp only[seen];rw[G.adj_comm x]
 rw[av_add,ov,av_fin_sum,av_const,mw,mul_one]at a;simp_rw[sm]at a
 rw[sum_sub_distrib];norm_num;linarith
private def cvec(G:SimpleGraph V)(w:V→ℚ)(f:I→ V)(i:Fin 6):V→ℚ:=atag w (label G f) i
theorem coreZero(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)(f:I→ V)(i j:I)(ij:cyc i j=false):
 ed G (cvec G w f i.castSucc) (cvec G w f j.castSucc)=0:=by
 unfold ed bi av;apply sum_eq_zero;intro x _
 by_cases xi:label G f x=i.castSucc
 · apply mul_eq_zero_of_right;apply sum_eq_zero;intro y _
   by_cases yj:label G f y=j.castSucc
   · simp[bv,coreAdj G tri xi yj ij]
   · simp[cvec,atag,yj]
 · simp[cvec,atag,xi]
private def massOf (w:V→ℚ)(p:V→ Prop):ℚ:=av w (fun x=>bv (p x))
theorem classMass(w:V→ℚ)(l:V→ Fin 6)(j:Fin 6):total (atag w l j)=massOf w (fun x=>l x=j):=by
 unfold total atag massOf av bv;apply sum_congr rfl;intro x _;by_cases h:l x=j <;> simp[h]
theorem pairClass(G:SimpleGraph V)(tri:G.CliqueFree 3)(w:V→ℚ)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (f:I→ V)(i:I):
 total (cvec G w f i.castSucc)+total (cvec G w f (i+2).castSucc)≤2/5:=by
 let l:=label G f;let j:=i+2
 let s:=fun x=>l x=i.castSucc ∨ l x=j.castSucc
 have no:∀i:I,cyc i i=false ∧ cyc i (i+2)=false ∧ cyc (i+2) i=false ∧ cyc (i+2) (i+2)=false∧i.castSucc≠(i+2).castSucc:=by decide +kernel
 have b:=no i
 have st:∀x,s x→∀y,s y→¬G.Adj x y:=by
   intro x hx y hy;rcases hx with a|a <;> rcases hy with z|z
   · exact coreAdj G tri a z b.1
   · exact coreAdj G tri a z b.2.1
   · exact coreAdj G tri a z b.2.2.1
   · exact coreAdj G tri a z b.2.2.2.1
 have h:=alpha s st
 change total (atag w l i.castSucc)+total (atag w l j.castSucc)≤_
 rw[classMass,classMass];apply le_trans _ h;apply le_of_eq
 unfold massOf;rw[←av_add];apply av_congr;intro x
 have ne:i.castSucc≠j.castSucc:=b.2.2.2.2
 by_cases a:l x=i.castSucc <;> by_cases z:l x=j.castSucc <;> simp_all[s,bv]
end
end HighCore44

/- # Missing legal edge mass and genuine cycle refinement. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem total_nn {v:V→ℚ}(vn:∀x,0≤ v x):0≤ total v:=sum_nonneg fun x _=>vn x
private def cap(G:SimpleGraph V)(w:V→ℚ)(f:I→ V)(j:Fin 6):ℚ:=total (cvec G w f j)
private def defect(G:SimpleGraph V)(w:V→ℚ)(f:I→ V)(i:I):ℚ:=
 cap G w f i.castSucc*cap G w f (i+1).castSucc-ed G (cvec G w f i.castSucc) (cvec G w f (i+1).castSucc)
theorem defect_nn(G:SimpleGraph V){w:V→ℚ}(wn:∀x,0≤ w x)(f:I→ V)(i:I):0≤ defect G w f i:=by
 exact sub_nonneg.mpr (ed_cap G (ann wn _ _) (ann wn _ _))
theorem capTotals(G:SimpleGraph V)(w:V→ℚ)(f:I→ V)(mw:total w=1):
 (∑i:I,cap G w f i.castSucc)+cap G w f 5=1:=by
 rw[←expand6,←mw];exact (total_part w (label G f)).symm
theorem estimate(G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(mw:total w=1)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (dc:∀x,deg G w x≤2/5)(p:797/2000≤ ed G w w)(f:I→ V):
 let r:=cap G w f 5
 (∀i:I,1/5-r≤ cap G w f i.castSucc) ∧
 (∑i,defect G w f i)≤3/4000+min (r/5) (5*r^2):=by
 let v:=cvec G w f
 let r:=cap G w f 5
 let a:=fun (i:I)=>cap G w f i.castSucc
 let A:=fun (j k:Fin 6)=>ed G (v j) (v k)
 have vn:∀i x,0≤ v i x:=fun i=>ann wn _ _
 have rn:0≤ r:=total_nn (vn _)
 have an:∀i,0≤ a i:=fun i=>total_nn (vn _)
 have tot: (∑i,a i)+r=1:=capTotals G w f mw
 have ind:∀i,a i+a (i+2)≤2/5:=pairClass G tri w alpha f
 have cs:=capSum a r rn an tot ind
 have all:ed G w w=∑i,∑j,A i j:=by
   change bi w w _=_
   rw[bi_partL w w (label G f)];apply sum_congr rfl;intro i _
   exact bi_partR _ w (label G f) _
 have form:=frameCount A (fun i j=>ed_sym G _ _) (coreZero G tri w f)
 have row:ed G (v 5) w=(∑i:I,A 5 i.castSucc)+A 5 5:=by
   change bi _ w _=_
   rw[bi_partR _ w (label G f)]
   exact expand6 _
 have rowcap:ed G (v 5) w≤(2/5)*r:=calc
   _≤ av (v 5) (fun _=>2/5):=av_mono (vn 5) dc
   _=_:=av_const _ _
 have rz:0≤ A 5 5:=ed_nn G (vn _) (vn _)
 have el:797/2000≤2*(∑i:I,A i.castSucc (i+1).castSucc)+(4/5)*r:=by linarith only[p,all,form,row,rowcap,rz]
 constructor
 · exact fun i=>(classRange a r tot ind i).1
 · change ∑i, (a i*a (i+1)-A i.castSucc (i+1).castSucc)≤3/4000+min (r/5) (5*r^2)
   rw[sum_sub_distrib,add_min];apply le_min <;> linarith only[cs.1,cs.2,el]
theorem av_wscale(u:V→ℚ)(k:ℚ)(g:V→ℚ):av (fun x=>k*u x) g=k*av u g:=by
 unfold av;rw[mul_sum];apply sum_congr rfl;intro x _;ring
theorem normMiss(G:SimpleGraph V)(w v:V→ℚ)(s t:ℚ):
 miss G (fun x=>s*w x) (fun x=>t*v x)=s*t*(total w*total v-ed G w v):=by
 change av _ _=_
 rw[av_wscale]
 simp_rw[av_wscale,av_scale]
 have eq:bi w v (fun x y=>if G.Adj x y then 0 else 1)=total w*total v-ed G w v:=by
   have b:bi w v (fun x y=>(if G.Adj x y then 0 else 1)+bv (G.Adj x y))=bi w v (fun _ _=>1):=by
     apply congrArg;funext x y;simp[bv];split_ifs <;> norm_num
   rw[bi_const] at b
   change av w (fun x=>av v (fun y=>(if G.Adj x y then 0 else 1)+bv (G.Adj x y)))=_ at b
   simp_rw[av_add]at b
   change _+ed G w v=_ at b
   change bi w v (fun x y=>if G.Adj x y then 0 else 1)+ed G w v=1*total w*total v at b
   linarith only[b]
 change s*(t*bi w v (fun x y=>if G.Adj x y then 0 else 1))=_
 rw[eq];ring
theorem boost(G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(mw:total w=1)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (dc:∀x,deg G w x≤2/5)(p:797/2000≤ ed G w w)
 (f:I→ V)(b q:ℚ)(rb:cap G w f 5≤ b)(bp:0<1/5-b)(qn:0≤ q)
 (price:(3/2000)/(1/5-b)+q*((3/4000+min (b/5) (5*b^2))/(1/5-b)^2)< q):
 ∃g:I→ V,walk G g ∧ cap G w g 5≤ q:=by
 let s:=1/5-b
 have sp:0< s:=bp
 let v:=cvec G w f
 let a:=fun (i:I)=>cap G w f i.castSucc
 let u:=fun (i:I)(x:V)=>(a i)⁻¹*v i.castSucc x
 let g:=fun x=>2/5-deg G w x
 have gn:∀x,0≤ g x:=fun x=>sub_nonneg.mpr (dc x)
 have vn:∀i x,0≤ v i x:=fun i=>ann wn _ _
 have est:=estimate G tri wn mw alpha dc p f
 have low(i:I):s≤ a i:=le_trans (sub_le_sub_left rb _) (est.1 i)
 have pos(i:I):0< a i:=lt_of_lt_of_le sp (low i)
 have un:∀i x,0≤ u i x:=fun i x=>mul_nonneg (inv_nonneg.mpr (pos i).le) (vn _ _)
 have norm(i:I):total (u i)=1:=by
   have h:=av_wscale (v i.castSucc) (a i)⁻¹ (fun _=>1)
   simp only[av_const,one_mul] at h
   change total (fun x=>(a i)⁻¹*v i.castSucc x)=_
   rw[h];change (a i)⁻¹*a i=1;exact inv_mul_cancel₀ (pos i).ne'
 have gsum:(∑i:I,av (v i.castSucc) g)≤3/2000:=by
   have all:=av_part w g (label G f)
   rw[expand6]at all
   have h:0≤ av (v 5) g:=sum_nonneg fun x _=>mul_nonneg (vn 5 x) (gn x)
   have gap:av w g=2/5-ed G w w:=by
     change av w (fun x=>2/5-deg G w x)=_
     rw[av_sub,av_const,mw,mul_one];rfl
   change av w g=(∑i:I,av (v i.castSucc) g)+av (v 5) g at all
   linarith
 have gm:(∑i,av (u i) g)≤(3/2000)/s:=by
   apply (le_div_iff₀ sp).mpr
   rw[sum_mul];apply le_trans _ gsum;apply sum_le_sum;intro i _
   change av (fun x=>(a i)⁻¹*v i.castSucc x) g*s≤_
   rw[av_wscale];have nn:0≤ av (v i.castSucc) g:=sum_nonneg fun x _=>mul_nonneg (vn _ x) (gn x)
   calc (a i)⁻¹*av (v i.castSucc) g*s=(s/a i)*av (v i.castSucc) g:=by ring
        _≤1*av (v i.castSucc) g:=mul_le_mul_of_nonneg_right ((div_le_one (pos i)).mpr (low i)) nn
        _=_:=one_mul _
 have rn:0≤ cap G w f 5:=total_nn (vn 5)
 have mm:(∑i,miss G (u i) (u (i+1)))≤(3/4000+min (b/5) (5*b^2))/s^2:=by
   apply (le_div_iff₀ (sq_pos_of_pos sp)).mpr;rw[sum_mul]
   calc _≤∑i,defect G w f i:=by
          apply sum_le_sum;intro i _
          change miss G (fun x=>(a i)⁻¹*v i.castSucc x) (fun x=>(a (i+1))⁻¹*v (i+1).castSucc x)*s^2≤_
          rw[normMiss];change _*(defect G w f i)*s^2≤_
          have h:s^2≤ a i*a (i+1):=by simpa only[pow_two] using (mul_le_mul (low i) (low (i+1)) sp.le (pos i).le)
          calc _=(s^2/(a i*a (i+1)))*defect G w f i:=by rw[div_eq_mul_inv,mul_inv_rev];ring
               _≤1*defect G w f i:=mul_le_mul_of_nonneg_right ((div_le_one (mul_pos (pos _) (pos _))).mpr h) (defect_nn G wn f i)
               _=_:=one_mul _
        _≤_:=est.2
        _≤_:=by
          apply add_le_add (le_refl (3/4000:ℚ));apply min_le_min
          · linarith only[rb]
          · have hh:(cap G w f 5)^2≤ b^2:=sq_le_sq' (by linarith only[rn,rb]) rb
            linarith only[hh]
 obtain ⟨t,tw,ti⟩:=resample G u un norm g gn q qn (lt_of_le_of_lt (add_le_add gm (mul_le_mul_of_nonneg_left mm qn)) price)
 exact ⟨t,tw,(exceptionalBound G tri w wn mw tw).trans ti⟩
end
end HighCore44

/- # A good anchor pentagon in a dense weighted counterexample. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42 HighCoreOdd44
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem av_range(w:V→ℚ)(g:ℕ→ V→ℚ)(L:ℕ):av w (fun x=>∑j∈range L,g j x)=∑j∈range L,av w (g j):=by
 unfold av;simp only[mul_sum];rw[sum_comm]
theorem initial(G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(mw:total w=1)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (dc:∀x,deg G w x≤2/5)(p:797/2000≤ ed G w w):
 ∃f:I→ V,walk G f ∧ total (atag w (label G f) 5)≤21/400:=by
 classical
 let hi:V→ Prop:=fun x=>779/2000≤ deg G w x
 let gap:=fun x=>2/5-deg G w x
 let B:=massOf w (fun x=>¬hi x)
 have gsum:av w gap≤3/2000:=by
   change av w (fun x=>2/5-deg G w x)≤_
   rw[av_sub,av_const,mw,mul_one];change 2/5-ed G w w≤_;linarith
 have bad:B≤1/7:=by
   have h:av w (fun x=>(21/2000)*bv (¬hi x))≤ av w gap:=by
     apply av_mono wn;intro x
     by_cases hx:hi x
     · simp[gap,bv,hx,sub_nonneg.mpr (dc x)]
     · have hh:deg G w x<779/2000:=lt_of_not_ge hx
       simp[gap,bv,hx];linarith
   rw[av_scale]at h;change (21/2000)*B≤_ at h;linarith
 let H:=G.induce {x|hi x}
 have ht:H.CliqueFree 3:=(G.cliqueFree_induce_iff _ _).mpr (fun s _=>tri s)
 have nb:¬H.Colorable 2:=by
   rintro ⟨C⟩
   let c(x:V):Fin 2:=if hx:hi x then C ⟨x,hx⟩ else 0
   let S(i:Fin 2)(x:V):Prop:=hi x ∧ c x=i
   have stable(i:Fin 2):∀x,S i x→∀y,S i y→¬G.Adj x y:=by
     rintro x ⟨xh,xc⟩ y ⟨yh,yc⟩ xy
     have hh:H.Adj ⟨x,xh⟩ ⟨y,yh⟩:=xy
     apply C.valid hh
     simpa only[c,dif_pos xh,dif_pos yh] using xc.trans yc.symm
   have a0:=alpha _ (stable 0);have a1:=alpha _ (stable 1)
   have eq:B+massOf w (S 0)+massOf w (S 1)=1:=by
     change av w _+av w _+av w _=_
     rw[←av_add,←av_add,←(show av w (fun _=>1)=1 by rw[av_const,mw,one_mul])]
     apply av_congr;intro x
     have ch:c x=0 ∨ c x=1:=by omega
     rcases ch with k|k <;> by_cases h:hi x <;> simp [S,bv,k,h]
   linarith
 obtain ⟨L,odd,L5,minimal,f,loop,adj,_,_⟩:=exists_shortest_odd_walk_of_nonbip H ht nb
 let cnt(x:V):ℚ:=∑i∈range L,bv (G.Adj x (f i).val)
 have cntEq(x:V):cnt x=(((range L).filter (fun i=>G.Adj x (f i).val)).card:ℚ):=by
   dsimp only[cnt,bv];rw[card_filter];push_cast;apply sum_congr rfl;intro i _;split_ifs <;> simp
 have ch(x:V):cnt x≤(if hi x then 2 else L):=by
   rw[cntEq];by_cases hx:hi x
   · rw[if_pos hx];exact_mod_cast shortest_odd_walk_deg_le_two H ht odd L5 minimal loop adj ⟨x,hx⟩
   · rw[if_neg hx];exact_mod_cast (show ((range L).filter _).card≤ L from (card_filter_le ..).trans_eq (card_range _))
 have cpay(x:V):cnt x≤2+((L:ℚ)-2)*bv (¬hi x):=by
   have h:=ch x;by_cases hx:hi x <;> simp [hx,bv]at h ⊢ <;> linarith
 have ub:=av_mono wn cpay
 rw[av_add,av_const,mw,mul_one,av_scale]at ub
 change av w cnt≤2+((L:ℚ)-2)*B at ub
 have eq:av w cnt=∑i∈range L,deg G w (f i).val:=by
   change av w (fun x=>∑i∈range L,bv (G.Adj x (f i).val))=_
   rw[av_range];apply sum_congr rfl;intro i _;apply av_congr;intro x;rw[G.adj_comm]
 have lb:(L:ℚ)*(779/2000)≤ av w cnt:=by
   rw[eq];calc
     _=∑i∈range L,(779/2000:ℚ):=by simp[nsmul_eq_mul]
     _≤_:=sum_le_sum (fun i _=>(f i).property)
 have ll:(5:ℚ)≤(L:ℚ):=by exact_mod_cast L5
 have bnd:=mul_le_mul_of_nonneg_left bad (show 0≤(L:ℚ)-2 by linarith)
 have l7:(L:ℚ)<7:=by linarith
 have LL:L=5:=by
   have hh:L<7:=by exact_mod_cast l7
   obtain ⟨k,hk⟩:=odd;omega
 let t:I→ V:=fun i=>(f i.val).val
 have tw:walk G t:=by
   intro i;fin_cases i
   · exact adj 0 (by omega)
   · exact adj 1 (by omega)
   · exact adj 2 (by omega)
   · exact adj 3 (by omega)
   · have h:=adj 4 (by omega);rw[show 4+1=L by omega,loop]at h;exact h
 refine ⟨t,tw,(exceptionalBound G tri w wn mw tw).trans ?_⟩
 calc _≤∑i:I,(21/2000:ℚ):=sum_le_sum (fun i _=>by have hh:779/2000≤ deg G w (t i):=(f i.val).property;linarith)
      _=21/400:=by norm_num
end
end HighCore44

/- # Vertexwise optimal recolouring with certified edit budget. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem bi_prod(u v f g:V→ℚ):bi u v (fun x y=>f x*g y)=av u f*av v g:=by
 unfold bi;simp only[av_scale];calc
   _=av u (fun x=>av v g*f x):=av_congr _ (fun x=>mul_comm ..)
   _=_:=by rw[av_scale,mul_comm]
theorem commonCost(G:SimpleGraph V)(tri:G.CliqueFree 3){u v:V→ℚ}(un:∀x,0≤ u x)(vn:∀x,0≤ v x)(x:V):
 deg G u x*deg G v x ≤ total u*total v-ed G u v:=by
 let t:=fun y=>bv (G.Adj x y)
 have guard(y z:V):t y*t z+bv (G.Adj y z)≤1:=by
   by_cases xy:G.Adj x y <;> by_cases xz:G.Adj x z <;> by_cases yz:G.Adj y z <;>
     simp [t,bv,xy,xz,yz]
   exact (noTri G tri xy yz xz).elim
 have h:=bi_mono un vn guard
 change av u (fun y=>av v (fun z=>t y*t z+bv (G.Adj y z)))≤ bi u v (fun _ _=>1) at h
 simp_rw[av_add]at h;rw[bi_const,one_mul] at h
 change bi u v (fun y z=>t y*t z)+ed G u v≤_ at h
 rw[bi_prod]at h
 exact le_sub_iff_add_le.mpr h
private def badGraph(G:SimpleGraph V)(C:V→ I):SimpleGraph V where
 Adj x y:=G.Adj x y ∧ cyc (C x) (C y)=false
 symm:=by constructor;intro x y h;exact ⟨h.1.symm,(cyc_sym _ _).trans h.2⟩
 loopless:=⟨fun x h=>G.loopless.irrefl x h.1⟩
theorem ed_onClasses (B:SimpleGraph V)(w:V→ℚ)(l:V→ Fin 6)(j k:Fin 6)
 (no:∀x y,l x=j→ l y=k→¬B.Adj x y):ed B (atag w l j) (atag w l k)=0:=by
 unfold ed bi av;apply sum_eq_zero;intro x _
 by_cases hx:l x=j
 · apply mul_eq_zero_of_right;apply sum_eq_zero;intro y _
   by_cases hy:l y=k
   · simp[bv,no x y hx hy]
   · simp[atag,hy]
 · simp[atag,hx]
theorem cost(G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(f:I→ V)(q:ℚ)(qn:0≤ q)
 (price:3*(∑i,defect G w f i)≤ q^2):
 ∃C:V→ I,ed (badGraph G C) w w≤2*cap G w f 5*q+(cap G w f 5)^2:=by
 classical
 let l:=label G f
 let v:=cvec G w f
 let r:=cap G w f 5
 let d:=fun (x:V)(i:I)=>deg G (v i.castSucc) x
 have vn:∀i x,0≤ v i x:=fun i=>ann wn _ _
 have dn(x:V)(i:I):0≤ d x i:=sum_nonneg (fun y _=>mul_nonneg (vn _ y) (bv0 _))
 have ds(x:V):(∑i,d x i*d x (i+1))≤∑i,defect G w f i:=
   sum_le_sum (fun i _=>commonCost G tri (vn _) (vn _) x)
 have choose(x:V):∃k:I,(∑i,if cyc k i then (0:ℚ) else d x i)≤ q:=by
   exact chooseColor (d x) (dn x) (ds x) qn price
 let K:=fun x=>Classical.choose (choose x)
 let C:=fun x=>if h:(l x).val<5 then (⟨(l x).val,h⟩:I) else K x
 let B:=badGraph G C
 have labelC(x:V)(j:I)(hx:l x=j.castSucc):C x=j:=by
   dsimp only[C];simp[hx,j.isLt]
 have outC(x:V)(hx:l x=5):C x=K x:=by dsimp only[C];simp[hx]
 have zero(j k:I):ed B (v j.castSucc) (v k.castSucc)=0:=by
   apply ed_onClasses;intro x y hx hy
   rintro ⟨xy,cz⟩
   rw[labelC x j hx,labelC y k hy] at cz
   exact coreAdj G tri hx hy cz xy
 have degB(x:V)(hx:l x=5)(i:I):deg B (v i.castSucc) x=(if cyc (K x) i then 0 else d x i):=by
   dsimp only[deg,d,av];by_cases h:cyc (K x) i=true
   · rw[if_pos h];apply sum_eq_zero;intro y _
     by_cases hy:l y=i.castSucc
     · have no:¬B.Adj x y:=fun h' =>by have bad:=h'.2;rw[outC x hx,labelC y i hy,h]at bad;contradiction
       simp[bv,no]
     · simp[cvec,atag,v,show label G f y≠i.castSucc from hy]
   · rw[if_neg h];apply sum_congr rfl;intro y _
     by_cases hy:l y=i.castSucc
     · have eq:B.Adj x y↔G.Adj x y:=by
         change (_ ∧ cyc (C x) (C y)=false)↔_
         rw[outC x hx,labelC y i hy];simp [Bool.eq_false_iff.mpr h]
       simp only[bv,eq]
     · simp[cvec,atag,v,show label G f y≠i.castSucc from hy]
 have row:(∑i:I,ed B (v 5) (v i.castSucc))≤ q*r:=by
   change (∑i:I,av (v 5) (fun x=>deg B (v i.castSucc) x))≤ q*total (v 5)
   rw[←av_fin_sum,←(av_const (v 5) q)]
   unfold av;apply sum_le_sum;intro x _
   by_cases hx:l x=5
   · apply mul_le_mul_of_nonneg_left _ (vn 5 x)
     simp_rw[degB x hx];exact Classical.choose_spec (choose x)
   · simp[cvec,atag,v,show label G f x≠5 from hx]
 let A:=fun (i j:Fin 6)=>ed B (v i) (v j)
 have all:ed B w w=∑i,∑j,A i j:=by
   change bi w w _=_;rw[bi_partL w w l];apply sum_congr rfl;intro i _;exact bi_partR _ w l _
 have form:=frameCount A (fun i j=>ed_sym B _ _) (fun i j _=>zero i j)
 have zs:(∑i:I,A i.castSucc (i+1).castSucc)=0:=sum_eq_zero (fun i _=>zero i _)
 have rr:ed B (v 5) (v 5)≤ r^2:=by simp only[pow_two];exact ed_cap B (vn 5) (vn 5)
 refine ⟨C,?_⟩;change ed B w w≤2*r*q+r^2
 rw[all,form,zs];change 2*0+2*(∑i:I,ed B (v 5) (v i.castSucc))+ed B (v 5) (v 5)≤_
 nlinarith only[row,rr]
theorem refineWalk(G:SimpleGraph V)(tri:G.CliqueFree 3){w:V→ℚ}(wn:∀x,0≤ w x)(mw:total w=1)
 (alpha:∀S:V→ Prop,(∀x,S x→∀y,S y→¬G.Adj x y)→ massOf w S≤2/5)
 (dc:∀x,deg G w x≤2/5)(p:797/2000≤ ed G w w){f:I→ V}(start:cap G w f 5≤21/400):
 ∃C:V→ I,ed (badGraph G C) w w≤1/1000:=by
 obtain ⟨f1,_,r1⟩:=boost G tri wn mw alpha dc p f _ (22/1000) start (by norm_num) (by norm_num) (by norm_num)
 obtain ⟨f2,_,r2⟩:=boost G tri wn mw alpha dc p f1 _ (1/100) r1 (by norm_num) (by norm_num) (by norm_num)
 obtain ⟨f3,_,r3⟩:=boost G tri wn mw alpha dc p f2 _ (83/10000) r2 (by norm_num) (by norm_num) (by norm_num)
 obtain ⟨t,_,rt⟩:=boost G tri wn mw alpha dc p f3 _ (81/10000) r3 (by norm_num) (by norm_num) (by norm_num)
 have rn:0≤ cap G w t 5:=total_nn (ann wn _ _)
 have sq: (cap G w t 5)^2≤(81/10000:ℚ)^2:=sq_le_sq' (by linarith) rt
 have mm: (∑i,defect G w t i)≤3/4000+5*(cap G w t 5)^2:=le_trans (estimate G tri wn mw alpha dc p t).2 (add_le_add (le_refl (3/4000:ℚ)) (min_le_right ..))
 obtain ⟨C,CC⟩:=cost G tri wn t (57/1000) (by norm_num) (by nlinarith only[mm,sq])
 exact ⟨C,by nlinarith only[CC,sq,rt]⟩
end
end HighCore44

/- # Exact high-density finite-graph theorem. The edit finish and independent-seed rounding are merged. -/
namespace HighCore44
open Finset SimpleGraph ComplementaryShore32 DensityPair42
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem uniformRows(G:SimpleGraph V)(c:ℚ):ed G (fun _=>c) (fun _=>c)=c^2*(∑x:V,(G.degree x:ℚ)):=by
 change av (fun _=>c) (fun x=>deg G (fun _=>c) x)=_
 simp_rw[ed_const];unfold av;rw[mul_sum];apply sum_congr rfl;intro x _;ring
theorem uniformEdges(G:SimpleGraph V)(c:ℚ):ed G (fun _=>c) (fun _=>c)=c^2*(2*(G.edgeSet.ncard:ℚ)):=by
 classical
 rw[uniformRows];congr 1
 have h:=G.sum_degrees_eq_twice_card_edges
 have same:G.edgeSet.ncard=G.edgeFinset.card:=by rw[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
 exact_mod_cast (show (∑x:V,G.degree x)=2*G.edgeSet.ncard by rwa[same])
theorem mass_uniform(P:V→ Prop)(c:ℚ):massOf (fun _=>c) P= c*((univ.filter P).card:ℚ):=by
 unfold massOf av bv;rw[card_filter];push_cast;rw[mul_sum]
private def Good(G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2 ∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
theorem alphaFromSeed(G:SimpleGraph V)(tri:G.CliqueFree 3)(no:¬Good G)(n:ℚ)(nn:n=(Fintype.card V:ℚ))(np:0< n):
 ∀P:V→ Prop,(∀x,P x→∀y,P y→¬G.Adj x y)→ massOf (fun _=>n⁻¹) P≤2/5:=by
 classical
 intro P stable
 let S:Finset V:=univ.filter P
 have ind:∀x∈S,∀y∈S,¬G.Adj x y:=fun x hx y hy=>stable x (mem_filter.mp hx).2 y (mem_filter.mp hy).2
 rw[mass_uniform];change n⁻¹*(S.card:ℚ)≤_
 by_contra! h
 have lo:2*n≤5*(S.card:ℚ):=by
   have q:(2/5:ℚ)<(S.card:ℚ)/n:=by simpa only[div_eq_inv_mul] using h
   have hh:=(lt_div_iff₀ np).mp q;linarith
 have lon:2*Fintype.card V≤5*S.card:=by rw[nn]at lo;exact_mod_cast lo
 apply no
 by_cases big:Fintype.card V/2≤ S.card
 · exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G S ind big
 · have zero:G.induce (S:Set V)=⊥:=by
     ext x y;change G.Adj x.val y.val↔False;simp [ind _ x.property _ y.property]
   apply OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed G tri S lon (by omega)
   rw[zero];simp only[SimpleGraph.edgeSet_bot,Set.ncard_empty, Nat.cast_zero,zero_add,←nn]
   have b:0≤((S.card:ℚ)-2*n/5)*((S.card:ℚ)-n/10):=mul_nonneg (by linarith) (by linarith)
   nlinarith
theorem actual (G:SimpleGraph V)(tri:G.CliqueFree 3)(dense:797*(Fintype.card V)^2≤4000*G.edgeSet.ncard):Good G:=by
 classical
 by_contra no
 let n:ℚ:=Fintype.card V
 by_cases empty:Fintype.card V=0
 · exact no (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G ∅ (by simp) (by simp[empty]))
 have np:0< n:=by change 0<(Fintype.card V:ℚ);exact_mod_cast Nat.pos_of_ne_zero empty
 let w:V→ℚ:=fun _=>n⁻¹
 have wn:∀x,0≤ w x:=fun _=>inv_nonneg.mpr np.le
 have mw:total w=1:=by unfold total w;simp only[sum_const,card_univ,nsmul_eq_mul];change n*n⁻¹=1;exact mul_inv_cancel₀ np.ne'
 have p:797/2000≤ ed G w w:=by
   rw[show ed G w w=n⁻¹^2*(2*(G.edgeSet.ncard:ℚ)) from uniformEdges G _]
   have q:797*n^2≤4000*(G.edgeSet.ncard:ℚ):=by dsimp only[n];exact_mod_cast dense
   field_simp [np.ne'];nlinarith only[q]
 have alpha:=alphaFromSeed G tri no n rfl np
 have dc(x:V):deg G w x≤2/5:=alpha (G.Adj x) (fun y xy z xz yz=>noTri G tri xy yz xz)
 obtain ⟨f,_,fs⟩:=initial G tri wn mw alpha dc p
 obtain ⟨K,b⟩:=refineWalk G tri wn mw alpha dc p fs
 apply no
 apply OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.fullPentagon2000 G tri K
 let B:=badGraph G K
 have rows(x:V):(((univ:Finset V).filter fun y=>G.Adj x y ∧ (((K x).val+1)%5==(K y).val || ((K y).val+1)%5==(K x).val)=false).card)=B.degree x:=by
   rw[←card_neighborFinset_eq_degree];congr 1;ext y
   simp only[mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
   have cz:∀i j:I,((i.val+1)%5==j.val || (j.val+1)%5==i.val)=cyc i j:=by decide +kernel
   change (_ ∧ _=false)↔(_ ∧ cyc (K x) (K y)=false)
   rw[cz]
 simp_rw[rows]
 have bq: (n⁻¹)^2*(∑x:V,(B.degree x:ℚ))≤1/1000:=by rwa[←uniformRows B n⁻¹]
 have hh:1000*(∑x:V,(B.degree x:ℚ))≤ n^2:=by field_simp [np.ne']at bq;linarith
 dsimp only[n]at hh
 exact_mod_cast hh
end
end HighCore44

open Finset SimpleGraph
/-- Lower-density portion of the inherited residual. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    4000 * G.edgeSet.ncard < 797 * (Fintype.card V)^2 →
    10 * G.edgeSet.ncard ≤ (Fintype.card V)^2 →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- Upper portion below the newly eliminated density band. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    4000 * G.edgeSet.ncard < 797 * (Fintype.card V)^2 →
    (Fintype.card V)^2 < 10 * G.edgeSet.ncard →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.H2 :=by
  intro small middle V inst G tri far1 far2 dv col far3 no8 low dense indep expand pair perm
  by_cases high : 797*(Fintype.card V)^2 ≤4000*G.edgeSet.ncard
  · obtain ⟨S,sz,se⟩:=HighCore44.actual G tri high
    refine ⟨(S:Set V),?_,se⟩
    rw[Set.ncard_coe_finset,sz];omega
  · have den:=lt_of_not_ge high
    by_cases sm:10*G.edgeSet.ncard≤(Fintype.card V)^2
    · exact small V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den sm
    · exact middle V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm den (lt_of_not_ge sm)

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R3
