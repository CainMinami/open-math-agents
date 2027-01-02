import OMAStatements.S_oeis_a025065

/-! Kimberling's maximal-prefix conjecture, OEIS A025065.
The first blocks of the lexicographic row enumerate the partitions of each
remainder through floor(n/2). The next partition length gives the first mismatch.
The same sum counts palindromic partitions: halve all multiplicities and retain
the possibly unpaired part. Credits for the partition-count identities are
given with the respective counting and row arguments below. -/

namespace OMA.A025065
open OMA.S_oeis_a025065

theorem enum_nodup (f n c : ℕ) : (parts f n c).Nodup := by
  induction f generalizing n c with
  | zero => simp only [parts]; split <;> simp
  | succ f ih =>
    rw [parts]
    split
    · simp
    · refine List.nodup_flatMap.mpr ⟨fun j _ => (ih _ _).map List.cons_injective,
        (List.nodup_reverse.mpr List.nodup_range).imp fun h x hx hy => h ?_⟩
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      simp at hy
      omega

theorem mem_enum {f n c : ℕ} {xs : List ℕ} (hf : n ≤ f) :
    xs ∈ parts f n c ↔ xs.sum = n ∧ (∀ x ∈ xs, 0 < x ∧ x ≤ c) ∧ xs.Pairwise (· ≥ ·) := by
  induction xs generalizing f n c with
  | nil => cases f <;> rw [parts] <;> split <;> simp <;> omega
  | cons x t ih =>
    simp only [List.sum_cons, List.forall_mem_cons, List.pairwise_cons]
    cases f with
    | zero =>
      obtain rfl : n = 0 := by omega
      simp [parts]
      omega
    | succ f =>
      rw [parts]
      split
      · simp
        omega
      simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨j, hj, y, hy, rfl, rfl⟩
        obtain ⟨hs, h, hp⟩ := (ih (by omega)).1 hy
        exact ⟨by omega, ⟨by omega, fun z hz => ⟨(h z hz).1, by have := (h z hz).2; omega⟩⟩,
          fun z hz => (h z hz).2, hp⟩
      · rintro ⟨hs, ⟨h0, h⟩, hx, hp⟩
        obtain ⟨j, rfl⟩ : ∃ j, x = j+1 := ⟨x-1, by omega⟩
        exact ⟨j, by omega, t, (ih (by omega)).2 ⟨by omega, fun z hz => ⟨(h z hz).1, hx z hz⟩, hp⟩,
          rfl, rfl⟩

theorem of_mem {n : ℕ} {l : List ℕ} (h : l ∈ parts n n n) :
    l.sum = n ∧ 0 ∉ (l : Multiset ℕ) ∧ (l : Multiset ℕ).sort (· ≥ ·) = l := by
  obtain ⟨hs, hp, hl⟩ := (mem_enum le_rfl).1 h
  exact ⟨hs, fun h => (hp 0 h).1.false, by rw [Multiset.coe_sort, List.mergeSort_eq_self _ hl]⟩

theorem sort_mem {n : ℕ} {s : Multiset ℕ} (h : s.sum = n) (nz : 0 ∉ s) :
    s.sort (· ≥ ·) ∈ parts n n n := by
  refine (mem_enum le_rfl).2 ⟨?_, fun x hx => ?_, Multiset.pairwise_sort _ _⟩
  · rw [← Multiset.sum_coe, Multiset.sort_eq, h]
  · rw [Multiset.mem_sort] at hx
    exact ⟨Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hx nz), h ▸ Multiset.le_sum_of_mem hx⟩

theorem distinct_erase : ∀ l : List ℕ, l.eraseDups.Nodup
  | [] => by simp
  | x::xs => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], distinct_erase _⟩
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def IsPal (s : Multiset ℕ) : Prop :=
  ∀ a, s.count a%2=1 → ∀ b, s.count b%2=1 → a=b

theorem list_odd_iff (l : List ℕ) :
    (l.eraseDups.filter fun d => l.count d % 2 == 1).length ≤ 1 ↔ IsPal l := by
  have mem (d : ℕ) : d ∈ l ∧ l.count d % 2 = 1 ↔ l.count d % 2 = 1 :=
    and_iff_right_of_imp fun h => List.count_pos_iff.mp (by omega)
  rw [← List.toFinset_card_of_nodup ((distinct_erase l).filter _), Finset.card_le_one]
  simp [IsPal, mem]

noncomputable def half (s : Multiset ℕ) : Multiset ℕ :=
  (s.toFinsupp.mapRange (·/2) rfl).toMultiset

theorem count_half (s : Multiset ℕ) (a : ℕ) : (half s).count a=s.count a/2 := by
  simp [half,Finsupp.count_toMultiset]

def encode (n : ℕ) (Q : Multiset ℕ) : Multiset ℕ :=
  Q+Q+({n-2*Q.sum} : Multiset ℕ).filter (·≠0)

theorem sum_single (r : ℕ) : (({r} : Multiset ℕ).filter (·≠0)).sum = r := by
  rw [Multiset.filter_singleton]
  split <;> simp_all

theorem encode_half {n : ℕ} {s : Multiset ℕ} (nz : 0∉s) (total : s.sum=n) (pal : IsPal s) :
    2*(half s).sum≤n ∧ encode n (half s)=s := by
  obtain ⟨r, e⟩ : ∃ r, half s+half s+({r} : Multiset ℕ).filter (·≠0)=s := by
    by_cases h : ∃ r, s.count r%2=1
    · obtain ⟨r,hr⟩ := h
      have r0 : r≠0 := by
        rintro rfl
        simp [Multiset.count_eq_zero.mpr nz] at hr
      refine ⟨r, Multiset.ext.mpr fun a => ?_⟩
      simp [Multiset.filter_singleton, r0, count_half, Multiset.count_singleton]
      split_ifs with h
      · subst h
        omega
      · have : s.count a%2≠1 := fun ha => h (pal a ha r hr)
        omega
    · refine ⟨0, Multiset.ext.mpr fun a => ?_⟩
      have := not_exists.1 h a
      simp [Multiset.filter_singleton, count_half]
      omega
  have t := congrArg Multiset.sum e
  rw [Multiset.sum_add, Multiset.sum_add, sum_single] at t
  exact ⟨by omega, by rw [encode, show n-2*(half s).sum=r by omega, e]⟩

theorem pal_eq_sum (n : ℕ) : palCount n = ∑ k ∈ Finset.range (n/2+1), (parts k k k).length := by
  rw [palCount, ← List.toFinset_card_of_nodup ((enum_nodup _ _ _).filter _)]
  simp only [← List.toFinset_card_of_nodup (enum_nodup _ _ _)]
  rw [← Finset.card_sigma]
  refine Finset.card_nbij' (fun l => ⟨(half l).sum, (half l).sort (· ≥ ·)⟩)
    (fun p => (encode n p.2).sort (· ≥ ·)) (fun l h => ?_) (fun p h => ?_) (fun l h => ?_)
    (fun p h => ?_)
  all_goals
    simp [list_odd_iff] at h ⊢
    obtain ⟨h1, h2⟩ := h
  · obtain ⟨hs, nz, -⟩ := of_mem h1
    have := (encode_half nz hs h2).1
    exact ⟨by omega, sort_mem rfl
      (by rw [← Multiset.count_eq_zero, count_half, Multiset.count_eq_zero.2 nz])⟩
  · obtain ⟨hs, nz, -⟩ := of_mem h2
    refine ⟨sort_mem (by simp [encode, sum_single, hs]; omega) (by simpa [encode] using nz),
      fun a ha b hb => ?_⟩
    simp [encode, Multiset.count_filter, Multiset.count_singleton] at ha hb
    split_ifs at ha hb <;> omega
  · obtain ⟨hs, nz, he⟩ := of_mem h1
    rw [(encode_half nz hs h2).2, he]
  · obtain ⟨hs, nz, he⟩ := of_mem h2
    have e : half (encode n p.2) = p.2 := by
      ext a
      simp [count_half, encode, Multiset.count_filter, Multiset.count_singleton]
      split_ifs <;> omega
    rw [e, he, Multiset.sum_coe, hs]

end OMA.A025065

/-!
Clark Kimberling proposed the common-prefix identity in OEIS A025065 (2019).
Reinhard Zumkeller identified the corresponding partial partition sum (2010),
Gus Wiseman identified the equivalent largest-part count (2021), and
Hoang Xuan Thanh gave the explicit summation program (2026).
Here the first mismatch follows directly from the lexicographic enumeration.
See https://oeis.org/A025065 and https://oeis.org/A308355.
-/
namespace OMA.A025065
open OMA.S_oeis_a025065

theorem zero_parts (f c : ℕ) : parts f 0 c = [[]] := by
  cases f <;> simp [parts]

theorem stable (f g t c : ℕ) (hf : t ≤ f) (hg : t ≤ g) : parts f t c = parts g t c := by
  induction f generalizing g t c with
  | zero => simp [Nat.le_zero.mp hf, zero_parts]
  | succ f ih =>
    cases g with
    | zero => simp [Nat.le_zero.mp hg, zero_parts]
    | succ g =>
      simp only [parts]
      split <;> try rfl
      congr 1
      funext j
      rw [ih g _ _ (by omega) (by omega)]

theorem cap_eq (t f c : ℕ) (hc : t ≤ c) : parts f t c = parts f t t := by
  cases f <;> simp only [parts, Nat.min_eq_left hc, Nat.min_self]

def block (r : ℕ) := (parts r r r).map (fun z => z.length+1)

/-- Rows are read in decreasing order of their largest part. -/
def suffix (n c : ℕ) := (parts n n c).map List.length

theorem prefix_split {n k : ℕ} (hk : k ≤ n) (h : 2*k ≤ n+2) :
    row n = (List.range k).flatMap block ++ suffix n (n-k) := by
  induction k with
  | zero => simp [row, suffix]
  | succ k ih =>
    obtain ⟨c, rfl⟩ : ∃ c, n = c+k+1 := ⟨n-k-1, by omega⟩
    rw [ih (by omega) (by omega), List.range_succ, List.flatMap_append, List.append_assoc,
      show c+k+1-k = c+1 by omega, show c+k+1-(k+1) = c by omega]
    congr 1
    have e : parts (c+k) k (c+1) = parts k k k := by
      rw [cap_eq _ _ _ (by omega), stable (c+k) k k k (by omega) le_rfl]
    simp [suffix, block, parts, List.range_succ, Nat.min_eq_right (by omega : c ≤ c+k+1), e,
      Function.comp_def]

theorem common_append (p s t : List ℕ) (h : 2 ∉ s) : common (p++s) (p++2::t) = p.length := by
  induction p with
  | nil => cases s <;> simp_all [common, eq_comm]
  | cons a l ih => simp [common, ih, Nat.add_comm]

/-- After the blocks for residual weights 0 through ⌊n/2⌋, every remaining
partition of n has at least three parts. Larger rows begin their next
block with a two-part partition. -/
theorem common_eq_sum {n m : ℕ} (hn : 2 ≤ n) (hm : 2*(n/2)+2 ≤ m) :
    common (row n) (row m) = ∑ k ∈ Finset.range (n/2+1), (parts k k k).length := by
  obtain ⟨r, hr⟩ : ∃ r, block (n/2+1) = 2 :: r := by
    simp [block, parts, List.range_succ, zero_parts]
  rw [prefix_split (n := n) (k := n/2+1) (by omega) (by omega),
    prefix_split (n := m) (k := n/2+1+1) (by omega) (by omega), List.range_succ (n := n/2+1),
    List.flatMap_append, List.flatMap_singleton, List.append_assoc, hr, List.cons_append,
    common_append]
  · simp [List.length_flatMap, block]
    rfl
  · intro h
    obtain ⟨z, hz, h⟩ := List.mem_map.mp h
    obtain ⟨hs, hp, -⟩ := (mem_enum le_rfl).1 hz
    have := List.sum_le_card_nsmul z _ fun x hx => (hp x hx).2
    rw [hs, h, smul_eq_mul] at this
    omega

end OMA.A025065

theorem OMA.solution : type_of% @OMA.S_oeis_a025065.main := by
  intro n hn
  refine ⟨2*(n/2)+2, fun m hm => ?_⟩
  exact (OMA.A025065.common_eq_sum hn hm).trans (OMA.A025065.pal_eq_sum n).symm
