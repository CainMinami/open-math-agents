import OMAReductions.R_OeisA232194_conjecture_2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A232194, conjecture (i), second part.
-- Credit: @ihateSAS for the reduction and @walterreade for the intervals.
-- For each n, take two eligible x values farthest from the midpoint.
private def witnesses : List (ℕ × ℕ) :=
  [(277,295), (27,287), (7,295), (1,295), (3,9), (19,301), (1,6), (3,303), (10,299), (1,7),
   (14,299), (11,19), (9,307), (5,15), (4,302), (27,267), (17,305), (29,299), (10,18), (33,299),
   (14,314), (19,307), (2,3), (1,23), (6,19), (9,315), (22,317), (9,277), (6,8), (19,313),
   (1,324), (15,21), (2,325), (9,13), (312,323), (5,325), (9,330), (15,329), (10,13), (7,19),
   (2,6), (319,337), (334,337), (21,341), (332,337), (21,327), (17,326), (5,7), (4,6), (327,339),
   (1,2), (21,25), (3,350), (325,329), (1,348), (5,315), (2,5), (7,49), (9,353), (29,31),
   (4,352), (327,329), (2,7), (31,313), (12,359), (17,25), (10,15), (9,353), (8,358), (93,301),
   (5,6), (41,365), (3,4), (335,365), (4,367), (349,351), (6,369), (13,365), (1,366), (339,371),
   (1,374), (7,19), (15,380), (35,373), (12,382), (9,27), (1,374), (3,13), (3,9), (373,383),
   (372,382), (15,377), (14,373), (1,9), (8,377), (25,367), (7,394), (15,393), (388,394), (21,381),
   (374,387), (17,385), (12,18), (399,401), (13,389), (1,15), (12,14), (7,403), (6,393), (3,399),
   (22,401), (9,21), (5,404), (29,355), (7,406), (57,341), (2,4), (27,415), (14,410), (1,13),
   (10,415), (401,417), (34,418), (3,31), (6,9), (11,421), (4,417), (413,425), (1,421), (19,421),
   (17,422), (1,7), (4,420), (11,429), (8,428), (31,39), (5,434), (19,37), (421,426), (29,41),
   (2,11), (7,15), (428,437), (5,433), (3,438), (5,21), (5,440), (3,439), (6,9), (7,443),
   (19,435), (11,437), (7,19), (1,13), (444,449), (1,5), (4,450), (449,455), (10,451), (13,453),
   (2,447), (5,437), (9,13), (23,459), (14,448), (439,459), (20,21), (5,457), (1,3), (9,461),
   (4,466), (15,31), (465,467), (1,469), (7,463), (39,461), (16,472), (37,429), (29,435), (11,451),
   (6,469), (459,467), (473,475), (3,13), (23,464), (469,475), (9,471), (9,455), (4,13), (19,481),
   (14,474), (17,469), (10,477), (3,21), (2,14), (1,9), (492,494), (13,493), (3,480), (41,483),
   (10,490), (27,457), (9,498), (5,11), (1,3), (9,497), (1,7), (25,499), (6,503), (91,469),
   (1,22), (17,59), (14,22), (3,511), (26,488), (1,499), (504,510), (3,15), (23,505), (1,487),
   (491,516), (497,509), (477,504), (9,15), (4,17), (19,519), (2,519), (35,493), (511,513), (51,497),
   (1,526), (69,459), (3,530), (29,521), (6,528), (39,527), (44,506), (25,499), (5,6), (19,517),
   (15,532), (531,539), (4,7), (13,499), (533,537), (17,529), (10,537), (9,15), (1,10), (93,501),
   (20,537), (1,547), (9,550), (525,549), (2,542), (7,21), (12,551), (5,7), (6,15), (9,537),
   (551,554), (1,21), (48,512), (19,23), (21,544), (35,69), (16,557), (27,45), (3,8), (17,559),
   (7,564), (15,567), (5,562), (33,571), (2,3), (25,571), (12,570), (543,567), (23,568), (9,21),
   (2,11), (1,7), (562,574), (579,581), (14,578), (57,525), (2,5), (37,559), (36,580), (21,581),
   (5,19), (31,549), (20,587), (575,589), (3,12), (15,17), (1,592), (19,577), (9,591), (43,589)]

private abbrev hit (n x : ℕ) : Prop :=
  (n * x + (n - x)).Prime ∧ (n * (n - x) - x).Prime

-- All 1200 candidate primes are above 600 and below 601^2.
-- A common factorial detects every possible small divisor.
private abbrev passes (p : ℕ) : Prop :=
  600 < p ∧ p < 361201 ∧ p.gcd (Nat.factorial 600) = 1

private theorem passes_prime {p : ℕ} (h : passes p) : p.Prime := by
  obtain ⟨lo, hi, hg⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm hs hd
  have hu : p.sqrt < 601 := Nat.sqrt_lt.mpr (by omega)
  have div := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 600))
  rw [hg, Nat.dvd_one] at div
  omega

private abbrev certifies (n x : ℕ) : Prop :=
  passes (n * x + (n - x)) ∧ passes (n * (n - x) - x)

private theorem hit_of_cert {n x : ℕ} (h : certifies n x) : hit n x :=
  ⟨passes_prime h.1, passes_prime h.2⟩

private abbrev valid (n : ℕ) (w : ℕ × ℕ) : Prop :=
  1 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 < n ∧ certifies n w.1 ∧ certifies n w.2

private def block (b : ℕ) : Bool :=
  (List.range 20).all fun j =>
    decide (valid (301 + (20*b+j)) (witnesses.getD (20*b+j) (0,0)))

set_option maxRecDepth 4096 in
private theorem cert0 : block 0 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert1 : block 1 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert2 : block 2 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert3 : block 3 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert4 : block 4 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert5 : block 5 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert6 : block 6 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert7 : block 7 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert8 : block 8 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert9 : block 9 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert10 : block 10 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert11 : block 11 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert12 : block 12 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert13 : block 13 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert14 : block 14 = true := by decide +kernel

private theorem has_pair (n : ℕ) (lo : 300 < n) (hi : n ≤ 600) :
    ∃ w, valid n w := by
  have cert : ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ).all block = true := by
    simp only [List.all_cons, cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13, cert14,
      Bool.true_and, List.all_nil]
  rw [← show List.range 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] by decide] at cert
  let i := n - 301
  have hi' : i < 300 := by dsimp [i]; omega
  have row := List.all_eq_true.1 cert (i / 20) (List.mem_range.2 (by omega))
  unfold block at row
  have h := of_decide_eq_true (List.all_eq_true.1 row (i % 20) (List.mem_range.2 (by omega)))
  rw [Nat.div_add_mod i 20, show 301 + i = n by dsimp [i]; omega] at h
  exact ⟨_, h⟩

theorem OMA.solution : OMA.R_OeisA232194_conjecture_2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h
  obtain ⟨⟨u,v⟩, hw⟩ := has_pair n lo hi
  obtain ⟨hu, huv, hv, pu, pv⟩ := hw
  change 1 ≤ u at hu
  change u < v at huv
  change v < n at hv
  have hpu : hit n u := hit_of_cert pu
  have hpv : hit n v := hit_of_cert pv
  have sub : ({u,v} : Finset ℕ) ⊆ Finset.Ico 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact Finset.mem_Ico.mpr (by omega)
  have two : 2 ≤ OeisA232194.a n := by
    change 2 ≤ ∑ x ∈ Finset.Ico 1 n, if hit n x then (1 : ℕ) else 0
    calc
      2 = ∑ x ∈ ({u,v} : Finset ℕ), if hit n x then (1 : ℕ) else 0 := by
        rw [Finset.sum_insert (Finset.notMem_singleton.mpr huv.ne), Finset.sum_singleton,
          if_pos hpu, if_pos hpv]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)
  omega
