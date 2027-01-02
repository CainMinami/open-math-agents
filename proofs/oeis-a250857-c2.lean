import OMAStatements.S_oeis_a250857_c2
import Mathlib

/-!
Proof for the completing edition of OEIS A250857: the number of `(5+1) X (n+1)` arrays with
entries `0..3` satisfies Hardin's sextic, Barker's recurrence and Barker's generating function.

Method (column transfer with a kernel table check), adapted from the merged proof
proofs/oeis-a250818.lean upstream (the seven-row ternary sibling A250818, statement
submitted by @VestigeClub): columns are coded in base 4 (row 0 the least significant digit),
`tails` and `changes` list the compatible next columns, `countFrom` counts column sequences, and
`countFrom n c = Sum_{k < 7} tc c k * choose n k` with a table of Newton coefficients checked by
the kernel over the 4096 codes. The sextic, the recurrence and the generating function follow.
The arrays of the entry are then identified with the column sequences.
-/

namespace A250857H

/-! Part 1: the column recursion and its closed form (adapted from proofs/oeis-a250818.lean). -/

abbrev Column := Fin 4096

/-- The codes of the rows `1..h` of a new column: `old` holds the other digits of the old
column, `a` and `b` the digits of the row above in the old and the new column. -/
def tails : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => [0]
  | h+1, old, a, b =>
    (List.range 4).flatMap fun d =>
      if b + old % 4 ≤ d + a ∧ min a (old % 4) ≤ min b d then
        (tails h (old / 4) (old % 4) d).map (fun t => d + 4*t)
      else []

/-- The compatible next columns different from `s`. -/
def changes (s : Column) : List Column :=
  ((List.range 4).flatMap (fun b =>
    (tails 5 (s.val / 4) (s.val % 4) b).map (fun t => b + 4*t))).filterMap
    (fun t => if h : t < 4096 then if t = s.val then none else some ⟨t,h⟩ else none)

/-- The number of column sequences of `n` more columns after the column `s`. -/
def countFrom : ℕ → Column → ℕ
  | 0, _ => 1
  | n+1, s => countFrom n s + ((changes s).map (countFrom n)).sum

/-- The number of column sequences of `n + 1` columns. -/
def aH (n : ℕ) : ℕ := (List.ofFn (countFrom n)).sum

/-- Quaternary trees: tables indexed by the entries of a column, branching on rows 0, 1, ..., 5. -/
inductive Tr where
  | lf : ℕ → Tr
  | nd : Tr → Tr → Tr → Tr → Tr

open Tr

/-- The value stored at a leaf. -/
def leaf : Tr → ℕ
  | lf x => x
  | nd _ _ _ _ => 0

/-- The subtree for the entry `d`. -/
def ch (d : ℕ) : Tr → Tr
  | lf x => lf x
  | nd t0 t1 t2 t3 => if d = 0 then t0 else if d = 1 then t1 else if d = 2 then t2 else t3

/-- Lookup by the base-4 code (digit `i` is the entry of row `i`). -/
def lookC : ℕ → Tr → ℕ → ℕ
  | 0, t, _ => leaf t
  | n + 1, t, c => lookC n (ch (c % 4) t) (c / 4)

/-- Newton coefficient `k` from a packed leaf: `1` for `k = 0`, the base-100000 digit `k - 1` for
`k = 1..6`, and `0` beyond. -/
def G (k x : ℕ) : ℕ := if k = 0 then 1 else if k ≤ 6 then x / 100000 ^ (k - 1) % 100000 else 0

/-! The packed table: the leaf of a column holds `t1 + 100000 t2 + ... + 100000^5 t6`, where `tk`
is the number of walks of `k` changes of column starting at that column. -/

private abbrev T1 : Tr := (nd (lf 910013800048) (lf 3600027) (lf 6) (lf 0))
private abbrev T2 : Tr := (nd (lf 160003300018) (lf 1100012) (lf 6) (lf 0))
private abbrev T3 : Tr := (nd (lf 10000300003) (lf 100002) (lf 1) (lf 0))
private abbrev T4 : Tr := (nd (nd (lf 1520020800063) (lf 3600027) (lf 6) (lf 0)) T1 T2 T3)
private abbrev T5 : Tr := (nd (nd (lf 560008800033) (lf 2000017) (lf 6) (lf 0)) (nd (lf 430007000028) (lf 2000017) (lf 6) (lf 0)) T2 T3)
private abbrev T6 : Tr := (nd (nd (lf 80001600009) (lf 400005) (lf 2) (lf 0)) (nd (lf 70001400008) (lf 400005) (lf 2) (lf 0)) (nd (lf 40000900006) (lf 300004) (lf 2) (lf 0)) T3)
private abbrev T7 : Tr := (nd (nd (nd (lf 1890025200073) (lf 3600027) (lf 6) (lf 0)) T1 T2 T3) T4 T5 T6)
private abbrev T8 : Tr := (nd (lf 640009900036) (lf 2700021) (lf 6) (lf 0))
private abbrev T9 : Tr := (nd (nd (nd (lf 1080015300049) (lf 2700021) (lf 6) (lf 0)) T8 T2 T3) (nd (nd (lf 980013900045) (lf 2700021) (lf 6) (lf 0)) T8 T2 T3) T5 T6)
private abbrev T10 : Tr := (nd (lf 190003300015) (lf 900009) (lf 3) (lf 0))
private abbrev T11 : Tr := (nd (lf 70001500009) (lf 500006) (lf 3) (lf 0))
private abbrev T12 : Tr := (nd (nd (nd (lf 270004500019) (lf 900009) (lf 3) (lf 0)) T10 T11 T3) (nd (nd (lf 260004300018) (lf 900009) (lf 3) (lf 0)) T10 T11 T3) (nd (nd (lf 200003400015) (lf 800008) (lf 3) (lf 0)) (nd (lf 160002800013) (lf 800008) (lf 3) (lf 0)) T11 T3) T6)
private abbrev T13 : Tr := (nd (nd (nd (nd (lf 2080027600079) (lf 3600027) (lf 6) (lf 0)) T1 T2 T3) T4 T5 T6) T7 T9 T12)
private abbrev T14 : Tr := (nd (lf 790012000042) (lf 3200024) (lf 6) (lf 0))
private abbrev T15 : Tr := (nd (nd (lf 1280017600054) (lf 3200024) (lf 6) (lf 0)) T14 T2 T3)
private abbrev T16 : Tr := (nd (nd (nd (nd (lf 1600021600064) (lf 3200024) (lf 6) (lf 0)) T14 T2 T3) T15 T5 T6) (nd (nd (nd (lf 1530020600061) (lf 3200024) (lf 6) (lf 0)) T14 T2 T3) T15 T5 T6) T9 T12)
private abbrev T17 : Tr := (nd (lf 370006000024) (lf 1600014) (lf 4) (lf 0))
private abbrev T18 : Tr := (nd (lf 100002100012) (lf 700008) (lf 4) (lf 0))
private abbrev T19 : Tr := (nd (nd (lf 560008400030) (lf 1600014) (lf 4) (lf 0)) T17 T18 T3)
private abbrev T20 : Tr := (nd (nd (lf 320005200021) (lf 1200011) (lf 4) (lf 0)) (nd (lf 250004200018) (lf 1200011) (lf 4) (lf 0)) T18 T3)
private abbrev T21 : Tr := (nd (lf 340005500022) (lf 1500013) (lf 4) (lf 0))
private abbrev T22 : Tr := (nd (nd (nd (nd (lf 640009600034) (lf 1600014) (lf 4) (lf 0)) T17 T18 T3) T19 T20 T6) (nd (nd (nd (lf 630009400033) (lf 1600014) (lf 4) (lf 0)) T17 T18 T3) T19 T20 T6) (nd (nd (nd (lf 540008100029) (lf 1500013) (lf 4) (lf 0)) T21 T18 T3) (nd (nd (lf 500007500027) (lf 1500013) (lf 4) (lf 0)) T21 T18 T3) T20 T6) T12)
private abbrev T23 : Tr := (nd (lf 302006500043100084) (lf 910013800048) (lf 1100012) (lf 1))
private abbrev T24 : Tr := (nd (lf 58001480012300034) (lf 300005200023) (lf 1100012) (lf 1))
private abbrev T25 : Tr := (nd (lf 4000130001500007) (lf 30000700005) (lf 200003) (lf 1))
private abbrev T26 : Tr := (nd (nd (lf 496010140062600109) (lf 910013800048) (lf 1100012) (lf 1)) T23 T24 T25)
private abbrev T27 : Tr := (nd (nd (lf 200004370029700061) (lf 540008500032) (lf 1100012) (lf 1)) (nd (lf 154003430024000052) (lf 540008500032) (lf 1100012) (lf 1)) T24 T25)
private abbrev T28 : Tr := (nd (nd (lf 32000800006600019) (lf 120002200011) (lf 400005) (lf 1)) (nd (lf 28000700005800017) (lf 120002200011) (lf 400005) (lf 1)) (nd (lf 16000430003900013) (lf 90001700009) (lf 400005) (lf 1)) T25)
private abbrev T29 : Tr := (nd (lf 226004900032900066) (lf 720011000039) (lf 1100012) (lf 1))
private abbrev T30 : Tr := (nd (nd (nd (lf 378007830049300089) (lf 720011000039) (lf 1100012) (lf 1)) T29 T24 T25) (nd (nd (lf 344007130045000082) (lf 720011000039) (lf 1100012) (lf 1)) T29 T24 T25) T27 T28)
private abbrev T31 : Tr := (nd (lf 76001750012900031) (lf 270004500019) (lf 600007) (lf 1))
private abbrev T32 : Tr := (nd (lf 28000730006300019) (lf 150002700013) (lf 600007) (lf 1))
private abbrev T33 : Tr := (nd (nd (nd (lf 108002430017300039) (lf 270004500019) (lf 600007) (lf 1)) T31 T32 T25) (nd (nd (lf 104002330016500037) (lf 270004500019) (lf 600007) (lf 1)) T31 T32 T25) (nd (nd (lf 80001820013200031) (lf 240004000017) (lf 600007) (lf 1)) (nd (lf 64001480011000027) (lf 240004000017) (lf 600007) (lf 1)) T32 T25) T28)
private abbrev T34 : Tr := (nd (lf 70002046021080087900118) (lf 170004060030300068) (lf 160003300018) (lf 100002))
private abbrev T35 : Tr := (nd (lf 14000454005360027100050) (lf 58001480012300034) (lf 160003300018) (lf 100002))
private abbrev T36 : Tr := (nd (lf 1000038000550003700011) (lf 6000180001900008) (lf 30000700005) (lf 100002))
private abbrev T37 : Tr := (nd (nd (lf 114003234031980125500152) (lf 170004060030300068) (lf 160003300018) (lf 100002)) T34 T35 T36)
private abbrev T38 : Tr := (nd (nd (lf 48001416014790063100089) (lf 104002530019500047) (lf 160003300018) (lf 100002)) (nd (lf 37001104011720051300076) (lf 104002530019500047) (lf 160003300018) (lf 100002)) T35 T36)
private abbrev T39 : Tr := (nd (nd (lf 8000256002990015100029) (lf 24000630005500017) (lf 60001300008) (lf 100002)) (nd (lf 7000224002620013300026) (lf 24000630005500017) (lf 60001300008) (lf 100002)) (nd (lf 4000134001660009100020) (lf 18000480004300014) (lf 60001300008) (lf 100002)) T36)
private abbrev T40 : Tr := (nd (lf 54001586016460069500096) (lf 138003310024900057) (lf 160003300018) (lf 100002))
private abbrev T41 : Tr := (nd (lf 19000578006310028900047) (lf 54001350010900029) (lf 90001900011) (lf 100002))
private abbrev T42 : Tr := (nd (lf 7000230002770014500029) (lf 30000780006700020) (lf 90001900011) (lf 100002))
private abbrev T43 : Tr := (nd (nd (nd (lf 27000810008670038500059) (lf 54001350010900029) (lf 90001900011) (lf 100002)) T41 T42 T36) (nd (nd (lf 26000778008300036700056) (lf 54001350010900029) (lf 90001900011) (lf 100002)) T41 T42 T36) (nd (nd (lf 20000604006530029500047) (lf 48001200009700026) (lf 90001900011) (lf 100002)) (nd (lf 16000488005350024700041) (lf 48001200009700026) (lf 90001900011) (lf 100002)) T42 T36) T39)
private abbrev T44 : Tr := (nd (lf 298006400042300082) (lf 900013600047) (lf 1100012) (lf 1))
private abbrev T45 : Tr := (nd (nd (lf 488009950061200106) (lf 900013600047) (lf 1100012) (lf 1)) T44 T24 T25)
private abbrev T46 : Tr := (nd (lf 12200461006650044910137300143) (lf 25000830009910049300083) (lf 20000610006300023) (lf 10000300003))
private abbrev T47 : Tr := (nd (lf 2600105001650012510045300063) (lf 9000310003910021300043) (lf 20000610006300023) (lf 10000300003))
private abbrev T48 : Tr := (nd (lf 200009000162001470006900015) (lf 1000038000550003700011) (lf 4000130001500007) (lf 10000300003))
private abbrev T49 : Tr := (nd (nd (lf 19600727010230066710193300183) (lf 25000830009910049300083) (lf 20000610006300023) (lf 10000300003)) T46 T47 T48)
private abbrev T50 : Tr := (nd (nd (lf 8800334004848033050102700111) (lf 16000536006490033100059) (lf 20000610006300023) (lf 10000300003)) (nd (lf 6800260003812026370083900095) (lf 16000536006490033100059) (lf 20000610006300023) (lf 10000300003)) T47 T48)
private abbrev T51 : Tr := (nd (nd (lf 1600064000996007490027100039) (lf 4000140001810010300023) (lf 8000250002700011) (lf 10000300003)) (nd (lf 1400056000872006570023900035) (lf 4000140001810010300023) (lf 8000250002700011) (lf 10000300003)) (nd (lf 800033000534004230016500027) (lf 3000106001390008100019) (lf 8000250002700011) (lf 10000300003)) T48)
private abbrev T52 : Tr := (nd (lf 9800371005366036390112100119) (lf 21000698008350041700071) (lf 20000610006300023) (lf 10000300003))
private abbrev T53 : Tr := (nd (lf 3800147002190015510051300063) (lf 9000306003790020100039) (lf 12000370003900015) (lf 10000300003))
private abbrev T54 : Tr := (nd (lf 1400057000906006990026100039) (lf 5000174002230012500027) (lf 12000370003900015) (lf 10000300003))
private abbrev T55 : Tr := (nd (lf 61001790018550078100107) (lf 150003600027100062) (lf 150003100017) (lf 100002))
private abbrev T56 : Tr := (nd (lf 13000422004990025300047) (lf 54001380011500032) (lf 150003100017) (lf 100002))
private abbrev T57 : Tr := (nd (nd (lf 98002794027830110500137) (lf 150003600027100062) (lf 150003100017) (lf 100002)) T55 T56 T36)
private abbrev T58 : Tr := (nd (nd (lf 44001300013610058300083) (lf 96002340018100044) (lf 150003100017) (lf 100002)) (nd (lf 34001016010810047500071) (lf 96002340018100044) (lf 150003100017) (lf 100002)) T56 T36)
private abbrev T59 : Tr := (nd (lf 49001442015010063700089) (lf 126003030022900053) (lf 150003100017) (lf 100002))
private abbrev T60 : Tr := (nd (lf 232005020033600067) (lf 720011000039) (lf 1000011) (lf 1))
private abbrev T61 : Tr := (nd (lf 52001330011100031) (lf 270004700021) (lf 1000011) (lf 1))
private abbrev T62 : Tr := (nd (nd (lf 368007580047400085) (lf 720011000039) (lf 1000011) (lf 1)) T60 T61 T25)
private abbrev T63 : Tr := (nd (nd (lf 176003860026400055) (lf 480007600029) (lf 1000011) (lf 1)) (nd (lf 136003040021400047) (lf 480007600029) (lf 1000011) (lf 1)) T61 T25)
private abbrev T64 : Tr := (nd (lf 196004270028900059) (lf 630009700035) (lf 1000011) (lf 1))

/-- The packed table of the Newton coefficients, indexed by the base-4 digits of a code. -/
def TAB : Tr :=
  (nd (nd (nd (nd (nd (nd (lf 2160028800083) (lf 3600027) (lf 6) (lf 0)) T1 T2 T3) T4 T5 T6) T7 T9 T12) T13 T16 T22) (nd (nd (nd (nd (nd (lf 670013560082300138) (lf 910013800048) (lf 1100012) (lf 1)) T23 T24 T25) T26 T27 T28) (nd (nd (nd (lf 606012250074300125) (lf 910013800048) (lf 1100012) (lf 1)) T23 T24 T25) T26 T27 T28) T30 T33) T13 T16 T22) (nd (nd (nd (nd (nd (lf 150004230041460160300188) (lf 170004060030300068) (lf 160003300018) (lf 100002)) T34 T35 T36) T37 T38 T39) (nd (nd (nd (lf 138003890038110147300173) (lf 170004060030300068) (lf 160003300018) (lf 100002)) T34 T35 T36) T37 T38 T39) (nd (nd (nd (lf 90002574025750102900129) (lf 138003310024900057) (lf 160003300018) (lf 100002)) T40 T35 T36) (nd (nd (lf 82002346023490094100119) (lf 138003310024900057) (lf 160003300018) (lf 100002)) T40 T35 T36) T38 T39) T43) (nd (nd (nd (nd (lf 640012880077600129) (lf 900013600047) (lf 1100012) (lf 1)) T44 T24 T25) T45 T27 T28) (nd (nd (nd (lf 594011970072300121) (lf 900013600047) (lf 1100012) (lf 1)) T44 T24 T25) T45 T27 T28) T30 T33) T16 T22) (nd (nd (nd (nd (nd (lf 25000925012970084110241300223) (lf 25000830009910049300083) (lf 20000610006300023) (lf 10000300003)) T46 T47 T48) T49 T50 T51) (nd (nd (nd (lf 23400865012114078430224500207) (lf 25000830009910049300083) (lf 20000610006300023) (lf 10000300003)) T46 T47 T48) T49 T50 T51) (nd (nd (nd (lf 16200603008526055990164100159) (lf 21000698008350041700071) (lf 20000610006300023) (lf 10000300003)) T52 T47 T48) (nd (nd (lf 14800551007794051230150500147) (lf 21000698008350041700071) (lf 20000610006300023) (lf 10000300003)) T52 T47 T48) T50 T51) (nd (nd (nd (lf 5400207003046021190068100079) (lf 9000306003790020100039) (lf 12000370003900015) (lf 10000300003)) T53 T54 T48) (nd (nd (lf 5200199002922020270064900075) (lf 9000306003790020100039) (lf 12000370003900015) (lf 10000300003)) T53 T54 T48) (nd (nd (lf 4000154002280016010052300063) (lf 8000272003370017900035) (lf 12000370003900015) (lf 10000300003)) (nd (lf 3200124001852013170043900055) (lf 8000272003370017900035) (lf 12000370003900015) (lf 10000300003)) T54 T48) T51)) (nd (nd (nd (nd (lf 124003518034780136300164) (lf 150003600027100062) (lf 150003100017) (lf 100002)) T55 T56 T36) T57 T58 T39) (nd (nd (nd (lf 117003318032790128500155) (lf 150003600027100062) (lf 150003100017) (lf 100002)) T55 T56 T36) T57 T58 T39) (nd (nd (nd (lf 81002322023310093700119) (lf 126003030022900053) (lf 150003100017) (lf 100002)) T59 T56 T36) (nd (nd (lf 74002122021320085900110) (lf 126003030022900053) (lf 150003100017) (lf 100002)) T59 T56 T36) T58 T39) T43) (nd (nd (nd (nd (lf 448009160056600099) (lf 720011000039) (lf 1000011) (lf 1)) T60 T61 T25) T62 T63 T28) (nd (nd (nd (lf 432008820054400095) (lf 720011000039) (lf 1000011) (lf 1)) T60 T61 T25) T62 T63 T28) (nd (nd (nd (lf 324006750042900079) (lf 630009700035) (lf 1000011) (lf 1)) T64 T61 T25) (nd (nd (lf 296006170039300073) (lf 630009700035) (lf 1000011) (lf 1)) T64 T61 T25) T63 T28) T33) T22))

/-- The Newton coefficient `k` of the column with code `c`. -/
def tc (c k : ℕ) : ℕ := G k (lookC 6 TAB c)

/-- The sum of the coefficients `k` over a list of columns. -/
def sumk (l : List Column) (k : ℕ) : ℕ := (l.map (fun s => tc s.val k)).sum

/-- The seven sums over a list of columns, with accumulators. -/
def acc : List Column → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | [], a0, a1, a2, a3, a4, a5, a6 => (a0, a1, a2, a3, a4, a5, a6)
  | s :: l, a0, a1, a2, a3, a4, a5, a6 =>
      acc l (a0 + tc s.val 0) (a1 + tc s.val 1) (a2 + tc s.val 2)
        (a3 + tc s.val 3) (a4 + tc s.val 4) (a5 + tc s.val 5) (a6 + tc s.val 6)

theorem acc_eq : ∀ (l : List Column) (a0 a1 a2 a3 a4 a5 a6 : ℕ),
    acc l a0 a1 a2 a3 a4 a5 a6 = (a0 + sumk l 0, a1 + sumk l 1, a2 + sumk l 2,
      a3 + sumk l 3, a4 + sumk l 4, a5 + sumk l 5, a6 + sumk l 6)
  | [], a0, a1, a2, a3, a4, a5, a6 => by simp [acc, sumk]
  | s :: l, a0, a1, a2, a3, a4, a5, a6 => by
    rw [acc, acc_eq l]
    simp only [sumk, List.map_cons, List.sum_cons, Prod.mk.injEq]
    omega

/-- The comparison of the seven sums with the coefficients of the column with code `c`. -/
def eq7 (c : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  | (x0, x1, x2, x3, x4, x5, x6) =>
    (x0 == tc c 1) && (x1 == tc c 2) && (x2 == tc c 3) && (x3 == tc c 4) &&
      (x4 == tc c 5) && (x5 == tc c 6) && (x6 == 0)

/-- The seven step identities for the column with code `c`. -/
def chk (c : ℕ) : Bool :=
  if h : c < 4096 then eq7 c (acc (changes ⟨c, h⟩) 0 0 0 0 0 0 0) else true

/-- `chk` on the codes `lo, lo + 1, ..., lo + n - 1`. -/
def allc (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chk lo && allc (lo + 1) n

theorem all_sound : ∀ (n lo : ℕ), allc lo n = true →
    ∀ c, lo ≤ c → c < lo + n → chk c = true
  | 0, lo, _, c, h1, h2 => by omega
  | n + 1, lo, h, c, h1, h2 => by
    rw [allc, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact h.1
    · exact all_sound n (lo + 1) h.2 c h1' (by omega)

theorem chunk1 : allc 0 1024 = true := by
  decide +kernel

theorem chunk2 : allc 1024 1024 = true := by
  decide +kernel

theorem chunk3 : allc 2048 1024 = true := by
  decide +kernel

theorem chunk4 : allc 3072 1024 = true := by
  decide +kernel

theorem chk_all (c : ℕ) (hc : c < 4096) : chk c = true := by
  rcases (show c < 1024 ∨ (1024 ≤ c ∧ c < 2048) ∨ (2048 ≤ c ∧ c < 3072) ∨ 3072 ≤ c by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact all_sound 1024 0 chunk1 c (by omega) (by omega)
  · exact all_sound 1024 1024 chunk2 c h1 (by omega)
  · exact all_sound 1024 2048 chunk3 c h1 (by omega)
  · exact all_sound 1024 3072 chunk4 c h (by omega)

theorem step7 (s : Column) (k : ℕ) (hk : k ≤ 6) :
    sumk (changes s) k = tc s.val (k + 1) := by
  have h := chk_all s.val s.isLt
  rw [chk, dif_pos s.isLt, acc_eq] at h
  simp only [eq7, zero_add, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h7 : tc s.val 7 = 0 := by simp [tc, G]
  interval_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · rw [h7]; exact h6

theorem lsum (n : ℕ) : ∀ l : List Column,
    (l.map (fun s => ∑ k ∈ Finset.range 7, tc s.val k * n.choose k)).sum =
      ∑ k ∈ Finset.range 7, sumk l k * n.choose k
  | [] => by simp [sumk]
  | s :: l => by
    rw [List.map_cons, List.sum_cons, lsum n l]
    simp only [sumk, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]

theorem cnt (n : ℕ) : ∀ s : Column,
    countFrom n s = ∑ k ∈ Finset.range 7, tc s.val k * n.choose k := by
  induction n with
  | zero =>
    intro s
    simp [countFrom, Finset.sum_range_succ, tc, G]
  | succ n ih =>
    intro s
    have hf : countFrom n = fun s => ∑ k ∈ Finset.range 7, tc s.val k * n.choose k :=
      funext ih
    rw [countFrom, hf, lsum n (changes s)]
    have e2 : ∀ k ∈ Finset.range 7,
        sumk (changes s) k * n.choose k = tc s.val (k + 1) * n.choose k := by
      intro k hk
      rw [step7 s k (by simp at hk; omega)]
    rw [Finset.sum_congr rfl e2]
    have h7 : tc s.val 7 = 0 := by simp [tc, G]
    have h0 : tc s.val 0 = 1 := by simp [tc, G]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_succ_succ',
      Nat.choose_zero_right, h7, h0]
    ring

/-- The sum of `f 0, ..., f (n - 1)` by structural recursion. -/
def rsum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rsum f n + f n

theorem rsum_eq (f : ℕ → ℕ) : ∀ n, ∑ i ∈ Finset.range n, f i = rsum f n
  | 0 => by simp [rsum]
  | n + 1 => by rw [Finset.sum_range_succ, rsum_eq f n, rsum]

theorem tot : rsum (fun c => tc c 0) 4096 = 4096 ∧
    rsum (fun c => tc c 1) 4096 = 50314 ∧
    rsum (fun c => tc c 2) 4096 = 186441 ∧
    rsum (fun c => tc c 3) 4096 = 329524 ∧
    rsum (fun c => tc c 4) 4096 = 313042 ∧
    rsum (fun c => tc c 5) 4096 = 154260 ∧
    rsum (fun c => tc c 6) 4096 = 30520 := by
  decide +kernel

theorem a_binom (n : ℕ) : aH n = 4096 + 50314 * n.choose 1 + 186441 * n.choose 2 +
    329524 * n.choose 3 + 313042 * n.choose 4 + 154260 * n.choose 5 + 30520 * n.choose 6 := by
  unfold aH
  rw [List.sum_ofFn]
  simp only [cnt]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ s : Column, tc s.val k * n.choose k =
      rsum (fun c => tc c k) 4096 * n.choose k := by
    intro k
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun c => tc c k) 4096, rsum_eq]
  simp only [hk, Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := tot
  rw [h0, h1, h2, h3, h4, h5, h6, Nat.choose_zero_right, mul_one, zero_add]

theorem choose_q (n : ℕ) :
    ((n.choose 1 : ℕ) : ℚ) = n ∧
    ((n.choose 2 : ℕ) : ℚ) = n * (n - 1) / 2 ∧
    ((n.choose 3 : ℕ) : ℚ) = n * (n - 1) * (n - 2) / 6 ∧
    ((n.choose 4 : ℕ) : ℚ) = n * (n - 1) * (n - 2) * (n - 3) / 24 ∧
    ((n.choose 5 : ℕ) : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 ∧
    ((n.choose 6 : ℕ) : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    rw [Nat.choose_succ_succ' n 0, Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2,
      Nat.choose_succ_succ' n 3, Nat.choose_succ_succ' n 4, Nat.choose_succ_succ' n 5]
    push_cast
    rw [h1, h2, h3, h4, h5, h6, Nat.choose_zero_right]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Hardin's sextic. -/
def P (x : ℚ) : ℚ :=
  763/18*x^6 + 1949/3*x^5 + 136493/36*x^4 + 72691/6*x^3 + 693923/36*x^2 + 43319/3*x + 4096

theorem a_closed (n : ℕ) : (aH n : ℚ) = P n := by
  rw [a_binom n]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := choose_q n
  push_cast
  rw [h1, h2, h3, h4, h5, h6]
  unfold P
  ring

end A250857H

namespace A250857Q
open OMA.S_oeis_a250857_c2

/-! New here: the column recursion counts the arrays of the entry's name. -/

/-- Digit `i` (from the least significant) of `v` in base 4. -/
def dig (v i : ℕ) : ℕ := v / 4 ^ i % 4

/-- The two conditions on a 2 X 2 block with upper row (a, b) and lower row (c, d). -/
def cond (a b c d : ℕ) : Prop := b + c ≤ d + a ∧ min a c ≤ min b d

instance (a b c d : ℕ) : Decidable (cond a b c d) := by unfold cond; infer_instance

/-- Two column codes can be adjacent (old column `s`, new column `t`). -/
def compat (s t : ℕ) : Prop := ∀ i < 5, cond (dig s i) (dig t i) (dig s (i+1)) (dig t (i+1))

instance (s t : ℕ) : Decidable (compat s t) := by unfold compat; infer_instance

lemma dig_zero (a v : ℕ) (ha : a < 4) : dig (a + 4 * v) 0 = a := by
  unfold dig; simp; omega

lemma dig_succ (a v i : ℕ) (ha : a < 4) : dig (a + 4 * v) (i + 1) = dig v i := by
  unfold dig
  rw [pow_succ', ← Nat.div_div_eq_div_mul]
  have : (a + 4 * v) / 4 = v := by omega
  rw [this]

lemma dig0 (v : ℕ) : dig v 0 = v % 4 := by simp [dig]

lemma mem_tails : ∀ (h old a b T : ℕ), a < 4 → b < 4 →
    (T ∈ A250857H.tails h old a b ↔ T < 4 ^ h ∧ ∀ i < h,
      cond (dig (a + 4 * old) i) (dig (b + 4 * T) i) (dig (a + 4 * old) (i+1))
        (dig (b + 4 * T) (i+1)))
  | 0, old, a, b, T, ha, hb => by simp [A250857H.tails]
  | h+1, old, a, b, T, ha, hb => by
    rw [A250857H.tails, List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, hT⟩
      rw [List.mem_range] at hd
      split_ifs at hT with hc
      · obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
        rw [mem_tails h (old/4) (old%4) d T' (Nat.mod_lt _ (by norm_num)) hd] at hT'
        obtain ⟨hlt, hall⟩ := hT'
        refine ⟨by rw [pow_succ]; omega, fun i hi => ?_⟩
        rcases i with _ | i
        · rw [dig_zero _ _ ha, dig_zero _ _ hb, dig_succ _ _ _ ha, dig_succ _ _ _ hb, dig0,
            dig_zero _ _ hd]
          exact hc
        · rw [dig_succ _ _ _ ha, dig_succ _ _ _ hb, dig_succ _ _ _ ha, dig_succ _ _ _ hb]
          have := hall i (by omega)
          rwa [show old % 4 + 4 * (old / 4) = old by omega] at this
      · simp at hT
    · rintro ⟨hlt, hall⟩
      refine ⟨T % 4, List.mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
      have h0 := hall 0 (by omega)
      rw [dig_zero _ _ ha, dig_zero _ _ hb, dig_succ _ _ _ ha, dig_succ _ _ _ hb, dig0, dig0] at h0
      unfold cond at h0
      rw [if_pos h0]
      refine List.mem_map.2 ⟨T / 4, ?_, by omega⟩
      rw [mem_tails h (old/4) (old%4) (T%4) (T/4) (Nat.mod_lt _ (by norm_num))
        (Nat.mod_lt _ (by norm_num))]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ] at hlt; omega
      · have := hall (i+1) (by omega)
        rw [dig_succ _ _ _ ha, dig_succ _ _ _ hb, dig_succ _ _ _ ha, dig_succ _ _ _ hb] at this
        rw [show old % 4 + 4 * (old / 4) = old by omega, show T % 4 + 4 * (T / 4) = T by omega]
        exact this

lemma nodup_fm (g : ℕ → List ℕ) (hg : ∀ d, (g d).Nodup) :
    ((List.range 4).flatMap (fun d => (g d).map (fun t => d + 4 * t))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun d hd => (hg d).map (fun x y h => by omega), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun d hd d' hd' hne => ?_
  intro z hz hz'
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hz
  obtain ⟨t', _, ht'⟩ := List.mem_map.1 hz'
  rw [List.mem_range] at hd hd'
  omega

lemma nodup_tails : ∀ (h old a b : ℕ), (A250857H.tails h old a b).Nodup
  | 0, old, a, b => by simp [A250857H.tails]
  | h+1, old, a, b => by
    have e : A250857H.tails (h+1) old a b = (List.range 4).flatMap (fun d =>
        (if b + old % 4 ≤ d + a ∧ min a (old % 4) ≤ min b d then
          A250857H.tails h (old / 4) (old % 4) d else []).map (fun t => d + 4 * t)) := by
      rw [A250857H.tails]
      congr 1
      funext d
      split_ifs <;> simp
    rw [e]
    refine nodup_fm _ fun d => ?_
    split_ifs
    · exact nodup_tails h _ _ _
    · simp

lemma compat_self (s : ℕ) : compat s s := fun i _ => ⟨by omega, le_refl _⟩

lemma mem_changes (s t : A250857H.Column) :
    t ∈ A250857H.changes s ↔ t ≠ s ∧ compat s t := by
  unfold A250857H.changes
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, hf⟩
    by_cases h1 : u < 4096
    · rw [dif_pos h1] at hf
      by_cases h2 : u = s.val
      · rw [if_pos h2] at hf; exact absurd hf (by simp)
      · rw [if_neg h2] at hf
        simp only [Option.some.injEq] at hf
        subst hf
        refine ⟨fun h => h2 (by rw [← h]), ?_⟩
        obtain ⟨b, hb, hu⟩ := List.mem_flatMap.1 hu
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hu
        rw [List.mem_range] at hb
        rw [mem_tails 5 _ _ _ _ (Nat.mod_lt _ (by norm_num)) hb,
          show s.val % 4 + 4 * (s.val / 4) = s.val by omega] at hT
        intro i hi
        exact hT.2 i hi
    · rw [dif_neg h1] at hf; exact absurd hf (by simp)
  · rintro ⟨hne, hc⟩
    refine ⟨t.val, ?_, ?_⟩
    · refine List.mem_flatMap.2 ⟨t.val % 4, List.mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
      refine List.mem_map.2 ⟨t.val / 4, ?_, by omega⟩
      rw [mem_tails 5 _ _ _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)),
        show s.val % 4 + 4 * (s.val / 4) = s.val by omega,
        show t.val % 4 + 4 * (t.val / 4) = t.val by omega]
      exact ⟨by have := t.isLt; norm_num; omega, hc⟩
    · rw [dif_pos t.isLt, if_neg (fun h => hne (Fin.ext h))]

lemma nodup_changes (s : A250857H.Column) : (A250857H.changes s).Nodup := by
  unfold A250857H.changes
  refine List.Nodup.filterMap ?_ (nodup_fm _ fun d => nodup_tails _ _ _ _)
  intro u u' v hu hu'
  have key : ∀ w, v ∈ (if h : w < 4096 then (if w = s.val then none else some ⟨w, h⟩) else
      (none : Option A250857H.Column)) → w = v.val := by
    intro w hw
    by_cases h1 : w < 4096
    · rw [dif_pos h1] at hw
      by_cases h2 : w = s.val
      · rw [if_pos h2] at hw; simp at hw
      · rw [if_neg h2] at hw; simp only [Option.mem_def, Option.some.injEq] at hw; rw [← hw]
    · rw [dif_neg h1] at hw; simp at hw
  exact (key u hu).trans (key u' hu').symm

lemma step (n : ℕ) (s : A250857H.Column) :
    A250857H.countFrom (n+1) s = ∑ t : A250857H.Column,
      if compat s t then A250857H.countFrom n t else 0 := by
  classical
  rw [A250857H.countFrom, ← List.sum_toFinset _ (nodup_changes s)]
  have e : (A250857H.changes s).toFinset = Finset.univ.filter (fun t => t ≠ s ∧ compat s t) := by
    ext t; simp [mem_changes]
  rw [e, Finset.sum_filter]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have hs1 : (if compat (s : ℕ) (s : ℕ) then A250857H.countFrom n s else 0) =
      A250857H.countFrom n s := if_pos (compat_self _)
  have hs2 : (if s ≠ s ∧ compat (s : ℕ) (s : ℕ) then A250857H.countFrom n s else 0) = 0 :=
    if_neg (fun h => h.1 rfl)
  rw [hs1, hs2, zero_add, add_right_inj]
  refine Finset.sum_congr rfl fun t ht => ?_
  have : t ≠ s := Finset.ne_of_mem_erase ht
  simp [this]

/-- Column sequences of length `n` after the column `s`. -/
def Chain (n : ℕ) (s : A250857H.Column) (g : Fin n → A250857H.Column) : Prop :=
  ∀ j : Fin n, compat ((Fin.cons s g : Fin (n+1) → A250857H.Column) j.castSucc)
    ((Fin.cons s g : Fin (n+1) → A250857H.Column) j.succ)

lemma chain_cons (n : ℕ) (s t : A250857H.Column) (g : Fin n → A250857H.Column) :
    Chain (n+1) s (Fin.cons t g) ↔ compat s t ∧ Chain n t g := by
  unfold Chain
  rw [Fin.forall_fin_succ]
  apply and_congr
  · simp
  · apply forall_congr'
    intro j
    have e1 : (Fin.cons s (Fin.cons t g) : Fin (n+2) → A250857H.Column) j.succ.castSucc =
        (Fin.cons t g : Fin (n+1) → A250857H.Column) j.castSucc := by
      rw [← Fin.succ_castSucc, Fin.cons_succ]
    have e2 : (Fin.cons s (Fin.cons t g) : Fin (n+2) → A250857H.Column) j.succ.succ =
        (Fin.cons t g : Fin (n+1) → A250857H.Column) j.succ := by
      rw [Fin.cons_succ]
    rw [e1, e2]

lemma card_chain (n : ℕ) : ∀ s : A250857H.Column,
    Nat.card {g : Fin n → A250857H.Column // Chain n s g} = A250857H.countFrom n s := by
  induction n with
  | zero =>
    intro s
    have : ∀ g : Fin 0 → A250857H.Column, Chain 0 s g := fun g j => j.elim0
    simp [this, A250857H.countFrom]
  | succ n ih =>
    intro s
    have e : {g : Fin (n+1) → A250857H.Column // Chain (n+1) s g} ≃
        {p : A250857H.Column × (Fin n → A250857H.Column) // compat s p.1 ∧ Chain n p.1 p.2} :=
      (Equiv.subtypeEquiv (Fin.consEquiv (fun _ => A250857H.Column)) (fun p => by
        rw [← chain_cons]; rfl)).symm
    rw [Nat.card_congr (e.trans (Equiv.subtypeProdEquivSigmaSubtype
      (fun (t : A250857H.Column) (g : Fin n → A250857H.Column) => compat s t ∧ Chain n t g))),
      Nat.card_sigma, step]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : compat s t
    · simp only [ht, true_and, if_true]; exact ih t
    · simp [ht]

/-- A column of the array, as its code in base 4 (row 0 the least significant digit). -/
def enc : (Fin 6 → Fin 4) ≃ A250857H.Column :=
  finFunctionFinEquiv.trans (finCongr (by norm_num))

lemma dig_enc (v : Fin 6 → Fin 4) (i : ℕ) (hi : i < 6) : dig (enc v) i = v ⟨i, hi⟩ := by
  have h := congrArg (fun w : Fin 6 → Fin 4 => ((w ⟨i, hi⟩ : Fin 4) : ℕ))
    (finFunctionFinEquiv.symm_apply_apply v)
  exact h

lemma compat_enc (u v : Fin 6 → Fin 4) :
    compat (enc u) (enc v) ↔ ∀ (i : ℕ) (hi : i < 5),
      cond (u ⟨i, by omega⟩) (v ⟨i, by omega⟩) (u ⟨i+1, by omega⟩) (v ⟨i+1, by omega⟩) := by
  unfold compat
  apply forall_congr'; intro i
  constructor
  · intro h hi
    have := h hi
    rwa [dig_enc u i (by omega), dig_enc v i (by omega), dig_enc u (i+1) (by omega),
      dig_enc v (i+1) (by omega)] at this
  · intro h hi
    rw [dig_enc u i (by omega), dig_enc v i (by omega), dig_enc u (i+1) (by omega),
      dig_enc v (i+1) (by omega)]
    exact h hi

lemma goodIff {n : ℕ} (x : Fin 6 → Fin (n + 1) → Fin 4) :
    Good x ↔ ∀ (k : Fin n) (i : ℕ) (hi : i < 5),
      cond (x ⟨i, by omega⟩ k.castSucc) (x ⟨i, by omega⟩ k.succ) (x ⟨i+1, by omega⟩ k.castSucc)
        (x ⟨i+1, by omega⟩ k.succ) := by
  constructor
  · rintro ⟨h1, h2⟩ k i hi
    have a1 := h1 ⟨i, by omega⟩ ⟨i+1, by omega⟩ k.castSucc k.succ rfl (by simp)
    have a2 := h2 ⟨i, by omega⟩ ⟨i+1, by omega⟩ k.castSucc k.succ rfl (by simp)
    refine ⟨by omega, ?_⟩
    rw [min_comm (x ⟨i, by omega⟩ k.castSucc : ℕ), min_comm (x ⟨i, by omega⟩ k.succ : ℕ)]
    exact a2
  · intro h
    refine ⟨fun i i' j j' hi hj => ?_, fun i i' j j' hi hj => ?_⟩
    · obtain ⟨i, hi6⟩ := i; obtain ⟨i', hi'6⟩ := i'; obtain ⟨j, hjn⟩ := j; obtain ⟨j', hj'n⟩ := j'
      simp only at hi hj; subst hi hj
      have := (h ⟨j, by omega⟩ i (by omega)).1
      simp only [Fin.castSucc_mk, Fin.succ_mk] at this
      omega
    · obtain ⟨i, hi6⟩ := i; obtain ⟨i', hi'6⟩ := i'; obtain ⟨j, hjn⟩ := j; obtain ⟨j', hj'n⟩ := j'
      simp only at hi hj; subst hi hj
      have := (h ⟨j, by omega⟩ i (by omega)).2
      simp only [Fin.castSucc_mk, Fin.succ_mk] at this
      rw [min_comm (x ⟨i + 1, hi'6⟩ ⟨j, hjn⟩ : ℕ), min_comm (x ⟨i + 1, hi'6⟩ ⟨j + 1, hj'n⟩ : ℕ)]
      exact this

lemma a_eq (n : ℕ) :
    Nat.card {x : Fin 6 → Fin (n + 1) → Fin 4 // Good x} = A250857H.aH n := by
  let E : (Fin 6 → Fin (n + 1) → Fin 4) ≃ (Fin (n + 1) → A250857H.Column) :=
    (Equiv.piComm (fun (_ : Fin 6) (_ : Fin (n + 1)) => Fin 4)).trans
      (Equiv.arrowCongr (Equiv.refl _) enc)
  have hE : ∀ x k, E x k = enc (fun i => x i k) := fun _ _ => rfl
  have e1 : {x : Fin 6 → Fin (n + 1) → Fin 4 // Good x} ≃
      {f : Fin (n + 1) → A250857H.Column // ∀ k : Fin n, compat (f k.castSucc) (f k.succ)} :=
    Equiv.subtypeEquiv E (fun x => by
      rw [goodIff]
      simp only [hE, compat_enc])
  have e2 : {f : Fin (n + 1) → A250857H.Column // ∀ k : Fin n, compat (f k.castSucc) (f k.succ)} ≃
      {p : A250857H.Column × (Fin n → A250857H.Column) // Chain n p.1 p.2} :=
    (Equiv.subtypeEquiv (Fin.consEquiv (fun _ => A250857H.Column)) (fun p => Iff.rfl)).symm
  rw [Nat.card_congr ((e1.trans e2).trans (Equiv.subtypeProdEquivSigmaSubtype
    (fun (s : A250857H.Column) (g : Fin n → A250857H.Column) => Chain n s g))), Nat.card_sigma,
    A250857H.aH, List.sum_ofFn]
  exact Finset.sum_congr rfl fun s _ => card_chain n s

end A250857Q

namespace A250857F
open OMA.S_oeis_a250857_c2

/-! Part 3: the three formulas for the number of arrays. -/

theorem closed (n : ℕ) : a n = A250857H.P n := by
  unfold a
  rw [A250857Q.a_eq]
  exact A250857H.a_closed n

theorem closed_form (n : ℕ) : a n = 763/18*(n:ℚ)^6 + 1949/3*(n:ℚ)^5 +
    136493/36*(n:ℚ)^4 + 72691/6*(n:ℚ)^3 + 693923/36*(n:ℚ)^2 + 43319/3*(n:ℚ) + 4096 := by
  rw [closed]; rfl

theorem recQ (n : ℕ) (hn : 7 < n) : a n = 7*a (n-1) - 21*a (n-2) + 35*a (n-3) - 35*a (n-4) +
    21*a (n-5) - 7*a (n-6) + a (n-7) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
    show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
    show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
    show m + 8 - 7 = m + 1 by omega]
  simp only [closed, A250857H.P]
  push_cast
  ring

open PowerSeries in
theorem gf_generic (f : ℕ → ℚ) (hf0 : f 0 = 0)
    (hf : ∀ n, f (n + 1) = A250857H.P ((n : ℚ) + 1)) :
    PowerSeries.mk f * (1 - X) ^ 7 = X * (54410 - 89705 * X + 148340 * X ^ 2 -
      141944 * X ^ 3 + 83994 * X ^ 4 - 28671 * X ^ 5 + 4096 * X ^ 6) := by
  have key : PowerSeries.mk f * (1 - X) ^ 7 =
      C 1 * (PowerSeries.mk f * X ^ 0) - C 7 * (PowerSeries.mk f * X ^ 1) +
        C 21 * (PowerSeries.mk f * X ^ 2) - C 35 * (PowerSeries.mk f * X ^ 3) +
        C 35 * (PowerSeries.mk f * X ^ 4) - C 21 * (PowerSeries.mk f * X ^ 5) +
        C 7 * (PowerSeries.mk f * X ^ 6) - C 1 * (PowerSeries.mk f * X ^ 7) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) * (54410 - 89705 * X + 148340 * X ^ 2 - 141944 * X ^ 3 +
      83994 * X ^ 4 - 28671 * X ^ 5 + 4096 * X ^ 6) =
      C 54410 * X ^ 1 - C 89705 * X ^ 2 + C 148340 * X ^ 3 - C 141944 * X ^ 4 +
        C 83994 * X ^ 5 - C 28671 * X ^ 6 + C 4096 * X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 8
  · interval_cases k <;> simp [hf0, hf, A250857H.P] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    simp only [show 0 ≤ j + 8 by omega, show 1 ≤ j + 8 by omega, show 2 ≤ j + 8 by omega,
      show 3 ≤ j + 8 by omega, show 4 ≤ j + 8 by omega, show 5 ≤ j + 8 by omega,
      show 6 ≤ j + 8 by omega, show 7 ≤ j + 8 by omega,
      show j + 8 - 0 = (j + 7) + 1 by omega, show j + 8 - 1 = (j + 6) + 1 by omega,
      show j + 8 - 2 = (j + 5) + 1 by omega, show j + 8 - 3 = (j + 4) + 1 by omega,
      show j + 8 - 4 = (j + 3) + 1 by omega, show j + 8 - 5 = (j + 2) + 1 by omega,
      show j + 8 - 6 = (j + 1) + 1 by omega, show j + 8 - 7 = j + 1 by omega,
      show ¬ (j + 8 = 1) by omega, show ¬ (j + 8 = 2) by omega, show ¬ (j + 8 = 3) by omega,
      show ¬ (j + 8 = 4) by omega, show ¬ (j + 8 = 5) by omega, show ¬ (j + 8 = 6) by omega,
      show ¬ (j + 8 = 7) by omega, if_true, if_false, hf]
    simp only [A250857H.P]
    push_cast
    ring

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * (1 - X) ^ 7 =
      X * (54410 - 89705 * X + 148340 * X ^ 2 - 141944 * X ^ 3 + 83994 * X ^ 4 -
        28671 * X ^ 5 + 4096 * X ^ 6) := by
  refine gf_generic _ (by simp) fun n => ?_
  simp only [Nat.succ_ne_zero, if_false]
  rw [closed]
  push_cast
  ring

end A250857F

theorem OMA.solution : type_of% @OMA.S_oeis_a250857_c2.main :=
  ⟨fun n _ => A250857F.closed_form n, fun n hn => A250857F.recQ n hn, A250857F.gen_fun⟩
