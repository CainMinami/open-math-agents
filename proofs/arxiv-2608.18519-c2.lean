import OMAStatements.S_arxiv_2608_18519_c2
import Mathlib

/-!
Proof of arxiv-2608.18519-c2. Source of the counterexample: Levinstein, as recorded in Section 3 of
T. Sinclair, The radial derivative on the graded Möbius algebra, https://arxiv.org/abs/2608.18519 (current version):
the cycle matroid of K_(2,4) with one edge added inside each part. The certificates and the formal argument are our own.

Elements 0..9 are the edges 02, 12, 03, 13, 04, 14, 05, 15, 01, 23 of the graph on the vertices 0..5. Subsets are bit
masks below 1024; independence, closure and rank are tables, whose matroid properties are checked by the kernel.
In the coordinates f(X) / beta X the operators L_a^beta and D_beta no longer involve beta, so that the layers are spanned
by explicit integer vectors (words in the eleven operators). All words of length two satisfy 13 linear relations that
express the values at 13 flats of rank three through the values at the other 31, hence h_2 is at most 31; the values of
32 words of length three at 32 flats of rank two form an invertible matrix, hence h_3 is at least 32.
-/

namespace OMA.P2608_18519
open OMA.S_arxiv_2608_18519_c2

/-! Tables for the cycle matroid (bit masks), and linear algebra certificates. -/

def IT : ℕ := 0x117011701170000011701170117000001170117011700000117011701170117135f135f135f0117135f135f135f0117135f135f135f0000000000000000000007770777077700000777077707770000077707770777000007770777077707777fff7fff7fff07777fff7fff7fff07777fff7fff7fff
def CL : ℕ := 0xfffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffffffffffff0f3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fc0fffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffffffffffff0f3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fc0fffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffffffffffff0f3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fc0cff3fcff3fcff3fcff3fcff3fcff3fcff3fcff30cff3fcff3fcff3fcff3fcff3fcff3fcff3fcff30cff3fcff3fcff3fcff3fcff3fcff3fcff3fcff30c3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f00fffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffffffffffff0f3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fc0fffffffffffffffffffffffffffffffffffffff0ffffffffffffeaaffeaafffffa96a5ffeaaa96a0ffffffffffffe9affe9afffffa5695ffe9aa5690f3fcff3fcff3e8af3e8af3fcfa1685f3e8aa1680fffffffffffffffffffffffffffffffffffffff0ffffffffffffe6affe6afffff99665ffe6a99660ffffffffffffe5affe5afffff95655ffe5a95650f3fcff3fcff3e4af3e4af3fcf91645f3e4a91640cff3fcff3fcff3fcff3fcff3fcff3fcff3fcff30cff3fcff3fcfe2acfe2acff3f89625cfe2a89620cff3fcff3fcfe1acfe1acff3f85615cfe1a85610c3f0fc3f0fc3e0ac3e0ac3f0f81605c3e0a81600fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0f3fcff3dccf3fcff3dccf3fcff3dcc70dc370dc0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0f3fcff3dccf3fcff3dccf3fcff3dcc70dc370dc0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0f3fcff3dccf3fcff3dccf3fcff3dcc70dc370dc0cff3fcfd3ccff3fcfd3ccff3fcfd3c4cd334cd30cff3fcfd3ccff3fcfd3ccff3fcfd3c4cd334cd30cff3fcfd3ccff3fcfd3ccff3fcfd3c4cd334cd30c3f0fc3d0cc3f0fc3d0cc3f0fc3d0c40d0340d00fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0f3fcff3dccf3fcff3dccf3fcff3dcc70dc370dc0fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcffeaa2a4a8ffca6a94a47cca2284a0fffffffdfcffe9a26498ffc96a54947cc9224490f3fcff3dccf3e8a22488f3c86a148470c8220480fffffffdfcfffffffdfcfffffffdfc7cdf37cdf0fffffffdfcffe6a1a468ffc66994647cc6218460fffffffdfcffe5a16458ffc56954547cc5214450f3fcff3dccf3e4a12448f3c469144470c4210440cff3fcfd3ccff3fcfd3ccff3fcfd3c4cd334cd30cff3fcfd3ccfe2a0a428cfc26894244cc2208420cff3fcfd3ccfe1a06418cfc16854144cc1204410c3f0fc3d0cc3e0a02408c3c068140440c0200400
def BT : ℕ := 0x15c5e1765c16c7a1e67815c761d67494e729c67019c6e1b66c1acea3a6e819ce6396e498ee2b86e015c5e1765c16cda366d815cd6356d494ed2b46d011c4e1364c12cca326c811cc6316c490ec2b06c025c9e2769c26cba2e6b825cb62d6b4a4eb2ac6b029cae2b6ac2adaa6a7a829da6697a4a8fa2e87a025c9e2769c26d9a6679825d9665794a4f92e479021c8e2368c22d8a6278821d8661784a0f82e078015c5e1765c16c7a1e67815c761d67494e729c67019c6e1b66c1ad6a5a76819d665976498f62d876015c5e1765c16d5a5675815d565575494f52d475011c4e1364c12d4a5274811d465174490f42d074005c1e0761c06c3a0e63805c360d63484e328c63009c2e0b62c0ad2a4a72809d264972488f22c872005c1e0761c06d1a4671805d164571484f12c471001c0e0360c02d0a4270801d064170480f02c070015c5e1765c16c7a1e67815c761d67494e729c67019c6e1b66c1acea3a6e819ce6396e498ee2b86e015c5e1765c16cda366d815cd6356d494ed2b46d011c4e1364c12cca326c811cc6316c490ec2b06c025c9e2769c26cba2e6b825cb62d6b4a4eb2ac6b029cae2b6ac2acaaaa6a829ea6296a4a8ea2a86a025c9e2769c26c9aa669825e9625694a4e92a469021c8e2368c22c8aa268821e8621684a0e82a068015c5e1765c16c7a1e67815c761d67494e729c67019c6e1b66c1ac6a9a66819e661966498e629866015c5e1765c16c5a9665815e561565494e529465011c4e1364c12c4a9264811e461164490e429064005c1e0761c06c3a0e63805c360d63484e328c63009c2e0b62c0ac2a8a62809e260962488e228862005c1e0761c06c1a8661805e160561484e128461001c0e0360c02c0a8260801e060160480e028060015c5e1745c16c7a1e47815c761d47414c721c47019c6e1b46c1acea3a4e819ce6394e418ce2384e015c5e1745c16cda364d815cd6354d414cd2344d011c4e1344c12cca324c811cc6314c410cc2304c025c9e2749c26cba2e4b825cb62d4b424cb22c4b029cae2b4ac2adaa6a5a829da6695a428da2685a025c9e2749c26d9a6659825d966559424d926459021c8e2348c22d8a6258821d866158420d826058015c5e1745c16c7a1e47815c761d47414c721c47019c6e1b46c1ad6a5a56819d665956418d625856015c5e1745c16d5a5655815d565555414d525455011c4e1344c12d4a5254811d465154410d425054005c1e0741c06c3a0e43805c360d43404c320c43009c2e0b42c0ad2a4a52809d264952408d224852005c1e0741c06d1a4651805d164551404d124451001c0e0340c02d0a4250801d064150400d024050015c5e1745c16c7a1e47815c761d47414c721c47019c6e1b46c1acea3a4e819ce6394e418ce2384e015c5e1745c16cda364d815cd6354d414cd2344d011c4e1344c12cca324c811cc6314c410cc2304c025c9e2749c26cba2e4b825cb62d4b424cb22c4b029cae2b4ac2acaa2a4a829ca6294a428ca2284a025c9e2749c26c9a2649825c962549424c922449021c8e2348c22c8a2248821c862148420c822048015c5e1745c16c7a1e47815c761d47414c721c47019c6e1b46c1ac6a1a46819c661946418c621846015c5e1745c16c5a1645815c561545414c521445011c4e1344c12c4a1244811c461144410c421044005c1e0741c06c3a0e43805c360d43404c320c43009c2e0b42c0ac2a0a42809c260942408c220842005c1e0741c06c1a0641805c160541404c120441001c0e0340c02c0a0240801c060140400c0200400
def RT : ℕ := 0xb6db6db6db6cb6db6db6db6cb6db6db6db6c924924924923b6db6db6db6cb6db6db6db6cb6db6db6db6c924924924923b6db6db6db6cb6db6db6db6cb6db6db6db6c9249249249239249249249239249249249239249249249236db6db6db6dab6db6db6db6cb6db6db6db6cb6db6db6db6c924924924923b6db6db6db6cb6db2cb64b23b6db2cb64b239248e391b8dab6db6db6db6cb6db2cb64b23b6db2cb64b239248e391b8da9249249249239248e391b8da9248e391b8da6db69a6d2691b6cb6cb6c923b6cb6cb6c923b6cb6cb6c9239239239236dab6cb6cb6c923b6cb6cb6c923b6cb6cb6c9239239239236dab6cb6cb6c923b6cb6cb6c923b6cb6cb6c9239239239236da9239239236da9239239236da9239239236da6da6da6da491b6cb6cb6c923b6cb6cb6c923b6cb6cb6c9239239239236dab6cb6cb6c923b6cb23b238dab6cb23b238da9238da8da691b6cb6cb6c923b6cb23b238dab6cb23b238da9238da8da6919239239236da9238da8da6919238da8da6916da691691448
def flats : List ℕ := [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 6, 9, 17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 259, 268, 304, 448, 517, 522, 528, 544, 576, 640, 768, 22, 25, 38, 41, 70, 73, 81, 82, 84, 88, 97, 98, 100, 104, 134, 137, 145, 146, 148, 152, 161, 162, 164, 168, 307, 316, 451, 460, 496, 533, 538, 549, 554, 581, 586, 592, 608, 645, 650, 656, 672, 783, 816, 960, 86, 89, 102, 105, 150, 153, 166, 169, 499, 508, 597, 602, 613, 618, 661, 666, 677, 682, 831, 975, 1008, 1023]

def pv : List ℕ := [22, 25, 38, 70, 73, 81, 82, 84, 88, 97, 100, 134, 145, 148, 307, 316, 451, 460, 496, 533, 538, 549, 581, 586, 592, 608, 645, 656, 783, 816, 960]
def rows : List (ℕ × List ℤ) := [(41, [-1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (98, [0, 0, 0, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (104, [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (137, [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (146, [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (152, [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (161, [0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (162, [0, 0, 0, 0, 0, -2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (164, [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (168, [0, 0, 0, 0, 0, 0, 0, -2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (554, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (650, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0]),
  (672, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0, 0])]
def sel : List (List ℕ) := [[2, 1, 0], [4, 1, 0], [6, 1, 0], [4, 2, 0], [5, 2, 0], [6, 2, 0], [7, 2, 0], [4, 3, 0], [6, 3, 0], [6, 4, 0], [7, 4, 0], [6, 5, 0], [4, 2, 1], [6, 2, 1], [4, 3, 1], [6, 3, 1], [6, 4, 1], [4, 3, 2], [6, 3, 2], [6, 4, 2], [7, 4, 2], [6, 5, 2], [6, 4, 3], [6, 5, 4], [9, 6, 4], [9, 7, 4], [9, 6, 5], [10, 4, 0], [0, 10, 4], [2, 10, 4], [0, 10, 6], [2, 10, 6]]
def qs : List ℕ := [6, 9, 17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 259, 268, 304, 448, 517, 522, 528, 544, 576, 640, 768]
def AT : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1],
  [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1],
  [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
  [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1],
  [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1890, 0, 0, 0, 0, 0, 0, 0, 1890, 1890, 0, 2835, 4725, 5670, 0, 2835, 0, 2835, 4725, 5670, 0, 0, 2160, 0, 3240, 0, 2160, 0, 1890, 4725, 4725, 1890],
  [5040, 0, 0, 0, 0, 0, 0, 0, 3360, 2880, 0, 6048, 8400, 8640, 0, 4320, 0, 6048, 8400, 8640, 0, 0, 5040, 0, 6048, 0, 5040, 0, 3360, 8400, 8400, 5040],
  [0, 5040, 0, 0, 0, 0, 3360, 2880, 0, 0, 8400, 8640, 0, 6048, 0, 4320, 8400, 8640, 0, 6048, 0, 5040, 0, 0, 6048, 0, 5040, 0, 3360, 8400, 8400, 5040],
  [5040, 0, 0, 6048, 8400, 8640, 0, 6048, 8400, 8640, 0, 0, 0, 0, 0, 0, 0, 0, 3360, 2880, 4320, 0, 5040, 6048, 0, 0, 5040, 8400, 8400, 0, 3360, 5040],
  [0, 5040, 8400, 8640, 0, 6048, 8400, 8640, 0, 6048, 0, 0, 0, 0, 0, 0, 3360, 2880, 0, 0, 4320, 5040, 0, 6048, 0, 0, 5040, 8400, 8400, 0, 3360, 5040]]
def BI : List (List ℤ) := [[-1620, 19980, -1080, 12960, 1620, -540, 0, 9720, 540, 8640, 8100, 540, 2160, 540, -540, -540, -1080, -1620, 0, 0, -540, -540, 0, 1080, 0, 540, 540, -8, 0, 0, 0, 0],
  [-1620, 19980, -1080, 12960, 1620, -540, 0, 9720, 540, 6480, 8100, 540, 2160, 540, -540, -540, 1080, -1620, 0, 2160, -540, -540, -2160, 1080, 0, 540, 540, -8, 0, 0, 0, 0],
  [-7776, 0, 0, 20520, 7776, -1080, 0, 0, -1080, 1080, 0, -1080, 26136, 1080, 0, 1080, 0, 26784, -7560, 14040, 22680, 8640, 0, 0, -1080, 0, 1080, 0, 0, -9, 0, 0],
  [7776, 0, 0, -20520, -7776, 2160, 0, 0, 0, 0, 0, 0, -26136, -2160, 0, 0, 0, -26784, 9720, -15120, -22680, -7560, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0],
  [-7776, 26784, -7560, 20520, 7776, -1080, 0, 26136, 1080, 14040, 22680, 8640, 0, -1080, 0, 1080, 0, 0, 0, 1080, 0, -1080, 0, 0, -1080, 0, 1080, 0, -9, 0, 0, 0],
  [7776, -26784, 9720, -20520, -7776, 2160, 0, -26136, -2160, -15120, -22680, -7560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0],
  [7776, 0, 0, -20520, -7776, 1080, 0, 0, -1080, -1080, 0, 1080, -26136, -1080, 0, 1080, 0, -26784, 9720, -14040, -22680, -8640, 0, 0, 1080, 0, -1080, 0, 0, 9, 0, 0],
  [-7776, 0, 0, 20520, 7776, 0, 0, 0, 0, 0, 0, 0, 26136, 0, 0, 0, 0, 26784, -7560, 15120, 22680, 7560, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0],
  [7776, -26784, 9720, -20520, -7776, 1080, 0, -26136, -1080, -14040, -22680, -8640, 0, -1080, 0, 1080, 0, 0, 0, -1080, 0, 1080, 0, 0, 1080, 0, -1080, 0, 9, 0, 0, 0],
  [-7776, 26784, -7560, 20520, 7776, 0, 0, 26136, 0, 15120, 22680, 7560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0],
  [-7776, 0, 0, -1080, 0, 20520, 7776, -1080, 0, 1080, -1080, 0, 1080, 26136, 1080, 0, 0, -7560, 26784, 14040, 8640, 22680, 0, 0, -1080, 1080, 0, 0, 0, 0, 0, -9],
  [7776, 0, 0, 2160, 0, -20520, -7776, 0, 0, 0, 0, 0, -2160, -26136, 0, 0, 0, 9720, -26784, -15120, -7560, -22680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9],
  [-7776, -7560, 26784, -1080, 0, 20520, 7776, 1080, 26136, 14040, 8640, 22680, -1080, 0, 1080, 0, 0, 0, 0, 1080, -1080, 0, 0, 0, -1080, 1080, 0, 0, 0, 0, -9, 0],
  [7776, 9720, -26784, 2160, 0, -20520, -7776, -2160, -26136, -15120, -7560, -22680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0],
  [0, 0, 0, -2160, 2160, -2160, 2160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2160, 0, 0, 2160, -2160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7776, 0, 0, 1080, 0, -20520, -7776, -1080, 0, -1080, 1080, 0, -1080, -26136, 1080, 0, 0, 9720, -26784, -14040, -8640, -22680, 0, 0, 1080, -1080, 0, 0, 0, 0, 0, 9],
  [-7776, 0, 0, 0, 0, 20520, 7776, 0, 0, 0, 0, 0, 0, 26136, 0, 0, 0, -7560, 26784, 15120, 7560, 22680, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9],
  [7776, 9720, -26784, 1080, 0, -20520, -7776, -1080, -26136, -14040, -8640, -22680, -1080, 0, 1080, 0, 0, 0, 0, -1080, 1080, 0, 0, 0, 1080, -1080, 0, 0, 0, 0, 9, 0],
  [-7776, -7560, 26784, 0, 0, 20520, 7776, 0, 26136, 15120, 7560, 22680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0],
  [2160, 0, 0, 0, 0, 2160, -2160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1620, -19980, 1080, -14040, -1620, -540, 0, -8640, 540, -6480, -9180, -1620, -1080, 540, -540, -540, -1080, -540, -2160, -2160, 1620, 1620, 2160, -1080, 0, 540, 540, 8, 0, 0, 0, 0],
  [1620, -22140, -1080, -14040, -1620, -540, 0, -8640, 540, -8640, -7020, 540, -1080, 540, -540, -540, 1080, 1620, 0, 0, -540, -540, 0, -1080, 0, 540, 540, 8, 0, 0, 0, 0],
  [-2160, 0, -2160, 0, 0, -2160, 2160, 0, 2160, 0, 0, 0, 0, 2160, 0, 0, 0, 0, -2160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2160, -2160, 0, -2160, 2160, 0, 0, 2160, 0, 0, 0, 0, 2160, 0, 0, 0, 0, -2160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1620, -19980, 1080, -12960, -1620, 540, 0, -9720, -540, -8640, -8100, -540, -2160, -540, 540, 540, 1080, 1620, 0, -2160, 540, 540, 2160, 1080, 0, -540, -540, 8, 0, 0, 0, 0],
  [1620, -19980, 1080, -12960, -1620, 540, 0, -9720, -540, -6480, -8100, -540, -2160, -540, 540, 540, -1080, 1620, 0, 0, 540, 540, 0, 1080, 0, -540, -540, 8, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1080, 0, 0, 1080, -1080, 0, 1080, 0, 1080, 0, -1080, 0, 0, 0, -1080, 0, 1080, 0, 0, 1080, 0, -1080, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1080, 0, 0, 1080, 1080, 0, -1080, 0, 1080, 0, -1080, 0, 0, 0, 1080, 0, -1080, 0, 0, -1080, 0, 1080, 0, 0, 0, 0, 0],
  [0, 0, 0, -1080, 0, 0, 0, 1080, 0, -1080, 1080, 0, 1080, 0, -1080, 0, 0, 0, 0, -1080, 1080, 0, 0, 0, 1080, -1080, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1080, 0, 0, 0, 1080, 0, 1080, -1080, 0, 1080, 0, -1080, 0, 0, 0, 0, 1080, -1080, 0, 0, 0, -1080, 1080, 0, 0, 0, 0, 0, 0],
  [-1620, 19980, -1080, 14040, 1620, 540, 0, 8640, -540, 6480, 9180, 1620, 1080, -540, 540, 540, 1080, -1620, 0, 0, 540, 540, 0, -1080, 0, -540, -540, -8, 0, 0, 0, 0]]

/-! Bit mask encoding of subsets of `Fin 10`. -/

def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

def sumZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumZ n f + f n

lemma sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i : Fin n, f i := by
  rw [← Finset.sum_range]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma sumZ_eq (n : ℕ) (f : ℕ → ℤ) : sumZ n f = ∑ i : Fin n, f i := by
  rw [← Finset.sum_range]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

def ind (m : ℕ) : Bool := Nat.testBit IT m
def clo (m : ℕ) : ℕ := (CL >>> (10 * m)) % 1024
def bas (m : ℕ) : ℕ := (BT >>> (10 * m)) % 1024
def rkt (m : ℕ) : ℕ := (RT >>> (3 * m)) % 8
def popc (m : ℕ) : ℕ := sumN 10 fun i => if m.testBit i then 1 else 0
def sz (m : ℕ) : ℕ := sumN 10 fun i => if m.testBit i then 0 else 1

lemma clo_lt (m : ℕ) : clo m < 1024 := Nat.mod_lt _ (by norm_num)
lemma bas_lt (m : ℕ) : bas m < 1024 := Nat.mod_lt _ (by norm_num)

def toSet (m : ℕ) : Set (Fin 10) := {i | m.testBit i = true}

open Classical in
noncomputable def msk (X : Set (Fin 10)) : ℕ := Nat.ofBits fun i : Fin 10 => decide (i ∈ X)

lemma msk_lt (X : Set (Fin 10)) : msk X < 1024 := by
  classical
  exact Nat.ofBits_lt_two_pow _

lemma testBit_msk (X : Set (Fin 10)) (i : Fin 10) : (msk X).testBit i = true ↔ i ∈ X := by
  classical
  unfold msk
  rw [Nat.testBit_ofBits_lt _ _ i.2]
  simp

lemma toSet_msk (X : Set (Fin 10)) : toSet (msk X) = X := by
  ext i; exact testBit_msk X i

lemma mem_toSet (m : ℕ) (i : Fin 10) : i ∈ toSet m ↔ m.testBit i = true := Iff.rfl

lemma toSet_inj {m m' : ℕ} (h : m < 1024) (h' : m' < 1024) (e : toSet m = toSet m') : m = m' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · have := congrArg (fun S => (⟨i, hi⟩ : Fin 10) ∈ S) e
    simp only [mem_toSet, eq_iff_iff] at this
    exact Bool.eq_iff_iff.mpr this
  · have hp : 1024 ≤ 2 ^ i := by
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le h' hp)]

lemma msk_toSet {m : ℕ} (h : m < 1024) : msk (toSet m) = m :=
  toSet_inj (msk_lt _) h (toSet_msk _)

lemma or_lt {m : ℕ} (h : m < 1024) (e : Fin 10) : m ||| 2 ^ (e : ℕ) < 1024 := by
  have : 2 ^ (e : ℕ) < 2 ^ 10 := Nat.pow_lt_pow_right (by norm_num) e.2
  exact Nat.or_lt_two_pow (n := 10) h this

lemma toSet_or (m : ℕ) (e : Fin 10) : toSet (m ||| 2 ^ (e : ℕ)) = insert e (toSet m) := by
  ext i
  simp only [mem_toSet, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    Set.mem_insert_iff, Fin.ext_iff]
  tauto

lemma msk_insert (X : Set (Fin 10)) (e : Fin 10) : msk (insert e X) = msk X ||| 2 ^ (e : ℕ) := by
  apply toSet_inj (msk_lt _) (or_lt (msk_lt _) e)
  rw [toSet_or, toSet_msk, toSet_msk]

lemma xor_lt' {m : ℕ} (h : m < 1024) (e : Fin 10) : m ^^^ 2 ^ (e : ℕ) < 1024 := by
  have : 2 ^ (e : ℕ) < 2 ^ 10 := Nat.pow_lt_pow_right (by norm_num) e.2
  exact Nat.xor_lt_two_pow (n := 10) h this

lemma msk_sdiff (X : Set (Fin 10)) (e : Fin 10) (he : e ∈ X) :
    msk (X \ {e}) = msk X ^^^ 2 ^ (e : ℕ) := by
  apply toSet_inj (msk_lt _) (xor_lt' (msk_lt _) e)
  rw [toSet_msk]
  ext i
  have h1 := testBit_msk X i
  have h2 := testBit_msk X e
  simp only [mem_toSet, Nat.testBit_xor, Nat.testBit_two_pow, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hie : i = e
  · subst hie
    simp [h1.2 he]
  · have : ¬ ((e : ℕ) = (i : ℕ)) := fun h => hie (Fin.ext h.symm)
    simp [this, hie, h1]

lemma ncard_toSet (m : ℕ) : (toSet m).ncard = popc m := by
  classical
  rw [popc, sumN_eq, Set.ncard_eq_toFinset_card', ← Finset.card_filter]
  congr 1
  ext i
  simp [mem_toSet]

lemma ncard_compl (m : ℕ) : (Set.univ \ toSet m).ncard = sz m := by
  classical
  have : sz m = ∑ i : Fin 10, if ¬ (m.testBit i = true) then 1 else 0 := by
    rw [sz, sumN_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : m.testBit i = true <;> simp [h]
  rw [this, Set.ncard_eq_toFinset_card', ← Finset.card_filter]
  congr 1
  ext i
  simp [mem_toSet]

/-! Kernel checks of the tables. -/

lemma T1 : ∀ m < 1024, ind (bas m) = true ∧ popc (bas m) = rkt m ∧ rkt (clo m) = rkt m ∧
    (ind m = true → bas m = m) := by decide +kernel

lemma T2 : ∀ m < 1024, ∀ e < 10, ((bas m).testBit e = true → m.testBit e = true) ∧
    (m.testBit e = true → (clo m).testBit e = true) ∧
    ((clo m).testBit e = ((bas m).testBit e || !ind (bas m ||| 2 ^ e))) := by decide +kernel

lemma T3 : ∀ m < 1024, ind m = true → ∀ e < 10, m.testBit e = true → ind (m ^^^ 2 ^ e) = true := by
  decide +kernel

lemma T4 : ∀ m < 1024, flats.contains (clo m) = true := by decide +kernel

lemma T5 : (flats.all fun F => (List.range 1024).all fun m =>
    !ind m || (m &&& F != m) || Nat.ble (popc m) (rkt F)) = true := by decide +kernel

lemma T6 : ∀ m < 1024, clo m = m → (rkt m = 5 ↔ m = 1023) ∧
    ∀ e < 10, (rkt m + 1 = rkt (clo (m ||| 2 ^ e)) ↔ ¬ m.testBit e = true) := by decide +kernel

lemma T7 : ∀ a < 10, ∀ b < 10, ind (2 ^ a ||| 2 ^ b) = true := by decide +kernel

lemma T8 : ∀ a < 10, rkt (clo (2 ^ a)) = 1 := by decide +kernel

/-! The matroid. -/

lemma sub_closed {I J : Set (Fin 10)} (hJ : ind (msk J) = true) (hIJ : I ⊆ J) :
    ind (msk I) = true := by
  have key : ∀ S : Set (Fin 10), S.Finite → ind (msk (J \ S)) = true := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty => simpa using hJ
    | @insert e S _ _ ih =>
      by_cases he : e ∈ J \ S
      · have : J \ insert e S = (J \ S) \ {e} := by
          ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [this, msk_sdiff _ _ he]
        exact T3 _ (msk_lt _) ih e e.2 ((testBit_msk _ _).2 he)
      · have : J \ insert e S = J \ S := by
          ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff]
          constructor
          · tauto
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rintro (rfl | h)
            · exact he ⟨h1, h2⟩
            · exact h2 h
        rw [this]; exact ih
  have := key (J \ I) (Set.toFinite _)
  rwa [Set.sdiff_sdiff_cancel_left hIJ] at this

lemma aug {I J : Set (Fin 10)} (hI : ind (msk I) = true) (hJ : ind (msk J) = true)
    (hlt : I.ncard < J.ncard) : ∃ e ∈ J, e ∉ I ∧ ind (msk (insert e I)) = true := by
  by_contra hcon
  push Not at hcon
  have hb := (T1 _ (msk_lt I)).2.2.2 hI
  have hsub : ∀ e : Fin 10, e ∈ J → (clo (msk I)).testBit e = true := by
    intro e he
    have h2 := (T2 _ (msk_lt I) e e.2).2.2
    rw [hb] at h2
    rw [h2]
    by_cases heI : e ∈ I
    · simp [(testBit_msk I e).2 heI]
    · have := hcon e he heI
      rw [msk_insert] at this
      simp [this]
  have hand : msk J &&& clo (msk I) = msk J := by
    apply toSet_inj _ (msk_lt _)
    · ext i
      simp only [mem_toSet, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨fun h => h.1, fun h => ⟨h, hsub i ((testBit_msk J i).1 h)⟩⟩
    · exact lt_of_le_of_lt Nat.and_le_left (msk_lt J)
  have h5 := T5
  rw [List.all_eq_true] at h5
  have h6 := h5 (clo (msk I)) (by simpa using T4 _ (msk_lt I))
  rw [List.all_eq_true] at h6
  have h7 := h6 (msk J) (List.mem_range.2 (msk_lt J))
  rw [hJ, hand] at h7
  simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_or, Nat.ble_eq] at h7
  have h1 := T1 _ (msk_lt I)
  rw [h1.2.2.1, ← h1.2.1, hb, ← ncard_toSet, ← ncard_toSet, toSet_msk, toSet_msk] at h7
  omega

noncomputable def MM : Matroid (Fin 10) :=
  (IndepMatroid.ofFinite (E := Set.univ) Set.finite_univ (fun I => ind (msk I) = true)
    (by
      have := sub_closed (I := ∅) (J := {0, 0}) (by
        have h := T7 0 (by norm_num) 0 (by norm_num)
        have e : msk {(0 : Fin 10), 0} = 2 ^ 0 ||| 2 ^ 0 := by
          apply toSet_inj (msk_lt _) (by norm_num)
          rw [toSet_msk]
          ext i; fin_cases i <;> simp [mem_toSet] <;> decide
        rw [e]; exact h) (Set.empty_subset _)
      exact this)
    (fun _ _ hJ h => sub_closed hJ h)
    (fun _ _ hI hJ h => aug hI hJ h)
    (fun _ _ => Set.subset_univ _)).matroid

lemma MM_E : MM.E = Set.univ := rfl

lemma MM_indep (I : Set (Fin 10)) : MM.Indep I ↔ ind (msk I) = true := Iff.rfl

lemma indep_bas {m : ℕ} (hm : m < 1024) : MM.Indep (toSet (bas m)) := by
  rw [MM_indep, msk_toSet (bas_lt m)]; exact (T1 m hm).1

lemma closure_bas {m : ℕ} (hm : m < 1024) : MM.closure (toSet (bas m)) = toSet (clo m) := by
  ext e
  rw [(indep_bas hm).mem_closure_iff]
  rw [Matroid.Dep, MM_indep, msk_insert, msk_toSet (bas_lt m), mem_toSet, mem_toSet,
    (T2 m hm e e.2).2.2, MM_E]
  simp only [Set.subset_univ, and_true, Bool.or_eq_true, Bool.not_eq_true']
  rw [Bool.not_eq_true, or_comm]

lemma isBasis_bas {m : ℕ} (hm : m < 1024) : MM.IsBasis (toSet (bas m)) (toSet m) := by
  rw [Matroid.isBasis_iff_indep_subset_closure]
  refine ⟨indep_bas hm, fun e he => (T2 m hm e e.2).1 he, fun e he => ?_⟩
  rw [closure_bas hm]
  exact (T2 m hm e e.2).2.1 he

lemma closure_toSet {m : ℕ} (hm : m < 1024) : MM.closure (toSet m) = toSet (clo m) := by
  rw [← (isBasis_bas hm).closure_eq_closure, closure_bas hm]

lemma rk_toSet {m : ℕ} (hm : m < 1024) : rk MM (toSet m) = rkt m := by
  rw [rk, ← (isBasis_bas hm).encard_eq_eRk, ← (T1 m hm).2.1, ← ncard_toSet]
  rfl

lemma MM_simple : IsSimple MM := by
  refine ⟨rfl, fun a b => ?_⟩
  rw [MM_indep]
  have e : msk {a, b} = 2 ^ (a : ℕ) ||| 2 ^ (b : ℕ) := by
    have h0 : msk {a} = 2 ^ (a : ℕ) := by
      apply toSet_inj (msk_lt _) (Nat.pow_lt_pow_right (by norm_num) a.2 : 2 ^ (a : ℕ) < 2 ^ 10)
      rw [toSet_msk]
      ext i
      simp only [Set.mem_singleton_iff, mem_toSet, Nat.testBit_two_pow, decide_eq_true_eq, Fin.ext_iff]
      exact eq_comm
    rw [Set.pair_comm, msk_insert, h0]
  rw [e]
  exact T7 a a.2 b b.2

lemma toSet_top : toSet 1023 = Set.univ := by
  ext i; fin_cases i <;> simp [mem_toSet] <;> decide

lemma MM_rank : rank MM = 5 := by
  rw [rank, MM_E, ← toSet_top, rk_toSet (by norm_num)]
  decide +kernel
/-! Ordered bases: `beta` is positive. -/

lemma beta_pos {E : Type} [Fintype E] (M : Matroid E) (X : Flat M) : 0 < beta M X := by
  classical
  unfold beta
  have hfin : Finite {l : List E // l.Nodup ∧ M.IsBasis {a | a ∈ l} X.1} :=
    Finite.of_injective (β := {l : List E // l.Nodup}) (fun l => ⟨l.1, l.2.1⟩) (by
      intro l l' h
      exact Subtype.ext (by simpa using h))
  have hne : Nonempty {l : List E // l.Nodup ∧ M.IsBasis {a | a ∈ l} X.1} := by
    obtain ⟨I, hI⟩ := M.exists_isBasis X.1 X.2.subset_ground
    refine ⟨⟨(Set.toFinite I).toFinset.toList, Finset.nodup_toList _, ?_⟩⟩
    have : {a | a ∈ (Set.toFinite I).toFinset.toList} = I := by ext a; simp
    rw [this]; exact hI
  exact_mod_cast Nat.card_pos

/-! Transfer of the operators to functions of bit masks. -/

def opA (a : ℕ) (f : ℕ → ℤ) (m : ℕ) : ℤ := if m.testBit a then 0 else f (clo (m ||| 2 ^ a))

def opD (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  ((2520 / sz m : ℕ) : ℤ) * sumZ 10 fun a =>
    if m.testBit a then 0 else (rkt (clo (m ||| 2 ^ a)) : ℤ) * f (clo (m ||| 2 ^ a))

def op (i : ℕ) (f : ℕ → ℤ) : ℕ → ℤ := if i = 10 then opD f else opA i f

def wd : List ℕ → ℕ → ℤ
  | [] => fun m => if m = 1023 then 1 else 0
  | i :: w => op i (wd w)

noncomputable def hat (f : ℕ → ℤ) : Flat MM → ℝ := fun X => (f (msk X.1) : ℝ) * beta MM X

lemma clo_msk (X : Flat MM) : clo (msk X.1) = msk X.1 := by
  apply toSet_inj (clo_lt _) (msk_lt _)
  rw [← closure_toSet (msk_lt _), toSet_msk, X.2.closure]

lemma rk_flat (X : Flat MM) : rk MM X.1 = rkt (msk X.1) := by
  rw [← rk_toSet (msk_lt _), toSet_msk]

lemma msk_single (a : Fin 10) : msk {a} = 2 ^ (a : ℕ) := by
  apply toSet_inj (msk_lt _) (Nat.pow_lt_pow_right (by norm_num) a.2 : 2 ^ (a : ℕ) < 2 ^ 10)
  rw [toSet_msk]
  ext i
  simp only [Set.mem_singleton_iff, mem_toSet, Nat.testBit_two_pow, decide_eq_true_eq, Fin.ext_iff]
  exact eq_comm

lemma msk_join (X : Flat MM) (a : Fin 10) :
    msk (join MM X (atom MM a)).1 = clo (msk X.1 ||| 2 ^ (a : ℕ)) := by
  apply toSet_inj (msk_lt _) (clo_lt _)
  rw [toSet_msk, ← closure_toSet (or_lt (msk_lt _) a), toSet_or, toSet_msk]
  simp only [join, atom, Matroid.closure_union_closure_right_eq]
  rw [Set.union_singleton]

lemma rk_atom (a : Fin 10) : rk MM (atom MM a).1 = 1 := by
  rw [rk_flat]
  have : msk (atom MM a).1 = clo (2 ^ (a : ℕ)) := by
    apply toSet_inj (msk_lt _) (clo_lt _)
    have hlt : 2 ^ (a : ℕ) < 1024 := (Nat.pow_lt_pow_right (by norm_num) a.2 : 2 ^ (a : ℕ) < 2 ^ 10)
    rw [toSet_msk, ← closure_toSet hlt, ← msk_single, toSet_msk]
    rfl
  rw [this]; exact T8 a a.2

lemma cond_iff (X : Flat MM) (a : Fin 10) :
    rk MM X.1 + rk MM (atom MM a).1 = rk MM (join MM X (atom MM a)).1 ↔
      ¬ (msk X.1).testBit a = true := by
  rw [rk_atom, rk_flat, rk_flat, msk_join]
  exact (T6 _ (msk_lt _) (clo_msk X)).2 a a.2

lemma adjA_apply (a : Fin 10) (f : Flat MM → ℝ) (X : Flat MM) :
    (adj MM (mulAtom MM a)).mulVec f X =
      if (msk X.1).testBit a = true then 0 else
        beta MM X / beta MM (join MM X (atom MM a)) * f (join MM X (atom MM a)) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  by_cases h : (msk X.1).testBit a = true
  · rw [if_pos h]
    refine Finset.sum_eq_zero fun Y _ => ?_
    have : ¬ (rk MM X.1 + rk MM (atom MM a).1 = rk MM (join MM X (atom MM a)).1) := by
      rw [cond_iff]; simpa using h
    simp [adj, mulAtom, this]
  · rw [if_neg h]
    have hc := (cond_iff X a).2 h
    rw [Finset.sum_eq_single (join MM X (atom MM a))]
    · simp [adj, mulAtom, hc]
    · intro Y _ hY
      simp [adj, mulAtom, Ne.symm hY]
    · simp

lemma adjA_hat (a : Fin 10) (f : ℕ → ℤ) :
    (adj MM (mulAtom MM a)).mulVecLin (hat f) = hat (opA a f) := by
  ext X
  rw [Matrix.mulVecLin_apply, adjA_apply]
  simp only [hat, opA, msk_join]
  by_cases h : (msk X.1).testBit a = true
  · simp [h]
  · have hb := (beta_pos MM (join MM X (atom MM a))).ne'
    simp only [h]
    simp only [if_false, Bool.false_eq_true]
    field_simp

lemma adj_mulU : adj MM (mulU MM) = ∑ a : Fin 10, adj MM (mulAtom MM a) := by
  ext X Y
  simp [adj, mulU, Matrix.sum_apply, Finset.mul_sum, Finset.sum_div]

lemma rankOp_hat (f : ℕ → ℤ) :
    (rankOp MM).mulVec (hat f) = hat (fun m => (rkt m : ℤ) * f m) := by
  ext X
  rw [rankOp, Matrix.mulVec_diagonal]
  simp only [hat, rk_flat]
  push_cast
  ring

lemma sz_pos {m : ℕ} (hm : m < 1024) (h : m ≠ 1023) : 1 ≤ sz m ∧ sz m ≤ 10 := by
  have : ∀ m < 1024, m ≠ 1023 → 1 ≤ sz m ∧ sz m ≤ 10 := by decide +kernel
  exact this m hm h

lemma div_sz {s : ℕ} (h : 1 ≤ s ∧ s ≤ 10) : ((2520 / s : ℕ) : ℝ) = 2520 * (1 / (s : ℝ)) := by
  obtain ⟨h1, h2⟩ := h
  interval_cases s <;> norm_num

lemma radialD_hat (f : ℕ → ℤ) :
    hat (opD f) = (2520 : ℝ) • (radialD MM).mulVecLin (hat f) := by
  classical
  ext X
  rw [Matrix.mulVecLin_apply, radialD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rankOp_hat,
    adj_mulU, Matrix.sum_mulVec, Pi.smul_apply, invS, Matrix.mulVec_diagonal, Finset.sum_apply]
  have hs : ∀ a : Fin 10, ((adj MM (mulAtom MM a)).mulVec (hat fun m => (rkt m : ℤ) * f m)) X =
      (opA a (fun m => (rkt m : ℤ) * f m) (msk X.1) : ℝ) * beta MM X := by
    intro a
    rw [← Matrix.mulVecLin_apply, adjA_hat]; rfl
  simp only [hs]
  rw [← Finset.sum_mul, smul_eq_mul]
  have hD : ((opD f (msk X.1) : ℤ) : ℝ) = ((2520 / sz (msk X.1) : ℕ) : ℝ) *
      ∑ a : Fin 10, (opA a (fun m => (rkt m : ℤ) * f m) (msk X.1) : ℝ) := by
    simp only [opD, sumZ_eq, Int.cast_mul, Int.cast_natCast, Int.cast_sum, opA]
  rw [hat, hD]
  by_cases hX : X.1 = MM.E
  · have hm : ∀ a : Fin 10, (msk X.1).testBit a = true := by
      intro a; rw [testBit_msk, hX]; trivial
    have h0 : ∀ a : Fin 10, opA a (fun m => (rkt m : ℤ) * f m) (msk X.1) = 0 := by
      intro a; rw [opA, if_pos (hm a)]
    simp [h0]
  · have hne : msk X.1 ≠ 1023 := by
      intro h
      apply hX
      rw [← toSet_msk X.1, h, toSet_top]; rfl
    have hcard : (MM.E \ X.1).ncard = sz (msk X.1) := by
      rw [← ncard_compl, toSet_msk]; rfl
    rw [if_neg hX, hcard, div_sz (sz_pos (msk_lt _) hne)]
    ring

lemma radialVec_hat : radialVec MM (rank MM) = hat (wd []) := by
  ext X
  have h := (T6 _ (msk_lt X.1) (clo_msk X)).1
  simp only [radialVec, hat, wd, MM_rank, rk_flat]
  by_cases h1 : msk X.1 = 1023
  · rw [if_pos (h.2 h1), if_pos h1]; simp
  · rw [if_neg (fun h2 => h1 (h.1 h2)), if_neg h1]; simp

lemma wd_mem (w : List ℕ) (hw : ∀ i ∈ w, i < 11) : hat (wd w) ∈ layer MM w.length := by
  induction w with
  | nil =>
    rw [← radialVec_hat]
    exact Submodule.mem_span_singleton_self _
  | cons i w ih =>
    have ih' := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have hi := hw i List.mem_cons_self
    rw [List.length_cons, layer]
    by_cases h10 : i = 10
    · have : wd (i :: w) = opD (wd w) := by simp [wd, op, h10]
      rw [this, radialD_hat]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ih'))
    · have : wd (i :: w) = opA i (wd w) := by simp [wd, op, h10]
      rw [this]
      have h := adjA_hat ⟨i, by omega⟩ (wd w)
      simp only at h
      rw [← h]
      exact Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem (⟨i, by omega⟩ : Fin 10) (Submodule.mem_map_of_mem ih'))

def wset (k : ℕ) : Set (Flat MM → ℝ) :=
  {f | ∃ w : List ℕ, w.length = k ∧ (∀ i ∈ w, i < 11) ∧ f = hat (wd w)}

lemma layer_le (k : ℕ) : layer MM k ≤ Submodule.span ℝ (wset k) := by
  induction k with
  | zero =>
    rw [layer, radialVec_hat]
    apply Submodule.span_mono
    rintro _ rfl
    exact ⟨[], rfl, by simp, rfl⟩
  | succ k ih =>
    rw [layer]
    apply sup_le
    · refine (Submodule.map_mono ih).trans ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w, hw, hi, rfl⟩, rfl⟩
      have h1 : hat (wd (10 :: w)) = (2520 : ℝ) • (radialD MM).mulVecLin (hat (wd w)) := by
        rw [← radialD_hat]; simp [wd, op]
      have h2 : (radialD MM).mulVecLin (hat (wd w)) = (2520 : ℝ)⁻¹ • hat (wd (10 :: w)) := by
        rw [h1, smul_smul]; norm_num
      rw [h2]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨10 :: w, by simp [hw], ?_, rfl⟩)
      intro i hi'
      rcases List.mem_cons.1 hi' with rfl | h
      · norm_num
      · exact hi i h
    · refine iSup_le fun a => (Submodule.map_mono ih).trans ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w, hw, hi, rfl⟩, rfl⟩
      rw [adjA_hat]
      have ha : ¬ ((a : ℕ) = 10) := by omega
      refine Submodule.subset_span ⟨(a : ℕ) :: w, by simp [hw], ?_, by simp [wd, op, ha]⟩
      intro i hi'
      rcases List.mem_cons.1 hi' with rfl | h
      · omega
      · exact hi i h

/-! Coordinates of a vector at a flat given by its mask. -/

noncomputable def fl (m : ℕ) : Flat MM := ⟨MM.closure (toSet m), MM.isFlat_closure _⟩

lemma fl_msk (X : Flat MM) : fl (msk X.1) = X := by
  apply Subtype.ext
  simp only [fl, toSet_msk]
  exact X.2.closure

lemma msk_fl {m : ℕ} (hm : m < 1024) (hc : clo m = m) : msk (fl m).1 = m := by
  simp only [fl]
  rw [closure_toSet hm, hc, msk_toSet hm]

noncomputable def co (f : Flat MM → ℝ) (m : ℕ) : ℝ := f (fl m) / beta MM (fl m)

lemma co_hat (f : ℕ → ℤ) {m : ℕ} (hm : m < 1024) (hc : clo m = m) : co (hat f) m = f m := by
  rw [co, hat, msk_fl hm hc, mul_div_assoc, div_self (beta_pos MM _).ne', mul_one]

lemma co_add (f g : Flat MM → ℝ) (m : ℕ) : co (f + g) m = co f m + co g m := by
  simp [co, add_div]

lemma co_smul (c : ℝ) (f : Flat MM → ℝ) (m : ℕ) : co (c • f) m = c * co f m := by
  simp [co, mul_div_assoc]

lemma eq_zero_of_co {f : Flat MM → ℝ} (h : ∀ m < 1024, clo m = m → co f m = 0) : f = 0 := by
  ext X
  have := h (msk X.1) (msk_lt _) (clo_msk X)
  rw [co, fl_msk, div_eq_zero_iff] at this
  exact this.resolve_right (beta_pos MM X).ne'

/-! Upper bound: `h_2 ≤ 31`. -/

def dotZ : List ℤ → List ℕ → (ℕ → ℤ) → ℤ
  | c :: cs, p :: ps, f => c * f p + dotZ cs ps f
  | _, _, _ => 0

noncomputable def dotR : List ℤ → List ℕ → (ℕ → ℝ) → ℝ
  | c :: cs, p :: ps, f => (c : ℝ) * f p + dotR cs ps f
  | _, _, _ => 0

lemma dotR_cast (cs : List ℤ) (ps : List ℕ) (f : ℕ → ℤ) (g : ℕ → ℝ) (h : ∀ p ∈ ps, g p = f p) :
    dotR cs ps g = (dotZ cs ps f : ℤ) := by
  induction cs generalizing ps with
  | nil => simp [dotR, dotZ]
  | cons c cs ih =>
    cases ps with
    | nil => simp [dotR, dotZ]
    | cons p ps =>
      simp only [dotR, dotZ]
      rw [h p List.mem_cons_self, ih ps fun q hq => h q (List.mem_cons_of_mem _ hq)]
      push_cast; ring

lemma dotR_add (cs : List ℤ) (ps : List ℕ) (f g : ℕ → ℝ) :
    dotR cs ps (fun m => f m + g m) = dotR cs ps f + dotR cs ps g := by
  induction cs generalizing ps with
  | nil => simp [dotR]
  | cons c cs ih =>
    cases ps with
    | nil => simp [dotR]
    | cons p ps => simp only [dotR]; rw [ih]; ring

lemma dotR_smul (cs : List ℤ) (ps : List ℕ) (c : ℝ) (f : ℕ → ℝ) :
    dotR cs ps (fun m => c * f m) = c * dotR cs ps f := by
  induction cs generalizing ps with
  | nil => simp [dotR]
  | cons c cs ih =>
    cases ps with
    | nil => simp [dotR]
    | cons p ps => simp only [dotR]; rw [ih]; ring

lemma dotR_zero (cs : List ℤ) (ps : List ℕ) (f : ℕ → ℝ) (h : ∀ p ∈ ps, f p = 0) :
    dotR cs ps f = 0 := by
  have := dotR_cast cs ps (fun _ => 0) f (by simpa using h)
  rw [this]
  have h0 : ∀ (cs : List ℤ) (ps : List ℕ), dotZ cs ps (fun _ => 0) = 0 := by
    intro cs
    induction cs with
    | nil => intro ps; simp [dotZ]
    | cons c cs ih =>
      intro ps
      cases ps with
      | nil => simp [dotZ]
      | cons p ps => simp [dotZ, ih]
  rw [h0]; simp

lemma U0 : ∀ m < 1024, clo m = m → (rkt m ≠ 3 ∧ flats.contains m = true) ∨ pv.contains m = true ∨
    (rows.map Prod.fst).contains m = true := by decide +kernel

lemma U1 : ∀ i < 11, ∀ j < 11, ∀ m ∈ flats, rkt m ≠ 3 → wd [i, j] m = 0 := by decide +kernel

lemma U2 : ∀ i < 11, ∀ j < 11, ∀ r ∈ rows, wd [i, j] r.1 = dotZ r.2 pv (wd [i, j]) := by
  decide +kernel

lemma U3 : (∀ m ∈ pv, m < 1024 ∧ clo m = m) ∧ (∀ r ∈ rows, r.1 < 1024 ∧ clo r.1 = r.1) ∧
    (∀ m ∈ flats, m < 1024 ∧ clo m = m) := by decide +kernel

lemma layer2_rel {f : Flat MM → ℝ} (hf : f ∈ layer MM 2) :
    (∀ m ∈ flats, rkt m ≠ 3 → co f m = 0) ∧ ∀ r ∈ rows, co f r.1 = dotR r.2 pv (co f) := by
  have hf' := layer_le 2 hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, hw, hi, rfl⟩ := hf
    obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 hw
    have hi1 : i < 11 := hi i (by simp)
    have hj1 : j < 11 := hi j (by simp)
    refine ⟨fun m hm h3 => ?_, fun r hr => ?_⟩
    · rw [co_hat _ (U3.2.2 m hm).1 (U3.2.2 m hm).2, U1 i hi1 j hj1 m hm h3]; simp
    · rw [co_hat _ (U3.2.1 r hr).1 (U3.2.1 r hr).2, U2 i hi1 j hj1 r hr]
      exact (dotR_cast _ _ _ _ fun p hp => co_hat _ (U3.1 p hp).1 (U3.1 p hp).2).symm
  | zero =>
    have h0 : ∀ m, co 0 m = 0 := by intro m; simp [co]
    exact ⟨fun m _ _ => h0 m, fun r _ => by rw [h0, dotR_zero _ _ _ fun p _ => h0 p]⟩
  | add f g _ _ hf hg =>
    have e : co (f + g) = fun m => co f m + co g m := funext (co_add f g)
    refine ⟨fun m hm h3 => ?_, fun r hr => ?_⟩
    · rw [co_add, hf.1 m hm h3, hg.1 m hm h3, add_zero]
    · rw [e, dotR_add, ← hf.2 r hr, ← hg.2 r hr]
  | smul c f _ hf =>
    have e : co (c • f) = fun m => c * co f m := funext (co_smul c f)
    refine ⟨fun m hm h3 => ?_, fun r hr => ?_⟩
    · rw [co_smul, hf.1 m hm h3, mul_zero]
    · rw [e, dotR_smul, ← hf.2 r hr]

lemma h2_le : h MM 2 ≤ 31 := by
  let ρ : (Flat MM → ℝ) →ₗ[ℝ] (Fin pv.length → ℝ) :=
    { toFun := fun f i => co f (pv.get i)
      map_add' := fun f g => by ext i; exact co_add f g _
      map_smul' := fun c f => by ext i; exact co_smul c f _ }
  have hinj : Function.Injective (ρ.domRestrict (layer MM 2)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h0
    have hp : ∀ m ∈ pv, co f m = 0 := by
      intro m hm
      obtain ⟨i, rfl⟩ := List.get_of_mem hm
      exact congrFun h0 i
    have hrel := layer2_rel hf
    apply Subtype.ext
    apply eq_zero_of_co
    intro m hm hc
    rcases U0 m hm hc with ⟨h3, h⟩ | h | h
    · exact hrel.1 m (by simpa using h) h3
    · exact hp m (by simpa using h)
    · rw [List.contains_iff_mem, List.mem_map] at h
      obtain ⟨r, hr, rfl⟩ := h
      rw [hrel.2 r hr, dotR_zero _ _ _ hp]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at this
  exact this

/-! Lower bound: `32 ≤ h_3`. -/

def Aent (j i : ℕ) : ℤ := wd (sel.getD j []) (qs.getD i 0)
def At (j i : ℕ) : ℤ := (AT.getD j []).getD i 0
def Bt (i k : ℕ) : ℤ := (BI.getD i []).getD k 0

lemma L1 : ∀ j < 32, ∀ i < 32, Aent j i = At j i := by decide +kernel

lemma L2 : ∀ j < 32, ∀ k < 32, sumZ 32 (fun i => At j i * Bt i k) = if j = k then 4320 else 0 := by
  decide +kernel

lemma L3 : ∀ j < 32, (sel.getD j []).length = 3 ∧ (∀ i ∈ sel.getD j [], i < 11) ∧
    qs.getD j 0 < 1024 ∧ clo (qs.getD j 0) = qs.getD j 0 := by decide +kernel

lemma h3_ge : 32 ≤ h MM 3 := by
  have hmem : ∀ j : Fin 32, hat (wd (sel.getD j [])) ∈ layer MM 3 := by
    intro j
    have h := L3 j j.2
    have := wd_mem _ h.2.1
    rwa [h.1] at this
  let v : Fin 32 → layer MM 3 := fun j => ⟨hat (wd (sel.getD j [])), hmem j⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hc' : ∑ j, c j • hat (wd (sel.getD j [])) = 0 := by
      have := congrArg Subtype.val hc
      simpa [v] using this
    have h1 : ∀ i : Fin 32, ∑ j, c j * (At j i : ℝ) = 0 := by
      intro i
      have h := L3 i i.2
      have hco : co (∑ j, c j • hat (wd (sel.getD j []))) (qs.getD i 0) = 0 := by
        rw [hc']; simp [co]
      have hsum : co (∑ j, c j • hat (wd (sel.getD j []))) (qs.getD i 0) =
          ∑ j, c j * co (hat (wd (sel.getD j []))) (qs.getD i 0) := by
        simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
      rw [hsum] at hco
      rw [← hco]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [co_hat _ h.2.2.1 h.2.2.2, ← L1 j j.2 i i.2]
      rfl
    have h2 : ∑ i : Fin 32, (∑ j, c j * (At j i : ℝ)) * (Bt i k : ℝ) = 0 := by
      simp [h1]
    have h3 : ∑ i : Fin 32, (∑ j, c j * (At j i : ℝ)) * (Bt i k : ℝ) = c k * 4320 := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ j : Fin 32, ∑ i : Fin 32, c j * (At j i : ℝ) * (Bt i k : ℝ) =
          c j * (if j = k then 4320 else 0) := by
        intro j
        have h := L2 j j.2 k k.2
        rw [sumZ_eq] at h
        have h' := congrArg (Int.cast : ℤ → ℝ) h
        push_cast at h'
        simp only [mul_assoc]
        rw [← Finset.mul_sum, h']
        simp only [Fin.ext_iff]
      simp only [this]
      simp
    rw [h3] at h2
    simpa using h2
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact this

lemma not_topHeavy : ¬ TopHeavy MM := by
  intro hT
  have h1 := hT 2 (by rw [MM_rank]; norm_num)
  rw [MM_rank] at h1
  have h2 := h2_le
  have h3 := h3_ge
  norm_num at h1
  omega

end OMA.P2608_18519

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18519_c2.main := by
  refine ⟨fun hall => OMA.P2608_18519.not_topHeavy (hall (Fin 10) OMA.P2608_18519.MM OMA.P2608_18519.MM_simple).2,
    OMA.P2608_18519.MM, OMA.P2608_18519.MM_simple, OMA.P2608_18519.MM_rank,
    lt_of_lt_of_le (Nat.lt_succ_of_le OMA.P2608_18519.h2_le) OMA.P2608_18519.h3_ge,
    OMA.P2608_18519.not_topHeavy⟩
