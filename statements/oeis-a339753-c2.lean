-- corrects: oeis-a339753
import Mathlib

/-!
# OEIS A339753 的第 494 项与字母 a 的全部命中位置

原题见 https://oeis.org/A339753 ，作者 Claudio Meller 和 Hans Havermann。

从小到大枚举小于 10^18 的整数。按条目中的 “one hundred eight” 采用美式
短级差命名法，不读 “and”。只计字母，忽略空格和连字符。下标 0 放空词，
因此第一个字母来自 one。同一个数即使有多个字母命中，也只占一个序号。
-/

namespace OMA.S_oeis_a339753_c2

/-- 按顺序表示一列数词。blank 含一个空词，join 连接两列，prepend 给每个词加前缀。 -/
inductive Book where
  | blank
  | join (a b : Book)
  | prepend (w : List Char) (a : Book)

def Book.names : Book → List (List Char)
  | .blank => [[]]
  | .join a b => a.names ++ b.names
  | .prepend w a => a.names.map (w ++ ·)

open Book

/-- 九个前缀依次与 b 中的每个后缀组合。 -/
def nine (b : Book) (a c d e f g h i j : List Char) : Book :=
  join (join (join (prepend a b) (prepend c b)) (join (prepend d b) (prepend e b)))
    (join (join (prepend f b) (prepend g b))
      (join (prepend h b) (join (prepend i b) (prepend j b))))

def units (b : Book) : Book :=
  nine b ['o', 'n', 'e'] ['t', 'w', 'o'] ['t', 'h', 'r', 'e', 'e']
    ['f', 'o', 'u', 'r'] ['f', 'i', 'v', 'e']
    ['s', 'i', 'x']
    ['s', 'e', 'v', 'e', 'n'] ['e', 'i', 'g', 'h', 't'] ['n', 'i', 'n', 'e']

def belowHundred (b : Book) : Book :=
  let d := join b (units b)
  let teens := join (prepend ['t', 'e', 'n'] b)
    (nine b ['e', 'l', 'e', 'v', 'e', 'n'] ['t', 'w', 'e', 'l', 'v', 'e']
      ['t', 'h', 'i', 'r', 't', 'e', 'e', 'n'] ['f', 'o', 'u', 'r', 't', 'e', 'e', 'n']
      ['f', 'i', 'f', 't', 'e', 'e', 'n'] ['s', 'i', 'x', 't', 'e', 'e', 'n']
      ['s', 'e', 'v', 'e', 'n', 't', 'e', 'e', 'n'] ['e', 'i', 'g', 'h', 't', 'e', 'e', 'n']
      ['n', 'i', 'n', 'e', 't', 'e', 'e', 'n'])
  let decades := join
    (join (join (prepend ['t', 'w', 'e', 'n', 't', 'y'] d) (prepend ['t', 'h', 'i', 'r', 't', 'y'] d))
      (join (prepend ['f', 'o', 'r', 't', 'y'] d) (prepend ['f', 'i', 'f', 't', 'y'] d)))
    (join (join (prepend ['s', 'i', 'x', 't', 'y'] d) (prepend ['s', 'e', 'v', 'e', 'n', 't', 'y'] d))
      (join (prepend ['e', 'i', 'g', 'h', 't', 'y'] d) (prepend ['n', 'i', 'n', 'e', 't', 'y'] d)))
  join (units b) (join teens decades)

/-- 三位一组。零组略去量级词，随后依次是 1 至 99 和 100 至 999。
每种取值都遍历低位各组的所有组合。 -/
def group (scale : List Char) (lower : Book) : Book :=
  let b := prepend scale lower
  let small := belowHundred b
  join lower (join small (units (prepend ['h', 'u', 'n', 'd', 'r', 'e', 'd'] (join b small))))

def english : Book :=
  group ['q', 'u', 'a', 'd', 'r', 'i', 'l', 'l', 'i', 'o', 'n']
    (group ['t', 'r', 'i', 'l', 'l', 'i', 'o', 'n']
    (group ['b', 'i', 'l', 'l', 'i', 'o', 'n']
   
    (group ['m', 'i', 'l', 'l', 'i', 'o', 'n']
    (group ['t', 'h', 'o', 'u', 's', 'a', 'n', 'd']
    (group [] blank)))))

/-- 读第 i 个数词前，指定字母已出现 k 次。当前词中的 m 次出现
依次编号为 k+1 到 k+m，检查其中是否有第 i 次。 -/
def scan : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | m :: ms, i, k =>
    let later := scan ms (i+1) (k+m)
    if k < i ∧ i ≤ k+m then i :: later else later

/-- 对于除以 10^18 后的每个正商，先读高位部分，再依次读全部低位组合。
高位部分允许为任意有限列，因此结论不依赖更高量级的命名方式。 -/
def continuation (higher : List (List Char)) : List (List Char) :=
  higher.flatMap fun w => english.names.map (w ++ ·)

def positions (higher : List (List Char)) (c : Char) : List ℕ :=
  scan ((english.names ++ continuation higher).map (fun w => w.count c)) 0 0

def alphabet : List Char :=
  ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm',
   'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z']

def terms (higher : List (List Char)) : Finset ℕ :=
  (alphabet.flatMap (positions higher)).toFinset

/-- 首个 a 命中之前恰有 493 项。从该处到 10^18 之前一共只有两项，
且无论怎样继续添加高位组，a 都不会再次命中。 -/
theorem main :
    english.names.length = 10^18 ∧
    ∀ higher : List (List Char),
      positions higher 'a' = [1001001001001998, 1001001001001999] ∧
      ((terms higher).filter (· < 1001001001001998)).card = 493 ∧
      (terms higher).filter (fun n => 1001001001001998 ≤ n ∧ n < 10^18) =
        {1001001001001998, 1001001001001999} := by sorry

end OMA.S_oeis_a339753_c2
