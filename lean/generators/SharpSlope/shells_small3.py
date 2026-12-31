import pickle,textwrap
rows,tab=pickle.load(open('small_tab.pkl','rb'))
D='R:/five-valent-volume-gap/lean/SharpSlope/'
w=lambda s:'\n'.join(textwrap.wrap(s.replace(' ','').replace(',',', '),112,initial_indent='  ',subsequent_indent='  '))
T='"The Sharp Slope on Every Fixed-Difference Ray", Section 7.3 (the program `small.py`)'
open(D+'SmallTab.lean','w',encoding='utf8').write('''/-
'''+T+''':
the tables. `rowTabS` has, for `b = 3, …, 42` and `m = 2, …, b - 1`, the largest `a` with the row test.
`exTab` has, for `a = 19, …, 40` and `b = a + 2, a + 4, …`, the interval of the `m` with the polynomial test
that are not in the table `shTab` of the three-spin paper; `(1, 0)` is the empty interval.
-/
import ThreeSpin.ShellsTab

namespace SharpSlope.Small

open ThreeSpin.Sh

def rowTabS : List (List Nat) :=
'''+w(str(rows))+'''

def exTab : List (List (Nat × Nat)) :=
'''+w(str(tab))+'''

/-- the largest `a` in the table of the row tests, or `0` -/
def rowMx (b m : Nat) : Nat := (rowTabS.getD (b - 3) []).getD (m - 2) 0
/-- the interval in the table of the polynomial tests -/
def exIv (a k : Nat) : Nat × Nat := (exTab.getD (a - 19) []).getD k (1, 0)

noncomputable section

/-- the triple `(a, b, m)`, `b = a + 2 + 2 k`, is in one of the tables -/
def covS (a k m : Nat) : Bool :=
  (Nat.ble a (rowMx (a + 2 + 2 * k) m) && Nat.beq (rowMx (a + 2 + 2 * k) m % 2) (a % 2) &&
      Nat.ble (rowMx (a + 2 + 2 * k) m) (a + 2 + 2 * k)) ||
    (Nat.ble 3 m && ((Nat.ble 20 a && Nat.ble (shIv a k).1 m && Nat.ble m (shIv a k).2) ||
      (Nat.ble 19 a && Nat.ble (exIv a k).1 m && Nat.ble m (exIv a k).2)))

/-- the row tests in the table for one `b` -/
def rowsS (b : Nat) : Bool :=
  (List.range (b - 2)).all fun i => Nat.beq (rowMx b (i + 2)) 0 || rowB (rowMx b (i + 2)) b (i + 2)

/-- the polynomial tests in the table for one pair, in pieces of eight values of `m` -/
def exP (a k c : Nat) : Bool :=
  Nat.blt (exIv a k).2 ((exIv a k).1 + 8 * c) || checkA a ((List.range (min 8 ((exIv a k).2 + 1 - ((exIv a k).1 + 8 * c)))).map
    fun i => (a + 2 + 2 * k, (exIv a k).1 + 8 * c + i))

end
end SharpSlope.Small
''')
H='''/-
'''+T+''':
%s, in the kernel.
-/
import SharpSlope.SmallTab
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Notation

namespace SharpSlope.Small

set_option Elab.async false
set_option maxHeartbeats 800000

'''
E='\nend SharpSlope.Small\n'
f=lambda n,d,b: open(D+n+'.lean','w',encoding='utf8').write(H%d+b+E)
f('SmallKernelRow','the cover of all triples and the row tests','''theorem covBool : ((List.range 41).all fun a => (List.range 20).all fun k => Nat.blt 42 (a + 2 + 2 * k) ||
    Nat.beq a 0 || (List.range (a + 2 + 2 * k)).all fun m => Nat.blt m 2 || covS a k m) = true := by
  decide +kernel

theorem covAll {a k m : ℕ} (h1 : 1 ≤ a) (h3 : a + 2 + 2 * k ≤ 42) (h6 : m < a + 2 + 2 * k) (h5 : 2 ≤ m) :
    covS a k m = true := by
  have h := covBool
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h a (by omega) k (by omega) with (h | h) | h
  · have := Nat.le_of_ble_eq_true h; omega
  · omega
  · rcases h m h6 with h | h
    · have := Nat.le_of_ble_eq_true h; omega
    · exact h

theorem rowAll : ∀ b, 3 ≤ b → b ≤ 42 → rowsS b = true := by
  intro b h1 h2
  interval_cases b <;> decide +kernel
''')
for i,(l,h) in enumerate([(19,30),(31,34),(35,40)],1):
    f(f'SmallKernelPoly{i}',f'the polynomial tests for `{l} ≤ a ≤ {h}`','\n'.join(f'''theorem ex{a} : ∀ k < 5, ∀ c < 3, exP {a} k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel
''' for a in range(l,h+1)))
