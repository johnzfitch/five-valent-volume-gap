D='R:/five-valent-volume-gap/lean/ThreeSpin/'
H='''/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the finite calculation in the kernel,
%s.
-/
import ThreeSpin.ShellsTab
import Mathlib.Tactic.IntervalCases

namespace ThreeSpin.Sh

set_option Elab.async false
set_option maxHeartbeats 800000

'''
E='\nend ThreeSpin.Sh\n'
def w(n,d,b): open(D+n+'.lean','w',encoding='utf8').write(H%d+b+E)
w('ShellsKernelCover','the cover of all candidates by the tests','''theorem cov : ∀ a, 1 ≤ a → a ≤ 40 → covA a = true := by
  intro a h1 h2
  interval_cases a <;> decide +kernel
''')
w('ShellsKernelRow1','the row tests for `b ≤ 60`','''theorem row1 : ∀ b, 12 ≤ b → b ≤ 60 → rowsB b = true := by
  intro b h1 h2
  interval_cases b <;> decide +kernel
''')
w('ShellsKernelRow2','the row tests for `61 ≤ b ≤ 86`','''theorem row2 : ∀ b, 61 ≤ b → b ≤ 86 → rowsB b = true := by
  intro b h1 h2
  interval_cases b <;> decide +kernel
''')
G=[(20,28),(29,32),(33,35),(36,37),(38,38),(39,39),(40,40)]
for i,(l,h) in enumerate(G,1):
    b='\n'.join(f'''theorem sh{a} : ∀ k < 7, ∀ c < 5, shP {a} k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel
''' for a in range(l,h+1))
    w(f'ShellsKernelPoly{i}',f'the polynomial tests for `{l} ≤ a ≤ {h}`',b)
