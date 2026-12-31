import pickle,textwrap
b0,rt,st=pickle.load(open('tab.pkl','rb'))
w=lambda s:'\n'.join(textwrap.wrap(s.replace(' ','').replace(',',', '),118,initial_indent='  ',subsequent_indent='  '))
out='''/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the tables of the finite calculation,
and the checker that covers all candidates by the tests. `b0Tab` has, for the smallest doubled spin
`a = 1, …, 40`, a value of `b` from which on the ratio test holds for all `3 ≤ m < 800`; `rowTab` has,
for `b = 12, …, 86` and `m = 3, 4, …`, the largest `a` with the row test; `shTab` has, for `a = 20, …, 40`
and `b = a + 2, a + 4, …`, the interval of the `m` with the polynomial test.
-/
import ThreeSpin.ShellsCode

namespace ThreeSpin.Sh

'''
out+='def b0Tab : List Nat :=\n'+w(str(b0))+'\n\n'
out+='def rowTab : List (List Nat) :=\n'+w(str(rt))+'\n\n'
out+='def shTab : List (List (Nat × Nat)) :=\n'+w(str(st))+'\n'
out+='''
/-- the largest `a` in the table of the row tests, or `0` -/
def rowMax (b m : Nat) : Nat := (rowTab.getD (b - 12) []).getD (m - 3) 0
/-- the interval in the table of the polynomial tests -/
def shIv (a k : Nat) : Nat × Nat := (shTab.getD (a - 20) []).getD k (1, 0)

noncomputable section
def momB (a b c : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.mul 4 (Nat.mul c c)) (Nat.mul (5 * (b - a) - 2) (Nat.add (2 * (a * (a + 2))) (2 * (b * (b + 2))))))
    (Nat.mul (5 * (b - a) - 2) (Nat.mul c (c + 2)))
def wedB (m W0 Wa : Nat) : Bool := Nat.ble (Nat.mul 2 W0) (Nat.mul (Nat.mul 3 m) Wa)

/-- `n` values of `m`, upwards, with the running products `W0 = rWn b 0 m`, `Wa = rWn b a m` -/
def loopM (a b : Nat) (test : Nat → Nat → Nat → Bool) (n : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ => true) (fun _ ih m W0 Wa =>
    cond (test m W0 Wa)
      (fN (Nat.mul (Nat.add b (Nat.mul 2 (Nat.succ m))) (Nat.add b (Nat.mul 2 (Nat.succ m)))) fun c =>
        fN (Nat.mul W0 c) fun W0 => fN (Nat.mul Wa (Nat.sub c (Nat.mul a a))) fun Wa => ih (Nat.succ m) W0 Wa) false) n

/-- all candidates `(a, b, m)` with `b = a + 2 + 2 k` -/
def covB (a k : Nat) : Bool :=
  let b := a + 2 + 2 * k
  loopM a b (fun m W0 Wa => wedB m W0 Wa || (momB a b (b + 2 * m) ||
    ((Nat.ble a (rowMax b m) && Nat.beq (rowMax b m % 2) (a % 2) && Nat.ble (rowMax b m) b) ||
      (Nat.ble 20 a && Nat.ble (shIv a k).1 m && Nat.ble m (shIv a k).2)))) (b - 3) 3 (rWn b 0 3) (rWn b a 3)

/-- all candidates with the smallest spin `a` -/
def covA (a : Nat) : Bool :=
  let b0 := b0Tab.getD (a - 1) 0
  Nat.beq (b0 % 2) (a % 2) && Nat.ble (a + 2) b0 &&
    loopM a b0 wedB 797 3 (rWn b0 0 3) (rWn b0 a 3) &&
      (List.range ((b0 - (a + 2)) / 2)).all fun k => covB a k

/-- the row test for all `y` with `|y| ≤ a` -/
def rowB (a b m : Nat) : Bool :=
  fLN ((List.range (b + 1)).map fun i => rWn b (absd (2 * i) b) m) fun W =>
  fLN ((List.range (2 * b + 1)).map fun t => inv (absd t b)) fun M =>
  rows W (Nat.mul (64 * (2 * m + 1)) (Nat.pow 2 64)) (a + 1) (M.drop ((b - a) / 2)) (W.drop ((b - a) / 2))

/-- the row tests in the table for one `b` -/
def rowsB (b : Nat) : Bool :=
  (List.range (rowTab.getD (b - 12) []).length).all fun i =>
    Nat.beq (rowMax b (i + 3)) 0 || rowB (rowMax b (i + 3)) b (i + 3)

/-- the polynomial tests in the table for one pair, in pieces of eight values of `m` -/
def shP (a k c : Nat) : Bool :=
  Nat.blt (shIv a k).2 ((shIv a k).1 + 8 * c) || checkA a ((List.range (min 8 ((shIv a k).2 + 1 - ((shIv a k).1 + 8 * c)))).map
    fun i => (a + 2 + 2 * k, (shIv a k).1 + 8 * c + i))
end
end ThreeSpin.Sh
'''
open('R:/five-valent-volume-gap/lean/ThreeSpin/ShellsTab.lean','w',encoding='utf8').write(out)
