import SearchEffective23Table
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Primrec
abbrev Row := List Code
abbrev Matrix := List Row
abbrev Context := ℕ × Row × List Matrix × Matrix
abbrev Instr := ℕ × Code × ℕ
abbrev State := Context × List Row × Instr
def readRow (r : Row) (i : ℕ) := r.getD i ((0,0),0)
def entry (c : Context) (i j k : ℕ) := readRow (((c.2.2.1.getD k []).getD i [])) j
def leftRow (s : State) := s.2.1.getD 1 []
def rightRow (s : State) := s.2.1.getD 0 []
def binaryRow (s : State) (k : ℕ) : Code :=
  if s.2.2.1 = 2 then sub (readRow (leftRow s) k) (readRow (rightRow s) k)
  else if s.2.2.1 = 3 then add (readRow (leftRow s) k) (readRow (rightRow s) k)
  else productRow (readRow (leftRow s)) (readRow (rightRow s)) (entry s.1) s.1.1 k

def advance (c : Context) (stk : List Row) (op : Instr) : List Row :=
  if op.1 = 0 then (List.range c.1).map (fun k => mul op.2.1 (readRow c.2.1 k)) :: stk
  else if op.1 = 1 then (c.2.2.2.getD op.2.2 []) :: stk
  else (List.range c.1).map (binaryRow (c,stk,op)) :: stk.tail.tail

def executeRows (c : Context) (p : List Instr) := p.foldl (advance c) []

set_option maxHeartbeats 1500000
theorem readRow_rec : Primrec₂ readRow := list_getD _
theorem leftRow_rec : Primrec leftRow := (list_getD []).comp (fst.comp snd) (const 1)
theorem rightRow_rec : Primrec rightRow := (list_getD []).comp (fst.comp snd) (const 0)

theorem entry_rec :
    Primrec₂ (fun a : (State × ℕ) × ℕ => fun j => entry a.1.1.1 a.2 j a.1.2) := by
  have lookup : Primrec (fun a : ((State × ℕ) × ℕ) × ℕ =>
      a.1.1.1.1.2.2.1.getD a.1.1.2 []) :=
    (list_getD []).comp ((fst.comp (snd.comp snd)).comp (fst.comp (fst.comp (fst.comp fst))))
      (snd.comp (fst.comp fst))
  exact readRow_rec.comp ((list_getD []).comp lookup (snd.comp fst)) snd

theorem binaryRow_rec : Primrec₂ binaryRow := by
  have xl : Primrec (fun a : State × ℕ => readRow (leftRow a.1) a.2) :=
    readRow_rec.comp (leftRow_rec.comp fst) snd
  have yr : Primrec (fun a : State × ℕ => readRow (rightRow a.1) a.2) :=
    readRow_rec.comp (rightRow_rec.comp fst) snd
  have tag : Primrec (fun a : State × ℕ => a.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have prod := (productRow_rec (α := State) (x := fun a => readRow (leftRow a))
    (y := fun a => readRow (rightRow a)) (table := fun a => entry a.1)
    (n := fun a => a.1.1) xl.to₂ yr.to₂ entry_rec (fst.comp fst)).1
  exact Primrec.ite (Primrec.eq.comp tag (const 2)) (sub_rec.comp xl yr)
    (Primrec.ite (Primrec.eq.comp tag (const 3)) (add_rec.comp xl yr) (prod.comp fst snd))

theorem advance_rec : Primrec (fun s : State => advance s.1 s.2.1 s.2.2) := by
  have tag : Primrec (fun s : State => s.2.2.1) := fst.comp (snd.comp snd)
  have stk : Primrec (fun s : State => s.2.1) := fst.comp snd
  have idx : Primrec (fun s : State => List.range s.1.1) := list_range.comp (fst.comp fst)
  have cst : Primrec (fun s : State × ℕ => mul s.1.2.2.2.1 (readRow s.1.1.2.1 s.2)) :=
    mul_rec.comp (fst.comp (snd.comp (snd.comp (snd.comp fst))))
      (readRow_rec.comp (fst.comp (snd.comp (fst.comp fst))) snd)
  have varRow : Primrec (fun s : State => s.1.2.2.2.getD s.2.2.2.2 []) :=
    (list_getD []).comp (snd.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp snd)))
  exact Primrec.ite (Primrec.eq.comp tag (const 0)) (list_cons.comp (list_map idx cst.to₂) stk)
    (Primrec.ite (Primrec.eq.comp tag (const 1)) (list_cons.comp varRow stk)
      (list_cons.comp (list_map idx binaryRow_rec) (list_tail.comp (list_tail.comp stk))))

theorem executeRows_rec : Primrec₂ executeRows :=
  list_foldl (h := fun a : Context × List Instr => fun p : List Row × Instr =>
    advance a.1 p.1 p.2) snd (const []) (advance_rec.comp ((fst.comp fst).pair snd)).to₂

#print axioms executeRows_rec
end Q473Plus.Effect.FiniteProof.RationalCode
