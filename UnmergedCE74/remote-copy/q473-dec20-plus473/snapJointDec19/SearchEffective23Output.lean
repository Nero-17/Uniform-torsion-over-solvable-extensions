import SearchEffective23EvalUse
import SearchEffective23CrossRec
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Primrec

def outputAt (c : Context) (p : List Instr) (k : ℕ) :=
  readRow ((executeRows c p).getD 0 []) k

theorem outputAt_rec : Primrec₂ (fun a : Context × List Instr => outputAt a.1 a.2) :=
  readRow_rec.comp ((list_getD []).comp (executeRows_rec.comp (fst.comp fst) (snd.comp fst))
    (const 0)) snd

abbrev Four := Context × List Instr × List Instr × List Instr × List Instr
def fourTest (a : Four) :=
  crossRows a.1.1 (entry a.1)
    (outputAt a.1 a.2.1) (outputAt a.1 a.2.2.1)
    (outputAt a.1 a.2.2.2.1) (outputAt a.1 a.2.2.2.2)

theorem outputAt_family {α : Type} [Primcodable α] {c : α → Context} {f : α → List Instr}
    (hc : Primrec c) (hf : Primrec f) :
    Primrec₂ (fun a => outputAt (c a) (f a)) := by
  have run : Primrec (fun a => executeRows (c a) (f a)) := executeRows_rec.comp hc hf
  have top : Primrec (fun a => (executeRows (c a) (f a)).getD 0 []) :=
    (list_getD []).comp run (const 0)
  have row : Primrec (fun a : α × ℕ =>
      readRow ((executeRows (c a.1) (f a.1)).getD 0 []) a.2) :=
    readRow_rec.comp (top.comp fst) snd
  exact row.to₂

set_option maxHeartbeats 2000000
private theorem entry_family23 {α : Type} [Primcodable α] {ctx : α → Context}
    (h : Primrec ctx) :
    Primrec₂ (fun a : (α × ℕ) × ℕ => fun j => entry (ctx a.1.1) a.2 j a.1.2) := by
  have tables : Primrec (fun x => (ctx x).2.2.1) := fst.comp (snd.comp (snd.comp h))
  have lookup : Primrec (fun a : ((α × ℕ) × ℕ) × ℕ =>
      (ctx a.1.1.1).2.2.1.getD a.1.1.2 []) :=
    (list_getD []).comp (tables.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))
  exact readRow_rec.comp ((list_getD []).comp lookup (snd.comp fst)) snd

private theorem four_family23 {α : Type} [Primcodable α] {ctx : α → Context}
    {p q r s : α → List Instr} (h : Primrec ctx) (hp : Primrec p) (hq : Primrec q)
    (hr : Primrec r) (hs : Primrec s) :
    Primrec (fun x => crossRows (ctx x).1 (entry (ctx x))
      (outputAt (ctx x) (p x)) (outputAt (ctx x) (q x))
      (outputAt (ctx x) (r x)) (outputAt (ctx x) (s x))) :=
  crossRows_rec23 (α := α) (n := fun x => (ctx x).1) (table := fun x => entry (ctx x))
    (a := fun x => outputAt (ctx x) (p x)) (b := fun x => outputAt (ctx x) (q x))
    (c := fun x => outputAt (ctx x) (r x)) (d := fun x => outputAt (ctx x) (s x))
    (outputAt_family h hp) (outputAt_family h hq) (outputAt_family h hr)
    (outputAt_family h hs) (entry_family23 h) (fst.comp h)

theorem fourTest_rec : Primrec fourTest := by
  unfold fourTest
  exact four_family23 (α := Four) (ctx := fun x => x.1)
    (p := fun x => x.2.1) (q := fun x => x.2.2.1)
    (r := fun x => x.2.2.2.1) (s := fun x => x.2.2.2.2)
    fst (fst.comp snd) (fst.comp (snd.comp snd))
    (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))

#print axioms fourTest_rec
end Q473Plus.Effect.FiniteProof.RationalCode
