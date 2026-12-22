import SearchLift21Coords
import SearchRootWideInstances
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Payload Leaf19
set_option synthInstance.maxSize 5000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (z t))

abbrev Pair21 (s n : ℕ) := List (EquationCode (Fin s ⊕ Fin n)) ×
  List (EquationCode (Fin s ⊕ Fin n))

abbrev Code21 (s p : ℕ) := Σ m : ℕ, ℕ × Pair21 (s+(m+1)) p ×
  Pair21 (m+1) s × Pair21 (m+1) (s+p)

def extraBase (x : WidthKey I D) (n : ℕ) :
    Fin (bSize x + n) ≃ baseIndex x ⊕ Fin n :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (bEquiv x).symm (Equiv.refl _))

def tests21 (x : WidthKey I D) (a : wideTables J x)
    (u : Code21 (bSize x) (pSize J e x)) : List (Query (F a.1) Empty) :=
  let c := layerCoeff F cs f N a.1
  let i := fullEquiv J e x
  let j := (bEquiv x).symm
  let dst := u.2.2.1
  let l := u.2.2.2.1
  let g := u.2.2.2.2
  liftTests u.2.1 (rowsAt c a.2.1 a.2.2 i)
    (rowsAt c l.1 l.2 id) (fun v => i (.inl (j v))) (rowsAt c g.1 g.2 id)
    (rowsAt c dst.1 dst.2 (targetIndex i (extraBase x (u.1+1)) (pEquiv J e x).symm))

def out21 (x : WidthKey I D) (a : wideTables J x)
    (u : Code21 (bSize x) (pSize J e x)) : ℕ × wideNode J D :=
  (u.2.1, ⟨.inr (bSize x + (u.1+1),pSize J e x),a.1,u.2.2.1⟩)

def read21 (a : wideNode J D) (k : ℕ) : Option (ℕ × wideNode J D) :=
  (Encodable.decode (α := Code21 (bSize a.1) (pSize J e a.1)) k).bind fun u =>
    if (tests21 J F cs f N e a.1 a.2 u).all
        (fieldDecision decideAtlas (z a.2.1) (P a.2.1) (rep a.2.1)) then
      some (out21 J e a.1 a.2 u) else none

theorem read21_sound [∀ i, DecidableEq (J i)] (a : wideNode J D) (k d : ℕ) (b : wideNode J D)
    (h : read21 J F cs f N e z P rep a k = some (d,b)) :
    Branches19Tables (wideOccurs J F cs f N) a d b := by
  obtain ⟨x,v⟩ := a
  unfold read21 at h
  obtain ⟨u,_,hu⟩ := Option.bind_eq_some_iff.mp h
  split at hu
  · rename_i yes
    have eq := Option.some.inj hu
    suffices hb : Branches19Tables (wideOccurs J F cs f N) ⟨x,v⟩
        (out21 J e x v u).1 (out21 J e x v u).2 by
      rw [eq] at hb
      exact hb
    letI := baseIndexDecidableEq x
    letI := pointIndexDecidableEq J x
    letI : Fintype (pointIndex J x) := Fintype.ofEquiv _ (pEquiv J e x).symm
    letI := Encodable.ofCountable (pointIndex J x → F v.1)
    let Y := Fin (u.1+1) → F v.1
    letI : Encodable Y := Encodable.ofCountable _
    letI := baseIndexDecidableEq (I := I) (D := D) (.inr (bSize x + (u.1+1),pSize J e x))
    letI := pointIndexDecidableEq J (D := D) (.inr (bSize x + (u.1+1),pSize J e x))
    obtain ⟨w',hw⟩ := Function.Embedding.schroeder_bernstein
      (show Function.Injective (fun n : ℕ => fun _ : Fin (u.1+1) => (n : F v.1)) from
        fun _ _ he => Nat.cast_injective (congrFun he 0))
      (show Function.Injective (Encodable.encode : Y → ℕ) from Encodable.encode_injective)
    let w := Equiv.ofBijective w' hw
    exact wideRows J F cs f N x (.inr (bSize x + (u.1+1),pSize J e x)) v.1
      v.2.1 v.2.2 u.2.2.1.1 u.2.2.1.2 w u.2.1 (extraBase x (u.1+1))
      (pEquiv J e x).symm (fullEquiv J e x) (bEquiv x).symm
      u.2.2.2.1.1 u.2.2.2.1.2 u.2.2.2.2.1 u.2.2.2.2.2
      (fun q hq => (fieldDecision_correct decideAtlas (z v.1) (P v.1) (rep v.1)
        decideAtlas_correct q).mp (List.all_eq_true.mp yes q hq))
  · contradiction
#print axioms read21_sound
end Q473Plus.Effect.FiniteProof.Lift19
