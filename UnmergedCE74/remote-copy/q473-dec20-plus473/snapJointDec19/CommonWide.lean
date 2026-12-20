import CommonCheckedLayer
namespace Q473Plus.Effect.FiniteProof
open Extend19
variable {I : Type} (J : I → Type) {D : ℕ}

abbrev WidthKey (I : Type) (D : ℕ) := (I × Fin D) ⊕ (ℕ × ℕ)
def baseIndex : WidthKey I D → Type
  | .inl x => Fin (x.2.val + 1)
  | .inr w => Fin w.1
def pointIndex : WidthKey I D → Type
  | .inl x => J x.1 × Fin (x.2.val + 1)
  | .inr w => Fin w.2

abbrev wideTables (x : WidthKey I D) :=
  ℕ × List (EquationCode (baseIndex x ⊕ pointIndex J x)) ×
    List (EquationCode (baseIndex x ⊕ pointIndex J x))
abbrev wideNode (D : ℕ) := Σ x : WidthKey I D, wideTables J x

def wideStart (a : InputNode J D) : wideNode J D := ⟨.inl a.1,0,a.2⟩

variable (F : ℕ → Type) [∀ n, Field (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
def wideLocal (x : WidthKey I D) : wideTables J x → ℕ → Prop :=
  layerOccurs (fun a : wideTables J x => a.2.1) (fun a => a.2.2) F cs f N Prod.fst

def wideOccurs (a : wideNode J D) := wideLocal J F cs f N a.1 a.2

theorem wideStartSound (c : ℕ → F 0) (h : cs 0 = scalarValue c)
    (a : InputNode J D) (m : ℕ) (ha : rootTableOccurs J (scalarValue c) a m) :
    wideOccurs J F cs f N (wideStart J a) m := by
  rw [← h] at ha
  exact ha

#print axioms wideStartSound
end Q473Plus.Effect.FiniteProof