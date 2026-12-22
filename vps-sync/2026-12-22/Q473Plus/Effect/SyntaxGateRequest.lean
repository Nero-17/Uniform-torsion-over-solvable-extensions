import Q473Plus.Effect.PresentedGateRequest
import Q473Plus.Effect.SyntaxEquality
namespace Q473Plus.Effect.Payload
open Atlas
variable {L R : Type} [Field L] [Encodable L] [DecidableEq L]
  [CommRing R] [Algebra L R] [IsReduced R] {d p : ℕ}

def syntaxAssignment (eqs : List (Formula L (Fin d)))
    (F : List (Formula L (Fin p))) (ok : HasPresentation F)
    (G : Fin d → Formula L (Fin p)) : Bool :=
  eqs.all fun q => syntaxEquality F ok (q.substitute G) (.coeff 0)

theorem syntaxAssignment_eq (eqs : List (Formula L (Fin d)))
    (y : Fin p → R) (F : List (Formula L (Fin p))) (rel : relations y F)
    (ok : HasPresentation F) :
    syntaxAssignment eqs F ok = presentedAssignment eqs y F rel := by
  funext G
  simp only [syntaxAssignment,presentedAssignment,syntaxEquality_eq y F rel ok]

namespace GeometricFamily.Ranked.ChildTags
variable {S J : Type} [Field S] [Algebra L S] [DecidableEq S]
    [Fintype J] [Encodable J] {l : ℕ}
    (A : J → Subalgebra L S) (enumS : ℕ → S) (enumA : ∀ j, ℕ → A j)
    (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (solve : Query L Empty → Bool)
    (eqs : List (Formula L (Fin d))) (y : Fin p → R) (F : List (Formula L (Fin p)))
    (rel : relations y F) (ok : HasPresentation F)
    (emit : SectionWitness A l → (Fin d → Formula L (Fin p)) → RawRequest)

def syntaxMapGate (G : Fin d → Formula L (Fin p)) (q : Formula L (Fin d)) : Bool :=
  syntaxAssignment eqs F ok G && genericTest solve eqs (projectedChart F G) (true,q)

theorem syntaxMapGate_eq :
    syntaxMapGate solve eqs F ok = presentedMapGate solve eqs y F rel := by
  funext G q
  unfold syntaxMapGate presentedMapGate
  rw [syntaxAssignment_eq eqs y F rel ok]

def syntaxGateRequest (code : ℕ) : Option RawRequest := do
  let (v,G,q) ← Encodable.decode (α := PlanDigits L d p) code
  let w ← sectionDecode A enumS enumA l v
  if witnessGate A h t H w && syntaxMapGate solve eqs F ok G q then some (emit w G) else none

theorem syntaxGateRequest_eq :
    syntaxGateRequest A enumS enumA h t H solve eqs F ok emit =
      presentedGateRequest A enumS enumA h t H solve eqs y F rel emit := by
  funext code
  unfold syntaxGateRequest presentedGateRequest
  rw [syntaxMapGate_eq solve eqs y F rel ok]

end GeometricFamily.Ranked.ChildTags
end Q473Plus.Effect.Payload
