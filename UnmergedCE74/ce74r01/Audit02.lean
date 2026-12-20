import B1224

namespace Q473Plus.Effect.Payload.HilbertReal24ClassOrbit
open CategoryTheory AlgebraicGeometry Atlas

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {D : HilbertReal24Frames u U F R n r orbit} {f : ∀ i, U.X i ⟶ Y}
    {valid : Query R (Fin n)} (C : HilbertReal24ClassOrbit D f valid)

include C in
theorem validOrbitEquivalence1224 :
    Equivalence (fun z w : {z : Fin n → F // Query.holds D.c valid z} =>
      Query.holds D.c orbit (Sum.elim z.val w.val)) := by
  constructor
  · intro z
    exact (C.orbit_iff_point1224 z z).mpr rfl
  · intro z w h
    exact (C.orbit_iff_point1224 w z).mpr (C.reflectPoint z w h).symm
  · intro z w v h k
    exact (C.orbit_iff_point1224 z v).mpr
      ((C.reflectPoint z w h).trans (C.reflectPoint w v k))

def validOrbitSetoid1224 :
    Setoid {z : Fin n → F // Query.holds D.c valid z} where
  r z w := Query.holds D.c orbit (Sum.elim z.val w.val)
  iseqv := validOrbitEquivalence1224 C

def classifyOrbit1224 : Quotient (validOrbitSetoid1224 C) → (Spec (.of F) ⟶ Y) :=
  Quotient.lift C.point (fun z w h => C.reflectPoint z w h)

theorem classifyOrbit1224_injective :
    Function.Injective (classifyOrbit1224 C) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro z w h
  exact Quotient.sound ((C.orbit_iff_point1224 z w).mpr h)

theorem chartOrbit1224 (i : U.I₀) (x : Spec (.of F) ⟶ U.X i) :
    classifyOrbit1224 C (Quotient.mk _ ⟨D.read i x, C.legal i x⟩) = x ≫ f i :=
  C.localClass i x

end Q473Plus.Effect.Payload.HilbertReal24ClassOrbit
