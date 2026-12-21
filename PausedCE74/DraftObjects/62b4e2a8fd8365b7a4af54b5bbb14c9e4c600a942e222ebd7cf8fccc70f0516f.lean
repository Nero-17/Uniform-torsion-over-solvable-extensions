import Audit02

namespace Q473Plus.Effect.Payload.HilbertReal24ClassOrbit
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {D : HilbertReal24Frames u U F R n r orbit} {f : ∀ i, U.X i ⟶ Y}
    {valid : Query R (Fin n)} (C : HilbertReal24ClassOrbit D f valid)

attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

noncomputable def localOrbit1224 (i : U.I₀) (x : Spec (.of F) ⟶ U.X i) :
    Quotient (validOrbitSetoid1224 C) :=
  Quotient.mk _ ⟨D.read i x, C.legal i x⟩

theorem localOrbit1224_overlap (i j : U.I₀)
    (x : Spec (.of F) ⟶ U.X i) (y : Spec (.of F) ⟶ U.X j)
    (h : x ≫ U.f i = y ≫ U.f j) :
    localOrbit1224 C i x = localOrbit1224 C j y := by
  unfold localOrbit1224
  apply Quotient.sound
  exact hilbert_real24_transition u U D.c orbit D.V D.sections D.encode
    D.invariant D.act i j x y h (D.frame i x) (D.frame j y)

theorem localOrbit1224_iff (i j : U.I₀)
    (x : Spec (.of F) ⟶ U.X i) (y : Spec (.of F) ⟶ U.X j) :
    localOrbit1224 C i x = localOrbit1224 C j y ↔ x ≫ f i = y ≫ f j := by
  rw [← chartOrbit1224 C i x, ← chartOrbit1224 C j y]
  exact (classifyOrbit1224_injective C).eq_iff.symm

theorem localOrbit1224_compatible (i j : U.I₀)
    (x : Spec (.of F) ⟶ U.X i) (y : Spec (.of F) ⟶ U.X j)
    (h : x ≫ U.f i = y ≫ U.f j) (C' : HilbertReal24ClassOrbit D f valid) :
    x ≫ f i = y ≫ f j :=
  (localOrbit1224_iff C' i j x y).mp (localOrbit1224_overlap C' i j x y h)

end Q473Plus.Effect.Payload.HilbertReal24ClassOrbit
