import Q473HilbertOrbitMarkedDescent
import HilbertReal24FrameGlue

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem hilbert_frame_marked_descent473
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (H : FineHilbertRepresentation q)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid)
    {A : Scheme.{0}} (h : A ⟶ Y) [IsSeparated h] (zero : Y ⟶ A) (hz : zero ≫ h = 𝟙 Y)
    (m : ∀ i, Option (Fin r) → (U.X i ⟶ A))
    (hOver : ∀ i k, m i k ≫ h = H.maps U p families i)
    (origin : ∀ i, m i none = H.maps U p families i ≫ zero)
    (decode : ∀ (F : Type) [Field F] [IsAlgClosed F], (Fin n → F) → Fin r → (Spec (.of F) ⟶ A))
    (readback : ∀ (F : Type) [Field F] [IsAlgClosed F] (i : U.I₀)
      (x : Spec (.of F) ⟶ U.X i) (k : Fin r),
      x ≫ m i (some k) = decode F ((data F).read i x) k)
    (invariant : ∀ (F : Type) [Field F] [IsAlgClosed F] (v w : Fin n → F),
      Query.holds (data F).c orbit (Sum.elim v w) → ∀ k, decode F v k = decode F w k) :
    ∃! g : X ⟶ Y, ((∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p) ∧
      ∃! M : Option (Fin r) → (X ⟶ A),
        (∀ i k, U.f i ≫ M k = m i k) ∧ (∀ k, M k ≫ h = g) ∧ M none = g ≫ zero := by
  refine hilbert_orbit_marked_descent473 p q H families data valid classes h zero hz m hOver origin ?_
  intro i j k
  letI := hilbert_overlap_reduced U i j
  refine hilbertPointEquality h _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, hOver, hOver]
    exact hilbert_orbit_overlap473 p q H families data valid classes i j
  · intro F _ _ z
    rw [← Category.assoc, ← Category.assoc, readback, readback]
    refine invariant F _ _ ?_ k
    let D := data F
    exact hilbert_real24_transition u U D.c orbit D.V D.sections D.encode
      D.invariant D.act i j _ _ (by rw [Category.assoc, Category.assoc, pullback.condition])
        (D.frame i _) (D.frame j _)

#print axioms hilbert_frame_marked_descent473
end Q473Plus.Effect.Payload

