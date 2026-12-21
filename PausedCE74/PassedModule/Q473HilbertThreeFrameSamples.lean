import Q473HilbertThreeFrameChange

namespace Q473Plus.Effect.Atlas.Query

variable {H k : Type} [AddCommGroup H] [Field k] [DecidableEq k] {m : ℕ}

structure ThreeFrameSample473 (m : ℕ) (k : Type) where
  left : Fin (m+m) → Fin (m+m) → ZMod 3
  right : Fin (m+m) → Fin (m+m) → ZMod 3
  commutator : Fin (m+m) → Fin (m+m) → k

def threeFrameSamplesCheck473
    (first second : torsionPoints 3 H ≃+ (Fin (m+m) → ZMod 3))
    (ζ : k) (samples : List (ThreeFrameSample473 m k)) : Bool :=
  samples.all fun s =>
    threeFrameChangeCheck473 first second s.left s.right s.commutator ζ

variable (first second : torsionPoints 3 H ≃+ (Fin (m+m) → ZMod 3))
    (ζ : k) (primitive : IsPrimitiveRoot ζ 3)
    (samples : List (ThreeFrameSample473 m k))
    (w : torsionPoints 3 H →+ torsionPoints 3 H →+ ZMod 3)
    (liftFormula : ∀ t : Fin samples.length, ∀ i j, (samples.get t).commutator i j =
      (ζ ^ (w (first.symm ((samples.get t).left i))
        (first.symm ((samples.get t).left j))).val)^2)
    (hit : threeFrameSamplesCheck473 first second ζ samples = true)

include primitive liftFormula hit in
theorem threeFrameSamplesRead473 (t : Fin samples.length) :
    (∀ i, first.symm ((samples.get t).left i) = second.symm ((samples.get t).right i)) ∧
    (∀ i j, w (first.symm ((samples.get t).left i))
      (second.symm ((samples.get t).right j)) = symplecticEntry 3 i j) ∧
    ∃ e : (Fin (m+m) → ZMod 3) ≃+ torsionPoints 3 H,
      (∀ i, first (e (Pi.single i 1)) = (samples.get t).left i ∧
        second (e (Pi.single i 1)) = (samples.get t).right i) ∧
      ∀ x y, w (e x) (e y) =
        ∑ i, x i * (∑ j, y j * symplecticEntry 3 i j) := by
  unfold threeFrameSamplesCheck473 at hit
  have checked := List.all_eq_true.mp hit (samples.get t) (List.get_mem samples t)
  obtain ⟨same, matrix, basis⟩ := threeFrameChangeRead473 first second
    (samples.get t).left (samples.get t).right (samples.get t).commutator
    ζ primitive w (liftFormula t) checked
  refine ⟨same, ?_, basis⟩
  intro i j
  rw [same i]
  exact matrix i j

include primitive liftFormula hit in
theorem threeFrameRepeatedRead473 (s t : Fin samples.length)
    (repeated : (samples.get s).left = (samples.get t).left) :
    (samples.get s).right = (samples.get t).right ∧
    (samples.get s).commutator = (samples.get t).commutator ∧
    ∀ i j, w (first.symm ((samples.get s).left i))
      (second.symm ((samples.get t).right j)) = symplecticEntry 3 i j := by
  obtain ⟨hs, _, _⟩ := threeFrameSamplesRead473 first second ζ primitive samples w liftFormula hit s
  obtain ⟨ht, matrix, _⟩ := threeFrameSamplesRead473 first second ζ primitive samples w liftFormula hit t
  refine ⟨?_, ?_, ?_⟩
  · funext i
    apply second.symm.injective
    rw [← hs i, ← ht i, repeated]
  · funext i j
    rw [liftFormula s i j, liftFormula t i j, repeated]
  · intro i j
    rw [repeated]
    exact matrix i j

#print axioms threeFrameSamplesRead473
#print axioms threeFrameRepeatedRead473
end Q473Plus.Effect.Atlas.Query
