import Q473HilbertOrderedThreeBasis

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload

variable {H k : Type} [AddCommGroup H] [Field k] [DecidableEq k] {m : ℕ}

/-- Compare column codes after transporting the first list into the second frame. -/
def threeFrameChangeCheck473
    (first second : torsionPoints 3 H ≃+ (Fin (m+m) → ZMod 3))
    (left right : Fin (m+m) → Fin (m+m) → ZMod 3)
    (commutator : Fin (m+m) → Fin (m+m) → k) (ζ : k) : Bool :=
  orderedMarkCheck473 (fun i => first.symm.trans second (left i)) right
    commutator (fun i j => (standardPowers ζ 3 i j)^2)

theorem threeFrameChangeRead473
    (first second : torsionPoints 3 H ≃+ (Fin (m+m) → ZMod 3))
    (left right : Fin (m+m) → Fin (m+m) → ZMod 3)
    (commutator : Fin (m+m) → Fin (m+m) → k) (ζ : k)
    (primitive : IsPrimitiveRoot ζ 3)
    (w : torsionPoints 3 H →+ torsionPoints 3 H →+ ZMod 3)
    (liftFormula : ∀ i j, commutator i j =
      (ζ ^ (w (first.symm (left i)) (first.symm (left j))).val)^2)
    (hit : threeFrameChangeCheck473 first second left right commutator ζ = true) :
    (∀ i, first.symm (left i) = second.symm (right i)) ∧
    (∀ i j, w (second.symm (right i)) (second.symm (right j)) = symplecticEntry 3 i j) ∧
    ∃ e : (Fin (m+m) → ZMod 3) ≃+ torsionPoints 3 H,
      (∀ i, first (e (Pi.single i 1)) = left i ∧ second (e (Pi.single i 1)) = right i) ∧
      ∀ x y, w (e x) (e y) =
        ∑ i, x i * (∑ j, y j * symplecticEntry 3 i j) := by
  have checked : orderedThreeBasisCheck473 second (fun i => first.symm (left i))
      (fun i => second.symm (right i)) commutator ζ = true := by
    unfold threeFrameChangeCheck473 at hit
    unfold orderedThreeBasisCheck473
    simpa only [AddEquiv.apply_symm_apply] using hit
  obtain ⟨same, e, basis, form⟩ := orderedThreeBasisRead473 second
    (fun i => first.symm (left i)) (fun i => second.symm (right i))
    commutator ζ primitive w liftFormula checked
  have agree (i : Fin (m+m)) : first.symm (left i) = second.symm (right i) :=
    congrFun same i
  refine ⟨agree, ?_, e, ?_, form⟩
  · intro i j
    rw [← basis i, ← basis j, form]
    simp [Pi.single_apply]
  · intro i
    rw [basis i]
    exact ⟨by rw [← agree i, first.apply_symm_apply], second.apply_symm_apply _⟩

#print axioms threeFrameChangeRead473
end Q473Plus.Effect.Atlas.Query
