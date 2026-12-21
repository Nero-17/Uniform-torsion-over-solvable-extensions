import Q473HilbertFrameResidue

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open AlgebraicGeometry CategoryTheory

theorem frameOpenRebase473 {S : Scheme.{0}} {W : S.Opens} {r : ℕ}
    (s t : Fin r → Γ(S,W))
    (change : ∀ (x : S) (_ : x ∈ W),
      (Fin r → IsLocalRing.ResidueField (S.presheaf.stalk x)) ≃ₗ[
        IsLocalRing.ResidueField (S.presheaf.stalk x)]
        (Fin r → IsLocalRing.ResidueField (S.presheaf.stalk x)))
    (compat : ∀ x (hx : x ∈ W),
      change x hx (fun j => IsLocalRing.residue _ (S.presheaf.germ W x hx (s j))) =
        (fun j => IsLocalRing.residue _ (S.presheaf.germ W x hx (t j)))) :
    (⨆ j, S.basicOpen (s j)) = (⨆ j, S.basicOpen (t j)) := by
  have test (f : Fin r → Γ(S,W)) (x : S) (hx : x ∈ W) :
      x ∈ (⨆ j, S.basicOpen (f j)) ↔
        (fun j => IsLocalRing.residue _ (S.presheaf.germ W x hx (f j))) ≠ 0 := by
    rw [TopologicalSpace.Opens.mem_iSup]
    constructor
    · rintro ⟨j,hj⟩ he
      exact (frameResidue473 (f j) x hx).mp hj (congrFun he j)
    · intro hn
      by_contra h
      apply hn
      funext j
      by_contra hj
      exact h ⟨j,(frameResidue473 (f j) x hx).mpr hj⟩
  ext x
  change x ∈ (⨆ j, S.basicOpen (s j)) ↔ x ∈ (⨆ j, S.basicOpen (t j))
  by_cases hx : x ∈ W
  · rw [test s x hx, test t x hx, ← compat x hx]
    simp
  · have off (f : Fin r → Γ(S,W)) : x ∉ (⨆ j, S.basicOpen (f j)) :=
      fun h => hx ((show (⨆ j, S.basicOpen (f j)) ≤ W from
        iSup_le fun j => S.basicOpen_le (f j)) h)
    exact iff_of_false (off s) (off t)

theorem frameBezoutCover473 {S : Scheme.{0}} {W : S.Opens} {r : ℕ}
    (s c : Fin r → Γ(S,W)) (unit : (∑ j, c j * s j) = 1) :
    (⨆ j, S.basicOpen (s j)) = W := by
  refine le_antisymm (iSup_le fun j => S.basicOpen_le (s j)) ?_
  intro x hx
  apply TopologicalSpace.Opens.mem_iSup.mpr
  by_contra h
  let ev := (IsLocalRing.residue _).comp (S.presheaf.germ W x hx).hom
  have hz (j : Fin r) : ev (s j) = 0 := by
    by_contra hj
    exact h ⟨j,(frameResidue473 (s j) x hx).mpr hj⟩
  have he := congrArg ev unit
  simp [map_sum, map_mul, hz] at he

end Q473Plus.Effect.Payload.HilbertReal24Frames
