import HilbertReal24GraphBase

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {G X S T : Scheme.{0}} {h : X ⟶ S} {b : T ⟶ S}
    (p : G ⟶ pullback h h) (third : G ⟶ X) [IsIso p]
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)

theorem graphTriple24_localTests (cover : T.OpenCover)
    (left : ∀ i (x : Point h (cover.f i ≫ b)),
      graphTriple24 p third (unitPoint e he (cover.f i ≫ b)) x x)
    (comm : ∀ i (x y z : Point h (cover.f i ≫ b)),
      graphTriple24 p third x y z → graphTriple24 p third y x z)
    (assoc : ∀ i (x y z u v w : Point h (cover.f i ≫ b)),
      graphTriple24 p third x y u → graphTriple24 p third y z v →
      graphTriple24 p third u z w → graphTriple24 p third x v w) :
    (∀ x : Point h b, graphTriple24 p third (unitPoint e he b) x x) ∧
    (∀ x y z : Point h b, graphTriple24 p third x y z → graphTriple24 p third y x z) ∧
    (∀ x y z u v w : Point h b, graphTriple24 p third x y u →
      graphTriple24 p third y z v → graphTriple24 p third u z w →
      graphTriple24 p third x v w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply graphTriple24_local p third cover
    intro i
    have hu : graphRestrict24 (cover.f i) (unitPoint e he b) =
        unitPoint e he (cover.f i ≫ b) := by
      apply Subtype.ext
      exact (Category.assoc (cover.f i) b e).symm
    rw [hu]
    exact left i _
  · intro x y z r
    apply graphTriple24_local p third cover
    intro i
    exact comm i _ _ _ (graphTriple24_precomp p third (cover.f i) x y z r)
  · intro x y z u v w r s t
    apply graphTriple24_local p third cover
    intro i
    exact assoc i _ _ _ _ _ _
      (graphTriple24_precomp p third (cover.f i) x y u r)
      (graphTriple24_precomp p third (cover.f i) y z v s)
      (graphTriple24_precomp p third (cover.f i) u z w t)

end
end Q473Plus.Effect.Payload.HilbertGroup
