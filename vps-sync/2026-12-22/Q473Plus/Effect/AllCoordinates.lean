import Q473Plus.Effect.RatioValue
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {I R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
  (g : X ⟶ projective I) (x : Spec (CommRingCat.of R) ⟶ X)

def hasCoordinates (y : Spec (CommRingCat.of R) ⟶ projective I) (v : I → R) : Prop :=
  Ideal.span (Set.range v) = ⊤ ∧
    ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T) (i j : I),
      ∀ h : ⊤ ≤ (Spec.map (CommRingCat.ofHom f) ≫ y) ⁻¹ᵁ coordOpen i,
        f (v i) * chartScalar (U := coordOpen i) (Spec.map (CommRingCat.ofHom f) ≫ y)
          h (coordRatio j i) = f (v j)

theorem all_coordinates (k : live g) (hk : ⊤ ≤ x ⁻¹ᵁ projectiveOpen g k) :
    hasCoordinates (x ≫ g) (fun i => chartScalar x hk (allRatio g i k)) := by
  constructor
  · apply top_unique
    intro z _
    have h : (1 : R) ∈ Ideal.span (Set.range fun i => chartScalar x hk (allRatio g i k)) := by
      apply Ideal.subset_span
      refine ⟨k.val,?_⟩
      dsimp only
      rw [all_ratio_self]
      simp [chartScalar]
    simpa using Ideal.mul_mem_left _ z h
  intro T _ _ f i j h
  let m := Spec.map (CommRingCat.ofHom f)
  have hi : ⊤ ≤ (m ≫ x) ⁻¹ᵁ (g ⁻¹ᵁ coordOpen i) := h
  let a : live g := ⟨i,⟨⟨(m ≫ x) (IsLocalRing.closedPoint T),
    hi (show IsLocalRing.closedPoint T ∈ (⊤ : (Spec (CommRingCat.of T)).Opens) from trivial)⟩⟩⟩
  have hv : ⊤ ≤ (m ≫ x) ⁻¹ᵁ projectiveOpen g k :=
    fun z _ => hk (show m z ∈ (⊤ : (Spec (CommRingCat.of R)).Opens) from trivial)
  rw [scalar_change x hk _ f hv,scalar_change x hk _ f hv]
  have e := scalar_ratio g (m ≫ x) j a k hi hv
  have tr (y z : Spec (CommRingCat.of T) ⟶ projective I) (eq : y = z)
      (hy : ⊤ ≤ y ⁻¹ᵁ coordOpen i) (hz : ⊤ ≤ z ⁻¹ᵁ coordOpen i) :
      chartScalar (U := coordOpen i) y hy (coordRatio j i) =
      chartScalar (U := coordOpen i) z hz (coordRatio j i) := by subst z; rfl
  rw [← tr _ _ (Category.assoc m x g) hi h]
  exact e
end
end Q473Plus.Effect.Payload
