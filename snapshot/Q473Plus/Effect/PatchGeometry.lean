import Q473Plus.Effect.ChartGeneration
import Q473Plus.Effect.RawRegular
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
  (π : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (x : Fin n → R)

/-- All fields of the external affine patch, including generation of
regular functions on its domain and the coordinate evaluation formula. -/
theorem patch_geometry (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (full : Algebra.adjoin K (Set.range x) = ⊤) :
    IsAffineOpen (j ''ᵁ ⊤) ∧
    (∀ i, rawRegular (j ''ᵁ ⊤) (affineRawValue j (x i))) ∧
    (∀ s : ∀ a : X, X.presheaf.stalk a, rawRegular (j ''ᵁ ⊤) s →
      ∃ p : MvPolynomial (Fin n) K, ∀ a ∈ j ''ᵁ ⊤,
        MvPolynomial.eval₂Hom (rawBase π) (fun i => affineRawValue j (x i)) p a = s a) ∧
    ∀ (F : Type) [Field F] (y : Spec (CommRingCat.of F) ⟶ X)
      (hy : y (IsLocalRing.closedPoint F) ∈ j ''ᵁ ⊤),
      pointTuple j x y hy = List.ofFn fun i =>
        Scheme.stalkClosedPointTo y (affineRawValue j (x i) (y (IsLocalRing.closedPoint F))) := by
  refine ⟨(isAffineOpen_top _).image_of_isOpenImmersion j,
    fun i => affineRawValue_regular j (x i),?_,?_⟩
  · intro s hs
    obtain ⟨r,hr⟩ := rawRegular_exists j s hs
    obtain ⟨p,hp⟩ := chart_gen_element π j x base full r
    exact ⟨p,fun a ha => (hp a ha).trans (hr a ha)⟩
  · intro F _ y hy
    unfold pointTuple
    apply congrArg List.ofFn
    funext i
    rw [affineRawValue_eq_germ j (x i) _ hy]
    exact (germ_scalarValue y _ _ hy _).symm
end
end Q473Plus.Effect.Payload

