import Cover26
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} [IsAffine S] {I : Type}
    (i : X ⟶ S ⨯ projective I) [IsClosedImmersion i]
    (j : I) (V : X.Opens) (h : V ≤ i ⁻¹ᵁ (standard_open09 S j).1)

theorem chartRefine113 (W : X.Opens) (e : W ≤ V)
    (p : MvPolynomial I Γ(S, ⊤)) :
    (X.presheaf.map (homOfLE e).op).hom (chart_restrict26 i j V h p) =
      chart_restrict26 i j W (e.trans h) p := by
  have eq : X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE e).op =
      X.presheaf.map (homOfLE (e.trans h)).op := by
    rw [← Functor.map_comp]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) (chart_eval24 i j p)

theorem chartOverlap113 (T : X.Opens) (ht : T ≤ i ⁻¹ᵁ (standard_open09 S j).1)
    (p : MvPolynomial I Γ(S, ⊤)) :
    (X.presheaf.map (homOfLE (show V ⊓ T ≤ V from inf_le_left)).op).hom
      (chart_restrict26 i j V h p) =
    (X.presheaf.map (homOfLE (show V ⊓ T ≤ T from inf_le_right)).op).hom
      (chart_restrict26 i j T ht p) := by
  rw [chartRefine113, chartRefine113]

theorem chartLinearOverlap113 (T : X.Opens) (ht : T ≤ i ⁻¹ᵁ (standard_open09 S j).1)
    (k : I) :
    (X.presheaf.map (homOfLE (show V ⊓ T ≤ V from inf_le_left)).op).hom
      ((i.appLE (standard_open09 S j).1 V h).hom (linear07_coord S j k)) =
    (X.presheaf.map (homOfLE (show V ⊓ T ≤ T from inf_le_right)).op).hom
      ((i.appLE (standard_open09 S j).1 T ht).hom (linear07_coord S j k)) := by
  simpa only [chart_restrict26_X] using chartOverlap113 i j V h T ht (MvPolynomial.X k)
end Cartier473
