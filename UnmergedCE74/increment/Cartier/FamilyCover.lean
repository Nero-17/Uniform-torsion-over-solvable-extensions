import ChartCover
import HilbertScopedFamily

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.Payload

namespace Cartier473

/-- Pull the ambient equation through the same classified family as in
HilbertScopedFamily.frame. The parameter cover and ambient cover are distinct. -/
theorem classified_family_cover {K : Type} [Field K]
    {X E Y P : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ j, H.Family (U.f j ≫ p)) (j : U.I₀)
    (i : E ⟶ P) (D : P.IdealSheafData) {ι : Type*}
    (A : ι → P.affineOpens) (s : ∀ k, Γ(P, (A k).1))
    (cover : ∀ y : P, ∃ k, y ∈ (A k).1)
    (eqs : ∀ k, D.ideal (A k) = Ideal.span {s k}) :
    let T := pullback u (H.maps U p families j)
    let g := pullback.fst u (H.maps U p families j) ≫ i
    ∀ x : T, ∃ W : T.affineOpens, x ∈ W.1 ∧
      ∃ t : Γ(T, W.1), (D.comap g).ideal W = Ideal.span {t} := by
  intro T g x
  obtain ⟨V, hx, r, hr⟩ := charts_of_cover D A s cover eqs (g x)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hsub⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (g ⁻¹ᵁ V.1 : T.Opens) from hx) (g ⁻¹ᵁ V.1).isOpen
  exact ⟨⟨W, hW⟩, hxW, _, D.cartier473_pull_span g V ⟨W, hW⟩ hsub r hr⟩

end Cartier473
