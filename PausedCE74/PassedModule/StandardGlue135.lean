import ThickGlue135
import ChartRefine113
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem standardGlue135 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ) :
    let I := d.ker
    let n := 2 * N
    let U := fun j => cover06 i (standard_open09 S j)
    let Y := (I ^ n).subscheme
    let V := fun j => (I ^ n).subschemeι ⁻¹ᵁ (U j).1
    ∃ e : ∀ j, (Γ(X,(U j).1) ⧸ (I.ideal (U j)) ^ n) ≃+* Γ(Y,V j),
      (∀ j x, e j (Ideal.Quotient.mk ((I.ideal (U j)) ^ n) x) =
        ((I ^ n).subschemeι.app (U j).1).hom x) ∧
      ∀ s : ∀ j, Γ(X,(U j).1) ⧸ (I.ideal (U j)) ^ n,
      (∀ j k,
        (Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V j from inf_le_left)).op).hom (e j (s j)) =
        (Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V k from inf_le_right)).op).hom (e k (s k))) →
      ∃! a : Γ(Y,⊤), ∀ j, (Y.presheaf.map (homOfLE (show V j ≤ ⊤ from le_top)).op).hom a = e j (s j) := by
  intro I n U Y V
  obtain ⟨e, he, glue⟩ := thickGlue135 I n U
  have cov : ⊤ ≤ iSup V := by
    intro x _
    obtain ⟨j,hj⟩ := standard_cover09 S (i ((I ^ n).subschemeι x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩
  exact ⟨e, he, glue ⊤ (fun _ => le_top) cov⟩
end Cartier473
