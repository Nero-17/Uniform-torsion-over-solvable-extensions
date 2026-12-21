import AppChart182
import DivisorAtlas172
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem appOff196 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (g : Y ⟶ X) (j : ι) (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ (U j).1),
      ∀ (y : Y) (hy : y ∈ V), g y ∉ d.ker.support ↔
        IsUnit ((Y.presheaf.germ V y hy).hom
          ((g.appLE (U j).1 V h).hom (chart_eval24 i j H))) := by
  intro U H power Y g j V h y hy
  let s := (g.appLE (U j).1 V h).hom (chart_eval24 i j H)
  have e : y ∈ (Y.basicOpen s : Set Y) ↔ g y ∉ d.ker.support := by
    change y ∈ (Y.basicOpen ((g.appLE (U j).1 V h).hom (chart_eval24 i j H)) : Set Y) ↔ _
    rw [appChart182 d i f N hN F a power g j V h]
    exact ⟨fun t => t.1,fun t => ⟨t,hy⟩⟩
  exact e.symm.trans (Y.mem_basicOpen s y hy)
end Cartier473
