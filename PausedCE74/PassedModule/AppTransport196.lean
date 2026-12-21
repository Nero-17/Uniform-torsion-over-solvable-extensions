import AppOff196
import DivisorAtlas172
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem appTransport196 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (g : Y ⟶ X) (j : ι) (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ (U j).1),
      ∀ (y : Y) (hy : y ∈ V), g y ∉ d.ker.support →
        let R := Y.presheaf.stalk y
        let s := fun (k : ι) (hk : V ≤ g ⁻¹ᵁ (U k).1) =>
          (Y.presheaf.germ V y hy).hom ((g.appLE (U k).1 V hk).hom (chart_eval24 i k H))
        ∀ (k : ι) (hk : V ≤ g ⁻¹ᵁ (U k).1), ∃! u : Rˣ, s j h = (u : R) * s k hk := by
  intro U H power Y g j V h y hy off R s k hk
  have hj : IsUnit (s j h) := (appOff196 d i f N hN F a power g j V h y hy).mp off
  have ht : IsUnit (s k hk) := (appOff196 d i f N hN F a power g k V hk y hy).mp off
  obtain ⟨v,hv⟩ := hj
  obtain ⟨w,hw⟩ := ht
  have e : s j h = ((v * w⁻¹ : Rˣ) : R) * s k hk := by
    rw [← hv,← hw]
    exact congrArg (fun t : Rˣ => (t : R)) (show v = v * w⁻¹ * w by simp)
  refine ⟨v * w⁻¹,e,?_⟩
  intro u hu
  apply Units.ext
  have isUnitK : IsUnit (s k hk) := ⟨w,hw⟩
  apply isUnitK.mul_left_cancel
  rw [mul_comm (s k hk),mul_comm (s k hk)]
  exact hu.symm.trans e
end Cartier473
