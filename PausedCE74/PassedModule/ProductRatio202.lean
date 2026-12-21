import ProductGerm202
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem productRatio202 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (q : Y ⟶ B) {κ : Type} (V : κ → Y.Opens),
      let g := pullback.fst f q
      let W := fun b : ι × κ => g ⁻¹ᵁ (U b.1).1 ⊓ pullback.snd f q ⁻¹ᵁ V b.2
      let s := fun b : ι × κ => (g.appLE (U b.1).1 (W b) inf_le_left).hom (chart_eval24 i b.1 H)
      let P : Scheme.{0} := pullback f q
      ∀ (A : P.Opens) (x : P) (hx : x ∈ A),
        let T := {b // A ≤ W b}
        let R := P.presheaf.stalk x
        let t := fun b : T => (P.presheaf.germ A x hx).hom
          ((P.presheaf.map (homOfLE b.property).op).hom (s b.val))
        g x ∉ d.ker.support → ∀ b c : T, ∃! u : Rˣ, t b = (u : R) * t c := by
  intro U H power Y q κ V g W s P A x hx T R t
  intro off b c
  have unit (k : T) : IsUnit (t k) := (productGerm202 d i f N hN F a power q V A x hx k).mp off
  obtain ⟨v,hv⟩ := unit b
  obtain ⟨w,hw⟩ := unit c
  have eq : t b = ((v * w⁻¹ : Rˣ) : R) * t c := by
    rw [← hv,← hw]
    exact congrArg (fun a : Rˣ => (a : R)) (show v = v * w⁻¹ * w by simp)
  refine ⟨v * w⁻¹,eq,?_⟩
  intro u hu
  apply Units.ext
  apply (unit c).mul_left_cancel
  rw [mul_comm (t c),mul_comm (t c)]
  exact hu.symm.trans eq
end Cartier473
