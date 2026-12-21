import StandardActual142
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem hyperplaneLift146 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ) :
    let I := d.ker
    let n := 2 * N
    let U := fun j => cover06 i (standard_open09 S j)
    let Y := (I ^ n).subscheme
    let V := fun j => (I ^ n).subschemeι ⁻¹ᵁ (U j).1
    let f := (I ^ n).subschemeι
    let E : ∀ j, MvPolynomial ι Γ(S,⊤) →+* Γ(X,(U j).1) := fun j => chart_eval24 i j
    ∀ (F : Finset ι) (a : ι → Γ(S,⊤)),
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (I.ideal (U j)) ^ n = Ideal.span ({E j H} : Set Γ(X,(U j).1))) →
    ∀ (z : Γ(X,⊤)) (q : ι → MvPolynomial ι Γ(S,⊤)),
      ∃! w : Γ(Y,⊤), ∀ j, (Y.presheaf.map (homOfLE (show V j ≤ ⊤ from le_top)).op).hom w =
        (f.appLE (U j).1 (V j) le_rfl).hom
          ((X.presheaf.map (homOfLE (show (U j).1 ≤ ⊤ from le_top)).op).hom z +
           E j (H * q j)) := by
  intro I n U Y V f E F a H h z q
  apply standardActual142 d i N z (fun j =>
    (X.presheaf.map (homOfLE (show (U j).1 ≤ ⊤ from le_top)).op).hom z +
       E j (H * q j))
  intro j
  rw [add_sub_cancel_left, h j, map_mul, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _
end Cartier473
