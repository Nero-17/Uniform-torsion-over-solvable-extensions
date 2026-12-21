import MainDivisorGlobal94
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem divisorSingle95 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {T : Scheme.{0}} (l : T ⟶ X) (A : B.Opens),
      (l ⁻¹' (d.ker.support : Set X))ᶜ ∩ ((l ⁻¹ᵁ (f ⁻¹ᵁ A)) : Set T) =
      ⋃ j : ι, ((l ⁻¹ᵁ X.basicOpen (chart_eval24 i j H) ⊓
        (l ≫ f) ⁻¹ᵁ A : T.Opens) : Set T) := by
  intro U H power T l A
  have cover := divisorGlobal94 d i f N hN F a power (𝟙 B) (fun _ : Unit => (⊤ : B.Opens))
    (fun _ => ⟨(),trivial⟩) l (l ≫ f) (Category.comp_id _).symm A
  refine cover.trans ?_
  ext z
  rw [Set.mem_iUnion,Set.mem_iUnion]
  constructor
  · rintro ⟨⟨j,_⟩,hz,_,ha⟩
    exact ⟨j,hz,ha⟩
  · rintro ⟨j,hz,ha⟩
    exact ⟨(j,()),hz,trivial,ha⟩

#print axioms divisorSingle95
end Cartier473
