import MainCartierTest96
import MainBaseAffineLift984
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem mainCartierGlue97 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (q : Y ⟶ B),
      ∀ {T : Scheme.{0}} (l : ∀ k, T.affineCover.X k ⟶ X)
        (r : ∀ k, T.affineCover.X k ⟶ Y),
        (∀ k, l k ≫ f = r k ≫ q) →
        (∀ k m, pullback.fst (T.affineCover.f k) (T.affineCover.f m) ≫ l k =
          pullback.snd (T.affineCover.f k) (T.affineCover.f m) ≫ l m) →
        (∀ k m, pullback.fst (T.affineCover.f k) (T.affineCover.f m) ≫ r k =
          pullback.snd (T.affineCover.f k) (T.affineCover.f m) ≫ r m) →
        (∀ C ∈ irreducibleComponents X, ∃ k, ∃ z : T.affineCover.X k, l k z ∈ C ∧
          ∃ j, z ∈ l k ⁻¹ᵁ X.basicOpen (chart_eval24 i j H)) →
    ∀ (x : X) (V : X.affineOpens) (hx : x ∈ V.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ V.1 x hx).hom (d.ker.ideal V) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) := by
  intro U H power Y q T l r base left right meet
  obtain ⟨h,hh,_⟩ := baseAffineLift984 (T := T) f q l r base left right
  apply mainCartierTest96 d i f N hN F a power (h ≫ pullback.fst f q)
  intro C hc
  obtain ⟨k,z,hz,j,hj⟩ := meet C hc
  refine ⟨T.affineCover.f k z,?_,j,?_⟩
  · change (T.affineCover.f k ≫ h ≫ pullback.fst f q) z ∈ C
    rw [(hh k).1]
    exact hz
  · change (T.affineCover.f k ≫ h ≫ pullback.fst f q) z ∈ X.basicOpen (chart_eval24 i j H)
    rw [(hh k).1]
    exact hj
#print axioms mainCartierGlue97
end Cartier473
