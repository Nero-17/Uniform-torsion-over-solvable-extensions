import MainBaseAffineLift984
import MainDivisorGlobal94
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem divisorGlobalGlue94 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (q : Y ⟶ B) {κ : Type} (V : κ → Y.Opens),
      (∀ y : Y, ∃ k, y ∈ V k) →
      ∀ {T : Scheme.{0}} (l : ∀ k, T.affineCover.X k ⟶ X)
        (r : ∀ k, T.affineCover.X k ⟶ Y),
        (∀ k, l k ≫ f = r k ≫ q) →
        (∀ k m, pullback.fst (T.affineCover.f k) (T.affineCover.f m) ≫ l k =
          pullback.snd (T.affineCover.f k) (T.affineCover.f m) ≫ l m) →
        (∀ k m, pullback.fst (T.affineCover.f k) (T.affineCover.f m) ≫ r k =
          pullback.snd (T.affineCover.f k) (T.affineCover.f m) ≫ r m) →
        ∃! h : T ⟶ pullback f q,
          (∀ k, T.affineCover.f k ≫ h ≫ pullback.fst f q = l k ∧
            T.affineCover.f k ≫ h ≫ pullback.snd f q = r k) ∧
          ∀ A : B.Opens, ((h ≫ pullback.fst f q) ⁻¹' (d.ker.support : Set X))ᶜ ∩
            (((h ≫ pullback.fst f q) ⁻¹ᵁ (f ⁻¹ᵁ A)) : Set T) =
            ⋃ b : ι × κ, (((h ≫ pullback.fst f q) ⁻¹ᵁ X.basicOpen (chart_eval24 i b.1 H) ⊓
              (h ≫ pullback.snd f q) ⁻¹ᵁ (V b.2 ⊓ q ⁻¹ᵁ A) : T.Opens) : Set T) := by
  intro U H power Y q κ V hv T l r base left right
  obtain ⟨h,hh,unique⟩ := baseAffineLift984 (T := T) f q l r base left right
  refine ⟨h,⟨hh,?_⟩,fun v hv' => unique v hv'.1⟩
  have eq : (h ≫ pullback.fst f q) ≫ f = (h ≫ pullback.snd f q) ≫ q := by
    rw [Category.assoc,Category.assoc,pullback.condition]
  exact divisorGlobal94 d i f N hN F a power q V hv _ _ eq

#print axioms divisorGlobalGlue94
end Cartier473
