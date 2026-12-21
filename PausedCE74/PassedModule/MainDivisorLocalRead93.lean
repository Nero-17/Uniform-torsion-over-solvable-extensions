import MainBaseAffineRead93
import MainDivisorRestricted93
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem divisorLocalRead93 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
        ∃ h : T ⟶ pullback f q, ∀ k, T.affineCover.f k ≫ h ≫ pullback.fst f q = l k ∧
          T.affineCover.f k ≫ h ≫ pullback.snd f q = r k ∧
          ∀ (A : B.Opens) (z : T.affineCover.X k),
            ((T.affineCover.f k ≫ h) z ∈ ((pullback.fst f q) ⁻¹' (d.ker.support : Set X))ᶜ ∩
              ((pullback.fst f q ⁻¹ᵁ (f ⁻¹ᵁ A)) : Set ↥(pullback f q : Scheme.{0}))) ↔
            ∃ b : ι × κ, z ∈ l k ⁻¹ᵁ X.basicOpen (chart_eval24 i b.1 H) ⊓
              r k ⁻¹ᵁ (V b.2 ⊓ q ⁻¹ᵁ A) := by
  intro U H power Y q κ V hv T l r base left right
  obtain ⟨h,hh⟩ := baseAffineRead93 (T := T) f q l r base left right
  refine ⟨h,fun k => ⟨(hh k).1,(hh k).2.1,?_⟩⟩
  intro A z
  rw [divisorRestricted93 d i f N hN F a power q V hv A,Set.mem_iUnion]
  apply exists_congr
  intro b
  exact Set.ext_iff.mp (congrArg (fun W : (T.affineCover.X k).Opens =>
    (W : Set ↥(T.affineCover.X k : Scheme.{0})))
    ((hh k).2.2 (X.basicOpen (chart_eval24 i b.1 H)) (V b.2) A)) z

#print axioms divisorLocalRead93
end Cartier473
