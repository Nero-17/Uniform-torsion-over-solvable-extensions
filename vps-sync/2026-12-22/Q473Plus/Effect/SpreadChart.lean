import Q473Plus.Effect.NormalizedChart
import Q473Plus.Effect.CommonOpenGI
import Q473Plus.Effect.SpreadModel
open AlgebraicGeometry CategoryTheory
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct
set_option maxHeartbeats 1500000

theorem spread_chart (A k S Ω : Type) [CommRing A] [IsDomain A] [Field k] [CharZero k] [Algebra A k] [IsFractionRing A k] [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.FiniteType k S] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsDomain (S ⊗[k] Ω)] :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) k →ₐ[k] S),
    let P := MvPolynomial (Fin n) k
    letI : Algebra P S := f.toRingHom.toAlgebra
    ∃ _ : IsScalarTower k P S, Function.Injective f ∧ Module.Finite P S ∧
    ∃ (s : S) (a : P) (F : MvPolynomial (Option (Fin n)) k),
      f a ≠ 0 ∧ F = (MvPolynomial.optionEquivLeft k (Fin n)).symm (minpoly P s) ∧
      Irreducible (MvPolynomial.map (algebraMap k Ω) F) ∧
      Nonempty ((MvPolynomial (Option (Fin n)) k ⧸ Ideal.span {F}) ≃ₐ[k]
        Algebra.adjoin P {s}) ∧
      Nonempty (Localization.Away (algebraMap P (Algebra.adjoin P {s}) a) ≃ₐ[P]
        Localization.Away (algebraMap P S a)) ∧
    ∃ (G : MvPolynomial (Option (Fin n)) A) (c : A), c ≠ 0 ∧
      MvPolynomial.map (algebraMap A k) G = MvPolynomial.C (σ := Option (Fin n)) (algebraMap A k c) * F ∧
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] (φ : A →+* E), φ a ≠ 0 →
    let R := MvPolynomial (Option (Fin n)) E ⧸ Ideal.span {MvPolynomial.map φ G}
    ∀ (X U : Scheme.{0}) (i : U ⟶ X) (j : U ⟶ Spec (CommRingCat.of R))
      (f : X ⟶ Spec (CommRingCat.of E)) [IsReduced X] [QuasiCompact i]
      [IsOpenImmersion i] [IsOpenImmersion j] [Nonempty U],
      i ≫ f = j ≫ Spec.map (CommRingCat.ofHom (algebraMap E R)) →
      ∀ r : ℕ, (∀ V ∈ irreducibleComponents X, r ≤ topologicalKrullDim ↥V) →
      topologicalKrullDim ↥((Set.range i)ᶜ : Set X) < r → GeometricallyIntegral f := by
  obtain ⟨n,f,t,hf,m,s,a,F,ha,eq,hi,e,j⟩ := normalized_chart k S Ω
  obtain ⟨G,c,hc,hG,pos,iG⟩ := Atlas.Query.spread_irreducible_model A F hi
  exact ⟨n,f,t,hf,m,s,a,F,ha,eq,hi,e,j,G,c,hc,hG,Payload.spread_common_open k Ω G pos iG⟩
#print axioms spread_chart
end Q473Plus.Effect.RelativeConstants
