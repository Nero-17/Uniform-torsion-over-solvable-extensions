import Q473Plus.Effect.FamilyDivisor
import Q473Plus.Effect.QuotientCartier
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n m l r : ℕ}

theorem family_divisor_cover [Infinite Ω] (ref : HermannBound Ω) (c : R → k) (one : R)
    (hc : c one = 1) (a : Fin r → Fin l → Formula (R ⊕ I) (Fin n))
    (g : Fin r → Fin m → Formula (R ⊕ I) (Fin n))
    (f : Fin r → Formula (R ⊕ I) (Fin n)) (q : ℕ) (hq : 0 < q) (x : I → Ω)
    (pass : holds c (familyDivisor one a g f q) x)
    (nd : ∃ j : Fin r, ∃ y : Fin n → Ω,
      (∀ i, aeval y ((a j i).poly (familyCoeff c x)) = 0) ∧
      aeval y ((f j).poly (familyCoeff c x)) ≠ 0)
    {X : Scheme.{0}} [IsIntegral X] (D : X.IdealSheafData)
    (U : Fin r → X.affineOpens)
    (π : ∀ i, MvPolynomial (Fin n) Ω →+* Γ(X,(U i).1))
    (surj : ∀ i, Function.Surjective (π i))
    (ker : ∀ i, RingHom.ker (π i) =
      equations (familyCoeff c x) (a i))
    (ideal : ∀ i, (equations (familyCoeff c x) (g i)).map (π i) = D.ideal (U i))
    (i : Fin r) (z : X) (hz : z ∈ (U i).1) :
    ∃ V : X.affineOpens, V ≤ U i ∧ z ∈ V.1 ∧ ∃ t : Γ(X,V.1),
      D.ideal V = Ideal.span {t} ∧ IsRegular t ∧
      ∃ e : Γ(X,V.1) ≃ₗ[Γ(X,V.1)] D.ideal V, ∀ b, (e b : Γ(X,V.1)) = b * t := by
  have eq := (familyDivisor_spec ref c one hc a g f q x).mp pass
  refine quotient_cartier_cover D U π surj
    (fun j => equations (familyCoeff c x) (a j))
    (fun j => equations (familyCoeff c x) (g j)) ker ideal
    (fun j => (f j).poly (familyCoeff c x)) ?_ hq eq i z hz
  obtain ⟨j,y,hy,ne⟩ := nd
  refine ⟨j,fun mem => ne ?_⟩
  have le : equations (familyCoeff c x) (a j) ≤
      RingHom.ker (aeval y : MvPolynomial (Fin n) Ω →ₐ[Ω] Ω).toRingHom := by
    rw [equations,Ideal.span_le,Set.range_subset_iff]
    exact fun t => RingHom.mem_ker.mpr (hy t)
  exact RingHom.mem_ker.mp (le mem)
end Q473Plus.Effect.Payload
