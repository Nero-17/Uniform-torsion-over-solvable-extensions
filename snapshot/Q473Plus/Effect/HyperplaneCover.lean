import Q473Plus.Effect.HyperplaneQuery
import Q473Plus.Effect.QuotientCartier
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {m l r : ℕ}

theorem hyperplane_cover [Infinite Ω] (ref : HermannBound Ω) (c : R → k) (one : R)
    (hc : c one = 1) (a : Fin l → Formula (R ⊕ I) (Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (q : ℕ) (hq : 0 < q) (x : I → Ω)
    (pass : holds c (hyperplaneQuery one a g q) x)
    (nd : ∀ h : Fin r → Ω, h ≠ 0 → ∃ j : Fin r, ∃ y : Fin r → Ω,
      (∀ i, aeval y ((normalizedEquations (.inl one) a j i).poly (familyCoeff c x)) = 0) ∧
      ∑ i, h i * y i ≠ 0)
    {X : Scheme.{0}} [IsIntegral X] (D : X.IdealSheafData)
    (U : Fin r → X.affineOpens)
    (π : ∀ i, MvPolynomial (Fin r) Ω →+* Γ(X,(U i).1))
    (surj : ∀ i, Function.Surjective (π i))
    (ker : ∀ i, RingHom.ker (π i) =
      equations (familyCoeff c x) (normalizedEquations (.inl one) a i))
    (ideal : ∀ i, (equations (familyCoeff c x) g).map (π i) = D.ideal (U i))
    (i : Fin r) (z : X) (hz : z ∈ (U i).1) :
    ∃ V : X.affineOpens, V ≤ U i ∧ z ∈ V.1 ∧ ∃ t : Γ(X,V.1),
      D.ideal V = Ideal.span {t} ∧ IsRegular t ∧
      ∃ e : Γ(X,V.1) ≃ₗ[Γ(X,V.1)] D.ideal V, ∀ b, (e b : Γ(X,V.1)) = b * t := by
  obtain ⟨h,hn,eq⟩ := (hyperplaneQuery_spec ref c one hc a g q x).mp pass
  refine quotient_cartier_cover D U π surj
    (fun j => equations (familyCoeff c x) (normalizedEquations (.inl one) a j))
    (fun _ => equations (familyCoeff c x) g) ker ideal
    (fun _ => ∑ j, C (h j) * MvPolynomial.X j) ?_ hq eq i z hz
  obtain ⟨j,y,hy,ne⟩ := nd h hn
  refine ⟨j,fun mem => ne ?_⟩
  have le : equations (familyCoeff c x) (normalizedEquations (.inl one) a j) ≤
      RingHom.ker (aeval y : MvPolynomial (Fin r) Ω →ₐ[Ω] Ω).toRingHom := by
    rw [equations,Ideal.span_le,Set.range_subset_iff]
    exact fun t => RingHom.mem_ker.mpr (hy t)
  have hh := RingHom.mem_ker.mp (le mem)
  simpa using hh
end Q473Plus.Effect.Payload
