import AtlasSectionPrincipalParameters19
import AtlasSectionFourCharts19
import AtlasSectionReverse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem tuple_nonzero_numerator19
    {k S R J : Type} [Field k] [Field S] [CommRing R]
    [Algebra k S] [Algebra k R]
    (A : J → Subalgebra k S) (h t : J → Sˣ) (i : J)
    (e : ℕ) (s : S) (a : ∀ j, A j)
    (hs : (s,a) ∈ tupleSpace A h t (-1,e)) (hn : (s,a) ≠ 0)
    {b : ℕ} (x : Fin b → R) (φ : R →ₐ[k] S)
    (d : S) (hd : d ≠ 0) (w : Formula k (Fin b))
    (hw : (a i : S) * d = φ (chartExpression x w)) :
    chartExpression x w ≠ 0 ∧
      ∀ j, (a j : S) * chartFactor h t (-1,e) i =
        (a i : S) * chartFactor h t (-1,e) j := by
  obtain ⟨hi, hm⟩ := tuple_reverse_local A h t (-1,e) (RingHom.id S) i s a hs hn
  refine ⟨?_, hm⟩
  intro hz
  rw [hz, map_zero] at hw
  exact mul_ne_zero (show (a i : S) ≠ 0 from hi) hd hw
theorem numerator_specialized19 {K L Ω R S : Type} [Field K] [Field L] [Field Ω] [IsAlgClosed Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [CommRing R] [Algebra L R] [Field S] {n c : ℕ} (z : Fin c → L)
    (E : List (Formula K (Fin n ⊕ Fin c))) (N : Formula K (Fin n ⊕ Fin c))
    (x : Fin n → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (hit : Query.holds id (sectionPointQuery E N) (algebraMap L Ω ∘ z))
    (φ : R →+* S) (inj : Function.Injective φ) (a den : S)
    (heq : a * den = φ (chartExpression x (specializeGraphParameter z N))) : a ≠ 0 := by
  obtain ⟨v, hv⟩ := sectionPointEval z E N x full rel hit
  intro h
  have hn : chartExpression x (specializeGraphParameter z N) = 0 := by
    apply inj
    rw [← heq, h, zero_mul, map_zero]
  exact hv ((congrArg v hn).trans (map_zero v))
#print axioms tuple_nonzero_numerator19
#print axioms numerator_specialized19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
