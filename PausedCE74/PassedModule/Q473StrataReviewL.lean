import Q473StrataReviewK
import SearchLift21Monic
import SearchLift21LiftMonic
namespace Q473Plus.Effect.FiniteProof.Lift19
open Polynomial IntermediateField
variable (R : Type) [CommRing R] [IsDomain R] {K L : Type}
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]

theorem primitiveAwayTable21 (z : algebraicClosure K L) (gen : K⟮z⟯ = ⊤) :
    ∃ d : R, d ≠ 0 ∧ ∃ (j : Localization.Away d →+* K)
      (P : Polynomial (Localization.Away d)),
      P.Monic ∧ P.map j = minpoly K z ∧
      (P.map ((algebraMap K L).comp j)).eval z.val = 0 ∧
      ∀ (k : Type) [Field k] (s : ℕ)
        (base : MvPolynomial (Fin s) k →+* Localization.Away d),
        Function.Surjective base →
        ∃ Q : Polynomial (MvPolynomial (Fin s) k),
          Q.Monic ∧ Q.map base = P ∧ Q.natDegree = Module.finrank K (algebraicClosure K L) ∧
          ∀ (l : Polys21 k 1 s), (monic21 Q).1 ⊆ l.1 →
          ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : Fin s → Ω),
            Finite {y : Fin 1 → Ω // Raw21 l.1 l.2 (Sum.elim y u)} ∧
            Nat.card {y : Fin 1 → Ω // Raw21 l.1 l.2 (Sum.elim y u)} ≤
              Module.finrank K (algebraicClosure K L) := by
  obtain ⟨d,hd,j,P,_,hm,eq,root,degree,_⟩ := primitiveAwayDegree21 R z gen
  refine ⟨d,hd,j,P,hm,eq,root,?_⟩
  intro k _ s base surj
  letI : Nontrivial (Localization.Away d) :=
    ⟨⟨0,1,fun h => zero_ne_one (by simpa using congrArg j h : (0 : K) = 1)⟩⟩
  obtain ⟨Q,hQ,hb⟩ := liftMonic21 base surj P hm
  have deg : Q.natDegree = Module.finrank K (algebraicClosure K L) := by
    rw [← degree, ← hb, hQ.natDegree_map]
  refine ⟨Q,hQ,hb,deg,?_⟩
  intro l rows Ω _ _ u
  refine roots21 _ _ (Q.map (MvPolynomial.aeval u).toRingHom)
    (hQ.map _).ne_zero (Polynomial.natDegree_map_le.trans deg.le) ?_
  intro y hy
  apply (monic21_spec Q u y).mp
  refine ⟨fun p hp => hy.1 p (rows hp), ?_⟩
  simp [monic21]

#print axioms primitiveAwayTable21
end Q473Plus.Effect.FiniteProof.Lift19
