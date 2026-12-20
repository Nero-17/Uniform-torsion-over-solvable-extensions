import AtlasSection21Model
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L Ω R F : Type} [Field K] [Field L] [Field Ω] [CommRing R] [IsDomain R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] [Field F] [Algebra L F] {p c r m : ℕ}

theorem SectionTest21.recoverUnit21 (test : SectionTest21 K r p m c)
    (z : Fin c → L) (pass : Query.holds id test.query (algebraMap L Ω ∘ z))
    (i : Fin r) (x : Fin p → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x ((test.E i).map (specializeGraphParameter z)))
    (φ : R →ₐ[L] F) :
    φ (chartExpression x (specializeGraphParameter z (test.Q i))) ≠ 0 := by
  rw [SectionTest21.query,Query.holds,overlapConj_base] at pass
  have h := ((regularSectionQuery19_iff (Ω := Ω) z (test.E i) (test.P i)
    (test.Q i) (test.W i) x full rel).mp (pass.1 i)).1
  have eq := congrArg φ h
  rw [map_mul,map_one] at eq
  intro hz
  rw [hz,zero_mul] at eq
  exact zero_ne_one eq
#print axioms SectionTest21.recoverUnit21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
