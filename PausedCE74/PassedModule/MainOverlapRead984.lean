import MainPointOverlap984
import AtlasSectionGlueParam
import AtlasSectionPointBack
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem mainOverlapRead984 {K L Ω R : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    [CommRing R] [Algebra L R] [IsDomain R] [Algebra.FiniteType L R]
    {m c : ℕ} (z : Fin c → L) (E : List (Formula K (Fin m ⊕ Fin c)))
    (l s i k : Fin m) (x : Fin m → R)
    (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (a b : R) (u : Rˣ) (pos : x l = a ∧ x s = b ∧ x i = 1 ∧ x k = (u : R))
    (test : Query.holds id (sectionGlueParam E l s i k) (algebraMap L Ω ∘ z)) :
    a = b * (u : R) ∧ ∀ (v : R →ₐ[L] Ω) (d : ℕ),
      v (a^d) = v (b^d) * v ((u : R)^d) := by
  have aux (t : Fin m → Ω) (ps : List (Formula L (Fin m))) :
      Query.holds id (vanishes ps) t ↔ ∀ q ∈ ps, chartExpression t q = 0 := by
    clear test
    induction ps <;> simp_all [vanishes,Query.holds,Test.holds,Formula.poly,expression_aeval]
  have check := (sectionGlueParam_spec E l s i k z).mp test
  rw [sectionGlueSingle_spec] at check
  obtain ⟨hl,hs,hi,hk⟩ := pos
  have eq : a = b * (u : R) := by
    by_contra hn
    obtain ⟨v,hv⟩ := section_geometric_value L Ω R _ (sub_ne_zero.mpr hn)
    have van := (patch_points x full _ rel (fun j => v (x j))).mpr ⟨v,fun _ => rfl⟩
    have hc := check (fun j => v (x j)) ((aux _ _).mpr van)
    rw [hl,hi,hs,hk,map_one,mul_one] at hc
    apply hv
    rw [map_sub,map_mul,hc,sub_self]
  refine ⟨eq,?_⟩
  intro v d
  rw [eq,mul_pow,map_mul]

#print axioms mainOverlapRead984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
