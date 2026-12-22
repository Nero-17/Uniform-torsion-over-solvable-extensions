import Q473Plus.Effect.CommonSeed
import Q473Plus.Effect.SeedRational
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry Atlas Polynomial
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] {a : Ranked K} {n : ℕ}

theorem commonSeedRoot (C : SeedAtlas a n) {ι : Type} [Finite ι]
    (c : ι → AlgebraicClosure K) (z : Fin C.m → AlgebraicClosure K) :

    ∃ (p : K[X]) (P : ℚ[X]), 0 < p.natDegree ∧ Irreducible P ∧ P.Monic ∧
      p ∣ P.map (algebraMap ℚ K) ∧ P.natDegree = Module.finrank ℚ K * p.natDegree ∧
      Irreducible p ∧ ∃ (e : AdjoinRoot p →ₐ[K] AlgebraicClosure K)
        (b : ι → AdjoinRoot p) (y : Fin C.m → AdjoinRoot p),
        Function.Injective e ∧ (∀ i, e (b i) = c i) ∧ (∀ i, e (y i) = z i) ∧
        (∀ q : Formula K (Fin C.m), e (chartExpression y q) = chartExpression z q) ∧
        ((∀ q ∈ C.E, chartExpression z q = 0) ↔
          ∃ v : C.R →ₐ[K] AdjoinRoot p, ∀ i, v (C.x i) = y i) := by
  obtain ⟨L,fd,b,y,hb,hy,he,hh⟩ := commonSeedField C c z
  obtain ⟨p,P,hp,hP,mon,dvd,deg,⟨f⟩⟩ := seedRational_hit ℚ K L
  refine ⟨p,P,hp,hP,mon,dvd,deg,seedRational_sound ℚ K p P hp hP mon dvd deg,
    L.val.comp f.toAlgHom,fun i => f.symm (b i),fun i => f.symm (y i),
    L.val.injective.comp f.injective,?_,?_,?_,?_⟩
  · exact fun i => (congrArg L.val (f.apply_symm_apply (b i))).trans (hb i)
  · exact fun i => (congrArg L.val (f.apply_symm_apply (y i))).trans (hy i)
  · intro q
    have eq : f (chartExpression (fun i => f.symm (y i)) q) = chartExpression y q := by
      induction q <;> simp only [chartExpression, AlgEquiv.commutes, map_add, map_mul,
        map_sub, AlgEquiv.apply_symm_apply, *]
    exact (congrArg L.val eq).trans (he q)
  · rw [hh]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨f.symm.toAlgHom.comp v,fun i => congrArg f.symm (hv i)⟩
    · rintro ⟨v,hv⟩
      exact ⟨f.toAlgHom.comp v,fun i => (congrArg f (hv i)).trans (f.apply_symm_apply _)⟩
#print axioms commonSeedRoot
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
