import Q473Plus.Effect.ShrinkAffine
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas MvPolynomial
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K L : Type} [Field K] [Field L] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)

set_option maxHeartbeats 1000000 in
theorem shrink_generated (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    {Y T : Scheme.{0}} [IrreducibleSpace Y]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    {B : Type} [CommRing B] [Nontrivial B] (k : Spec (CommRingCat.of B) ⟶ T) [IsOpenImmersion k] :
    ∃ (U : Y.Opens) (hU : IsAffineOpen U) (_ : Algebra K Γ(Y,U))
      (φ : C.R →ₐ[K] Γ(Y,U)) (σ : B →+* Γ(Y,U))
      (m : ℕ) (r : Fin m → Γ(Y,U)) (E : List (Formula K (Fin m))),
      Nonempty U ∧ IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k) ∧
      (hU.fromSpec ≫ j) ≫ pullback.fst _ f = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart ∧
      (Spec.map (CommRingCat.ofHom σ) ≫ k) ≫ t = (hU.fromSpec ≫ j) ≫ pullback.snd _ f ∧
      Algebra.FiniteType K Γ(Y,U) ∧ Algebra.adjoin K (Set.range r) = ⊤ ∧ relations r E := by
  obtain ⟨U,hU,φ,σ,ne,dom,fst,comp⟩ := shrink_affine_maps C f j p t compat k
  let := (φ.comp (algebraMap K C.R)).toAlgebra
  let ψ : C.R →ₐ[K] Γ(Y,U) := ⟨φ,fun _ => rfl⟩
  have ft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y,U)))) := by
    have eq : ((hU.fromSpec ≫ j) ≫ pullback.fst _ f) ≫ (a.family.powers.q n ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y,U))) := by
      rw [fst,Category.assoc,base,← Spec.map_comp]
      rfl
    rw [← eq]
    infer_instance
  have alg : Algebra.FiniteType K Γ(Y,U) :=
    RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft)
  obtain ⟨m,q,onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp alg
  let r := fun i => q (MvPolynomial.X i)
  have full : Algebra.adjoin K (Set.range r) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval,AlgHom.range_eq_top]
    have eq : aeval (R := K) r = q := by ext i; simp [r]
    exact eq.symm ▸ onto
  obtain ⟨E,rel⟩ := finite_relations (K := K) r
  exact ⟨U,hU,inferInstance,ψ,σ,m,r,E,ne,dom,fst,comp,alg,full,rel⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
