import Q473Plus.Effect.ShrinkGenerated
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 2000000
theorem buildSeedAtlas {K : Type} [Field K] (a : Ranked K) (n : ℕ)
    [IsIntegral (a.family.powers.W n)]
    [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    [Smooth a.family.π] [IrreducibleSpace a.family.B]
    (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (D : ℕ → ℕ)
    (bound : ∀ i < n, topologicalKrullDim (a.family.powers.W i) < D i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred) :
    ∃ C : SeedAtlas a n, C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)) := by
  let Y := a.family.powers.W n
  obtain ⟨w⟩ := (inferInstance : Nonempty Y)
  obtain ⟨U,hU,hw,_⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top w)
  have ne : Nonempty U := ⟨⟨w,hw⟩⟩
  let f := hU.fromSpec ≫ (a.family.powers.q n ≫ a.family.t)
  letI := (Spec.preimage f).hom.toAlgebra
  have base : f = Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y,U))) :=
    (Spec.map_preimage f).symm
  have ft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y,U)))) := by
    rw [← base]
    unfold f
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
  have dense : DenseRange hU.fromSpec := by
    rw [DenseRange,hU.range_fromSpec]
    exact U.isOpen.dense ⟨w,hw⟩
  exact ⟨{ R := Γ(Y,U), m := m, chart := hU.fromSpec, dense := dense,
           x := r, E := E, rel := rel, full := full, hr := hr, hd := hd,
           dim := dim, D := D, bound := bound, irr := irr, fib := fib }, base⟩
#print axioms buildSeedAtlas
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
