import HilbertSeed

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [DecidableEq K] [Encodable K]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]

include C in
theorem hilbertBaseInput {R : Type} [CommRing R] [IsDomain R]
    (j : Spec (CommRingCat.of R) ⟶ a.family.powers.W n)
    [IsOpenImmersion j] (dense : DenseRange j) :
    ∃ B : SeedAtlas a n, Set.range B.chart = Set.range j ∧
      B.chart ≫ (a.family.powers.q n ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K B.R)) := by
  let f := j ≫ (a.family.powers.q n ≫ a.family.t)
  letI := (Spec.preimage f).hom.toAlgebra
  have base : f = Spec.map (CommRingCat.ofHom (algebraMap K R)) :=
    (Spec.map_preimage f).symm
  have ft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
    rw [← base]
    unfold f
    infer_instance
  have alg : Algebra.FiniteType K R :=
    RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft)
  obtain ⟨m,x,E,rel,full⟩ := hilbertPresentation alg
  letI := C.smooth
  letI := C.irrBase
  exact ⟨{ R := R, m := m, chart := j, dense := dense, x := x, E := E, rel := rel,
           full := full, hr := C.hr, hd := C.hd, dim := C.dim, D := C.D,
           bound := C.bound, irr := C.irr, fib := C.fib }, rfl, base⟩

include C in
theorem hilbertBaseFamily [IsIntegral (a.family.powers.W n)]
    {ι : Type} (U : ι → (a.family.powers.W n).Opens)
    (aff : ∀ i, IsAffineOpen (U i)) (ne : ∀ i, Nonempty (U i)) :
    ∃ B : ι → SeedAtlas a n, ∀ i, Set.range (B i).chart = (U i : Set _) ∧
      (B i).chart ≫ (a.family.powers.q n ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K (B i).R)) := by
  have h (i : ι) : ∃ D : SeedAtlas a n, Set.range D.chart = (U i : Set _) ∧
      D.chart ≫ (a.family.powers.q n ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K D.R)) := by
    letI := ne i
    have dense : DenseRange (aff i).fromSpec := by
      rw [DenseRange, (aff i).range_fromSpec]
      obtain ⟨w⟩ := ne i
      exact (U i).isOpen.dense ⟨w.val,w.property⟩
    obtain ⟨B,h,b⟩ := hilbertBaseInput C (R := Γ(a.family.powers.W n,U i)) (aff i).fromSpec dense
    exact ⟨B,h.trans (aff i).range_fromSpec,b⟩
  choose B hB using h
  exact ⟨B,hB⟩

include C in
theorem hilbertBaseOpen [IsIntegral (a.family.powers.W n)]
    (U : (a.family.powers.W n).Opens) (hU : IsAffineOpen U) (ne : Nonempty U) :
    ∃ D : SeedAtlas a n, D.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K D.R)) ∧ Set.range D.chart = (U : Set _) := by
  obtain ⟨B,h⟩ := hilbertBaseFamily C (fun _ : Unit => U) (fun _ => hU) (fun _ => ne)
  exact ⟨B (), (h ()).2, (h ()).1⟩

end Q473Plus.Effect.FiniteProof.Project19


