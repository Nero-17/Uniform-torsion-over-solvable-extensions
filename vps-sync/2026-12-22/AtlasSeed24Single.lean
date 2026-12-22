import AtlasSeed23Lift
import AtlasSeed23Link
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n p : ℕ} (C : SeedAtlas a n)
    (link : Query K (Fin C.m ⊕ Fin p))

theorem seed24Single
    (point : ∀ x : Fin p → Ω, (∃ y, holds id link (Sum.elim y x)) →
      (Spec (CommRingCat.of Ω) ⟶ a.family.powers.W n))
    (sound : ∀ x y (h : holds id link (Sum.elim y x)),
      ∃ v : C.R →ₐ[K] Ω, Payload.chartPoint C.chart v = point x ⟨y,h⟩ ∧
        ∀ j, v (C.x j) = y j)
    (x : Fin p → Ω) (y z : Fin C.m → Ω)
    (hy : holds id link (Sum.elim y x)) (hz : holds id link (Sum.elim z x)) :
    y = z := by
  obtain ⟨v,hv,ev⟩ := sound x y hy
  obtain ⟨w,hw,ew⟩ := sound x z hz
  have eq : Payload.chartPoint C.chart v = Payload.chartPoint C.chart w :=
    hv.trans hw.symm
  unfold Payload.chartPoint at eq
  have maps := Spec.map_injective ((cancel_mono C.chart).mp eq)
  funext j
  exact (ev j).symm.trans ((congrArg
    (fun t : CommRingCat.of C.R ⟶ CommRingCat.of Ω => t (C.x j)) maps).trans (ew j))

theorem seed24SingleTest
    (point : ∀ x : Fin p → Ω, (∃ y, holds id link (Sum.elim y x)) →
      (Spec (CommRingCat.of Ω) ⟶ a.family.powers.W n))
    (sound : ∀ x y (h : holds id link (Sum.elim y x)),
      ∃ v : C.R →ₐ[K] Ω, Payload.chartPoint C.chart v = point x ⟨y,h⟩ ∧
        ∀ j, v (C.x j) = y j) :
    holds id (fibreLeaf 1 link 1) (Empty.elim : Empty → Ω) := by
  apply (fibreLeaf_spec id (1 : K) rfl link 1).mpr
  intro x ys bad
  have eq : (0 : Fin 2) = 1 :=
    bad.2 (seed24Single C link point sound x _ _ (bad.1 0) (bad.1 1))
  exact absurd eq (by decide)

#print axioms seed24Single
#print axioms seed24SingleTest
end Q473Plus.Effect.FiniteProof.Project19
