import AtlasSeed25Link
import AtlasSeed23Edge
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n : ℕ} (C B : SeedAtlas a n)

def monoModelProjection (s : Fin C.m → Fin B.m) : Query K (Fin C.m ⊕ Fin B.m) :=
  vanishes (List.ofFn (fun i : Fin C.m =>
    Formula.sub (.var (.inl i)) (.var (.inr (s i)))))

theorem monoModelProjection_spec (s : Fin C.m → Fin B.m)
    (y : Fin C.m → Ω) (x : Fin B.m → Ω) :
    holds id (monoModelProjection C B s) (Sum.elim y x) ↔ y = x ∘ s := by
  have aux {I : Type} (ps : List (Formula K I)) (z : I → Ω) :
      holds id (vanishes ps) z ↔ ∀ p ∈ ps, MvPolynomial.aeval z (p.poly id) = 0 := by
    induction ps <;> simp_all [vanishes, holds, Test.holds, Formula.poly]
  simp [monoModelProjection, aux, List.mem_ofFn, Formula.poly, sub_eq_zero, funext_iff]

theorem monoModelProjection_eqs (s : Fin C.m → Fin B.m)
    (f : C.R →ₐ[K] B.R) (gens : ∀ j, f (C.x j) = B.x (s j))
    (overChart : B.chart = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ C.chart)
    (w : B.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω) :
    holds id (monoModelProjection C B s)
      (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) ↔
      Payload.chartPoint C.chart v = Payload.chartPoint B.chart w := by
  rw [monoModelProjection_spec]
  have point : Payload.chartPoint B.chart w = Payload.chartPoint C.chart (w.comp f) := by
    unfold Payload.chartPoint
    rw [overChart, ← Category.assoc, ← Spec.map_comp]
    rfl
  rw [point]
  constructor
  · intro h
    have e : v = w.comp f := by
      apply AlgHom.ext_of_adjoin_eq_top C.full
      rintro _ ⟨j,rfl⟩
      change v (C.x j) = w (f (C.x j))
      rw [gens]
      exact congrFun h j
    rw [e]
  · intro h
    unfold Payload.chartPoint at h
    have maps := Spec.map_injective ((cancel_mono C.chart).mp h)
    funext j
    change v (C.x j) = w (B.x (s j))
    rw [← gens]
    exact congrArg (fun t : CommRingCat.of C.R ⟶ CommRingCat.of Ω => t (C.x j)) maps

theorem monoModelSameChart_eqs (w v : C.R →ₐ[K] Ω) :
    holds id (monoModelProjection C C id)
      (Sum.elim (fun j => v (C.x j)) (fun j => w (C.x j))) ↔
      Payload.chartPoint C.chart v = Payload.chartPoint C.chart w := by
  refine monoModelProjection_eqs C C id (AlgHom.id K C.R) (fun _ => rfl) ?_ w v
  change C.chart = Spec.map (𝟙 (CommRingCat.of C.R)) ≫ C.chart
  simp

#print axioms monoModelProjection_eqs
#print axioms monoModelSameChart_eqs
end Q473Plus.Effect.FiniteProof.Project19
