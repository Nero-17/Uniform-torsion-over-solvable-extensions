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

private theorem monoModelPolyEncode {I : Type} (p : MvPolynomial I K) :
    ∃ g : Formula K I, g.poly id = p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨.coeff c,rfl⟩
  | add p q hp hq =>
    obtain ⟨g,rfl⟩ := hp
    obtain ⟨h,rfl⟩ := hq
    exact ⟨.add g h,rfl⟩
  | mul_X p i hp =>
    obtain ⟨g,rfl⟩ := hp
    exact ⟨.mul g (.var i),rfl⟩

theorem monoModelPolyMap (f : C.R →ₐ[K] B.R)
    (overChart : B.chart = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ C.chart) :
    ∃ link : Query K (Fin C.m ⊕ Fin B.m),
      ∀ (T : Type) [Field T] [Algebra K T] (w : B.R →ₐ[K] T) (v : C.R →ₐ[K] T),
      holds id link (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) ↔
        Payload.chartPoint C.chart v = Payload.chartPoint B.chart w := by
  classical
  have onto : Function.Surjective (MvPolynomial.aeval (R := K) B.x) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact B.full
  choose p hp using fun i => onto (f (C.x i))
  choose g hg using fun i => monoModelPolyEncode
    (MvPolynomial.rename (Sum.inr : Fin B.m → Fin C.m ⊕ Fin B.m) (p i))
  refine ⟨vanishes (List.ofFn (fun i : Fin C.m =>
    Formula.sub (.var (.inl i)) (g i))), ?_⟩
  intro T _ _ w v
  let z : (Fin C.m ⊕ Fin B.m) → T := Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))
  have evalMap : MvPolynomial.aeval (R := K) (z ∘ Sum.inr) =
      w.comp (MvPolynomial.aeval B.x) := by
    ext i
    simp [z]
  have evalG (i : Fin C.m) : MvPolynomial.aeval z ((g i).poly id) = w (f (C.x i)) := by
    rw [hg, MvPolynomial.aeval_rename, evalMap, AlgHom.comp_apply, hp]
  have aux {I : Type} (ps : List (Formula K I)) (u : I → T) :
      holds id (vanishes ps) u ↔ ∀ q ∈ ps, MvPolynomial.aeval u (q.poly id) = 0 := by
    clear evalG evalMap hg hp
    induction ps <;> simp_all [vanishes, holds, Test.holds, Formula.poly]
  have coords : holds id (vanishes (List.ofFn (fun i : Fin C.m =>
      Formula.sub (.var (.inl i)) (g i)))) z ↔ ∀ i, v (C.x i) = w (f (C.x i)) := by
    simp [aux, List.mem_ofFn, Formula.poly, evalG, sub_eq_zero]
    <;> rfl
  have point : Payload.chartPoint B.chart w = Payload.chartPoint C.chart (w.comp f) := by
    unfold Payload.chartPoint
    rw [overChart, ← Category.assoc, ← Spec.map_comp]
    rfl
  refine coords.trans ?_
  rw [point]
  constructor
  · intro h
    have e : v = w.comp f := by
      apply AlgHom.ext_of_adjoin_eq_top C.full
      rintro _ ⟨j,rfl⟩
      exact h j
    rw [e]
  · intro h j
    unfold Payload.chartPoint at h
    have maps := Spec.map_injective ((cancel_mono C.chart).mp h)
    exact congrArg (fun t : CommRingCat.of C.R ⟶ CommRingCat.of T => t (C.x j)) maps

#print axioms monoModelPolyMap
end Q473Plus.Effect.FiniteProof.Project19
