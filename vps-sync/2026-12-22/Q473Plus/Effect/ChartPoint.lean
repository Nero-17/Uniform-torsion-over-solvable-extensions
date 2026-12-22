import Q473Plus.Effect.PrincipalTest
import Q473Plus.Effect.ImageLift
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial Cardinal
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
  {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart

def patchBase {m : ℕ} : List (Formula K (Fin m)) → Query K (Fin m)
  | [] => .atom (.zero (.coeff 0))
  | q :: qs => .both (.atom (.zero q)) (patchBase qs)

theorem patchBase_spec {m : ℕ} (E : List (Formula K (Fin m))) (y : Fin m → Ω) :
    Atlas.Query.holds id (patchBase E) y ↔ ∀ p ∈ E, chartExpression y p = 0 := by
  induction E with
  | nil => simp [patchBase,Atlas.Query.holds,Test.holds,Formula.poly]
  | cons p ps ih =>
    rw [patchBase,Atlas.Query.holds,ih,Atlas.Query.holds,Test.holds,expression_aeval]
    simp

def chartPoint (y : Fin C.m → Ω) (z : ↥(a.family.powers.W n)) : Prop :=
  ∃ v : C.R →ₐ[K] Ω, (∀ i, v (C.x i) = y i) ∧
    (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ C.chart) (IsLocalRing.closedPoint Ω) = z

theorem chartPoint_source (q : Formula K (Fin C.m))
    (y : Fin C.m → Ω) (z) (h : chartPoint C y z) :
    aeval y (q.poly id) ≠ 0 ↔ z ∈ patchOpen C.chart (aeval C.x (q.poly id)) := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [patch_value_iff,expression_aeval,expression_aeval,expression_map]
  rw [show (fun i => v (C.x i)) = y from funext hv]

theorem chartPoint_realize (y : Fin C.m → Ω) (h : Atlas.Query.holds id (patchBase C.E) y) :
    ∃ z, chartPoint C y z := by
  obtain ⟨v,hv⟩ := (patch_points C.x C.full C.E C.rel y).mp ((patchBase_spec _ _).mp h)
  exact ⟨_,v,hv,rfl⟩

theorem chartPoint_cover [Countable K] [IsAlgClosed Ω] (large : ℵ₀ < #Ω)
    (π : a.family.powers.W n ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π]
    (base : C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (z) (hz : z ∈ Set.range C.chart) :
    ∃ y : Fin C.m → Ω, Atlas.Query.holds id (patchBase C.E) y ∧ chartPoint C y z := by
  let : Countable ((a.family.powers.W n).residueField z) := residue_countable π z
  obtain ⟨y,hy,he⟩ := lift_geometric π large
    (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) z (Subsingleton.elim _ _)
  have mem : y (IsLocalRing.closedPoint Ω) ∈ patchOpen C.chart 1 := by
    rw [he]
    obtain ⟨r,rfl⟩ := hz
    exact ⟨r,by simp; exact Set.mem_univ _,rfl⟩
  obtain ⟨v,hv,_⟩ := patch_factor π C.chart base y hy 1 mem
  refine ⟨fun i => v (C.x i), (patchBase_spec _ _).mpr
    ((patch_points C.x C.full C.E C.rel _).mpr ⟨v,fun _ => rfl⟩),v,fun _ => rfl,?_⟩
  rw [hv,he]
theorem chartTest_iff [Countable K] [IsAlgClosed Ω] [Encodable K] [DecidableEq K]
    (large : ℵ₀ < #Ω) (solve : Query K Empty → Bool) (correct : ∀ q, solve q = true ↔
      Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (π : a.family.powers.W n ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π]
    (base : C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (q : Formula K (Fin C.m)) (target : Query K (Fin C.m))
    (U : Set ↥(a.family.powers.W n))
    (dest : ∀ (y : Fin C.m → Ω) z, chartPoint C y z →
      (Atlas.Query.holds id target y ↔ z ∈ U)) :
    solve (principalTest C q (patchBase C.E) target) = true ↔
      patchOpen C.chart (aeval C.x (q.poly id)) ⊆ U :=
  principalTest_iff C solve correct q _ target U (chartPoint C)
    (chartPoint_cover C large π base) (chartPoint_realize C)
    (fun y z _ => chartPoint_source C q y z) (fun y z _ => dest y z)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
