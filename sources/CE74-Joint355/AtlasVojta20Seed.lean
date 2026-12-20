import AtlasTowerFinite
import Q473Plus.Effect.SameRankAtlas
import Q473Plus.Effect.FieldFibreTransfer
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K]
def vojtaSeedReady (a : Ranked K) (n : ℕ) : Prop :=
  LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t) ∧
  ∃ C : SeedAtlas a n, C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
    Spec.map (CommRingCat.ofHom (algebraMap K C.R))

noncomputable def vojtaSeed (a : Ranked K) (n : ℕ) : Option (SeedAtlas a n) := by
  classical
  exact if h : vojtaSeedReady a n then some h.2.choose else none

theorem vojtaSeed_compatible (a : Ranked K) (n : ℕ) (C : SeedAtlas a n)
    (eq : vojtaSeed a n = some C) :
    LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t) ∧
    C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)) := by
  classical
  by_cases h : vojtaSeedReady a n
  · have e : h.2.choose = C := Option.some.inj (by simpa only [vojtaSeed,dif_pos h] using eq)
    subst C
    exact ⟨h.1,h.2.choose_spec⟩
  · simp only [vojtaSeed,dif_neg h,reduceCtorEq] at eq

theorem vojtaSeed_active (a : Ranked K) (ha : AtlasLocal a)
    [IsIntegral a.family.B] [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    (hr : 0 < a.r) (hd : 0 < a.d) (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (bd : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r) (n : ℕ) :
    (vojtaSeed a n).isSome = true := by
  classical
  letI := ha.t
  have h : vojtaSeedReady a n := ⟨(ha.tower n).1,sameRankAtlas a hr hd dim bd
    (fun f _ => fieldFibreBound_of_topological f) n⟩
  simp only [vojtaSeed,dif_pos h,Option.isSome_some]
#print axioms vojtaSeed_compatible
#print axioms vojtaSeed_active
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
