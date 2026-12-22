import Q473Plus.Effect.RealizedBranch
import Q473Plus.Effect.ChartPoint
import Q473Plus.Effect.DirectBoxCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial Cardinal
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
  (solve : Query K Empty → Bool)
  (target : ∀ a : Subtype (generated root (rebuilt A)), ∀ n,
    (C : SeedAtlas a.val n) → ℕ → Option (Query K (Fin C.m)))
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

def rebuiltTrial (cert : Subtype (generated root (rebuilt A)) → ℕ → ℕ → ℕ → Bool) (a : Subtype (generated root (rebuilt A))) (n u v : ℕ) : Bool :=
  atlasTest A a.val n u && cert a n u v

def rebuiltCheck (a : Subtype (generated root (rebuilt A))) (n u v : ℕ) : Bool :=
  match A a.val n with
  | none => false
  | Option.some C =>
    match target a n C v with
    | none => false
    | Option.some q => solve (principalTest C (seedFormula u) (patchBase C.E) q)

variable {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Countable K]
  (large : ℵ₀ < #Ω)
  (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
  (a : Subtype (generated root (rebuilt A))) (n : ℕ)
  (C : SeedAtlas a.val n) (present : A a.val n = some C)
  (π : a.val.family.powers.W n ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π]
  (base : C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
  (v : ℕ) (q : Query K (Fin C.m)) (read : target a n C v = some q)
  (U : Set ↥(a.val.family.powers.W n))
  (dest : ∀ (y : Fin C.m → Ω) z, chartPoint C y z → (Atlas.Query.holds id q y ↔ z ∈ U))

include large correct present base read dest in
theorem rebuiltCheck_iff (u : ℕ) :
    rebuiltCheck root A solve target a n u v = true ↔ (atlasStage A a.val n u).V n ⊆ U := by
  simp only [rebuiltCheck,atlasStage,present,read,seedStage_top]
  exact chartTest_iff C large solve correct π base _ _ U dest

include large correct present base read dest in
theorem rebuiltCheck_complete (op : IsOpen U) (ne : U.Nonempty) :
    ∃ u, atlasTest A a.val n u = true ∧ rebuiltCheck root A solve target a n u v = true := by
  obtain ⟨p,hp,sub⟩ := smaller_patch C.chart C.x C.full U op (by
    obtain ⟨_,hu,z,rfl⟩ := C.dense.inter_open_nonempty _ op ne
    exact ⟨z,hu⟩)
  refine ⟨Encodable.encode p,?_,?_⟩
  · simp only [atlasTest,present]
    rw [(seedStage_encode a.val n C.D C.chart C.x C.E C.rel p).2,livePatch_iff C.chart]
    exact hp
  · rw [rebuiltCheck_iff root A solve target large correct a n C present π base v q read U dest]
    simp only [atlasStage,present]
    rw [(seedStage_encode a.val n C.D C.chart C.x C.E C.rel p).1]
    exact sub
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

