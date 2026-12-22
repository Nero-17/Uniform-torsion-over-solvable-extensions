import Q473Plus.Effect.SeedStage
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]

structure SeedAtlas (a : Ranked K) (n : ℕ) where
  R : Type
  [ringR : CommRing R]
  [domainR : IsDomain R]
  [alg : Algebra K R]
  m : ℕ
  chart : Spec (CommRingCat.of R) ⟶ a.family.powers.W n
  [openChart : IsOpenImmersion chart]
  dense : DenseRange chart
  x : Fin m → R
  E : List (Formula K (Fin m))
  rel : relations x E
  full : Algebra.adjoin K (Set.range x) = ⊤
  [smooth : Smooth a.family.π]
  [irrBase : IrreducibleSpace a.family.B]
  hr : 0 < a.r
  hd : 0 < a.d
  dim : topologicalKrullDim a.family.B ≤ a.d.pred
  D : ℕ → ℕ
  bound : ∀ i < n, topologicalKrullDim (a.family.powers.W i) < D i
  irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.family.powers.p i ⁻¹' {b})
  fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))

def atlasTest (a : Ranked K) (n i : ℕ) : Bool :=
  match A a n with
  | none => false
  | some C => seedValid C.x C.E C.rel i

noncomputable def atlasStage (a : Ranked K) (n i : ℕ) : Stage a n :=
  match A a n with
  | none => ⟨fun _ => ∅,fun _ => 0⟩
  | some C => seedStage a n C.D C.chart C.x i

theorem atlasStage_sound (a : Ranked K) (n i : ℕ) (ok : atlasTest A a n i = true) :
    (atlasStage A a n i).Valid := by
  unfold atlasTest at ok
  unfold atlasStage
  cases h : A a n with
  | none => simp [h] at ok
  | some C =>
    rw [h] at ok
    let := C.smooth
    let := C.irrBase
    let := C.openChart
    exact seedStage_valid a n C.D C.chart C.x C.E C.rel C.hr C.hd C.dim
      C.bound C.irr C.fib i ok
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
