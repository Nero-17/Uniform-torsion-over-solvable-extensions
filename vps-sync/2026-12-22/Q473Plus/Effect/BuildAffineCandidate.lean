import Q473Plus.Effect.AffineCandidate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L Ω R D : Type} [Field K] [Field L] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra L D]
    {a : Ranked K} {n m d : ℕ} (C : SeedAtlas a n)

variable [DecidableEq R] [Encodable K]

def buildAffineCandidate (φ : C.R →ₐ[K] R) (σ : D →+* R)
    (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
    (E : List (Formula K (Fin m))) (α : L) (u : D) (x : Fin d → D) (out : Cut) :
    Query K (Fin C.m) :=
  affineCandidate C E (affineEdgeData C φ r full E).2
    (localFormula r full (σ (algebraMap L D α))).val (localFormula r full (σ u)).val
    (fun i => (localFormula r full (σ (x i))).val) out

set_option maxHeartbeats 1200000 in
theorem buildAffineCandidate_safe (large : ℵ₀ < #Ω)
    [Countable L] [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {T : Scheme.{0}}
    (j : Spec (CommRingCat.of R) ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (φ : C.R →ₐ[K] R) (fst : j ≫ pullback.fst _ f = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart)
    (k : Spec (CommRingCat.of D) ⟶ T) [IsOpenImmersion k] (σ : D →+* R)
    [IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k)] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : (Spec.map (CommRingCat.ofHom σ) ≫ k) ≫ t = j ≫ pullback.snd _ f)
    (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
    (E : List (Formula K (Fin m))) (rel : relations r E)
    (α : L) (u : D) (x : Fin d → D) (out : Cut)
    (avoid : let w := u * evaluateRing α (List.ofFn x) out.2
             IsOpen (patchOpen k w) ∧ (patchOpen k w).Nonempty ∧
             ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
               y (IsLocalRing.closedPoint L) ∉ patchOpen k w) :
    let π := a.family.powers.q n ≫ a.family.t
    LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
    ∃ U : Set ↥(a.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
      (∀ (y : Fin C.m → Ω) z, chartPoint C y z →
        (Atlas.Query.holds id (buildAffineCandidate C φ σ r full E α u x out) y ↔ z ∈ U)) ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U := by
  exact affineCandidate_safe C large base f j φ fst k σ t compat r full E rel
    (affineEdgeData C φ r full E).2 (affineEdgeData_spec C φ r full E rel).2
    _ _ _ out α u x (localFormula r full (σ (algebraMap L D α))).property
    (localFormula r full (σ u)).property (fun i => (localFormula r full (σ (x i))).property) avoid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
