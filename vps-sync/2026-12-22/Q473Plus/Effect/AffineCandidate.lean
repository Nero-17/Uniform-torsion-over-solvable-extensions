import Q473Plus.Effect.AffineCutSpec
import Q473Plus.Effect.AffineEdgeGiven
import Q473Plus.Effect.SafePower
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L Ω R D : Type} [Field K] [Field L] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra L D]
    {a : Ranked K} {n m d : ℕ} (C : SeedAtlas a n)

def affineCandidate (E : List (Formula K (Fin m))) (g : Fin C.m → Formula K (Fin m))
    (α' s : Formula K (Fin m)) (X : Fin d → Formula K (Fin m)) (out : Cut) : Query K (Fin C.m) :=
  let exc := cutProductQuery α' s X out
  exceptionalSeed 1 (patchBase E) exc exc (edgeList C g (List.finRange C.m))

set_option maxHeartbeats 1200000 in
theorem affineCandidate_safe (large : ℵ₀ < #Ω)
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
    (g : Fin C.m → Formula K (Fin m)) (hg : ∀ i, chartExpression r (g i) = φ (C.x i))
    (α' s : Formula K (Fin m)) (X : Fin d → Formula K (Fin m)) (out : Cut)
    (α : L) (u : D) (x : Fin d → D)
    (ha : chartExpression r α' = σ (algebraMap L D α))
    (hs : chartExpression r s = σ u)
    (hx : ∀ i, chartExpression r (X i) = σ (x i))
    (avoid : let w := u * evaluateRing α (List.ofFn x) out.2
             IsOpen (patchOpen k w) ∧ (patchOpen k w).Nonempty ∧
             ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
               y (IsLocalRing.closedPoint L) ∉ patchOpen k w) :
    let π := a.family.powers.q n ≫ a.family.t
    LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
    ∃ U : Set ↥(a.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
      (∀ (y : Fin C.m → Ω) z, chartPoint C y z →
        (Atlas.Query.holds id (affineCandidate C E g α' s X out) y ↔ z ∈ U)) ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U := by
  let U := patchOpen k (u * evaluateRing α (List.ofFn x) out.2)
  let exc := cutProductQuery α' s X out
  have edge := affine_edge_given C (Ω := Ω) φ r full E g rel hg
  have he := fun y w (_ : Atlas.Query.holds id (patchBase E) y) =>
    affine_cut_spec (Ω := Ω) k σ r α' s X out α u x ha hs hx y w
  refine safe_power C large base f j _ t compat Uᶜ Uᶜ ?_ ?_ ?_
    (patchBase E) exc exc (edgeList C g (List.finRange C.m))
    (affineRef (K := K) r) ?_ ?_ he he
  · rw [Set.union_self]; exact avoid.1.isClosed_compl
  · rw [Set.union_self,compl_compl]; exact avoid.2.1
  · rw [Set.union_self]; exact avoid.2.2
  · rw [fst]; exact edge.1
  · rw [fst]; exact edge.2
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
