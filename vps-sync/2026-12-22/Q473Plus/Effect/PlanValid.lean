import Q473Plus.Effect.AffineRequest
import Q473Plus.Effect.AffinePlan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query Cardinal NumberField
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L Ω R S J I : Type} [Field K] [Field L] [NumberField L] [DecidableEq L]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field S] [Algebra L S]
    [Fintype J] [Encodable J] [DecidableEq J] [Fintype I]
    [CommRing R] [Algebra K R] [DecidableEq R] [Encodable K]
    {a : Ranked K} {n m d e b c l z q : ℕ} (C : SeedAtlas a n)

def planValid (Ω : Type) [Field Ω] [Algebra K Ω] (solver : Input × ℤ →. Cut)
    (b : RawRequest) : Prop :=
  (∃ out, out ∈ solver (requestPayload b)) ∧ ∀ out ∈ solver (requestPayload b),
    ∃ q, readPlan C b.1 out = Option.some q ∧
    let π := a.family.powers.q n ≫ a.family.t
    LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
    ∃ U : Set ↥(a.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
      (∀ (y : Fin C.m → Ω) z, chartPoint C y z → (Atlas.Query.holds id q y ↔ z ∈ U)) ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U

def packPlan {D : Type} [CommRing D] [Algebra L D] (φ : C.R →ₐ[K] R) (σ : D →+* R)
    (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
    (E : List (Formula K (Fin m))) (α : L) (u : D) (x : Fin d → D) :
    AffinePlan K C.m :=
  ⟨m,d,E,(affineEdgeData C φ r full E).2,
    (localFormula r full (σ (algebraMap L D α))).val,(localFormula r full (σ u)).val,
    fun i => (localFormula r full (σ (x i))).val⟩

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 3000 in
theorem affinePlan_valid (basis : Module.Basis (Fin z) ℤ (𝓞 L))
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix basis (basis i))
    (A : J → Subalgebra L S) (h₀ t₀ : J → Sˣ)
    (H : Fin l → S × (∀ j, A j)) (hh : ∀ i, H i ∈ tupleSpace A h₀ t₀ (1,0))
    (pivot : ∀ j, ∃ i, (H i).1 = (↑(h₀ j) : S)⁻¹)
    (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h₀ t₀ (-1,e)) (ha : 0 < e)
    (W : J → S × (∀ j, A j)) (ht : ∀ j, W j ∈ tupleSpace A h₀ t₀ (b,-1))
    (units : ∀ j, IsUnit ((W j).2 j))
    (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L)
    (eq : ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ u, (H (w k u)).1) =
      s.1 * ((H i).1 * ((W j).1 * (H q).1 ^ c)^e))


    (sn : s ≠ 0) (i : J) {d : ℕ} (x : Fin d → A i)
    (span : Algebra.adjoin L (Set.range x) = ⊤)
    (eqs : List (Atlas.Formula L (Fin d))) (eqrel : relations x eqs)
    (α : L) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : Packet) (hp : realizesPair A H W α b c i x p.1) 
(large : ℵ₀ < #Ω)
    [Countable L] [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {T : Scheme.{0}}
    (j : Spec (CommRingCat.of R) ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (φ : C.R →ₐ[K] R) (fst : j ≫ pullback.fst _ f = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart)
    (k : Spec (CommRingCat.of (A i)) ⟶ T) [IsOpenImmersion k] (σ : A i →+* R)
    [IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k)] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : (Spec.map (CommRingCat.ofHom σ) ≫ k) ≫ t = j ≫ pullback.snd _ f)
    (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
    (E : List (Formula K (Fin m))) (rel : relations r E)
    (baseT : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap L (A i))))
    (solver : Input × ℤ →. Cut) (D : T.Modules) (g : T ⟶ projective I) (enum : Fin q ≃ I)
    (applySolver : onEmptyPatch t D g solver) (ext : NormalizedExtension)
    (field : Coeff) (hf : Represents field α)
    (P : ChartSystem k (posCoords A H i b c)) (Q : ChartSystem k (negCoords A H W i c))
    (laws : presentedEmpty t k D g enum α x field (equations α gen eqs) p P Q) :
    let N := absoluteCut (targetThreshold (b := b) (c := c) U M) (traceDiscriminant M)
    planValid C Ω solver (Encodable.encode (packPlan C φ σ r full E α (s.2 i) x),
      field,equations α gen eqs,p,N) := by
  intro N
  have valid := affineRequest_safe C (b := b) (c := c) basis M table A h₀ t₀ H hh pivot s hs ha
    W ht units U eq sn i x span eqs eqrel α gen p hp large base f j φ fst k σ t compat r full E rel
    baseT solver D g enum applySolver ext field hf P Q laws
  exact ⟨valid.1,fun out ho => ⟨_,readPlan_encode C (packPlan C φ σ r full E α (s.2 i) x) out,
    valid.2 out ho⟩⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
