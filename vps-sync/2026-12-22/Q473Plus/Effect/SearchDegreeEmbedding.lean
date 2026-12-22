import Q473Plus.Effect.SearchFieldCount
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 2500000
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
open Atlas Atlas.Query MvPolynomial CategoryTheory.Limits
variable   {R Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω]
  (c : R → K) (one : R) (solve : Query R Empty → Bool)

  (chart : Subtype (generated root (atlasChild A)) → BoxChart R)

open Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable [Countable K] [IsAlgClosed Ω]
  (decideK : Query K Empty → Bool)
  (machine : Nat.Partrec.Code) (f : Input × ℤ →. Cut)
  (D : ℕ → AtlasField K Ω f) (ext : NormalizedExtension) (prime : Atlas.Query.SimmonsTowsner Ω)
  (refs : SchemeCitations) (big : ℵ₀ < #Ω)
  (compatible : ∀ a : Subtype (generated root (atlasChild A)), ∀ n (C : SeedAtlas a.val n),
    A a.val n = Option.some C → LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) ∧
      C.chart ≫ (a.val.family.powers.q n ≫ a.val.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)))

open Q473Plus.Effect.Degree
theorem search_field_degree_embedding {J : Type} (E : Set (MvPolynomial J K)) (d : ℕ)
    (same : root.family = coefficientFamily E d) (impl : Implements machine f)

    (decideK_ok : ∀ q, decideK q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (ref : HermannBound Ω) (hc : c one = 1)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (charts : ∀ a, ∀ b, a.val.family.valid b →
      let q := chart a
      let F := a.val.family
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
        (j : Spec (CommRingCat.of A) ⟶ pullback F.π b)
        (_ : IsOpenImmersion j) (w : A) (x : Fin q.n → A) (z : Fin q.l → K),
        j ≫ pullback.snd F.π b = Spec.map (CommRingCat.ofHom (algebraMap K A)) ∧
        (∀ y : F.points b, (pullback.lift y.val (𝟙 _) (y.property.1.trans (Category.id_comp b).symm) :
          Spec (CommRingCat.of K) ⟶ pullback F.π b) (IsLocalRing.closedPoint K) ∈ patchOpen j w) ∧
        Algebra.adjoin K (Set.range x) = ⊤ ∧
        Atlas.Query.holds c q.base (algebraMap K Ω ∘ z) ∧
        ∀ i, aeval x ((q.g i).poly (familyCoeff c z)) = 0)

    (branches : ∀ a, 0 < a.val.r → 0 < a.val.d →
      (∃ D, (chart a).boundedEquations c Ω D) ∨
        ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧ ∃ i, (D i).dominates a.val n)
    :
    let P := generated root (atlasChild A)
    let finiteCheck := checkFibre P one solve (fun a d => (chart a).testData one d)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A (targetCheck root A decideK (fun a n C => runCandidate machine (planInput (searchField root A f D ext prime refs big compatible a n C)) (compilePlan C (searchField root A f D ext prime refs big compatible a n C)))))
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      ∀ a : Fin d → K, Nonempty (coefficientFibre E d a ↪
        Fin (countFamilies (measure P) (Candidate.searched (measure P) read verify found)
          (start root (atlasChild A)))) := by
  obtain ⟨found,bound⟩ := search_field_count root A c one solve chart decideK machine f
    D ext prime refs big compatible impl decideK_ok ref hc correct charts branches
  refine ⟨found,fun a => coefficient_family_bound E a ?_⟩
  exact same ▸ bound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
