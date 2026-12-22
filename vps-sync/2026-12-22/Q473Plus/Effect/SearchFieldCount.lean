import Q473Plus.Effect.NoBase
import Q473Plus.Effect.FieldSearch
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

def onSeed {S : Type 1} (o : Option S) (run : ∀ C, o = Option.some C → Option RawRequest) :
    Option RawRequest :=
  match o with
  | none => none
  | Option.some C => run C rfl

theorem onSeed_eq {S : Type 1} {o : Option S} {C : S} (h : o = Option.some C)
    (run : ∀ c, o = Option.some c → Option RawRequest) : onSeed o run = run C h := by
  subst o
  rfl

def searchField (a : Subtype (generated root (atlasChild A))) (n : ℕ) (_ : SeedAtlas a.val n)
    (t : ℕ) : Option RawRequest :=
  onSeed (A a.val n) fun C eq =>
    letI := (compatible a n C eq).1
    (Encodable.decode (α := ℕ × ℕ) t).bind fun p =>
      (D p.1).generate C (compatible a n C eq).2 ext big prime refs p.2

theorem search_field_count (impl : Implements machine f)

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
      Q473Plus.Effect.Degree.familyBound root.family
        (countFamilies (measure P) (Candidate.searched (measure P) read verify found)
          (start root (atlasChild A))) := by
  apply plan_family_bound_without_base root A c one solve chart decideK machine f
    (searchField root A f D ext prime refs big compatible) impl big decideK_ok ref hc correct charts _ _
  · intro a n C eq t b hb
    letI := (compatible a n C eq).1
    unfold searchField at hb
    rw [onSeed_eq eq] at hb
    obtain ⟨⟨i,k⟩,_,hk⟩ := Option.bind_eq_some_iff.mp hb
    exact (D i).safe C (compatible a n C eq).2 ext big prime refs k b hk
  · intro a hr hd
    rcases branches a hr hd with h | ⟨n,C,h,i,dom⟩
    · exact Or.inl h
    letI := (compatible a n C h).1
    obtain ⟨k,b,hk⟩ := (D i).hit C (compatible a n C h).2 ext big prime refs dom
    refine Or.inr ⟨n,C,h,Encodable.encode (i,k),b,?_⟩
    unfold searchField
    rw [onSeed_eq h]
    simp only [Encodable.encodek, Option.bind_some]
    exact hk
#print axioms search_field_count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
