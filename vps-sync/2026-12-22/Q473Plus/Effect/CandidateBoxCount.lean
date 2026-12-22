import Q473Plus.Effect.RunCandidate
import Q473Plus.Effect.TargetBoxCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
open Atlas Atlas.Query MvPolynomial CategoryTheory.Limits
variable   {R Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω]
  (c : R → K) (one : R) (solve : Query R Empty → Bool)

  (chart : Subtype (generated root (atlasChild A)) → BoxChart R)

open Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable [Countable K] [IsAlgClosed Ω]
  (decideK : Query K Empty → Bool)
  {D E B : Type} [Primcodable D] [Primcodable E] [Encodable B]
  (machine : Nat.Partrec.Code) (f : D →. E)
  (input : ∀ a : Subtype (generated root (atlasChild A)), ∀ n,
    SeedAtlas a.val n → B → Option D)
  (output : ∀ a : Subtype (generated root (atlasChild A)), ∀ n,
    (C : SeedAtlas a.val n) → B → E → Option (Query K (Fin C.m)))

theorem candidate_box_count (impl : Implements machine f)
    (large : ℵ₀ < #Ω)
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

    (safe : ∀ a n (C : SeedAtlas a.val n), A a.val n = Option.some C →
      ∀ t x y q, input a n C t = Option.some x → y ∈ f x → output a n C t y = Option.some q →
        let π := a.val.family.powers.q n ≫ a.val.family.t
        LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
        ∃ U : Set ↥(a.val.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
          (∀ (y : Fin C.m → Ω) z, chartPoint C y z → (Atlas.Query.holds id q y ↔ z ∈ U)) ∧
          ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
            z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U)
    (branches : ∀ a, 0 < a.val.r → 0 < a.val.d →
      (∃ D, (chart a).boundedEquations c Ω D) ∨
        ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧ ∃ t x y q, input a n C t = Option.some x ∧ y ∈ f x ∧ output a n C t y = Option.some q)
    (a : Subtype (generated root (atlasChild A))) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    let P := generated root (atlasChild A)
    let finiteCheck := checkFibre P one solve (fun a d => (chart a).testData one d)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A (targetCheck root A decideK (fun a n C => runCandidate machine (input a n C) (output a n C))))
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by

  refine target_box_count root A c one solve chart decideK
    (fun a n C => runCandidate machine (input a n C) (output a n C))
    large decideK_ok ref hc correct charts ?_ ?_ a hb
  · intro a n C h v q hv
    obtain ⟨t,x,y,hx,hy,hq⟩ := (runCandidate_exact machine f impl
      (input a n C) (output a n C) q).mp ⟨v,hv⟩
    exact safe a n C h t x y q hx hy hq
  · intro a hr hd
    rcases branches a hr hd with h | ⟨n,C,h,t,x,y,q,hx,hy,hq⟩
    · exact .inl h
    obtain ⟨v,hv⟩ := (runCandidate_exact machine f impl
      (input a n C) (output a n C) q).mpr ⟨t,x,y,hx,hy,hq⟩
    exact .inr ⟨n,C,h,v,q,hv⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
