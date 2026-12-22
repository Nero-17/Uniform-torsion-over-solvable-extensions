import Q473Plus.Effect.PlanValid
import Q473Plus.Effect.CandidateBoxCount
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 2500000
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
  (machine : Nat.Partrec.Code) (f : Input × ℤ →. Cut)
  (generate : ∀ a : Subtype (generated root (atlasChild A)), ∀ n,
    SeedAtlas a.val n → ℕ → Option RawRequest)

theorem plan_box_count (impl : Implements machine f)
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
      ∀ t b, generate a n C t = Option.some b → planValid C Ω f b)
    (branches : ∀ a, 0 < a.val.r → 0 < a.val.d →
      (∃ D, (chart a).boundedEquations c Ω D) ∨
        ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧ ∃ t b, generate a n C t = Option.some b)
    (a : Subtype (generated root (atlasChild A))) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    let P := generated root (atlasChild A)
    let finiteCheck := checkFibre P one solve (fun a d => (chart a).testData one d)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A (targetCheck root A decideK (fun a n C => runCandidate machine (planInput (generate a n C)) (compilePlan C (generate a n C)))))
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by

  refine candidate_box_count root A c one solve chart decideK machine f
    (fun a n C => planInput (generate a n C))
    (fun a n C => compilePlan C (generate a n C))
    impl large decideK_ok ref hc correct charts ?_ ?_ a hb
  · intro a n C h t x y q hx hy hq
    cases e : generate a n C t with
    | none => simp [planInput,e] at hx
    | some b =>
      have ex : requestPayload b = x := by simpa [planInput,e] using hx
      subst x
      obtain ⟨q',eq,ok⟩ := (safe a n C h t b e).2 y hy
      have eq' : q' = q := by simpa [compilePlan,e,eq] using hq
      exact eq' ▸ ok
  · intro a hr hd
    rcases branches a hr hd with h | ⟨n,C,h,t,b,hb⟩
    · exact .inl h
    have good := safe a n C h t b hb
    obtain ⟨out,ho⟩ := good.1
    obtain ⟨q,hq,_⟩ := good.2 out ho
    exact .inr ⟨n,C,h,t,requestPayload b,out,q,by simp [planInput,hb],ho,
      by simp [compilePlan,hb,hq]⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
