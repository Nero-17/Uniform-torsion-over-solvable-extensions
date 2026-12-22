import Q473Plus.Effect.TargetCheck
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
  (target : ∀ a : Subtype (generated root (atlasChild A)), ∀ n,
    (C : SeedAtlas a.val n) → ℕ → Option (Query K (Fin C.m)))

theorem target_box_count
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
      ∀ v q, target a n C v = Option.some q →
        let π := a.val.family.powers.q n ≫ a.val.family.t
        LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
        ∃ U : Set ↥(a.val.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
          (∀ (y : Fin C.m → Ω) z, chartPoint C y z → (Atlas.Query.holds id q y ↔ z ∈ U)) ∧
          ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
            z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U)
    (branches : ∀ a, 0 < a.val.r → 0 < a.val.d →
      (∃ D, (chart a).boundedEquations c Ω D) ∨
        ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧ ∃ v q, target a n C v = Option.some q)
    (a : Subtype (generated root (atlasChild A))) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    let P := generated root (atlasChild A)
    let finiteCheck := checkFibre P one solve (fun a d => (chart a).testData one d)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A (targetCheck root A decideK target))
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by

  refine direct_box_count root A c one solve chart (targetCheck root A decideK target)
    ref hc correct charts ?_ ?_ a hb
  · intro t n u v _ h z hz
    cases e : A t.val n with
    | none => simp [targetCheck,e] at h
    | some C =>
      cases hq : target t n C v with
      | none => simp [targetCheck,e,hq] at h
      | some q =>
        obtain ⟨ft,hπ,U,_,_,dest,avoid⟩ := safe t n C e v q hq
        let := ft
        have sub := (targetCheck_iff root A decideK target large decideK_ok t n C e
          (t.val.family.powers.q n ≫ t.val.family.t) hπ v q hq U dest u).mp h
        exact fun hm => avoid z hz (sub hm)
  · intro t hr hd
    rcases branches t hr hd with h | ⟨n,C,e,v,q,hq⟩
    · exact .inl h
    obtain ⟨ft,hπ,U,op,ne,dest,_⟩ := safe t n C e v q hq
    let := ft
    obtain ⟨u,h,ok⟩ := targetCheck_complete root A decideK target large decideK_ok t n C e
      (t.val.family.powers.q n ≫ t.val.family.t) hπ v q hq U dest op ne
    exact .inr ⟨n,u,v,h,ok⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
