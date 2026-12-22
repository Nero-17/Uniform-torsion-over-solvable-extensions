import Q473Plus.Effect.PlanFamilyBound
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 2500000
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]
  (root : Ranked K) (child : Ranked K → ∀ n : ℕ, ℕ → Option (Fin n) → Ranked K)
  (finiteCheck : Subtype (generated root child) → ℕ → Bool)
  (test : Subtype (generated root child) → ℕ → ℕ → ℕ → Bool)

theorem direct_count_without_base
    (finiteSound : ∀ a d, finiteCheck a d = true → ∀ b, a.val.family.valid b →
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤ d)
    (positiveSound : ∀ a n u v, test a n u v = true →
      (∀ j, Prod.Lex (· < ·) (· < ·) (child a.val n u j).rank a.val.rank) ∧
      geometricStep (generated root child) a (.projection n (descend root child a n u none)
        (fun j => descend root child a n u (some j))))
    (branches : ∀ a, 0 < a.val.r → 0 < a.val.d →
      (∃ d, finiteCheck a d = true) ∨ ∃ n u v, test a n u v = true)
    :
    let P := generated root child
    let read := directRead root child
    let verify := directVerify root child finiteCheck test
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      ∀ (a : Subtype (generated root child)) b, a.val.family.valid b → Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by
  intro P read verify
  have found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true := by
    intro x
    by_cases hz : x.val.r = 0 ∨ x.val.d = 0
    · refine ⟨Encodable.encode (Sum.inl 0 : Trial),?_⟩
      simp only [Candidate.accepts,read,verify,directVerify,directRead,trial_code,hz,
        decide_true,Bool.true_or,Candidate.decreases,Bool.and_self]
    rcases branches x (by omega) (by omega) with ⟨d,hd⟩ | ⟨n,u,v,h⟩
    · refine ⟨Encodable.encode (Sum.inl d : Trial),?_⟩
      simp only [Candidate.accepts,read,verify,directVerify,directRead,trial_code,hd,
        Bool.or_true,Candidate.decreases,Bool.and_self]
    · refine ⟨Encodable.encode (Sum.inr (n,u,v) : Trial),?_⟩
      have drop := (positiveSound x n u v h).1
      simp only [Candidate.accepts,read,verify,directVerify,directRead,trial_code,h,
        Bool.true_and,Candidate.decreases,Bool.and_eq_true_iff,decide_eq_true_eq]
      exact ⟨Candidate.drops_complete (measure P) (drop none),
        fun i => Candidate.drops_complete (measure P) (drop (some i))⟩
  refine ⟨found,fun a b hb => verified_count P read verify found ?_ a hb⟩
  intro x i
  unfold read verify directRead directVerify
  cases trial i with
  | inl d =>
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    rintro (hz | hf)
    · exact hz.imp_right Or.inl
    · exact Or.inr (Or.inr (finiteSound x d hf))
  | inr p =>
    obtain ⟨n,u,v⟩ := p
    exact fun h => (positiveSound x n u v h).2
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
  (finiteCheck : Subtype (generated root (atlasChild A)) → ℕ → Bool)
  (cert : Subtype (generated root (atlasChild A)) → ℕ → ℕ → ℕ → Bool)

theorem certified_count_without_base
    (finiteSound : ∀ a d, finiteCheck a d = true → ∀ b, a.val.family.valid b →
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤ d)
    (avoid : ∀ a n u v, atlasTest A a.val n u = true → cert a n u v = true →
      ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
        z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (atlasStage A a.val n u).V n)
    (branches : ∀ a, 0 < a.val.r → 0 < a.val.d →
      (∃ d, finiteCheck a d = true) ∨ ∃ n u v, atlasTest A a.val n u = true ∧ cert a n u v = true)
    :
    let P := generated root (atlasChild A)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A cert)
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      ∀ (a : Subtype (generated root (atlasChild A))) b, a.val.family.valid b → Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by
  refine direct_count_without_base root (atlasChild A) finiteCheck (projectionTrial root A cert) finiteSound
    ?_ ?_
  · intro x n u v h
    obtain ⟨ok,yes⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨drop,base,fib⟩ := geometricChild_spec (atlasStage A) (atlasTest A)
      (atlasStage_sound A) x.val n u ok
    exact ⟨drop,(atlasStage A x.val n u).V,base,fib,avoid x n u v ok yes⟩
  · intro x hr hd
    simpa only [projectionTrial,Bool.and_eq_true_iff] using branches x hr hd
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
open Atlas Atlas.Query MvPolynomial CategoryTheory.Limits
variable   {R Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω]
  (c : R → K) (one : R) (solve : Query R Empty → Bool)

  (chart : Subtype (generated root (atlasChild A)) → BoxChart R)
  (cert : Subtype (generated root (atlasChild A)) → ℕ → ℕ → ℕ → Bool)
theorem direct_box_count_without_base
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
    (avoid : ∀ a n u v, atlasTest A a.val n u = true → cert a n u v = true →
      ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
        z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (atlasStage A a.val n u).V n)
    (branches : ∀ a, 0 < a.val.r → 0 < a.val.d →
      (∃ D, (chart a).boundedEquations c Ω D) ∨ ∃ n u v, atlasTest A a.val n u = true ∧ cert a n u v = true)
    :
    let P := generated root (atlasChild A)
    let finiteCheck := checkFibre P one solve (fun a d => (chart a).testData one d)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A cert)
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      ∀ (a : Subtype (generated root (atlasChild A))) b, a.val.family.valid b → Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by
  obtain ⟨sound,complete⟩ := box_terminal (generated root (atlasChild A)) c one solve chart
    ref hc correct charts
  refine certified_count_without_base root A _ cert sound avoid ?_
  intro t hr hd
  exact (branches t hr hd).imp_left (complete t)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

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

theorem target_box_count_without_base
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
    :
    let P := generated root (atlasChild A)
    let finiteCheck := checkFibre P one solve (fun a d => (chart a).testData one d)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A (targetCheck root A decideK target))
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      ∀ (a : Subtype (generated root (atlasChild A))) b, a.val.family.valid b → Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by

  refine direct_box_count_without_base root A c one solve chart (targetCheck root A decideK target)
    ref hc correct charts ?_ ?_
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

theorem candidate_box_count_without_base (impl : Implements machine f)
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
    :
    let P := generated root (atlasChild A)
    let finiteCheck := checkFibre P one solve (fun a d => (chart a).testData one d)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A (targetCheck root A decideK (fun a n C => runCandidate machine (input a n C) (output a n C))))
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      ∀ (a : Subtype (generated root (atlasChild A))) b, a.val.family.valid b → Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by

  refine target_box_count_without_base root A c one solve chart decideK
    (fun a n C => runCandidate machine (input a n C) (output a n C))
    large decideK_ok ref hc correct charts ?_ ?_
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

theorem plan_box_count_without_base (impl : Implements machine f)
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
    :
    let P := generated root (atlasChild A)
    let finiteCheck := checkFibre P one solve (fun a d => (chart a).testData one d)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A (targetCheck root A decideK (fun a n C => runCandidate machine (planInput (generate a n C)) (compilePlan C (generate a n C)))))
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      ∀ (a : Subtype (generated root (atlasChild A))) b, a.val.family.valid b → Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by

  refine candidate_box_count_without_base root A c one solve chart decideK machine f
    (fun a n C => planInput (generate a n C))
    (fun a n C => compilePlan C (generate a n C))
    impl large decideK_ok ref hc correct charts ?_ ?_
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

theorem plan_family_bound_without_base (impl : Implements machine f)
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
    :
    let P := generated root (atlasChild A)
    let finiteCheck := checkFibre P one solve (fun a d => (chart a).testData one d)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A (targetCheck root A decideK (fun a n C => runCandidate machine (planInput (generate a n C)) (compilePlan C (generate a n C)))))
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      Q473Plus.Effect.Degree.familyBound root.family
        (countFamilies (measure P) (Candidate.searched (measure P) read verify found)
          (start root (atlasChild A))) := by
  obtain ⟨found,all⟩ := plan_box_count_without_base root A c one solve chart decideK machine f generate
    impl large decideK_ok ref hc correct charts safe branches
  exact ⟨found,fun b hb => all (start root (atlasChild A)) b hb⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

