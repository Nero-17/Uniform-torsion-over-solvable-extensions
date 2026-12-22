import Q473Plus.Effect.IntrinsicBetti
import Q473Plus.Effect.EmbedAut
import Q473Plus.Effect.FixedCyclotomic
open Q473Plus.Effect.Atlas UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open MvPolynomial
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V]
set_option maxHeartbeats 3600000 in
theorem galois_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d p : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hm : 0 < A.dim)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (analytic : GeometricUniformisation) (factor : MilneGeometricFactor P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {D₀ : Type} (μ : P.variety.Points → D₀) (injμ : Function.Injective μ)
    (dual : ↥(geometricEndRing P.variety) → D₀ → D₀)
    (adjμ : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (F : WeilFamily P.variety identify) {R₀ : Type} [Encodable R₀]
    (count : Count) (c : R₀ → (AlgebraicClosure K)) (one : R₀) (hone : c one = 1)
    (hc : ∀ r, c r ∈ IntermediateField.adjoin ℚ
      {ζ : AlgebraicClosure K | ζ^(level A.dim) = 1})
    (decideSentence : Query R₀ Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure K) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence q = true ↔ Query.holds c q (Empty.elim : Empty → Ω))
    (he : Module.finrank ℚ K ≤ d)
    {Y : Type} {W : Y → Type} [∀ y, AddCommGroup (W y)]
    [∀ y, Module (AlgebraicClosure K) (W y)] [∀ y, FiniteDimensional (AlgebraicClosure K) (W y)]
    {r : ℕ} (rank : ∀ y, finrank (AlgebraicClosure K) (W y) = r)
    (embed : ∀ y, (W y ≃ₗ[AlgebraicClosure K] (Fin r → AlgebraicClosure K)) →
      Fin p → AlgebraicClosure K)
    {m : ℕ} (slots : Fin m → Fin r → Fin p)
    {l s b t : ℕ}
    (ambient : Fin l → Formula (R₀ ⊕ Fin p) (Fin 1 × Fin r))
    (lawGraph : Fin t → Formula (R₀ ⊕ Fin p) (Fin 3 × Fin r))
    (divisors : Fin s → Formula (R₀ ⊕ (Fin b ⊕ Fin p)) (Fin r))
    (divisorChart : Query R₀ (Fin b ⊕ Fin p))
    (baseChart : Query R₀ (Fin p))
    (power : ℕ → R₀) {w h : ℕ} (indices : Fin (w+w) × Fin r × Fin r ≃ Fin h)
    (mark : Fin (w+w) → Fin r → Fin p) (origin : Fin r → Fin p)
:
    let variety := Query.coneQuery one ambient
    let addition := Query.coneQuery one lawGraph
    let validTest := Query.both baseChart (Query.polarizedFamily one A.dim power indices mark origin
      variety addition (fun i => (ambient i).recode Formula.coeff (fun j => .var j.2)) divisors divisorChart)
    let X := Query.coneIdeal (Ω := AlgebraicClosure K) c ambient
    let Z := Query.coneIdeal (Ω := AlgebraicClosure K) c lawGraph
    let hx : ∀ y, Query.holds c validTest y → (X y).IsRadical :=
      fun y _ => Query.coneIdeal_radical c ambient y
    let hg : ∀ y, Query.holds c validTest y → (Z y).IsRadical :=
      fun y _ => Query.coneIdeal_radical c lawGraph y
    let vx : ∀ y, Query.holds c validTest y → ∀ z, Query.holds c variety (Sum.elim y z) ↔
        z ∈ zeroLocus (AlgebraicClosure K) (X y) := fun y _ => Query.coneQuery_spec c one ambient y
    let vg : ∀ y, Query.holds c validTest y → ∀ z, Query.holds c addition (Sum.elim y z) ↔
        z ∈ zeroLocus (AlgebraicClosure K) (Z y) := fun y _ => Query.coneQuery_spec c one lawGraph y
    ∀ (separated : decideSentence (Query.separationSentence one validTest slots variety addition) = true)
    (S₀ : ∀ y, Set (Fin 1 → W y)) (G₀ : ∀ y, Set (Fin 3 → W y))
    (hs : ∀ y f z, Query.holds c variety (Sum.elim (embed y f) z) ↔ Query.inFrame f z ∈ S₀ y)
    (hg₀ : ∀ y f z, Query.holds c addition (Sum.elim (embed y f) z) ↔ Query.inFrame f z ∈ G₀ y)
    (v : ∀ y, Fin m → W y) (hn : ∀ y i, v y i ≠ 0)
    (marks : ∀ y i f, embed y f ∘ slots i = normalizeProjective (f (v y i)) (by simp [hn]))
    (forget : ∀ y z f g, embed y f = embed z g → y = z)
    (hv : ∀ x, Query.holds c validTest x ↔ ∃ y f, embed y f = x)
    (D : PresentationCode R₀ p)
    (encode : Y → Fin D.1 → AlgebraicClosure K) (hinj : Function.Injective encode)
    (charts : ∀ x : Fin D.1 → AlgebraicClosure K, D.2.2.1.holds c x ↔ x ∈ Set.range encode)
    (graph : ∀ q x, Joint.relation D.2.2.2 c q x ↔ framed embed encode q x)
    (models : ∀ (L : Type) [Field L] [Algebra (AlgebraicClosure K) L],
      ∀ t y, Joint.relation D.2.2.2 c t (y : Fin D.1 → AlgebraicClosure L) →
        ¬ Algebra.IsAlgebraic (AlgebraicClosure K)
          (IntermediateField.adjoin (AlgebraicClosure K) (Set.range y)) →
        canonicalModel (AlgebraicClosure K)
          (IntermediateField.adjoin (AlgebraicClosure K) (Set.range y))),
    let sep : ∀ u y, Query.holds c validTest u → Query.holds c validTest y → X u = X y → Z u = Z y →
        (∀ t, u ∘ slots t = y ∘ slots t) → u = y :=
      (Query.separationSentence_spec c one validTest slots ambient lawGraph).mp
        ((correct (AlgebraicClosure K) _).mp separated)
    let moves := Query.exists_frame_move c one ambient lawGraph slots embed S₀ G₀ hs hg₀ v hn marks
      validTest (fun y f => (hv _).mpr ⟨y,f,rfl⟩) sep
    let move := moves.choose
    let transport := moves.choose_spec
    let cov : ∀ (M : (Matrix (Fin r) (Fin r) (AlgebraicClosure K))ˣ) x, Query.holds c validTest x →
      let u := move (Query.frameEquiv M) x
      (∀ z, Query.holds c variety (Sum.elim x z) ↔ Query.actTuple M.val z ∈ zeroLocus (AlgebraicClosure K) (X u)) ∧
      (∀ z, Query.holds c addition (Sum.elim x z) ↔ Query.actTuple M.val z ∈ zeroLocus (AlgebraicClosure K) (Z u)) ∧
      ∀ t, ∃ h : M.val.mulVec (x ∘ slots t) ≠ 0,
        u ∘ slots t = normalizeProjective (M.val.mulVec (x ∘ slots t)) h := by
      intro M x valid
      obtain ⟨y,f,rfl⟩ := (hv x).mp valid
      dsimp only
      rw [show move (Query.frameEquiv M) (embed y f) = _ from transport y f (Query.frameEquiv M)]
      exact ⟨Query.cone_change c one ambient (embed y) (S₀ y) (hs y) f M,
        Query.cone_change c one lawGraph (embed y) (G₀ y) (hg₀ y) f M,
        fun i => Query.slot_change (embed y) (slots i) (v y i) (hn y i) (marks y i) f M⟩
    let q := Query.familyAction validTest one variety addition
    let action : ∀ (M : (Matrix (Fin r) (Fin r) (AlgebraicClosure K))ˣ) x y,
      Query.holds c validTest x → (
      (Query.holds c q (Sum.elim (fun ij => M.val ij.1 ij.2) (Sum.elim x y)) ∧
        ∀ t, ∃ h : M.val.mulVec (x ∘ slots t) ≠ 0,
          y ∘ slots t = normalizeProjective (M.val.mulVec (x ∘ slots t)) h) ↔
        move (Query.frameEquiv M) x = y) := by
      intro M x y h
      obtain ⟨tx,tg,tm⟩ := cov M x h
      have hu : Query.holds c validTest (move (Query.frameEquiv M) x) := by
        obtain ⟨a,f,rfl⟩ := (hv x).mp h
        exact (hv _).mpr ⟨a,f.trans _,(transport a f _).symm⟩
      exact Query.family_separates c one validTest variety addition X Z hx hg vx vg slots sep
        M x y _ hu tx tg tm
    let orbit := fun x y => Query.holds c validTest x ∧ ∃ g, move g x = y
    let orbitTest := Query.unitExists one r (Query.guardedAction validTest slots one q)
    let ho := Query.guardedAction_spec c one hone validTest slots q move action
    let change : ∀ y f g, orbit (embed y f) (embed y (f.trans g)) :=
      fun y f g => ⟨(hv _).mpr ⟨y,f,rfl⟩,g,transport y f g⟩
    let recover : ∀ y f z, orbit (embed y f) z → ∃ g, embed y (f.trans g) = z :=
      fun y f z h => h.2.imp fun g hg => (transport y f g).symm.trans hg
    let check := Query.checkOrbit decideSentence one validTest orbitTest
    let qe := Query.checkOrbit_spec c decideSentence (correct (AlgebraicClosure K)) one validTest orbitTest
      (fun q => ∃ y f, embed y f = q) orbit hv ho
    let witness := framed_witness c (fun q => ∃ y f, embed y f = q) orbit check qe D embed
      encode hinj (fun y => ⟨LinearEquiv.ofFinrankEq _ _ (by simp [rank])⟩)
      change recover forget (fun _ => Iff.rfl) charts graph
    let u := Nat.find (level_exists A.dim)
    let base := productWeil P identify F u
    let G := ↥(division B.variety.Points (3^u))
    let ρ := levelAction P.variety identify (divisionPair P.points (3^u))
    let γ := realConjugation P.variety identify
    ∀ (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L) (e : ↥(groundOrder A) ≃+* ↥L)
      (Λ : AddSubgroup V) {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      (i : V →+ U) (inj : Function.Injective i)
      (t : ↥(division (U ⧸ Λ.map i) (3^u)) ≃+ ↥(division A.Points (3^u))),
    let ι := productMatrix B P identify e
    ∀ (a : R →+* Module.End ℝ U) (comm : ∀ (z : R) v, i (z • v) = a z (i v))
    (pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ)
    (nat : ∀ (z : L) x, (t.symm (groundLevel (3^u) e z x)).val =
      QuotientAddGroup.map (Λ.map i) (Λ.map i) (a z.val).toAddMonoidHom
        (preserve_real_lattice Λ i a comm pres z) (t.symm x).val)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (b : V →ₗ[ℚ] Dual ℚ V) (nd : Function.Injective b)
    (rosati : ∀ (a : R) x y, b (a • x) y = b x (star a • y))
    (rat : Submodule.span ℚ (L : Set R) = ⊤)
    (l : F.W u ≃+ ZMod (3^u))
    (χ : ZMod (3^u) ≃+ Additive (rootsOfUnity (3^u) (AlgebraicClosure K)))
    (alt : ∀ x, F.pairing u x x = 0)
    (equiv : ∀ (σ : Field.absoluteGaloisGroup K) x y,
      rootPairing P.variety (F.pairing u) l χ (divisionGalois P.variety (3^u) σ x)
        (divisionGalois P.variety (3^u) σ y) =
        (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ)
          (rootPairing P.variety (F.pairing u) l χ x y))
    {S : Type} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (form : S →ₗ[ℝ] Dual ℝ S) (J : S →ₗ[ℝ] S)
    (pos : ∀ x : S, x ≠ 0 → 0 < form (J x) x)
    (op : E →+* Module.End ℝ S) (agree : ∀ y, LinearMap.trace ℝ S (op y) = (etr y : ℝ))
    (hol : ∀ U x, op U (J x) = J (op U x))
    (realAdj : ∀ U x y, form (op U x) y = form x (op (star U) y))
    (comparison : (ℝ ⊗[ℚ] (Fin 4 → V)) ≃ₗ[ℝ] S)
    (pair : ∀ x y, form (comparison (1 ⊗ₜ[ℚ] x)) (comparison (1 ⊗ₜ[ℚ] y)) = (fourPair b x y : ℝ))
    (naturality : ∀ (U : invariantRing γ) x, op U.val (comparison (1 ⊗ₜ[ℚ] x)) =
      comparison (1 ⊗ₜ[ℚ] (fourRep R V (ι U) x)))
    , let H := SymplecticCoordinates P.variety.dim (3^u)
      let ew := fun x y : H => l.symm (standardPair x y)
      let Valid := fun (D : invariantRing γ) (β : H ≃+ G × G) =>
        star D.val = D.val ∧ (∀ x : S, x ≠ 0 → 0 < form (J x) (op D.val x)) ∧
        (op D.val).det = 1 ∧ (∀ x y, base (β x) (ρ D.val (β y)) = ew x y)
      let T := Σ D : invariantRing γ, {β : H ≃+ G × G // Valid D β}
      ∀ (classify : T → Y)
        (_ : ∀ y (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K),
          (∀ w, (show Field.absoluteGaloisGroup K from σ) •
            ((divisionPair P.points (3^u)).symm (y.2.val w)).val =
            ((divisionPair P.points (3^u)).symm (y.2.val w)).val) →
          ∃ (a : W (classify y) ≃+ W (classify y))
            (ha : ∀ c : AlgebraicClosure K, ∀ x, a (c • x) = σ c • a x),
            (∀ z, a ∘ z ∈ S₀ (classify y) ↔ z ∈ S₀ (classify y)) ∧
            (∀ z, a ∘ z ∈ G₀ (classify y) ↔ z ∈ G₀ (classify y)) ∧
            ∀ j, ∃ b : AlgebraicClosure K, b ≠ 0 ∧
              a.symm (v (classify y) j) = b • v (classify y) j)
        (_ : ∀ y z : T, classify y = classify z →
          ∃ r : (↥(geometricEndRing P.variety))ˣ,
            (∀ x, μ ((identify y.1.val).val x) = dual r.val (μ ((identify z.1.val).val (r.val.val x)))) ∧
            ∀ w, r.val.val ((divisionPair P.points (3^u)).symm (y.2.val w)).val =
              ((divisionPair P.points (3^u)).symm (z.2.val w)).val)
    (basis : Λ ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ))
    (w : Basis (Fin (2*A.dim)) ℝ U)
    (faithful : Function.Injective a)
    (innerAdj : ∀ x v y, inner ℝ (a x v) y = inner ℝ v (a (star x) y))
    (matchBasis : ∀ j, i (basis.symm (Pi.single j 1)).val = w j), markedHomology A (presentationBound one check witness A.dim d) := by
  intro variety addition validTest X Z hx hg vx vg separated S₀ G₀ hs₀ hg₀ v hn marks forget hv D encode hinj charts graph models
  intro sep moves move transport cov q action orbit orbitTest ho change recover check qe witness
  intro u base G ρ γ L hs e Λ U _ _ i inj t₀ ι a comm pres nat etr epos b nd rosati rat l₀ χ
    alt equiv S _ _ _ form J pos op agree hol realAdj comparison pair naturality H ew Valid T
    classify stable reflect basis w₀ faithful innerAdj matchBasis
  refine intrinsic_betti A hm B P analytic factor identify μ injμ dual adjμ F count c one hone hc
    decideSentence correct he rank embed slots ambient lawGraph divisors divisorChart
    baseChart power indices mark origin separated S₀ G₀ hs₀ hg₀ v hn marks forget hv D encode hinj charts graph models
    L hs e Λ i inj t₀ a comm pres nat etr epos b nd rosati rat l₀ χ alt equiv form J pos op agree hol
    realAdj comparison pair naturality classify ?_ reflect basis w₀ faithful innerAdj matchBasis
  intro y σ fixed
  obtain ⟨a₀,ha,st,gt,fix⟩ := stable y σ fixed
  refine ⟨a₀,ha,Query.embed_aut σ c ?_ one ambient lawGraph slots (embed (classify y))
    (S₀ _) (G₀ _) (hs₀ _) (hg₀ _) (v _) (hn _) (marks _) validTest
    (fun f => (hv _).mpr ⟨classify y,f,rfl⟩) sep a₀ ha st gt fix⟩
  have hu : 0 < u := by
    have h : 48 * A.dim < 3^u := Nat.find_spec (level_exists A.dim)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at h
    omega
  obtain ⟨α,standard⟩ := weil_marking P identify F analytic hu l₀ alt
  have hP : 0 < P.variety.dim := by rw [P.dim,B.dim]; omega
  have hf (z : ↥(division P.variety.Points (3^u))) :
      divisionGalois P.variety (3^u) (show Field.absoluteGaloisGroup K from σ) z = z := by
    obtain ⟨w,hw⟩ := (y.2.val.trans (divisionPair P.points (3^u)).symm).surjective z
    subst z
    exact Subtype.ext (fixed w)
  intro j
  apply fixed_cyclotomic σ _ _ (hc j)
  intro ζ hζ
  have onto : ∀ ζ : AlgebraicClosure K, ζ^(3^u) = 1 →
      ∃ x y, rootPairing P.variety (F.pairing u) l₀ χ x y = ζ := by
    apply symplectic_weil_onto hP _ (fun x => (divisionPair P.points (3^u)).symm (α x)) χ
    intro x y
    unfold rootPairing
    have e : l₀ (productWeil P identify F u (α x) (α y)) = standardPair x y := by
      rw [standard,l₀.apply_symm_apply]
    change ((χ (l₀ (productWeil P identify F u (α x) (α y)))).toMul.val.val) = _
    rw [e]
    rfl
  obtain ⟨x,z,rfl⟩ := onto ζ hζ
  exact (equiv (show Field.absoluteGaloisGroup K from σ) x z).symm.trans (by rw [hf,hf])
end Q473Plus.Effect.RankTables
