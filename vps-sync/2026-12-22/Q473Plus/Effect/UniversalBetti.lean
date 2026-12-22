import Q473Plus.Effect.TransferChecks
import Q473Plus.Effect.FamilyBetti
import Q473Plus.Effect.MarkedActionBetti
import Q473Plus.Effect.FamilySeparates
import Q473Plus.Effect.GuardedAction
import Q473Plus.Effect.MoveQuery
import Q473Plus.Effect.QueryBetti
import Q473Plus.Effect.CheckOrbit
import Q473Plus.Effect.SearchedFrameBetti
import Q473Plus.Effect.FramedBetti
import Q473Plus.Effect.ConjugateFrame
import Q473Plus.Effect.SymplecticBetti
import Q473Plus.Effect.WeilMarking
import Q473Plus.Effect.DivisionBetti
import Q473Plus.Effect.MarkedCoefficients
import Q473Plus.Effect.MarkedDivision
import Q473Plus.Effect.OrbitBetti
import Q473Plus.Effect.PolarReflection
import Q473Plus.Effect.OrbitCodes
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
theorem universal_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d p : ℕ}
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
    (validTest : Query R₀ (Fin p))
    (he : Module.finrank ℚ K ≤ d)
    {Y : Type} {W : Y → Type} [∀ y, AddCommGroup (W y)]
    [∀ y, Module (AlgebraicClosure K) (W y)] [∀ y, FiniteDimensional (AlgebraicClosure K) (W y)]
    {r : ℕ} (rank : ∀ y, finrank (AlgebraicClosure K) (W y) = r)
    (embed : ∀ y, (W y ≃ₗ[AlgebraicClosure K] (Fin r → AlgebraicClosure K)) →
      Fin p → AlgebraicClosure K)
    (move : ((Fin r → AlgebraicClosure K) ≃ₗ[AlgebraicClosure K] (Fin r → AlgebraicClosure K)) →
      (Fin p → AlgebraicClosure K) → Fin p → AlgebraicClosure K)
    (transport : ∀ y f g, move g (embed y f) = embed y (f.trans g))
    {m : ℕ} (slots : Fin m → Fin r → Fin p)
    (variety : Query R₀ (Fin p ⊕ Fin 1 × Fin r))
    (addition : Query R₀ (Fin p ⊕ Fin 3 × Fin r))
    (X : (Fin p → (AlgebraicClosure K)) → Ideal (MvPolynomial (Fin 1 × Fin r) (AlgebraicClosure K)))
    (Z : (Fin p → (AlgebraicClosure K)) → Ideal (MvPolynomial (Fin 3 × Fin r) (AlgebraicClosure K)))
    (hx : ∀ y, Query.holds c validTest y → (X y).IsRadical)
    (hg : ∀ y, Query.holds c validTest y → (Z y).IsRadical)
    (vx : ∀ y, Query.holds c validTest y → ∀ z, Query.holds c variety (Sum.elim y z) ↔ z ∈ zeroLocus (AlgebraicClosure K) (X y))
    (vg : ∀ y, Query.holds c validTest y → ∀ z, Query.holds c addition (Sum.elim y z) ↔ z ∈ zeroLocus (AlgebraicClosure K) (Z y))
    (sep : ∀ u y, Query.holds c validTest u → Query.holds c validTest y → X u = X y → Z u = Z y →
      (∀ t, u ∘ slots t = y ∘ slots t) → u = y)
    (cov : ∀ (M : (Matrix (Fin r) (Fin r) (AlgebraicClosure K))ˣ) x, Query.holds c validTest x →
      let u := move (Query.frameEquiv M) x
      (∀ z, Query.holds c variety (Sum.elim x z) ↔ Query.actTuple M.val z ∈ zeroLocus (AlgebraicClosure K) (X u)) ∧
      (∀ z, Query.holds c addition (Sum.elim x z) ↔ Query.actTuple M.val z ∈ zeroLocus (AlgebraicClosure K) (Z u)) ∧
      ∀ t, ∃ h : M.val.mulVec (x ∘ slots t) ≠ 0,
        u ∘ slots t = normalizeProjective (M.val.mulVec (x ∘ slots t)) h)
    (forget : ∀ y z f g, embed y f = embed z g → y = z)
    (hv : ∀ x, Query.holds c validTest x ↔ ∃ y f, embed y f = x)
    (D : PresentationCode R₀ p)
    (encode : Y → Fin D.1 → AlgebraicClosure K) (hinj : Function.Injective encode)
    (charts : ∀ x : Fin D.1 → AlgebraicClosure K, D.2.2.1.holds c x ↔ x ∈ Set.range encode)
    (graph : ∀ q x, Joint.relation D.2.2.2 c q x ↔ framed embed encode q x)
    (general : ∀ (L : Type) [Field L] [Algebra (AlgebraicClosure K) L],
      ∀ t y, Joint.relation D.2.2.2 c t (y : Fin D.1 → AlgebraicClosure L) →
        ∀ W : IntermediateField (AlgebraicClosure K) L,
        W.map (IsScalarTower.toAlgHom (AlgebraicClosure K) L (AlgebraicClosure L)) =
          IntermediateField.adjoin (AlgebraicClosure K) (Set.range y) →
          GeneralType (AlgebraicClosure K) W) :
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
            ∀ f, σ ∘ embed (classify y) f = embed (classify y) (conjugate_frame σ a ha f))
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
  intro q action orbit orbitTest ho change recover check qe witness
  refine family_betti A hm B P analytic factor identify μ injμ dual adjμ F count c one hone hc
    decideSentence (correct (AlgebraicClosure K)) validTest he rank embed move transport slots
    variety addition X Z hx hg vx vg sep cov forget hv D encode hinj charts graph ?_
  intro L hL ha
  have ok := Query.transferChecks c one validTest orbitTest decideSentence correct (AlgebraicClosure L)
  have hD : check D = true := by
    apply (qe D).mpr
    unfold acceptable
    have hbase : (fun x => D.2.2.1.holds c x) = fun x => x ∈ Set.range encode :=
      funext fun x => propext (charts x)
    have hgraph : Joint.relation D.2.2.2 c = framed embed encode :=
      funext fun x => funext fun y => propext (graph x y)
    rw [hbase,hgraph]
    exact frame_checks embed encode hinj (fun y => ⟨LinearEquiv.ofFinrankEq _ _ (by simp [rank])⟩)
      orbit change recover forget
  exact ⟨AlgebraicClosure L,inferInstance,inferInstance,inferInstance,
    IsScalarTower.toAlgHom (AlgebraicClosure K) L (AlgebraicClosure L),
    (fun x => Query.holds c validTest x),
    (fun x y => Query.holds c orbitTest (Sum.elim x y)),D,
    fun T h => (ok T).mp h,(ok D).mp hD,general L⟩
end Q473Plus.Effect.RankTables
