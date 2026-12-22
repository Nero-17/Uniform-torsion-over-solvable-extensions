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
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V]
set_option maxHeartbeats 3600000 in
theorem framed_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d p : ℕ}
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
    (check : PresentationCode R₀ p → Bool) (witness : ∃ c, check c = true)
    (he : Module.finrank ℚ K ≤ d)
    {Y : Type} {W : Y → Type} [∀ y, AddCommGroup (W y)]
    [∀ y, Module (AlgebraicClosure K) (W y)] [∀ y, FiniteDimensional (AlgebraicClosure K) (W y)]
    {r : ℕ} (rank : ∀ y, finrank (AlgebraicClosure K) (W y) = r)
    (embed : ∀ y, (W y ≃ₗ[AlgebraicClosure K] (Fin r → AlgebraicClosure K)) →
      Fin p → AlgebraicClosure K)
    (orbit : (Fin p → AlgebraicClosure K) → (Fin p → AlgebraicClosure K) → Prop)
    (change : ∀ y f (g : (Fin r → AlgebraicClosure K) ≃ₗ[AlgebraicClosure K] (Fin r → AlgebraicClosure K)),
      orbit (embed y f) (embed y (f.trans g)))
    (recover : ∀ y f q, orbit (embed y f) q →
      ∃ g : (Fin r → AlgebraicClosure K) ≃ₗ[AlgebraicClosure K] (Fin r → AlgebraicClosure K),
        embed y (f.trans g) = q)
    (forget : ∀ y z f g, embed y f = embed z g → y = z)
    (qe : ∀ A, check A = true ↔ acceptable c (fun q => ∃ y f, embed y f = q) orbit A)
    (geometry : ∀ (L : Type) [Field L] [Algebra (AlgebraicClosure K) L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (AlgebraicClosure K) Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[(AlgebraicClosure K)] Ω)
        (v : (Fin p → Ω) → Prop) (o : (Fin p → Ω) → (Fin p → Ω) → Prop)
        (B : PresentationCode R₀ p),
        (∀ A, check A = true → acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ t y, Joint.relation B.2.2.2 c t y → ∀ W : IntermediateField (AlgebraicClosure K) L,
          W.map f = IntermediateField.adjoin (AlgebraicClosure K) (Set.range y) → GeneralType (AlgebraicClosure K) W) :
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
  intro u base G ρ γ L hs e Λ U _ _ i inj t ι a comm pres nat etr epos b nd rosati rat l χ
    alt equiv S _ _ _ form J pos op agree hol realAdj comparison pair
    naturality H ew Valid T classify conj reflect basis w faithful innerAdj matchBasis
  let fixed := fun (y : T) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) =>
    ∀ w, (show Field.absoluteGaloisGroup K from σ) •
      ((divisionPair P.points (3^u)).symm (y.2.val w)).val =
      ((divisionPair P.points (3^u)).symm (y.2.val w)).val
  have dim : ∀ y, finrank (AlgebraicClosure K) (W y) =
      finrank (AlgebraicClosure K) (Fin r → AlgebraicClosure K) := by
    intro y
    simp [rank]
  obtain ⟨present,hp,stable,sep⟩ := choose_marked_frames dim embed orbit change recover forget
    classify fixed (by
      intro y σ h f
      obtain ⟨a,ha,hf⟩ := conj y σ h
      exact ⟨_,hf f⟩)
  exact symplectic_betti A hm B P analytic factor identify μ injμ dual adjμ F count c one hone
    hc check witness he (fun q => ∃ y f, embed y f = q) orbit qe geometry L hs e Λ i inj t
    a comm pres nat etr epos b nd rosati rat l χ alt equiv form J pos op agree hol realAdj
    comparison pair naturality present hp (fun y σ => stable y σ)
    (fun y z h => reflect y z ((sep y z).mp h)) basis w faithful innerAdj matchBasis
end Q473Plus.Effect.RankTables
