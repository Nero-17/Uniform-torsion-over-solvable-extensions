import Q473Plus.Effect.CyclotomicBetti
import Q473Plus.Effect.PolarizedGeometric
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
theorem geometric_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d p : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hm : 0 < A.dim)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (analytic : GeometricUniformisation) (factor : MilneGeometricFactor P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {D₀ : Type} (μ : P.variety.Points → D₀) (injμ : Function.Injective μ)
    (dual : ↥(geometricEndRing P.variety) → D₀ → D₀)
    (adjμ : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (F : WeilFamily P.variety identify)
    (count : Count) (decideSentence : Query ℕ Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure ℚ) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence q = true ↔ Query.holds (levelCoefficient A.dim) q (Empty.elim : Empty → Ω))
    (heField : Module.finrank ℚ K ≤ d)
    {r : ℕ}
    {l s b t : ℕ}
    {n : ℕ}
    (eqX : Fin l → Formula (ℕ ⊕ Fin n) (Fin 1 × Fin r))
    (eqG : Fin t → Formula (ℕ ⊕ Fin n) (Fin 3 × Fin r))
    (divisors : Fin s → Formula (ℕ ⊕ (Fin b ⊕ Fin p)) (Fin r))
    (divisorChart : Query ℕ (Fin b ⊕ Fin p))
    (chart : Query ℕ (Fin n))
    {w h : ℕ} (indices : Fin (w+w) × Fin r × Fin r ≃ Fin h)
    (idx : Fin n ⊕ (Fin (w+w+1) × Fin r) ≃ Fin p)
    :
    ∃ (ι₀ : AlgebraicClosure ℚ →+* AlgebraicClosure K) (ζ : AlgebraicClosure K),
    let c := ι₀ ∘ levelCoefficient A.dim
    let one := 0
    let power : ℕ → ℕ := id
    IsPrimitiveRoot ζ (level A.dim) ∧ (∀ j, c (power j) = ζ^j) ∧
    (∀ q, decideSentence q = true ↔ Query.holds c q (Empty.elim : Empty → AlgebraicClosure K)) ∧
    let X₀ := Query.coneIdeal (Ω := AlgebraicClosure K) c eqX
    let G := Query.coneIdeal (Ω := AlgebraicClosure K) c eqG
    let ambient := fun i => (eqX i).recode (Formula.coeff ∘ Sum.map id (idx ∘ Sum.inl)) Formula.var
    let lawGraph := fun i => (eqG i).recode (Formula.coeff ∘ Sum.map id (idx ∘ Sum.inl)) Formula.var
    ∀ (separate : ∀ u v, Query.holds c chart u → Query.holds c chart v → X₀ u = X₀ v → G u = G v → u = v)
    (complete : ∀ u, Query.holds c chart u → ∀ f : (Fin r → AlgebraicClosure K) ≃ₗ[AlgebraicClosure K] (Fin r → AlgebraicClosure K),
      ∃ v, Query.holds c chart v ∧ X₀ v = Ideal.map (Query.framePull 1 f).toRingHom (X₀ u) ∧
        G v = Ideal.map (Query.framePull 3 f).toRingHom (G u)),
    let baseChart := Query.rename (idx ∘ Sum.inl) chart
    let mark := fun (i : Fin (w+w)) j => idx (Sum.inr (i.succ,j))
    let origin := fun j => idx (Sum.inr (0,j))
    let slots := Fin.cons origin mark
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
    let forms := fun i => (ambient i).recode Formula.coeff (fun j => Formula.var j.2)
    let M := Query.markedFamily one A.dim power indices mark origin variety addition
    ∀ (ref : Query.HermannBound (AlgebraicClosure K))
      (scale : ∀ y : Fin p → AlgebraicClosure K, Query.holds c baseChart y →
        ∀ (u v w : Fin r → AlgebraicClosure K) (z : AlgebraicClosure K), z ≠ 0 →
        (Query.holds c addition (Sum.elim y (Query.triple u v (z • w))) ↔
          Query.holds c addition (Sum.elim y (Query.triple u v w))))
      (hom : ∀ x : Fin p → AlgebraicClosure K, Query.holds c baseChart x →
        ∀ i, ∃ n, ((forms i).poly (Query.familyCoeff c x)).IsHomogeneous n)
      (red : ∀ y : Fin p → AlgebraicClosure K, Query.holds c baseChart y → ∀ j,
        (Query.equations (Query.familyCoeff c y) (Query.normalizedEquations (.inl one) forms j)).IsRadical)
      (lift : ∀ x y : Fin p → AlgebraicClosure K, Query.holds c validTest x → Query.holds c baseChart y →
        ∀ f : (Fin r → AlgebraicClosure K) ≃ₗ[AlgebraicClosure K] (Fin r → AlgebraicClosure K),
          X y = Ideal.map (Query.framePull 1 f).toRingHom (X x) →
          Z y = Ideal.map (Query.framePull 3 f).toRingHom (Z x) →
          (∀ i, ∃ h, y ∘ slots i = normalizeProjective (f (x ∘ slots i)) h) →
          (Query.holds c M x → Query.holds c M y) ∧
          ∀ u : Fin b → AlgebraicClosure K, Query.holds c divisorChart (Sum.elim u x) →
            (∀ i, ∃ n, ((divisors i).poly (Query.familyCoeff c (Sum.elim u x))).IsHomogeneous n) ∧
            ∃ v : Fin b → AlgebraicClosure K, Query.holds c divisorChart (Sum.elim v y) ∧
              Ideal.map (Query.symPull f).toRingHom
                (Query.equations (Query.familyCoeff c (Sum.elim u x)) divisors) =
                Query.equations (Query.familyCoeff c (Sum.elim v y)) divisors),
    ∃ (Y : Set (Fin p → (AlgebraicClosure K))) (base : Y → Fin p → (AlgebraicClosure K))
      (embed : Y → ((Fin r → (AlgebraicClosure K)) ≃ₗ[(AlgebraicClosure K)] (Fin r → (AlgebraicClosure K))) → Fin p → (AlgebraicClosure K)),
      (∀ t, Query.holds c validTest (base t)) ∧
      (∀ t f z, Query.holds c variety (Sum.elim (embed t f) z) ↔
        Query.holds c variety (Sum.elim (base t) (Function.uncurry (Query.inFrame f z)))) ∧
      (∀ t f z, Query.holds c addition (Sum.elim (embed t f) z) ↔
        Query.holds c addition (Sum.elim (base t) (Function.uncurry (Query.inFrame f z)))) ∧
      (∀ t i f, ∃ h, embed t f ∘ slots i = normalizeProjective (f (base t ∘ slots i)) h) ∧
      (∀ t u f g, embed t f = embed u g → t = u) ∧
      (∀ x, Query.holds c validTest x ↔ ∃ t f, embed t f = x) ∧
    let S₀ := fun y : Y => {z : Fin 1 → Fin r → AlgebraicClosure K |
      Query.holds c variety (Sum.elim (base y) (Function.uncurry z))}
    let G₀ := fun y : Y => {z : Fin 3 → Fin r → AlgebraicClosure K |
      Query.holds c addition (Sum.elim (base y) (Function.uncurry z))}
    let v := fun (y : Y) i => base y ∘ slots i
    ∀ (D : PresentationCode ℕ p)
    (encode : Y → Fin D.1 → AlgebraicClosure K) (hinj : Function.Injective encode)
    (charts : ∀ x : Fin D.1 → AlgebraicClosure K, D.2.2.1.holds c x ↔ x ∈ Set.range encode)
    (graph : ∀ q x, Joint.relation D.2.2.2 c q x ↔ framed embed encode q x)
    (models : ∀ (L : Type) [Field L] [Algebra (AlgebraicClosure K) L],
      ∀ t y, Joint.relation D.2.2.2 c t (y : Fin D.1 → AlgebraicClosure L) →
        ¬ Algebra.IsAlgebraic (AlgebraicClosure K)
          (IntermediateField.adjoin (AlgebraicClosure K) (Set.range y)) →
        canonicalModel (AlgebraicClosure K)
          (IntermediateField.adjoin (AlgebraicClosure K) (Set.range y))),
    let q := Query.familyAction validTest one variety addition
    let orbitTest := Query.unitExists one r (Query.guardedAction validTest slots one q)
    let check := Query.checkOrbit decideSentence one validTest orbitTest
    ∃ witness : ∃ D, check D = true,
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
          ∃ (a : (Fin r → AlgebraicClosure K) ≃+ (Fin r → AlgebraicClosure K))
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
  obtain ⟨ι₀,ζ,hζ,hpower,hq,result⟩ := cyclotomic_betti (R := R) (V := V)
    A hm B P analytic factor identify μ injμ dual adjμ F count decideSentence correct heField
    eqX eqG divisors divisorChart chart indices idx
  refine ⟨ι₀,ζ,hζ,hpower,hq,?_⟩
  intro X₀ G ambient lawGraph separate complete baseChart mark origin slots variety addition
    validTest X Z hx hg vx vg forms M ref scale hom red lift
  refine result separate complete ?_
  intro x y hx hy f ha hb hm
  obtain ⟨marked,hl⟩ := lift x y hx hy f ha hb hm
  exact Query.polarized_geometric ref (ι₀ ∘ levelCoefficient A.dim) 0
    (by simp [levelCoefficient]) A.dim id indices mark origin ambient lawGraph divisors divisorChart
    x y f ha hb (hm 0) (scale y hy) marked (hom x hx.1) (red y hy) hl hx.2
end Q473Plus.Effect.RankTables
