import MonoModelClassTable
import MonoModelPower
import Q473Plus.Effect.FourthTables
import TowerEnd24RunFourth
import MetricActualGroundDegree
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open Q473.PolarBridge CornerTransport
open scoped Matrix.Norms.Frobenius
def monoModelTableAt {K : Type} [Field K] (X : AbelianVariety K) (count : ℕ → ℕ → ℕ) (bound d : ℕ) : Prop :=
    ∃ k ≤ fourthRank (fun m _ => 4*m^2) bound d,
      ∃ D : Coordinates (1 : groundOrder X) k,
        regularCoefficients D ∈ fourthTables (metricTables count) bound d k ∧
        (tableTrace (regularCoefficients D)).det ≠ 0

variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 9000000 in
theorem monoModelMarkedAmbient [SMulCommClass R ℚ V] [FiniteDimensional ℚ R]
      (Hit : ℕ → ℕ → ℕ → Prop) [∀ m d, DecidablePred (Hit m d)]
      (cost : ℕ → ℕ → ℕ → ℕ) (existsHit : ∀ m d, ∃ n, Hit m d n)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hu : 0 < u)
    {k : Type} [Field k] [NumberField k] {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}
      (F : FineHilbertRepresentation q) {d r0 : ℕ}
      (coords : ↥(division A.Points (3^u)) ≃ (Fin r0 → ZMod (3^u))) (small : Module.finrank ℚ K ≤ d)
      (cont : ∀ x : ↥(division A.Points (3^u)),
        IsOpen {a : Field.absoluteGaloisGroup K | a • x.val = x.val})
      {Dmax : ℕ} (degree : d*(((3^u)^r0)^((3^u)^r0)) ≤ Dmax)
      (search : ∃ n, Hit A.dim d n ∧ (∀ j < n, ¬ Hit A.dim d j) ∧
        ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
        Module.finrank k M ≤ Dmax →
        ∀ (V' : Type) (_ : V' ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
          Finite V' ∧ Nat.card V' ≤ cost A.dim d n)
    (comparisonAll : ComplexComparisonAll) (ss : GroundSemisimplicity)
      {X Xdual : AbelianVariety K} (sameDim : Xdual.dim = X.dim) (pairing : BinaryProduct X Xdual)
      (square : BinaryProduct pairing.variety pairing.variety)
      (fourth : BinaryProduct square.variety square.variety)
      (same : fourth.variety = A) (bound : ℕ) (hbound : X.dim ≤ bound)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (three : Function.Surjective (fun x : A.Points => (3 : ℕ) • x))
    (step : ∀ (y : ↥(geometricEndRing P.variety)) (f : P.variety.Points →+ P.variety.Points),
      (∀ x : P.variety.Points, f ((3:ℕ) • x) = y.val x) → f ∈ geometricEndRing P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {DualPts : Type} [AddCommGroup DualPts] (p : P.variety.Points ≃+ DualPts)

    (action : Field.absoluteGaloisGroup K → DualPts → DualPts) (dual : E → DualPts → DualPts)
    (overK : ∀ a x, p (a • x) = action a (p x))
    (natural : ∀ a f z, dual (realConjugation P.variety identify a f) (action a z) =
      action a (dual f z))
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (pairT : ↥(division P.variety.Points (3^u)) → ↥(division P.variety.Points (3^u)) → W)
    (adjT : ∀ (f : E) (x y x' y' : ↥(division P.variety.Points (3^u))),
      x'.val = (identify f).val x.val → y'.val = (identify (star f)).val y.val →
      pairT x' y = pairT x y') :
    let G := ↥(division B.variety.Points (3^u))
    let ρ := levelAction P.variety identify (divisionPair P.points (3^u))
    let γ := realConjugation P.variety identify
    ∀ (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L) (e : ↥(groundOrder A) ≃+* ↥L)
      (Λ : AddSubgroup V) {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      (i : V →+ U) (inj : Function.Injective i)
      {D : Type} [AddCommGroup D] (exp : U →+ D) (expOnto : Function.Surjective exp)
      (periods : exp.ker = Λ.map i) (j : A.Points →+ D) (jInj : Function.Injective j)
      (analytic : GeometricUniformisation)
      
      (basis : Λ ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ)),
    let ι := productMatrix B P identify e
    ∀ (a : R →+* Module.End ℝ U) (comm : ∀ (z : R) v, i (z • v) = a z (i v))
    (f : L → D → D) (expNat : ∀ (z : L) v, exp (a z.val v) = f z (exp v))
    (pointNat : ∀ (z : L) x, f z (j x) = j ((e.symm z).val x))
    (b : V →ₗ[ℚ] Dual ℚ V)

    (rat : Submodule.span ℚ (L : Set R) = ⊤)
    (hW : ∀ x : W, (3:ℕ)^u • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)

    (induced : ∀ x y : ↥(division P.variety.Points (3^u)),
      base (divisionPair P.points (3^u) x) (divisionPair P.points (3^u) y) =
        pairT x y)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (form : S →ₗ[ℝ] Dual ℝ S) (J : S →ₗ[ℝ] S)

    (op : E →+* Module.End ℝ S) (opInj : Function.Injective op)
    (productMetric : ∀ x y, inner ℝ x y = form (J x) y)
    {T : Type} [AddCommGroup T] {n : ℕ} (r : E →+* Module.End ℤ T)
    (bInt : T ≃ₗ[ℤ] (Fin n → ℤ)) (wReal : Basis (Fin n) ℝ S)
    (inc : T →+ S) (matchInt : ∀ j, inc (bInt.symm (Pi.single j 1)) = wReal j)
    (onBasis : ∀ y j, inc (r y (bInt.symm (Pi.single j 1))) = op y (wReal j))
    (hol : ∀ U x, op U (J x) = J (op U x))
    (realAdj : ∀ U x y, form (op U x) y = form x (op (star U) y))
    (comparison : (ℝ ⊗[ℚ] (Fin 4 → V)) ≃ₗ[ℝ] S)
    (ψ : U →ₗ[ℝ] Dual ℝ U)
    (projection : Fin 4 → S →ₗ[ℝ] U)
    (joint : ∀ x y : S, (∀ j, projection j x = projection j y) → x = y)
    (components : ∀ j x, projection j (comparison (1 ⊗ₜ[ℚ] x)) = i (x j))
    (directSum : ∀ x y, form x y = ∑ j, ψ (projection j x) (projection j y))
    (blocks : ∀ (F : invariantRing γ) x j, projection j (op F.val x) =
      ∑ k, a (ι F j k) (projection k x))
    (mark : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (∀ x : S, x ≠ 0 → 0 < form (J x) (op B.val x)) →
      (op B.val).det = 1 →
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β),
    let Z := {z : invariantRing γ × (H ≃+ G × G) // Valid z.1 z.2}
    let rel := metricMarkedSetoid P.variety identify p dual
      (fun z : Z => z.val.1.val)
      (fun (z : Z) w => ((divisionPair P.points (3^u)).symm (z.val.2 w)).val) ros
    ∀ (classify : MetricFixedClassification P.variety (3^u) F
        (Quotient (metricGroundSetoid P.variety identify p dual (metricLevelStabilizer P.variety (3^u))
          (fun z : Z => z.val.1.val)
          (fun (z : Z) w => ((divisionPair P.points (3^u)).symm (z.val.2 w)).val) ros)))
    (complex : U →ₗ[ℝ] U)
    (metric : ∀ x y, inner ℝ x y = ψ (complex x) y)
    (linear : ∀ z x, complex (a z x) = a z (complex x))
    (pairAdj : ∀ z x y, ψ (a z x) y = ψ x (a (star z) y))
    (skewForm : ∀ x y, ψ x y = -ψ y x)
    (restriction : ∀ x y, ψ (i x) (i y) = (b x y : ℝ))
    (indep : LinearIndependent ℝ (fun j : Fin (2*A.dim) => i (basis.symm (Pi.single j 1)).val))
    (full : Submodule.span ℝ (i '' (Λ : Set V)) = ⊤), ∀ (hm : 0 < A.dim) ,


    monoModelTableAt fourth.variety (tower24_run_count Hit cost existsHit) bound d := by
  intro G ρ γ L hs e Λ U _ _ i inj D _ exp expOnto periods j jInj analytic basis ι a comm f expNat pointNat
    b rat hW α ew base standard induced Valid S _ _ _ form J op opInj productMetric T _ n r bInt
    wReal inc matchInt onBasis hol realAdj comparison ψ projection joint components directSum blocks
    mark Z rel classify
    complex metric linear pairAdj skewForm restriction indep full hm
  have tab : fixedTableCoverage A (tower24_run_count Hit cost existsHit) d := (mono_model_class_table (H := H) (W := W) (R := R) (V := V)
    Hit cost existsHit A hu F coords small cont degree search B P three step identify p action dual overK natural ros pairT adjT
    L hs e Λ i inj exp expOnto periods j jInj analytic basis a comm f expNat pointNat
    b rat hW α ew base standard induced Valid form J op opInj productMetric r bInt
    wReal inc matchInt onBasis hol realAdj comparison ψ projection joint components directSum blocks
    mark classify
    complex metric linear pairAdj skewForm restriction indep full hm).1
  let power : FinitePower pairing.variety 4 := monoModelFourthPower square fourth
  have tab' : fixedTableCoverage fourth.variety (tower24_run_count Hit cost existsHit) d := by
    rw [same]
    exact tab
  obtain ⟨m,hm',basisD,mem⟩ := tab'
  obtain ⟨le,hit,reg⟩ := fourth_tables comparisonAll ss (fun m _ => 4*m^2)
    (metricTables (tower24_run_count Hit cost existsHit)) sameDim pairing power
    (b := d) hbound basisD hm' mem
  exact ⟨m,le,basisD,hit,reg⟩

#print axioms monoModelMarkedAmbient
end Q473Plus.Effect.RankTables
