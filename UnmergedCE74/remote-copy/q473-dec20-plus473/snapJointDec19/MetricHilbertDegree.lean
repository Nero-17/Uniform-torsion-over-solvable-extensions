import MetricMarkedClasses
import MetricFamilyEmbedding
import HilbertClassifiedCount
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open Q473.PolarBridge CornerTransport
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 9000000 in
theorem metric_hilbert_degree [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {C : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hu : 0 < u)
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
    ∀ {k L' : Type} [Field k] [Field L'] [Algebra k L'] [FiniteDimensional k L']
      {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)} (F : FineHilbertRepresentation q)
      {Obj : Type} (iso : Setoid Obj)
      (classes : Quotient iso ≃ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k L'))))
      (obj : Z → Obj)
      (forget : ∀ x y, iso.r (obj x) (obj y) →
        ∃ (φ : P.variety.Points ≃+ P.variety.Points)
          (hφ : φ.toAddMonoidHom ∈ geometricEndRing P.variety),
          φ.symm.toAddMonoidHom ∈ geometricEndRing P.variety ∧
          (∀ v, dual (identify.symm ⟨φ.toAddMonoidHom,hφ⟩)
              (p ((identify y.val.1.val).val (φ v))) = p ((identify x.val.1.val).val v)) ∧
          ∀ w, φ (((divisionPair P.points (3^u)).symm (x.val.2 w)).val) =
            ((divisionPair P.points (3^u)).symm (y.val.2 w)).val)
      (degree : ℕ) (hL : Module.finrank k L' ≤ degree)
      (bound : ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
        Module.finrank k M ≤ degree →
        ∀ (W' : Type) (_ : W' ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
          Finite W' ∧ Nat.card W' ≤ C)
    (complex : U →ₗ[ℝ] U)
    (metric : ∀ x y, inner ℝ x y = ψ (complex x) y)
    (linear : ∀ z x, complex (a z x) = a z (complex x))
    (pairAdj : ∀ z x y, ψ (a z x) y = ψ x (a (star z) y))
    (skewForm : ∀ x y, ψ x y = -ψ y x)
    (restriction : ∀ x y, ψ (i x) (i y) = (b x y : ℝ))
    (indep : LinearIndependent ℝ (fun j : Fin (2*A.dim) => i (basis.symm (Pi.single j 1)).val))
    (full : Submodule.span ℝ (i '' (Λ : Set V)) = ⊤), ∀ (hm : 0 < A.dim) (count : ℕ → ℕ → ℕ) (d : ℕ), C = count A.dim d →
    fixedTableCoverage A count d ∧
    MetricDegreeAt A count d := by
  intro G ρ γ L hs e Λ U _ _ i inj D _ exp expOnto periods j jInj analytic basis ι a comm f expNat pointNat
    b rat hW α ew base standard induced Valid S _ _ _ form J op opInj productMetric T _ n r bInt
    wReal inc matchInt onBasis hol realAdj comparison ψ projection joint components directSum blocks
    mark Z rel k L' _ _ _ _ Target q F Obj iso classes obj forget degree hL bound
  let embedding : Quotient rel ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k L'))) :=
    metric_family_embedding P.variety identify p dual (fun z : Z => z.val.1.val)
      (fun (z : Z) w => ((divisionPair P.points (3^u)).symm (z.val.2 w)).val)
      ros F iso classes obj forget
  obtain ⟨hf,hcard⟩ := bound L' hL (Quotient rel) embedding
  letI := hf
  exact metric_marked_classes_degree (C := C) (Y := Quotient rel) (H := H) (W := W) (R := R) (V := V)
    A hu B P three step identify p action dual overK natural ros pairT adjT
    L hs e Λ i inj exp expOnto periods j jInj analytic basis a comm f expNat pointNat
    b rat hW α ew base standard induced Valid form J op opInj productMetric r bInt
    wReal inc matchInt onBasis hol realAdj comparison ψ projection joint components directSum blocks
    mark (Function.Embedding.refl _) hcard

#print axioms metric_hilbert_degree
end Q473Plus.Effect.RankTables
