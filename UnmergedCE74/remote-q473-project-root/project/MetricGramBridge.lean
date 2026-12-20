import MetricGeometry
import MetricInjective
import MetricRankLocal
import MetricLocalTables
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
open CornerTransport in
def fixedTableCoverage {K : Type} [Field K] (A : AbelianVariety K)
    (count : ℕ → ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ k ≤ 4*A.dim^2, ∃ D : Coordinates (1 : groundOrder A) k,
    regularCoefficients D ∈ metricTables count A.dim d k

theorem fixed_table_join {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (hm : 0 < A.dim) (count : ℕ → ℕ → ℕ) (d : ℕ)
    {T : Type} [AddCommGroup T] (r : ↥(groundOrder A) →+* Module.End ℤ T)
    (b : T ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ)) (inj : Function.Injective r)
    (data : markedHomology A (count A.dim d)) : fixedTableCoverage A count d :=
  fixed_tables_of_marked A hm count d (fixed_rank_local A r b inj) data

variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 6000000 in
theorem fixed_geometric_tables [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hu : 0 < u)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (factor : ∀ y : ↥(geometricEndRing P.variety),
      (∀ x : P.variety.Points, (3:ℕ)^u • x = 0 → y.val x = 0) →
      ∃ z : ↥(geometricEndRing P.variety), ∀ x : P.variety.Points, z.val ((3:ℕ)^u • x) = y.val x)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {DualPts : Type} (polar : P.variety.Points ≃ DualPts)
    (action : Field.absoluteGaloisGroup K → DualPts → DualPts) (dual : E → DualPts → DualPts)
    (fixed : ∀ a x, polar (a • x) = action a (polar x))
    (natural : ∀ a f z, dual (realConjugation P.variety identify a f) (action a z) =
      action a (dual f z))
    (dualAdj : ∀ f x, polar ((identify (star f)).val x) = dual f (polar x)) :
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

    (b : V →ₗ[ℚ] Dual ℚ V) (nd : Function.Injective b)
    (rosati : ∀ (a : R) x y, b (a • x) y = b x (star a • y))
    (rat : Submodule.span ℚ (L : Set R) = ⊤)
    (hW : ∀ x : W, (3:ℕ)^u • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)
    (pairLvl : P.variety.Points → DualPts → W)
    (induced : ∀ x y : ↥(division P.variety.Points (3^u)),
      base (divisionPair P.points (3^u) x) (divisionPair P.points (3^u) y) =
        pairLvl x.val (polar y.val))
    (functorial : ∀ f (x y : ↥(division P.variety.Points (3^u))),
      pairLvl ((identify f).val x.val) (polar y.val) = pairLvl x.val (dual f (polar y.val)))
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (form : S →ₗ[ℝ] Dual ℝ S) (J : S →ₗ[ℝ] S)

    (op : E →+* Module.End ℝ S) (opInj : Function.Injective op)
    (productMetric : ∀ x y, inner ℝ x y = form (J x) y)
    {T : Type} [AddCommGroup T] {n : ℕ} (r : E →+* Module.End ℤ T)
    (bInt : T ≃ₗ[ℤ] (Fin n → ℤ)) (wReal : Basis (Fin n) ℝ S)
    (inc : T →+ S) (matchInt : ∀ j, inc (bInt.symm (Pi.single j 1)) = wReal j)
    (compatible : ∀ y t, inc (r y t) = op y (inc t))
    (hol : ∀ U x, op U (J x) = J (op U x))
    (realAdj : ∀ U x y, form (op U x) y = form x (op (star U) y))
    (comparison : (ℝ ⊗[ℚ] (Fin 4 → V)) ≃ₗ[ℝ] S)
    (pair : ∀ x y, form (comparison (1 ⊗ₜ[ℚ] x)) (comparison (1 ⊗ₜ[ℚ] y)) = (fourPair b x y : ℝ))
    (naturality : ∀ (U : invariantRing γ) x, op U.val (comparison (1 ⊗ₜ[ℚ] x)) =
      comparison (1 ⊗ₜ[ℚ] (fourRep R V (ι U) x)))
    (mark : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (∀ x : S, x ≠ 0 → 0 < form (J x) (op B.val x)) →
      (op B.val).det = 1 →
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β)
    (code : ∀ B β, Valid B β → Y)
    (fine : ∀ B C β δ (h : Valid B β) (h' : Valid C δ), code B β h = code C δ h' →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w) 

    (hcard : Nat.card Y ≤ C)
    (basis : Λ ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ))
    (w : Basis (Fin (2*A.dim)) ℝ U)
    (faithful : Function.Injective a)
    (ψ : U →ₗ[ℝ] Dual ℝ U) (complex : U →ₗ[ℝ] U)
    (metric : ∀ x y, inner ℝ x y = ψ (complex x) y)
    (linear : ∀ z x, complex (a z x) = a z (complex x))
    (pairAdj : ∀ z x y, ψ (a z x) y = ψ x (a (star z) y))
    (matchBasis : ∀ j, i (basis.symm (Pi.single j 1)).val = w j), ∀ (hm : 0 < A.dim) (count : ℕ → ℕ → ℕ) (d : ℕ), C = count A.dim d → fixedTableCoverage A count d := by
  intro G ρ γ L hs e Λ U _ _ i inj t ι a comm pres nat b nd rosati rat hW α ew base
    standard pairLvl induced functorial Valid S _ _ _ form J op opInj productMetric
    T _ n r bInt wReal inc matchInt compatible hol realAdj comparison pair
    naturality mark code fine hcard basis w faithful ψ complex metric linear pairAdj matchBasis
  obtain ⟨etr,agree⟩ := geometric_integral_trace op r bInt wReal inc matchInt compatible
  have productAdj := riemann_adjoint op J form productMetric (fun z x => (hol z x).symm) realAdj
  have epos := geometric_trace_positive op opInj productAdj etr agree
  have pos : ∀ x : S, x ≠ 0 → 0 < form (J x) x := by
    intro x hx
    rw [← productMetric]
    exact real_inner_self_pos.mpr hx
  have weil := fixed_weil_adjoint P.variety identify (divisionPair P.points (3^u))
    polar dual dualAdj base pairLvl induced functorial
  intro hm count d eqC
  rw [eqC] at hcard
  have actInj := fixed_integral_injective e (integralAction e Λ pres) basis w a faithful
    (i.comp Λ.subtype) matchBasis (fun s v => comm (e s).val v.val)

  apply fixed_table_join A hm count d (integralAction e Λ pres) basis actInj
  exact fixed_analytic_betti A hu B P factor identify polar action dual fixed natural dualAdj
    L hs e Λ i inj t a comm pres nat etr epos b nd rosati rat hW α ew base standard weil
    Valid form J pos op agree hol realAdj comparison pair naturality mark code fine hcard
    basis w faithful ψ complex metric linear pairAdj matchBasis
end Q473Plus.Effect.RankTables



