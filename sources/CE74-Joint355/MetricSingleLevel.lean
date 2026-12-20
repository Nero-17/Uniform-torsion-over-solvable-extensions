import MetricPrincipal
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open Q473.PolarBridge CornerTransport
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
theorem metric_extend_pair {K : Type} [Field K] (X : AbelianVariety K) (N : ℕ)
    {D : Type} [AddCommGroup D] (p : X.Points ≃+ D)
    (pairT : ↥(division X.Points N) → ↥(division X.Points N) → W) :
    ∃ pair : X.Points → D → W, ∀ x y : ↥(division X.Points N),
      pair x.val (p y.val) = pairT x y := by
  classical
  let lift : X.Points → ↥(division X.Points N) :=
    fun x => if h : x ∈ division X.Points N then ⟨x,h⟩ else 0
  have hlift (x : ↥(division X.Points N)) : lift x.val = x := by
    simp only [lift, dif_pos x.property]
  refine ⟨fun x z => pairT (lift x) (lift (p.symm z)),?_⟩
  intro x y
  change pairT (lift x.val) (lift (p.symm (p y.val))) = pairT x y
  rw [p.symm_apply_apply,hlift,hlift]

set_option maxHeartbeats 9000000 in
theorem metric_single_level_degree [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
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
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β)
    (code : ∀ B β, Valid B β → Y)
    (fine : ∀ B C β δ (h : Valid B β) (h' : Valid C δ), code B β h = code C δ h' →
      ∃ f : Eˣ, (∀ x, dual (f:E) (p ((identify C.val).val ((identify (f:E)).val x))) =
        p ((identify B.val).val x)) ∧ ∀ w, ρ (f:E) (β w) = δ w)
    (hcard : Nat.card Y ≤ C)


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
    mark code fine hcard
  intro complex metric linear pairAdj skewForm restriction indep full hm count d eqC
  have compatible := metric_compatible_basis inc bInt wReal matchInt op r onBasis
  obtain ⟨w,matchBasis⟩ := metric_lattice_basis Λ i basis indep full
  have square {X : AbelianVariety K} (Z : BinaryProduct X X) (m : ℕ)
      (h : ∀ t : X.Points, ∃ x : X.Points, m • x = t) :
      ∀ t : Z.variety.Points, ∃ x : Z.variety.Points, m • x = t := by
    intro t
    obtain ⟨x,hx⟩ := h (Z.points t).1
    obtain ⟨y,hy⟩ := h (Z.points t).2
    refine ⟨Z.points.symm (x,y), Z.points.injective ?_⟩
    rw [map_nsmul, Z.points.apply_symm_apply]
    exact Prod.ext hx hy
  obtain ⟨pair,hpair⟩ := metric_extend_pair P.variety (3^u) p pairT
  have funct : ∀ f (x y : ↥(division P.variety.Points (3^u))),
      pair ((identify f).val x.val) (p y.val) = pair x.val (dual f (p y.val)) := by
    intro g x y
    have hx : (3:ℕ)^u • x.val = 0 := x.property
    have hy : (3:ℕ)^u • y.val = 0 := y.property
    let x' : ↥(division P.variety.Points (3^u)) := ⟨(identify g).val x.val,by
      change (3:ℕ)^u • (identify g).val x.val = 0
      rw [← map_nsmul,hx,map_zero]⟩
    let y' : ↥(division P.variety.Points (3^u)) := ⟨(identify (star g)).val y.val,by
      change (3:ℕ)^u • (identify (star g)).val y.val = 0
      rw [← map_nsmul,hy,map_zero]⟩
    rw [← ros]
    exact (hpair x' y).trans ((adjT g x y x' y' rfl rfl).trans (hpair x y').symm)
  have covered := metric_level_order_tables (C := C) (Y := Y) (H := H) (W := W) (R := R) (V := V)
    A hu B P (square P _ (square B _ (metric_div_three A three u)))
    (metric_descent_three P.variety step u) identify p.toAddMonoidHom
    (fun x hx => p.injective (hx.trans (map_zero p).symm)) p.surjective action dual overK natural
    (fun g x y h => p.injective ((ros g x).trans h.symm))
    L hs e Λ i inj exp expOnto periods j jInj analytic basis a comm f expNat pointNat
    b rat hW α ew base standard pair (fun x y => (induced x y).trans (hpair x y).symm)
    funct Valid form J op opInj productMetric r bInt wReal inc matchInt compatible hol realAdj
    comparison ψ projection joint components directSum blocks mark code
    (by
      intro B₁ C₁ β δ h h' eq
      obtain ⟨g,hg,marking⟩ := fine B₁ C₁ β δ h h' eq
      refine ⟨g,?_,marking⟩
      apply identify.injective
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      rw [map_mul, map_mul]
      apply p.injective
      change p ((identify (star (g:E))).val ((identify C₁.val).val ((identify (g:E)).val x))) =
        p ((identify B₁.val).val x)
      rw [ros]
      exact hg x)
    hcard w complex metric linear pairAdj skewForm restriction matchBasis hm count d eqC
  exact ⟨covered,metric_degree_at A analytic count d covered⟩
#print axioms metric_single_level_degree
end Q473Plus.Effect.RankTables


