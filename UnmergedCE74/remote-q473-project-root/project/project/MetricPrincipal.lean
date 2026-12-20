import MetricPolarizedDegree
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open Q473.PolarBridge CornerTransport
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
theorem metric_compatible_basis {E T S : Type} [Ring E] [AddCommGroup T]
    [AddCommGroup S] [Module ℝ S] {n : ℕ}
    (inc : T →+ S) (bInt : T ≃ₗ[ℤ] (Fin n → ℤ))
    (wReal : Module.Basis (Fin n) ℝ S)
    (matchInt : ∀ j, inc (bInt.symm (Pi.single j 1)) = wReal j)
    (op : E →+* Module.End ℝ S) (r : E →+* Module.End ℤ T)
    (onBasis : ∀ y j, inc (r y (bInt.symm (Pi.single j 1))) = op y (wReal j)) :
    ∀ y t, inc (r y t) = op y (inc t) := by
  intro y t
  have decomp : (∑ j, bInt t j • bInt.symm (Pi.single j 1)) = t := by
    apply bInt.injective
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  let lhs : T →+ S := inc.comp (r y).toAddMonoidHom
  let rhs : T →+ S := (op y).toAddMonoidHom.comp inc
  change lhs t = rhs t
  rw [← decomp, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, map_zsmul]
  exact congrArg (fun x : S => bInt t j • x)
    ((onBasis y j).trans (congrArg (op y) (matchInt j).symm))

set_option maxHeartbeats 9000000 in
theorem metric_principal_degree [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hu : 0 < u)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (three : Function.Surjective (fun x : A.Points => (3 : ℕ) • x))
    (step : ∀ (y : ↥(geometricEndRing P.variety)) (f : P.variety.Points →+ P.variety.Points),
      (∀ x : P.variety.Points, f ((3:ℕ) • x) = y.val x) → f ∈ geometricEndRing P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {DualPts : Type} [AddCommGroup DualPts] (p : P.variety.Points ≃+ DualPts)

    (action : Field.absoluteGaloisGroup K → DualPts → DualPts) (dual : E → DualPts → DualPts)
    {Root : ℕ → Type} (pair : ∀ n, P.variety.Points → DualPts → Root n)
    (twist : ∀ n, Field.absoluteGaloisGroup K → Root n → Root n)
    (weil : ∀ n : ℕ, 0 < n → ∀ a (x : P.variety.Points) z, n • x = 0 → n • z = 0 →
      pair n (a • x) (action a z) = twist n a (pair n x z))
    (overK : ∀ a x, p (a • x) = action a (p x))
    (right : ∀ n : ℕ, 0 < n → ∀ z w : DualPts, n • z = 0 → n • w = 0 →
      (∀ x : P.variety.Points, n • x = 0 → pair n x z = pair n x w) → z = w)
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (funct : ∀ n f (x y : ↥(division P.variety.Points (3^n))),
      pair (3^n) ((identify f).val x.val) (p y.val) = pair (3^n) x.val (dual f (p y.val))) :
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
    (value : Root (3^u) → W)
    (induced : ∀ x y : ↥(division P.variety.Points (3^u)),
      base (divisionPair P.points (3^u) x) (divisionPair P.points (3^u) y) =
        value (pair (3^u) x.val (p y.val)))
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
    b rat hW α ew base standard value induced Valid S _ _ _ form J op opInj productMetric T _ n r bInt
    wReal inc matchInt onBasis hol realAdj comparison ψ projection joint components directSum blocks
    mark code fine hcard
  have compatible := metric_compatible_basis inc bInt wReal matchInt op r onBasis
  let geo : Set (P.variety.Points →+ P.variety.Points) := {z | z ∈ geometricEndRing P.variety}
  have mul : ∀ d ∈ geo, ∀ c ∈ geo, d.comp c ∈ geo :=
    fun _ hd _ hc => (geometricEndRing P.variety).mul_mem hd hc
  have one : AddMonoidHom.id P.variety.Points ∈ geo := (geometricEndRing P.variety).one_mem
  have adj : ∀ m g (x y : ↥(division P.variety.Points (3^m))),
      pair (3^m) ((identify g).val x.val) (p y.val) =
        pair (3^m) x.val (p ((identify (star g)).val y.val)) := by
    intro m g x y
    rw [ros]
    exact funct m g x y
  exact metric_polarized_degree (C := C) (Y := Y) (H := H) (W := W) (R := R) (V := V)
    A hu B P three step identify (AddMonoidHom.id P.variety.Points) (fun _ h => h)
    (fun g x => g • x) (fun g x => (identify (star g)).val x)
    (fun m x y => pair m x (p y)) twist
    (by
      intro m hm g x z hx hz
      rw [overK]
      exact weil m hm g x (p z) hx (by rw [← map_nsmul,hz,map_zero]))
    (fun _ _ => rfl)
    (by
      intro m hm z w hz hw h
      apply p.injective
      apply right m hm
      · rw [← map_nsmul,hz,map_zero]
      · rw [← map_nsmul,hw,map_zero]
      · exact h)
    (AddMonoidHom.id P.variety.Points) (fun _ => rfl) geo geo geo one one
    (fun g => ⟨(identify (star g)).val,(identify (star g)).property,fun _ => rfl⟩)
    mul mul adj adj L hs e Λ i inj exp expOnto periods j jInj analytic basis a comm f expNat pointNat
    b rat hW α ew base standard value induced Valid form J op opInj productMetric r bInt wReal inc
    matchInt compatible hol realAdj comparison ψ projection joint components directSum blocks mark code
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
    hcard
#print axioms metric_principal_degree
end Q473Plus.Effect.RankTables

