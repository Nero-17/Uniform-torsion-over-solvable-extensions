import MetricLift
import MetricFactor
import MetricPolarSource
import MetricCard
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 9000000 in
theorem source_product_disc [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hu : 0 < u)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (surj : ∀ t : P.variety.Points, ∃ x : P.variety.Points, (3:ℕ)^u • x = t)
    (descent : ∀ (y : ↥(geometricEndRing P.variety)) (f : P.variety.Points →+ P.variety.Points),
      (∀ x : P.variety.Points, f ((3:ℕ)^u • x) = y.val x) → f ∈ geometricEndRing P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {DualPts : Type} [AddCommGroup DualPts] (p : P.variety.Points →+ DualPts)
    (ker : ∀ x, p x = 0 → x = 0) (onto : Function.Surjective p)
    (action : Field.absoluteGaloisGroup K → DualPts → DualPts) (dual : E → DualPts → DualPts)
    (definedOver : ∀ a x, p (a • x) = action a (p x))
    (natural : ∀ a f z, dual (realConjugation P.variety identify a f) (action a z) =
      action a (dual f z))
    (rosati : ∀ f x y, p y = dual f (p x) → (identify (star f)).val x = y) :
    let G := ↥(division B.variety.Points (3^u))
    let ρ := levelAction P.variety identify (divisionPair P.points (3^u))
    let γ := realConjugation P.variety identify
    ∀ (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L) (e : ↥(groundOrder A) ≃+* ↥L)
      (Λ : AddSubgroup V) {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      (i : V →+ U) (inj : Function.Injective i)
      {D : Type} [AddCommGroup D] (exp : U →+ D) (expOnto : Function.Surjective exp)
      (periods : exp.ker = Λ.map i) (j : A.Points →+ D) (jInj : Function.Injective j)
      (fx : Finite ↥(division A.Points (3^u)))
      (size : Nat.card ↥(division A.Points (3^u)) = (3^u)^(2*A.dim))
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
    (pairLvl : P.variety.Points → DualPts → W)
    (induced : ∀ x y : ↥(division P.variety.Points (3^u)),
      base (divisionPair P.points (3^u) x) (divisionPair P.points (3^u) y) =
        pairLvl x.val (p y.val))
    (functorial : ∀ f (x y : ↥(division P.variety.Points (3^u))),
      pairLvl ((identify f).val x.val) (p y.val) = pairLvl x.val (dual f (p y.val)))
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
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w) 

    (hcard : Nat.card Y ≤ C)
    (w : Basis (Fin (2*A.dim)) ℝ U)

    (complex : U →ₗ[ℝ] U)
    (metric : ∀ x y, inner ℝ x y = ψ (complex x) y)
    (linear : ∀ z x, complex (a z x) = a z (complex x))
    (pairAdj : ∀ z x y, ψ (a z x) y = ψ x (a (star z) y))
    (skewForm : ∀ x y, ψ x y = -ψ y x)
    (restriction : ∀ x y, ψ (i x) (i y) = (b x y : ℝ))
    (matchBasis : ∀ j, i (basis.symm (Pi.single j 1)).val = w j), ∀ (_ : 0 < A.dim)
    (orderBasis : Basis (Fin (finrank ℤ L.toAddSubgroup)) ℤ L),
    ∃ pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ,
    (Matrix.of fun j k => (matrixAction (integralAction e Λ pres) basis
      (e.symm (orderBasis j * orderBasis k))).trace).det.natAbs ≤ delta A.dim C := by
  intro G ρ γ L hs e Λ U _ _ i inj D _ exp expOnto periods j jInj fx size basis ι a comm f expNat pointNat
  have factor := geometric_factor_of_descent P.variety (3^u) surj descent
  obtain ⟨polar,hp,fixed,dualAdj⟩ := polar_source P.variety identify p ker onto action dual definedOver rosati
  obtain ⟨q,image,_,hj,imageInj,lift⟩ := exponential_image_lift (Λ.map i) exp expOnto periods j jInj
    (fun z : L => fun v => a z.val v) f (fun z : L => fun x => (e.symm z).val x) expNat pointNat
  have algebraic : ∀ y : U ⧸ Λ.map i, (3:ℕ)^u • y = 0 → ∃ x, image x = y := by
    obtain ⟨fd,hd⟩ := metric_division_bound Λ i basis (3^u) (by positivity)
    apply algebraic_of_division_card (3^u) image imageInj fx fd
    apply Nat.le_antisymm _ (hd.trans size.ge)
    let g : ↥(division A.Points (3^u)) → ↥(division (U ⧸ Λ.map i) (3^u)) :=
      fun x => ⟨image x.val,by
        change (3:ℕ)^u • image x.val = 0
        rw [← map_nsmul,show (3:ℕ)^u • x.val = 0 from x.property,map_zero]⟩
    exact Nat.card_le_card_of_injective g (fun _ _ h =>
      Subtype.ext (imageInj (congrArg Subtype.val h)))
  intro b rat hW α ew base standard pairLvl induced functorial Valid S _ _ _ form J op opInj
    productMetric T _ n r bInt wReal inc matchInt compatible hol realAdj comparison ψ projection
    joint components directSum blocks mark code fine hcard
  have result := uniformised_product_disc (C := C) (Y := Y) (H := H) (W := W) A hu B P
    factor identify polar action dual fixed natural dualAdj L hs e Λ i inj image imageInj algebraic a comm lift
  exact result b rat hW α ew base standard pairLvl (by simpa only [hp] using induced)
    (by simpa only [hp] using functorial) Valid form J op opInj productMetric r bInt wReal
    inc matchInt compatible hol realAdj comparison ψ projection joint components directSum
    blocks mark code fine hcard basis
#print axioms source_product_disc
end Q473Plus.Effect.RankTables
