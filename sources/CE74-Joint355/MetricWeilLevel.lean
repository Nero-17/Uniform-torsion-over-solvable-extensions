import MetricDualNatural
import MetricRosati
import MetricDefinedOver
import MetricLevelOrder
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 9000000 in
theorem metric_weil_level_disc [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hu : 0 < u)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (surj : ∀ t : P.variety.Points, ∃ x : P.variety.Points, (3:ℕ)^u • x = t)
    (descent : ∀ (y : ↥(geometricEndRing P.variety)) (f : P.variety.Points →+ P.variety.Points),
      (∀ x : P.variety.Points, f ((3:ℕ)^u • x) = y.val x) → f ∈ geometricEndRing P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {DualPts : Type} [AddCommGroup DualPts] (p : P.variety.Points →+ DualPts)
    (ker : ∀ x, p x = 0 → x = 0) (onto : Function.Surjective p)
    (action : Field.absoluteGaloisGroup K → DualPts → DualPts) (dual : E → DualPts → DualPts)
    (stable : ∀ a (n : ℕ) (z : DualPts), 0 < n → n • z = 0 → n • action a z = 0)
    {Root : ℕ → Type} (pair : ∀ n, P.variety.Points → DualPts → Root n)
    (twist : ∀ n, Field.absoluteGaloisGroup K → Root n → Root n)
    (weil : ∀ n : ℕ, 0 < n → ∀ a (x : P.variety.Points) z, n • x = 0 → n • z = 0 →
      pair n (a • x) (action a z) = twist n a (pair n x z))
    (polarized : ∀ n : ℕ, 0 < n → ∀ (a : Field.absoluteGaloisGroup K) (x y : P.variety.Points),
      n • x = 0 → n • y = 0 →
      pair n (a • x) (p (a • y)) = twist n a (pair n x (p y)))
    (right : ∀ n : ℕ, 0 < n → ∀ z w : DualPts, n • z = 0 → n • w = 0 →
      (∀ x : P.variety.Points, n • x = 0 → pair n x z = pair n x w) → z = w)
    (detect : ∀ a, (∀ n : ℕ, 0 < n → ∀ y : P.variety.Points, n • y = 0 →
      p (a • y) = action a (p y)) → ∀ y, p (a • y) = action a (p y))
    (transport : ∀ f, ∃ g : E, ∀ x, p ((identify g).val x) = dual f (p x))
    (adj : ∀ n f (x y : ↥(division P.variety.Points (3^n))),
      pair (3^n) ((identify f).val x.val) (p y.val) =
        pair (3^n) x.val (p ((identify (star f)).val y.val)))
    (funct : ∀ n f (x y : ↥(division P.variety.Points (3^n))),
      pair (3^n) ((identify f).val x.val) (p y.val) = pair (3^n) x.val (dual f (p y.val)))
    (faith : ∀ f g : E, (∀ (n : ℕ) (y : ↥(division P.variety.Points (3^n))),
      (identify f).val y.val = (identify g).val y.val) → f = g) :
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
  have defK := definedOver_of_weil P.variety p action stable pair twist weil polarized right detect
  have perf : ∀ (n : ℕ) (a b : P.variety.Points), (3:ℕ)^n • a = 0 → (3:ℕ)^n • b = 0 →
      (∀ x : ↥(division P.variety.Points (3^n)), pair (3^n) x.val (p a) = pair (3^n) x.val (p b)) → a = b := by
    intro n a b ha hb he
    apply sub_eq_zero.mp
    apply ker
    rw [map_sub, sub_eq_zero]
    apply right (3^n) (by positivity)
    · rw [← map_nsmul, ha, map_zero]
    · rw [← map_nsmul, hb, map_zero]
    · exact fun x hx => he ⟨x,hx⟩
  have ros := rosati_of_weil_levels P.variety identify p ker dual transport
    (fun n => Root (3^n)) (fun n => pair (3^n)) adj funct perf faith
  obtain ⟨polar,hp,fixed,dualAdj⟩ := polar_source P.variety identify p ker onto action dual defK ros
  have natural := metric_dual_natural P.variety identify polar action dual fixed dualAdj
    (fun f g h => faith f g (fun n y => h n y.val y.property))
    (fun n => Root (3^n)) (fun n => pair (3^n)) (fun n => twist (3^n))
    (by
      intro n a b ha hb h
      apply perf n a b ha hb
      intro x
      simpa only [hp] using h x.val x.property)
    (by
      intro n f x y hx hy
      simp only [hp]
      exact (funct n f ⟨x,hx⟩ ⟨y,hy⟩).symm)
    (by
      intro n a x y hx hy
      simp only [hp]
      exact polarized (3^n) (by positivity) a x y hx hy)
  intro G ρ γ L hs e Λ U _ _ i inj D _ exp expOnto periods j jInj analytic basis ι a comm f expNat pointNat b rat hW α ew base standard value induced
  exact metric_level_order_disc (C := C) (Y := Y) (H := H) (W := W) (R := R) (V := V)
    A hu B P surj descent identify p ker onto action dual defK natural ros
    L hs e Λ i inj exp expOnto periods j jInj analytic basis a comm f expNat pointNat b rat hW α ew
    base standard (fun x y => value (pair (3^u) x y)) induced
    (fun g x y => congrArg value (funct u g x y))
#print axioms metric_weil_level_disc
end Q473Plus.Effect.RankTables



