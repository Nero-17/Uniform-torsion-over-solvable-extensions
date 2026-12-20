import MetricBettiDegree
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open Q473.PolarBridge CornerTransport
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
theorem metric_div_three {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (h : Function.Surjective (fun x : A.Points => (3 : ℕ) • x)) :
    ∀ n : ℕ, ∀ t : A.Points, ∃ x : A.Points, (3 : ℕ)^n • x = t := by
  intro n
  induction n with
  | zero =>
    intro t
    exact ⟨t, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    intro t
    obtain ⟨y, hy⟩ := ih t
    obtain ⟨x, hx⟩ := h y
    change (3 : ℕ) • x = y at hx
    exact ⟨x, by rw [pow_succ, mul_smul, hx, hy]⟩

theorem metric_descent_three {K : Type} [Field K] (X : AbelianVariety K)
    (step : ∀ (y : ↥(geometricEndRing X)) (f : X.Points →+ X.Points),
      (∀ x : X.Points, f ((3:ℕ) • x) = y.val x) → f ∈ geometricEndRing X) :
    ∀ n : ℕ, ∀ (y : ↥(geometricEndRing X)) (f : X.Points →+ X.Points),
      (∀ x : X.Points, f ((3:ℕ)^n • x) = y.val x) → f ∈ geometricEndRing X := by
  intro n
  induction n with
  | zero =>
    intro y f h
    have eq : f = y.val := by
      apply AddMonoidHom.ext
      intro x
      have hx := h x
      rw [pow_zero,one_smul] at hx
      exact hx
    rw [eq]
    exact y.property
  | succ n ih =>
    intro y f h
    have mem : (3:ℕ) • f ∈ geometricEndRing X := by
      apply ih y
      intro x
      change (3:ℕ) • f ((3:ℕ)^n • x) = y.val x
      rw [← map_nsmul, ← mul_smul, ← pow_succ']
      exact h x
    apply step ⟨(3:ℕ) • f, mem⟩ f
    intro x
    change f ((3:ℕ) • x) = (3:ℕ) • f x
    exact map_nsmul f 3 x

set_option maxHeartbeats 9000000 in
theorem metric_polarized_degree [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hu : 0 < u)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (three : Function.Surjective (fun x : A.Points => (3 : ℕ) • x))
    (step : ∀ (y : ↥(geometricEndRing P.variety)) (f : P.variety.Points →+ P.variety.Points),
      (∀ x : P.variety.Points, f ((3:ℕ) • x) = y.val x) → f ∈ geometricEndRing P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {DualPts : Type} [AddCommGroup DualPts] (p : P.variety.Points →+ DualPts)
    (ker : ∀ x, p x = 0 → x = 0)
    (action : Field.absoluteGaloisGroup K → DualPts → DualPts) (dual : E → DualPts → DualPts)
    {Root : ℕ → Type} (pair : ∀ n, P.variety.Points → DualPts → Root n)
    (twist : ∀ n, Field.absoluteGaloisGroup K → Root n → Root n)
    (weil : ∀ n : ℕ, 0 < n → ∀ a (x : P.variety.Points) z, n • x = 0 → n • z = 0 →
      pair n (a • x) (action a z) = twist n a (pair n x z))
    (overK : ∀ a x, p (a • x) = action a (p x))
    (right : ∀ n : ℕ, 0 < n → ∀ z w : DualPts, n • z = 0 → n • w = 0 →
      (∀ x : P.variety.Points, n • x = 0 → pair n x z = pair n x w) → z = w)
    (q : DualPts →+ P.variety.Points) (inverse : ∀ z, p (q z) = z)
    (forward : Set (P.variety.Points →+ DualPts)) (backward : Set (DualPts →+ P.variety.Points))
    (endomorphisms : Set (DualPts →+ DualPts))
    (hp : p ∈ forward) (hq : q ∈ backward)
    (hd : ∀ f, ∃ d ∈ endomorphisms, ∀ z, d z = dual f z)
    (post : ∀ d ∈ endomorphisms, ∀ a ∈ forward, d.comp a ∈ forward)
    (close : ∀ b ∈ backward, ∀ a ∈ forward, b.comp a ∈ geometricEndRing P.variety)
    (adj : ∀ n f (x y : ↥(division P.variety.Points (3^n))),
      pair (3^n) ((identify f).val x.val) (p y.val) =
        pair (3^n) x.val (p ((identify (star f)).val y.val)))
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
  exact metric_betti_order_degree (C := C) (Y := Y) (H := H) (W := W) (R := R) (V := V)
    A hu B P (metric_div_three A three) (metric_descent_three P.variety step)
    identify p ker action dual pair twist weil
    (by
      intro n hn a x y hx hy
      rw [overK]
      exact weil n hn a x (p y) hx (by rw [← map_nsmul,hy,map_zero]))
    right q inverse forward backward endomorphisms hp hq hd post close
    (by
      intro a
      refine ⟨p,hp,?_⟩
      intro x
      rw [← overK, smul_inv_smul])
    adj funct
#print axioms metric_polarized_degree
end Q473Plus.Effect.RankTables

