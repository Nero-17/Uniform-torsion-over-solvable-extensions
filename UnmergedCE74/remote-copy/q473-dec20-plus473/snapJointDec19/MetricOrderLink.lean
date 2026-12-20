import MetricWeilLevel
import MetricProductTables
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 9000000 in
theorem uniformised_product_tables [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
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
      (image : A.Points →+ (U ⧸ Λ.map i)) (imageInj : Function.Injective image)
      (algebraic : ∀ y : U ⧸ Λ.map i, (3:ℕ)^u • y = 0 → ∃ x, image x = y),
    let ι := productMatrix B P identify e
    ∀ (a : R →+* Module.End ℝ U) (comm : ∀ (z : R) v, i (z • v) = a z (i v))
    (lift : ∀ (z : L) (x : A.Points) (v : U), QuotientAddGroup.mk' (Λ.map i) v = image x →
      QuotientAddGroup.mk' (Λ.map i) (a z.val v) = image ((e.symm z).val x))
    (b : V →ₗ[ℚ] Dual ℚ V)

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
    (basis : Λ ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ))
    (w : Basis (Fin (2*A.dim)) ℝ U)

    (complex : U →ₗ[ℝ] U)
    (metric : ∀ x y, inner ℝ x y = ψ (complex x) y)
    (linear : ∀ z x, complex (a z x) = a z (complex x))
    (pairAdj : ∀ z x y, ψ (a z x) y = ψ x (a (star z) y))
    (skewForm : ∀ x y, ψ x y = -ψ y x)
    (restriction : ∀ x y, ψ (i x) (i y) = (b x y : ℝ))
    (matchBasis : ∀ j, i (basis.symm (Pi.single j 1)).val = w j), ∀ (hm : 0 < A.dim) (count : ℕ → ℕ → ℕ) (d : ℕ), C = count A.dim d → fixedTableCoverage A count d := by
  intro G ρ γ L hs e Λ U _ _ i inj image imageInj algebraic ι a comm lift b rat hW α ew base
    standard pairLvl induced functorial Valid S _ _ _ form J op opInj productMetric
    T _ n r bInt wReal inc matchInt compatible hol realAdj comparison ψ projection joint components directSum
    blocks mark code fine hcard basis w complex metric linear pairAdj skewForm restriction matchBasis
  obtain ⟨t,ht⟩ := algebraic_level_equiv (3^u) image imageInj algebraic
  have pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ := by
    intro z x hx
    apply (mapped_lattice Λ i inj _).mp
    rw [comm]
    apply (QuotientAddGroup.eq_zero_iff _).mp
    have he : QuotientAddGroup.mk' (Λ.map i) (i x) = image 0 := by
      rw [map_zero]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ((mapped_lattice Λ i inj x).mpr hx)
    exact (lift z 0 (i x) he).trans (by rw [map_zero, map_zero])
  have nat : ∀ (z : L) x, (t.symm (groundLevel (3^u) e z x)).val =
      QuotientAddGroup.map (Λ.map i) (Λ.map i) (a z.val).toAddMonoidHom
        (preserve_real_lattice Λ i a comm pres z) (t.symm x).val := by
    intro z x
    rw [ht, ht]
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk'_surjective (Λ.map i) (image x.val)
    rw [← hv]
    exact (lift z x.val v hv).symm
  have faithful : Function.Injective a := by
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    obtain ⟨m,hm,mem⟩ := rational_betti_span L rat z
    let y : L := ⟨m • z,mem⟩
    have hy : a y.val = 0 := by
      change a (m • z) = 0
      rw [map_nsmul, hz, smul_zero]
    have zero : e.symm y = 0 := by
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      obtain ⟨v,hv⟩ := QuotientAddGroup.mk'_surjective (Λ.map i) (image x)
      apply imageInj
      change image ((e.symm y).val x) = image 0
      rw [← lift y x v hv, hy, map_zero]
      exact map_zero _
    have h : m • z = 0 := congrArg Subtype.val (e.symm.injective (zero.trans (map_zero e.symm).symm))
    rw [← Nat.cast_smul_eq_nsmul ℚ] at h
    exact (smul_eq_zero.mp h).resolve_left (by positivity)
  intro hm count d eqC
  exact fixed_product_tables (C := C) A hu B P factor identify
    polar action dual fixed natural dualAdj L hs e Λ i inj t a comm pres nat b
    rat hW α ew base standard pairLvl induced functorial Valid form J op opInj productMetric
    r bInt wReal inc matchInt compatible hol realAdj comparison ψ projection joint components
    directSum blocks mark code fine hcard basis w faithful complex metric linear pairAdj
    skewForm restriction matchBasis hm count d eqC
end Q473Plus.Effect.RankTables
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 9000000 in
theorem metric_level_order_tables [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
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
    (matchBasis : ∀ j, i (basis.symm (Pi.single j 1)).val = w j), ∀ (hm : 0 < A.dim) (count : ℕ → ℕ → ℕ) (d : ℕ), C = count A.dim d → fixedTableCoverage A count d := by
  intro G ρ γ L hs e Λ U _ _ i inj D _ exp expOnto periods j jInj analytic basis ι a comm f expNat pointNat
  have factor := geometric_factor_of_descent P.variety (3^u) surj descent
  obtain ⟨polar,hp,fixed,dualAdj⟩ := polar_source P.variety identify p ker onto action dual definedOver rosati
  obtain ⟨q,image,_,hj,imageInj,lift⟩ := exponential_image_lift (Λ.map i) exp expOnto periods j jInj
    (fun z : L => fun v => a z.val v) f (fun z : L => fun x => (e.symm z).val x) expNat pointNat
  have algebraic := algebraic_of_metric_basis A analytic Λ i basis (3^u) (by positivity) image imageInj
  intro b rat hW α ew base standard pairLvl induced functorial Valid S _ _ _ form J op opInj
    productMetric T _ n r bInt wReal inc matchInt compatible hol realAdj comparison ψ projection
    joint components directSum blocks mark code fine hcard
  have result := uniformised_product_tables (C := C) (Y := Y) (H := H) (W := W) A hu B P
    factor identify polar action dual fixed natural dualAdj L hs e Λ i inj image imageInj algebraic a comm lift
  exact result b rat hW α ew base standard pairLvl (by simpa only [hp] using induced)
    (by simpa only [hp] using functorial) Valid form J op opInj productMetric r bInt wReal
    inc matchInt compatible hol realAdj comparison ψ projection joint components directSum
    blocks mark code fine hcard basis
#print axioms metric_level_order_tables
end Q473Plus.Effect.RankTables
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 9000000 in
theorem metric_weil_level_tables [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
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
    (matchBasis : ∀ j, i (basis.symm (Pi.single j 1)).val = w j), ∀ (hm : 0 < A.dim) (count : ℕ → ℕ → ℕ) (d : ℕ), C = count A.dim d → fixedTableCoverage A count d := by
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
  exact metric_level_order_tables (C := C) (Y := Y) (H := H) (W := W) (R := R) (V := V)
    A hu B P surj descent identify p ker onto action dual defK natural ros
    L hs e Λ i inj exp expOnto periods j jInj analytic basis a comm f expNat pointNat b rat hW α ew
    base standard (fun x y => value (pair (3^u) x y)) induced
    (fun g x y => congrArg value (funct u g x y))
#print axioms metric_weil_level_tables
end Q473Plus.Effect.RankTables

