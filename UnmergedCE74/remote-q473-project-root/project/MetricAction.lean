import MetricSharpProduct
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
theorem algebraic_level_equiv {X D : Type} [AddCommGroup X] [AddCommGroup D]
    (N : ℕ) (j : X →+ D) (inj : Function.Injective j)
    (onto : ∀ y : D, N • y = 0 → ∃ x, j x = y) :
    ∃ t : ↥(division D N) ≃+ ↥(division X N), ∀ x, (t.symm x).val = j x.val := by
  let f : ↥(division X N) →+ ↥(division D N) := {
    toFun := fun x => ⟨j x.val, by
      change N • j x.val = 0
      rw [← map_nsmul, show N • x.val = 0 from x.property, map_zero]⟩
    map_zero' := Subtype.ext (map_zero j)
    map_add' := fun x y => Subtype.ext (map_add j x.val y.val) }
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (inj (congrArg Subtype.val h))
    · intro y
      obtain ⟨x,hx⟩ := onto y.val y.property
      have h : N • x = 0 := by
        apply inj
        rw [map_nsmul, hx, map_zero]
        exact y.property
      exact ⟨⟨x,h⟩,Subtype.ext hx⟩
  exact ⟨(AddEquiv.ofBijective f bij).symm,fun _ => rfl⟩

variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 9000000 in
theorem uniformised_product_disc [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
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
    (matchBasis : ∀ j, i (basis.symm (Pi.single j 1)).val = w j), ∀ (_ : 0 < A.dim)
    (orderBasis : Basis (Fin (finrank ℤ L.toAddSubgroup)) ℤ L),
    ∃ pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ,
    (Matrix.of fun j k => (matrixAction (integralAction e Λ pres) basis
      (e.symm (orderBasis j * orderBasis k))).trace).det.natAbs ≤ delta A.dim C := by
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
  intro hm orderBasis
  refine ⟨pres,?_⟩
  exact sharp_product_disc (C := C) A hu B P factor identify
    polar action dual fixed natural dualAdj L hs e Λ i inj t a comm pres nat b
    rat hW α ew base standard pairLvl induced functorial Valid form J op opInj productMetric
    r bInt wReal inc matchInt compatible hol realAdj comparison ψ projection joint components
    directSum blocks mark code fine hcard basis w faithful complex metric linear pairAdj
    skewForm restriction matchBasis hm orderBasis
end Q473Plus.Effect.RankTables
