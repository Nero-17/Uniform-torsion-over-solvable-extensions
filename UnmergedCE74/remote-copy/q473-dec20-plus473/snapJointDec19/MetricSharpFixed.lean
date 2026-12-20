import MetricSharpDisc
import MetricRankLocal
import MetricKernel
import MetricAdj
import Q473Plus.Effect.MatrixInvolution
import Q473Plus.Effect.ProductMatrix
import Q473Plus.Effect.LevelGraph
import Q473Plus.Effect.GeometricWeil
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 5000000 in
theorem sharp_four_product_disc [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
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
    let σ := divisionGalois B.variety (3^u)
    ∀ (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L) (e : ↥(groundOrder A) ≃+* ↥L)
      (Λ : AddSubgroup V) (t : ↥(division (V ⧸ Λ) (3^u)) ≃+ ↥(division A.Points (3^u))),
    let ι := productMatrix B P identify e
    let D := pairReduction (reductionGraph Λ t) (divisionPair B.points (3^u))
    ∀ (pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ)
    (nat : ∀ (z : L) x, (t.symm (groundLevel (3^u) e z x)).val =
      QuotientAddGroup.map Λ Λ (DistribSMul.toAddMonoidHom V z.val) (pres z) (t.symm x).val)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (b : V →ₗ[ℚ] Dual ℚ V) (nd : Function.Injective b)
    (rosati : ∀ (a : R) x y, b (a • x) y = b x (star a • y))
    (rat : ∀ x : R, ∃ n : ℕ, 0 < n ∧ n • x ∈ L)
    (hW : ∀ x : W, (3:ℕ)^u • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)
    (weil : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (compare : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (fourRep R V (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    {S : Type} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (form : S →ₗ[ℝ] Dual ℝ S) (J : S →ₗ[ℝ] S)
    (pos : ∀ x : S, x ≠ 0 → 0 < form (J x) x)
    (op : E →+* Module.End ℝ S) (agree : ∀ y, LinearMap.trace ℝ S (op y) = (etr y : ℝ))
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
    (f : R →ₐ[ℚ] Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)
    (hf : Function.Injective f) (adj : ∀ x, f (star x) = (f x)ᴴ)
    {T : Type} [AddCommGroup T]
    (r : ↥(groundOrder A) →+* Module.End ℤ T) (basis : T ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ))
    (change : (Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)ˣ)
    (changeBasis : ∀ x, change.val * (Int.castRingHom ℝ).mapMatrix (matrixAction r basis x) =
      f (e x).val * change.val), ∀ (_ : 0 < A.dim) (_ : Function.Injective r)
    (orderBasis : Basis (Fin (finrank ℤ L.toAddSubgroup)) ℤ L),
    (Matrix.of fun i j => (matrixAction r basis (e.symm (orderBasis i * orderBasis j))).trace).det.natAbs
      ≤ delta A.dim C := by
  intro G ρ γ σ L hs e Λ t ι D pres nat etr epos b nd rosati rat hW α ew base
    standard weil compare Valid S _ _ _ form J pos op agree hol realAdj comparison pair
    naturality mark code fine hcard f hf adj T _ r basis change changeBasis
  have lift := productMatrix_lift B P identify e
  have integral := productMatrix_integral B P identify e
  have invol := matrix_involution (invariantRing γ) L hs ι lift integral etr epos
    b nd rosati form op agree realAdj comparison pair naturality
  obtain ⟨hg,onto,single,hz⟩ := skew_pair B (3^u) e hs (reductionGraph Λ t)
    (reductionGraph_onto Λ t) (reductionGraph_single Λ t) (level_graph_action e Λ t pres nat)
  have gadj := fixed_rosati_conjugation P.variety identify polar action dual fixed natural dualAdj
  have ker := fixed_fine_kernel P.variety u factor (divisionPair P.points (3^u))
    identify ρ (levelAction_apply _ _ _)
  have hN : ∀ x : G, (3:ℕ)^u • x = 0 := fun x => Subtype.ext x.property
  obtain ⟨tr,restriction⟩ := integral_betti_trace e f r basis change changeBasis
  have inj := productMatrix_inj B P identify e
  intro hm hr orderBasis
  letI := NormedRing.induced R _ f hf
  letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
  have sq := (homology_metric f hf adj).2.1
  have htr (x : L) : (matrixAction r basis (e.symm x)).trace = tr x := by
    let P := change
    have h := Swap.trace_conjugate P.val (↑P⁻¹) P.inv_val P.val_inv
      ((Int.castRingHom ℝ).mapMatrix (matrixAction r basis (e.symm x))) 1 (f (e (e.symm x)).val) 1
      (changeBasis (e.symm x)) (by simp)
    rw [Matrix.mul_one, Matrix.mul_one, e.apply_symm_apply, restriction] at h
    have ht : ((matrixAction r basis (e.symm x)).trace : ℝ) = (tr x : ℝ) := by
      simpa [Matrix.trace, Matrix.diag] using h
    exact_mod_cast ht
  simp only [htr]
  have criterion : ∀ U : invariantRing γ, ∀ β : H ≃+ G × G,
      star U.val = U.val → (fourRep R V (ι U)).det = 1 →
      (∃ M : Matrix (Fin 4) (Fin 4) R, (fourRep R V M).det = 1 ∧ ι U = Mᴴ*M) →
      (∀ x y, base (β x) (ρ U.val (β y)) = ew x y) → Valid U β := by
    intro U β _ det fac level
    obtain ⟨M,hM,pull⟩ := fac
    obtain ⟨n,F,hn,hF,eq⟩ := integral_pull γ gadj L rat ι inj lift invol (fourRep R V) U M hM pull
    have hp : positivePeriod form J op ((n^2) • U.val) := by
      rw [eq.symm]
      apply period_pull form J pos op hol realAdj
      rw [betti_det comparison _ _ (naturality F)]
      exact_mod_cast hF
    have positive := period_divide form J op (betti_faithful op etr epos agree)
      U.val (n^2) (pow_pos hn _) hp
    exact mark U β positive.1 positive.2
      (by rw [betti_det comparison _ _ (naturality U), det]; norm_num) level
  
  obtain ⟨point,iso⟩ := fine_isometries (P := Coleman.primeCutoff C) hu ρ ker σ γ
    (product_level_compat B.variety (3^u) P identify)
    gadj L hs ι inj lift integral invol etr epos (fourRep R V) fourRep_apply
    (four_det_adjoint b nd rosati _ fourRep_apply)
    hN hW α ew base standard weil (skewLevel B (3^u) e hs) hg D onto single hz compare
    Valid criterion (homologyTrace f) sq code fine
  exact sharp_homology_disc (fixed_rank_local A r basis hr) hm L e hs
    (fun _ _ => C) (d := 0) hcard f hf adj tr restriction point iso orderBasis
end Q473Plus.Effect.RankTables
