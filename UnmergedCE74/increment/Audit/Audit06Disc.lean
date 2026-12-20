import MetricSharpFixed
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
theorem audit06_four_product_disc [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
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
      f (e x).val * change.val), ∀ (_ : 0 < A.dim) 
    (orderBasis : Basis (Fin (finrank ℤ L.toAddSubgroup)) ℤ L),
    (Matrix.of fun i j => (matrixAction r basis (e.symm (orderBasis i * orderBasis j))).trace).det.natAbs
      ≤ delta A.dim C := by
  intro G ρ γ σ L hs e Λ t ι D pres nat etr epos b nd rosati rat hW α ew base
    standard weil compare Valid S _ _ _ form J pos op agree hol realAdj comparison pair
    naturality mark code fine hcard f hf adj T _ r basis change changeBasis
  intro hm orderBasis
  have faithful : Function.Injective r := by
    intro x y h
    have same : matrixAction r basis x = matrixAction r basis y := by
      unfold matrixAction
      simp [h]
    have heq : f (e x).val * change.val = f (e y).val * change.val := by
      rw [← changeBasis, ← changeBasis, same]
    apply e.injective
    apply Subtype.ext
    apply hf
    have hc := congrArg (fun M => M * (↑(change⁻¹) : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)) heq
    simpa [mul_assoc] using hc
  exact sharp_four_product_disc A hu B P factor identify polar action dual fixed natural dualAdj
    L hs e Λ t pres nat etr epos b nd rosati rat hW α ew base standard weil compare
    Valid form J pos op agree hol realAdj comparison pair naturality mark code fine hcard
    f hf adj r basis change changeBasis hm faithful orderBasis
end Q473Plus.Effect.RankTables
