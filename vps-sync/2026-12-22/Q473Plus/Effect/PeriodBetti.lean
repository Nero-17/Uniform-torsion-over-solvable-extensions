import Q473Plus.Effect.PositivePeriod
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E Γ G H Y W R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {u : ℕ}
set_option maxHeartbeats 1600000 in
theorem period_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] [Finite Y] {C : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hu : 0 < u)
    (ρ : E →+* AddMonoid.End (G × G))
    (X : AbelianVariety K) (analytic : GeometricUniformisation)
    (factor : MilneGeometricFactor X)
    (t : ↥(division X.Points (3^u)) ≃+ G × G) (identify : E ≃+* ↥(geometricEndRing X))
    (coord : ∀ y x, (t.symm (ρ y (t x))).val = (identify y).val x.val)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x =
      ((σ a).prodCongr (σ a)) (ρ f (((σ a).prodCongr (σ a)).symm x)))
    (gadj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (b : V →ₗ[ℚ] Dual ℚ V) (nd : Function.Injective b)
    (rosati : ∀ (a : R) x y, b (a • x) y = b x (star a • y))
    (rat : ∀ x : R, ∃ n : ℕ, 0 < n ∧ n • x ∈ L)
    (hW : ∀ x : W, (3:ℕ)^u • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)
    (weil : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (Z : L → G →+ G) (hg : ∀ z a x, σ a (Z z x) = Z z (σ a x))
    (D : AddSubgroup ((V × V) × G))
    (onto : ∀ x : G, ∃ v, (v,x) ∈ D)
    (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (hz : ∀ z : L, ∀ (v : V × V) x, (v,x) ∈ D → ((z.val • v.2, -(star z.val • v.1)),Z z x) ∈ D)
    (compare : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (fourRep R V (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    {S : Type} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (form : S →ₗ[ℝ] Dual ℝ S) (J : S →ₗ[ℝ] S)
    (pos : ∀ x : S, x ≠ 0 → 0 < form (J x) x)
    (op : E →+* Module.End ℝ S) (faithful : Function.Injective op)
    (hol : ∀ U x, op U (J x) = J (op U x))
    (realAdj : ∀ U x y, form (op U x) y = form x (op (star U) y))
    (scalarExtension : ∀ U : invariantRing γ,
      (op U.val).det = ((fourRep R V (ι U)).det : ℝ))
    (mark : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (∀ x : S, x ≠ 0 → 0 < form (J x) (op B.val x)) →
      (op B.val).det = 1 →
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β)
    (code : ∀ B β, Valid B β → Y)
    (fine : ∀ B C β δ (h : Valid B β) (h' : Valid C δ), code B β h = code C δ h' →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w) 

    (hcard : Nat.card Y ≤ C)
    (e : ↥(groundOrder A) ≃+* ↥L)
    (f : R →ₐ[ℚ] Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)
    (hf : Function.Injective f) (adj : ∀ x, f (star x) = (f x)ᴴ)
    {T : Type} [AddCommGroup T]
    (r : ↥(groundOrder A) →+* Module.End ℤ T) (basis : T ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ))
    (P : (Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)ˣ)
    (changeBasis : ∀ x, P.val * (Int.castRingHom ℝ).mapMatrix (matrixAction r basis x) =
      f (e x).val * P.val) : markedHomology A C := by
  refine marked_betti A hu ρ X analytic factor t identify coord σ γ compat gadj
    L hs ι inj lift integral invol etr epos b nd rosati rat hW α ew base standard weil
    Z hg D onto single hz compare Valid (fun B => positivePeriod form J op B.val)
    ?_ ?_ ?_ code fine hcard e f hf adj r basis P changeBasis
  · intro U hU B eq
    rw [eq]
    apply period_pull form J pos op hol realAdj
    rw [scalarExtension]
    exact_mod_cast hU
  · intro B n hn h
    exact period_divide form J op faithful B.val n hn h
  · intro B β h hd hlevel
    exact mark B β h.1 h.2 (by rw [scalarExtension,hd];norm_num) hlevel
end Q473Plus.Effect.RankTables
