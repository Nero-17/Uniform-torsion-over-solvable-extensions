import Q473Plus.Effect.ProjectiveDegree
namespace Q473Plus.Effect.Coleman
open Module Q473.Polar Q473Plus.Effect.RankTables CornerTransport MulOpposite
variable {R Y W : Type*} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
  [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Finite Y] {m C disc : ℕ}

theorem polarized_table_cover (L : Subring R) [Module.Finite ℤ L.toAddSubgroup]
    (starClosed : ∀ z ∈ L, star z ∈ L)
    (hm : 0 < m) (hcard : Nat.card Y ≤ C) (μ : ℕ → ℝ)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m)) (first : μ 1 ≤ Real.sqrt (2*m))
    (minima : ∀ k : ℕ, 1 ≤ k → k < finrank ℤ L.toAddSubgroup → μ k < μ (k+1) →
      MinimaRanks L.toAddSubgroup k (μ k) (μ (k+1)))
    (embed : (Fin 4 → R) →+ W) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (point : L → PolarPrime (primeCutoff C) → Y)
    (polar : ∀ z : L, ∀ s t : PolarPrime (primeCutoff C), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x))
    (attained : finrank ℤ L.toAddSubgroup ≤
      finrank ℚ (shortSpan L.toAddSubgroup (μ (finrank ℤ L.toAddSubgroup))))
    (p : L →+ L →+ ℤ) (pos : ∀ x, p x x = 0 → x = 0)
    (cs : ∀ x y, |(p x y : ℝ)| ≤ ‖(x : R)‖ * ‖(y : R)‖) :
    ∃ E : Coordinates (1 : L) (finrank ℤ L.toAddSubgroup),
      regularCoefficients E ∈ (computedCatalog (shortCap m C ^ 2) (shortCap m C ^ 3)) (finrank ℤ L.toAddSubgroup) := by
  obtain ⟨b,short,full,ind⟩ := frame_of_polarized_order L starClosed hm hcard μ
    hrank hcap unit first minima embed norm discrete point polar attained
  exact short_catalog p b pos full ind (fun x => ‖(x : R)‖) (fun _ => norm_nonneg _)
    cs (fun x y => norm_mul_le (x : R) (y : R)) (shortCap m C) short


end Q473Plus.Effect.Coleman

namespace Q473Plus.Effect.Coleman
open Module Q473.Polar Q473Plus.Effect.RankTables CornerTransport MulOpposite
variable {R Y W : Type*} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
  [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Finite Y] {m C disc : ℕ}

theorem integral_table_cover (L : Subring R) [Module.Finite ℤ L.toAddSubgroup]
    (starClosed : ∀ z ∈ L, star z ∈ L)
    (hm : 0 < m) (hcard : Nat.card Y ≤ C)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m))
    (integer : ∀ x ∈ L.toAddSubgroup, ∃ n : ℕ, ‖x‖^2 = n)
    (embed : (Fin 4 → R) →+ W) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (point : L → PolarPrime (primeCutoff C) → Y)
    (polar : ∀ z : L, ∀ s t : PolarPrime (primeCutoff C), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x))
    (p : L →+ L →+ ℤ) (pos : ∀ x, p x x = 0 → x = 0)
    (cs : ∀ x y, |(p x y : ℝ)| ≤ ‖(x : R)‖ * ‖(y : R)‖) :
    ∃ E : Coordinates (1 : L) (finrank ℤ L.toAddSubgroup),
      regularCoefficients E ∈ (computedCatalog (shortCap m C ^ 2) (shortCap m C ^ 3)) (finrank ℤ L.toAddSubgroup) := by
  obtain ⟨μ,hμ⟩ := integral_minima L.toAddSubgroup integer
  have first : μ 1 ≤ Real.sqrt (2*m) := by
    apply (hμ 1 (by decide) hrank).2
    let S := shortSpan L.toAddSubgroup (Real.sqrt (2*m))
    have h1 : (1 : R) ∈ S := Submodule.subset_span ⟨L.one_mem,unit.le⟩
    have nz : (1 : R) ≠ 0 := by
      intro h
      rw [h,norm_zero] at unit
      have : 0 < Real.sqrt (2*(m : ℝ)) := by positivity
      exact this.ne unit
    have : Nontrivial S := ⟨⟨⟨1,h1⟩,0,fun h => nz (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  refine polarized_table_cover L starClosed hm hcard μ hrank hcap unit first ?_
    embed norm discrete point polar (hμ _ hrank le_rfl).1 p pos cs
  intro k hk lt gap
  exact MinimaRanks.of_closed_balls gap (hμ k hk lt.le).1
    (hμ (k+1) (Nat.succ_pos _) lt).2


end Q473Plus.Effect.Coleman

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module Q473Plus.Effect.RankTables CornerTransport MulOpposite
open scoped Matrix
variable {E Γ G H Y W R V : Type*} [Ring E] [StarRing E] [NormedRing R]
    [NormedSpace ℚ R] [StarRing R] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {P u : ℕ}

theorem fine_table_cover [FiniteDimensional ℚ R] [Finite Y] {m C : ℕ} (hu : 0 < u)
    (ρ : E →+* AddMonoid.End (G × G))
    (ker : ∀ y, ρ y = 0 → ∃ z, y = (3:ℕ)^u • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x =
      ((σ a).prodCongr (σ a)) (ρ f (((σ a).prodCongr (σ a)).symm x)))
    (gadj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) [Module.Finite ℤ L.toAddSubgroup] (hs : ∀ z ∈ L, star z ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (detadj : ∀ M, (rep Mᴴ).det = (rep M).det)
    (hN : ∀ x : G, (3:ℕ)^u • x = 0) (hW : ∀ x : W, (3:ℕ)^u • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)
    (weil : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (Z : L → G →+ G) (hg : ∀ z a x, σ a (Z z x) = Z z (σ a x))
    (D : AddSubgroup ((V × V) × G))
    (onto : ∀ x : G, ∃ v, (v,x) ∈ D)
    (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (hz : ∀ z : L, ∀ v x, (v,x) ∈ D → (skewModule z.val v,Z z x) ∈ D)
    (compare : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (rep (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    (criterion : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (rep (ι B)).det = 1 →
      (∃ M : Matrix (Fin 4) (Fin 4) R, (rep M).det = 1 ∧ ι B = Mᴴ*M) →
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β)
    (traceR : R →+ ℝ) (sq : ∀ x : R, ‖x‖^2 = traceR (star x * x))
    (code : ∀ B β, Valid B β → Y)
    (fine : ∀ B C β δ (h : Valid B β) (h' : Valid C δ), code B β h = code C δ h' →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w) 
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (hm : 0 < m) (hcard : Nat.card Y ≤ C)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m))
    (integer : ∀ x ∈ L.toAddSubgroup, ∃ n : ℕ, ‖x‖^2 = n)
    (embed : (Fin 4 → R) →+ U) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (p : L →+ L →+ ℤ) (pos : ∀ x, p x x = 0 → x = 0)
    (cs : ∀ x y, |(p x y : ℝ)| ≤ ‖(x : R)‖ * ‖(y : R)‖) :
    ∃ E : Coordinates (1 : L) (finrank ℤ L.toAddSubgroup),
      regularCoefficients E ∈ (computedCatalog (shortCap m C ^ 2) (shortCap m C ^ 3)) (finrank ℤ L.toAddSubgroup) := by
  obtain ⟨point,polar⟩ := fine_isometries (P := primeCutoff C) hu ρ ker σ γ compat gadj
    L hs ι inj lift integral invol etr epos rep act detadj hN hW α ew base standard weil
    Z hg D onto single hz compare Valid criterion traceR sq code fine
  exact integral_table_cover L hs hm hcard hrank hcap unit integer embed norm discrete point polar
    p pos cs


end Q473Plus.Effect.Coleman

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module Q473Plus.Effect.RankTables CornerTransport MulOpposite
open scoped Matrix
open Q473Plus.Effect.Atlas UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
variable {E Γ G H Y W R V : Type*} [Ring E] [StarRing E] [NormedRing R]
    [NormedSpace ℚ R] [StarRing R] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {P u : ℕ}

theorem counted_table_cover [FiniteDimensional ℚ R] {m d q : ℕ}
    {A₀ k : Type} [Encodable A₀] [Field k] [CharZero k] [IsAlgClosed k]
    {Δ : Type*} [Finite Δ]
    (count : Count) (c : A₀ → k) (one : A₀) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] [IsGalois K k] (hc : ∀ r, c r ∈ K)
    (check : PresentationCode A₀ q → Bool) (witness : ∃ c, check c = true)
    (deg : ℕ) (hdeg : deg ≤ d)
    (red : Δ → Fin (2*(4*m)) → Fin (2*(4*m)) → ZMod (level (4*m))) (hred : Function.Injective red)
    (degree : Module.finrank ℚ K ≤ deg * Nat.card Δ)
    (valid : (Fin q → k) → Prop) (orbit : (Fin q → k) → (Fin q → k) → Prop)
    (qe : ∀ A, check A = true ↔ acceptable c valid orbit A)
    (present : Y → Fin q → k) (hp : ∀ y, valid (present y))
    (distinct : ∀ y z, orbit (present y) (present z) → y = z)
    (fixed : ∀ y (σ : k ≃ₐ[K] k), orbit (σ ∘ present y) (present y))
    (geometry : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin q → Ω) → Prop) (o : (Fin q → Ω) → (Fin q → Ω) → Prop)
        (B : PresentationCode A₀ q),
        (∀ A, check A = true → acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ t y, Joint.relation B.2.2.2 c t y → ∀ W : IntermediateField k L,
          W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W)
    (ρ : E →+* AddMonoid.End (G × G))
    (ker : ∀ y, ρ y = 0 → ∃ z, y = level (4*m) • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x =
      ((σ a).prodCongr (σ a)) (ρ f (((σ a).prodCongr (σ a)).symm x)))
    (gadj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) [Module.Finite ℤ L.toAddSubgroup] (hs : ∀ z ∈ L, star z ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (detadj : ∀ M, (rep Mᴴ).det = (rep M).det)
    (hN : ∀ x : G, level (4*m) • x = 0) (hW : ∀ x : W, level (4*m) • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)
    (weil : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (Z : L → G →+ G) (hg : ∀ z a x, σ a (Z z x) = Z z (σ a x))
    (D : AddSubgroup ((V × V) × G))
    (onto : ∀ x : G, ∃ v, (v,x) ∈ D)
    (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (hz : ∀ z : L, ∀ v x, (v,x) ∈ D → (skewModule z.val v,Z z x) ∈ D)
    (compare : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (rep (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    (criterion : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (rep (ι B)).det = 1 →
      (∃ M : Matrix (Fin 4) (Fin 4) R, (rep M).det = 1 ∧ ι B = Mᴴ*M) →
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β)
    (traceR : R →+ ℝ) (sq : ∀ x : R, ‖x‖^2 = traceR (star x * x))
    (code : ∀ B β, Valid B β → Y)
    (fine : ∀ B C β δ (h : Valid B β) (h' : Valid C δ), code B β h = code C δ h' →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w) 
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (hm : 0 < m)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m))
    (integer : ∀ x ∈ L.toAddSubgroup, ∃ n : ℕ, ‖x‖^2 = n)
    (embed : (Fin 4 → R) →+ U) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (p : L →+ L →+ ℤ) (pos : ∀ x, p x x = 0 → x = 0)
    (cs : ∀ x y, |(p x y : ℝ)| ≤ ‖(x : R)‖ * ‖(y : R)‖) :
    ∃ E : Coordinates (1 : L) (finrank ℤ L.toAddSubgroup),
      regularCoefficients E ∈ (computedCatalog (shortCap m (presentationBound one check witness (4*m) d) ^ 2) (shortCap m (presentationBound one check witness (4*m) d) ^ 3)) (finrank ℤ L.toAddSubgroup) := by
  obtain ⟨finite,hcard⟩ := count_moduli count c one hone K hc check witness deg hdeg red
    hred degree valid orbit qe present hp distinct fixed geometry
  have hu : 0 < Nat.find (level_exists (4*m)) := by
    have h := Nat.find_spec (level_exists (4*m))
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero,pow_zero] at h
    omega
  exact fine_table_cover hu ρ ker σ γ compat gadj L hs ι inj lift integral invol etr epos
    rep act detadj hN hW α ew base standard weil Z hg D onto single hz compare
    Valid criterion traceR sq code fine hm hcard hrank hcap unit integer embed norm
    discrete p pos cs


end Q473Plus.Effect.Coleman

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module Q473Plus.Effect.RankTables CornerTransport MulOpposite
open scoped Matrix
open Q473Plus.Effect.Atlas UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
variable {E Γ G H Y W R V : Type*} [Ring E] [StarRing E] [NormedRing R]
    [NormedSpace ℚ R] [StarRing R] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {P u : ℕ}

theorem model_table_cover [FiniteDimensional ℚ R] {m d q : ℕ}
    {A₀ k : Type} [Encodable A₀] [Field k] [CharZero k] [IsAlgClosed k]
    {Δ : Type*} [Finite Δ]
    (count : Count) (c : A₀ → k) (one : A₀) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] [IsGalois K k] (hc : ∀ r, c r ∈ K)
    (check : PresentationCode A₀ q → Bool)
    (deg : ℕ) (hdeg : deg ≤ d)
    (red : Δ → Fin (2*(4*m)) → Fin (2*(4*m)) → ZMod (level (4*m))) (hred : Function.Injective red)
    (degree : Module.finrank ℚ K ≤ deg * Nat.card Δ)
    (valid : (Fin q → k) → Prop) (orbit : (Fin q → k) → (Fin q → k) → Prop)
    (qe : ∀ A, check A = true ↔ acceptable c valid orbit A)
    (geometry : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin q → Ω) → Prop) (o : (Fin q → Ω) → (Fin q → Ω) → Prop)
        (B : PresentationCode A₀ q),
        (∀ A, check A = true ↔ acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ t y, Joint.relation B.2.2.2 c t y → ∀ W : IntermediateField k L,
          W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W)
    (ρ : E →+* AddMonoid.End (G × G))
    (ker : ∀ y, ρ y = 0 → ∃ z, y = level (4*m) • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x =
      ((σ a).prodCongr (σ a)) (ρ f (((σ a).prodCongr (σ a)).symm x)))
    (gadj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) [Module.Finite ℤ L.toAddSubgroup] (hs : ∀ z ∈ L, star z ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (detadj : ∀ M, (rep Mᴴ).det = (rep M).det)
    (hN : ∀ x : G, level (4*m) • x = 0) (hW : ∀ x : W, level (4*m) • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)
    (weil : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (Z : L → G →+ G) (hg : ∀ z a x, σ a (Z z x) = Z z (σ a x))
    (D : AddSubgroup ((V × V) × G))
    (onto : ∀ x : G, ∃ v, (v,x) ∈ D)
    (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (hz : ∀ z : L, ∀ v x, (v,x) ∈ D → (skewModule z.val v,Z z x) ∈ D)
    (compare : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (rep (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    (criterion : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (rep (ι B)).det = 1 →
      (∃ M : Matrix (Fin 4) (Fin 4) R, (rep M).det = 1 ∧ ι B = Mᴴ*M) →
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β)
    (traceR : R →+ ℝ) (sq : ∀ x : R, ‖x‖^2 = traceR (star x * x))
    (frame : ∀ B β, Valid B β → Fin q → k)
    (ok : ∀ B β h, valid (frame B β h))
    (stable : ∀ B β h (τ : k ≃ₐ[K] k), orbit (τ ∘ frame B β h) (frame B β h))
    (recognize : ∀ B C β δ (h : Valid B β) (h' : Valid C δ),
      orbit (frame B β h) (frame C δ h') →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (hm : 0 < m)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m))
    (integer : ∀ x ∈ L.toAddSubgroup, ∃ n : ℕ, ‖x‖^2 = n)
    (embed : (Fin 4 → R) →+ U) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (p : L →+ L →+ ℤ) (pos : ∀ x, p x x = 0 → x = 0)
    (cs : ∀ x y, |(p x y : ℝ)| ≤ ‖(x : R)‖ * ‖(y : R)‖) :
    ∃ E : Coordinates (1 : L) (finrank ℤ L.toAddSubgroup),
      regularCoefficients E ∈ (computedCatalog (shortCap m (presentationBound one check (model_witness c check geometry) (4*m) d) ^ 2) (shortCap m (presentationBound one check (model_witness c check geometry) (4*m) d) ^ 3)) (finrank ℤ L.toAddSubgroup) := by
  let Z₀ := {a : invariantRing γ × (H ≃+ G × G) // Valid a.1 a.2}
  let v : Z₀ → Fin q → k := fun z => frame z.val.1 z.val.2 z.property
  have witness := model_witness c check geometry
  have atlas := search_correct c one valid orbit check qe witness
  unfold acceptable at atlas
  obtain ⟨S,present,encode,hp,distinct,fixed,separates⟩ := orbit_image atlas v
    (fun z => ok _ _ _) (fun (τ : k ≃ₐ[K] k) t => τ ∘ t) (fun z τ => stable _ _ _ τ)
  refine counted_table_cover count c one hone K hc check witness deg hdeg red hred degree valid
    orbit qe present hp distinct fixed ?_ ρ ker σ γ compat gadj L hs ι inj lift integral
    invol etr epos rep act detadj hN hW α ew base standard weil Z hg D onto single hz
    compare Valid criterion traceR sq (fun B β h => encode ⟨(B,β),h⟩) ?_ hm hrank hcap
    unit integer embed norm discrete p pos cs
  · intro T _ _
    obtain ⟨Ω,hΩ,ha,hcl,f,v',o,B,all,model,gt⟩ := geometry T
    exact ⟨Ω,hΩ,ha,hcl,f,v',o,B,fun A => (all A).mp,model,gt⟩
  · intro B C β δ h h' eq
    exact recognize B C β δ h h' ((separates ⟨(B,β),h⟩ ⟨(C,δ),h'⟩).mp eq)


end Q473Plus.Effect.Coleman

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module Q473Plus.Effect.RankTables CornerTransport MulOpposite
open scoped Matrix
open Q473Plus.Effect.Atlas UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
variable {E Γ G H Y W R V : Type*} [Ring E] [StarRing E] [NormedRing R]
    [NormedSpace ℚ R] [StarRing R] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {P u : ℕ}

theorem rosati_table_cover [FiniteDimensional ℚ R] {m d q : ℕ}
    {A₀ k : Type} [Encodable A₀] [Field k] [CharZero k] [IsAlgClosed k]
    {Δ : Type*} [Finite Δ]
    (count : Count) (c : A₀ → k) (one : A₀) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] [IsGalois K k] (hc : ∀ r, c r ∈ K)
    (check : PresentationCode A₀ q → Bool)
    (deg : ℕ) (hdeg : deg ≤ d)
    (red : Δ → Fin (2*(4*m)) → Fin (2*(4*m)) → ZMod (level (4*m))) (hred : Function.Injective red)
    (degree : Module.finrank ℚ K ≤ deg * Nat.card Δ)
    (valid : (Fin q → k) → Prop) (orbit : (Fin q → k) → (Fin q → k) → Prop)
    (qe : ∀ A, check A = true ↔ acceptable c valid orbit A)
    (geometry : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin q → Ω) → Prop) (o : (Fin q → Ω) → (Fin q → Ω) → Prop)
        (B : PresentationCode A₀ q),
        (∀ A, check A = true ↔ acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ t y, Joint.relation B.2.2.2 c t y → ∀ W : IntermediateField k L,
          W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W)
    (ρ : E →+* AddMonoid.End (G × G))
    (ker : ∀ y, ρ y = 0 → ∃ z, y = level (4*m) • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x =
      ((σ a).prodCongr (σ a)) (ρ f (((σ a).prodCongr (σ a)).symm x)))
    (gadj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) [Module.Finite ℤ L.toAddSubgroup] (hs : ∀ z ∈ L, star z ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (detadj : ∀ M, (rep Mᴴ).det = (rep M).det)
    (hN : ∀ x : G, level (4*m) • x = 0) (hW : ∀ x : W, level (4*m) • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)
    (weil : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (Z : L → G →+ G) (hg : ∀ z a x, σ a (Z z x) = Z z (σ a x))
    (D : AddSubgroup ((V × V) × G))
    (onto : ∀ x : G, ∃ v, (v,x) ∈ D)
    (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (hz : ∀ z : L, ∀ v x, (v,x) ∈ D → (skewModule z.val v,Z z x) ∈ D)
    (compare : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (rep (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    (criterion : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (rep (ι B)).det = 1 →
      (∃ M : Matrix (Fin 4) (Fin 4) R, (rep M).det = 1 ∧ ι B = Mᴴ*M) →
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β)
    (traceR : R →+ ℝ) (sq : ∀ x : R, ‖x‖^2 = traceR (star x * x))
    (frame : ∀ B β, Valid B β → Fin q → k)
    (ok : ∀ B β h, valid (frame B β h))
    (stable : ∀ B β h (τ : k ≃ₐ[K] k), orbit (τ ∘ frame B β h) (frame B β h))
    (recognize : ∀ B C β δ (h : Valid B β) (h' : Valid C δ),
      orbit (frame B β h) (frame C δ h') →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (hm : 0 < m)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m))
    (embed : (Fin 4 → R) →+ U) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (tr : L →+ ℤ) (inv : ∀ x, traceR (star x) = traceR x)
    (restriction : ∀ x : L, traceR x.val = (tr x : ℝ)) :
    ∃ E : Coordinates (1 : L) (finrank ℤ L.toAddSubgroup),
      regularCoefficients E ∈ (computedCatalog (shortCap m (presentationBound one check (model_witness c check geometry) (4*m) d) ^ 2) (shortCap m (presentationBound one check (model_witness c check geometry) (4*m) d) ^ 3)) (finrank ℤ L.toAddSubgroup) := by
  obtain ⟨integer,pos,cs,positive⟩ := rosati_data L hs traceR inv sq tr restriction
  exact model_table_cover count c one hone K hc check deg hdeg red hred degree valid
    orbit qe geometry ρ ker σ γ compat gadj L hs ι inj lift integral
    invol etr epos rep act detadj hN hW α ew base standard weil Z hg D onto single hz
    compare Valid criterion traceR sq frame ok stable recognize hm hrank hcap
    unit integer embed norm discrete (rosatiForm L hs tr) pos cs

end Q473Plus.Effect.Coleman

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module Q473Plus.Effect.RankTables CornerTransport MulOpposite
open scoped Matrix
open Q473Plus.Effect.Atlas UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
variable {E Γ G H Y W R V : Type*} [Ring E] [StarRing E] [NormedRing R]
    [NormedSpace ℚ R] [StarRing R] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {P u : ℕ}

theorem projective_table_cover [FiniteDimensional ℚ R] {m d q : ℕ}
    {A₀ k : Type} [Encodable A₀] [Field k] [CharZero k] [IsAlgClosed k]
    {Δ : Type*} [Finite Δ]
    (count : Count) (c : A₀ → k) (one : A₀) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] [IsGalois K k] (hc : ∀ r, c r ∈ K)
    (check : PresentationCode A₀ q → Bool)
    (deg : ℕ) (hdeg : deg ≤ d)
    (red : Δ → Fin (2*(4*m)) → Fin (2*(4*m)) → ZMod (level (4*m))) (hred : Function.Injective red)
    (degree : Module.finrank ℚ K ≤ deg * Nat.card Δ)
    (valid : (Fin q → k) → Prop) (orbit : (Fin q → k) → (Fin q → k) → Prop)
    (qe : ∀ A, check A = true ↔ acceptable c valid orbit A)
    (geometry : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin q → Ω) → Prop) (o : (Fin q → Ω) → (Fin q → Ω) → Prop)
        (B : PresentationCode A₀ q),
        (∀ A, check A = true ↔ acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ (t : Fin q → Ω) (y : Fin B.1 → Ω), Joint.relation B.2.2.2 c t y →
          ProjectiveSections k (IntermediateField.adjoin k (Set.range y)))
    (ρ : E →+* AddMonoid.End (G × G))
    (ker : ∀ y, ρ y = 0 → ∃ z, y = level (4*m) • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x =
      ((σ a).prodCongr (σ a)) (ρ f (((σ a).prodCongr (σ a)).symm x)))
    (gadj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) [Module.Finite ℤ L.toAddSubgroup] (hs : ∀ z ∈ L, star z ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (detadj : ∀ M, (rep Mᴴ).det = (rep M).det)
    (hN : ∀ x : G, level (4*m) • x = 0) (hW : ∀ x : W, level (4*m) • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)
    (weil : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (Z : L → G →+ G) (hg : ∀ z a x, σ a (Z z x) = Z z (σ a x))
    (D : AddSubgroup ((V × V) × G))
    (onto : ∀ x : G, ∃ v, (v,x) ∈ D)
    (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (hz : ∀ z : L, ∀ v x, (v,x) ∈ D → (skewModule z.val v,Z z x) ∈ D)
    (compare : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (rep (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    (criterion : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (rep (ι B)).det = 1 →
      (∃ M : Matrix (Fin 4) (Fin 4) R, (rep M).det = 1 ∧ ι B = Mᴴ*M) →
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β)
    (traceR : R →+ ℝ) (sq : ∀ x : R, ‖x‖^2 = traceR (star x * x))
    (frame : ∀ B β, Valid B β → Fin q → k)
    (ok : ∀ B β h, valid (frame B β h))
    (stable : ∀ B β h (τ : k ≃ₐ[K] k), orbit (τ ∘ frame B β h) (frame B β h))
    (recognize : ∀ B C β δ (h : Valid B β) (h' : Valid C δ),
      orbit (frame B β h) (frame C δ h') →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (hm : 0 < m)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m))
    (embed : (Fin 4 → R) →+ U) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (tr : L →+ ℤ) (inv : ∀ x, traceR (star x) = traceR x)
    (restriction : ∀ x : L, traceR x.val = (tr x : ℝ)) :
    ∃ E : Coordinates (1 : L) (finrank ℤ L.toAddSubgroup),
      regularCoefficients E ∈ (computedCatalog (shortCap m (presentationBound one check (model_witness c check (projective_geometry c check geometry)) (4*m) d) ^ 2) (shortCap m (presentationBound one check (model_witness c check (projective_geometry c check geometry)) (4*m) d) ^ 3)) (finrank ℤ L.toAddSubgroup) := by
  exact rosati_table_cover count c one hone K hc check deg hdeg red hred degree valid
    orbit qe (projective_geometry c check geometry) ρ ker σ γ compat gadj L hs ι inj lift
    integral invol etr epos rep act detadj hN hW α ew base standard weil Z hg D onto single
    hz compare Valid criterion traceR sq frame ok stable recognize hm hrank hcap
    unit embed norm discrete tr inv restriction

end Q473Plus.Effect.Coleman

