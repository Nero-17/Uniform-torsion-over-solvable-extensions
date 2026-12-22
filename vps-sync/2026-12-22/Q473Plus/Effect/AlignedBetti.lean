import Q473Plus.Effect.AlignRoots
import Q473Plus.Effect.WeilCoefficients
import Q473Plus.Effect.PointBetti
import Q473Plus.Effect.DivisionMarking
open CategoryTheory AlgebraicGeometry Q473.DepthBridge.GeometricDescent
open Q473Plus.Effect.Atlas UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open MvPolynomial
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V]
set_option maxHeartbeats 10000000 in
theorem aligned_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hm : 0 < A.dim)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (analytic : GeometricUniformisation) (factor : MilneGeometricFactor P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {D₀ : Type} [AddCommGroup D₀] (μ : P.variety.Points →+ D₀) (injμ : Function.Injective μ)
    (dual : ↥(geometricEndRing P.variety) → D₀ →+ D₀)
    (adjμ : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (F : WeilFamily P.variety identify)
    (count : Count) (decideSentence : Query ℕ Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure ℚ) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence q = true ↔ Query.holds (levelCoefficient A.dim) q (Empty.elim : Empty → Ω))
    (heField : Module.finrank ℚ K ≤ d)
    (S : StandardChart A.dim) :
    let C := S.matrix
    let data := C.data
    let H₀ := data.hilbert
    let n := H₀.n
    let b := H₀.b
    let w := 4 * A.dim
    let r := (2 * level A.dim)^w
    let p := n + (w+w+1) * r
    let indices : Fin (w+w) × Fin r × Fin r ≃ Fin ((w+w) * (r*r)) :=
      (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
    let idx : Fin n ⊕ (Fin (w+w+1) × Fin r) ≃ Fin p :=
      (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
    let eqX := H₀.eqX
    let eqG := H₀.eqG
    let divisors := H₀.divisors
    let divisorChart := H₀.divisorChart
    let chart := H₀.chart
    ∃ (ι₀ : AlgebraicClosure ℚ →+* AlgebraicClosure K) (ζ : AlgebraicClosure K),
    let c := ι₀ ∘ levelCoefficient A.dim
    let one := 0
    let power : ℕ → ℕ := id
    IsPrimitiveRoot ζ (level A.dim) ∧ (∀ j, c (power j) = ζ^j) ∧
    (∀ q, decideSentence q = true ↔ Query.holds c q (Empty.elim : Empty → AlgebraicClosure K)) ∧
    let X₀ := Query.coneIdeal (Ω := AlgebraicClosure K) c eqX
    let G := Query.coneIdeal (Ω := AlgebraicClosure K) c eqG
    let ambient := fun i => (eqX i).recode (Formula.coeff ∘ Sum.map id (idx ∘ Sum.inl)) Formula.var
    let lawGraph := fun i => (eqG i).recode (Formula.coeff ∘ Sum.map id (idx ∘ Sum.inl)) Formula.var
    ∀ (_ : S.Model (Ω := AlgebraicClosure K) c),
    let baseChart := Query.rename (idx ∘ Sum.inl) chart
    let mark := fun (i : Fin (w+w)) j => idx (Sum.inr (i.succ,j))
    let origin := fun j => idx (Sum.inr (0,j))
    let slots := Fin.cons origin mark
    let variety := Query.coneQuery one ambient
    let addition := Query.coneQuery one lawGraph
    let validTest := Query.both baseChart (Query.polarizedFamily one A.dim power indices mark origin
      variety addition (fun i => (ambient i).recode Formula.coeff (fun j => .var j.2)) divisors divisorChart)
    let X := Query.coneIdeal (Ω := AlgebraicClosure K) c ambient
    let Z := Query.coneIdeal (Ω := AlgebraicClosure K) c lawGraph
    let hx : ∀ y, Query.holds c validTest y → (X y).IsRadical :=
      fun y _ => Query.coneIdeal_radical c ambient y
    let hg : ∀ y, Query.holds c validTest y → (Z y).IsRadical :=
      fun y _ => Query.coneIdeal_radical c lawGraph y
    let vx : ∀ y, Query.holds c validTest y → ∀ z, Query.holds c variety (Sum.elim y z) ↔
        z ∈ zeroLocus (AlgebraicClosure K) (X y) := fun y _ => Query.coneQuery_spec c one ambient y
    let vg : ∀ y, Query.holds c validTest y → ∀ z, Query.holds c addition (Sum.elim y z) ↔
        z ∈ zeroLocus (AlgebraicClosure K) (Z y) := fun y _ => Query.coneQuery_spec c one lawGraph y
    let forms := fun i => (ambient i).recode Formula.coeff (fun j => Formula.var j.2)
    let M := Query.markedFamily one A.dim power indices mark origin variety addition
    ∀ (_ : Query.HermannBound (AlgebraicClosure K)),
    ∃ (Y : Set (Fin p → (AlgebraicClosure K))) (base : Y → Fin p → (AlgebraicClosure K))
      (embed : Y → ((Fin r → (AlgebraicClosure K)) ≃ₗ[(AlgebraicClosure K)] (Fin r → (AlgebraicClosure K))) → Fin p → (AlgebraicClosure K)),
      (∀ t, Query.holds c validTest (base t)) ∧
      (∀ t f z, Query.holds c variety (Sum.elim (embed t f) z) ↔
        Query.holds c variety (Sum.elim (base t) (Function.uncurry (Query.inFrame f z)))) ∧
      (∀ t f z, Query.holds c addition (Sum.elim (embed t f) z) ↔
        Query.holds c addition (Sum.elim (base t) (Function.uncurry (Query.inFrame f z)))) ∧
      (∀ t i f, ∃ h, embed t f ∘ slots i = normalizeProjective (f (base t ∘ slots i)) h) ∧
      (∀ t u f g, embed t f = embed u g → t = u) ∧
      (∀ x, Query.holds c validTest x ↔ ∃ t f, embed t f = x) ∧
      (∀ y f z, Query.holds c H₀.orbit (Sum.elim (embed y f) z) → ∃ g, embed y g = z) ∧
    let S₀ := fun y : Y => {z : Fin 1 → Fin r → AlgebraicClosure K |
      Query.holds c variety (Sum.elim (base y) (Function.uncurry z))}
    let G₀ := fun y : Y => {z : Fin 3 → Fin r → AlgebraicClosure K |
      Query.holds c addition (Sum.elim (base y) (Function.uncurry z))}
    let v := fun (y : Y) i => base y ∘ slots i
    ∀ (_ : ∀ (I : Type) [Fintype I] (q : Query ℕ I), ∃ a : Test ℕ I,
      ∀ x : I → AlgebraicClosure K, a.holds c x ↔ Query.holds c q x)
      (_ : ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure K) Ω] [IsAlgClosed Ω],
        ∃ n, ∃ frames : Query ℕ (Fin p ⊕ Fin n),
        ∃ F : FineFrames (Ω := Ω) c H₀.valid H₀.orbit frames,
        ∀ z, ¬ Algebra.IsAlgebraic (AlgebraicClosure K)
            (IntermediateField.adjoin (AlgebraicClosure K) (Set.range (F.point z))) →
            canonicalModel (AlgebraicClosure K)
              (IntermediateField.adjoin (AlgebraicClosure K) (Set.range (F.point z)))),
    let check := H₀.test decideSentence
    ∃ witness : ∃ D, check D = true,
    let u := Nat.find (level_exists A.dim)
    let base := productWeil P identify F u
    let G := ↥(division B.variety.Points (3^u))
    let ρ := levelAction P.variety identify (divisionPair P.points (3^u))
    let γ := realConjugation P.variety identify
    ∀ (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L) (e : ↥(groundOrder A) ≃+* ↥L)
      (Λ : AddSubgroup V) {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      (i : V →+ U) (inj : Function.Injective i)
      (t : ↥(division (U ⧸ Λ.map i) (3^u)) ≃+ ↥(division A.Points (3^u))),
    let ι := productMatrix B P identify e
    ∀ (a : R →+* Module.End ℝ U) (comm : ∀ (z : R) v, i (z • v) = a z (i v))
    (pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ)
    (nat : ∀ (z : L) x, (t.symm (groundLevel (3^u) e z x)).val =
      QuotientAddGroup.map (Λ.map i) (Λ.map i) (a z.val).toAddMonoidHom
        (preserve_real_lattice Λ i a comm pres z) (t.symm x).val)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (b : V →ₗ[ℚ] Dual ℚ V) (nd : Function.Injective b)
    (rosati : ∀ (a : R) x y, b (a • x) y = b x (star a • y))
    (rat : Submodule.span ℚ (L : Set R) = ⊤)
    (values : F.W u ≃+ Additive (rootsOfUnity (3^u) (AlgebraicClosure K)))
    (alt : ∀ x, F.pairing u x x = 0)
    (equiv : ∀ (σ : Field.absoluteGaloisGroup K) x y,
      (values (F.pairing u (divisionGalois P.variety (3^u) σ x)
        (divisionGalois P.variety (3^u) σ y))).toMul.val.val =
        (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ)
          (values (F.pairing u x y)).toMul.val.val)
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
    , ∃ l : F.W u ≃+ ZMod (3^u),
      let H := SymplecticCoordinates P.variety.dim (3^u)
      let ew := fun x y : H => l.symm (standardPair x y)
      let Valid := fun (D : invariantRing γ) (β : H ≃+ G × G) =>
        star D.val = D.val ∧ (∀ x : S, x ≠ 0 → 0 < form (J x) (op D.val x)) ∧
        (op D.val).det = 1 ∧ (∀ x y, base (β x) (ρ D.val (β y)) = ew x y)
      let T := Σ D : invariantRing γ, {β : H ≃+ G × G // Valid D β}
      (∀ t : T, ∀ x y, (values (base (t.2.val x) (ρ t.1.val (t.2.val y)))).toMul.val.val = ζ ^ (standardPair x y).val) ∧
      ∃ D : IntermediateField K (AlgebraicClosure K), FiniteDimensional K D ∧
        D.fixingSubgroup = (divisionRep A (3^u)).ker ∧
        Module.finrank K D ≤ Nat.card (Fin (2*A.dim) → Fin (2*A.dim) → ZMod (3^u)) ∧
        ζ ∈ D ∧ (∀ j, c j ∈ D) ∧
        (∀ σ ∈ D.fixingSubgroup, ∀ x : ↥(division P.variety.Points (3^u)),
          (show Field.absoluteGaloisGroup K from σ) • x.val = x.val) ∧
      ∀ {n₀ : ℕ} {frames : Query ℕ (Fin p ⊕ Fin n₀)}
        (localFrames : FineFrames (Ω := AlgebraicClosure K) c H₀.valid H₀.orbit frames)
        (point : T → localFrames.T)
        (_ : ∀ t j, localFrames.point (point t) j ∈ D),
      ∃ classify : T → Y, (∀ t x, localFrames.classify x (point t) →
        ∃ f, embed (classify t) f = x) ∧
      ∀
    {proj : Scheme.{0}} (π : proj ⟶ (geometricSpec K).left)
    (imm : T → ((Q473.DepthBridge.GeometricDescent.cover P.variety.obj).left ⟶ proj)) (closed : ∀ (t : T), IsClosedImmersion (imm t))
    (ha : ∀ (t : T), imm t ≫ π = (scalar P.variety.obj).left)
    (image : Y → Set ((geometricSpec K).left ⟶ proj))
    (range_eq : ∀ (t : T), Set.range (Query.geometricMark P.variety (imm t)) = image (classify t))
    (law : Y → ((geometricSpec K).left ⟶ proj) → ((geometricSpec K).left ⟶ proj) →
      ((geometricSpec K).left ⟶ proj) → Prop)
    (src : ∀ (t : T) x y z, law (classify t) (Query.geometricMark P.variety (imm t) x)
      (Query.geometricMark P.variety (imm t) y) (Query.geometricMark P.variety (imm t) z) ↔ x+y=z)
    (hyperplane : (P.variety.Points → ((geometricSpec K).left ⟶ proj)) → P.variety.Points → D₀)
    (pull : ∀ (t : T) (u : (↥(geometricEndRing P.variety))ˣ) x,
       hyperplane (Query.geometricMark P.variety (imm t) ∘ u.val.val) x =
         dual u.val (hyperplane (Query.geometricMark P.variety (imm t)) (u.val.val x)))
    (ba : ∀ (t : T) x, hyperplane (Query.geometricMark P.variety (imm t)) x = (2*(3^u) : ℕ) • μ ((identify (t.1.val)).val x))
    (slot : Y → (Fin P.variety.dim ⊕ Fin P.variety.dim) → ((geometricSpec K).left ⟶ proj))
    (mark : ∀ (t : T) j, Query.geometricMark P.variety (imm t)
        ((divisionPair P.points (3^u)).symm (t.2.val (symplecticMark (3^u) j))).val = slot (classify t) j)
    (basis : Λ ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ))
    (w : Basis (Fin (2*A.dim)) ℝ U)
    (faithful : Function.Injective a)
    (innerAdj : ∀ x v y, inner ℝ (a x v) y = inner ℝ v (a (star x) y))
    (matchBasis : ∀ j, i (basis.symm (Pi.single j 1)).val = w j), markedHomology A (presentationBound one check witness A.dim d) := by
  intro C data H₀ n b w r p indices idx eqX eqG divisors divisorChart chart
  obtain ⟨ι₀,ζ,hζ,hp,hc,result⟩ := point_betti (R:=R) (V:=V) A hm B P analytic factor identify μ injμ dual adjμ F count decideSentence correct heField S
  refine ⟨ι₀,ζ,?_⟩
  intro c one power
  refine ⟨hζ,hp,hc,?_⟩
  intro ambient lawGraph model baseChart mark origin slots variety addition validTest X Z hx hg vx vg forms M ref
  have hone : c 0 = 1 := by simp [c,levelCoefficient]
  obtain ⟨Y,base,embed,hbase,hs₀,hg₀,hmk,forget,hv,orbitLift,out⟩ := result model ref
  refine ⟨Y,base,embed,hbase,hs₀,hg₀,hmk,forget,hv,orbitLift,?_⟩
  intro qe atlas
  obtain ⟨witness,hw⟩ := out qe atlas
  refine ⟨witness,?_⟩
  intro u baseWeil G₁ ρ γ L hs e Λ U _ _ i inj t₀ ι a comm pres nat etr epos b₀ nd rosati rat values
    alt natural S₁ _ _ _ form J pos op agree hol realAdj comparison pair naturality
  letI : NeZero (3^u : ℕ) := ⟨by positivity⟩
  obtain ⟨l₀, χ, commute, powers⟩ := align_roots (N := 3^u) hζ values
  have equiv : ∀ (σ : Field.absoluteGaloisGroup K) x y,
      rootPairing P.variety (F.pairing u) l₀ χ (divisionGalois P.variety (3^u) σ x)
        (divisionGalois P.variety (3^u) σ y) =
        (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ)
          (rootPairing P.variety (F.pairing u) l₀ χ x y) := by
    intro σ x y
    unfold rootPairing
    rw [commute, commute]
    exact natural σ x y
  refine ⟨l₀, ?_⟩
  intro H ew Valid T
  refine ⟨?_, ?_⟩
  · intro t x y
    rw [t.2.property.2.2.2 x y]
    exact powers _
  obtain ⟨D,fin,ker,deg,rep,injRep⟩ := division_field_exact A (3^u) (by positivity) analytic
  letI : NeZero (3^u : ℕ) := ⟨by positivity⟩
  letI : FiniteDimensional K D := fin
  letI : IsGalois (rationalField D) (AlgebraicClosure K) := rationalField_galois D
  have allFixed (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (hs : σ ∈ D.fixingSubgroup) :
      ∀ x : ↥(division P.variety.Points (3^u)),
        (show Field.absoluteGaloisGroup K from σ) • x.val = x.val := by
    rw [ker,divisionRep_ker] at hs
    exact product_fixing P _ _ (product_fixing B _ _ hs)
  have hz : ζ ∈ D := by
    have hu : 0 < u := by
      have h : 48 * A.dim < 3^u := Nat.find_spec (level_exists A.dim)
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,pow_zero] at h
      omega
    obtain ⟨α,standard⟩ := weil_marking P identify F analytic hu l₀ alt
    have hP : 0 < P.variety.dim := by rw [P.dim,B.dim]; omega
    have onto : ∀ ζ : AlgebraicClosure K, ζ^(3^u) = 1 →
        ∃ x y, rootPairing P.variety (F.pairing u) l₀ χ x y = ζ := by
      apply symplectic_weil_onto hP _ (fun x => (divisionPair P.points (3^u)).symm (α x)) χ
      intro x y
      unfold rootPairing
      have e : l₀ (productWeil P identify F u (α x) (α y)) = standardPair x y := by
        rw [standard,l₀.apply_symm_apply]
      change ((χ (l₀ (productWeil P identify F u (α x) (α y)))).toMul.val.val) = _
      rw [e]
      rfl
    exact weil_roots_mem D P.variety (3^u) _ onto equiv
      (fun σ => allFixed _ (restrictLevel_mem D σ)) ζ hζ.pow_eq_one
  refine ⟨D,fin,ker,deg.le.trans (Nat.card_le_card_of_injective rep injRep),hz,?_,allFixed,?_⟩
  · intro j
    have hj : c j = ζ^j := hp j
    rw [hj]
    exact pow_mem hz j
  intro n₀ frames localFrames point defined
  have available (t : T) : ∃ x, localFrames.classify x (point t) := by
    obtain ⟨x,hx⟩ := localFrames.localize (point t)
    obtain ⟨z,hz,eq⟩ := localFrames.sound _ _ hx
    exact ⟨x,localFrames.inj eq ▸ hz⟩
  choose present classified using available
  have fixed (y : T) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (h : ∀ w, (show Field.absoluteGaloisGroup K from σ) •
          ((divisionPair P.points (3^u)).symm (y.2.val w)).val =
          ((divisionPair P.points (3^u)).symm (y.2.val w)).val) (j : Fin n₀) :
      σ (localFrames.point (point y) j) = localFrames.point (point y) j := by
    have hs := (division_marking_iff B P (3^u) y.2.val D ker σ).mpr h
    exact hs ⟨_,defined y j⟩
  obtain ⟨classify,coord,result⟩ := hw L hs e Λ i inj t₀ a comm pres nat etr epos b₀ nd rosati
    rat l₀ χ alt equiv form J pos op agree hol realAdj comparison pair naturality present
    localFrames point classified fixed
  refine ⟨classify,?_,result⟩
  intro t x hx
  obtain ⟨f,hf⟩ := coord t
  apply orbitLift (classify t) f x
  rw [hf]
  exact (localFrames.equiv _ _).mpr ⟨point t,classified t,hx⟩
end Q473Plus.Effect.RankTables
