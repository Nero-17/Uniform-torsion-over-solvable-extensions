import MetricCoordinateBasisCount
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
variable {K E Z D k : Type} [Field K] [NumberField K] [Ring E] [StarRing E]
  [AddCommGroup D] [Field k] [NumberField k]
  {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}

theorem metric_projective_basis_count (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D) (dual : E → D → D)
    {N r : ℕ} [NeZero N] (b : Z → E) (marks : Z → ((Fin r → ZMod N) ≃+ ↥(division X.Points N)))
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (F : FineHilbertRepresentation q)
    {I : Type} [Finite I] {d C : ℕ}
    (v : X.Points → I → AlgebraicClosure K)
    (nz : ∀ x, ∃ i, v x i ≠ 0)
    (sep : ∀ x y, (∃ c : AlgebraicClosure K, c ≠ 0 ∧ ∀ i, v x i = c * v y i) → x = y)
    (equiv : ∀ (a : Field.absoluteGaloisGroup K) x, ∃ c : AlgebraicClosure K, c ≠ 0 ∧
      ∀ i, v (a • x) i = c * (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from a) (v x i))
    (e : X.Points → X.Points → AlgebraicClosure K)
    (weil : ∀ (a : Field.absoluteGaloisGroup K) (x y : ↥(division X.Points N)),
      e (a • x.val) (a • y.val) =
        (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from a) (e x.val y.val))
    (x y : ↥(division X.Points N)) (hz : IsPrimitiveRoot (e x.val y.val) N)
    (small : Module.finrank ℚ K ≤ d)
    (source : ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      L.fixingSubgroup = (metricLevelStabilizer X N :
        Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) →
      (∀ t : ↥(division X.Points N), ∀ i j, v t.val i / v t.val j ∈ L) →
      ∀ z : L, IsPrimitiveRoot z N → z.val = e x.val y.val →
      ∃ alg : Algebra k ↥L, letI : Algebra k ↥L := alg
      ∃ (Obj : Type) (iso : Setoid Obj) (obj : Z → Obj),
      Nonempty (Quotient iso ≃ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k ↥L)))) ∧
      ∀ x y, iso.r (obj x) (obj y) →
        ∃ f g : ↥(geometricEndRing X), g*f = 1 ∧ f*g = 1 ∧
          (∀ a ∈ L.fixingSubgroup, ∀ v : X.Points,
            f.val ((show Field.absoluteGaloisGroup K from a) • v) =
              (show Field.absoluteGaloisGroup K from a) • f.val v) ∧
          (∀ v, dual (identify.symm f) (p ((identify (b y)).val (f.val v))) =
            p ((identify (b x)).val v)) ∧
          ∀ i, f.val (marks x (Pi.single i 1)).val = (marks y (Pi.single i 1)).val) 
    (bound : ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
      Module.finrank k M ≤ d*((N^r)^(N^r)) →
      ∀ (V : Type) (_ : V ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
        Finite V ∧ Nat.card V ≤ C) :
    Finite (Quotient (metricMarkedSetoid X identify p dual b (fun z w => (marks z w).val) ros)) ∧
    Nat.card (Quotient (metricMarkedSetoid X identify p dual b (fun z w => (marks z w).val) ros)) ≤ C := by
  by_cases hn : Nonempty Z
  · obtain ⟨z⟩ := hn
    let coord := fun x (ij : I × I) => v x ij.1 / v x ij.2
    have inj : Function.Injective coord := by
      intro a b hab
      obtain ⟨j,hj⟩ := nz a
      have hb : v b j ≠ 0 := by
        intro he
        have hd : v a j / v a j = v b j / v b j := congrFun hab (j,j)
        simp [hj,he] at hd
      apply sep a b
      refine ⟨v a j / v b j, div_ne_zero hj hb, ?_⟩
      intro i
      have hi : v a i / v a j = v b i / v b j := congrFun hab (i,j)
      rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm (v a j)]
      exact (div_eq_div_iff hj hb).mp hi
    refine metric_coordinate_basis_count X identify p dual b marks ros F coord inj ?_
      e weil x y hz (marks z).symm.toEquiv small ?_ bound
    · intro a t ij
      obtain ⟨c,hc,he⟩ := equiv a t
      dsimp only [coord]
      rw [he,he,mul_div_mul_left _ _ hc]
      exact (map_div₀ (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from a)
        (v t ij.1) (v t ij.2)).symm
    · intro L fin eq level
      exact source L fin eq (fun t i j => level t (i,j))
  · let r := metricMarkedSetoid X identify p dual b (fun z w => (marks z w).val) ros
    letI : IsEmpty (Quotient r) := ⟨fun q => Quotient.inductionOn q (fun z => hn ⟨z⟩)⟩
    change Finite (Quotient r) ∧ Nat.card (Quotient r) ≤ C
    exact ⟨inferInstance, by simp⟩
#print axioms metric_projective_basis_count
end Q473Plus.Effect.RankTables
