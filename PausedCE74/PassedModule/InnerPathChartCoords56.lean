import AtlasStrat23PointMap
import AtlasStrat23Unique

namespace Q473Plus.Effect.FiniteProof.Strat22
open CategoryTheory AlgebraicGeometry MvPolynomial Extend19 Payload
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {K B T : Type} [Field K] (E G : List (MvPolynomial (B ⊕ T) K))

theorem innerPathChartCoords56
    (b : Spec (CommRingCat.of K) ⟶ (chartFamily E G.prod).B)
    (hb : (chartFamily E G.prod).valid b) :
    ∃ u : B → K, ∃ v : (chartFamily E G.prod).points b ↪ (T → K),
      ∀ x, satisfies E G (Sum.elim u (v x)) := by
  let R := MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E G.prod
  let base : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (MvPolynomial B K)) := b
  let ψ := (Spec.preimage base).hom
  let u : B → K := fun i => ψ (X i)
  have coeff (k : K) : ψ (C k) = k := by
    have e := hb.1
    change base ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial B K))) = 𝟙 _ at e
    rw [← Spec.map_preimage base,← Spec.map_comp,← Spec.map_id] at e
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective e)) k
  let p : (chartFamily E G.prod).points b → (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) :=
    fun x => x.val
  have square (x : (chartFamily E G.prod).points b) (q : MvPolynomial B K) :
      (Spec.preimage (p x)).hom (chartBaseMap E G.prod q) = ψ q := by
    have e := x.property.1
    change p x ≫ Spec.map (CommRingCat.ofHom (chartBaseMap E G.prod).toRingHom) = base at e
    rw [← Spec.map_preimage (p x),← Spec.map_preimage base,← Spec.map_comp] at e
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective e)) q
  let φ : (chartFamily E G.prod).points b → (R →ₐ[K] K) := fun x =>
    { (Spec.preimage (p x)).hom with
      commutes' := by
        intro k
        have e := (square x (C k)).trans (coeff k)
        change (Spec.preimage (p x)).hom
          (chartBaseMap E G.prod (algebraMap K (MvPolynomial B K) k)) = k at e
        rw [AlgHom.commutes] at e
        exact e }
  let v : (chartFamily E G.prod).points b → T → K := fun x i =>
    φ x (Ideal.Quotient.mkₐ K (chartIdeal E G.prod) (X (some (Sum.inr i))))
  have left (x : (chartFamily E G.prod).points b) (i : B) :
      φ x (Ideal.Quotient.mkₐ K (chartIdeal E G.prod) (X (some (Sum.inl i)))) = u i := by
    have h := square x (X i)
    simp only [chartBaseMap,AlgHom.comp_apply,rename_X] at h
    exact h
  have ev (x : (chartFamily E G.prod).points b) (q : MvPolynomial (B ⊕ T) K) :
      φ x (Ideal.Quotient.mkₐ K (chartIdeal E G.prod) (rename some q)) =
        aeval (Sum.elim u (v x)) q := by
    have eq : (φ x).comp ((Ideal.Quotient.mkₐ K (chartIdeal E G.prod)).comp (rename some)) =
        aeval (Sum.elim u (v x)) := by
      ext i
      change φ x (Ideal.Quotient.mkₐ K (chartIdeal E G.prod)
        (rename some (X i))) = aeval (Sum.elim u (v x)) (X i)
      rw [rename_X,aeval_X]
      cases i with
      | inl i => exact left x i
      | inr i => rfl
    exact DFunLike.congr_fun eq q
  have inj : Function.Injective v := by
    intro x y h
    have same := chartEval_unique E G.prod (Sum.elim u (v x)) (φ x) (φ y)
      (ev x) (by rw [h]; exact ev y)
    have e : p x = p y := by
      rw [← Spec.map_preimage (p x),← Spec.map_preimage (p y)]
      exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom same))
    exact Subtype.ext e
  refine ⟨u,⟨v,inj⟩,?_⟩
  intro x
  have h := (chartPointMap E G u (v x)).mp
    ⟨φ x,chartPointProjection E G.prod (φ x) u (left x),ev x⟩
  change satisfies E G (Sum.elim u (v x))
  simpa only [satisfies,aeval_eq_eval] using h

#print axioms innerPathChartCoords56
end Q473Plus.Effect.FiniteProof.Strat22
