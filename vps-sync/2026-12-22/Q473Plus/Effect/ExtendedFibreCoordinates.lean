import Q473Plus.Effect.AffineFibreCoordinates
import Q473Plus.Effect.QuerySpecialization
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Atlas Atlas.Query
variable {K R Ω C : Type} [Field K] [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]

theorem extended_fibre_coordinates (F : GeometricFamily K)
    (b : Spec (CommRingCat.of K) ⟶ F.B)
    (j : Spec (CommRingCat.of R) ⟶ pullback F.π b) [IsOpenImmersion j]
    (base : j ≫ pullback.snd F.π b = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (w : R) (onPatch : ∀ y : F.points b,
       (pullback.lift y.val (𝟙 _) (y.property.1.trans (Category.id_comp b).symm) :
         Spec (CommRingCat.of K) ⟶ pullback F.π b) (IsLocalRing.closedPoint K) ∈ patchOpen j w)
    {n m l : ℕ} (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (c : C → K) (z : Fin l → K) (g : Fin m → Formula (C ⊕ Fin l) (Fin n))
    (zero : ∀ i, aeval x ((g i).poly (familyCoeff c z)) = 0) :
    ∃ e : F.points b ↪ (Fin n → Ω),
      ∀ y i, aeval (e y) ((g i).poly (familyCoeff c (algebraMap K Ω ∘ z))) = 0 := by
  obtain ⟨u,hu⟩ := pullback_fibre_coordinates F b j base w onPatch x full
  let e := fun y => algebraMap K Ω ∘ u y
  have inj : Function.Injective e := fun _ _ h => u.injective
    (funext fun i => (algebraMap K Ω).injective (congrFun h i))
  refine ⟨⟨e,inj⟩,?_⟩
  intro y i
  have ev (p : Formula (C ⊕ Fin l) (Fin n)) :
      aeval (e y) (p.poly (familyCoeff c (algebraMap K Ω ∘ z))) =
        algebraMap K Ω (aeval (u y) (p.poly (familyCoeff c z))) := by
    induction p with
    | coeff a => cases a <;> simp [Formula.poly,familyCoeff]
    | var i => simp [Formula.poly,e]
    | sub a b ha hb => simp only [Formula.poly,map_sub,ha,hb]
    | add a b ha hb => simp only [Formula.poly,map_add,ha,hb]
    | mul a b ha hb => simp only [Formula.poly,map_mul,ha,hb]
  exact (ev (g i)).trans ((congrArg (algebraMap K Ω) (hu y _ (zero i))).trans (map_zero _))
end Q473Plus.Effect.Payload.GeometricFamily
