import Q473Plus.Effect.ChartEval
import Q473Plus.Effect.FieldPoints
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
  (π : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (x : Fin n → R)

theorem rawBase_spec (k : K) (y : X) :
    rawBase π k y = π.stalkMap y
      ((Spec.preimage ((Spec (CommRingCat.of K)).fromSpecStalk (π y))).hom k) := by
  rw [Spec.fromSpecStalk_eq, Spec.preimage_map]
  exact (π.germ_stalkMap_apply ⊤ y trivial ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k)).symm

theorem chart_gen_element (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (full : Algebra.adjoin K (Set.range x) = ⊤) (r : R) :
    ∃ p : MvPolynomial (Fin n) K, ∀ y ∈ j ''ᵁ ⊤,
      MvPolynomial.eval₂Hom (rawBase π) (fun i => affineRawValue j (x i)) p y =
        affineRawValue j r y := by
  rw [Algebra.adjoin_range_eq_range_aeval] at full
  have hr : r ∈ (MvPolynomial.aeval (R := K) x).range := by rw [full];trivial
  obtain ⟨p,rfl⟩ := hr
  refine ⟨p,?_⟩
  rintro _ ⟨a,_,rfl⟩
  change MvPolynomial.eval₂Hom (rawBase π) (fun i => affineRawValue j (x i)) p (j a) =
    affineRawValue j (MvPolynomial.aeval (R := K) x p) (j a)
  apply (ConcreteCategory.bijective_of_isIso (j.stalkMap a)).injective
  rw [affineRawValue_map]
  induction p using MvPolynomial.induction_on with
  | C k =>
    rw [MvPolynomial.eval₂Hom_C,MvPolynomial.aeval_C]
    exact rawBase_map π j base a k
  | add f g hf hg =>
    simp only [map_add,Pi.add_apply,hf,hg]
  | mul_X f i hf =>
    have hx {S : Type} [CommRing S] (c : K →+* S) (z : Fin n → S) :
        MvPolynomial.eval₂Hom c z (MvPolynomial.X i) = z i := MvPolynomial.eval₂_X _ _ _
    simp only [map_mul,Pi.mul_apply,hx,hf,affineRawValue_map,MvPolynomial.aeval_X]

theorem germ_scalarValue {F : Type} [Field F] (y : Spec (CommRingCat.of F) ⟶ X)
    (U : X.Opens) (s : Γ(X,U)) (hy : y (IsLocalRing.closedPoint F) ∈ U)
    (h : ⊤ ≤ y ⁻¹ᵁ U) :
    Scheme.stalkClosedPointTo y (X.presheaf.germ U _ hy s) = scalarValue y s h := by
  exact ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo y U hy) s
end
end Q473Plus.Effect.Payload

