import Q473Plus.Cad.ChartLift
open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set
namespace Q473Plus.Cad
variable {k L : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] {n m : ℕ}
    {R S X G : Type} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [Group G]

theorem same_image_chart_point25 {P : Type} [Group P] (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k) [IsGalois K k]
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d)
    (ξ : Fin n → L) (w : Fin m → L) (hw : ∀ i, ∃ a b : MvPolynomial (Fin n) k,
      aeval ξ b ≠ 0 ∧ w i = aeval ξ a / aeval ξ b)
    (W : IntermediateField k L) (gen : W = IntermediateField.adjoin k (Set.range w))
    (hne : W ≠ ⊥) (hg : GeneralType k W)
    (q : MvPolynomial (Fin n) k →+* S) (surj : Function.Surjective q)
    (ker : RingHom.ker q = RingHom.ker (aeval (R := k) ξ))
    (base : X → R →+* k) (χ : X → P →* G) (ρ : X → (k ≃ₐ[K] k) →* G)
    (same : ∀ x, (χ x).range = (ρ x).range) (T : Subgroup G)
    (fiber : ∀ x, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (_ : MulAction G (B →ₐ[K] k)) (y : B →ₐ[K] k)
      (v : S →+* k) (c : Fin n → B),
      (∀ g : G, g ∈ T ↔ g • y = y) ∧
      (∀ ω : k ≃ₐ[K] k, ∀ b, ω (y b) = (ρ x ω • y) b) ∧
      (∀ r, v (algebraMap R S r) = base x r) ∧
      (∀ i, v (q (MvPolynomial.X i)) = y (c i)) ∧ (∀ a, v (q (C a)) = a)) :
    ∃ (a : ℕ) (Y : Set (Fin n → k)) (ev : (Fin n → k) → S →+* k),
      n ≤ a ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ a ∧
      CutOutInWeight a Y ∧ (∃ e, Dominates e Y) ∧
      (∀ y ∈ Y, ∀ P, ev y (q P) = eval y P) ∧
      ∀ x, (χ x).range ≤ T → ∃ y ∈ points (K : Set k) Y,
        ∀ r, ev y (algebraMap R S r) = base x r := by
  apply chart_lift t K d hk ξ w hw W gen hne hg q surj ker base (fun x => (χ x).range) T
  intro x
  obtain ⟨B,cr,alg,act,y,v,c,stab,action,pull,coords,const⟩ := fiber x
  exact ⟨B,cr,alg,act,y,ρ x,v,c,(same x).symm.le,stab,action,pull,coords,const⟩

end Q473Plus.Cad
