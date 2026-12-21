import Level06


namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart Polynomial

set_option backward.isDefEq.respectTransparency false in
theorem hilbertGraphCoveredLevel12 (V : Type) [AddCommGroup V]
    {A S D T : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S)
    {L : Type} [Field L] (r : T ⟶ S) (b : Spec (.of L) ⟶ T)
    (coords : V ≃ HilbertFibre h (b ≫ r))
    (zero : coords 0 = unitPoint z hz (b ≫ r))
    (add : ∀ x y, coords (x + y) = HilbertGroup.sum a ha (coords x) (coords y))
    (e : HilbertFibre h (b ≫ r) ≃ HilbertFibre d (b ≫ r))
    (φ : A ⟶ D) (hφ : φ ≫ d = h) (m cutoff : ℕ)
    (hyperplane : ∀ x : HilbertFibre h (b ≫ r),
      (e (multiple a ha z hz x (2*level m))).val = x.val ≫ φ)
    (P : Polynomial ℤ)
    (torsion : ∀ s : ℤ, 0 < s →
      (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*(4*m)))
    (nonneg : ∀ t : ℕ, cutoff < t → 0 ≤ P.eval (t : ℤ))
    (rr : ∀ t : ℕ, cutoff < t →
      let f := fun x : V => t • coords.symm (e.symm
        ⟨(coords x).val ≫ φ, by rw [Category.assoc, hφ, (coords x).property]⟩)
      (P.eval (t : ℤ))^2 = (Nat.card {p : V × V //
        hilbertSegreDual (f p.1, f p.2, f (p.1 + p.2)) = 0} : ℤ))
    {B : Scheme.{0}} (δ : B ⟶ pullback h (b ≫ r)) [IsClosedImmersion δ]
    (U : Fin ((2 * level m) ^ (4 * m)) → (pullback h (b ≫ r)).affineOpens)
    (cover : ∀ x : ↥(pullback h (b ≫ r) : Scheme.{0}), ∃ j, x ∈ (U j).1)
    {R : Fin ((2 * level m) ^ (4 * m)) → Type*} [∀ j, CommRing (R j)]
    (q : ∀ j, R j →+* Γ(pullback h (b ≫ r), (U j).1)) (surj : ∀ j, Function.Surjective (q j))
    (K : ∀ j, Ideal (R j)) (s : ∀ j, R j)
    (image : ∀ j, δ.ker.ideal (U j) = Ideal.map (q j) (K j))
    (colon : ∀ j, {z : R j | s j * z ∈ RingHom.ker (q j)} =
      (RingHom.ker (q j) : Set (R j)))
    (power : ∀ j, K j ^ (2 * level m) ⊔ RingHom.ker (q j) =
      Ideal.span {s j} ⊔ RingHom.ker (q j)) :
    P = C ((3 : ℤ)^(4*m)) * (C (2*(level m : ℤ)) * X)^(8*m) ∧
    ∀ (x : ↥(pullback h (b ≫ r) : Scheme.{0})) (V : (pullback h (b ≫ r)).affineOpens) (hv : x ∈ V.1),
    ∃ a : (pullback h (b ≫ r)).presheaf.stalk x,
      Ideal.map ((pullback h (b ≫ r)).presheaf.germ V.1 x hv).hom (δ.ker.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : (pullback h (b ≫ r)).presheaf.stalk x => a * t) := by
  exact hilbertGraphCoveredLevel06 V h d a ha z hz (b ≫ r) coords zero add e φ hφ
    m cutoff hyperplane P torsion nonneg rr δ U cover q surj K s image colon power

end Q473Plus.Effect.Payload
