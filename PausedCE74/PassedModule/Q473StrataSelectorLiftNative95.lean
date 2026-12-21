import Q473StrataRegularRootNative94
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
noncomputable def selectorFibreEmbeddingNative95
    {O L : Type*} (select : O → L) (D : L → Type*)
    (lift : ∀ y, D (select y)) (back : ∀ t, D t → O)
    (sect : ∀ y, back (select y) (lift y) = y) (t : L) :
    {y : O // select y = t} ↪ D t := by
  let g : {y : O // select y = t} → D t :=
    fun y => y.property ▸ lift y.val
  have hback : ∀ y : {y : O // select y = t}, back t (g y) = y.val := by
    rintro ⟨y, hy⟩
    subst t
    exact sect y
  refine ⟨g, ?_⟩
  intro y z h
  apply Subtype.ext
  exact (hback y).symm.trans ((congrArg (back t) h).trans (hback z))

theorem rationalSelectorLiftBoundNative95
    {O L : Type*} [Field L]
    (p : Polynomial L) (hp : p ≠ 0)
    (select : O → L) (root : ∀ y, p.IsRoot (select y))
    (D : L → Type*) (lift : ∀ y, D (select y))
    (back : ∀ t, D t → O)
    (sect : ∀ y, back (select y) (lift y) = y)
    (n : ℕ)
    (fib : ∀ t, p.IsRoot t → Finite (D t) ∧ Nat.card (D t) ≤ n) :
    Finite O ∧ Nat.card O ≤ p.natDegree * n := by
  apply rationalSelectorBoundNative94 p hp select root n
  intro t ht
  obtain ⟨hfinite, hcard⟩ := fib t ht
  letI : Finite (D t) := hfinite
  let e := selectorFibreEmbeddingNative95 select D lift back sect t
  exact ⟨Finite.of_injective e e.injective,
    (Nat.card_le_card_of_injective e e.injective).trans hcard⟩

theorem regularSelectorLiftBoundNative95
    {O R A L : Type*} [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L)
    (x : O → A →+* L) (compat : ∀ y, (x y).comp j = f)
    (p : Polynomial R) (hp : p.Monic)
    (z : A) (hz : p.eval₂ j z = 0)
    (D : L → Type*) (lift : ∀ y, D (x y z))
    (back : ∀ t, D t → O)
    (sect : ∀ y, back (x y z) (lift y) = y)
    (n : ℕ)
    (fib : ∀ t, (p.map f).IsRoot t →
      Finite (D t) ∧ Nat.card (D t) ≤ n) :
    Finite O ∧ Nat.card O ≤ p.natDegree * n := by
  have root : ∀ y, (p.map f).IsRoot (x y z) :=
    fun y => regularRootNative94 j f (x y) (compat y) p z hz
  have h := rationalSelectorLiftBoundNative95
    (p.map f) (hp.map f).ne_zero (fun y => x y z)
    root D lift back sect n fib
  exact ⟨h.1, h.2.trans (Nat.mul_le_mul_right n Polynomial.natDegree_map_le)⟩
#print axioms regularSelectorLiftBoundNative95
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
