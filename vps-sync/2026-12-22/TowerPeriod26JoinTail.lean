import TowerPeriod25Fiber

namespace Q473Plus.Cad
open MvPolynomial Filter

/-- On the transferred model, a sequence avoiding each proper closed
subset eventually cannot lift on a cofinal tail of this same cover. -/
theorem period26_no_lifting_tail
    {k R S : Type} [Field k] [NumberField k] [CommRing R] [Nontrivial R]
    [CommRing S] [IsDomain S] [Algebra k R] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S] [Module.Finite R S]
    (lang : cadProjectiveLang) {N : ℕ} {B : Type}
    (I : Ideal (MvPolynomial (Fin (N+1)) k)) [I.IsPrime]
    (hom : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (b : Fin (N+1)) (hb : X b ∉ I)
    (n m : ℕ) (hn : 0 < n)
    (indices : Fin n → Fin (N+1))
    (ht : IsTranscendenceBasis k (fun j => cadProjectiveCoordinates I b hb (indices j)))
    (v : CadForm k (cadProjectiveField I) n m) (hv : v ≠ 0)
    (hs : cadTwistedLocal (cadProjectiveCoordinates I b hb) v)
    (z : Fin (N+1) → S)
    (dom : ∀ (G : MvPolynomial (Fin (N+1)) k) (e : ℕ), G.IsHomogeneous e →
      (aeval z G = 0 ↔ G ∈ I))
    (eqs : ∀ G ∈ I, aeval z G = 0)
    (base : B → R →ₐ[k] k) (Z : ℕ → Set B)
    (hz : ∀ r : R, r ≠ 0 → ∃ l, ∀ x, base x r = 0 → x ∈ Z l)
    (seq : ℕ → B) (avoid : ∀ l, ∀ᶠ i in atTop, seq i ∉ Z l) :
    ∀ᶠ i in atTop, ¬ Nonempty ((S ⧸ Ideal.map (algebraMap R S)
      (RingHom.ker (base (seq i)).toRingHom)) →ₐ[k] k) := by
  obtain ⟨l, exceptional⟩ := cad_transfer_of_fiber_points lang I hom b hb n m hn
    indices ht v hv hs z dom eqs base Z hz
  exact (avoid l).mono fun i hi point => hi (exceptional (seq i) point)

end Q473Plus.Cad
