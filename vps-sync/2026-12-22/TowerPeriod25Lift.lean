import TowerCad20Transfer

namespace Q473Plus.Cad
open MvPolynomial

theorem cad_transfer_of_sections {k : Type} [Field k] [NumberField k]
    (lang : cadProjectiveLang) {N : ℕ}
    {R S B : Type} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [Algebra k R] [Algebra k S]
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
    (hz : ∀ r : R, r ≠ 0 → ∃ l, ∀ x, base x r = 0 → x ∈ Z l) :
    ∃ l, ∀ x, (∃ σ : S →ₐ[k] R,
      ∀ r, base x (σ (algebraMap R S r)) = base x r) → x ∈ Z l := by
  refine cad_transfer_to_closed_set lang I hom b hb n m hn indices ht v hv hs
    z dom eqs (fun x => (base x).toRingHom) Z hz _ ?_
  rintro x ⟨σ, hσ⟩
  exact ⟨(base x).comp σ, hσ⟩

end Q473Plus.Cad
