import Q473HilbertPrimeChain

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory

/-- Length counts strict inclusions, including the length-zero chain. -/
def hilbert473Lengths (R : Type) [CommRing R] : Set ℕ :=
  {n | ∃ p : Fin (n+1) → Ideal R, (∀ i, (p i).IsPrime) ∧ StrictMono p}

theorem hilbert473_full_length_patch
    {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {X Y : Scheme.{0}} (g : X ⟶ Y) (U : Set X)
    (f : A →ₐ[K] B)
    (finiteA : BddAbove (hilbert473Lengths A))
    (finiteB : BddAbove (hilbert473Lengths B))
    (dim : sSup (hilbert473Lengths A) ≤ sSup (hilbert473Lengths B))
    (ginj : Function.Injective g)
    (source : PrimeSpectrum B → X) (target : PrimeSpectrum A → Y)
    (sinj : Function.Injective source) (op : IsOpenMap target)
    (inside : ∀ t, source t ∈ U)
    (square : ∀ t, g (source t) = target (PrimeSpectrum.comap f.toRingHom t)) :
    ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ g '' U := by
  have nonempty : (hilbert473Lengths B).Nonempty := by
    refine ⟨0, fun _ => ⊥, fun _ => by infer_instance, ?_⟩
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    omega
  let n := sSup (hilbert473Lengths B)
  have attained : n ∈ hilbert473Lengths B := Nat.sSup_mem nonempty finiteB
  obtain ⟨p, prime, chain⟩ := attained
  refine hilbert473_patch_of_prime_chain g U f n ?_ p prime chain ginj source target
    sinj op inside square
  intro c hc sc
  have mem : n + 1 ∈ hilbert473Lengths A := ⟨c, hc, sc⟩
  exact (Nat.not_succ_le_self n) ((le_csSup finiteA mem).trans dim)

end Q473Plus.Effect.Payload

