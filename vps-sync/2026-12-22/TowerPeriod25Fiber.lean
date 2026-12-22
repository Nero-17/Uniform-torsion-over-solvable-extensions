import TowerCad20Transfer

namespace Q473Plus.Cad
open MvPolynomial

variable {k R S : Type} [Field k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

theorem cad_lift_of_fiber_point (x : R →ₐ[k] k)
    (y : (S ⧸ Ideal.map (algebraMap R S) (RingHom.ker x.toRingHom)) →ₐ[k] k) :
    ∃ p : S →ₐ[k] k, ∀ r, p (algebraMap R S r) = x r := by
  let J := Ideal.map (algebraMap R S) (RingHom.ker x.toRingHom)
  let p : S →ₐ[k] k := y.comp (Ideal.Quotient.mkₐ k J)
  refine ⟨p, fun r => ?_⟩
  have h : r - algebraMap k R (x r) ∈ RingHom.ker x.toRingHom := by
    change x (r - algebraMap k R (x r)) = 0
    rw [map_sub, x.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hJ : algebraMap R S (r - algebraMap k R (x r)) ∈ J :=
    Ideal.mem_map_of_mem _ h
  have he : p (algebraMap R S (r - algebraMap k R (x r))) = 0 :=
    (congrArg y (Ideal.Quotient.eq_zero_iff_mem.mpr hJ)).trans (map_zero y)
  rw [map_sub, ← IsScalarTower.algebraMap_apply k R S, map_sub,
    p.commutes, Algebra.algebraMap_self_apply] at he
  exact sub_eq_zero.mp he

theorem cad_transfer_of_fiber_points [NumberField k] [Nontrivial R]
    [IsDomain S] [Module.Finite R S] (lang : cadProjectiveLang) {N : ℕ} {B : Type}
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
    ∃ l, ∀ x, Nonempty ((S ⧸ Ideal.map (algebraMap R S)
      (RingHom.ker (base x).toRingHom)) →ₐ[k] k) → x ∈ Z l := by
  refine cad_transfer_to_closed_set lang I hom b hb n m hn indices ht v hv hs
    z dom eqs (fun x => (base x).toRingHom) Z hz _ ?_
  rintro x ⟨y⟩
  exact cad_lift_of_fiber_point (base x) y

end Q473Plus.Cad
