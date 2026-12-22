import TowerPeriod25Fiber

namespace Q473Plus.Cad

variable {k R S : Type} [Field k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

theorem cad_fiber_point_iff (x : R →ₐ[k] k) :
    Nonempty ((S ⧸ Ideal.map (algebraMap R S) (RingHom.ker x.toRingHom)) →ₐ[k] k) ↔
    ∃ p : S →ₐ[k] k, ∀ r, p (algebraMap R S r) = x r := by
  constructor
  · rintro ⟨y⟩
    exact cad_lift_of_fiber_point x y
  rintro ⟨p, hp⟩
  let J := Ideal.map (algebraMap R S) (RingHom.ker x.toRingHom)
  have hj : J ≤ RingHom.ker p.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change p (algebraMap R S r) = 0
    exact (hp r).trans hr
  exact ⟨Ideal.Quotient.liftₐ J p (fun _ h => hj h)⟩

end Q473Plus.Cad
