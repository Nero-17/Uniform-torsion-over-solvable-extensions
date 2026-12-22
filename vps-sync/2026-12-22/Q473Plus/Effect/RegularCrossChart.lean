import Q473Plus.Effect.EquationCrossChart
namespace Q473Plus.Effect.Payload.CrossChart
open Module Atlas KaehlerDifferential
variable {K F : Type} [Field K] [Field F] [Algebra K F] {m : ℕ}
  (S : Type) [CommRing S] [Algebra K S] [Algebra S F] [IsScalarTower K S F]
  [IsFractionRing S F]

def regularFrame (A : CrossChart K F m) : Prop :=
  ∃ (x : Fin m → S) (t : KaehlerDifferential K S →ₗ[S] (Fin m → S)),
    (∀ i, A.samples i = algebraMap S F (x i)) ∧
    IsUnit (Matrix.of fun i j => t (D K S (x j)) i).det

theorem regular_det [FiniteDimensional F (KaehlerDifferential K F)]
    (dim : finrank F (KaehlerDifferential K F) = m)
    {A B : CrossChart K F m} (ha : A.regularFrame S) (hb : B.regularFrame S) :
    ∃ r : S, algebraMap S F r = (A.basis dim).det (B.basis dim) := by
  obtain ⟨x,t,hx,hu⟩ := ha
  obtain ⟨y,_,hy,_⟩ := hb
  obtain ⟨s,hs⟩ := fraction_differential_map F t
  obtain ⟨u,inv⟩ := isUnit_iff_exists_inv'.mp hu
  refine ⟨u * (Matrix.of fun i j => t (D K S (y j)) i).det,?_⟩
  have e (C : CrossChart K F m) (z : Fin m → S)
      (hz : ∀ i, C.samples i = algebraMap S F (z i)) :
      algebraMap S F (Matrix.of fun i j => t (D K S (z j)) i).det =
        (Matrix.of fun i j => s (C.basis dim j) i).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    change algebraMap S F (t (D K S (z j)) i) = s (C.basis dim j) i
    rw [show C.basis dim j = D K F (C.samples j) from (C.basis_exists dim).choose_spec j,hz,hs]
  rw [map_mul,e B y hy,sampled_determinant (A.basis dim) s,← e A x hx,← mul_assoc,
      ← map_mul,inv,map_one,one_mul]
end Q473Plus.Effect.Payload.CrossChart
