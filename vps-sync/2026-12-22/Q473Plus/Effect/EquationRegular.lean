import Q473Plus.Effect.RegularCrossChart
import Q473Plus.Effect.EtaleCoordinates
namespace Q473Plus.Effect.Payload
open Module Atlas KaehlerDifferential LineProjector
variable {K F R : Type} [Field K] [Field F] [Algebra K F] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    [Encodable K] [DecidableEq R] [Algebra.Smooth K R] {n m : ℕ}

omit [IsDomain R] in
theorem equation_regular (F : Type) [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] [IsFractionRing R F] (m : ℕ)
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs)
    (i : surviving (minorProjector (jacobianSearch x full eqs rel).val (subsetRows n m)))
    (S : Type) [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra S F] [IsScalarTower R S F] [Algebra.FormallyEtale R S]
    (unit : IsUnit (algebraMap R S
      (minorProjector (jacobianSearch x full eqs rel).val (subsetRows n m) i i))) :
    (equationCrossChart F m x full eqs rel i).regularFrame S := by
  let A := jacobianSearch x full eqs rel
  let σ := subsetRows n m i
  obtain ⟨t,_,ht⟩ := A.property.2
  obtain ⟨s,hs⟩ := etale_coordinates_extend S t
  let u := LinearMap.pi fun j => (LinearMap.proj (σ j)).comp s
  refine ⟨fun j => algebraMap R S (x (σ j)),u,?_,?_⟩
  · intro j
    exact IsScalarTower.algebraMap_apply R S F _
  · let B := Matrix.of fun a b => A.val (σ b) (σ a)
    change IsUnit (algebraMap R S B.det) at unit
    rw [RingHom.map_det] at unit
    have e : (Matrix.of fun a b => u (D K S (algebraMap R S (x (σ b)))) a) =
        ((algebraMap R S).mapMatrix B).transpose := by
      ext a b
      change s (D K S (algebraMap R S (x (σ b)))) (σ a) = algebraMap R S (A.val (σ a) (σ b))
      rw [hs,ht]
    rw [e,Matrix.det_transpose]
    exact unit

omit [IsDomain R] [DecidableEq R] [Algebra.Smooth K R] in
def overlapExpression [DecidableEq F] [FiniteDimensional F (KaehlerDifferential K F)]
    (dim : finrank F (KaehlerDifferential K F) = m)
    (A B : CrossChart K F m) (x : Fin A.n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (hx : A.x = algebraMap R F ∘ x)
    {S : Type} [CommRing S] [Algebra K S] [Algebra S F] [IsScalarTower K S F]
    [IsFractionRing S F] (z : Fin n → S) (gen : Algebra.adjoin K (Set.range z) = ⊤)
    (ha : A.regularFrame S) (hb : B.regularFrame S) :
    {p : Formula K (Fin n) // algebraMap S F (chartExpression z p) =
      (A.basis dim).det (B.basis dim)} := by
  let y := automaticChange A B x full
  let decode := fun k => (Encodable.decode (α := Formula K (Fin n)) k).getD (.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by simp [decode]⟩
  let test := fun (p : Formula K (Fin n)) => decide (algebraMap S F (chartExpression z p) = y)
  have eq : y = (A.basis dim).det (B.basis dim) := automaticChange_correct dim A B x full hx
  have hit : ∃ p, test p = true := by
    obtain ⟨r,hr⟩ := CrossChart.regular_det S dim ha hb
    obtain ⟨k,hk⟩ := chartEnum_onto z gen r
    exact ⟨decode k,decide_eq_true ((congrArg (algebraMap S F) hk).trans (hr.trans eq.symm))⟩
  let p := certificate decode onto test hit
  exact ⟨p.val,(of_decide_eq_true p.property).trans eq⟩
end Q473Plus.Effect.Payload
