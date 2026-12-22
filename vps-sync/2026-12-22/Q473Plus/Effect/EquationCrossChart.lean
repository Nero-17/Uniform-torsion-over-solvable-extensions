import Q473Plus.Effect.CrossChart
import Q473Plus.Effect.ChartQuotient
namespace Q473Plus.Effect.Payload
open Module Atlas KaehlerDifferential LineProjector
variable {K F R : Type} [Field K] [Field F] [Algebra K F] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    [Encodable K] [DecidableEq R] [Algebra.Smooth K R] {n m : ℕ}

def equationCrossChart (F : Type) [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] [IsFractionRing R F] (m : ℕ)
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs)
    (i : surviving (minorProjector (jacobianSearch x full eqs rel).val (subsetRows n m))) :
    CrossChart K F m := by
  let A := jacobianSearch x full eqs rel
  refine ⟨n,algebraMap R F ∘ x,A.val.map (algebraMap R F),subsetRows n m i,?_,?_⟩
  · have nz : minorProjector A.val (subsetRows n m) i i ≠ 0 := (Finset.mem_filter.mp i.property).2
    have h := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr nz
    simp only [minorProjector,Matrix.of_apply,RingHom.map_det] at h
    rw [← Matrix.det_transpose]
    exact h
  · obtain ⟨t,_,ht⟩ := A.property.2
    obtain ⟨s,hs⟩ := fraction_differential_map F t
    exact ⟨s,fun i j => (hs (x j) i).trans (congrArg (algebraMap R F) (ht i j))⟩

variable [DecidableEq F]

def automaticChange (A B : CrossChart K F m) (x : Fin A.n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤) : F := by
  let a := fun j => chartQuotient x full (B.samples j)
  exact A.change (fun j => (a j).val.1) (fun j => (a j).val.2)

omit [DecidableEq R] [Algebra.Smooth K R] in
theorem automaticChange_correct [FiniteDimensional F (KaehlerDifferential K F)]
    (dim : finrank F (KaehlerDifferential K F) = m)
    (A B : CrossChart K F m) (x : Fin A.n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (hx : A.x = algebraMap R F ∘ x) :
    automaticChange A B x full = (A.basis dim).det (B.basis dim) := by
  refine A.change_correct B dim _ _ ?_
  intro i
  rw [hx]
  exact (chartQuotient x full (B.samples i)).property.2

omit [DecidableEq R] [Algebra.Smooth K R] in
theorem automaticChange_cocycle [FiniteDimensional F (KaehlerDifferential K F)]
    {S : Type} [CommRing S] [IsDomain S] [Algebra K S] [Algebra S F]
    [IsScalarTower K S F] [IsFractionRing S F]
    (dim : finrank F (KaehlerDifferential K F) = m)
    (A B C : CrossChart K F m) (x : Fin A.n → R) (y : Fin B.n → S)
    (full : Algebra.adjoin K (Set.range x) = ⊤) (gen : Algebra.adjoin K (Set.range y) = ⊤)
    (hx : A.x = algebraMap R F ∘ x) (hy : B.x = algebraMap S F ∘ y) :
    automaticChange A B x full * automaticChange B C y gen = automaticChange A C x full ∧
    automaticChange A B x full * automaticChange B A y gen = 1 := by
  rw [automaticChange_correct dim A B x full hx,automaticChange_correct dim B C y gen hy,
    automaticChange_correct dim A C x full hx,automaticChange_correct dim B A y gen hy]
  exact ⟨(A.basis dim).det_mul_det _ _,by rw [Basis.det_mul_det,Basis.det_self]⟩
end Q473Plus.Effect.Payload
