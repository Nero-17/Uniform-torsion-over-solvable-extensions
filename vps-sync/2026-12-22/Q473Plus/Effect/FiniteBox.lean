import Q473Plus.Effect.BoxCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.BoxChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query Polynomial
variable {R K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem specialize_equation {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra Ω C] (u : A →+* Ω) (v : B →+* C)
    (comm : ∀ a, v (algebraMap A B a) = algebraMap Ω C (u a))
    (x : B) (f : A[X]) :
    aeval (v x) (f.map u) = v (aeval x f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.map_add, map_add, hf, hg]
  | monomial n a => simp [Polynomial.map_monomial, aeval_monomial, comm]

theorem finite_chart (chart : BoxChart R) (c : R → K)
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    (x : Fin chart.n → B)
    (fibres : ∀ z : Fin chart.l → Ω, Q473Plus.Effect.Atlas.Query.holds c chart.base z →
      let I := Ideal.span (Set.range fun j => (chart.g j).poly (familyCoeff c z))
      ∃ (u : A →+* Ω) (v : B →+* (MvPolynomial (Fin chart.n) Ω ⧸ I)),
        (∀ a, v (algebraMap A B a) = algebraMap Ω _ (u a)) ∧
        ∀ i, v (x i) = Ideal.Quotient.mkₐ Ω I (MvPolynomial.X i)) :
    ∃ D, chart.boundedEquations c Ω D := by
  have integral (i : Fin chart.n) : IsIntegral A (x i) := IsIntegral.of_finite A _
  choose f monic root using (fun i => (show ∃ f : A[X], f.Monic ∧ aeval (x i) f = 0 from integral i))
  refine ⟨Finset.univ.sup (fun i => (f i).natDegree), ?_⟩
  intro z hz
  obtain ⟨u,v,comm,coords⟩ := fibres z hz
  intro I i
  refine ⟨(f i).map u, (monic i).map u, (natDegree_map_le).trans
    (Finset.le_sup (f := fun j => (f j).natDegree) (Finset.mem_univ i)), ?_⟩
  rw [← coords i, specialize_equation u v comm, root, map_zero]
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.BoxChart
