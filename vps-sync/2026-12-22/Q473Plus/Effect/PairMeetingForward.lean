import Q473Plus.Effect.AffineRelations
import Q473Plus.Effect.LiveIndices
import Q473Plus.Effect.PairMeetingQuery
import Mathlib.RingTheory.Nullstellensatz
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas MvPolynomial

theorem pair_meeting_forward {K Ω I : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    {n : ℕ} (e : Fin n ≃ I) (E : Fin n → List (Formula K (Fin n)))
    (rel : allPatchRelations π g e E) :
    Atlas.Query.holds (algebraMap K Ω) (Atlas.Query.pairMeetingQuery 1 E)
      (Empty.elim : Empty → Ω) := by
  have eval_eq (x : Fin n → Ω) (p : Formula K (Fin n)) :
      MvPolynomial.eval x (p.poly (algebraMap K Ω)) = aeval x (p.poly id) := by
    induction p <;> simp_all only [Formula.poly, id_eq, eval_C, aeval_C, eval_X, aeval_X,
      map_add, map_sub, map_mul]
  have liveOf (i : Fin n) (hi : ∃ x : Fin n → Ω, ∀ u,
      MvPolynomial.eval x (((E i).get u).poly (algebraMap K Ω)) = 0) :
      Nonempty (g ⁻¹ᵁ coordOpen (e i)) := by
    obtain ⟨x,hx⟩ := hi
    have sub : equationIdeal (E i) ≤ RingHom.ker (aeval (R := K) x).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨p,hp,rfl⟩
      obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hp
      exact RingHom.mem_ker.mpr ((eval_eq x _).symm.trans (hx u))
    let _ := (baseRing π (g ⁻¹ᵁ coordOpen (e i))).toAlgebra
    apply (section_nonempty _).mp
    apply nontrivial_of_ne (1 : Γ(X,g ⁻¹ᵁ coordOpen (e i))) 0
    intro h
    have one : (1 : MvPolynomial (Fin n) K) ∈ equationIdeal (E i) := by
      unfold equationIdeal
      rw [← show RingHom.ker _ = _ from rel i]
      exact RingHom.mem_ker.mpr ((map_one _).trans h)
    exact one_ne_zero ((map_one _).symm.trans (RingHom.mem_ker.mp (sub one)))
  rw [Atlas.Query.pairMeetingQuery_spec _ _ (map_one _) E]
  intro i j hi hj
  let u : live g := ⟨e i,liveOf i hi⟩
  let v : live g := ⟨e j,liveOf j hj⟩
  let _ := baseField π
  let _ := (baseRing π (projectiveOpen g u)).toAlgebra
  have r := (affine_relations π g e u (E i)).mpr (rel i)
  let P := equationIdeal (E i)
  have prime : P.IsPrime := by
    change (equationIdeal (E i)).IsPrime
    unfold equationIdeal
    rw [← show RingHom.ker _ = _ from r]
    exact RingHom.ker_isPrime _
  have nh : MvPolynomial.X j ∉ vanishingIdeal K (zeroLocus Ω P) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    intro bad
    have hz : aeval (R := K) (fun q => genericRatios g u (e q)) (MvPolynomial.X j) = 0 := by
      apply RingHom.mem_ker.mp
      erw [show RingHom.ker _ = _ from r]
      exact bad
    rw [aeval_X] at hz
    exact (ratioGeneric_unit g v u).ne_zero hz
  rw [mem_vanishingIdeal_iff] at nh
  push Not at nh
  obtain ⟨x,hx,hj⟩ := nh
  refine ⟨x, fun a => ?_, by simpa using hj⟩
  rw [eval_eq]
  exact hx _ (Ideal.subset_span ⟨_,List.get_mem (E i) a,rfl⟩)

end Q473Plus.Effect.Payload
