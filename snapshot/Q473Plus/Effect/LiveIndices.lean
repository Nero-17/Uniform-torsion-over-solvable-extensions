import Q473Plus.Effect.NonemptyTest
import Q473Plus.Effect.SectionNonempty
import Q473Plus.Effect.AllRatio
import Q473Plus.Effect.ImageRing
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas
variable {K I : Type} [Field K] [Encodable K] [DecidableEq K] {n : ℕ}
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    (e : Fin n ≃ I) (E : Fin n → List (Formula K (Fin n)))

def liveIndices : Finset (Fin n) := Finset.univ.filter fun i => (nonemptyTest (E i)).val = true

def allPatchRelations : Prop := ∀ i : Fin n,
    letI := (baseRing π (g ⁻¹ᵁ coordOpen (e i))).toAlgebra
    relations (fun j => g.app _ (coordRatio (e j) (e i))) (E i)

theorem nonemptyTest_spec {R : Type} [CommRing R] [Algebra K R] (x : Fin n → R)
    (eqs : List (Formula K (Fin n))) (r : relations x eqs) :
    (nonemptyTest eqs).val = true ↔ Nontrivial R := by
  rw [(nonemptyTest eqs).property,equationIdeal,← r,Ne,Ideal.eq_top_iff_one,RingHom.mem_ker,map_one]
  exact ⟨fun h => ⟨1,0,h⟩,fun _ => one_ne_zero⟩

theorem liveIndices_spec (r : allPatchRelations π g e E) (i : Fin n) :
    i ∈ liveIndices E ↔ Nonempty (g ⁻¹ᵁ coordOpen (e i)) := by
  let _ := (baseRing π (g ⁻¹ᵁ coordOpen (e i))).toAlgebra
  simp only [liveIndices,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (nonemptyTest_spec _ _ (r i)).trans (section_nonempty _)

def liveNumbering (r : allPatchRelations π g e E) :
    Fin (liveIndices E).card ≃ live g :=
  ((liveIndices E).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquiv e (fun i => liveIndices_spec π g e E r i))

theorem liveNumbering_value (r : allPatchRelations π g e E) (i : Fin (liveIndices E).card) :
    e.symm (liveNumbering π g e E r i).val = ((liveIndices E).orderIsoOfFin rfl i).val :=
  e.symm_apply_apply _

omit [Encodable K] [DecidableEq K] in
theorem allPatchRelations.liveOnly (r : allPatchRelations π g e E) (i : live g) :
    letI := (baseRing π (projectiveOpen g i)).toAlgebra
    relations (fun j => allRatio g (e j) i) (E (e.symm i.val)) := by
  have h := r (e.symm i.val)
  rw [e.apply_symm_apply] at h
  exact h

end Q473Plus.Effect.Payload
