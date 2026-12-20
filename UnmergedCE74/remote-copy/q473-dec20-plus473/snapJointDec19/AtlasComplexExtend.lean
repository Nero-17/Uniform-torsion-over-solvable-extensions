import AtlasComplexCertified
import AtlasParamPull

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {I : Type} [Fintype I] {b : ℕ} {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (e : Fin b ≃ I) (E : Fin b → List (Formula ℂ (Fin b)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem complexExtend (K : Type) [Field K] [Algebra K ℂ]
    (ref : SimmonsTowsner ℂ) (r : allPatchRelations π g e E) (i : Fin b)
    (live : ∃ x : Fin b → ℂ, ∀ p ∈ E i, chartExpression x p = 0) :
    ∃ c : ℕ, ∃ z : Fin c → ℂ, ∃ T : Fin b → List (Formula K (Fin b ⊕ Fin c)),
      (∀ j, (T j).map (specializeGraphParameter z) = E j) ∧
      ∀ (d : ℕ) (f : Fin c → Fin d) (v : Fin d → ℂ), v ∘ f = z →
      let U := fun j => (T j).map (fun p => p.relabel (Sum.map id f))
      ∃ (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin d))
        (B : ∀ j, Fin (U j).length → Fin (U j).length → Fin (U j).length →
          Formula K (Fin b ⊕ Fin d))
        (D : ∀ j, Fin b → Fin (U j).length → Formula K (Fin b ⊕ Fin d)),
        holds id (liveJacobianParam U G B D) v ∧ holds id (projectiveParam U i) v := by
  have sm (j : Fin b) : Algebra.Smooth ℂ (MvPolynomial (Fin b) ℂ ⧸ equationIdeal (E j)) := by
    by_cases h : ∃ x : Fin b → ℂ, ∀ p ∈ E j, chartExpression x p = 0
    · exact (complexPatchData π g e E r j h).1
    · exact emptySmooth (E j) h
  choose G B C hq hx using fun j => jacWitness (E j) (sm j)
  obtain ⟨c,z,a,he,hg,hb,hc⟩ := encodeJacShared K E G B C
  have eq (j : Fin b) : ((E j).map a).map (specializeGraphParameter z) = E j := by
    rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      simp only [List.getElem_map, Function.comp_apply]
      exact he j ⟨k,hk'⟩
  refine ⟨c,z,fun j => (E j).map a,eq,?_⟩
  intro d f v hv
  let w := fun p => (a p).relabel (Sum.map id f)
  have val (p : Formula ℂ (Fin b)) :
      specializeGraphParameter v (w p) = specializeGraphParameter z (a p) := by
    unfold w; rw [specializeGraphParameter_relabel, hv]
  choose B' C' ok using fun j => encodeJacChart (E j) (G j) (B j) (C j) v w
    (fun u => (val _).trans (he j u)) (fun k => (val _).trans (hg j k))
    (fun k u t => (val _).trans (hb j k u t)) (fun k u => (val _).trans (hc j k u))
    (hq j) (hx j)
  have eq' (j : Fin b) : ((E j).map w).map (specializeGraphParameter v) = E j := by
    have h := eq j; rw [List.map_map] at h ⊢; rw [show specializeGraphParameter v ∘ w = specializeGraphParameter z ∘ a from funext val]; exact h
  intro U
  have hU : U = fun j => (E j).map w := by
    funext j
    unfold U
    rw [List.map_map]
    rfl
  rw [hU]
  refine ⟨fun j => w ∘ G j,B',C',?_,projectiveParam_start ref _ i v ?_ ?_ ?_ ?_⟩
  · rw [liveJacobianParam, overlapConj_base]
    intro j
    rw [holds]
    exact fun _ => ok j
  · change ∃ x : Fin b → ℂ, ∀ p ∈ ((E i).map w).map (specializeGraphParameter v), chartExpression x p = 0
    rw [eq']; exact live
  · simp only [eq']
    exact projective_overlap_check ℂ π g e E r
  · simp only [eq']
    exact pair_meeting_forward π g e E r
  · intro j
    change (∃ x : Fin b → ℂ, ∀ p ∈ ((E j).map w).map (specializeGraphParameter v), chartExpression x p = 0) →
      (chartIdealOver ℂ (((E j).map w).map (specializeGraphParameter v))).IsPrime
    rw [eq']
    exact fun h => (complexPatchData π g e E r j h).2

#print axioms complexExtend
end Q473Plus.Effect.Atlas.Query
