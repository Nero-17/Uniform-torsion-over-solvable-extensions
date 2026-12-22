import Q473Plus.Effect.UniformRelations
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R Ω : Type} [Field Ω] [Infinite Ω] {n d m : ℕ}
theorem linearRelation_complete (ref : HermannBound Ω) (c : R → Ω) (one : R)
    (hc : c one = 1) (g : Fin m → Formula R (Fin n)) (s : Fin d → Formula R (Fin n))
    (span : let I := Ideal.span (Set.range fun j => (g j).poly c)
            Submodule.span Ω (Set.range fun j => Ideal.Quotient.mkₐ Ω I ((s j).poly c)) = ⊤)
    (q : Formula R (Fin n)) :
    holds c (linearRelation one g s q) (Empty.elim : Empty → Ω) := by
  let I := Ideal.span (Set.range fun j => (g j).poly c)
  let φ := Ideal.Quotient.mkₐ Ω I
  have h : φ (q.poly c) ∈ Submodule.span Ω (Set.range fun j => φ ((s j).poly c)) := by
    rw [show Submodule.span Ω (Set.range fun j => φ ((s j).poly c)) = ⊤ from span]
    trivial
  have lin (y) (hy : y ∈ Submodule.span Ω (Set.range fun j => φ ((s j).poly c))) :
      ∃ u : Fin d → Ω, ∑ j, u j • φ ((s j).poly c) = y := by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨fun j => if j = i then 1 else 0,by simp [ite_smul]⟩
    | zero => exact ⟨fun _ => 0,by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb
      exact ⟨fun j => a j + b j,by simp [add_smul,Finset.sum_add_distrib]⟩
    | smul r _ _ hu =>
      obtain ⟨u,rfl⟩ := hu
      exact ⟨fun j => r * u j,by simp [mul_smul,Finset.smul_sum]⟩
  obtain ⟨u,hu⟩ := lin _ h
  apply (linearRelation_spec ref c one hc g s q).mpr
  refine ⟨u,?_⟩
  have e : φ (q.poly c) = φ (∑ j, u j • (s j).poly c) := by
    rw [map_sum]
    simp only [map_smul]
    exact hu.symm
  exact Ideal.Quotient.eq.mp e

theorem finiteRelations_complete (ref : HermannBound Ω) (c : R → Ω) (one : R)
    (hc : c one = 1) (g : Fin m → Formula R (Fin n)) (s : Fin d → Formula R (Fin n))
    (span : let I := Ideal.span (Set.range fun j => (g j).poly c)
            Submodule.span Ω (Set.range fun j => Ideal.Quotient.mkₐ Ω I ((s j).poly c)) = ⊤) :
    holds c (finiteRelations one g s) (Empty.elim : Empty → Ω) := by
  simp only [finiteRelations,holds,eachQuery_spec]
  exact ⟨linearRelation_complete ref c one hc g s span _,
    fun _ _ => linearRelation_complete ref c one hc g s span _⟩
end Q473Plus.Effect.Atlas.Query

