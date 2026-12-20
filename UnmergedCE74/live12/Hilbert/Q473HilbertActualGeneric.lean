import ClassDominant

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_actual_dominant_component {X Y : Scheme.{0}} [IsIntegral Y]
    (g : X ⟶ Y) (onto : Function.Surjective g) :
    ∃ W : irreducibleComponents X,
      g (genericPoints.ofComponent W).val = genericPoint Y := by
  obtain ⟨a, ha⟩ := onto (genericPoint Y)
  let W : irreducibleComponents X :=
    ⟨irreducibleComponent a, irreducibleComponent_mem_irreducibleComponents a⟩
  refine ⟨W, ?_⟩
  have hs := ((genericPoints.isGenericPoint_ofComponent W).specializes
    (show a ∈ W.val from mem_irreducibleComponent)).map g.continuous
  rw [ha] at hs
  have hgen : IsGenericPoint (g (genericPoints.ofComponent W).val) (Set.univ : Set Y) := by
    change closure ({g (genericPoints.ofComponent W).val} : Set Y) = Set.univ
    apply Set.eq_univ_of_forall
    intro y
    exact (hs.trans (genericPoint_specializes y)).mem_closure
  exact hgen.unique (genericPoint_spec Y)

theorem hilbert_integral_actual_generic {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (same : ∀ Z W : irreducibleComponents X,
      g (genericPoints.ofComponent W).val = genericPoint Y →
      g (genericPoints.ofComponent Z).val = genericPoint Y) : IsIntegral X := by
  obtain ⟨W, hw⟩ := hilbert_actual_dominant_component g bij.2
  apply hilbert_integral_of_generic_images g bij
  intro Z
  exact ⟨_, genericPoints.isGenericPoint_ofComponent Z, same Z W hw⟩

end Q473Plus.Effect.Payload
