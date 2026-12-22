import Q473Plus.Effect.SegreGraph
namespace Q473Plus.Effect.Atlas.Query

theorem chart_segre_minors {Ω : Type} [Field Ω] {r n : ℕ}
    (z : Fin 1 × Fin n → Ω) (idx : Fin n ≃ TripleIndex r)
    (minors : let Z := fun i j k : Fin r => z (0, idx.symm (i,j,k))
              ∀ i j k a b c, Z i j k * Z a b c ^ 2 =
                Z i b c * Z a j c * Z a b k) :
    ∃ u v w : Fin r → Ω, z = fun j => segrePoint u v w (idx j.2) := by
  classical
  let Z := fun i j k : Fin r => z (0, idx.symm (i,j,k))
  have factor : ∃ u v w : Fin r → Ω, ∀ i j k, Z i j k = u i * v j * w k := by
    by_cases hz : ∀ i j k, Z i j k = 0
    · exact ⟨0,0,0,fun i j k => by simp [hz]⟩
    push Not at hz
    obtain ⟨a,b,c,h⟩ := hz
    refine ⟨fun i => Z i b c, fun j => Z a j c, fun k => Z a b k / Z a b c ^ 2, ?_⟩
    intro i j k
    rw [← mul_div_assoc]
    exact (eq_div_iff (pow_ne_zero 2 h)).mpr (minors i j k a b c)
  obtain ⟨u,v,w,he⟩ := factor
  refine ⟨u,v,w,?_⟩
  funext p
  obtain ⟨t,j⟩ := p
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  obtain ⟨q,rfl⟩ := idx.symm.surjective j
  obtain ⟨i,j,k⟩ := q
  change z (0, idx.symm (i,j,k)) = segrePoint u v w (idx (idx.symm (i,j,k)))
  rw [idx.apply_symm_apply]
  exact he i j k

end Q473Plus.Effect.Atlas.Query

