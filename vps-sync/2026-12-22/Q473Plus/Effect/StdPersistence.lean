import Q473Plus.Effect.StdHilbertReference
import Q473Plus.Effect.StdRelationDim
import Q473Plus.Effect.SchemeBetti
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas.Query MvPolynomial Module
variable {Ω : Type} [Field Ω]

theorem persistenceInput_of_reference (ref : HilbertReference Ω)
    (r d : ℕ) (P : Polynomial ℚ) (H : ℕ → ℕ) (realized : RealizableHilbert Ω r P)
    (length : ∀ l, GotzmannExpansion P l → d = l.length)
    (eval : ∀ n : ℕ, P.eval (n : ℚ) = (H n : ℚ)) :
    PersistenceInput Ω r d (H d) H := by
  rintro v ⟨D,hv⟩ bound
  let W := Submodule.span Ω (Set.range (macRelation r d v))
  have hom : W ≤ homogeneousSubmodule (Fin 1 × Fin r) Ω d := by
    have mon (a : Fin (chartCount r d)) :
        monomial (macExp r d a) (1:Ω) ∈ homogeneousSubmodule (Fin 1 × Fin r) Ω d :=
      isHomogeneous_monomial _ (chartExpMap r d (chartExpEnum r d a)).property
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.sub_mem _ (mon _) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mon j))
  have dim : (finrank Ω W : ℚ) + P.eval (d : ℚ) = (chartCount r d : ℚ) := by
    rw [eval]
    exact_mod_cast macRelation_dim r d (H d) v D hv
  have prod : (finrank Ω (timesVariables W) : ℚ) + P.eval ((d+1 : ℕ) : ℚ) ≤
      (chartCount r (d+1) : ℚ) := by
    rw [eval]
    rw [macProducts_span] at bound
    exact_mod_cast bound
  obtain ⟨l,hl⟩ := ref.expansion r P realized
  obtain ⟨U,proper,homU,tail,degree,trunc,sat⟩ :=
    ref.persistence r P realized l hl d (length l hl).symm W hom dim prod
  have gen : Ideal.span (Set.range (macRelation r d v)) = Ideal.span (W : Set _) := by
    apply le_antisymm
    · exact Ideal.span_le.mpr fun _ h => Ideal.subset_span (Submodule.subset_span h)
    · apply Ideal.span_le.mpr
      exact (show W ≤ (Ideal.span (Set.range (macRelation r d v))).restrictScalars Ω from
        Submodule.span_le.mpr fun _ h => Ideal.subset_span h)
  refine ⟨U,proper,homU,?_,?_,?_,sat⟩
  · intro n hn
    have e := tail n hn
    rw [eval] at e
    exact_mod_cast e
  · rw [gen,degree]; rfl
  · rw [gen]; exact trunc

theorem persistenceX (m : ℕ) (ref : HilbertReference Ω)
    (h : RealizableHilbert Ω (embeddingRank m) (hilbertPolyX m)) :
    PersistenceInput Ω (embeddingRank m) (gotzmannX m) (hilbertX m (gotzmannX m)) (hilbertX m) :=
  persistenceInput_of_reference ref _ _ _ _ h (gotzmannX_spec m) (hilbertPolyX_eval m)

theorem persistenceG (m : ℕ) (ref : HilbertReference Ω)
    (h : RealizableHilbert Ω (graphWidth m) (hilbertPolyG m)) :
    PersistenceInput Ω (graphWidth m) (gotzmannG m) (hilbertG m (gotzmannG m)) (hilbertG m) :=
  persistenceInput_of_reference ref _ _ _ _ h (gotzmannG_spec m) (hilbertPolyG_eval m)
end Q473Plus.Effect.RankTables.StandardChart

