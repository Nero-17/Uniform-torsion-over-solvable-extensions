import CommonRealize
namespace Q473Plus.Effect.Atlas.Query
open Payload
variable {K A R : Type} [Field K] [Algebra K ℂ]
  [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] {c m n : ℕ}

theorem coversPatch.ofComplexLift (model : Query K (Fin c)) (z : Fin c → ℂ)
    (E : List (Formula K (Fin n ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c))
    (F : List (Formula K (Fin m ⊕ Fin c))) (G : Fin n → Formula K (Fin m ⊕ Fin c))
    (hmodel : holds id model z) (σ : A →ₐ[ℂ] R)
    (coord : Fin n → A) (full : Algebra.adjoin ℂ (Set.range coord) = ⊤)
    (rel : relations coord (E.map (specializeGraphParameter z)))
    (r : Fin m → R) (span : Algebra.adjoin ℂ (Set.range r) = ⊤)
    (src : relations r (F.map (specializeGraphParameter z)))
    (compat : ∀ i, σ (coord i) = chartExpression r (specializeGraphParameter z (G i)))
    (live : ∃ y : A →ₐ[ℂ] ℂ, y (chartExpression coord (specializeGraphParameter z w)) ≠ 0)
    (lift : ∀ y : A →ₐ[ℂ] ℂ, y (chartExpression coord (specializeGraphParameter z w)) ≠ 0 →
      ∃ x : R →ₐ[ℂ] ℂ, x.comp σ = y) :
    coversPatch model (basicPatch E w) (vanishes F) (graphEqs G) z := by
  have hz : algebraMap ℂ ℂ ∘ z = z := by funext i; simp
  refine ⟨hmodel, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := live
    have h := basicPatch_spec z (fun i => y (coord i)) E w
    rw [hz] at h
    refine ⟨_, h.mpr ⟨(algebra_assignment coord full _ rel _).mpr ⟨y, fun _ => rfl⟩, ?_⟩⟩
    rwa [← ring_expression_map y coord]
  · intro t ht
    have h := basicPatch_spec z t E w
    rw [hz] at h
    obtain ⟨eqs, nz⟩ := h.mp ht
    obtain ⟨y, hy⟩ := (algebra_assignment coord full _ rel t).mp eqs
    rw [← show (fun i => y (coord i)) = t from funext hy, ← ring_expression_map y coord] at nz
    obtain ⟨x, hx⟩ := lift y nz
    have hs := vanishes_spec z (fun i => x (r i)) F
    have hg := graphEqs_spec z (fun i => x (r i)) t G
    rw [hz] at hs hg
    refine ⟨_, hs.mpr ((algebra_assignment r span _ src _).mpr ⟨x, fun _ => rfl⟩), hg.mpr ?_⟩
    intro i
    rw [← ring_expression_map x r, ← compat i]
    exact (DFunLike.congr_fun hx (coord i)).trans (hy i)
#print axioms coversPatch.ofComplexLift
end Q473Plus.Effect.Atlas.Query
