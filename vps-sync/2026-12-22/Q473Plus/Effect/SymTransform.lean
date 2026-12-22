import Q473Plus.Effect.FixedSymmetry
import Q473Plus.Effect.PointTransform
import Q473Plus.Effect.GraphTransform

namespace Q473Plus.Effect.Atlas.Query
open RankTables MvPolynomial Matrix
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {m r p : ℕ}

noncomputable def symImage (c : R → k) (g : Fin m → Formula (R ⊕ I) (Fin r))
    (x : I → Ω) (M : (Matrix (Fin r) (Fin r) Ω)ˣ) : Ideal (MvPolynomial (Fin r) Ω) :=
  Ideal.span (Set.range fun i => aeval (fun j => ∑ l, C (M.val j l) * X l)
    ((g i).poly (familyCoeff c x)))

theorem fixedSymmetry_transform [Infinite Ω] (ref : HermannBound Ω) (c : R → k)
    (one : R) (hc : c one = 1) (base : Fin p → I) (origin : Fin r → I)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (x y : I → Ω)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (points : ∀ u : Fin r → Ω,
      holds c variety (Sum.elim (y ∘ base) (fun j => f u j.2)) ↔
      holds c variety (Sum.elim (x ∘ base) (fun j => u j.2)))
    (graphs : ∀ u v w : Fin r → Ω,
      holds c graph (Sum.elim (y ∘ base) (triple (f u) (f v) (f w))) ↔
      holds c graph (Sum.elim (x ∘ base) (triple u v w)))
    (scale : ∀ (u v w : Fin r → Ω) (a : Ω), a ≠ 0 →
      (holds c graph (Sum.elim (y ∘ base) (triple u v (a • w))) ↔
       holds c graph (Sum.elim (y ∘ base) (triple u v w))))
    (mark : ∃ h, y ∘ origin = normalizeProjective (f (x ∘ origin)) h)
    (push : Ideal (MvPolynomial (Fin r) Ω) → Ideal (MvPolynomial (Fin r) Ω))
    (inj : Function.Injective push)
    (equations_map : push (equations (familyCoeff c x) g) = equations (familyCoeff c y) g)
    (images : ∀ M N : (Matrix (Fin r) (Fin r) Ω)ˣ,
      (∀ u, N.val *ᵥ f u = f (M.val *ᵥ u)) →
        push (symImage c g x M) = symImage c g y N) :
    holds c (fixedSymmetry one base origin variety graph g) x ↔
    holds c (fixedSymmetry one base origin variety graph g) y := by
  obtain ⟨hn, hm⟩ := mark
  obtain ⟨a, ha, ea⟩ := normalizeProjective_smul_witness _ hn
  have hgraph (u v : Fin r → Ω) :
      holds c graph (Sum.elim (y ∘ base) (triple (f u) (f v) (y ∘ origin))) ↔
      holds c graph (Sum.elim (x ∘ base) (triple u v (x ∘ origin))) := by
    rw [hm, ea, scale _ _ _ _ ha, graphs]
  rw [fixedSymmetry_spec ref c one hc, fixedSymmetry_spec ref c one hc]
  constructor
  · rintro ⟨M, hM, hI⟩
    obtain ⟨N, e⟩ := frameEquiv.surjective (f.symm.trans ((frameEquiv M).trans f))
    have comm (u : Fin r → Ω) : N.val *ᵥ f u = f (M.val *ᵥ u) := by
      change frameEquiv N (f u) = f (frameEquiv M u)
      rw [e]
      simp
    refine ⟨N, ?_, ?_⟩
    · intro v
      obtain ⟨u, rfl⟩ := f.surjective v
      rintro ⟨hu, hv⟩
      rw [comm, hgraph]
      exact hM u ⟨by simpa using hu, (points u).mp hv⟩
    · change symImage c g y N = _
      rw [← images M N comm, ← equations_map]
      exact congrArg push hI
  · rintro ⟨N, hN, hI⟩
    obtain ⟨M, e⟩ := frameEquiv.surjective (f.trans ((frameEquiv N).trans f.symm))
    have comm (u : Fin r → Ω) : N.val *ᵥ f u = f (M.val *ᵥ u) := by
      change frameEquiv N (f u) = f (frameEquiv M u)
      rw [e]
      simp
    refine ⟨M, ?_, ?_⟩
    · rintro u ⟨hu, hv⟩
      rw [← hgraph, ← comm]
      exact hN (f u) ⟨by simpa using hu, (points u).mpr hv⟩
    · change symImage c g x M = _
      apply inj
      rw [images M N comm, equations_map]
      exact hI

end Q473Plus.Effect.Atlas.Query

