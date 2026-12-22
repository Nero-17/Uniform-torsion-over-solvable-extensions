import SearchLeaf
import Q473Plus.Effect.SampleSplit

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry

variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}

def splitQuery (one : R) (q l u : Query R (Fin r ⊕ Fin p)) : Query R Empty :=
  .all p (.all r (rename (Sum.map id Sum.inl) (.imp q (.imp (rowNeg one l) u))))

theorem splitQuery_spec (c : R → k) (one : R) (ho : c one = 1)
    (q l u : Query R (Fin r ⊕ Fin p)) :
    holds c (splitQuery one q l u) (Empty.elim : Empty → Ω) ↔
      ∀ x : Fin p → Ω, ∀ z : Fin r → Ω, holds c q (Sum.elim z x) →
        holds c l (Sum.elim z x) ∨ holds c u (Sum.elim z x) := by
  classical
  rw [splitQuery,holds]
  apply forall_congr'
  intro x
  rw [holds]
  apply forall_congr'
  intro z
  have e : Sum.elim z (Sum.elim x (Empty.elim : Empty → Ω)) ∘
      Sum.map (id : Fin r → Fin r) Sum.inl = Sum.elim z x := by
    funext a
    cases a <;> rfl
  rw [holds_rename,e,holds,holds,rowNeg_spec c one ho]
  exact imp_congr_right fun _ => ⟨fun h => or_iff_not_imp_left.mpr h,
    fun h hn => h.resolve_left hn⟩

theorem splitSample {K α : Type} [Field K] (F : Payload.GeometricFamily K)
    (B₁ B₂ : Set ↥F.B) (T₁ T₂ : Set ↥F.X)
    (occ : α → ℕ → Prop) (a b : α)
    (left : ∀ m, ({F with base := B₁,total := T₁} : Payload.GeometricFamily K).occurs m → occ a m)
    (right : ∀ m, ({F with base := B₂,total := T₂} : Payload.GeometricFamily K).occurs m → occ b m)
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (q l u : Query R (Fin r ⊕ Fin p)) (ok : solve (splitQuery one q l u) = true)
    (chart : ∀ y, F.valid y → ∀ w : F.points y, ∃ (x : Fin p → Ω) (z : Fin r → Ω),
      holds c q (Sum.elim z x) ∧
      (holds c l (Sum.elim z x) → ({F with base := B₁,total := T₁} : Payload.GeometricFamily K).valid y ∧
        w.val (IsLocalRing.closedPoint K) ∈ T₁) ∧
      (holds c u (Sum.elim z x) → ({F with base := B₂,total := T₂} : Payload.GeometricFamily K).valid y ∧
        w.val (IsLocalRing.closedPoint K) ∈ T₂))
    (m : ℕ) (h : F.occurs m) : sampleCheck occ m (.split a b) := by
  have cov := (splitQuery_spec c one ho q l u).mp ((correct _).mp ok)
  obtain ⟨i,j,hi,hj,le⟩ := F.occurs_split B₁ B₂ T₁ T₂ (by
    intro y hy w
    obtain ⟨x,z,hq,hl,hu⟩ := chart y hy w
    exact (cov x z hq).imp hl hu) m h
  exact ⟨i,j,hi.imp_right (left i),hj.imp_right (right j),le⟩

#print axioms splitSample
end Q473Plus.Effect.FiniteProof
