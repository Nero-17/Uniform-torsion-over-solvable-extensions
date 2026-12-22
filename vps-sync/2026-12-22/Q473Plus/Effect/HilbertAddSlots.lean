import Q473Plus.Effect.PolarizedSlots
import Q473Plus.Effect.PointTransform
import Q473Plus.Effect.ConeTransform
namespace Q473Plus.Effect.Atlas.Query
open RankTables MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {q p m r l s : ℕ}

theorem hilbert_add_slots (c : R → k) (chart : Query R (Fin q))
    (idx : Fin q ⊕ (Fin m × Fin r) ≃ Fin p)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (b : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (X : (Fin q → Ω) → Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (G : (Fin q → Ω) → Ideal (MvPolynomial (Fin 3 × Fin r) Ω))
    (ha : ∀ x : Fin p → Ω, coneIdeal c a x = X (x ∘ idx ∘ Sum.inl))
    (hb : ∀ x : Fin p → Ω, coneIdeal c b x = G (x ∘ idx ∘ Sum.inl))
    (sep : ∀ u v, holds c chart u → holds c chart v → X u = X v → G u = G v → u = v)
    (complete : ∀ u, holds c chart u → ∀ f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω),
      ∃ v, holds c chart v ∧ X v = Ideal.map (framePull 1 f).toRingHom (X u) ∧
        G v = Ideal.map (framePull 3 f).toRingHom (G u)) :
    let slots := fun i j => idx (Sum.inr (i,j))
    let base := rename (idx ∘ Sum.inl) chart
    (∀ x y : Fin p → Ω, holds c base x → holds c base y →
      coneIdeal c a x = coneIdeal c a y → coneIdeal c b x = coneIdeal c b y →
      (∀ i, x ∘ slots i = y ∘ slots i) → x = y) ∧
    (∀ x : Fin p → Ω, holds c base x → (∀ i, normalized (x ∘ slots i)) →
      ∀ f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω), ∃ y : Fin p → Ω, holds c base y ∧
        coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x) ∧
        coneIdeal c b y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c b x) ∧
        ∀ i, ∃ h, y ∘ slots i = normalizeProjective (f (x ∘ slots i)) h) := by
  intro slots base
  constructor
  · intro x y hx hy he hg hm
    rw [ha,ha] at he
    rw [hb,hb] at hg
    rw [show base = rename (idx ∘ Sum.inl) chart from rfl,holds_rename] at hx hy
    have eq := sep _ _ hx hy he hg
    funext i
    obtain ⟨j,rfl⟩ := idx.surjective i
    rcases j with j | ⟨t,j⟩
    · exact congrFun eq j
    · exact congrFun (hm t) j
  · intro x hx hn f
    rw [show base = rename (idx ∘ Sum.inl) chart from rfl,holds_rename] at hx
    obtain ⟨v,hv,hX,hG⟩ := complete _ hx f
    have ne (i) : f (x ∘ slots i) ≠ 0 := by
      have h := (hn i).choose
      simpa using h
    let y := Sum.elim v (fun t : Fin m × Fin r =>
      normalizeProjective (f (x ∘ slots t.1)) (ne t.1) t.2) ∘ idx.symm
    have hy : y ∘ idx ∘ Sum.inl = v := by
      funext j
      simp [y]
    refine ⟨y,?_,?_,?_,?_⟩
    · rw [show base = rename (idx ∘ Sum.inl) chart from rfl,holds_rename,hy]
      exact hv
    · rw [ha,ha,hy]
      exact hX
    · rw [hb,hb,hy]
      exact hG
    · intro i
      refine ⟨ne i,?_⟩
      funext j
      simp [y,slots]
end Q473Plus.Effect.Atlas.Query

