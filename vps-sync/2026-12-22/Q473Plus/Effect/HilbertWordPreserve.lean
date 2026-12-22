import Q473Plus.Effect.PolarizedWordChange
import Q473Plus.Effect.AmbientReindex
import Q473Plus.Effect.SegreReindexScale
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {r m n p q l s b t w : ℕ}

set_option maxHeartbeats 4000000 in
theorem hilbert_word_preserve (ref : HermannBound Ω)
    (c : R → k) (one : R) (hc : c one = 1) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p) (j : Fin q → Fin p) (idx : Fin w ≃ TripleIndex r)
    (a : Fin l → Formula (R ⊕ Fin q) (Fin 1 × Fin r))
    (g : Fin t → Formula (R ⊕ Fin q) (Fin 1 × Fin w))
    (deg : Fin s → ℕ) (coeff : (Σ i, Fin (deg i) → Fin r) ≃ Fin b)
    (chart : Query R (Fin q))
    (homX : ∀ x : Fin q → Ω, holds c chart x → ∀ i, ∃ n,
      (((a i).recode Formula.coeff (fun z => .var z.2)).poly (familyCoeff c x)).IsHomogeneous n)
    (homG : ∀ x : Fin q → Ω, holds c chart x → ∀ i, ∃ n,
      (((g i).recode Formula.coeff (fun z => .var z.2)).poly (familyCoeff c x)).IsHomogeneous n)
    (red : ∀ x : Fin q → Ω, holds c chart x → ∀ z, (equations (familyCoeff c x)
      (normalizedEquations (.inl one) (fun i => (a i).recode Formula.coeff
        (fun z => .var z.2)) z)).IsRadical) :
    let A := fun i => (a i).recode (Formula.coeff ∘ Sum.map id j) Formula.var
    let G := fun i => (segreFormula idx (g i)).recode (Formula.coeff ∘ Sum.map id j) Formula.var
    let slots := Fin.cons origin mark
    let base := rename j chart
    let Q := polarizedFamily one d power e mark origin (coneQuery one A) (coneQuery one G)
      (fun i => (A i).recode Formula.coeff (fun z => .var z.2))
      (wordDivisor one deg coeff) (freeDivisorChart one)
    ∀ x y : Fin p → Ω, holds c (both base Q) x → holds c base y →
      ∀ f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω),
      coneIdeal c A y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c A x) →
      coneIdeal c G y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c G x) →
      (∀ i, ∃ h, y ∘ slots i = normalizeProjective (f (x ∘ slots i)) h) →
      holds c Q y := by
  intro A G slots base Q x y hx hy f ha hb hm
  have hX := hx.1
  rw [show base = rename j chart from rfl,holds_rename] at hX hy
  have hz : ∃ h, y ∘ origin = normalizeProjective (f (x ∘ origin)) h := hm 0
  have marks : ∀ i, ∃ h, y ∘ mark i = normalizeProjective (f (x ∘ mark i)) h := by
    intro i
    have eq : slots i.succ = mark i := by simp [slots]
    exact Eq.mp (congrArg (fun t => ∃ h, y ∘ t = normalizeProjective (f (x ∘ t)) h) eq) (hm i.succ)
  refine polarized_word_change ref c one hc d power e mark origin A G deg coeff x y f ha hb hz
    (segre_reindex_scale c one idx j g x (homG _ hX)) marks ?_ ?_ hx.2
  · intro i
    rw [(ambient_reindex c one j a x).1 i]
    exact homX _ hX i
  · intro z
    rw [(ambient_reindex c one j a y).2 z]
    exact red _ hy z
end Q473Plus.Effect.Atlas.Query


