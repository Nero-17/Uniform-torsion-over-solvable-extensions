import Q473Plus.Effect.ModuliCount
import Q473Plus.Effect.FineFrames
namespace Q473Plus.Effect.Atlas.FineFrames
open Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p n : ℕ}
  {c : R → k} {valid : Query R (Fin p)} {orbit : Query R (Fin p ⊕ Fin p)}
  {frames : Query R (Fin p ⊕ Fin n)}
  (F : FineFrames (Ω := Ω) c valid orbit frames)

theorem field_representatives (K : IntermediateField k Ω) :
    ∃ present : {z : F.T // ∀ i, F.point z i ∈ K} → Fin p → Ω,
      (∀ y, holds c valid (present y)) ∧
      (∀ y z, holds c orbit (Sum.elim (present y) (present z)) → y = z) ∧
      (∀ y (σ : Ω ≃ₐ[K] Ω), holds c orbit (Sum.elim (σ ∘ present y) (present y))) ∧
      ∀ y, F.classify (present y) y.val := by
  have rep (z : F.T) : ∃ s, F.classify s z := by
    obtain ⟨s,hs⟩ := F.localize z
    obtain ⟨w,hw,eq⟩ := F.sound _ _ hs
    exact ⟨s,F.inj eq ▸ hw⟩
  choose t ht using rep
  refine ⟨fun y => t y.val, fun y => (F.exist _).mpr ⟨_,ht _⟩, ?_, ?_, fun y => ht _⟩
  · intro y z h
    obtain ⟨u,hu,hv⟩ := (F.equiv _ _).mp h
    exact Subtype.ext ((F.unique _ _ _ (ht _) hu).trans (F.unique _ _ _ hv (ht _)))
  · intro y σ
    apply (F.fixed _ _ (ht y.val) (σ.restrictScalars k)).mpr
    intro i
    exact σ.commutes (⟨F.point y.val i,y.property i⟩ : K)

end Q473Plus.Effect.Atlas.FineFrames

namespace Q473Plus.Effect.Atlas
open Query
open UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds

variable {R k : Type} [Encodable R] [Field k] [CharZero k] [IsAlgClosed k] {p m d : ℕ}

theorem count_fine_rational {n : ℕ} {Γ : Type*} [Finite Γ]
    (count : Count) (c : R → k) (one : R) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] [IsGalois K k] (hc : ∀ r, c r ∈ K)
    (check : PresentationCode R p → Bool) (witness : ∃ c, check c = true)
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (degree : Module.finrank ℚ K ≤ e * Nat.card Γ)
    (valid : Query R (Fin p)) (orbit : Query R (Fin p ⊕ Fin p))
    (frames : Query R (Fin p ⊕ Fin n))
    (F : FineFrames (Ω := k) c valid orbit frames)
    (qe : ∀ A, check A = true ↔ acceptable c (fun x : Fin p → k => Query.holds c valid x)
      (fun x y => Query.holds c orbit (Sum.elim x y)) A)
    (geometry : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin p → Ω) → Prop) (o : (Fin p → Ω) → (Fin p → Ω) → Prop)
        (B : PresentationCode R p),
        (∀ A, check A = true → acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ t y, Joint.relation B.2.2.2 c t y → ∀ W : IntermediateField k L,
          W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W) :
    let Y := {z : F.T // ∀ i, F.point z i ∈ K}
    Finite Y ∧ Nat.card Y ≤ presentationBound one check witness m d := by

  let Y := {z : F.T // ∀ i, F.point z i ∈ K}
  have rep (z : F.T) : ∃ t, F.classify t z := by
    obtain ⟨t,ht⟩ := F.localize z
    obtain ⟨w,hw,eq⟩ := F.sound _ _ ht
    exact ⟨t,F.inj eq ▸ hw⟩
  choose t ht using rep
  refine count_moduli count c one hone K hc check witness e he ρ hρ degree
    _ _ qe (fun y : Y => t y.val) (fun y => (F.exist _).mpr ⟨_,ht _⟩) ?_ ?_ geometry
  · intro y z h
    obtain ⟨u,hu,hv⟩ := (F.equiv _ _).mp h
    exact Subtype.ext ((F.unique _ _ _ (ht _) hu).trans (F.unique _ _ _ hv (ht _)))
  · intro y σ
    have h := (Query.conjugate σ c (fun r => σ.commutes (⟨c r,hc r⟩ : K))
      (frameGraph frames orbit) _).mpr ((F.relation _ _).mpr ⟨_,ht y.val,rfl⟩)
    rw [Query.aut_elim] at h
    obtain ⟨w,hw,eq⟩ := (F.relation _ _).mp h
    have fix : σ ∘ F.point y.val = F.point y.val :=
      funext fun i => σ.commutes (⟨F.point y.val i,y.property i⟩ : K)
    exact (F.equiv _ _).mpr ⟨y.val,F.inj (eq.trans fix) ▸ hw,ht _⟩
end Q473Plus.Effect.Atlas
