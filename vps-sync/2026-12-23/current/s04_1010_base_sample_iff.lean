import Q473Plus.Effect.BuildTower

namespace Q473.CE74.BaseSample1010
open CategoryTheory AlgebraicGeometry
open Q473Plus.Effect.Payload Q473Plus.Effect.Payload.GeometricFamily

variable {K : Type} [Field K] (F : GeometricFamily K)
  (Z : ∀ i, Set ↥(F.powers.W i))

theorem base_sample_iff (k : ℕ) :
    (F.powers.basePart (fun i => (Z i)ᶜ)).occurs k ↔
      ∃ b : Spec (CommRingCat.of K) ⟶ F.B, F.valid b ∧
        b (IsLocalRing.closedPoint K) ∈ Z 0 ∧ Nonempty (Fin k ↪ F.points b) := by
  classical
  have h (z : F.B) : inv (F.powers.q 0) z = z := by
    change inv (𝟙 F.B) z = z
    have e : inv (𝟙 F.B) = 𝟙 F.B := by
      simpa only [Category.id_comp] using IsIso.hom_inv_id (𝟙 F.B)
    exact congrArg (fun f : F.B ⟶ F.B => f z) e
  have hm (z : F.B) : (inv (F.powers.q 0) z ∈ Z 0) = (z ∈ Z 0) :=
    congrArg (fun w : F.B => w ∈ Z 0) (h z)
  constructor
  · rintro ⟨b, ⟨ht, hb, hz⟩, hs⟩
    refine ⟨b, ⟨ht, hb⟩, ?_, hs⟩
    change ¬ ¬ (inv (F.powers.q 0) (b (IsLocalRing.closedPoint K)) ∈ Z 0) at hz
    exact (hm (b (IsLocalRing.closedPoint K))).mp (not_not.mp hz)
  · rintro ⟨b, ⟨ht, hb⟩, hz, hs⟩
    refine ⟨b, ⟨ht, hb, ?_⟩, hs⟩
    change ¬ ¬ (inv (F.powers.q 0) (b (IsLocalRing.closedPoint K)) ∈ Z 0)
    exact not_not.mpr ((hm (b (IsLocalRing.closedPoint K))).mpr hz)

theorem restrict_bound (N : ℕ)
    (bound : ∀ k, (F.powers.basePart (fun i => (Z i)ᶜ)).occurs k → k ≤ N)
    (k : ℕ) (b : Spec (CommRingCat.of K) ⟶ F.B) (hb : F.valid b)
    (hz : b (IsLocalRing.closedPoint K) ∈ Z 0)
    (hs : Nonempty (Fin k ↪ F.points b)) : k ≤ N :=
  bound k ((base_sample_iff F Z k).mpr ⟨b, hb, hz, hs⟩)

end Q473.CE74.BaseSample1010
