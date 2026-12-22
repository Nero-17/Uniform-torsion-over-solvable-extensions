import Q473Plus.Effect.FibreTower
import Q473Plus.Effect.PowerProjection
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K : Type} [Field K] (F : GeometricFamily K)

def stage : ℕ → Σ W : Scheme.{0}, W ⟶ F.B
  | 0 => ⟨F.B,𝟙 _⟩
  | i+1 => ⟨pullback (stage i).2 F.π,pullback.fst (stage i).2 F.π ≫ (stage i).2⟩

def powers : Tower F where
  W i := (F.stage i).1
  q i := (F.stage i).2
  start := by change IsIso (𝟙 F.B); infer_instance
  p i := pullback.fst (F.stage i).2 F.π
  j i := pullback.snd (F.stage i).2 F.π
  cart i := IsPullback.of_hasPullback (F.stage i).2 F.π
  comp i := rfl

instance smooth_powers [Smooth F.π] (i : ℕ) : Smooth (F.powers.p i) := by
  change Smooth (pullback.fst (F.stage i).2 F.π)
  infer_instance

theorem power_decomposition [Smooth F.π] (n : ℕ) (U : Set ↥(F.powers.W n))
    (op : IsOpen U) (ne : U.Nonempty)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ F.powers.W n, z ≫ F.powers.q n ≫ F.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U) :
    ∃ V : ∀ i, Set ↥(F.powers.W i), V n = U ∧ (∀ i ≤ n, IsOpen (V i) ∧ (V i).Nonempty) ∧
      (∀ i < n, V i = F.powers.p i '' V (i+1)) ∧
      ∀ {Child : Type*} (family : Child → GeometricFamily K) (base : Child) (f : ℕ → Child),
      family base = F.powers.basePart V →
      (∀ i < n, family (f i) = F.powers.fibrePart V i) →
      ∀ k, F.occurs k → Represents (fun c => (family c).occurs) (.power n base f) k := by
  obtain ⟨V,top,ho,proj⟩ := projection_opens F.powers.W F.powers.p n U op ne
  refine ⟨V,top,ho,proj,?_⟩
  intro Child family base f hb hf k occ
  exact F.powers.represents_power V family n base f hb hf (by rw [top]; exact avoid) occ
end
end Q473Plus.Effect.Payload.GeometricFamily
