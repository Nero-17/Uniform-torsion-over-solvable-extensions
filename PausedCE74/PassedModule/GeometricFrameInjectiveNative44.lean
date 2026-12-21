import FixedLabelsNative44
import ActualFrameInjectiveNative42

namespace Q473Plus.Lie.Grid.Model
open Q473.DepthBridge Q473.PrimeBridge TopologicalSpace

theorem geometric_frame_injective_native44
    {G A X : Type} [Group G] [Finite G] [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace X] [NoetherianSpace X] [IrreducibleSpace X]
    {a : ℕ} (E : LayerCoordinates 3 (Fin (2*a)) A)
    (faithful : ∀ g : G, (∀ x : A, g • x = x) → g = 1)
    (p : A → X) (dx : topologicalKrullDim X = a)
    (t : A → X → X) (ht : ∀ a, Continuous (t a))
    (act : ∀ a b, t a (p b) = p (b + a))
    (geometry : ∀ g : G, g ≠ 1 → ∃ K : Set X, IsClosed K ∧
      (∀ x, p x ∈ K ↔ g • x = x) ∧
      (∀ z, g • z = z → Set.MapsTo (t z) K K) ∧
      ∃ (B : AddSubgroup A) (r : ℕ),
        (∀ x, p x ∈ connectedComponentIn K (p 0) ↔ x ∈ B) ∧
        topologicalKrullDim ↥(connectedComponentIn K (p 0)) = r ∧
        Nonempty (LayerCoordinates 3 (Fin (2*r)) B)) :
    Function.Injective (fun g : G => fun v => g • layerPoint E 1 v) := by
  classical
  apply actual_frame_injective_native42 E
  intro g hg
  obtain ⟨K,closed,hp,pres,B,r,mem,db,⟨F⟩⟩ := geometry g hg
  have moved : ∃ x : A, g • x ≠ x := by
    by_contra! h
    exact hg (faithful g h)
  have hr := fixed_dimension_drop_native44 g p K hp moved closed dx db
  obtain ⟨m,c,hc⟩ := fixed_labels_native44 g p K hp t ht act pres B
    (fun x hx => (mem x).mp hx)
  exact ⟨r,hr,B,F,m,c,hc⟩

#print axioms geometric_frame_injective_native44
end Q473Plus.Lie.Grid.Model
