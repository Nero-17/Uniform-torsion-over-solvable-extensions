import Q473Plus.Effect.LiftConjugation
import Q473Plus.Effect.LiftGraphTransport
import Q473Plus.Effect.PairTransport
import Q473Plus.Effect.ConeTransportGeometry
import Q473Plus.Effect.TargetGroup
namespace Q473Plus.Effect.Atlas.Query
open RankTables Matrix
variable {R k Ω X : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [TopologicalSpace X]
  {r m n p l s : ℕ} {S : Set X}

set_option maxHeartbeats 4000000 in
theorem marked_geometric (c : R → k) (one : R) (hone : c one = 1) (ζ : k)
    (power : ℕ → R) (value : ∀ a, c (power a) = ζ ^ a)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (bgraph : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x : Fin p → Ω) (d : ℕ) [NeZero (level d)] (hr : 0 < r)
    (primitive : IsPrimitiveRoot ζ (level d))
    (origin : Fin r → Fin p)
    (T : Set (Fin r → Ω)) [AddCommGroup T]
    (points : ∀ u, u ∈ T ↔ normalized u ∧ holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)))
    (law : ∀ a b : T, ∀ u : Fin r → Ω, normalized u →
      (holds c (coneQuery one bgraph) (Sum.elim x (triple a.val b.val u)) ↔ (a + b).val = u))
    (w : torsionPoints (level d) T →+ torsionPoints (level d) T →+ ZMod (level d))
    (card : Nat.card (torsionPoints (level d) T) = level d ^ (m+m))
    (v : X → Fin r → Ω) (irr : IsIrreducible S) (nz : ∀ y ∈ S, v y ≠ 0)
    (span : Submodule.span Ω (v '' S) = ⊤)
    (closed : ∀ f : (Fin r → Ω) →ₗ[Ω] Ω, IsClosed {y | f (v y) = 0})
    (cone : ∀ y : Fin r → Ω, y ≠ 0 ∧ holds c (coneQuery one a) (Sum.elim x (fun j => y j.2)) ↔ y ∈ v '' S)
    (lifts : ∀ b : Fin (m+m) → torsionPoints (level d) T, (∀ i, x ∘ mark i = (b i).val.val) →
      ∃ (U : Fin (m+m) → Matrix (Fin r) (Fin r) Ω) (B : Fin (m+m) → (Matrix (Fin r) (Fin r) Ω)ˣ),
        (∀ i, (B i).val * (U i)ᵀ = 1) ∧
        (∀ i j, U i * U j = algebraMap k Ω (ζ ^ (w (b i) (b j)).val) ^ 2 • (U j * U i)) ∧
        ∀ i y, y ∈ S → ∀ u : Fin r → Ω, u ≠ 0 →
          (holds c (coneQuery one bgraph) (Sum.elim x (triple (v y) (x ∘ mark i) u)) ↔
            ∃ a : Ω, u = a • ((B i).val *ᵥ v y)))
    (y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (ha : coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x))
    (hb : coneIdeal c bgraph y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c bgraph x))
    (zeroMoved : ∃ h, y ∘ origin = normalizeProjective (f (x ∘ origin)) h)
    (marksMoved : ∀ i, ∃ h, y ∘ mark i = normalizeProjective (f (x ∘ mark i)) h)
    (src : ∀ u : Fin r → Ω, holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)) →
      ∀ t : Ω, t ≠ 0 → holds c (coneQuery one a) (Sum.elim x (fun j => (t • u) j.2)))
    (scale : ∀ (u : Fin 3 → Fin r → Ω) (t : Fin 3 → Ω), (∀ i, t i ≠ 0) →
      (holds c (coneQuery one bgraph) (Sum.elim x (Function.uncurry (fun i => t i • u i))) ↔
       holds c (coneQuery one bgraph) (Sum.elim x (Function.uncurry u))))
    (second : ∀ (u w z : Fin r → Ω) (t : Ω), t ≠ 0 →
      (holds c (coneQuery one bgraph) (Sum.elim x (triple u (t • w) z)) ↔
       holds c (coneQuery one bgraph) (Sum.elim x (triple u w z))))
    (hx : holds c (markedFamily one d power e mark origin (coneQuery one a) (coneQuery one bgraph)) x) :
    holds c (markedFamily one d power e mark origin (coneQuery one a) (coneQuery one bgraph)) y := by
  classical
  obtain ⟨F,rfl⟩ := frameEquiv.surjective f
  let U : Set (Fin r → Ω) := {u | normalized u ∧ holds c (coneQuery one a) (Sum.elim y (fun j => u j.2))}
  obtain ⟨inst,g,coord,law₂⟩ := target_group c one a bgraph x y (frameEquiv F) T points law
    (cone_transform c one a _ _ _ ha) (cone_transform c one bgraph _ _ _ hb) src scale
  letI : AddCommGroup U := inst
  obtain ⟨_,nz₂,span₂,closed₂,cone₂⟩ := cone_transport_geometry c one a x y (frameEquiv F) ha
    v irr nz span closed cone
  obtain ⟨_,basis,hbasis,_⟩ := (markedFamily_spec c one hone ζ power value e mark
    (coneQuery one a) (coneQuery one bgraph) x d hr primitive origin T points law w card
    v irr nz span closed cone lifts).mp hx
  let a₀ := fun i => basis (Pi.single i 1)
  let w₂ := transportPairing (markedTorsionEquiv (level d) g) w
  refine markedFamily_frame_transform c one hone ζ power value e mark _ _ x d hr primitive
    origin T points law w card v irr nz span closed cone lifts y U (fun _ => Iff.rfl) law₂ w₂
    (frameEquiv F ∘ v) irr nz₂ span₂ closed₂ cone₂ ?_ g
    (transportPairing_apply _ _) (frameEquiv F) coord zeroMoved marksMoved hx
  intro a₂ ha₂
  have eq := moved_basis_unique T U g (frameEquiv F) coord x y mark marksMoved a₀ a₂ hbasis ha₂
  subst a₂
  obtain ⟨L,B,inv,comm,act⟩ := lifts a₀ hbasis
  obtain ⟨hi,hc⟩ := lift_conjugation F L B
    (fun i j => algebraMap k Ω (ζ ^ (w (a₀ i) (a₀ j)).val) ^ 2) inv comm
  refine ⟨fun i => (F⁻¹).valᵀ * L i * F.valᵀ,fun i => F * B i * F⁻¹,hi,?_,?_⟩
  · intro i j
    simp only [w₂,transportPairing_apply]
    exact hc i j
  · exact lift_graph_transport c one bgraph x y F mark v S B
      (cone_transform c one bgraph _ _ _ hb) second marksMoved act
end Q473Plus.Effect.Atlas.Query

