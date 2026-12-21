import CadMemberGeometric1113

open UniformBombieriLang.UniformBounds.GeneralPosition Set
namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

set_option maxHeartbeats 1200000 in
theorem member_closure_principal1113 {g d n : ℕ} (i : Member g d)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [TopologicalSpace (Fin n → Ω)]
    (emb : i.K →+* Ω) {A : Type} [CommRing A] [Algebra ℚ A]
    (v : A →ₐ[ℚ] i.K) (c : Fin n → A)
    (Y U : Set (Fin n → Ω)) (op : IsOpen U)
    (hy : (fun j => emb (v (c j))) ∈ Y)
    (ev : ↥(Y ∩ U) → A →+* Ω)
    (sep : ∀ r : A, (∀ z, ev z r = 0) → r = 0)
    (closed : ∀ r : A, IsClosed {z | ev z r = 0})
    (same : ∀ h : (fun j => emb (v (c j))) ∈ Y ∩ U,
      ev ⟨(fun j => emb (v (c j))),h⟩ = emb.comp v.toRingHom) :
    (fun j => emb (v (c j))) ∈ points (emb '' (evaluationResidue1113 v : Set i.K)) Y ∧
    Module.finrank ℚ (evaluationResidue1113 v) ≤ d ∧
    Module.finrank (evaluationResidue1113 v) i.K ≤ d ∧
    ∀ r : A, r ≠ 0 → ∃ V : Set (Fin n → Ω), IsOpen V ∧ (Y ∩ V).Nonempty ∧
      (∀ L : IntermediateField ℚ i.K, Module.finrank ℚ L ≤ d →
        ∀ z ∈ points (emb '' (L : Set i.K)) Y, z ∈ V →
          ∃ h : z ∈ Y ∩ U, ev ⟨z,h⟩ r ≠ 0) ∧
      ((fun j => emb (v (c j))) ∈ V → v r ≠ 0 ∧ evaluationToResidue1113 v r ≠ 0) := by
  obtain ⟨_,_,_,absdeg,rel⟩ := evaluation_member_degree1113 i v
  have hp : (fun j => emb (v (c j))) ∈ points (emb '' (evaluationResidue1113 v : Set i.K)) Y :=
    ⟨hy,fun j => ⟨v (c j),⟨c j,rfl⟩,rfl⟩⟩
  refine ⟨hp,absdeg,rel,?_⟩
  intro r hr
  obtain ⟨V,ho,hn,good⟩ := principal_of_geometric_separation
    (id : (Fin n → Ω) → (Fin n → Ω)) Y U op ev
    (fun x => ev ⟨x.val,x.property⟩) (fun _ _ => rfl) sep closed r hr
  refine ⟨V,ho,hn,?_,?_⟩
  · intro L _ z hz hv
    exact good z ⟨hz.1,hv⟩
  · intro hv
    obtain ⟨h,nonzero⟩ := good (fun j => emb (v (c j))) ⟨hy,hv⟩
    have nz : v r ≠ 0 := by
      intro e
      apply nonzero
      change ev ⟨(fun j => emb (v (c j))),h⟩ r = 0
      rw [same h]
      change emb (v r) = 0
      rw [e,map_zero]
    exact ⟨nz,fun e => nz (congrArg (fun a : evaluationResidue1113 v => (a : i.K)) e)⟩

end Q473Plus.Cad
