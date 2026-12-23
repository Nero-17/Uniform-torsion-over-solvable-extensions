import s10_2557_twist_cover

open AlgebraicGeometry CategoryTheory
namespace Q473.CE74.Frames.XAffine
noncomputable section
universe u
variable {X B : Scheme.{u}} {F I : X.Modules} {U V W : X.Opens}

theorem refine_at {J : Type*} (cover : J → X.Opens) (hc : ∀ x : X, ∃ j, x ∈ cover j)
    (hf : InvertibleOnCover F) (hi : InvertibleOnCover I) (x : X) :
    ∃ (j : J) (W : X.Opens), IsAffineOpen W ∧ x ∈ W ∧ W ≤ cover j ∧
      Nonempty (Frame F W) ∧ Nonempty (Frame I W) := by
  obtain ⟨j, hj⟩ := hc x
  obtain ⟨A, ha, ⟨s⟩⟩ := hf x
  obtain ⟨D, hd, ⟨t⟩⟩ := hi x
  obtain ⟨W, hw, hx, h⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ cover j ⊓ (A ⊓ D) from ⟨hj, ha, hd⟩)
  have hw' : W ≤ cover j ⊓ (A ⊓ D) := h
  exact ⟨j, W, hw, hx, hw'.trans inf_le_left,
    ⟨s.restrict (hw'.trans (inf_le_right.trans inf_le_left))⟩,
    ⟨t.restrict (hw'.trans (inf_le_right.trans inf_le_right))⟩⟩

theorem overlap_at (x : X) (hu : x ∈ U) (hv : x ∈ V) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ U ∧ W ≤ V := by
  obtain ⟨W, hw, hx, h⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U ⊓ V from ⟨hu,hv⟩)
  have h' : W ≤ U ⊓ V := h
  exact ⟨W, hw, hx, h'.trans inf_le_left, h'.trans inf_le_right⟩

structure IdealEmbedding (i : B ⟶ X) (I : X.Modules) where
  app : ∀ V : X.Opens, Γ(I,V) →ₗ[Γ(X,V)] Γ(X,V)
  inj : ∀ V, Function.Injective (app V)
  kernel : ∀ V, IsAffineOpen V → ∀ z : Γ(X,V),
    (i.app V) z = 0 ↔ ∃ y, app V y = z
  natural : ∀ {V W : X.Opens} (h : W ≤ V) (z : Γ(I,V)),
    X.presheaf.map (homOfLE h).op (app V z) =
      app W (I.presheaf.map (homOfLE h).op z)

variable {i : B ⟶ X} (a : IdealEmbedding i I)

def generator (s : Frame I U) := a.app U (s.basis U le_rfl 1)

theorem coordinates (s : Frame I U) (z : Γ(X,U)) :
    a.app U (s.basis U le_rfl z) = z * generator a s := by
  calc
    _ = a.app U (s.basis U le_rfl (z • (1 : Γ(X,U)))) := by rw [smul_eq_mul, mul_one]
    _ = _ := by rw [map_smul, map_smul, smul_eq_mul]; rfl

theorem regular (s : Frame I U) :
    Function.Injective (fun z : Γ(X,U) => generator a s * z) := by
  intro x y h
  apply (s.basis U le_rfl).injective
  apply a.inj U
  rw [coordinates, coordinates, mul_comm x, mul_comm y]
  exact h

theorem affine_kernel (s : Frame I U) (hu : IsAffineOpen U) :
    RingHom.ker (i.app U).hom = Ideal.span ({generator a s} : Set Γ(X,U)) := by
  ext z
  rw [Ideal.mem_span_singleton]
  change (i.app U) z = 0 ↔ _
  rw [a.kernel U hu]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨r, rfl⟩ := (s.basis U le_rfl).surjective y
    rw [coordinates, mul_comm]
    exact dvd_mul_right _ _
  · rintro ⟨r, rfl⟩
    exact ⟨s.basis U le_rfl r, (coordinates a s r).trans (mul_comm _ _)⟩

def affineQuotient [IsClosedImmersion i] (s : Frame I U) (hu : IsAffineOpen U) :
    (Γ(X,U) ⧸ Ideal.span ({generator a s} : Set Γ(X,U))) ≃+* Γ(B, i ⁻¹ᵁ U) := by
  rw [← affine_kernel a s hu]
  exact RingEquiv.ofBijective (i.app U).hom.kerLift
    ⟨(i.app U).hom.kerLift_injective,
      Ideal.Quotient.lift_surjective_of_surjective _ _ (i.app_surjective U hu)⟩

theorem restrict_generator (s : Frame I U) (h : W ≤ U) :
    X.presheaf.map (homOfLE h).op (generator a s) = generator a (s.restrict h) := by
  unfold generator
  rw [a.natural, s.natural le_rfl h]
  have hone : X.presheaf.map (homOfLE h).op 1 = 1 :=
    map_one (X.presheaf.map (homOfLE h).op).hom
  rw [hone]
  rfl

theorem overlap_generators (s : Frame I U) (t : Frame I V)
    (p : Frame F U) (q : Frame F V) (l : W ≤ U) (r : W ≤ V) :
    X.presheaf.map (homOfLE l).op (generator a s) =
      (transition (s.restrict l) (t.restrict r) : Γ(X,W)) *
        X.presheaf.map (homOfLE r).op (generator a t) ∧
    (q.restrict r).basis W le_rfl (transition (p.restrict l) (q.restrict r) : Γ(X,W)) =
      (p.restrict l).basis W le_rfl 1 := by
  refine ⟨?_, transition_spec _ _⟩
  rw [restrict_generator, restrict_generator, ← coordinates, transition_spec]
  rfl

theorem triple (s t r : Frame I W) : transition s t * transition t r = transition s r := by
  apply Units.ext
  apply (r.basis W le_rfl).injective
  rw [Units.val_mul, ← smul_eq_mul, map_smul, transition_spec, transition_spec]
  rw [← map_smul, smul_eq_mul, mul_one, transition_spec]
end
end Q473.CE74.Frames.XAffine
#print axioms Q473.CE74.Frames.XAffine.affineQuotient
#print axioms Q473.CE74.Frames.XAffine.overlap_generators