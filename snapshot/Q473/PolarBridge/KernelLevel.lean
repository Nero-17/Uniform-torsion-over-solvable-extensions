import Q473.PolarBridge.OrbitCoordinates
import Q473.PolarBridge.TorsionEmbedding
import Q473.Variety.Chart
import Q473.Division.FixedFields
import Q473.Fields.Restriction

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.Fields IntermediateField

/-- Faithful action after dividing out the kernel of a surjection. -/
private theorem descendAction {G H D : Type} [Group G] [Group H] [Group D]
    (q : G →* H) (ρ : G →* D) (surj : Function.Surjective q)
    (hk : q.ker = ρ.ker) :
    ∃ f : H →* D, Function.Injective f ∧ ∀ σ, f (q σ) = ρ σ := by
  have eq (σ τ : G) : q σ = q τ ↔ ρ σ = ρ τ := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, hk,
      MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  choose r hr using surj
  let f : H →* D := {
    toFun := fun x => ρ (r x)
    map_one' := by rw [← map_one ρ]; exact (eq _ _).mp ((hr _).trans (map_one q).symm)
    map_mul' := by
      intro a b
      rw [← map_mul]
      exact (eq _ _).mp (by rw [hr, map_mul, hr, hr]) }
  refine ⟨f, ?_, fun σ => (eq _ _).mp (hr _)⟩
  intro a b h
  exact (hr a).symm.trans (((eq _ _).mpr h).trans (hr b))

namespace TorsionEmbedding

variable {K : Type} [Field K] [NumberField K] {X : AbelianVariety K}
    {T : Type} [AddCommGroup T] {u N : ℕ} [Module (ZMod (3 ^ u)) T]
    (D : TorsionEmbedding X u T) (F : IntermediateField K (AlgebraicClosure K))

def relativeGal :
    (AlgebraicClosure K ≃ₐ[↥F] AlgebraicClosure K) →* Field.absoluteGaloisGroup K :=
  restrictGal K ↥F (AlgebraicClosure K)

def relativeAction :
    (AlgebraicClosure K ≃ₐ[↥F] AlgebraicClosure K) →* (T ≃ₗ[ZMod (3 ^ u)] T) where
  toFun σ :=
    { D.galois (restrictGal K ↥F (AlgebraicClosure K) σ) with
      map_smul' := by
        intro a x
        exact (show D.galois (restrictGal K ↥F (AlgebraicClosure K) σ) (a • x) =
            a • D.galois (restrictGal K ↥F (AlgebraicClosure K) σ) x from by
          rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
            map_nsmul]) }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply D.injective
    change D.emb (D.galois (relativeGal F 1) x) = D.emb x
    rw [map_one, D.emb_galois, one_smul]
  map_mul' := by
    intro σ τ
    apply LinearEquiv.ext
    intro x
    apply D.injective
    change D.emb (D.galois (relativeGal F (σ * τ)) x) =
      D.emb (D.galois (relativeGal F σ) (D.galois (relativeGal F τ) x))
    rw [map_mul, D.emb_galois, D.emb_galois, D.emb_galois, mul_smul]

omit [NumberField K] in
theorem relativeAction_emb (σ : AlgebraicClosure K ≃ₐ[↥F] AlgebraicClosure K) (x : T) :
    D.emb (D.relativeAction F σ x) =
      (show Field.absoluteGaloisGroup K from restrictGal K ↥F (AlgebraicClosure K) σ) • D.emb x :=
  D.emb_galois _ _

/-- Affine coordinates of geometric points over K also detect the kernel
after restriction to any intermediate base field. -/
theorem ker_relativeAction_closed :
    IsClosed ((D.relativeAction F).ker : Set (AlgebraicClosure K ≃ₐ[↥F] AlgebraicClosure K)) := by
  let c (x : T) := Classical.choice (X.has_chart (D.emb x))
  let s := Set.range (fun p : Σ x : T, (c x).R => (c p.1).f p.2)
  have hker : (D.relativeAction F).ker = (IntermediateField.adjoin ↥F s).fixingSubgroup := by
    apply Subgroup.ext
    intro σ
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h a ha
      refine IntermediateField.adjoin_induction ↥F (motive := fun y _ => σ y = y)
        ?_ (fun b => σ.commutes b) ?_ ?_ ?_ ha
      · rintro _ ⟨⟨x, r⟩, rfl⟩
        exact ((c x).smul_eq_iff (restrictGal K ↥F (AlgebraicClosure K) σ)).mp
          ((D.relativeAction_emb F σ x).symm.trans (by rw [h]; rfl)) r
      · intro b d _ _ hb hd
        rw [map_add, hb, hd]
      · intro b _ hb
        rw [map_inv₀, hb]
      · intro b d _ _ hb hd
        rw [map_mul, hb, hd]
    · intro h
      apply LinearEquiv.ext
      intro x
      apply D.injective
      rw [D.relativeAction_emb]
      exact ((c x).smul_eq_iff (restrictGal K ↥F (AlgebraicClosure K) σ)).mpr
        (fun r => h _ (IntermediateField.subset_adjoin _ _ ⟨⟨x, r⟩, rfl⟩))
  rw [hker]
  exact InfiniteGalois.fixingSubgroup_isClosed _

abbrev levelField := fixedField (D.relativeAction F).ker

theorem levelField_fixing : (D.levelField F).fixingSubgroup = (D.relativeAction F).ker :=
  Q473.Division.fixingSubgroup_fixedField_of_isClosed _ (D.ker_relativeAction_closed F)

theorem levelField_galois : IsGalois ↥F (D.levelField F) := by
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  rw [D.levelField_fixing]
  infer_instance

theorem levelField_finite (b : Module.Basis (Fin N) (ZMod (3 ^ u)) T) :
    FiniteDimensional ↥F (D.levelField F) := by
  let : Finite T := Finite.of_injective b.equivFun b.equivFun.injective
  let : Finite (T ≃ₗ[ZMod (3 ^ u)] T) :=
    Finite.of_injective (fun g : T ≃ₗ[ZMod (3 ^ u)] T => (g : T → T))
      (fun _ _ h => LinearEquiv.ext (congrFun h))
  exact Q473.Division.finiteDimensional_fixedField_of_finiteIndex _
    (D.ker_relativeAction_closed F) inferInstance

/-- The actual division field and its faithful finite Galois representation. -/
def coordinates (b : Module.Basis (Fin N) (ZMod (3 ^ u)) T) :
    LevelCoordinates ↥F (D.levelField F) N u := by
  letI := D.levelField_galois F
  letI := D.levelField_finite F b
  let q := AlgEquiv.restrictNormalHom (F := ↥F) (K₁ := AlgebraicClosure K) (D.levelField F)
  have hq : q.ker = (D.relativeAction F).ker :=
    (D.levelField F).restrictNormalHom_ker.trans (D.levelField_fixing F)
  have h := descendAction q (D.relativeAction F)
    (AlgEquiv.restrictNormalHom_surjective (F := ↥F) (K₁ := D.levelField F)
      (AlgebraicClosure K)) hq
  exact levelCoordinatesOfFaithful h.choose h.choose_spec.1 b

end TorsionEmbedding
end Q473.PolarBridge
end
