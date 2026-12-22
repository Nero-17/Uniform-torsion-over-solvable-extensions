import Q473Plus.Effect.CheckedAtlasScan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L]
    {a₀ : Ranked K} {n m z q : ℕ} (C : SeedAtlas a₀ n)
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (α : L) (field : Coeff) (hf : Represents field α)
    (P : Fin q → List (Formula L (Fin q)))
    (solve : Query L Empty → Bool) (dim : ℕ)
    (U : Fin q → Prop) (eq : ∀ i, i ∈ liveIndices P ↔ U i) (ne : Nonempty (Subtype U))

def atlasMeets (Goal : (ℕ → Option RawRequest) → Prop) : Prop :=
    let enum := Equiv.refl (Fin q)
    ∃       (ok : ∀ i : Subtype U, ValidJacobianInput (P (enum.symm i.val))),
      let d := ((liveIndices P).orderIsoOfFin rfl).toEquiv.trans
        (Equiv.subtypeEquiv enum eq : ↥(liveIndices P) ≃ Subtype U)
      let b := dim
      let S := fun i : Subtype U => codedSheet b (P (enum.symm i.val)) (ok i)
      let r := fun i => (S i).rows.card
      let J := Σ i, Fin (r i)
      letI := numberedFintype d
      letI := patchEncodable d r
      letI := numberedPatchDecidableEq d r
      let j₀ := d ⟨0,by obtain ⟨k⟩ := ne; exact Nat.zero_lt_of_lt (d.symm k).isLt⟩
      let test := erasedTest (P (enum.symm j₀.val)) (ok j₀)
      let idx := fun j : J => d.symm j.1
      let piv := pivotUnitCode (K := L) (enum.symm j₀.val) (fun k => enum.symm (d k).val)
      let cut := fun j : J => liveCutCode (enum.symm j.1.val) ((S j.1).cut j.2)
      let lookup := liveLookup enum (fun q => (d q).val)
      let G := tableGeneratorCode test idx piv cut
      let X₀ := tableFirstCode test piv
      let B := piv ∘ idx
      ∃ hJ : Nonempty J,
        let i := firstPatch d r hJ
        let T := tableUnitCode test (fun j : J => enum.symm j.1.val)
          (fun j i : J => (S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)) i
        let loc := localHCode X₀ B i
        let pad := padCode X₀ B i lookup
        letI := (seed_tensor_reduced (L:=L) C).2
        let E := projectiveEquations (fun k => enum.symm (d k).val) (P (enum.symm i.1.val)) ((S i.1).cut i.2)
        ∃ hit : fractionDigitHit test G loc pad i,
        let generate := fractionScan C test B T X₀ loc G pad i E α field hf M solve w hw F hF hit
        Goal generate

variable (Goal : (ℕ → Option RawRequest) → Prop)
theorem atlasMeets_erase (good : atlasMeets C w hw F hF M α field hf P solve dim U eq ne Goal) :
    atlasMeets C w hw F hF M α field hf P solve dim (fun i => i ∈ liveIndices P) (fun _ => Iff.rfl)
      (by obtain ⟨k,h⟩ := ne; exact ⟨⟨k,(eq k).mpr h⟩⟩) Goal := by
  have same : U = (fun i => i ∈ liveIndices P) := funext fun i => propext (eq i).symm
  subst U
  exact good

def executeAtlas (good : atlasMeets C w hw F hF M α field hf P solve dim U eq ne Goal) : ℕ → Option RawRequest := by
  let enum := Equiv.refl (Fin q)
  let ok := good.choose
  let d := ((liveIndices P).orderIsoOfFin rfl).toEquiv.trans
        (Equiv.subtypeEquiv enum eq : ↥(liveIndices P) ≃ Subtype U)
  let b := dim
  let S := fun i : Subtype U => codedSheet b (P (enum.symm i.val)) (ok i)
  let r := fun i => (S i).rows.card
  let J := Σ i, Fin (r i)
  letI := numberedFintype d
  letI := patchEncodable d r
  letI := numberedPatchDecidableEq d r
  let j₀ := d ⟨0,by obtain ⟨k⟩ := ne; exact Nat.zero_lt_of_lt (d.symm k).isLt⟩
  let test := erasedTest (P (enum.symm j₀.val)) (ok j₀)
  let idx := fun j : J => d.symm j.1
  let piv := pivotUnitCode (K := L) (enum.symm j₀.val) (fun k => enum.symm (d k).val)
  let cut := fun j : J => liveCutCode (enum.symm j.1.val) ((S j.1).cut j.2)
  let lookup := liveLookup enum (fun q => (d q).val)
  let G := tableGeneratorCode test idx piv cut
  let X₀ := tableFirstCode test piv
  let B := piv ∘ idx
  let hJ := good.choose_spec.choose
  let i := firstPatch d r hJ
  let T := tableUnitCode test (fun j : J => enum.symm j.1.val)
    (fun j i : J => (S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)) i
  let loc := localHCode X₀ B i
  let pad := padCode X₀ B i lookup
  letI := (seed_tensor_reduced (L:=L) C).2
  let E := projectiveEquations (fun k => enum.symm (d k).val) (P (enum.symm i.1.val)) ((S i.1).cut i.2)
  let hit := good.choose_spec.choose_spec.choose
  let generate := fractionScan C test B T X₀ loc G pad i E α field hf M solve w hw F hF hit
  exact generate

theorem executeAtlas_spec (good : atlasMeets C w hw F hF M α field hf P solve dim U eq ne Goal) :
    Goal (executeAtlas C w hw F hF M α field hf P solve dim U eq ne Goal good) :=
  good.choose_spec.choose_spec.choose_spec
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
