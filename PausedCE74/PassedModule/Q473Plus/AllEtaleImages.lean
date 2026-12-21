import Q473Plus.AllImages
import Q473Plus.FibreCoordinates
import Q473Plus.Cad.EtaleModelCharts
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace Matrix
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {g d : ℕ}

variable {p : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]
theorem all_etale_images {I : Type 1} (analytic : GeometricUniformisation)
    (L : I → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)]
    (A : ∀ i, AbelianVariety (L i))
    (dim : ∀ i, (A i).dim = g)
    (degree : ∀ i, Module.finrank ℚ (L i) ≤ d)
    (dual : ∀ i, (AlgebraicClosure (L i) ≃ₐ[L i] AlgebraicClosure (L i)) →*
      Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → IntermediateField ℚ (AlgebraicClosure ℚ)) [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* (Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]))
    (lang : Uniform) (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (bound : ∀ x, Module.finrank ℚ (k x) ≤ d)
    (charts : ∀ j : Fin (d+1), ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
      (cfg : {x // Module.finrank ℚ (k x) = j.val} → C),
      Cad.EtaleModelCharts p I cfg (fun x =>
        (Cad.configurationRep (k x.val) (residueEnumeration (k x.val) x.property)
          ((τ x.val).comp (residueTransport (k x.val) (residueClosure (k x.val))))).range) t K)
    (lift : ∀ i : I, ∃ (x : X) (_ : Algebra (k x) (L i)),
      ∀ n : ℕ, 0 < n → ∃ e : (FourPairs (Fin (2*g)) → ZMod (p^n)) ≃+
                              (FourPairs (Fin (2*g)) → ZMod (p^n)),
        ∀ s v, e ((Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n)
          (fourPairRep (allVarietyRep analytic p (A i) (dim i)) (dual i) s)).val *ᵥ v) =
          (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n)
            (τ x (residueRestriction (k x) (L i) s))).val *ᵥ e v) :
    ∃ n : ℕ, ∃ code : I → Fin n, ∀ i j, code i = code j →
      ∃ (u : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) (f : (allVarietyRep analytic p (A i) (dim i)).range ≃* (allVarietyRep analytic p (A j) (dim j)).range),
        ∀ z, u * z.val = (f z).val * u := by
  let ρ := fun i => allVarietyRep analytic p (A i) (dim i)
  let deg := fun x => Module.finrank ℚ (k x)
  have real : ∀ j : Fin (d+1), TowerRealization
      (fun x : {x // deg x = j.val} => (τ x.val).range) t K := by
    apply congruence_by_degree k (fun x => residueClosure (k x)) τ deg
    intro j
    obtain ⟨N,C,di,fi,tc,nc,cfg,h⟩ := charts j
    exact ⟨N,C,di,fi,tc,nc,cfg,fun x => residueEnumeration (k x.val) x.property,
      h.toPeriod.toAffine.toResolved.toMatrix.toCongruence⟩
  have all : Cad.FiniteClasses (fun x => (τ x).range) univ := by
    apply Cad.degree_classes deg _ d bound
    intro j
    obtain ⟨I,di,fi,C,G,ι,tc,nc,gg,ff,act,F,Ω,f,o,alg,cfg,A,E,σ,ρ,e,eq,he,hc,charts⟩ := real j
    have h := Cad.configuration_classes p I cfg A E σ ρ e he hc lang t ht K (charts.toCharts r hr)
    rw [show (fun x => (ρ x).range) = (fun x => (τ x.val).range) from funext eq] at h
    exact h
  obtain ⟨S,fin,cover⟩ := all
  let R := {H ∈ S | CompactSpace H}
  let pair (i : I) := blockRep (ρ i) (dual i)
  apply finite_images_of_block_fibres_low ρ (fun i => blockRep (dual i)
    (blockRep (pair i) (blockRep (pair i) (pair i)))) d R (fin.subset fun _ h => h.1)
  · intro H hH
    letI : CompactSpace H := hH.2
    exact compact_generators H
  intro i
  obtain ⟨x,alg,levels⟩ := lift i
  obtain ⟨b,comm⟩ := Cad.integral_conjugacy (fourPairRep (ρ i) (dual i))
    (fun s => τ x (residueRestriction (k x) (L i) s)) (by
      intro n hn
      obtain ⟨e,he⟩ := levels n hn
      exact matrix_of_fibre _ _ e he)
  let w := residueEmbeddingPair (k x) (L i)
  obtain ⟨E,fd,deg,hb⟩ := residue_fibre (degree i) w.val.1 w.val.2 w.property
    (fourPairRep (ρ i) (dual i)) (τ x) b (by
      intro s v hv
      rw [← residueRestriction_unique (k x) (L i) s v hv]
      exact comm s)
  obtain ⟨H,hH,a,ha⟩ := cover x (Set.mem_univ x)
  change (τ x).range = _ at ha
  let f := (MulAut.conj a⁻¹).toMonoidHom.comp (τ x)
  have eq : f.range = H := by
    change ((MulAut.conj a⁻¹).toMonoidHom.comp (τ x)).range = H
    rw [MonoidHom.range_comp,ha,Subgroup.map_map]
    have inv : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom =
        MonoidHom.id Ambient := by ext y; simp [MulAut.conj_apply,mul_assoc]
    rw [inv,Subgroup.map_id]
  subst H
  have cf : Continuous f := by
    change Continuous (fun y => a⁻¹ * τ x y * (a⁻¹)⁻¹)
    exact (continuous_const.mul (cont x)).mul continuous_const
  refine ⟨_,⟨hH,f.rangeRestrict_surjective.compactSpace (cf.subtype_mk _)⟩,k x,inferInstance,inferInstance,E,fd,deg,f.rangeRestrict,f.rangeRestrict_surjective,cf.subtype_mk _,a⁻¹*b,?_⟩
  have prod : (MulAut.conj (a⁻¹*b)).toMonoidHom.comp (fourPairRep (ρ i) (dual i)) =
      (MulAut.conj a⁻¹).toMonoidHom.comp ((MulAut.conj b).toMonoidHom.comp
        (fourPairRep (ρ i) (dual i))) := by
    ext y
    simp [MulAut.conj_apply,mul_assoc]
  change ((MulAut.conj (a⁻¹*b)).toMonoidHom.comp (fourPairRep (ρ i) (dual i))).range = _
  rw [prod,MonoidHom.range_comp,hb,Subgroup.map_map]
  rfl
end Q473Plus


