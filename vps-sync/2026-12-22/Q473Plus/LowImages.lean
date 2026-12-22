import Q473Plus.ResidueFibre

namespace Q473Plus
variable {p : ℕ} [Fact p.Prime] {N M : Type} [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M] {I : Type*} {Γ : I → Type*} [∀ i, Group (Γ i)]
local notation "Small" => Matrix.GeneralLinearGroup N ℤ_[p]
local notation "BigGL" => Matrix.GeneralLinearGroup (N ⊕ M) ℤ_[p]

/-- Finite integral image classes for arbitrary families, including CM factors.
The second block may be the remaining seven summands in Zarhin's trick. -/
theorem finite_images_of_block_fibres_low
    (ρ : ∀ i, Γ i →* Small)
    (τ : ∀ i, Γ i →* Matrix.GeneralLinearGroup M ℤ_[p])
    (d : ℕ) (S : Set (Subgroup BigGL)) (fin : S.Finite)
    (fg : ∀ H ∈ S, ∃ T : Finset H, Dense (Subgroup.closure (T : Set H) : Set H))
    (fibres : ∀ i, ∃ H ∈ S, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ σ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* H,
        Function.Surjective σ ∧ Continuous σ ∧ ∃ a : BigGL,
          ((MulAut.conj a).toMonoidHom.comp (blockRep (ρ i) (τ i))).range =
          E.fixingSubgroup.map (H.subtype.comp σ)) :
    ∃ n : ℕ, ∃ code : I → Fin n, ∀ i j, code i = code j →
      ∃ (u : Small) (f : (ρ i).range ≃* (ρ j).range),
        ∀ z, u * z.val = (f z).val * u := by
  classical
  obtain ⟨R,hR,hr⟩ := finite_after_residue_extension S fin fg d
  have images (i : I) : ∃ a : BigGL,
      ((MulAut.conj a).toMonoidHom.comp (blockRep (ρ i) (τ i))).range ∈ R := by
    obtain ⟨H,hH,K,k,n,E,b,hd,σ,s,c,a,e⟩ := fibres i
    exact ⟨a, e.symm ▸ hr H hH K E hd σ s c⟩
  choose a ha using images
  letI := hR.fintype
  let tag (i : I) : R := ⟨_,ha i⟩
  let summand (i : I) : ImageSummand (ρ i).range (tag i).val :=
    summand_of_conjugate_range (ρ i) (blockRep (ρ i) (τ i)) blockIn blockOut block_retract
      (fun x => block_inc (ρ i x) (τ i x)) (fun x => block_pr (ρ i x) (τ i x)) (a i) _ rfl
  let D := R × Matrix N (N ⊕ M) (ZMod p)
  let e := Fintype.equivFin D
  refine ⟨Fintype.card D, fun i => e (tag i, (summand i).proj.map PadicInt.toZMod), ?_⟩
  intro i j h
  obtain ⟨he,hs⟩ := Prod.mk.inj (e.injective h)
  have transfer {a b : R} (eq : a = b) {H J : Subgroup Small}
      (x : ImageSummand H a.val) (y : ImageSummand J b.val)
      (same : x.proj.map PadicInt.toZMod = y.proj.map PadicInt.toZMod) :
      ∃ (u : Small) (f : H ≃* J), ∀ z, u * z.val = (f z).val * u := by
    subst b
    exact summand_conjugacy x y same
  exact transfer he (summand i) (summand j) hs

end Q473Plus

open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]


noncomputable def fourPairRep {G : Type} [Group G]
    (ρ dual : G →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) :
    G →* Ambient :=
  let pair := blockRep ρ dual
  blockRep ρ (blockRep dual (blockRep pair (blockRep pair pair)))

theorem finite_images_of_betti_lift {I : Type*}
    (L : I → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)]
    (degree : ∀ i, Module.finrank ℚ (L i) ≤ d)
    (ρ dual : ∀ i, (AlgebraicClosure (L i) ≃ₐ[L i] AlgebraicClosure (L i)) →*
      Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (lang : Uniform) (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d)
    (real : ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // deg x = j.val} => (τ x.val).range) t K)
    (lift : ∀ i : I, ∃ (x : X) (_ : Algebra (k x) (L i))
        (f : (L i) →ₐ[k x] AlgebraicClosure (k x))
        (e : AlgebraicClosure (L i) ≃+* AlgebraicClosure (k x))
        (b : Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]),
        (∀ a, e (algebraMap (L i) _ a) = f a) ∧
        ∀ (s : AlgebraicClosure (L i) ≃ₐ[(L i)] AlgebraicClosure (L i)) (u : AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)),
          (∀ z, e (s z) = u (e z)) →
          b * fourPairRep (ρ i) (dual i) s = τ x u * b) :
    ∃ n : ℕ, ∃ code : I → Fin n, ∀ i j, code i = code j →
      ∃ (u : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) (f : (ρ i).range ≃* (ρ j).range),
        ∀ z, u * z.val = (f z).val * u := by
  have all : Cad.FiniteClasses (fun x => (τ x).range) univ := by
    apply Cad.degree_classes deg _ d bound
    intro j
    obtain ⟨I,di,fi,C,G,ι,tc,nc,gg,ff,act,F,Ω,f,o,alg,cfg,A,E,σ,ρ,e,eq,he,hc,charts⟩ := real j
    have h := Cad.configuration_classes p I cfg A E σ ρ e he hc lang t ht K (charts.toTower.toCharts r hr)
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
  obtain ⟨x,alg,emb,e,b,he,h⟩ := lift i
  obtain ⟨E,fd,deg,hb⟩ := residue_fibre (degree i) emb e he
    (fourPairRep (ρ i) (dual i)) (τ x) b h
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


