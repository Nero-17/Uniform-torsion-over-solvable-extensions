import Q473Plus.Volume.TowerTargets
import Q473Plus.Cad.Level
import Q473Plus.Cad.TowerCharts
open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
section
variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] {n : ℕ}
theorem fixed_target_coordinates (ξ : Fin n → L) 
    (W : IntermediateField k L) (gt : GeneralType k W) (gen : W ≤ IntermediateField.adjoin k (range ξ)) :
    ∃ (m : ℕ) (w : Fin m → L), (∀ i, ∃ a b : MvPolynomial (Fin n) k,
      aeval ξ b ≠ 0 ∧ w i = aeval ξ a / aeval ξ b) ∧
      W = IntermediateField.adjoin k (range w) := by
  classical
  have fg := gt.1
  rw [IntermediateField.fg_top_iff] at fg
  obtain ⟨s,hs⟩ := IntermediateField.essFiniteType_iff.mp fg
  let e := (Fintype.equivFin ↥s).symm
  let w := fun i => (e i).val
  refine ⟨_,w,?_,?_⟩
  · intro i
    obtain ⟨a,b,h⟩ := (IntermediateField.mem_adjoin_range_iff k ξ (w i)).mp
      (gen (by rw [← hs]; exact IntermediateField.subset_adjoin k _ (e i).property))
    by_cases hb : aeval ξ b = 0
    · exact ⟨0,1,by simp,by simp [h,hb]⟩
    · exact ⟨a,b,hb,h⟩
  · have he : range w = (s : Set L) := by
      ext x
      exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
        fun h => ⟨e.symm ⟨x,h⟩,by simp [w]⟩⟩
    rw [he,hs]


end
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def CongruenceCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
    (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    : Prop := ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Countable R)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (D : Subgroup G) (f : G →* A)
        (L : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → Subgroup G)
        (base : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → R →+* k),
        IsClosed (D : Set G) ∧ (∀ x, IsClosed (L x : Set G)) ∧
        (∀ x (g : G), ∃ y ∈ L x, y⁻¹ * g ∈ D) ∧
        (∀ x, ∃ a : A, M x.val = ((L x).map f).map (MulAut.conj a).toMonoidHom) ∧
        (∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
          ∀ x, pt x ∈ (Z : Set C) ∩ V →
            ∃ h : pt x ∈ (Z : Set C) ∩ U, base ⟨x,h⟩ r ≠ 0) ∧
    (∃ (P : Type) (_ : Field P) (_ : Algebra k P) (σ : D →* (P ≃ₐ[k] P))
       (A' : Type) (_ : NormedRing A') (_ : NormedAlgebra ℚ_[p] A')
       (_ : CompleteSpace A') (_ : FiniteDimensional ℚ_[p] A')
       (ρ : D →* A'ˣ) (Q : ℕ → Type) (_ : ∀ j, Group (Q j)) (_ : ∀ j, _root_.Finite (Q j))
       (π : ∀ j, D →* Q j),
       0 < (expSeries ℚ_[p] A').radius ∧ IsEmbedding (fun g => (ρ g : A')) ∧
       (Antitone fun j => (π j).ker) ∧
       (∀ j y, IsClosed {x | π j x = y}) ∧
       (∀ x : D, (∀ j, π j x = 1) → x = 1) ∧
       (∀ i, 0 < i → ∀ j, IsPGroup p ((π j).comp (π i).ker.subtype).range) ∧
       (∀ H : Subgroup D, IsClosed (H : Set D) → H.index = 0 →
         Volume.GeometricTower p (fun j => (H.map (π j)).comap (π j)) (fun j vol =>
           ∃ W : IntermediateField k P, W.FG ∧ W ≠ ⊥ ∧
             Volume.PluricanonicalGrowth k W vol ∧
             (∀ g ∈ H, ∀ x ∈ W, σ g x = x) ∧
             (∀ g ∈ (π j).ker, ∀ x ∈ W, σ g x = x))) ∧
       ∀ J : Subgroup G, IsOpen (J : Set G) →
         (∀ g : G, ∃ y ∈ J, y⁻¹ * g ∈ D) →
         ∃ (n : ℕ) (S : Type) (_ : CommRing S) (_ : IsDomain S)
           (_ : Algebra R S) (_ : Module.Finite R S)
           (ξ : Fin n → P) (q : MvPolynomial (Fin n) k →+* S),
           (∀ z : P, (∀ g ∈ J.comap D.subtype, σ g z = z) →
             z ∈ IntermediateField.adjoin k (Set.range ξ)) ∧
           Function.Surjective q ∧ RingHom.ker q = RingHom.ker (aeval (R := k) ξ) ∧
    (∀ x, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (_ : MulAction G (B →ₐ[K] k)) (y : B →ₐ[K] k) (σ : (k ≃ₐ[K] k) →* G)
      (v : S →+* k) (c : Fin n → B),
      σ.range ≤ L x ∧ (∀ g : G, g ∈ J ↔ g • y = y) ∧
      (∀ ω : k ≃ₐ[K] k, ∀ b, ω (y b) = (σ ω • y) b) ∧
      (∀ r, v (algebraMap R S r) = base x r) ∧
      (∀ i, v (q (MvPolynomial.X i)) = y (c i)) ∧ (∀ a, v (q (MvPolynomial.C a)) = a)))

theorem CongruenceCharts.toTower {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : CongruenceCharts p I pt M t K) :
    TowerCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,A',na,
    alg,comp,fd,ρ,Q,gq,fq,π,hr,he,hm,hf,sep,hp,models,cover⟩ := charts Z hz
  refine ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,?_⟩
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp hd.isCompact
  obtain ⟨c,S,_,targets,bound⟩ := level_intro hr ρ he π hm hf sep hp σ
    (congruence_tower_targets π hm hf sep σ models)
  intro T _ closed fin surj grow
  obtain ⟨j,hj⟩ := (grow.eventually (eventually_gt_atTop c)).exists
  letI := fin j
  have ho := (T j).isOpen_of_isClosed_of_finiteIndex (closed j)
  obtain ⟨W,hw,fix⟩ := bound ((T j).comap D.subtype)
    (ho.preimage continuous_subtype_val) hj
  obtain ⟨ne,gt⟩ := targets W hw
  obtain ⟨n,B,cr,ds,ab,mb,ξ,q,desc,sur,ker,fib⟩ := cover (T j) ho (surj j)
  obtain ⟨m,w,hw,eq⟩ := fixed_target_coordinates ξ W gt
    (fun z hz => desc z fun g hg => fix g hg z hz)
  exact ⟨j,n,m,B,cr,ds,ab,mb,P,fp,kp,ξ,w,W,q,hw,eq,ne,gt,sur,ker,fib⟩

end Q473Plus.Cad


