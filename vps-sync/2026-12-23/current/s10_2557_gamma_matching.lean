import Mathlib

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.GammaMatching
noncomputable section
universe u
variable {X : Scheme.{u}} {K : Type*} [Field K] {ι : Type*}
  {M N : X.Modules} {U : ι → X.Opens} {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
  [Module K Γ(M, ⊤)]

structure Frames (K : Type*) [Field K] (M : X.Modules) (U : ι → X.Opens)
    (E : ι → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [Module K Γ(M, ⊤)] where
  cover : ⊤ ≤ iSup U
  scalar : K →+* Γ(X, ⊤)
  global_smul : ∀ (c : K) (s : Γ(M, ⊤)), c • s = scalar c • s
  basis : ∀ i, Γ(M, U i) ≃+ E i
  local_smul : ∀ i (c : K) (s : Γ(M, U i)),
    basis i (X.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op (scalar c) • s) =
      c • basis i s

variable (F : Frames K M U E)

def coords : Γ(M, ⊤) →ₗ[K] (∀ i, E i) where
  toFun s i := F.basis i (M.presheaf.map (homOfLE le_top).op s)
  map_add' s t := by
    funext i
    exact (congrArg (F.basis i) (map_add (M.presheaf.map
      (homOfLE (show U i ≤ ⊤ from le_top)).op).hom s t)).trans (map_add _ _ _)
  map_smul' c s := by
    funext i
    change F.basis i (M.presheaf.map (homOfLE le_top).op (c • s)) =
      c • F.basis i (M.presheaf.map (homOfLE le_top).op s)
    rw [F.global_smul, M.map_smul, F.local_smul]

theorem coords_injective : Function.Injective (coords F) := by
  intro s t h
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ U ⊤
    (fun i => homOfLE le_top) F.cover s t ?_
  intro i
  exact (F.basis i).injective (congrFun h i)

def matching : Submodule K (∀ i, E i) := LinearMap.range (coords F)

theorem mem_matching (s : ∀ i, E i) :
    s ∈ matching F ↔ TopCat.Presheaf.IsCompatible M.presheaf U
      (fun i => (F.basis i).symm (s i)) := by
  constructor
  · rintro ⟨t, rfl⟩
    have h : (fun i => (F.basis i).symm (coords F t i)) =
        (fun i => M.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op t) := by
      funext i
      exact (F.basis i).symm_apply_apply _
    rw [h]
    intro i j
    simp only [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    rfl
  · intro h
    obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩
      U ⊤ (fun i => homOfLE le_top) F.cover (fun i => (F.basis i).symm (s i)) h
    refine ⟨t, ?_⟩
    funext i
    exact (congrArg (F.basis i) (ht i)).trans ((F.basis i).apply_symm_apply _)

def comparison : Γ(M, ⊤) ≃ₗ[K] matching F :=
  LinearEquiv.ofInjective (coords F) (coords_injective F)

variable {D : ι → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    [Module K Γ(N, ⊤)] (G : Frames K N U D)

theorem natural (f : M ⟶ N) (a : ∀ i, E i → D i)
    (local_square : ∀ i (s : Γ(M, U i)), G.basis i (f.app (U i) s) = a i (F.basis i s))
    (s : Γ(M, ⊤)) (i : ι) :
    (comparison G (f.app ⊤ s)).val i = a i ((comparison F s).val i) := by
  have h := ConcreteCategory.congr_hom
    (f.mapPresheaf.naturality (homOfLE (show U i ≤ ⊤ from le_top)).op) s
  exact (congrArg (G.basis i) h.symm).trans (local_square i _)

variable {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    (I : ∀ i, Ideal (R i))

theorem adjacent (j : ℕ) (f : M ⟶ N)
    (source : Frames K M U (fun i => ↥(I i ^ (j+1))))
    (target : Frames K N U (fun i => ↥(I i ^ j)))
    (local_square : ∀ i (s : Γ(M, U i)),
      (target.basis i (f.app (U i) s)).val = (source.basis i s).val)
    (s : Γ(M, ⊤)) (i : ι) :
    ((comparison target (f.app ⊤ s)).val i).val =
      ((comparison source s).val i).val := by
  have h := ConcreteCategory.congr_hom
    (f.mapPresheaf.naturality (homOfLE (show U i ≤ ⊤ from le_top)).op) s
  exact (congrArg (fun t => (target.basis i t).val) h.symm).trans (local_square i _)

theorem order_zero (unitIso : M ≅ N)
    (source : Frames K M U (fun i => ↥(I i ^ 0)))
    (target : Frames K N U R)
    (local_unit : ∀ i (s : Γ(M, U i)),
      target.basis i (unitIso.hom.app (U i) s) = (source.basis i s).val)
    (s : Γ(M, ⊤)) (i : ι) :
    (comparison target (unitIso.hom.app ⊤ s)).val i =
      ((comparison source s).val i).val :=
  natural source target unitIso.hom (fun _ t => t.val) local_unit s i

end
end Q473.CE74.GammaMatching
#print axioms Q473.CE74.GammaMatching.comparison
#print axioms Q473.CE74.GammaMatching.mem_matching
#print axioms Q473.CE74.GammaMatching.adjacent
#print axioms Q473.CE74.GammaMatching.order_zero
