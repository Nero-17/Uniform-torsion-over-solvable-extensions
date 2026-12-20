import TowerVol24Rank
open Module
namespace Q473Plus.Cad

variable {D K W H R Sec : Type} [Field K] [Field W]
    [Algebra ℂ K] [Algebra K W] [Algebra ℂ W] [IsScalarTower ℂ K W]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup Sec] [Module ℂ Sec]

theorem tower_vol24_clear_range
    (b : D → W) (base : H →ₗ[ℂ] K) (t : H →ₗ[ℂ] R)
    (generic : Sec →ₗ[ℂ] W) (hg : Function.Injective generic)
    (mem : ∀ i : D, ∀ u : LinearMap.ker t, base u.val • b i ∈ LinearMap.range generic) :
    ∃ lift : D → (LinearMap.ker t) →ₗ[ℂ] Sec,
      ∀ i u, generic (lift i u) = base u.val • b i := by
  classical
  have ex : ∀ i : D, ∀ u : LinearMap.ker t, ∃ y, generic y = base u.val • b i :=
    fun i u => mem i u
  choose f hf using ex
  refine ⟨fun i => { toFun := f i, map_add' := ?_, map_smul' := ?_ }, hf⟩
  · intro u v
    apply hg
    rw [hf, map_add generic, hf, hf, Submodule.coe_add, map_add, add_smul]
  · intro c u
    apply hg
    rw [hf, RingHom.id_apply, map_smul generic, hf, Submodule.coe_smul_of_tower,
      map_smul, smul_assoc]

theorem tower_vol24_clear
    (b : D → W) (base : H →ₗ[ℂ] K) (t : H →ₗ[ℂ] R)
    (generic : Sec →ₗ[ℂ] W) (hg : Function.Injective generic)
    {I : Type} {A : I → Type} [∀ j, CommRing (A j)]
    (germ : ∀ j, A j →+* W) (frame den : I → W)
    (atlas : ∀ y : W, (∀ j, ∃ z : A j, y = frame j * germ j z) →
      y ∈ LinearMap.range generic)
    (divides : ∀ u : LinearMap.ker t, ∀ j, ∃ q : A j,
      algebraMap K W (base u.val) = den j * germ j q)
    (regular : ∀ i j, ∃ a : A j, den j * b i = frame j * germ j a) :
    ∃ lift : D → (LinearMap.ker t) →ₗ[ℂ] Sec,
      ∀ i u, generic (lift i u) = base u.val • b i := by
  apply tower_vol24_clear_range b base t generic hg
  intro i u
  apply atlas
  intro j
  obtain ⟨q,hq⟩ := divides u j
  obtain ⟨a,ha⟩ := regular i j
  refine ⟨q * a, ?_⟩
  rw [Algebra.smul_def, hq, map_mul]
  calc
    _ = germ j q * (den j * b i) := by ring
    _ = _ := by rw [ha]; ring

#print axioms tower_vol24_clear_range
#print axioms tower_vol24_clear
end Q473Plus.Cad
