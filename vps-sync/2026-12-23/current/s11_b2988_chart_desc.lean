import Mathlib

namespace Q473.Chart2988

theorem descend
    {K L A F T M U : Type*} [Field K] [Infinite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [CommRing A] [Algebra K A]
    [Group F] [Nonempty T] [MulAction F T] [MulAction F M] [MulAction F U]
    [MulAction (L ≃ₐ[K] L) T] [MulAction (L ≃ₐ[K] L) M] [MulAction (L ≃ₐ[K] L) U]
    (torsor : ∀ t s : T, ∃! g : F, g • t = s)
    (_comm : ∀ (g : F) (σ : L ≃ₐ[K] L) (t : T), g • (σ • t) = σ • (g • t))
    (m : T → M) (u : T → U) (q : M → U → (A →ₐ[K] L))
    (mf : ∀ (g : F) t, m (g • t) = g • m t)
    (uf : ∀ (g : F) t, u (g • t) = g • u t)
    (mg : ∀ (σ : L ≃ₐ[K] L) t, m (σ • t) = σ • m t)
    (ug : ∀ (σ : L ≃ₐ[K] L) t, u (σ • t) = σ • u t)
    (diag : ∀ (g : F) x y, q (g • x) (g • y) = q x y)
    (gal : ∀ (σ : L ≃ₐ[K] L) x y a, q (σ • x) (σ • y) a = σ (q x y a)) :
    ∃! p : A →ₐ[K] K, ∀ t a, algebraMap K L (p a) = q (m t) (u t) a := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  let v := q (m t₀) (u t₀)
  have same (t : T) : q (m t) (u t) = v := by
    obtain ⟨g,hg⟩ := (torsor t₀ t).exists
    rw [← hg, mf, uf, diag]
  have fixed (a : A) (σ : L ≃ₐ[K] L) : σ (v a) = v a := by
    have h := DFunLike.congr_fun (same (σ • t₀)) a
    rw [mg, ug, gal] at h
    exact h
  have existsValue (a : A) : ∃ k : K, algebraMap K L k = v a :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (v a)).mpr (fixed a)
  choose value hv using existsValue
  have inj := (algebraMap K L).injective
  let p : A →ₐ[K] K := {
    toFun := value
    map_zero' := inj (by rw [hv, map_zero, map_zero])
    map_one' := inj (by rw [hv, map_one, map_one])
    map_add' := fun a b => inj (by rw [hv, map_add, map_add, hv, hv])
    map_mul' := fun a b => inj (by rw [hv, map_mul, map_mul, hv, hv])
    commutes' := fun k => inj (by rw [hv, v.commutes, Algebra.algebraMap_self_apply]) }
  refine ⟨p, ?_, ?_⟩
  · intro t a
    rw [same t]
    exact hv a
  · intro p' hp'
    apply AlgHom.ext
    intro a
    exact inj ((hp' t₀ a).trans (hv a).symm)

#print axioms descend
end Q473.Chart2988
