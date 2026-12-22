import Q473Plus.Effect.LocalAltExt
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Opposite Module
noncomputable section
variable {X : Scheme.{0}} {M L : X.Modules} {n : ℕ}
set_option maxHeartbeats 1300000
theorem alternating_scalar_bijective
    (w : AlternatingSections M L n)
    (hw : ∀ (N : X.Modules) (b : AlternatingSections M N n),
      ∃! h : L ⟶ N, ∀ U v, h.app U (w.value U v) = b.value U v)
    (V : X.Opens)
    (s : Fin n → Γ(M,V)) (b : ∀ U : X.Opens, U ≤ V → Basis (Fin n) Γ(X,U) Γ(M,U))
    (hb : ∀ U (g : U ≤ V) i, b U g i = M.presheaf.map (homOfLE g).op (s i)) :
    ∀ U (g : U ≤ V), Function.Bijective (fun r : Γ(X,U) =>
      r • L.presheaf.map (homOfLE g).op (w.value V s)) := by
  have res {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (a : Fin n) :
      M.presheaf.map i.op (b U g a) = b W (i.le.trans g) a := by
    rw [hb,hb,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
    rfl
  have nat {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (v : Fin n → Γ(M,U)) :
      X.presheaf.map i.op ((b U g).det v) =
        (b W (i.le.trans g)).det (fun a => M.presheaf.map i.op (v a)) := by
    rw [Basis.det_apply,Basis.det_apply]
    change (X.presheaf.map i.op).hom _ = _
    rw [RingHom.map_det]
    congr 1
    ext k j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Basis.toMatrix_apply]
    let c := b W (i.le.trans g)
    have eq := congrArg (M.presheaf.map i.op) ((b U g).sum_repr (v j))
    rw [map_sum] at eq
    have sm (a : Fin n) (r : Γ(X,U)) : M.presheaf.map i.op (r • b U g a) =
        X.presheaf.map i.op r • c a := by
      rw [← show M.presheaf.map i.op (b U g a) = c a from res g i a]
      exact (underlyingModule M).map_smul _ _ _
    simp only [sm] at eq
    rw [← eq]
    change _ = c.repr _ k
    simp [map_sum,Basis.repr_self,Finsupp.single_apply]
  obtain ⟨f,hf,ev⟩ := local_alternating w hw V (fun U g => (b U g).det) nat
  let t := fun U g => w.value U (b U g)
  have ht (U : X.Opens) (g : U ≤ V) : L.presheaf.map (homOfLE g).op (w.value V s) = t U g := by
    rw [w.restrict,← funext (hb U g)]
  let p := fun U g => (f U g).smulRight (t U g)
  have left : ∀ W (g : W ≤ V) x, p W g x = x := by
    apply local_alt_ext w hw V p
    · intro U W g i x
      change L.presheaf.map i.op (f U g x • t U g) = f W _ (L.presheaf.map i.op x) • t W _
      rw [← hf g i,← ht,← ht]
      have he : L.presheaf.map i.op (L.presheaf.map (homOfLE g).op (w.value V s)) =
          L.presheaf.map (homOfLE (i.le.trans g)).op (w.value V s) := by
        rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
        rfl
      rw [← he]
      exact (underlyingModule L).map_smul _ _ _
    · intro W g v
      have eq : (p W g).compAlternatingMap (w.value W) = w.value W := by
        have he : (p W g).compAlternatingMap (w.value W) (b W g) = w.value W (b W g) := by
          change f W g (w.value W (b W g)) • t W g = t W g
          rw [ev,Basis.det_self,one_smul]
        refine Basis.ext_alternating (b W g) fun i hi => ?_
        let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
        change (p W g).compAlternatingMap (w.value W) (b W g ∘ σ) = w.value W (b W g ∘ σ)
        rw [AlternatingMap.map_perm,AlternatingMap.map_perm,he]
      exact DFunLike.congr_fun eq v
  intro U g
  rw [ht]
  apply Function.bijective_iff_has_inverse.mpr
  exact ⟨f U g,fun r => by dsimp only [t]; rw [map_smul,ev,Basis.det_self,smul_eq_mul,mul_one],fun x => left U g x⟩
end
end Q473Plus.Effect.Payload
