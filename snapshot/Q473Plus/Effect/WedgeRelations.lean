import Q473Plus.Effect.ChartWedge
namespace Q473Plus.Effect.Payload
open Module exteriorPower Matrix LineProjector
noncomputable section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n k : ℕ}

def wedgeRelations (a : Fin k → R) (i : Fin k) : Matrix (Fin k) (Fin k) R :=
  1 - Matrix.of fun r c => ((Pi.single i 1 : Fin k → R)) r * a c

theorem wedge_presented (b : Basis (Fin n) R M) (a : Fin k → R)
    (i : Fin k) (hi : a i = 1) :
    ∃ q : (Fin k → R) →ₗ[R] ⋀[R]^n M, Function.Surjective q ∧
      LinearMap.range (wedgeRelations a i).mulVecLin = LinearMap.ker q ∧
      ∀ h, q (Pi.single h 1) = a h • ιMulti R n b := by
  let f : (Fin k → R) →ₗ[R] R := ∑ j, a j • LinearMap.proj j
  have val (v) : f v = ∑ j, a j * v j := by simp [f,LinearMap.sum_apply]
  have unit (j) : f (Pi.single j 1) = a j := by simp [val,Pi.single_apply]
  have rel (v : Fin k → R) : (wedgeRelations a i).mulVec v = v - f v • (Pi.single i 1 : Fin k → R) := by
    rw [wedgeRelations, Matrix.sub_mulVec, Matrix.one_mulVec]
    congr 1
    ext j
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,val]
    rw [mul_comm _ ((Pi.single i 1 : Fin k → R) j), Finset.mul_sum]
    simp [mul_assoc]
  refine ⟨(wedgeFrame b).toLinearMap.comp f, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨r,rfl⟩ := (wedgeFrame b).surjective y
    exact ⟨r • Pi.single i 1, by simp [unit,hi,← map_smul]⟩
  · ext v
    simp only [LinearMap.mem_ker,LinearMap.comp_apply,LinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff]
    constructor
    · rintro ⟨w,rfl⟩
      change f ((wedgeRelations a i).mulVec w) = 0
      rw [rel,map_sub,map_smul,unit,hi,smul_eq_mul,mul_one,sub_self]
    · intro h
      refine ⟨v,?_⟩
      change (wedgeRelations a i).mulVec v = v
      rw [rel,h,zero_smul,sub_zero]
  · intro h
    change wedgeFrame b (f _) = _
    rw [unit]
    rfl
variable {K ι σ : Type} [Field K] [Algebra K R] [Finite σ] [IsDomain R]
  (P : Algebra.SubmersivePresentation K R ι σ)
  (e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin n)

def chartWedgeAtlas [DecidableEq R] [Encodable K] {l : ℕ}
    (x : Fin l → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (a : Fin k → R) (i : Fin k) (hi : a i = 1) :
    {A : Matrix (Fin k) (Fin k) R //
      LineProjector A ∧ Nonempty ((⋀[R]^n (KaehlerDifferential K R)) ≃ₗ[R] LinearMap.range A.mulVecLin) ∧
      Ideal.span (Set.range fun j : surviving A => A j j) = ⊤ ∧
      ∀ j : surviving A, A j j ≠ 0} := by
  let b := chartDifferentials P e
  letI : Module.Invertible R (⋀[R]^n (KaehlerDifferential K R)) :=
    Module.Invertible.congr (wedgeFrame b)
  apply presentationAtlas x full (wedgeRelations a i)
  obtain ⟨q,s,h,_⟩ := wedge_presented b a i hi
  exact ⟨q,s,h⟩
end
end Q473Plus.Effect.Payload

