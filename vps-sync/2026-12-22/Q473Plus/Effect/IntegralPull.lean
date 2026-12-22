import Q473Plus.Effect.FourRep
import Q473Plus.Effect.FourAdjoint
namespace Q473Plus.Effect.RankTables
open Matrix Module Q473Plus.Effect.Coleman
variable {E Γ R V : Type} [Ring E] [StarRing E] [Ring R] [StarRing R]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
omit [StarRing R] in
theorem common_multiple (L : Subring R) (rat : ∀ x : R, ∃ n : ℕ, 0 < n ∧ n • x ∈ L)
    (s : Finset R) : ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, n • x ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n,hn,h⟩ := ih
    obtain ⟨m,hm,t⟩ := rat a
    refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [mul_smul]; exact L.nsmul_mem t n
    · rw [Nat.mul_comm,mul_smul]; exact L.nsmul_mem (h x hx) m

theorem integral_pull (γ : Γ → E ≃+* E) (gadj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) (rat : ∀ x : R, ∃ n : ℕ, 0 < n ∧ n • x ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R) (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (B : invariantRing γ) (M : Matrix (Fin 4) (Fin 4) R) (h : (rep M).det = 1)
    (pull : ι B = Mᴴ*M) :
    ∃ (n : ℕ) (U : invariantRing γ), 0 < n ∧ (rep (ι U)).det ≠ 0 ∧
      star U.val * U.val = (n^2 : ℕ) • B.val := by
  classical
  obtain ⟨n,hn,hs⟩ := common_multiple L rat (Finset.univ.image
    (fun p : Fin 4 × Fin 4 => M p.1 p.2))
  obtain ⟨U,hU⟩ := lift (n • M) (fun i j => hs _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))
  refine ⟨n,U,hn,?_,?_⟩
  · rw [hU,map_nsmul,← Nat.cast_smul_eq_nsmul ℚ,LinearMap.det_smul,h]
    positivity
  · let D : invariantRing γ := ⟨star U.val,fun a => by rw [gadj, U.property a]⟩
    have eq : D*U = (n^2 : ℕ) • B := by
      apply inj
      rw [map_mul,map_nsmul,invol U D rfl,hU,pull,Matrix.conjTranspose_smul,
        star_trivial,smul_mul_assoc,mul_smul_comm,← mul_smul,pow_two]
    exact congrArg Subtype.val eq
end Q473Plus.Effect.RankTables
