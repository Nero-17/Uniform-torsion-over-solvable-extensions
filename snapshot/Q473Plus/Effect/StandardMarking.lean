import Mathlib
import Q473Plus.Effect.SymplecticPlane
namespace Q473Plus.Effect.RankTables
open Module
variable {R M : Type} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

def standardPair {n : ℕ} (v w : Fin n → R × R) :=
  ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1)

theorem unit_pair (b : M →ₗ[R] M →ₗ[R] R) (nd : ∀ z, (∀ w, b w z = 0) → z = 0)
    (pos : 0 < finrank R M) : ∃ x y, b x y = 1 := by
  let B := finBasis R M
  letI : Finite M := Finite.of_injective _ B.equivFun.injective
  let f := fun y => B.toDualEquiv.symm (b.flip y)
  have inj : Function.Injective f := by
    intro x y h
    have e : b.flip x = b.flip y := B.toDualEquiv.symm.injective h
    apply sub_eq_zero.mp
    apply nd
    intro w
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun e w)
  let i : Fin (finrank R M) := ⟨0,pos⟩
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj (B.toDualEquiv.symm (B.coord i))
  have e : b.flip y = B.coord i := B.toDualEquiv.symm.injective hy
  exact ⟨B i,y,(DFunLike.congr_fun e (B i)).trans (by simp)⟩

def splitHead (R : Type) [CommRing R] (n : ℕ) :
    (Fin (n+1) → R × R) ≃ₗ[R] (R × R) × (Fin n → R × R) where
  toFun u := (u 0,fun i => u i.succ)
  invFun u := Fin.cons u.1 u.2
  left_inv u := by ext i <;> cases i using Fin.cases <;> simp
  right_inv u := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 1200000 in
theorem standard_marking (n : ℕ) (b : M →ₗ[R] M →ₗ[R] R)
    (alt : ∀ t, b t t = 0) (nd : ∀ z, (∀ w, b w z = 0) → z = 0)
    (dim : finrank R M = 2*n) :
    ∃ e : (Fin n → R × R) ≃ₗ[R] M, ∀ v w, b (e v) (e w) = standardPair v w := by
  induction n generalizing M with
  | zero =>
    haveI : IsEmpty (Fin (finrank R M)) := by rw [dim]; exact inferInstanceAs (IsEmpty (Fin 0))
    haveI : Subsingleton M := (finBasis R M).equivFun.injective.subsingleton
    refine ⟨LinearEquiv.ofSubsingleton _ _,fun v w => ?_⟩
    simp [Subsingleton.elim w v,alt,standardPair]
  | succ n ih =>
    obtain ⟨x,y,h⟩ := unit_pair b nd (by omega)
    let S := planePerp b x y
    let E : M ≃ₗ[R] (R × R) × ↥S := planeSplit b alt x y h
    letI : Module.Projective R ((R × R) × ↥S) := Module.Projective.of_equiv E
    letI : Module.Projective R ↥S := Module.Projective.of_split
      (LinearMap.inr R (R × R) ↥S) (LinearMap.snd R (R × R) ↥S) rfl
    letI : Module.Finite R ((R × R) × ↥S) := Module.Finite.of_surjective E.toLinearMap E.surjective
    letI : Module.Finite R ↥S := Module.Finite.of_surjective (LinearMap.snd R (R × R) ↥S)
      (fun z => ⟨(0,z),rfl⟩)
    letI : Module.Free R ↥S := Module.free_of_flat_of_isLocalRing
    have dr := E.finrank_eq
    rw [finrank_prod,finrank_prod,finrank_self] at dr
    let c := b.compl₁₂ S.subtype S.subtype
    obtain ⟨a,ha⟩ := ih c (fun z => alt z.val) (planePerp_nd b alt nd x y h) (by omega)
    let F := (splitHead R n).trans ((LinearEquiv.refl R (R × R)).prodCongr a)
    refine ⟨F.trans E.symm,fun v w => ?_⟩
    change b (E.symm (F v)) (E.symm (F w)) = _
    rw [planeSplit_pair b alt x y h]
    unfold standardPair
    rw [Fin.sum_univ_succ]
    exact congrArg (_ + ·) (ha (fun i => v i.succ) (fun i => w i.succ))
end Q473Plus.Effect.RankTables
