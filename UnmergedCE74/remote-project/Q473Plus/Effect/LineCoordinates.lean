import Q473Plus.Effect.ProjectorTransition
namespace Q473Plus.Effect.Payload
open Matrix
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

def lineMatrix (s : Fin n → M) (f : Fin n → M →ₗ[R] R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => f i (s j)

theorem dual_frame_projector (s : Fin n → M) (f : Fin n → M →ₗ[R] R)
    (faithful : ∀ a : R, (∀ x : M, a • x = 0) → a = 0)
    (reconstruct : ∀ x, ∑ i, f i x • s i = x)
    (swap : ∀ (g : M →ₗ[R] R) (x y : M), g x • y = g y • x) :
    LineProjector (lineMatrix s f) := by
  constructor
  · apply sub_eq_zero.mp
    apply faithful
    intro x
    rw [sub_smul,one_smul,Finset.sum_smul,sub_eq_zero]
    exact (Finset.sum_congr rfl (fun i _ => swap (f i) (s i) x)).trans (reconstruct x)
  · intro i j k l
    have h := congrArg (f k) (swap (f i) (s j) (s l))
    simpa only [map_smul,smul_eq_mul,lineMatrix,Matrix.of_apply] using h

def lineCoordinates (f : Fin n → M →ₗ[R] R) : M →ₗ[R] (Fin n → R) :=
  LinearMap.pi f

theorem line_range (s : Fin n → M) (f : Fin n → M →ₗ[R] R)
    (reconstruct : ∀ x, ∑ i, f i x • s i = x) :
    Function.Injective (lineCoordinates f) ∧
      LinearMap.range (lineCoordinates f) = LinearMap.range (lineMatrix s f).mulVecLin := by
  have eval (u : Fin n → R) :
      lineCoordinates f (∑ i, u i • s i) = (lineMatrix s f).mulVecLin u := by
    funext i
    change f i (∑ j, u j • s j) = ∑ j, f i (s j) * u j
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  constructor
  · intro a b h
    have e : ∀ i, f i a = f i b := congrFun h
    exact (reconstruct a).symm.trans ((Finset.sum_congr rfl (fun i _ => by rw [e i])).trans
      (reconstruct b))
  · ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨fun i => f i x, (eval _).symm.trans (congrArg (lineCoordinates f) (reconstruct x))⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,eval u⟩
end Q473Plus.Effect.Payload
