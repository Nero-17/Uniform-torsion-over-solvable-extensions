import Mathlib

namespace Q473.S082215

variable {σ R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

def words (b : L → L → L) (xs : List L) : ℕ → List L
  | 0 => xs
  | n+1 =>
    let ys := words b xs n
    ys.flatMap fun x => ys.map (b x)

def derived (B : L →ₗ[R] L →ₗ[R] L) (M : Submodule R L) : ℕ → Submodule R L
  | 0 => M
  | n+1 =>
    let D := derived B M n
    Submodule.span R {z | ∃ x ∈ D, ∃ y ∈ D, B x y = z}

theorem generates (B : L →ₗ[R] L →ₗ[R] L) (xs : List L) (n : ℕ) :
    derived B (Submodule.span R {x | x ∈ xs}) n =
      Submodule.span R {x | x ∈ words (fun a b => B a b) xs n} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [derived, ih]
    let ys := words (fun a b => B a b) xs n
    let S : Set L := {x | x ∈ ys}
    let T := Submodule.span R {z | z ∈ ys.flatMap (fun x => ys.map (fun y => B x y))}
    have pair : ∀ x ∈ S, ∀ y ∈ S, B x y ∈ T := by
      intro x hx y hy
      apply Submodule.subset_span
      exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro z ⟨x, hx, y, hy, rfl⟩
      have left : Submodule.span R S ≤ T.comap (B.flip y) := by
        apply Submodule.span_le.mpr
        intro a ha
        have right : Submodule.span R S ≤ T.comap (B a) :=
          Submodule.span_le.mpr (fun c hc => pair a ha c hc)
        exact right hy
      exact left hx
    · apply Submodule.span_le.mpr
      intro z hz
      change z ∈ ys.flatMap (fun x => ys.map (fun y => B x y)) at hz
      obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact Submodule.subset_span ⟨x, Submodule.subset_span hx, y, Submodule.subset_span hy, rfl⟩

theorem equations (B : L →ₗ[R] L →ₗ[R] L) (xs : List L) (n : ℕ)
    {d : ℕ} (act : L →ₗ[R] (Fin d → R)) (p : L → Fin d → MvPolynomial σ ℤ)
    (eval : MvPolynomial σ ℤ →+* R)
    (coord : ∀ x i, eval (p x i) = act x i) :
    (∀ f ∈ (words (fun a b => B a b) xs n).flatMap
      (fun x => (Finset.univ : Finset (Fin d)).toList.map (p x)), eval f = 0) ↔
    ∀ x ∈ derived B (Submodule.span R {x | x ∈ xs}) n, act x = 0 := by
  rw [generates]
  constructor
  · intro h
    have inc : Submodule.span R {x | x ∈ words (fun a b => B a b) xs n} ≤
        LinearMap.ker act := by
      apply Submodule.span_le.mpr
      intro x hx
      apply LinearMap.mem_ker.mpr
      funext i
      rw [← coord]
      exact h _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩)
    exact fun x hx => LinearMap.mem_ker.mp (inc hx)
  · intro h f hf
    obtain ⟨x, hx, hg⟩ := List.mem_flatMap.mp hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    rw [coord, h x (Submodule.subset_span hx)]
    rfl

end Q473.S082215
