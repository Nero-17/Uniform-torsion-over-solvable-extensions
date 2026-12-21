import Frame30

open AlgebraicGeometry
namespace Cartier473

theorem frameLayerCancel67 {R : Type*} [CommRing R] (a : R)
    (reg : Function.Injective (fun t : R => a * t)) (n : ℕ) (t : R) :
    a ^ n * t ∈ (Ideal.span {a} : Ideal R) ^ (n + 1) ↔
      t ∈ (Ideal.span {a} : Ideal R) := by
  have inj : Function.Injective (fun x : R => a ^ n * x) := by
    induction n with
    | zero =>
      intro x y h
      simpa using h
    | succ n ih =>
      intro x y h
      apply ih
      apply reg
      simpa only [pow_succ', mul_assoc] using h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    apply inj
    simpa only [pow_succ, mul_assoc] using hs
  · rintro ⟨s, rfl⟩
    exact ⟨s, by rw [pow_succ, mul_assoc]⟩

theorem frameLayers67 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X)
    {ι : Type*} (U : ι → X.affineOpens) (hx : ∀ i, x ∈ (U i).1)
    (a : ι → X.presheaf.stalk x)
    (gen : ∀ i, Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
      (I.ideal (U i)) = Ideal.span {a i})
    (reg : ∀ i, Function.Injective (fun t : X.presheaf.stalk x => a i * t))
    (N : ℕ) :
    ∃ u : ι → ι → (X.presheaf.stalk x)ˣ,
      (∀ i j, a j = a i * (u i j : X.presheaf.stalk x)) ∧
      (∀ i j k, ((u i k)⁻¹) ^ (2 * N) =
        ((u j k)⁻¹) ^ (2 * N) * ((u i j)⁻¹) ^ (2 * N)) ∧
      (∀ i j (s t : X.presheaf.stalk x),
        a j ^ (2 * N) * s - a i ^ (2 * N) * t ∈
          (Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
            (I.ideal (U i))) ^ (2 * N + 1) ↔
        (u i j : X.presheaf.stalk x) ^ (2 * N) * s - t ∈
          Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom (I.ideal (U i))) := by
  obtain ⟨u, hu, _, dual, _⟩ := frame30 I x U hx a gen reg N
  refine ⟨u, hu, dual, ?_⟩
  intro i j s t
  rw [gen i, hu i j, mul_pow, mul_assoc, ← mul_sub]
  exact frameLayerCancel67 (a i) (reg i) (2 * N) _

end Cartier473
