import GermLinear04

open CategoryTheory AlgebraicGeometry

namespace Cartier473

variable {P : Scheme.{0}} {K : Type} [Field K] {m : ℕ}

theorem linear05_germ_map (c : K →+* Γ(P, ⊤)) (a : Fin m → K)
    (V W : P.affineOpens) (p : P) (hp : p ∈ V.1) (hp' : p ∈ W.1)
    (x : Fin m → Γ(P, V.1)) (z : Fin m → Γ(P, W.1))
    (q : Fin m → P.presheaf.stalk p) (u v : (P.presheaf.stalk p)ˣ)
    (hx : ∀ j, (P.presheaf.germ V.1 p hp).hom (x j) = q j * ↑(u⁻¹))
    (hz : ∀ j, (P.presheaf.germ W.1 p hp').hom (z j) = q j * ↑(v⁻¹)) :
    Ideal.map (P.presheaf.germ V.1 p hp).hom (Ideal.span {realLinear c a V x}) =
      Ideal.map (P.presheaf.germ W.1 p hp').hom (Ideal.span {realLinear c a W z}) := by
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  have h := germLinear04_transition c a V W p hp hp' x z q u v hx hz
  have h' := germLinear04_transition c a W V p hp' hp z x q v u hz hx
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro t ht
    exact Ideal.mem_span_singleton.mpr ⟨↑(v * u⁻¹), (Set.mem_singleton_iff.mp ht).trans h⟩
  · apply Ideal.span_le.mpr
    intro t ht
    exact Ideal.mem_span_singleton.mpr ⟨↑(u * v⁻¹), (Set.mem_singleton_iff.mp ht).trans h'⟩

/-- Any two choices of a chart through each point give the same family
of stalk ideals, including choices on a redundant cover. -/
theorem linear05_choice {ι : Type*} (c : K →+* Γ(P, ⊤)) (a : Fin m → K)
    (V : ι → P.affineOpens) (x : ∀ i, Fin m → Γ(P, (V i).1))
    (q : ∀ p : P, Fin m → P.presheaf.stalk p)
    (norm : ∀ (p : P) i (h : p ∈ (V i).1), ∃ u : (P.presheaf.stalk p)ˣ,
      ∀ j, (P.presheaf.germ (V i).1 p h).hom (x i j) = q p j * ↑(u⁻¹))
    (f g : P → ι) (hf : ∀ p, p ∈ (V (f p)).1) (hg : ∀ p, p ∈ (V (g p)).1) :
    (fun p : P => Ideal.map (P.presheaf.germ (V (f p)).1 p (hf p)).hom
      (Ideal.span {realLinear c a (V (f p)) (x (f p))})) =
    (fun p : P => Ideal.map (P.presheaf.germ (V (g p)).1 p (hg p)).hom
      (Ideal.span {realLinear c a (V (g p)) (x (g p))})) := by
  funext p
  obtain ⟨u, hu⟩ := norm p (f p) (hf p)
  obtain ⟨v, hv⟩ := norm p (g p) (hg p)
  exact linear05_germ_map c a (V (f p)) (V (g p)) p (hf p) (hg p)
    (x (f p)) (x (g p)) (q p) u v hu hv

end Cartier473
