import TowerCad20Coeff
import TowerCad20Transfer

namespace Q473Plus.Cad
open MvPolynomial

theorem cad2915_no_dense_lifts
    {K L S B ι : Type} [Field K] [Field L] [Algebra K L] [NumberField L]
    [CommRing S] [IsDomain S] [Algebra L S]
    (lang : cadProjectiveLang) (basis : Module.Basis ι K L)
    (P : Submodule K (B → K)) (s : Set B)
    (hdense : ∀ g ∈ P, (∀ x ∈ s, g x = 0) → ∀ x, g x = 0)
    (y : B → S →ₐ[L] L)
    (sep : ∀ a : S, (∀ x, y x a = 0) → a = 0)
    (span : ∀ a : S, (fun x => y x a) ∈ Submodule.span L
      ((fun g : B → K => fun x => algebraMap K L (g x)) '' (P : Set (B → K))))
    {N : ℕ} (I : Ideal (MvPolynomial (Fin (N+1)) L)) [I.IsPrime]
    (hom : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (b : Fin (N+1)) (hb : X b ∉ I)
    (n m : ℕ) (hn : 0 < n) (indices : Fin n → Fin (N+1))
    (ht : IsTranscendenceBasis L (fun j => cadProjectiveCoordinates I b hb (indices j)))
    (v : CadForm L (cadProjectiveField I) n m) (hv : v ≠ 0)
    (hs : cadTwistedLocal (cadProjectiveCoordinates I b hb) v)
    (z : Fin (N+1) → S)
    (dom : ∀ (G : MvPolynomial (Fin (N+1)) L) (e : ℕ), G.IsHomogeneous e →
      (aeval z G = 0 ↔ G ∈ I))
    (d : S) (hd : d ≠ 0)
    (image : ∀ x ∈ s, y x d ≠ 0 →
      (fun j => y x (z j)) ≠ 0 ∧ ∀ p ∈ I, aeval (fun j => y x (z j)) p = 0) :
    False := by
  have hbase := cad_projective_coordinates_base I b hb
  have hne : cadProjectiveCoordinates I b hb b ≠ 0 := hbase.symm ▸ one_ne_zero
  have gt := cad_general_of_twisted_section (cadProjectiveCoordinates I b hb)
    b hne indices (by simpa only [hbase, div_one] using ht) v hv hs
  obtain ⟨G, e, he, hG, van⟩ := lang L N I hom ⟨b, hb⟩ n hn gt
  apply mul_ne_zero hd (mt (dom G e he).mp hG)
  apply sep
  apply density_of_extension_span basis s P hdense _ (span (d * aeval z G))
  intro x hx
  rw [map_mul]
  by_cases h : y x d = 0
  · rw [h, zero_mul]
  have eval : ∀ p : MvPolynomial (Fin (N+1)) L,
      y x (aeval z p) = aeval (fun j => y x (z j)) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, AlgHom.commutes]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, aeval_X, hp]
  rw [eval, van _ (image x hx h), mul_zero]

end Q473Plus.Cad
