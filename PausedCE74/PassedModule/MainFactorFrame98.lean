import MainFactorRestrict98
import RankUnit
namespace Cartier473
theorem factorFrame98 {R S : Type} [CommRing R] [CommRing S]
    (I J : Ideal R) (a b c u : R) (eq : I * J = Ideal.span {a})
    (hb : b ∈ I) (hc : c ∈ J) (hu : b * c = a * u) (r : R →+* S)
    (unit : IsUnit (r u)) (reg : Function.Injective (fun z : S => r a * z)) :
    ∃ e : S ≃ₗ[S] Ideal.map r I, (∀ t, (e t : S) = r b * t) ∧
      ∀ z : S, z ∈ Ideal.map r I ↔ ∃! t : S, r b * t = z := by
  obtain ⟨gen,inj⟩ := factorRestrict98 I J a b c u eq hb hc hu r unit reg
  obtain ⟨e,he⟩ := regularIdealFrame (Ideal.map r I) (r b) gen inj
  refine ⟨e,he,?_⟩
  intro z
  rw [gen,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,ht.symm,fun w hw => inj (hw.trans ht)⟩
  · rintro ⟨t,ht,_⟩
    exact ⟨t,ht.symm⟩
#print axioms factorFrame98
end Cartier473
