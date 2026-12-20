import AtlasSection22Clear
import AtlasSection22Encode
import AtlasSection22Cross

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4200

theorem section_seed22 {K R F : Type} [Field K] [Algebra K ℂ] [CommRing R] [IsDomain R]
    [Algebra ℂ R] [Field F] [Algebra R F] [IsFractionRing R F] {b c m r : ℕ}
    (x : Fin b → R) (full : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (z : Fin c → ℂ) (E : List (Formula K (Fin b ⊕ Fin c)))
    (rel : relations x (E.map (specializeGraphParameter z)))
    (T : Fin r → Matrix (Fin m) (Fin m) F) (P Q H : Fin r → F)
    (e : ℕ) (i : Fin r)
    (cross : ∀ j, P j * H j * (T j).det ^ e * Q i = P i * H i * Q j) :
    ∃ (d : ℕ) (u : Fin d → ℂ)
      (A B C G : Fin r → Formula K (Fin b ⊕ Fin (c+d)))
      (D : Formula K (Fin b ⊕ Fin (c+d))) (s : F),
      let y := Fin.append z u
      let L := E.map (fun q => q.relabel (Sum.map id (Fin.castAdd d)))
      let val := fun q => algebraMap R F (chartExpression x (specializeGraphParameter y q))
      s ≠ 0 ∧ (∀ q : Formula K (Fin b ⊕ Fin c), specializeGraphParameter y
        (q.relabel (Sum.map id (Fin.castAdd d))) = specializeGraphParameter z q) ∧
      relations x (L.map (specializeGraphParameter y)) ∧
      (∀ j, val (A j) = P j * s) ∧ (∀ j, val (B j) = Q j * s) ∧
      (∀ j, val (C j) = H j * s) ∧ (∀ j, val (G j) = (T j).det * s) ∧
      val D = s ∧ Query.holds id (crossFamily22 L A B C G D e i) y := by
  obtain ⟨a,ha,_,p,q,h,t,_,hp,hq,hh,ht⟩ := clearAtlasSection22 R T P Q H
  obtain ⟨d,u,A,B,C,G,D,keep,hA,hB,hC,hG,hD⟩ :=
    section_anchor_encode22 K R x full z p q h t a
  let y := Fin.append z u
  let L := E.map (fun q => q.relabel (Sum.map id (Fin.castAdd d)))
  have eq : L.map (specializeGraphParameter y) = E.map (specializeGraphParameter z) := by
    unfold L
    rw [List.map_map]
    exact List.map_congr_left (fun j _ => keep j)
  have rl : relations x (L.map (specializeGraphParameter y)) := eq.symm ▸ rel
  let φ := algebraMap R F
  have inj : Function.Injective φ := IsFractionRing.injective R F
  have nz : φ a ≠ 0 := fun ha' => ha (inj (ha'.trans (map_zero φ).symm))
  have ap := fun j => (congrArg φ (hA j)).trans (hp j)
  have aq := fun j => (congrArg φ (hB j)).trans (hq j)
  have ah := fun j => (congrArg φ (hC j)).trans (hh j)
  have at' := fun j => (congrArg φ (hG j)).trans (ht j)
  refine ⟨d,u,A,B,C,G,D,φ a,nz,keep,rl,ap,aq,ah,at',congrArg φ hD,?_⟩
  have out := (crossFamily22_iff (Ω := ℂ) y L A B C G D e i x full rl φ inj
    P Q H (fun j => (T j).det) (φ a) nz ap aq ah at' (congrArg φ hD)).mpr cross
  have self : algebraMap ℂ ℂ ∘ y = y := by funext j; simp
  rw [self] at out
  exact out

#print axioms section_seed22
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

