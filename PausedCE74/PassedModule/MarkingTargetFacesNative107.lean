import MarkingTripleTargetNative103
import MarkingThirdFaceNative106
namespace Q473Plus.Lie.Grid.Model
open AlgebraicGeometry CategoryTheory
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

theorem marking_target_faces107 (P Q R : MarkingCharts100 F E) :
    ∃ (pq : markingTarget102 (markingProduct101 (markingProduct101 P Q) R) ⟶
          markingTarget102 (markingProduct101 P Q))
      (pr : markingTarget102 (markingProduct101 (markingProduct101 P Q) R) ⟶
          markingTarget102 (markingProduct101 P R))
      (qr : markingTarget102 (markingProduct101 (markingProduct101 P Q) R) ⟶
          markingTarget102 (markingProduct101 Q R)),
      pq = markingLeft103 (markingProduct101 P Q) R ∧
      pq ≫ markingLeft103 P Q = pr ≫ markingLeft103 P R ∧
      pq ≫ markingRight103 P Q = qr ≫ markingLeft103 Q R ∧
      pr ≫ markingRight103 P R = qr ≫ markingRight103 Q R ∧
      qr ≫ markingRight103 Q R = markingRight103 (markingProduct101 P Q) R := by
  obtain ⟨pr,hp,hr⟩ := marking_third_face106 P Q R
  obtain ⟨qr,hq,hr'⟩ := marking_triple_target103 P Q R
  exact ⟨markingLeft103 (markingProduct101 P Q) R,pr,qr,rfl,
    hp.symm,hq.symm,hr.trans hr'.symm,hr'⟩

#print axioms marking_target_faces107
end Q473Plus.Lie.Grid.Model
