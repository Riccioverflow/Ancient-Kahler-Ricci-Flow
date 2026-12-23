import FullKRF.BlockMarking
import FullKRF.MarkedChart

/-! # Existence of a marking induced by the full product decomposition -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open CompactBlock
variable {m : ℕ} {x : M} {a ε : ℝ}

/-- The ordering comes from a single product decomposition. This rules
out arbitrary repeated choices of the same embedded leaf. -/
inductive ProductMarking (J : TangentJ (𝓡 n) M) (m : ℕ) (κ : ℝ) :
    {H : SmoothRiemannianMetric (𝓡 n) M} → MarkedFactors H J m → Prop where
  | mk (F : AncientFlow (𝓡 n) M) (P : KahlerPresentation F J m) (nc : F.Noncollapsed κ)
      (hs : ∀ x, F.S.scalar 0 x = 1) (S : Decomposition (P.block nc hs))
      (hd : (P.block nc hs).d ≤ 2*m) (j : Fin S.count)
      (hj : ∀ i, (S.factor i).scalar ≤ (S.factor j).scalar) :
      ProductMarking J m κ
        (S.marking (P.place nc hs) hd (P.block_scalar nc hs) j hj)

theorem InKahlerModels.marking (h : InKahlerModels G J m κ) :
    ∃ D : MarkedFactors G J m, ProductMarking J m κ D := by
  obtain ⟨F,P,nc,hs,S,rfl,_,_,_,_,j,hj,_⟩ := h.decomposition
  have hd : (P.block nc hs).d ≤ 2*m := by
    change 2*P.k ≤ 2*m
    have := P.lt
    omega
  exact ⟨_,.mk F P nc hs S hd j hj⟩

theorem ProductMarking.irreducible {D : MarkedFactors G J m} (h : ProductMarking J m κ D)
    (i : Fin D.count) : NoCompactSplit (D.B i).g ∧ SimplyConnectedSpace (D.B i).X := by
  cases h with
  | mk F P nc hs S hd j hj => exact ⟨S.each i,(S.factor i).simply⟩

omit [SigmaCompactSpace M] in
theorem ModelChart.mark (C : ModelChart G J x m κ ε) :
    ∃ P : MarkedChart G J x m κ ε, P.D = C ∧ ProductMarking P.D.K m κ P.P := by
  obtain ⟨D,hD⟩ := C.model.marking
  exact ⟨⟨C,D⟩,rfl,hD⟩

omit [SigmaCompactSpace M] [T2Space M] in
theorem MarkedFactors.maximal_diameter (D : MarkedFactors G J m) :
    (D.B D.top).Small (2*m * Real.sqrt m * Real.pi) := by
  rw [← leafDiameter_maximal]
  exact (D.einstein D.top).maximal_small D.max_lower

end Paper
end AncientKRF
end
