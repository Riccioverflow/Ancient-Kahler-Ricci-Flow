import FullKRF.ModelSolution
import KRFRank.KappaFactors
import KRFRank.IrreducibleSlice

/-! # Compact factors of arbitrary scalar-one Kähler models -/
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

open TwoPlanes Symmetry Whole
variable {m : ℕ}

/-- All positive-dimensional compact factors in the argument carry
their entire Kähler flow. Their noncollapse constants can vary. -/
structure CompactBlock where
  d : ℕ
  [nz : NeZero d]
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [smooth : IsManifold (𝓡 d) ∞ X]
  [sep : T2Space X]
  [sigma : SigmaCompactSpace X]
  [compact : CompactSpace X]
  [conn : ConnectedSpace X]
  F : AncientFlow (𝓡 d) X
  J : TangentJ (𝓡 d) X
  c : ℝ
  sol : F.KappaSolution J c

attribute [instance] CompactBlock.nz CompactBlock.top CompactBlock.charts CompactBlock.smooth
  CompactBlock.sep CompactBlock.sigma CompactBlock.compact CompactBlock.conn

theorem KahlerPresentation.factor_bk (P : KahlerPresentation F J m) :
    P.A.flow.HasBK P.A.complex := by
  intro t ht x
  exact CurvatureTrace.bisectional (nabla_zero P.A.symmetric t ht)
    (AffineEvolution.nonneg P.A.canonical t ht x) (P.A.symmetric.2.2.1 t ht)

def KahlerPresentation.block (P : KahlerPresentation F J m) (nc : F.Noncollapsed κ)
    (h : ∀ x, F.S.scalar 0 x = 1) : CompactBlock.{u} where
  d := 2*P.k
  nz := ⟨by have := P.pos h; omega⟩
  X := P.A.X
  F := P.A.flow
  J := P.A.complex
  c := κ / Factor.unitVol (2*(m-P.k))
  sol := KahlerData.solution ⟨P.A.symmetric.2.2.1,P.factor_bk,P.noncollapsed nc⟩

namespace CompactBlock

variable (A : CompactBlock.{u})

abbrev g := A.F.S.metric 0

theorem simply : SimplyConnectedSpace A.X := A.sol.simply_of_compact

theorem symmetric : CompactHermitianSymmetric A.F A.J := A.sol.theorem_3_3_compact

theorem even : Even A.d := by
  let x : A.X := Classical.arbitrary _
  let T : EuclideanSpace ℝ (Fin A.d) →ₗ[ℝ] EuclideanSpace ℝ (Fin A.d) := A.J x
  have h := Sphere.even_of_complex T ((A.sol.kahler 0 le_rfl).square x)
  simpa only [finrank_euclideanSpace_fin] using h

def scalar := metricScalarAt A.g (Classical.arbitrary A.X)

theorem constant (x : A.X) : metricScalarAt A.g x = A.scalar :=
  (symmetry_of_hermitian A.symmetric le_rfl).scalar x _

theorem einstein (h : NoCompactSplit A.g) :
    0 < A.scalar ∧ Einstein A.g (A.scalar / A.d) := by
  let : SimplyConnectedSpace A.X := A.simply
  obtain ⟨c,hc⟩ := h.einstein (A.sol.kahler 0 le_rfl) (A.sol.bk 0 le_rfl)
    (fun x y => (A.constant x).trans (A.constant y).symm)
  have hp := hc.positive (A.sol.compact_ricci_positive 0 le_rfl)
  have hd : 0 < (A.d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have he : A.scalar = A.d * c := hc.scalar_value _
  rw [he,mul_div_cancel_left₀ _ hd.ne']
  exact ⟨mul_pos hd hp,hc⟩

end CompactBlock

end Paper
end AncientKRF
end
