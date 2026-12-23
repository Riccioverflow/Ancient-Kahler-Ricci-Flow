import FullKRF.ProductMarking

/-! # An explicit product in terms of its smooth projections -/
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

open CompactBlock Whole
namespace MarkedFactors
variable {m : ℕ}
omit [SigmaCompactSpace M] [T2Space M]

def proj (D : MarkedFactors G J m) (i : Fin D.count) (x : M) :=
  ((D.B i).e.symm x).1

theorem proj_smooth (D : MarkedFactors G J m) (i : Fin D.count) :
    ContMDiff (𝓡 n) (𝓡 (D.B i).d) ∞ (D.proj i) :=
  contMDiff_fst.comp (D.B i).e.symm.contMDiff

def part (D : MarkedFactors G J m) (i : Fin D.count) (x : M) (v w : TangentSpace (𝓡 n) x) :=
  (D.B i).g.inner (D.proj i x) (mfderiv (𝓡 n) (𝓡 (D.B i).d) (D.proj i) x v)
    (mfderiv (𝓡 n) (𝓡 (D.B i).d) (D.proj i) x w)

/-- The global product in projection form. Smoothness of its inverse is
expressed by testing maps into the product on their components. -/
structure Coordinates (D : MarkedFactors G J m) (l : ℕ) where
  pos : 0 < l
  dimension : (∑ i, (D.B i).d) + 2*l = n
  z : M → CSpace l
  smooth : ContMDiff (𝓡 n) 𝓘(ℝ,CSpace l) ∞ z
  unique : ∀ x y, z x = z y → (∀ i, D.proj i x = D.proj i y) → x = y
  onto : ∀ (a : ∀ i, (D.B i).X) (u : CSpace l), ∃ x, z x = u ∧ ∀ i, D.proj i x = a i
  assemble : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y] {I : ModelWithCorners ℝ E E}
    {f : Y → M} {U : Set Y}, ContMDiffOn I 𝓘(ℝ,CSpace l) ∞ (z ∘ f) U →
    (∀ i, ContMDiffOn I (𝓡 (D.B i).d) ∞ (D.proj i ∘ f) U) → ContMDiffOn I (𝓡 n) ∞ f U
  metric : ∀ x v w, G.inner x v w = (∑ i, D.part i x v w) + euclideanMetric.inner (z x)
    (mfderiv (𝓡 n) 𝓘(ℝ,CSpace l) z x v) (mfderiv (𝓡 n) 𝓘(ℝ,CSpace l) z x w)
  compact_complex : ∀ i x v, mfderiv (𝓡 n) (𝓡 (D.B i).d) (D.proj i) x (J x v) =
    D.K i (D.proj i x) (mfderiv (𝓡 n) (𝓡 (D.B i).d) (D.proj i) x v)
  flat_complex : ∀ x v, mfderiv (𝓡 n) 𝓘(ℝ,CSpace l) z x (J x v) =
    Complex.I • (show CSpace l from mfderiv (𝓡 n) 𝓘(ℝ,CSpace l) z x v)

end MarkedFactors


end Paper
end AncientKRF
end
