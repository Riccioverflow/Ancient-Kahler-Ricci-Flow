import KRFExperiment.Noncollapse
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs

/-!
# Revised Definitions 2.1(i), (ii) and 3.1

Positive times are unused. The complex structure is fixed in time. The
equation is imposed up to the terminal time with a one-sided derivative.
The underlying family and its curvature tensors are those of DifferentialGeometry.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]

/-- Joint smoothness of the covariant metric tensor, including the final slice. -/
def JointSmooth {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (S : SolutionFamily (I := I) (M := M))
    (D : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M => (⟨q.2, (S.metric q.1).inner q.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (D ×ˢ (Set.univ : Set M))

structure AncientFlow (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] where
  S : SolutionFamily (I := I) (M := M)
  complete : ∀ t ≤ 0, RiemannianMetricComplete (S.metric t)
  smooth : JointSmooth S (Set.Iic 0)
  equation : ∀ t ≤ 0, ∀ (x : M) (u v : TangentSpace I x),
    HasDerivWithinAt (fun s => (S.metric s).inner x u v)
      (-2 * metricRicciAt (S.metric t) x (vec2 u v)) (Set.Iic 0) t

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

namespace AncientFlow
variable (F : AncientFlow I M)

def IsTypeI : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t ≤ 0, ∀ x, rmNorm (F.S.metric t) x ≤ C / (1 + |t|)

def Noncollapsed (κ : ℝ) : Prop :=
  ∀ t ≤ 0, SliceNoncollapsed (F.S.metric t) κ

def UniformCurvature : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ 0, ∀ x, rmNorm (F.S.metric t) x ≤ B

def Kahler (J : TangentJ I M) : Prop :=
  ∀ t ≤ 0, IsKahler (F.S.metric t) J

def HasBK (J : TangentJ I M) : Prop :=
  ∀ t ≤ 0, ∀ x, BKAt (F.S.metric t) J x

/-- The dimension is read from the model space. No Type I decay is assumed. -/
structure KappaSolution (J : TangentJ I M) (κ : ℝ) : Prop where
  kahler : F.Kahler J
  bk : F.HasBK J
  bounded : F.UniformCurvature
  nc : F.Noncollapsed κ

variable {F} {J : TangentJ I M} {κ : ℝ}
variable [I.Boundaryless] [BoundarylessManifold I M]

theorem curvature (hk : F.Kahler J) (hb : F.HasBK J) {t : ℝ} (ht : t ≤ 0) (x : M) :
    0 ≤ F.S.scalar t x ∧
    rmNorm (F.S.metric t) x ≤ 2 * (Module.finrank ℝ E : ℝ)^2 * F.S.scalar t x :=
  pointwise_pinching (hk t ht) x (hb t ht x)

theorem KappaSolution.curvature (h : F.KappaSolution J κ) {t : ℝ} (ht : t ≤ 0) (x : M) :
    0 ≤ F.S.scalar t x ∧
    rmNorm (F.S.metric t) x ≤ 2 * (Module.finrank ℝ E : ℝ)^2 * F.S.scalar t x :=
  AncientFlow.curvature h.kahler h.bk ht x

end AncientFlow
end AncientKRF
end
