import KRFAdvanced.Ricci
import KRFEternal.Bisection
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Defs

/-! # Real Ricci flow data and the complex sectional curvature condition in Section 2 -/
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
open DifferentialGeometry.Geometry.Operator
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Complex sectional curvature, with no constraint on the pair of complex vectors.
A pair of real vectors encodes its real and imaginary parts. -/
def PIC2 (T : V → V → V → V → ℝ) : Prop :=
  ∀ u v : V × V, ∃ r : ℝ, 0 ≤ r ∧ extendCurvature T u v (starVec u) (starVec v) = r

theorem PIC2.bisectional {T : V → V → V → V → ℝ} (h : PIC2 T)
    (L : V →ₗ[ℝ] V) : ComplexBK T L := by
  intro u v _ _
  simpa only [starVec,neg_neg,Prod.mk.eta] using h u (starVec v)

theorem PIC2.plane {T : V → V → V → V → ℝ} (h : PIC2 T)
    (ha : IsAlgCurvForm T) (x y : V) : 0 ≤ T x y x y := by
  have h₁ (b d e : V) : T 0 b d e = 0 := by
    have hh := ha.add_left 0 0 b d e
    rw [add_zero] at hh
    linarith
  have h₂ (a d e : V) : T a 0 d e = 0 := by rw [ha.anti_first,h₁,neg_zero]
  have h₃ (a b e : V) : T a b 0 e = 0 := by rw [ha.pair_swap,h₁]
  have h₄ (a b d : V) : T a b d 0 = 0 := by rw [ha.pair_swap,h₂]
  obtain ⟨r,hr,he⟩ := h (x,0) (y,0)
  have hh := congrArg Complex.re he
  simp [extendCurvature,extendPair,starVec,h₁,h₂,h₃,h₄] at hh
  exact hh.symm ▸ hr

/-- Revised Definition 2.1(iii). -/
def WeakPIC2 (F : AncientFlow (𝓡 n) M) : Prop :=
  ∀ t ≤ 0, ∀ x, PIC2 (paperRm (F.S.metric t) x)

/-- Revised Definition 2.1(iv), using the scalar test on balls of 2.1(ii). -/
structure RealKappa (F : AncientFlow (𝓡 n) M) (κ : ℝ) : Prop where
  pic : WeakPIC2 F
  bounded : F.UniformCurvature
  nc : F.Noncollapsed κ

/-- Normalization is part of revised Definition 2.2. -/
structure RicciShrinker (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n,M;ℝ⟯) : Prop where
  complete : RiemannianMetricComplete g
  equation : gradientRicciSoliton g f 1
  normalized : ∀ x, metricScalarAt g x + normGradSqFun g f x = f x

theorem typeI_uniform (ht : F.IsTypeI) : F.UniformCurvature := by
  obtain ⟨C,hC,h⟩ := ht
  exact ⟨C,hC.le,fun t ht x => (h t ht x).trans
    (div_le_self hC.le (le_add_of_nonneg_right (abs_nonneg t)))⟩

theorem realKappa_of_typeI (h : WeakPIC2 F) (hi : F.IsTypeI) (nc : F.Noncollapsed κ) :
    RealKappa F κ := ⟨h,typeI_uniform hi,nc⟩

theorem WeakPIC2.bk (h : WeakPIC2 F) (J : TangentJ (𝓡 n) M) : F.HasBK J :=
  fun t ht x => (h t ht x).bisectional (J x)

theorem WeakPIC2.sectional (h : WeakPIC2 F) (ht : t ≤ 0) (x : M)
    (v w : TangentSpace (𝓡 n) x) : 0 ≤ paperRm (F.S.metric t) x v w v w :=
  (h t ht x).plane (Eternal.algebraic _ _) v w

end Paper
end AncientKRF
end
