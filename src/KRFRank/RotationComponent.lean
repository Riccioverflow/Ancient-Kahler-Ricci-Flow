import KRFRank.FixedDeficit
import KRFRank.FixedGeodesy
import KRFRank.FieldFlow

/-! # The soliton isometries preserve the complex structure and induce metrics on their fixed components -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {L : List ℝ} {h : StrictShrinker G J f}

open Finset
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "Rk" => Module.finrank ℝ Eu
local notation "Tw" => TangentSpace I₁
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace


open Sphere.Dolbeault

omit [ConnectedSpace M] [SigmaCompactSpace M] [NeZero n] [CompactSpace M] in
theorem StrictShrinker.hol_field (h : StrictShrinker G J f) :
    HolField G J (gradG G f) := by
  intro x v
  rw [shift_gradient h.soliton,shift_gradient h.soliton,map_sub,map_smul,
    Harnack.Steady.commute h.kahler]

omit [ConnectedSpace M] [SigmaCompactSpace M] [NeZero n] in
theorem StrictShrinker.action_complex (h : StrictShrinker G J f) (t : ℝ) (x : M) (v : Tw x) :
    mfderiv I₁ I₁ (action h.kahler f t) x (J x v) =
      J (action h.kahler f t x) (mfderiv I₁ I₁ (action h.kahler f t) x v) :=
  (h.hol_field.rotate h.kahler).preserves h.kahler t x v

omit [SigmaCompactSpace M] in
theorem StrictShrinker.fixed_manifold (h : StrictShrinker G J f) {x : M}
    (hx : gradFun G f x = 0) {t : ℝ} {k : ℕ} (hd : fixedDimension h t x = k) :
    let A := action h.kahler f t
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) (fixedComponent A x),
      ∃ _ : IsManifold (𝓡 k) ∞ (fixedComponent A x),
      ∃ b : SmoothRiemannianMetric (𝓡 k) (fixedComponent A x),
        FixedInclusion G A b (Subtype.val : fixedComponent A x → M) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  apply induced_fixed_metric hc (action_isometry h.kahler h.soliton t)
  intro z
  exact (fixedDimension_eq (h := h) hx z.property).trans hd

end Soliton

end AncientKRF
end
