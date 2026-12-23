import FullKRF.MarkedPeriods
import FullKRF.LeafBuffer

/-! # Full oriented leaf maps at points of the inner region of a marked chart -/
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
variable {m : ℕ} {a ε : ℝ} {x y z : M}
open FormPower
namespace MarkedChart
omit [SigmaCompactSpace M]


variable {P : MarkedChart G J x m κ ε} {i : Fin P.P.count}

structure Leaf (P : MarkedChart G J x m κ ε) (i : Fin P.P.count) where
  base : P.D.C.U
  inside : base.val ∈ P.V
  whole : ∀ z, (P.P.B i).leaf (P.D.C.φ base).val z ∈ P.D.C.V

namespace Leaf

def through (P : MarkedChart G J x m κ ε) (i : Fin P.P.count)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m a) (hi : a ≤ P.P.s i)
    {p : M} (hp : p ∈ P.V) : P.Leaf i := by
  let b : P.D.C.U := ⟨p,hp.choose⟩
  refine ⟨b,hp,?_⟩
  have he := P.D.C.positive
  have ht := P.D.le.trans hs
  have hu := (model_tube_inner he ht (P.P.einstein P.P.top) P.P.max_lower P.D.y).trans
    P.D.C.target_inner
  obtain ⟨h₁,_⟩ := lemma_3_6 ha he ht (P.P.einstein P.P.top) P.P.max_lower
    (P.P.einstein i) hi P.D.y hp.choose_spec hp.choose_spec
  exact fun z => hu (h₁ z)

variable (S : P.Leaf i)

def map : ContinuousMap (P.P.B i).X M :=
  ⟨P.D.C.sheet (P.P.B i) (P.D.C.φ S.base).val S.whole,(P.D.C.sheet_smooth _ _ S.whole).continuous⟩

theorem smooth : ContMDiff (𝓡 (P.P.B i).d) (𝓡 n) ∞ S.map :=
  P.D.C.sheet_smooth _ _ S.whole

theorem period_map :
    period (P.P.kahler i) (P.P.dim i) G J S.map = P.atPoint i S.base := by
  unfold atPoint
  rw [dite_eq_left S.whole]
  rfl

theorem in_chart (z : (P.P.B i).X) : S.map z ∈ P.D.C.U :=
  (P.D.C.sheetIn (P.P.B i) (P.D.C.φ S.base).val S.whole z).property

theorem image (z : (P.P.B i).X) :
    (P.D.C.φ ⟨S.map z,S.in_chart z⟩).val = (P.P.B i).leaf (P.D.C.φ S.base).val z :=
  congrArg Subtype.val (P.D.C.φ.apply_symm_apply ⟨_,S.whole z⟩)

theorem buffer (ha : 0 < a) (hs : ε ≤ tubeThreshold m a) (hi : a ≤ P.P.s i)
    (z : (P.P.B i).X) {r : ℝ} (hr : r ≤ 1) :
    riemannianBallOf P.D.H ((P.P.B i).leaf (P.D.C.φ S.base).val z) r ⊆ P.D.C.V :=
  P.D.C.leaf_buffer ha (P.D.le.trans hs) (P.P.einstein P.P.top) P.P.max_lower
    (P.P.einstein i) hi S.inside.choose_spec z hr

theorem homotopic (T : P.Leaf i) (ha : 0 < a) (hs : ε ≤ tubeThreshold m a)
    (hi : a ≤ P.P.s i) : S.map.Homotopic T.map := by
  obtain ⟨hu,_,_,h₁,h₂,he,_⟩ := lemma_3_9_homology P.D.C ha (P.D.le.trans hs)
    (P.P.einstein P.P.top) P.P.max_lower (P.P.einstein i) hi S.inside T.inside
  let U := P.D.C.region ((P.P.B P.P.top).tube P.D.y (P.D.η⁻¹/2))
  let g : ContinuousMap U M := ⟨Subtype.val,continuous_subtype_val⟩
  exact (ContinuousMap.Homotopic.refl g).comp he

end Leaf
end MarkedChart

end Paper
end AncientKRF
end
