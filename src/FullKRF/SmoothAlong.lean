import FullKRF.FormAlong

/-! # Smoothness of Kähler pairings of fields along a smooth map -/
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
namespace FormPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {f : Y → M}
  {v w : ∀ z, TangentSpace (𝓡 n) (f z)}
omit [SigmaCompactSpace M]


def Along (I : ModelWithCorners ℝ E H) (f : Y → M)
    (v : ∀ z, TangentSpace (𝓡 n) (f z)) : Prop :=
  ContMDiff I (𝓡 n).tangent ∞ (fun z => (⟨f z,v z⟩ : TangentBundle (𝓡 n) M))

open scoped Bundle in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [T2Space M] in
theorem Along.inner_smooth (hv : Along (n := n) I f v) (hw : Along (n := n) I f w)
    (G : SmoothRiemannianMetric (𝓡 n) M) :
    ContMDiff I 𝓘(ℝ) ∞ (fun z => G.inner (f z) (v z) (w z)) := by
  let rb : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨G.toRiemannianMetric⟩
  have h := ContMDiff.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (B := M)
    (E := (TangentSpace (𝓡 n) : M → Type _)) (b := f) (v := v) (w := w) hv hw
  exact h

theorem Along.form_smooth (hv : Along (n := n) I f v) (hw : Along (n := n) I f w)
    (k : IsKahler G J) (hf : ContMDiff I (𝓡 n) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => form G J (f y) (v y) (w y)) := by
  intro y
  let a := f y
  let F := smoothOrthoFrame G a
  have ht : ContMDiff I 𝓘(ℝ) ∞ (fun z => ∑ i, G.inner (f z) (v z) (F i (f z)) *
      G.inner (f z) (J (f z) (F i (f z))) (w z)) := by
    apply contMDiff_finsetSum
    intro i _
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    have hi := smoothOrthoFrame_smooth G a i
    exact (hv.inner_smooth (w := fun z => F i (f z)) (hi.comp hf) G).mul
      (inner_smooth (v := fun z => J (f z) (F i (f z))) ((k.smooth _ hi).comp hf) hw G)
  apply (ht y).congr_of_eventuallyEq
  filter_upwards [hf.continuous.continuousAt
    (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓡 n) a)] with z hz
  exact expand_first G J a (f z) hz (v z) (w z)

end FormPower

end Paper
end AncientKRF
end
