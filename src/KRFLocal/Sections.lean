import KRFLocal.Slot

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Local
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem along {s : ℕ} {K : Set ℝ} {A : ℝ → ∀ x : M, Tensor0SSpace s I x}
    (hA : tensor0SFamilyContinuousOnSet s K A)
    (hτ : Continuous τ) (hb : Continuous b) (hz : K ∈ 𝓝 (τ z)) (V : Fin s → VF I M) :
    ContinuousAt (fun q => A (τ q) (b q) (fun i => V i (b q))) z := by
  let U := τ ⁻¹' K
  have hU : U ∈ 𝓝 z := hτ.continuousAt.preimage_mem_nhds hz
  apply ContinuousOn.continuousAt (s := U) _ hU
  rw [continuousOn_iff_continuous_domRestrict]
  exact hA.eval_continuous (P := U) (τ := fun q => τ q.val) (b := fun q => b q.val)
    (v := fun i q => V i (b q.val)) (hτ.comp continuous_subtype_val) (fun q => q.property)
    (hb.comp continuous_subtype_val)
    (fun i => (V i).contMDiff.continuous.comp (hb.comp continuous_subtype_val))

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem along_two {K : Set ℝ} {A : ℝ → ∀ x : M, Tensor0SSpace 2 I x}
    (hA : tensor0SFamilyContinuousOnSet 2 K A)
    (hτ : Continuous τ) (hb : Continuous b) (hz : K ∈ 𝓝 (τ z)) (V W : VF I M) :
    ContinuousAt (fun q => A (τ q) (b q) (vec2 (V (b q)) (W (b q)))) z := by
  let Y : Fin 2 → VF I M := ![V,W]
  have he (x : M) : vec2 (V x) (W x) = (fun i => Y i x) := by
    funext i; fin_cases i <;> rfl
  simp only [he]
  exact along hA hτ hb hz Y

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem along_three {K : Set ℝ} {A : ℝ → ∀ x : M, Tensor0SSpace 3 I x}
    (hA : tensor0SFamilyContinuousOnSet 3 K A)
    (hτ : Continuous τ) (hb : Continuous b) (hz : K ∈ 𝓝 (τ z)) (U V W : VF I M) :
    ContinuousAt (fun q => A (τ q) (b q) (vec3 (U (b q)) (V (b q)) (W (b q)))) z := by
  let Y : Fin 3 → VF I M := ![U,V,W]
  have he (x : M) : vec3 (U x) (V x) (W x) = (fun i => Y i x) := by
    funext i; fin_cases i <;> rfl
  simp only [he]
  exact along hA hτ hb hz Y

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem along_four {K : Set ℝ} {A : ℝ → ∀ x : M, Tensor0SSpace 4 I x}
    (hA : tensor0SFamilyContinuousOnSet 4 K A)
    (hτ : Continuous τ) (hb : Continuous b) (hz : K ∈ 𝓝 (τ z)) (U V W X : VF I M) :
    ContinuousAt (fun q => A (τ q) (b q) (vec4 (U (b q)) (V (b q)) (W (b q)) (X (b q)))) z := by
  let Y : Fin 4 → VF I M := ![U,V,W,X]
  have he (x : M) : vec4 (U x) (V x) (W x) (X x) = (fun i => Y i x) := by
    funext i; fin_cases i <;> rfl
  simp only [he]
  exact along hA hτ hb hz Y

end Harnack.Local
end AncientKRF
