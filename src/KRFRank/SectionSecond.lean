import KRFRank.SectionValue
import DifferentialGeometry.Geometry.Connection.Hessian.Geodesic

/-! # Second derivatives of a scalar support along a geodesic -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}


open DifferentialGeometry.Geometry.Geodesic.Equation

theorem AtSecond.add {f g : ℝ → ℝ} {a b : ℝ} (hf : AtSecond f a) (hg : AtSecond g b) :
    AtSecond (fun s => f s + g s) (a+b) := by
  obtain ⟨l,hl,h₁⟩ := hf
  obtain ⟨m,hm,h₂⟩ := hg
  refine ⟨fun s => l s + m s,?_,h₁.add h₂⟩
  filter_upwards [hl,hm] with s hs ht
  exact hs.add ht

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem function_second (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    {f : M → ℝ} (hf : ContMDiff I Iᵣ ∞ f) :
    let v := mfderiv Iᵣ I γ 0 (1:ℝ)
    AtSecond (f ∘ γ) (hessFun g f (γ 0) v v) := by
  have hs := contMDiff_iff_contDiff.mp (hf.comp hγ)
  have hd : ContDiff ℝ 1 (deriv (f ∘ γ)) := ContDiff.deriv' (hs.of_le (by norm_num))
  refine ⟨deriv (f ∘ γ),Eventually.of_forall fun s =>
    (hs.differentiable (by simp) s).hasDerivAt,?_⟩
  exact (hd.differentiable (by simp) 0).hasDerivAt.congr_deriv
    (deriv_deriv_comp_eq_hessFun g hf (hγ.contMDiffAt.of_le (by decide)) (hgeo 0))

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem stationary_inner (hγ : ContMDiff Iᵣ I ∞ γ)
    {U V : ∀ s, TangentSpace I (γ s)}
    (hU : ∀ᶠ s in 𝓝 (0:ℝ), Stationary g γ U s)
    (hV : ∀ᶠ s in 𝓝 (0:ℝ), Stationary g γ V s) :
    ∀ᶠ s in 𝓝 (0:ℝ), g.inner (γ s) (U s) (V s) = g.inner (γ 0) (U 0) (V 0) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hU.and hV)
  let l := -(r/2)
  let b := r/2
  have h₀ : (0:ℝ) ∈ Ioo l b := ⟨neg_neg_of_pos (half_pos hr),half_pos hr⟩
  have hu {s : ℝ} (hs : s ∈ Icc l b) : Stationary g γ U s ∧ Stationary g γ V s := by
    apply h
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    unfold l b at hs
    constructor <;> linarith only [hs.1,hs.2,hr]
  have hi := Construction.parallel_transport_preserves_inner_product g γ (N := 2) le_rfl
    (hγ.of_le (by decide)) (lo := l) (hi := b) U V (fun _ h => (hu h).1.1)
    (fun _ h => (hu h).2.1) (fun _ h => (hu h).1.2) (fun _ h => (hu h).2.2)
  filter_upwards [isOpen_Ioo.mem_nhds h₀] with t ht
  rw [hi t (Ioo_subset_Icc_self ht),hi 0 (Ioo_subset_Icc_self h₀)]

end AncientKRF.TwoPlanes
end
