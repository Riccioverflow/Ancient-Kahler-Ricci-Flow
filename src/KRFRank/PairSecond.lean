import KRFRank.PairTransport
import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
import DifferentialGeometry.Analysis.Calculus.LocalExtrema

/-! # Second variation of a parallel curvature test at the center -/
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

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation

def AtSecond (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (d t) t) ∧ HasDerivAt d a 0

theorem AtSecond.combine {f g h : ℝ → ℝ} {a b c : ℝ}
    (hf : AtSecond f a) (hg : AtSecond g b) (hh : AtSecond h c) :
    AtSecond (fun s => f s + g s - 2*h s) (a+b-2*c) := by
  obtain ⟨l,hl,h₁⟩ := hf
  obtain ⟨m,hm,h₂⟩ := hg
  obtain ⟨n,hn,h₃⟩ := hh
  refine ⟨fun s => l s + m s - 2*n s,?_,(h₁.add h₂).sub (h₃.const_mul 2)⟩
  filter_upwards [hl,hm,hn] with s hs ht hu
  exact (hs.add ht).sub (hu.const_mul 2)

theorem AtSecond.nonpos {f : ℝ → ℝ} {a : ℝ} (h : AtSecond f a) (hm : IsLocalMax f 0) : a ≤ 0 := by
  obtain ⟨d,hf,hd⟩ := h
  have he : deriv f =ᶠ[𝓝 0] d := hf.mono fun t ht => ht.deriv
  have hl := hm.deriv_deriv_nonpos hf.self_of_nhds.continuousAt
  rwa [he.deriv_eq,hd.deriv] at hl

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem stationary_second (A : Tensor0SField (I := I) (M := M) (n := ∞) 4)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    (V : Fin 4 → ∀ t, TangentSpace I (γ t)) (hV : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, Stationary g γ (V i) s) :
    let v := mfderiv Iᵣ I γ 0 (1:ℝ)
    AtSecond (fun s => A (γ s) (fun i => V i s))
      (metricNabla0S g (metricNabla0S g A) (γ 0)
        (metricTraceInput (I := I) v v (fun i => V i 0))) := by
  let D := fun s : ℝ => mfderiv Iᵣ I γ s (1:ℝ)
  have hd : Stationary g γ D 0 := by
    have hv : Coordinates.IsSmoothVariation (I := I) (fun _ => γ) :=
      ((hγ.of_le (by decide : ((8:ℕ) : WithTop ℕ∞) ≤ ∞)).comp contMDiff_snd)
    exact ⟨FirstVariation.velocityField_chartRep_differentiableAt (I := I) (fun _ => γ) hv 0,
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ 0
        (hγ.contMDiffAt.of_le (by decide)) (hgeo 0)⟩
  let W : Fin 5 → ∀ t, TangentSpace I (γ t) := Fin.cons D V
  have hw (i) : Stationary g γ (W i) 0 := by
    cases i using Fin.cases with
    | zero => exact hd
    | succ j => exact hV.self_of_nhds j
  have he (s : ℝ) : (fun i => W i s) = Fin.cons (D s) (fun i => V i s) := by
    funext i
    cases i using Fin.cases <;> rfl
  have hh : metricTraceInput (I := I) (D 0) (D 0) (fun i => V i 0) =
      Fin.cons (D 0) (fun i => W i 0) := by
    funext i
    fin_cases i <;> rfl
  dsimp only
  refine ⟨fun s => metricNabla0S g A (γ s) (fun i => W i s),?_,?_⟩
  · filter_upwards [hV] with s hs
    rw [he]
    exact stationary_derivative A hγ V hs
  change HasDerivAt _ (metricNabla0S g (metricNabla0S g A) (γ 0)
    (metricTraceInput (I := I) (D 0) (D 0) (fun i => V i 0))) 0
  rw [hh]
  exact stationary_derivative (metricNabla0S g A) hγ W hw

end AncientKRF.TwoPlanes
end
