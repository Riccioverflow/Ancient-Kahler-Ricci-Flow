import FullKRF.PicMetric
import FullKRF.ObcGeodesic

/-! # Transport of complex vectors and second covariant derivatives -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₙ" => (𝓡 n)
variable {γ : ℝ → M} {f : M → ℝ}

omit [SigmaCompactSpace M]

theorem second_add {p q : ℝ → ℝ} {a b : ℝ} (hp : AtSecond p a) (hq : AtSecond q b) :
    AtSecond (fun s => p s + q s) (a + b) := by
  obtain ⟨l,hl,h₁⟩ := hp
  obtain ⟨m,hm,h₂⟩ := hq
  refine ⟨fun s => l s + m s,?_,h₁.add h₂⟩
  filter_upwards [hl,hm] with s hs ht
  exact hs.add ht

theorem second_sub {p q : ℝ → ℝ} {a b : ℝ} (hp : AtSecond p a) (hq : AtSecond q b) :
    AtSecond (fun s => p s - q s) (a - b) := by
  simpa only [mul_one] using Orthogonal.subtract_second hp hq 1

def fixed (G : SmoothRiemannianMetric Iₙ M) (γ : ℝ → M)
    (A : ∀ s, TangentSpace Iₙ (γ s)) : Prop := ∀ᶠ s in 𝓝 0, Stationary G γ A s

omit [T2Space M] in
theorem transport (G : SmoothRiemannianMetric Iₙ M) (hγ : ContMDiff Iᵣ Iₙ ∞ γ)
    (a : TangentSpace Iₙ (γ 0)) : ∃ A : (∀ s, TangentSpace Iₙ (γ s)), A 0 = a ∧ fixed G γ A := by
  obtain ⟨δ,hδ,A,ha,hd,hp,_⟩ :=
    Construction.parallelTransport_section_contMDiffOn_Ioo G γ hγ zero_lt_one a
  refine ⟨A,ha,?_⟩
  have hi : (0:ℝ) ∈ Ioo (-δ) (1+δ) := ⟨neg_lt_zero.mpr hδ,by positivity⟩
  filter_upwards [isOpen_Ioo.mem_nhds hi] with t ht
  exact ⟨hd t ht,hp t ht⟩

def hess4 (G : SmoothRiemannianMetric Iₙ M) (x : M)
    (w a b c d : TangentSpace Iₙ x) : ℝ :=
  metricNabla0S G (metricNabla0S G (metricRm04 G)) x
    (metricTraceInput (I := Iₙ) w w (vec4 a b c d))

theorem second_four (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    {A B C D : ∀ s, TangentSpace Iₙ (γ s)}
    (ha : fixed G γ A) (hb : fixed G γ B) (hc : fixed G γ C) (hd : fixed G γ D) :
    AtSecond (fun s => metricRm04 G (γ s) (vec4 (A s) (B s) (C s) (D s)))
      (hess4 G (γ 0) (mfderiv Iᵣ Iₙ γ 0 (1:ℝ)) (A 0) (B 0) (C 0) (D 0)) := by
  let W : Fin 4 → (∀ s, TangentSpace Iₙ (γ s)) := ![A,B,C,D]
  have hv (s) : vec4 (I := Iₙ) (A s) (B s) (C s) (D s) = fun i => W i s := by
    funext i; fin_cases i <;> rfl
  have hw : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, Stationary G γ (W i) s := by
    filter_upwards [ha,hb,hc,hd] with s h₁ h₂ h₃ h₄
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  unfold hess4
  simp only [hv]
  exact stationary_second (metricRm04 G) hγ hgeo W hw

end Isotropic

end Paper
end AncientKRF
end
