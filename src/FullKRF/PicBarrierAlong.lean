import FullKRF.PicBarrierSupport
import FullKRF.PicBarrierOne
import KRFRank.PairTouchAlong

/-! # The exponential test on four parallel fields along a geodesic -/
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
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}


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

variable {γ : ℝ → M} {P Q U V : ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "v₀" => mfderiv Iᵣ Iₙ γ 0 (1:ℝ)

omit [SigmaCompactSpace M]

theorem second_shift {p : ℝ → ℝ} {d : ℝ} (hp : AtSecond p d) (k : ℝ) :
    AtSecond (fun s => p s - k) d := by
  obtain ⟨l,hl,hl'⟩ := hp
  exact ⟨l,hl.mono (fun _ hs => hs.sub_const k),hl'⟩

theorem Touch.along (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    (hp : fixed G γ P) (hq : fixed G γ Q) (hu : fixed G γ U) (hv : fixed G γ V)
    (h : Touch G B f (x := γ 0) (P 0,Q 0) (U 0,V 0) ε K b) :
    let z := (P 0,Q 0)
    let w := (U 0,V 0)
    let δ := ε * TwoPlanes.slope K b (test G B f (x := γ 0) z w)
    combine (hess4 G (γ 0) v₀) z w +
      δ * (hess G B f z w v₀ + K * horizontal G B f z w v₀ ^ 2) ≤ 0 := by
  let W := mag G (x := γ 0) (P 0,Q 0) + mag G (x := γ 0) (U 0,V 0)
  let L (s : ℝ) := linear B (x := γ s) (P s,Q s) (U s,V s) - W - f (γ s)
  have hr : Regular G (γ 0) (f : M → ℝ) :=
    ⟨Eventually.of_forall (f.contMDiff.mdifferentiable (by simp)),
      gradientFun_mdiffAt G f.contMDiff (γ 0)⟩
  have hl : AtSecond L (hess G B f (x := γ 0) (P 0,Q 0) (U 0,V 0) v₀) :=
    second_sub (second_shift (second_add (second_add (second_add
      (second_one (B 0) hγ hgeo hp) (second_one (B 1) hγ hgeo hq))
      (second_one (B 2) hγ hgeo hu)) (second_one (B 3) hγ hgeo hv)) W)
      (Orthogonal.scalar_second hγ hgeo hr)
  have hd : HasDerivAt L (horizontal G B f (x := γ 0) (P 0,Q 0) (U 0,V 0) v₀) 0 :=
    (((((first_one (B 0) hγ hp).add (first_one (B 1) hγ hq)).add
      (first_one (B 2) hγ hu)).add (first_one (B 3) hγ hv)).sub_const W).sub
        (hasDerivAt_comp_mfderiv_along Iₙ f γ 0 (f.contMDiff.mdifferentiable (by simp) _)
          (hγ.mdifferentiable (by simp) _))
  have hs := (second_value hγ hgeo hp hq hu hv).neg
  have hh := hs.compare_boost hl hd (b := b) (ε := ε) (K := K) (by
    filter_upwards [Orthogonal.inner_near hγ hp hp,Orthogonal.inner_near hγ hq hq,
      Orthogonal.inner_near hγ hu hu,Orthogonal.inner_near hγ hv hv] with s h₁ h₂ h₃ h₄
    have hi := h (γ s) (P s,Q s) (U s,V s)
    simp only [Pi.neg_apply,value_rm,L,W,mag,test,h₁,h₂,h₃,h₄] at hi ⊢
    linarith only [hi])
  exact (add_le_add_right hh _).trans (le_of_eq (add_neg_cancel _))

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
