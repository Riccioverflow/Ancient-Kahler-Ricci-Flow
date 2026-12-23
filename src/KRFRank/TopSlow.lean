import KRFRank.SlowGap
import KRFRank.FixedCount

/-! # Selection of the largest speed strictly below the fastest at the maximum -/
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
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}

variable {H : FastSlice h p q r} {S : ThreeSaddle H x a b d z e}



/-- A second speed at the maximum whose sharp step passes the entire middle level. -/
structure TopSlow (S : ThreeSaddle H x a b d z e) (t : ℝ) : Prop where
  pos : 0 < t
  below : t < r
  unit : ∃ v, G.inner q v v = 1 ∧ Weight G q v (-t)
  greatest : ∀ w s, w ≠ 0 → Weight G q w (-s) → s < r → s ≤ t
  gap : f q - f x < (n+2:ℝ)*t
  levels : ∀ y, gradFun G f y = 0 → f y = f p ∨ f y = f x ∨ f y = f q

theorem ThreeSaddle.top_slow (S : ThreeSaddle H x a b d z e)
    (hl : ∀ y, gradFun G f y = 0 → f y = f p ∨ f y = f x ∨ f y = f q) :
    ∃ t, TopSlow S t := by
  obtain ⟨u,c,hu,hc⟩ := weight_basis h.kahler h.positive q
  let V := Finset.univ.filter (fun i => -r < c i)
  obtain ⟨s,hs,hs',_,w,hw,hw'⟩ := H.mixed
  obtain ⟨j,hj⟩ := hw'.in_basis (unit_nonzero hw) hu hc
  have hj' : j ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [hs,hj]⟩
  obtain ⟨i,hi,hh⟩ := Finset.exists_min_image V c ⟨j,hj'⟩
  have ht : ∀ v l, v ≠ 0 → Weight G q v (-l) → l < r → l ≤ -c i := by
    intro v l hv hv' hlt
    obtain ⟨k,hk⟩ := hv'.in_basis hv hu hc
    have hk' : k ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [hk,hlt]⟩
    linarith only [hk,hh k hk']
  refine ⟨-c i,by linarith only [hh j hj',hj,hs'],?_,⟨u i,by simp [hu],?_⟩,ht,S.slow_gap ht,hl⟩
  · have := (Finset.mem_filter.mp hi).2
    linarith only [this]
  rw [neg_neg]
  exact hc i

theorem TopSlow.faster (D : TopSlow S t) : a < t := by
  have hlt := S.strict.2.1
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n+2 by positivity)
  linarith only [D.gap,hlt]



end Soliton
end AncientKRF
end
