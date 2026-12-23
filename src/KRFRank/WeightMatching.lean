import KRFRank.RotatingFrame
import KRFRank.PairPermutation

/-! # Matching all weights modulo a return speed, with multiplicities -/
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
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n



local notation "Rk" => Module.finrank ℝ Eu
variable [CompactSpace M] [ConnectedSpace M] [NeZero n]
variable {p q : M} {r : ℝ} {hk : IsKahler G J} {h : StrictShrinker G J f}


theorem weight_matching (hs : gradientRicciSoliton G f 1)
    (hp : gradFun G f p = 0) (hq : gradFun G f q = 0)
    {t : ℝ} (hC : q ∈ fixedComponent (action hk f t) p)
    {e : Module.Basis (Fin Rk) ℝ (TangentSpace I₁ p)}
    {u : Module.Basis (Fin Rk) ℝ (TangentSpace I₁ q)}
    {a b : Fin Rk → ℝ}
    (he : ∀ i j, G.inner p (e i) (e j) = if i = j then 1 else 0)
    (ha : ∀ i, Weight G p (e i) (a i))
    (hu : ∀ i j, G.inner q (u i) (u j) = if i = j then 1 else 0)
    (hb : ∀ i, Weight G q (u i) (b i)) :
    ∃ σ : Equiv.Perm (Fin Rk), ∀ i, Real.cos ((b (σ i) - a i)*t) = 1 := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  have h : RotatingFrame G J (action hk f t) p (fun i => a i*t) :=
    ⟨e,he,fun i => (ha i).linearization hk hs hp t⟩
  obtain ⟨w,hw,hd⟩ := h.component hc hk (action_isometry hk hs t) (action_fixed hk hp t) hC
  obtain ⟨v,hv⟩ := orth_frame_basis (g := G) w hw
  obtain ⟨σ,hσ⟩ := match_inner (g := G) v u hu
  rw [hv] at hσ
  refine ⟨σ,fun i => ?_⟩
  rw [sub_mul]
  exact (hb (σ i)).spin_angle (hk := hk) (t := t) (θ := a i*t) hs hq (hd i) (hσ i)

end Soliton
end AncientKRF
end
