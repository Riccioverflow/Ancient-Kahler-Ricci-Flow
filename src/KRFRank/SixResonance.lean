import KRFRank.TruncatedSix
import KRFRank.SquareObstruction

/-! # The two speeds of any rank four interior Hessian in real dimension six must resonate -/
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
variable [NeZero n] {h : StrictShrinker G J f} {L : List ℝ} {S : Finset M}
variable {x y : M} {a b t : ℝ} {H : FastSlice h p q r}

theorem RankFourPoint.resonance_six (D : RankFourPoint H x a b) (hn : n = 6) :
    Real.cos (a*(2*Real.pi/|b|)) = 1 ∨ Real.cos (b*(2*Real.pi/|a|)) = 1 := by
  by_contra! hh
  obtain ⟨t,ht,hr,hc,h₀,h₁,h₂⟩ := D.six_outside hn hh.1 hh.2
  have hb (y) (hy : y ∈ criticalLevel G f (f x)) :
      Module.finrank ℝ (weightSpace G y 0) ≤ 2 :=
    (H.nullity_at_six hn hy.1).elim (fun h => h.trans_le (by decide)) (fun h => h.1.le)
  have hi (y) (hy : gradFun G f y = 0) (hne : f y ≠ f x) := D.six_isolated hn hy hne
  obtain ⟨S,hS,h₄⟩ := H.power_sum (m := 2) hn (by decide) (f x) hb hi
  have hp := (hS p).mpr ⟨H.lower,D.lower.ne⟩
  have hq := (hS q).mpr ⟨H.upper,D.upper.ne'⟩
  refine square_obstruction (W := fun y => coeff G y 3) ht hr hp hq D.lower D.upper hc
    h₀ h₁ ?_ ?_ h₄ (fun _ _ hz => H.truncated_six hn hb hi hS hz)
  · intro y hy
    exact h₂ y ((hS y).mp hy).1 ((hS y).mp hy).2
  obtain ⟨y,hy,hy₁,hy₂,hne⟩ := H.not_three D.critical D.lower D.upper
  exact ⟨y,(hS y).mpr ⟨hy,hne⟩,fun e => hy₁.ne (congrArg f e.symm),
    fun e => hy₂.ne (congrArg f e),hne⟩


end Soliton
end AncientKRF
end
