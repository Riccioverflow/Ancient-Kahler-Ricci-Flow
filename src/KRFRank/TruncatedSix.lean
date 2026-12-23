import KRFRank.SixOutside
import KRFRank.SquareLimit
import KRFRank.SquareTest

/-! # One-sided quadratic localization inequalities in complex dimension three -/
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

namespace Newton

theorem squareTest_limit {σ c z : ℝ} (hz : σ*(c-z) ≤ 0) (u : ℝ) :
    Tendsto (fun ε => squareTest ε σ c z u) (𝓝[>] 0)
      (𝓝 (σ * (max (σ*(u-z)) 0)^2)) := by
  have ht := (squareRest_limit hz (σ*(u-z))).const_mul (σ/2)
  rw [show σ/2 * (2 * (max (σ*(u-z)) 0)^2) = σ * (max (σ*(u-z)) 0)^2 by ring] at ht
  exact ht

end Newton

theorem FastSlice.truncated_six (H : FastSlice h p q r) (hn : n = 6) {c σ z : ℝ}
    (hb : ∀ y ∈ criticalLevel G f c, Module.finrank ℝ (weightSpace G y 0) ≤ 2)
    (hi : ∀ y, gradFun G f y = 0 → f y ≠ c → Module.finrank ℝ (weightSpace G y 0) = 0)
    (hS : ∀ y, y ∈ S ↔ gradFun G f y = 0 ∧ f y ≠ c) (hz : σ*(c-z) ≤ 0) :
    ∑ y ∈ S, (σ * (max (σ*(f y-z)) 0)^2) / coeff G y 3 ≤ 0 := by
  have hs (y) (hy : y ∈ S) : gradFun G f y = 0 ∧ Module.finrank ℝ (weightSpace G y 0) = 0 :=
    ⟨((hS y).mp hy).1,hi y ((hS y).mp hy).1 ((hS y).mp hy).2⟩
  apply le_of_tendsto (tendsto_finsetSum S
    (fun y _ => (squareTest_limit hz (f y)).div_const (coeff G y 3)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hl := H.localized_moment (m := 3) hn (squareTest_smooth he σ c z) S hs
  have h₀ : 0 ≤ testMoment G f 3 (squareTest ε σ c z) :=
    integral_nonneg (fun y => squareTest_sign he σ c z (f y))
  rw [hl] at h₀
  · have hm := Localization.mass_pos (n := n) (m := 3) hn
    have hd : (-2:ℝ)^3 * (Nat.factorial 3:ℝ) < 0 := by norm_num [Nat.factorial]
    by_contra! hp
    exact (mul_neg_of_neg_of_pos hd (mul_pos hm hp)).not_ge h₀
  intro y hy
  by_cases h' : f y = c
  · rw [h']
    exact .inr ⟨1,by decide,hb,squareTest_root he σ c z⟩
  exact .inl ⟨(hS y).mpr ⟨hy,h'⟩,fun w hw => hi w hw.1 (fun e => h' (hw.2.symm.trans e))⟩


end Soliton
end AncientKRF
end
