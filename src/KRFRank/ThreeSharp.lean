import KRFRank.ThreeRoots

/-! # Attainment of the three-level kernel dimension bound -/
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


variable [NeZero n] {x : M} {h : StrictShrinker G J f}

theorem FastSlice.three_sharp (H : FastSlice h p q r) (hm : n = 2*m)
    (hx : gradFun G f x = 0) (hx₁ : f p < f x) (hx₂ : f x < f q)
    (hl : ∀ y, gradFun G f y = 0 → f y = f p ∨ f y = f x ∨ f y = f q) :
    ∃ (y : M) (d z e : ℕ), gradFun G f y = 0 ∧ f y = f x ∧
      Module.finrank ℝ (weightSpace G p 0) = 2*d ∧
      Module.finrank ℝ (weightSpace G y 0) = 2*z ∧
      Module.finrank ℝ (weightSpace G q 0) = 2*e ∧
      d+e+z+2 = m ∧
      ((m:ℝ)+1)*m < (d+1:ℝ)*f p + (z+1:ℝ)*f y + (e+1:ℝ)*f q := by
  obtain ⟨d,hd⟩ := even_weightSpace h.kahler p 0
  obtain ⟨e,he⟩ := even_weightSpace h.kahler q 0
  rw [← two_mul] at hd he
  let z := m-(d+e+2)
  have h₀ := H.three_level_bound hx hx₁ hx₂
  have hs : d+e+z+2 = m := by unfold z; omega
  have hz (u) (hu : u ∈ criticalLevel G f (f x)) :
      Module.finrank ℝ (weightSpace G u 0) ≤ 2*z := by
    have h₁ := H.three_level_bound hu.1 (hx₁.trans_eq hu.2.symm) (hu.2.trans_lt hx₂)
    omega
  have ht := (H.three_roots hm hl hd he hz hs.le).2
  suffices ∃ y ∈ criticalLevel G f (f x), Module.finrank ℝ (weightSpace G y 0) = 2*z by
    obtain ⟨y,⟨hy,hy'⟩,hz'⟩ := this
    exact ⟨y,d,z,e,hy,hy',hd,hz',he,hs,by rw [hy']; exact ht⟩
  by_contra! hn
  have hne := hn x ⟨hx,rfl⟩
  have hs' : d+e+(z-1)+2 < m := by omega
  have hh (u) (hu : u ∈ criticalLevel G f (f x)) :
      Module.finrank ℝ (weightSpace G u 0) ≤ 2*(z-1) := by
    obtain ⟨b,hb⟩ := even_weightSpace h.kahler u 0
    have := hz u hu
    have := hn u hu
    omega
  exact hs'.ne (H.three_roots hm hl hd he hh hs'.le).1


end Soliton
end AncientKRF
end
