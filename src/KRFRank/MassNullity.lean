import KRFRank.GapReal
import KRFRank.TightCapacity

/-! # Endpoint nullities of a compact obstruction through complex dimension 131 -/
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

theorem FastSlice.mass_nullity (H : FastSlice h p q r)
    (hv : normalizedShrinkerMass G f ≤ 1) (hn : 6 ≤ n) (hu : n ≤ 262) :
    Module.finrank ℝ (weightSpace G p 0) + Module.finrank ℝ (weightSpace G q 0) + 6 ≤ n := by
  obtain ⟨d,hd⟩ := even_weightSpace h.kahler p 0
  obtain ⟨e,he⟩ := even_weightSpace h.kahler q 0
  rw [← two_mul] at hd he
  have heven : Even (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    Sphere.even_of_complex
      (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) from J p) (h.kahler.square p)
  rw [finrank_euclideanSpace_fin] at heven
  obtain ⟨m,hm⟩ := heven
  rw [← two_mul] at hm
  by_contra! hlt
  obtain ⟨x,hx,hp,hq⟩ := H.interior_critical
  have hl := H.three_level_bound hx hp hq
  have h₀ := mt (H.extreme_nullity hn) (not_le.mpr hlt)
  have ht : d+e+2 = m := by omega
  have h₁ := H.tight_capacity hd he hm ht (by omega) (by omega) hv
  have h₂ := gap_real (m := m) (u := d+1) (v := e+1)
    (by omega) (by omega) (by omega) (by omega)
  push_cast at h₂
  rw [show (m:ℝ)+(e+1:ℝ)+1 = m+e+2 by ring,show (m:ℝ)+(d+1:ℝ)+1 = m+d+2 by ring] at h₂
  exact h₂.not_ge h₁


end Soliton
end AncientKRF
end
