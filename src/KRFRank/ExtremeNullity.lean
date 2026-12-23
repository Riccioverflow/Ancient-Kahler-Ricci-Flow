import KRFRank.ScaledSum

/-! # Improved nullity bound when an extremum is isolated -/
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


theorem FastSlice.extreme_nullity (H : FastSlice h p q r) (hn : 6 ≤ n)
    (hz : Module.finrank ℝ (weightSpace G p 0) = 0 ∨
      Module.finrank ℝ (weightSpace G q 0) = 0) :
    Module.finrank ℝ (weightSpace G p 0) + Module.finrank ℝ (weightSpace G q 0) + 6 ≤ n := by
  obtain ⟨d,hd⟩ := even_weightSpace h.kahler p 0
  obtain ⟨e,he⟩ := even_weightSpace h.kahler q 0
  rw [← two_mul] at hd he
  have heven : Even Rk := Sphere.even_of_complex (show Eu →ₗ[ℝ] Eu from J p) (h.kahler.square p)
  rw [finrank_euclideanSpace_fin] at heven
  obtain ⟨m,hm⟩ := heven
  by_contra! hlt
  obtain ⟨x,hx,hp,hq⟩ := H.interior_critical
  have hl := H.three_level_bound hx hp hq
  have hdim : n = 2*(d+e+2) := by omega
  obtain ⟨h₁,h₂,hg⟩ := H.tight_ranks hd he hdim
  obtain ⟨s,hs,hs',⟨u,hu,hu'⟩,v,hv,hv'⟩ := H.mixed
  rcases hz with hz|hz
  · exact H.scaled_false (m := e+1) (y := q) (by omega) (by omega) (.inl ⟨rfl,rfl,rfl,hs⟩)
      h₁ hz (by omega) (unit_nonzero hu) hu' hs'.ne hg
  exact H.scaled_false (m := d+1) (y := p) (by omega) (by omega)
    (.inr ⟨rfl,rfl,rfl,sub_neg.mpr hs'⟩) h₂ hz (by omega)
    (unit_nonzero hv) hv' (by linarith only [hs]) hg

theorem FastSlice.nullity_six (H : FastSlice h p q r) (hn : n = 6) :
    Module.finrank ℝ (weightSpace G p 0) = 0 ∧
    Module.finrank ℝ (weightSpace G q 0) = 0 := by
  obtain ⟨d,hd⟩ := even_weightSpace h.kahler p 0
  obtain ⟨e,he⟩ := even_weightSpace h.kahler q 0
  obtain ⟨x,hx,hp,hq⟩ := H.interior_critical
  have hl := H.three_level_bound hx hp hq
  have hh := H.extreme_nullity hn.ge (by omega)
  omega


end Soliton
end AncientKRF
end
