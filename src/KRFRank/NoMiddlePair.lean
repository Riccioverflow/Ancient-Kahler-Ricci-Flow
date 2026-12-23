import KRFRank.MiddleMoments

/-! # The canonical two middle triples cannot occur together -/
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

variable {H : FastSlice h p q r} {y : M}
open Newton
variable {c d k l s : ℝ}
variable {P Q z : M} {L B : ℝ}
variable {D : SixSpectrum H P Q σ a b c d}
variable [SigmaCompactSpace M] {S : Finset M}

theorem FastSlice.full_fourth (H : FastSlice h p q r) (hn : n = 6)
    (hs : ∀ z, z ∈ S ↔ gradFun G f z = 0) :
    ∑ z ∈ S, (3-f z)^4 / coeff G z 3 < 0 := by
  classical
  let T := S.filter (fun z => f z ≠ 3)
  have ht (z : M) : z ∈ T ↔ gradFun G f z = 0 ∧ f z ≠ 3 := by simp only [T,Finset.mem_filter,hs]
  refine lt_of_eq_of_lt (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm (H.fourth_six hn ht)
  intro z hz hz'
  have he : f z = 3 := by
    by_contra hn
    exact hz' (Finset.mem_filter.mpr ⟨hz,hn⟩)
  simp [he]

theorem MiddleTriple.no_both (X : MiddleTriple D x) (Y : MiddleTriple D.reverse y) : False := by
  classical
  obtain ⟨S,hS,h₀⟩ := H.linear_six D.axis.dim
  have h₄ := H.full_fourth D.axis.dim hS
  let T := (S.erase P).erase Q
  let U := (T.erase x).erase y
  have hp := (hS P).mpr D.axis.lower
  have hq := (hS Q).mpr D.axis.upper
  have hx : x ∈ T := Finset.mem_erase.mpr ⟨X.high,Finset.mem_erase.mpr ⟨X.low,(hS x).mpr X.critical⟩⟩
  have hy : y ∈ T := Finset.mem_erase.mpr ⟨Y.low,Finset.mem_erase.mpr ⟨Y.high,(hS y).mpr Y.critical⟩⟩
  obtain ⟨he,he'⟩ := X.cancellation Y
  rw [sum_two hp hq D.axis.ne,sum_two hx hy (X.distinct Y),← add_assoc,he,zero_add] at h₀
  rw [sum_two hp hq D.axis.ne,sum_two hx hy (X.distinct Y),← add_assoc,he',zero_add] at h₄
  have hu : U.Nonempty := by
    by_contra h'
    have ht := Finset.not_nonempty_iff_eq_empty.mp h'
    change ∑ z ∈ U, (3-f z)^4 / coeff G z 3 < 0 at h₄
    rw [ht,Finset.sum_empty] at h₄
    exact lt_irrefl _ h₄
  have hn : ∑ z ∈ U, (3-f z)/coeff G z 3 < 0 := by
    refine Finset.sum_neg ?_ hu
    intro z hz
    obtain ⟨hz₂,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hz₁,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzq,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzp,hz⟩ := Finset.mem_erase.mp hz
    exact X.others Y ((hS z).mp hz) hzp hzq hz₁ hz₂
  exact hn.ne h₀


end Soliton
end AncientKRF
end
