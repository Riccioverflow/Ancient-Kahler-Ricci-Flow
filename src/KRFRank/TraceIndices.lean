import KRFRank.CriticalRadius

/-! # Integral orders for the two ends when the normalized traces need not be integral -/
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


variable [ConnectedSpace M]

theorem FastSlice.trace_indices (H : FastSlice h p q r) {m : ℕ} (hm : n = 2*m) :
    ∃ d e : ℕ, 0 < d ∧ 0 < e ∧ d + e = m ∧
      2*d*r ≤ (m:ℝ) - f p ∧ 2*e*r < f q - m ∧ f q - m ≤ 2*((e:ℝ)+1)*r := by
  have hr := H.pos
  have hs : 0 < 2*r := by positivity
  have hp := (abs_lt.mp (H.critical_radius H.lower)).2
  have hq := (abs_lt.mp (H.critical_radius H.upper)).1
  have hv := H.oscillation
  have hdim : (n:ℝ) = 2*m := by exact_mod_cast hm
  rw [hdim] at hp hq hv
  let b : ℝ := (f q - m)/(2*r)
  have hb : 1 < b := (lt_div_iff₀ hs).mpr (by linarith only [hp,hv])
  have hb' : b < m := (div_lt_iff₀ hs).mpr (by linarith only [hq])
  let k := ⌈b⌉₊
  have hk : k ≤ m := Nat.ceil_le.mpr hb'.le
  have hk' : b ≤ k := Nat.le_ceil b
  have hk₁ : 1 < k := by exact_mod_cast hb.trans_le hk'
  let e := k - 1
  let d := m - e
  have he : (k:ℝ) = (e:ℝ)+1 := by exact_mod_cast (show k = e+1 by unfold e; omega)
  have hd : (d:ℝ) + e = m := by exact_mod_cast (show d+e = m by unfold d e; omega)
  have h₁ := (div_le_iff₀ hs).mp hk'
  have h₂ : (e:ℝ) < b := by
    have ht : (k:ℝ) < b + 1 := Nat.ceil_lt_add_one (by linarith only [hb])
    linarith only [he,ht]
  refine ⟨d,e,by unfold d e; omega,by unfold e; omega,by unfold d e; omega,?_,?_,?_⟩
  · rw [he] at h₁
    linear_combination h₁ + hv + 2*r*hd
  · rw [mul_comm 2, mul_assoc]
    exact (lt_div_iff₀ hs).mp h₂
  rw [he] at h₁
  linarith only [h₁]

end Soliton
end AncientKRF
end
