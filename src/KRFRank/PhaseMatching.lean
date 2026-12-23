import KRFRank.PhaseStrict
import KRFRank.PhaseCoordinates

/-! # Strict matching preserves every angle and counts all eigenvalues -/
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


theorem cos_of_fract {s : ℝ} (he : Int.fract (s/r) = Int.fract (a/r)) :
    Real.cos ((s-a)*(2*Real.pi/r)) = 1 := by
  apply (Real.cos_eq_one_iff _).mpr
  refine ⟨⌊s/r⌋ - ⌊a/r⌋,?_⟩
  have ht : s/r - a/r = (⌊s/r⌋ : ℝ) - ⌊a/r⌋ := by
    unfold Int.fract at he
    linarith only [he]
  rw [Int.cast_sub,← ht]
  ring

omit [NeZero n] in
theorem PhaseFrame.match_all
    {y : M} {d : Fin Rk → Tw y} {δ : ℝ}
    {e : Module.Basis (Fin Rk) ℝ (Tw x)} {w : Module.Basis (Fin Rk) ℝ (Tw y)}
    {a b : Fin Rk → ℝ}
    (hs : gradientRicciSoliton G f 1) (hy : gradFun G f y = 0)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (ha : ∀ i, Weight G x (e i) (a i))
    (hw : ∀ i j, G.inner y (w i) (w j) = if i = j then 1 else 0)
    (hb : ∀ i, Weight G y (w i) (b i)) (hd : 0 < δ)
    (H : PhaseFrame G J (action hk f (2*Real.pi/r)) x
      (fun i => a i * (2*Real.pi/r)) σ (σ • frameRic G e) δ y d) :
    ∃ ρ : Equiv.Perm (Fin Rk), ∀ i,
      Int.fract (b (ρ i)/r) = Int.fract (a i/r) ∧ σ * b (ρ i) < σ * a i := by
  refine phase_order (a := fun i => σ * a i) (b := fun j => σ * b j)
    (coordinate_phase hs hy H.angle hb) (coordinate_norm H.orth hw) ?_
  intro c hc
  have hi : G.inner x (combination e c) (combination e c) =
      G.inner y (combination d c) (combination d c) := by
    rw [combination_inner he,combination_inner H.orth]
  have hl := strict_hess_compare hs hi (H.strict hd c hc)
  rw [hess_weight_sum hs hw hb,hess_weight_sum hs he ha,
    Finset.mul_sum,Finset.mul_sum] at hl
  simp only [combination_coeff he,← mul_assoc] at hl
  exact hl

end Soliton
end AncientKRF
end
