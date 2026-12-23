import FullKRF.PicBlockField
import KRFRank.BlockParallel

/-! # The unique global projection is preserved by parallel transport -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

omit [SigmaCompactSpace M]
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 2
variable {γ : ℝ → M} {U V : ∀ t, TangentSpace (𝓡 n) (γ t)}

namespace ProjectionField

def tensor (hl : ProjectionField G L) : B₂ := actionField G L hl.smooth

theorem value (hl : ProjectionField G L) (x : M) (u v : TangentSpace Iₙ x) :
    hl.tensor x (vec2 u v) = G.inner x (L x u) v := rfl

theorem local_along (hl : ProjectionField G L) (h : ParallelNull G)
    (hc : Commuting G)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc 0 b, Stationary G γ U t)
    (hV : ∀ t ∈ Icc 0 b, Stationary G γ V t) :
    G.inner (γ b) (L (γ b) (U b)) (V b) = G.inner (γ 0) (L (γ 0) (U 0)) (V 0) := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis G (γ 0)
  obtain ⟨Z,_,dZ,pZ,hZ⟩ := exists_parallel_orthonormal_frame_of_contMDiff G γ
    (N := 2) le_rfl (hγ.of_le (by decide)) hb e he
  have hZ' (i) : ∀ r ∈ Icc 0 b, Stationary G γ (Z i) r := fun r hr =>
    ⟨dZ i r hr,pZ i r hr⟩
  let a (s : ℝ) i j := G.inner (γ s) (L (γ s) (Z i s)) (Z j s)
  let r (s : ℝ) := ∑ i, ∑ j, |a s i j - a 0 i j|
  have hr : ContinuousOn r (Icc 0 b) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    refine (ContinuousOn.sub ?_ continuousOn_const).abs
    intro s hs
    exact (stationary_entry_continuous hγ (hZ' i s hs) (hZ' j s hs) hl.tensor).continuousWithinAt
  have ha (s : ℝ) (hs : s ∈ Icc 0 b) (hp : 0 < s) (hr' : r s < 1) :
      let A := parallelTransportLinearEquivOnIcc G γ (hγ.of_le (by decide)) hp
      ∀ u v, G.inner (γ s) (L (γ s) (A u)) (A v) = G.inner (γ 0) (L (γ 0) u) v := by
    let A := parallelTransportLinearEquivOnIcc G γ (hγ.of_le (by decide)) hp
    have hA := h hγ hp
    let Q := carry A (L (γ 0))
    have hQ := (hl.block (γ 0)).transport hA
    have hp' := hl.block (γ s)
    have hv (i) : Z i s = A (Z i 0) :=
      stationary_endpoint hγ hp (Z i) (fun t ht =>
        hZ' i t (Icc_subset_Icc (le_refl (0:ℝ)) hs.2 ht))
    have hm (i j) : G.inner (γ s) (Q (Z i s)) (Z j s) = a 0 i j := by
      unfold Q
      rw [hv,hv,carry_action,hA.metric]
    have heq : L (γ s) = Q := by
      refine hp'.eq_of_close hQ (hc _ _ _ hp' hQ) (f := fun i => Z i s) (hZ s hs) ?_
      simp only [hm]
      exact hr'
    intro A' u v
    change G.inner (γ s) (L (γ s) (A u)) (A v) = _
    rw [heq]
    unfold Q
    rw [carry_action,hA.metric]
  have h₀ : r 0 = 0 := by simp [r]
  have hstep (s) (hs : s ∈ Icc 0 b) (hr' : r s < 1) : r s = 0 := by
    rcases hs.1.eq_or_lt with rfl|hp
    · exact h₀
    have hz (i j) : a s i j = a 0 i j := by
      unfold a
      have hv (i) := stationary_endpoint hγ hp (Z i) (fun t ht =>
        hZ' i t (Icc_subset_Icc (le_refl (0:ℝ)) hs.2 ht))
      rw [hv,hv]
      exact ha s hs hp hr' _ _
    simp [r,hz]
  have h₁ := zero_of_gap isPreconnected_Icc hr hstep (left_mem_Icc.mpr hb.le) h₀
    b (right_mem_Icc.mpr hb.le)
  rw [stationary_endpoint hγ hb U hU,stationary_endpoint hγ hb V hV]
  exact ha b (right_mem_Icc.mpr hb.le) hb (h₁.trans_lt zero_lt_one) _ _

end ProjectionField

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
