import KRFRank.ScaledTerm

/-! # Each interior contribution dominates the lone simple endpoint -/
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


variable {o y : M}

theorem FastSlice.scaled_middle (H : FastSlice h p q r)
    (hm : n = 2*(m+1)) (hv : 1 < m)
    (hd : (o = p ∧ y = q ∧ σ = r ∧ 0 < t) ∨ (o = q ∧ y = p ∧ σ = -r ∧ t < 0))
    (hr : Module.finrank ℝ (weightSpace G o σ) = 2*m)
    (he : Module.finrank ℝ (weightSpace G y 0) = 2*(m-1))
    {w : Tw o} (hw : w ≠ 0) (ht : Weight G o w t) (hne : t ≠ σ)
    (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q) :
    scaledTerm G f m y t x ≤ -(n+2:ℝ)^m := by
  obtain ⟨a,b,u,v,hu,hu',hv₁,hv',ha,hb,_,_,hxc,hxd,h₁,h₂⟩ := H.saddle_ranks hx hp hq
  have hh := three_ranks h x ha hb
  rcases hd with ⟨ho,hy,hσ,ht'⟩|⟨ho,hy,hσ,ht'⟩
  · subst o y σ
    have h₃ : Module.finrank ℝ (weightSpace G x a) = 2*m := by omega
    refine h.scaled_le hm h₃ (unit_nonzero hv₁) hv' (hb.trans ha).ne
      (.inl ⟨ht',hb⟩) ?_ ?_
    · exact h.exceptional_bound hm hv hx H.lower h₃ hr hv' (unit_nonzero hv₁)
        hb.ne (hb.trans ha).ne ht hw ht'.ne' hne hxd
    exact (le_div_iff₀ ha).mpr (by linarith only [(H.sharp_bounds hx hu hu').2])
  subst o y σ
  have h₃ : Module.finrank ℝ (weightSpace G x b) = 2*m := by omega
  refine h.scaled_le hm h₃ (unit_nonzero hu) hu' (hb.trans ha).ne'
    (.inr ⟨ht',ha⟩) ?_ ?_
  · exact h.exceptional_bound hm hv hx H.upper h₃ hr hu' (unit_nonzero hu)
      ha.ne' (hb.trans ha).ne' ht hw ht'.ne hne hxc
  exact (le_div_iff_of_neg hb).mpr (by linarith only [(H.sharp_bounds hx hv₁ hv').1])

theorem negative_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ) {C : ℝ}
    (hc : 0 < C) {o x y : ι} (ho : o ∈ S) (he : F o = C)
    (hl : ∀ z ∈ S, z ≠ o → F z ≤ -C)
    (hx : x ∈ S) (hy : y ∈ S) (hxo : x ≠ o) (hyo : y ≠ o) (hxy : y ≠ x) :
    ∑ z ∈ S, F z < 0 := by
  classical
  have hx' := Finset.mem_erase.mpr ⟨hxo,hx⟩
  have hy' : y ∈ (S.erase o).erase x :=
    Finset.mem_erase.mpr ⟨hxy,Finset.mem_erase.mpr ⟨hyo,hy⟩⟩
  have hn : ∑ z ∈ (S.erase o).erase x, F z < 0 := by
    refine Finset.sum_neg' ?_ ⟨y,hy',lt_of_le_of_lt (hl _ hy hyo) (by linarith)⟩
    intro z hz
    obtain ⟨hz',hz''⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)
    exact le_trans (hl z hz'' hz') (by linarith)
  rw [← Finset.sum_erase_add _ F ho,← Finset.sum_erase_add _ F hx']
  linarith only [hl x hx hxo,he,hn]


end Soliton
end AncientKRF
end
