import KRFRank.ExtremeComponent

/-! # The weights, counted with multiplicity, are independent of the choice of extremum -/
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

theorem FastSlice.extreme_matching (H : FastSlice h p q r)
    {y : M} (hx : (∀ z, f x ≤ f z) ∨ (∀ z, f z ≤ f x)) (hy : f y = f x)
    {e : Module.Basis (Fin Rk) ℝ (Tw x)} {d : Module.Basis (Fin Rk) ℝ (Tw y)}
    {a b : Fin Rk → ℝ}
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (ha : ∀ i, Weight G x (e i) (a i))
    (hd : ∀ i j, G.inner y (d i) (d j) = if i = j then 1 else 0)
    (hb : ∀ i, Weight G y (d i) (b i)) :
    ∃ ρ : Equiv.Perm (Fin Rk), ∀ i, b (ρ i) = a i := by
  obtain ⟨ρ,hρ⟩ := weight_matching h.soliton (extreme_critical G hx rfl)
    (extreme_critical G hx hy) (h.extreme_component hx hy (2*Real.pi/1)) he ha hd hb
  refine ⟨ρ,fun i => ?_⟩
  by_contra hne
  have hl := speed_bound one_pos (sub_ne_zero.mpr hne) (hρ i)
  have hu := abs_sub _ _ |>.trans (add_le_add
    (H.bound _ _ _ (unit_nonzero ((hd (ρ i) (ρ i)).trans (ite_eq_left rfl))) (hb (ρ i)))
    (H.bound _ _ _ (unit_nonzero ((he i i).trans (ite_eq_left rfl))) (ha i)))
  linarith only [hl,hu,H.small]

theorem FastSlice.extreme_rank (H : FastSlice h p q r)
    {y : M} (hx : (∀ z, f x ≤ f z) ∨ (∀ z, f z ≤ f x)) (hy : f y = f x) (c : ℝ) :
    Module.finrank ℝ (weightSpace G y c) = Module.finrank ℝ (weightSpace G x c) := by
  obtain ⟨e,a,he,ha⟩ := weight_basis h.kahler h.positive x
  obtain ⟨d,b,hd,hb⟩ := weight_basis h.kahler h.positive y
  obtain ⟨ρ,hρ⟩ := H.extreme_matching hx hy he ha hd hb
  rw [← weight_count hd hb,← weight_count he ha]
  have hmap : (Finset.univ.filter (fun i => a i = c)).map ρ.toEmbedding =
      Finset.univ.filter (fun i => b i = c) := by
    ext i
    obtain ⟨j,rfl⟩ := ρ.surjective i
    simp [hρ]
  rw [← hmap,Finset.card_map]

end Soliton
end AncientKRF
end
