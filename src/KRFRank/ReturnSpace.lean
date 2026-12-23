import KRFRank.CriticalWidth

/-! # Tangent directions fixed by a return and a critical point of the gradient norm -/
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

def returnSpace (A : M ≃ₘ⟮I₁,I₁⟯ M) (x : M) : Submodule ℝ (Tw x) where
  carrier := {v | (mfderiv I₁ I₁ A x v : Eu) = (v : Eu)}
  zero_mem' := map_zero _
  add_mem' := by
    intro u v hu hv
    exact (map_add (mfderiv I₁ I₁ A x) u v).trans (congrArg₂ (fun b c : Eu => b+c) hu hv)
  smul_mem' := by
    intro c v hv
    exact (map_smul (mfderiv I₁ I₁ A x) c v).trans (congrArg (fun b : Eu => c • b) hv)

omit [NeZero n] [CompactSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
theorem mem_returnSpace : v ∈ returnSpace A x ↔ (mfderiv I₁ I₁ A x v : Eu) = (v : Eu) :=
  Iff.rfl

omit [NeZero n] [CompactSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
theorem turns_zero : turns J A 0 x v ↔ v ∈ returnSpace A x := by
  rw [turns,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero,mem_returnSpace]

omit [NeZero n] in
theorem grad_return (hs : gradientRicciSoliton G f 1) (hx : action hk f t x = x) :
    gradFun G f x ∈ returnSpace (action hk f t) x := by
  rw [mem_returnSpace,action_grad hk hs]
  exact congrArg (fun y => (gradFun G f y : Eu)) hx

theorem fixed_max_deriv (hs : gradientRicciSoliton G f 1)
    (hx : x ∈ fixedComponent (action hk f t) p)
    {F : M → ℝ} (hF : ContMDiff I₁ Iᵣ ∞ F)
    (he : IsMaxOn F (fixedComponent (action hk f t) p) x)
    (hv : v ∈ returnSpace (action hk f t) x) : mvfderiv I₁ F x v = 0 := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  obtain ⟨γ,hγ,_,h₀,hd,hfix⟩ := fixed_geodesic hc (action hk f t)
    (action_isometry hk hs t) (fixed_apply hx) v (mem_returnSpace.mp hv)
  have hl := he.comp_of_mapsTo (t := univ) (g := γ)
    (fun r _ => fixed_path hx hγ.continuous h₀ hfix r) h₀
  have hz := path_extremum_any (g := G) (f := ⟨F,hF⟩) hγ
    (Or.inr (hl.isLocalMax univ_mem))
  let L (y : M) (w : Eu) := G.inner y (gradientFun G F y) w
  rw [← inner_gradientFun G]
  exact (congrArg₂ L h₀ hd).symm.trans hz

end Soliton
end AncientKRF
end
