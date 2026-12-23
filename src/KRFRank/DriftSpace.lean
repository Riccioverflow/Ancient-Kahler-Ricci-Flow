import KRFRank.FixedVelocity
import KRFRank.FixedSource

/-! # Adding the velocity direction to the transported fixed subspace -/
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


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "Vγ" => velocity (I := I₁) γ
variable {k : ℝ}

def driftSpace (e : ι → Tw x) (v : Tw x) (s : ℝ) :
    ((ι → ℝ) × ℝ) →ₗ[ℝ] Tw x where
  toFun := fun z => combination e z.1 + (s*z.2) • v
  map_add' := by
    intro z w
    simp only [combination,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,
      Finset.sum_add_distrib,mul_add]
    abel
  map_smul' := by
    intro d z
    simp only [combination,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,
      smul_add,Finset.smul_sum,smul_smul,smul_eq_mul]
    rw [mul_left_comm s]

omit [IsManifold (𝓡 n) ∞ M] [DecidableEq ι] [T2Space M] in
theorem driftSpace_mem (he : ∀ i, e i ∈ returnSpace A x) (hv : v ∈ returnSpace A x)
    (s : ℝ) (z : (ι → ℝ) × ℝ) : driftSpace e v s z ∈ returnSpace A x :=
  Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i))
    (Submodule.smul_mem _ _ hv)

theorem driftSpace_negative (hs : gradientRicciSoliton G f 1)
    (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hz : gradFun G f (γ 0) = 0) (ht : 0 < t)
    (hf : σ * f (γ 0) < σ * f (γ t))
    (hd : ∀ s ∈ Ioo (0:ℝ) t, ∀ w : Tw (γ s), w ≠ 0 →
      0 < σ * dRic G (γ s) (Vγ s) w w)
    (hu : ∀ s ∈ Icc (0:ℝ) t, ∀ i, Stationary G γ (L i) s)
    (ho : ∀ s ∈ Ioo (0:ℝ) t,
      (∀ i j, G.inner (γ s) (L i s) (L j s) = if i = j then 1 else 0) ∧
      G.inner (γ s) (Vγ s) (Vγ s) = 1 ∧ (∀ i, G.inner (γ s) (Vγ s) (L i s) = 0))
    (h₀ : ∀ c : ι → ℝ, let u := combination (fun i => L i 0) c
      σ * hessFun G f (γ 0) u u ≤ 0)
    (z : (ι → ℝ) × ℝ) (hne : z ≠ 0) :
    reducedHess G f (f (γ 0)) (γ t) (driftSpace (fun i => L i t) (Vγ t) t z) < 0 := by
  refine drift_negative (U := fun s => combination (fun i => L i s) z.1) (k := z.2)
    hs hγ hg hz ht hf hd (fun s hh => stationary_sum_at hγ hg (hu s hh) _) ?_ (h₀ z.1)
  intro s hh
  obtain ⟨h₁,h₂,h₃⟩ := ho s hh
  exact drift_nonzero h₁ h₂ h₃ hne hh.1

end Soliton
end AncientKRF
end
