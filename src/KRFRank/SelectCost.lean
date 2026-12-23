import KRFRank.SlowDimension
import KRFRank.SampledRise
import KRFRank.HeightSelect

/-! # Applying finite penalization to logarithmic distance -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯


open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [CompleteSpace E] [CompactSpace M]
variable {s t a b : ℝ} {v : TangentSpace 𝓘(ℝ,E) x}

open EntropyRigidity

open Band.Window Frankel
variable {f₁ f₂ : C^∞⟮𝓘(ℝ,E),M;ℝ⟯} {c d : ℝ}

def separation (z : M × M) := Real.log (dist z.1 z.2 ^ 2)

theorem sample_cost (g : SmoothRiemannianMetric I₁ M) (f₁ f₂ : SF)
    (c d ε r : ℝ) (m j : ℕ) :
    (fun y => firstCost (sample g f₁ c) (sample g f₂ d) separation ε m y +
      r * total (sample g f₁ c) (sample g f₂ d) j (shift (sample g f₁ c) (sample g f₂ d) m y)) =
    logCost (penalty g f₁ c ε m r m j) (penalty g f₂ d ε m r m j) := by
  funext y
  simp only [firstCost,separation,total,Band.Window.shift,sample,logCost,penalty,cost_translate]
  ring

theorem select_cost (U : Band.Window (sample g f₁ c)) (W : Band.Window (sample g f₂ d))
    (hd : Disjoint U.safe W.safe) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ C : ℝ, 0 < C → ∃ r : ℝ, 0 < r ∧ r*C ≤ ε ∧
      ∃ (n : ℕ) (x y : M), x ≠ y ∧
        U.trapped n (rise g f₁ m x) ∧ W.trapped n (rise g f₂ m y) ∧
        IsLocalMin (logCost (penalty g f₁ c ε m r m (↑(n+1:ℕ)))
          (penalty g f₂ d ε m r m (↑(n+1:ℕ)))) (x,y) := by
  let O := {z : M × M | z.1 ≠ z.2}
  have ho : IsOpen O := isOpen_ne_fun continuous_fst continuous_snd
  have hs : U.safe ×ˢ W.safe ⊆ O := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ≠ y
    rintro rfl
    exact Set.disjoint_left.mp hd hx hy
  have hc : ContinuousOn separation O :=
    ((continuous_fst.dist continuous_snd).pow 2).continuousOn.log
      (fun _ h => pow_ne_zero _ (dist_ne_zero.mpr h))
  obtain ⟨m,hm⟩ := U.select W ho hs hc hε
  refine ⟨m,fun C hC => ?_⟩
  obtain ⟨r,hr,hr',n,⟨x,y⟩,hne,hx,hy,h⟩ := hm C hC
  rw [sample_cost] at h
  exact ⟨r,hr,hr',n,x,y,hne,hx,hy,h⟩


end AncientKRF.Soliton.Hamiltonian
end
