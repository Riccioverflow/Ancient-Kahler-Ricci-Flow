import KRFRank.NewtonContraction
import KRFRank.NewtonClosed

/-! # Divergence-free Newton transforms for a Kähler Ricci potential -/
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

namespace AncientKRF.Soliton.Newton
open TwoPlanes
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯

variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ,E) x)}
  {d : Fin (Module.finrank ℝ E) → ℝ}

open HomBundle HomBundle.General
local notation "lc" => leviCivitaConnection g
local notation "Dg" => homBundleCovariantDerivativeGen I₁ M E V E V lc lc
variable {u v w : TangentSpace 𝓘(ℝ,E) x}

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem contraction_zero (hk : IsKahler g J) (hb : StrictBK g J)
    (hc : RiemannianMetricComplete g) (k : ℕ) (x : M) (u : V x) :
    contraction g (transform g k) x u = 0 := by
  obtain ⟨e,d,he,hd⟩ := weight_basis hk hb x
  induction k generalizing u with
  | zero =>
    rw [contraction_eq he,transform]
    simp [cov_identity]
  | succ k ih =>
    let e' := e.map (hk.linearEquiv x)
    have he' (i j) : g.inner x (e' i) (e' j) = if i = j then 1 else 0 :=
      (hk.orthogonal x (e i) (e j)).trans (he i j)
    have hd' (i) : Weight g x (e' i) (d i) := (hd i).rotate hk
    let w := fun i => g.inner x (Dg (shift g) x u (e i)) (e i)
    let P := fun i => remove (coeff g x) (d i) k
    let R := fun z => g.inner x (Dg (shift g) x z u) z
    have hh : (∑ i, P i * R (e i)) + (∑ i, P i * R (e' i)) =
        2 * variation (coeff g x) d w k := by
      rw [← Finset.sum_add_distrib,variation,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add,mul_comm]
      exact congrArg (· * P i) (cov_shift_closed hk hc x u (e i)).symm
    have hs := (transform_variation (v := u) (w := w) he hd (fun _ => rfl) k).2
    have h₁ := contraction_succ he hd k u
    have h₂ := contraction_succ he' hd' k u
    rw [hs,ih,sub_zero] at h₁ h₂
    dsimp only [R,P] at hh
    linarith only [hh,h₁,h₂]

end AncientKRF.Soliton.Newton
end
