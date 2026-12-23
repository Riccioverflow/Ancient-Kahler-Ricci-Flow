import KRFRank.RootsProduct

/-! # The two highest derivatives of a monic polynomial with specified roots -/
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

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open EntropyRigidity


theorem rootsProduct_near_top (L : List ℝ) (m : ℕ) (hl : L.length = m+1) :
    iteratedDeriv m (rootsProduct L) = fun t => (m.factorial:ℝ) * (((m:ℝ)+1)*t-L.sum) := by
  induction m generalizing L with
  | zero =>
    cases L with
    | nil => simp at hl
    | cons a L =>
      have he : L = [] := by simpa using hl
      subst L
      rw [iteratedDeriv_zero]
      funext t
      simp [rootsProduct]
  | succ m ih =>
    cases L with
    | nil => simp at hl
    | cons a L =>
      have hl' : L.length = m+1 := by simpa using hl
      have h₁ := ih L hl'
      have h₂ : iteratedDeriv (m+1) (rootsProduct L) =
          fun _ => (m.factorial:ℝ)*((m:ℝ)+1) := by
        rw [iteratedDeriv_succ,h₁]
        funext t
        have hd := ((((hasDerivAt_id' t).const_mul ((m:ℝ)+1)).sub_const L.sum).const_mul
          (m.factorial:ℝ))
        exact hd.deriv.trans (by ring)
      change iteratedDeriv (m+1) (fun t => (t-a)*rootsProduct L t) = _
      rw [linear_iter (rootsProduct_smooth L),h₂,h₁,List.sum_cons,Nat.factorial_succ]
      funext t
      push_cast
      ring

theorem rootsProduct_top (L : List ℝ) (m : ℕ) (hl : L.length = m) :
    iteratedDeriv m (rootsProduct L) = fun _ => (m.factorial:ℝ) := by
  cases m with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl,iteratedDeriv_zero]
    funext t
    simp [rootsProduct]
  | succ m =>
    rw [iteratedDeriv_succ,rootsProduct_near_top L m hl]
    funext t
    have hd := ((((hasDerivAt_id' t).const_mul ((m:ℝ)+1)).sub_const L.sum).const_mul
      (m.factorial:ℝ))
    exact hd.deriv.trans (by rw [Nat.factorial_succ]; push_cast; ring)

end AncientKRF.Soliton.Newton
end
