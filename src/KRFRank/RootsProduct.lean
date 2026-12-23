import KRFRank.SmoothRoot

/-! # Test polynomials from a finite list of roots -/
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


def rootsProduct : List ℝ → ℝ → ℝ
  | [], _ => 1
  | a :: L, t => (t-a) * rootsProduct L t

theorem rootsProduct_smooth (L : List ℝ) : ContDiff ℝ ∞ (rootsProduct L) := by
  induction L with
  | nil => exact contDiff_const
  | cons a L ih => exact (contDiff_id.sub contDiff_const).mul ih

theorem rootsProduct_append (L K : List ℝ) (t : ℝ) :
    rootsProduct (L ++ K) t = rootsProduct L t * rootsProduct K t := by
  induction L with
  | nil => simp [rootsProduct]
  | cons a L ih => rw [List.cons_append,rootsProduct,rootsProduct,ih,mul_assoc]

theorem rootsProduct_replicate (a : ℝ) (n : ℕ) (t : ℝ) :
    rootsProduct (List.replicate n a) t = (t-a)^n := by
  induction n with
  | zero => simp [rootsProduct]
  | succ n ih => rw [List.replicate_succ,rootsProduct,ih,pow_succ']

theorem rootsProduct_root (L K : List ℝ) (a : ℝ) (n : ℕ) :
    SmoothRoot (rootsProduct (L ++ List.replicate n a ++ K)) a n := by
  refine ⟨_,(rootsProduct_smooth L).mul (rootsProduct_smooth K),fun t => ?_⟩
  rw [rootsProduct_append,rootsProduct_append,rootsProduct_replicate]
  ring

theorem linear_iter {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (a : ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (fun t => (t-a)*P t) =
      fun t => (t-a)*iteratedDeriv (n+1) P t + (n+1:ℝ)*iteratedDeriv n P t := by
  induction n with
  | zero =>
    funext t
    have hd := ((hasDerivAt_id' t).sub_const a).mul (hP.differentiable (by simp) t).hasDerivAt
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_zero]
    refine hd.deriv.trans ?_
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have h₁ := (smooth_deriv_iter hP (n+1)).differentiable (by simp) t
    have h₂ := (smooth_deriv_iter hP n).differentiable (by simp) t
    have hd := (((hasDerivAt_id' t).sub_const a).mul h₁.hasDerivAt).add
      (h₂.hasDerivAt.const_mul ((n:ℝ)+1))
    refine hd.deriv.trans ?_
    rw [← iteratedDeriv_succ,← iteratedDeriv_succ]
    push_cast
    ring

end AncientKRF.Soliton.Newton
end
