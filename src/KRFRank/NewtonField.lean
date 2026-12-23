import KRFRank.PairedSpectrum
import DifferentialGeometry.Geometry.Bundle.Hom.Trace
import DifferentialGeometry.Geometry.Connection.HomBundle.Basic
import DifferentialGeometry.Geometry.Connection.HomBundle.Trace
import DifferentialGeometry.Geometry.Connection.TensorNabla.HomTrace

/-! # Newton transforms as smooth fields of endomorphisms -/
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
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯


def identity : EndF :=
  ⟨fun x => ContinuousLinearMap.id ℝ (V x),contMDiff_id.clm_bundle_id⟩

def shift (g : SmoothRiemannianMetric I₁ M) : EndF :=
  (1/2:ℝ) • identity - ⟨ricciSharp g,ricciSharp_contMDiff g⟩

def compose (A B : EndF) : EndF :=
  ⟨fun x => (A x).comp (B x),A.contMDiff.clm_bundle_comp B.contMDiff⟩

def trace (A : EndF) : SF :=
  ⟨fun x => LinearMap.trace ℝ (V x) (A x).toLinearMap,
    fun x => (A.contMDiff x).trace_bundle⟩

def scalar (u : SF) : EndF :=
  ⟨fun x => u x • ContinuousLinearMap.id ℝ (V x),
    u.contMDiff.smul_bundle contMDiff_id.clm_bundle_id⟩

def normalizedTrace (A : EndF) (k : ℕ) : SF :=
  ⟨fun x => (trace A x) / (2*((k:ℝ)+1)),
    (trace A).contMDiff.div_const _⟩

def transform (g : SmoothRiemannianMetric I₁ M) : ℕ → EndF
  | 0 => identity
  | k+1 =>
    let B := compose (transform g k) (shift g)
    scalar (normalizedTrace B k) - B

def coeff (g : SmoothRiemannianMetric I₁ M) (x : M) : ℕ → ℝ
  | 0 => 1
  | k+1 => normalizedTrace (compose (transform g k) (shift g)) k x

theorem transform_succ (g : SmoothRiemannianMetric I₁ M) (x : M) (k : ℕ) (u : V x) :
    transform g (k+1) x u = coeff g x (k+1) • u - transform g k x (shift g x u) := rfl

theorem shift_weight {u : V x} {a : ℝ} (hw : Weight g x u a) :
    shift g x u = a • u := by
  change (1/2:ℝ) • u - ricciSharp g x u = _
  rw [hw,← sub_smul,sub_sub_cancel]

theorem transform_weight {u : V x} {a : ℝ} (hw : Weight g x u a) (k : ℕ) :
    transform g k x u = remove (coeff g x) a k • u := by
  induction k with
  | zero => exact (one_smul ℝ u).symm
  | succ k ih =>
    rw [transform_succ,shift_weight hw,map_smul,ih,smul_smul,← sub_smul,remove_succ]

end AncientKRF.Soliton.Newton
end
