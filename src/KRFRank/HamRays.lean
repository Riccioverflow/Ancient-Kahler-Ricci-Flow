import KRFRank.RiseIncrement
import KRFRank.ProjectedMinimum

/-! # The zero eigenspace gives critical rays for any holomorphic gradient -/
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


open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [CompleteSpace E] [CompactSpace M]
variable {s t a b : ℝ} {v : TangentSpace 𝓘(ℝ,E) x}

open EntropyRigidity

variable {e : E → M}

omit [CompactSpace M] [CompleteSpace E] in
theorem hamiltonian_killing (hk : IsKahler g J) (hs : HolField g J (gradG g f)) :
    KillingField g (rotation hk f) := by
  intro y u v
  have he (w : V y) : leviCivitaConnection g (rotation hk f) y w = J y (hess g f y w) :=
    hk.parallel (gradG g f) (gradG g f).contMDiff y w
  have hh : J y (hess g f y v) = hess g f y (J y v) := (hs y v).symm
  rw [he,he,Harnack.kahler_skew hk,symmetric,hh]
  ring

theorem kernel_fixed (hk : IsKahler g J) (hx : gradFun g f x = 0)
    (hv : hess g f x v = 0) (t : ℝ) :
    (mfderiv I₁ I₁ (action hk f t) x v : E) = (v : E) := by
  have hz : rotation hk f x = 0 := show J x (gradFun g f x) = 0 by rw [hx,map_zero]
  let A : E →L[ℝ] E := leviCivitaConnection g (rotation hk f) x
  let Z (r : ℝ) : E := mfderiv I₁ I₁ (action hk f r) x v
  have h₀ : Z 0 = v := by
    have hi : (action hk f 0 : M → M) = id := funext (curveAt_zero _ (rotation_complete hk f))
    unfold Z
    rw [hi,mfderiv_id]
    rfl
  have h₁ : A v = 0 := by
    have he : A v = J x (hess g f x v) := hk.parallel (gradG g f) (gradG g f).contMDiff x v
    rw [he,hv,map_zero]
  have h := Orbit.rotate A v 0 0 (by simp [h₁]) (by simp) Z h₀
    (Orbit.linearization g (rotation_complete hk f) hz v) t
  simpa only [zero_mul,Real.cos_zero,one_smul,smul_zero,sub_zero] using h

theorem kernel_critical (he : RadialChart g x e) (hk : IsKahler g J)
    (hs : HolField g J (gradG g f)) (hx : gradFun g f x = 0)
    (hv : hess g f x v = 0) : gradFun g f (e v) = 0 := by
  apply (critical_iff_fixed hk).mpr
  intro t
  erw [he.equivariant (action hk f t) (Orbit.isometric (rotation_complete hk f)
    (hamiltonian_killing hk hs) t) (action_fixed hk hx _),kernel_fixed hk hx hv]

theorem Eigen.multiplier (hx : gradFun g f x = 0) (hv : Eigen g f x v a) (t : ℝ) :
    (mfderiv I₁ I₁ (rise g f t) x v : E) = Real.exp (a*t) • (v:E) := by
  let A : E →L[ℝ] E := hess g f x
  let Z (r : ℝ) : E := mfderiv I₁ I₁ (rise g f r) x v
  let Y (r : ℝ) : E := Real.exp (a*r) • (v:E)
  have he : A v = a • v := hv
  have hd : ∀ r, HasDerivAt Z (A (Z r)) r :=
    Orbit.linearization g (complete_field (gradG g f)) hx v
  have h₀ : Z 0 = v := by
    rw [show Z 0 = (mfderiv I₁ I₁ (rise g f 0) x v : E) from rfl,rise_zero,mfderiv_id]
    rfl
  have hY (r : ℝ) : HasDerivAt Y (A (Y r)) r := by
    refine HasDerivAt.congr_deriv ((((hasDerivAt_id' r).const_mul a).exp).smul_const (v:E)) ?_
    unfold Y
    rw [map_smul,he,smul_smul,mul_one]
  have eq : Z = Y := ODE_solution_unique_univ (s := fun _ => Set.univ)
    (v := fun _ => A) (t₀ := 0) (fun _ => A.lipschitzWith.lipschitzOnWith)
    (fun r => ⟨hd r,mem_univ _⟩) (fun r => ⟨hY r,mem_univ _⟩)
    (by simp [Y,h₀])
  exact congrFun eq t


end AncientKRF.Soliton.Hamiltonian
end
