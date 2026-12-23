import KRFRank.FlowJoint

/-! # Complex time from the flows of a field and its rotation -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Analysis.ODE

namespace AncientKRF.Sphere.Dolbeault
open TwoPlanes
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
  {X : SmoothField I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "TM" => TangentBundle I M

variable [CompactSpace M]
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "I₇" => ModelWithCorners.prod I I₂

def complexFlow (hk : IsKahler g J) (X : SmoothField I M) (z : M × ℂ) :=
  axisFlow (hk.rotate X) Complex.imCLM (axisFlow X Complex.reCLM z,z.2)

theorem complexFlow_regular (hk : IsKahler g J) (X : SmoothField I M) :
    ContMDiff I₇ I ∞ (complexFlow hk X) :=
  (axisFlow_regular _ _).comp ((axisFlow_regular _ _).prodMk contMDiff_snd)

theorem complexFlow_zero (hk : IsKahler g J) (X : SmoothField I M) (x : M) :
    complexFlow hk X (x,0) = x := by
  simp [complexFlow,axisFlow,fieldFlow_zero]

theorem HolField.complex_derivative [BoundarylessManifold I M] (hk : IsKahler g J)
    (h : HolField g J X) (z : M × ℂ) (v : TangentSpace I z.1) (w : ℂ) :
    let a := fieldFlow X z.2.re z.1
    let b := fieldFlow (hk.rotate X) z.2.im a
    mfderiv I₇ I (complexFlow hk X) z (v,w) =
      w.im • J b (X b) + (w.re • X b +
        mfderiv I I (fieldFlow (hk.rotate X) z.2.im) a
          (mfderiv I I (fieldFlow X z.2.re) z.1 v)) := by
  let j := fun q : M × ℂ => (axisFlow X Complex.reCLM q,q.2)
  have hd := (axisFlow_regular X Complex.reCLM).mdifferentiable (by decide) z
  have ds : MDifferentiableAt I₇ I₂ Prod.snd z := mdifferentiableAt_snd
  have dj : MDifferentiableAt I₇ I₇ j z := hd.prodMk ds
  let a := fieldFlow X z.2.re z.1
  have he : mfderiv I₇ I₇ j z (v,w) =
      (w.re • X a + mfderiv I I (fieldFlow X z.2.re) z.1 v,w) := by
    unfold j
    rw [mfderiv_prodMk hd ds,mfderiv_snd]
    exact Prod.ext (axisFlow_derivative X Complex.reCLM z v w) rfl
  dsimp only
  change mfderiv I₇ I (axisFlow (hk.rotate X) Complex.imCLM ∘ j) z (v,w) = _
  rw [mfderiv_comp_apply z ((axisFlow_regular _ _).mdifferentiableAt (by decide)) dj,he]
  refine (axisFlow_derivative (hk.rotate X) Complex.imCLM (a,z.2)
    (w.re • X a + mfderiv I I (fieldFlow X z.2.re) z.1 v) w).trans ?_
  have hd' (u : TangentSpace I a) :
      mfderiv I I (fieldFlow (hk.rotate X) z.2.im) a (w.re • X a + u) =
        w.re • X (fieldFlow (hk.rotate X) z.2.im a) +
        mfderiv I I (fieldFlow (hk.rotate X) z.2.im) a u := by
    rw [map_add,map_smul,h.rotate_generator hk]
  exact congrArg (fun b => w.im • J (fieldFlow (hk.rotate X) z.2.im a)
    (X (fieldFlow (hk.rotate X) z.2.im a)) + b)
    (hd' (mfderiv I I (fieldFlow X z.2.re) z.1 v))

theorem HolField.complex_linear [BoundarylessManifold I M] (hk : IsKahler g J)
    (h : HolField g J X) (z : M × ℂ) (v : TangentSpace I z.1) (w : ℂ) :
    mfderiv I₇ I (complexFlow hk X) z (J z.1 v,Complex.I * w) =
      J (complexFlow hk X z) (mfderiv I₇ I (complexFlow hk X) z (v,w)) := by
  rw [h.complex_derivative hk,h.complex_derivative hk]
  simp only [h.preserves hk,(h.rotate hk).preserves hk,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,zero_sub,neg_smul]
  let a := fieldFlow X z.2.re z.1
  let b := fieldFlow (hk.rotate X) z.2.im a
  let u := mfderiv I I (fieldFlow (hk.rotate X) z.2.im) a
    (mfderiv I I (fieldFlow X z.2.re) z.1 v)
  change w.re • J b (X b) + (-(w.im • X b) + J b u) =
    J b (w.im • J b (X b) + (w.re • X b + u))
  rw [map_add,map_add,map_smul,map_smul,hk.square,smul_neg,add_left_comm]

theorem HolField.complex_generator [BoundarylessManifold I M] (hk : IsKahler g J)
    (h : HolField g J X) (x : M) :
    (mfderiv I₇ I (complexFlow hk X) (x,0) (0,(1 : ℂ)) : E) = X x := by
  have hh := h.complex_derivative hk (x,0) 0 1
  dsimp only at hh
  simp only [Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,zero_smul,
    one_smul,zero_add] at hh
  let A := mfderiv I I (fieldFlow X 0) x
  let D := mfderiv I I (fieldFlow (hk.rotate X) 0) (fieldFlow X 0 x)
  have hz : D (A 0) = 0 := by rw [map_zero,map_zero]
  rw [hz,add_zero] at hh
  exact hh.trans (congrArg (fun y => (X y : E)) (complexFlow_zero hk X x))


end AncientKRF.Sphere.Dolbeault
end
