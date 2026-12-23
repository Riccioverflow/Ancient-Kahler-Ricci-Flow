import KRFRank.WeightTrace
import KRFRank.PeriodicWeights
import KRFRank.CriticalDimension

/-! # Endpoints of a compact shrinker with a common rotation speed -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator

variable {hk : IsKahler g J} {t : ℝ} {x : M} {r : ℝ}


omit [ConnectedSpace M] in
theorem WeightBound.periodic_trace (hm : WeightBound g r)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hb : StrictBK g J) (hr : 0 < r) (hA : (action hk f (2*Real.pi/r) : M → M) = id)
    (hp : gradFun g f p = 0) :
    ((∀ z, f p ≤ f z) → f p = (Rk : ℝ)/2 - ((Rk : ℝ) - Module.finrank ℝ (weightSpace g p 0)) * r) ∧
    ((∀ z, f z ≤ f p) → f p = (Rk : ℝ)/2 + ((Rk : ℝ) - Module.finrank ℝ (weightSpace g p 0)) * r) := by
  obtain ⟨e,d,he,hd⟩ := weight_basis hk hb p
  have hi (i) := hm.periodic_sign hs hr hA hp (show g.inner p (e i) (e i) = 1 by simp [he]) (hd i)
  constructor
  · intro hl
    exact (critical_scalar hn hp).symm.trans (weight_trace_two hr.ne' he hd (fun i => (hi i).1 hl))
  intro hl
  have heq := weight_trace_two (neg_ne_zero.mpr hr.ne') he hd (fun i => (hi i).2 hl)
  rw [mul_neg,sub_neg_eq_add] at heq
  exact (critical_scalar hn hp).symm.trans heq

variable [SigmaCompactSpace M] {q : M}

theorem WeightBound.periodic_gap (hm : WeightBound g r)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hb : StrictBK g J) (hr : 0 < r) (hA : (action hk f (2*Real.pi/r) : M → M) = id)
    (hp : gradFun g f p = 0) (hq : gradFun g f q = 0) (hgap : f p < f q)
    (hlim : ∀ z, f p ≤ f z ∧ f z ≤ f q) :
    ∃ d e : ℕ, d ≤ Rk ∧ e ≤ Rk ∧ Even d ∧ Even e ∧ Rk < d + e ∧
      f p = (Rk : ℝ)/2 - d * r ∧ f q = (Rk : ℝ)/2 + e * r := by
  obtain ⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,he⟩ := criticalLevel_dimension hk hb hs hgap.ne
    ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  let s := Module.finrank ℝ (weightSpace g x 0)
  let t := Module.finrank ℝ (weightSpace g y 0)
  change s + t < Rk at he
  have hn' : Even Rk := Sphere.even_of_complex (show E →ₗ[ℝ] E from J p) (hk.square p)
  have hs' : Even s := even_weightSpace hk x 0
  have ht' : Even t := even_weightSpace hk y 0
  refine ⟨Rk-s,Rk-t,Nat.sub_le _ _,Nat.sub_le _ _,
    (Nat.even_sub (by omega : s ≤ Rk)).mpr (iff_of_true hn' hs'),
    (Nat.even_sub (by omega : t ≤ Rk)).mpr (iff_of_true hn' ht'),by omega,?_,?_⟩
  · have h := (hm.periodic_trace hs hn hb hr hA hx).1 (fun z => hx'.trans_le (hlim z).1)
    rw [Nat.cast_sub (by omega : s ≤ Rk),← hx']
    exact h
  have h := (hm.periodic_trace hs hn hb hr hA hy).2 (fun z => (hlim z).2.trans_eq hy'.symm)
  rw [Nat.cast_sub (by omega : t ≤ Rk),← hy']
  exact h

end AncientKRF.Soliton
end
